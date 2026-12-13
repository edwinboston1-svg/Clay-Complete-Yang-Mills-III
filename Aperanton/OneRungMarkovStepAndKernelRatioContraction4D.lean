/-
  Aperanton.OneRungMarkovStepAndKernelRatioContraction4D
  One rung of the ladder is a Markov step. The level block at a level reads the pair (coarsest
  field, trajectory) through the configuration of that level alone, and one rung contracts the
  oscillation of a level block by a factor that the kernel of the rung fixes: with the kernel
  at any two lower configurations within the ratio `lam`, the factor is `1 - lam ^ 2`. For the
  stapled kernel of sharpness `a` on `n` coarse links with `|s| ≤ b` the factor is
  `1 - exp (-(8 |a| b n))`, and at `|a| b n ≤ 1 / 256` the soft rung statement holds.
-/
import Aperanton.ZeroSharpnessRungCutsTheLadder4D
import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-!
# One rung is a Markov step; a level block contracts by the ratio of the rung's kernel

## What it binds

The ladder of `r` block steps over a coarsest box with the weight `iterTrajBoltzmann` (Wilson's
weight at the finest level times the kernels `stapledBlockKer` of the block steps), the
conditional mean over the ladder's links above a level `trajCondExpect`, the level block
`levelBlock` and the oscillation `OscLe` of root 971, the cut of root 973.

## What the module proves

* `OMS1` (`iterTrajBoltzmann_patch_levelAbove_factor`). THE WEIGHT AT A CUT. For `j₀ < r`,
  with the links above the level `j₀` patched from `u`, the ladder's weight is a positive
  number that reads the pair alone, times a positive function of `u` alone, times the kernel
  of the rung `j₀` at (the level `j₀ + 1` of `u`, the level `j₀` of the pair).
* `OMS2` (`levelBlock_finest_eq`, `levelBlock_eq_of_levelConfig_eq`). THE MARKOV PROPERTY. The
  level block at the finest level is the function itself at the finest configuration. At
  every level `J ≤ r` the level block of every function takes the same value at two pairs
  whose configurations of the level `J` agree: it reads the level `J` alone. At the level `0`
  it reads the coarsest field alone.
* `OMS3` (`levelBlock_oscLe_of_kernel_ratio`). THE CONTRACTION OF ONE RUNG. For `j < r` and a
  continuous function: FROM `lam * K_j(U, X') ≤ K_j(U, X)` for the kernel `K_j` of the rung
  `j` at every upper configuration `U` and every two lower configurations `X`, `X'`, and the
  oscillation at most `K` of the level block at `j + 1`: the level block at `j` has
  oscillation at most `(1 - lam ^ 2) K`.
* `OMS4` (`stapledBlockKer_ratio_ge`, `levelBlock_oscLe_of_sharpness`). THE RATIO OF THE
  STAPLED KERNEL. For `|s| ≤ b`, sharpness `a` and `n` coarse links:
  `exp (-(4 |a| b n)) K(U, X') ≤ K(U, X)`. So for every `j < r` and every continuous
  function the level block at `j` has oscillation at most `(1 - exp (-(8 |a_j| b n_j))) K`,
  `n_j` the number of links of the level `j`: FROM the oscillation `K` at `j + 1` alone.
* `OMS5` (`levelBlock_finset_sum`, `levelBlock_oscLe_sum_children_of_kernel_ratio`,
  `softRung_of_small_sharpness`). THE SOFT RUNG STATEMENT AT A POSITIVE SHARPNESS. The level
  block of a finite sum is the sum of the level blocks; a cell with `t` children whose level
  blocks at `j + 1` have oscillation at most `K` has a level block at `j` of oscillation at
  most `t (1 - lam ^ 2) K`. For cells with at most 16 children each and
  `|a_j| b n_j ≤ 1 / 256`: the rung statement of root 971 with the factor `1 / 2`.

## How it meets the other roots

Root 973 is the case `lam = 1` (sharpness zero: the factor `0`). The soft clause of root 971's
bundle `ThreeRegimeRungsHyp` is `softRung_of_small_sharpness` at every rung whose sharpness
times the number of its coarse links is at most `1 / (256 b)`. At the rung `0` of a ladder
over a fixed base box that threshold is one positive number for every height `r`. The
Markov property is the form in which the rung statements of Tasks A4 and X1-b are read: a
level block is a function of one level, and a rung is one kernel from the level `j` to the
laws of the level `j + 1`. The count read from root 961 stays seven.

## Its strength

`OMS1`, `OMS2`, `OMS4` and `OMS5` have no hypothesis beyond the ones they name (continuity,
`|s| ≤ b`, the cell structure, the smallness of the sharpness times the number of links).
`OMS3` takes the ratio of the kernel as a hypothesis, and `OMS4` supplies it. The factor of
`OMS4` reads the number of links of the level: it is below `1 / 32` when the sharpness is
below `1 / (256 b n_j)`.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function (bounded by `b` in `OMS4`, `OMS5`), every coupling, every coarsest box with
nonzero sides, every number of block steps, every sharpness sequence.
-/

set_option autoImplicit false

namespace Aperanton.OneRungMarkovStepAndKernelRatioContraction4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D

noncomputable section

/-- The mean of `Γ` under the weight `B` minus its mean `a` under the weight `B'` is at most
    `(1 - lam ^ 2) K`, when each weight is at least `lam` times the other up to one factor
    `κ` and `Γ - a ≤ K`. -/
private lemma ratio_mean_sub_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (B B' Γ : α → ℝ) (hB : Integrable B ν) (hB' : Integrable B' ν)
    (hBΓ : Integrable (fun u ↦ B u * Γ u) ν) (hB'Γ : Integrable (fun u ↦ B' u * Γ u) ν)
    (hB'0 : ∀ u, 0 ≤ B' u) {lam κ K a Z Z' S S' : ℝ} (hlam : 0 ≤ lam)
    (hZeq : ∫ u, B u ∂ν = Z) (hZ'eq : ∫ u, B' u ∂ν = Z')
    (hSeq : ∫ u, B u * Γ u ∂ν = S) (hS'eq : ∫ u, B' u * Γ u ∂ν = S')
    (hZ : 0 < Z) (hZ' : 0 < Z')
    (h1 : ∀ u, lam * (κ * B' u) ≤ B u) (h2 : ∀ u, lam * B u ≤ κ * B' u)
    (ha : a = S' / Z') (hΓ : ∀ u, Γ u - a ≤ K) :
    S / Z - a ≤ (1 - lam ^ 2) * K := by
  have hZne : Z ≠ 0 := hZ.ne'
  have haZ' : a * Z' = S' := by rw [ha, div_mul_cancel₀ _ hZ'.ne']
  -- the two partition integrals are within the ratio
  have hlamZ : lam * Z ≤ κ * Z' := by
    have h := integral_mono (hB.const_mul lam) (hB'.const_mul κ) h2
    rwa [integral_const_mul, integral_const_mul, hZeq, hZ'eq] at h
  -- the weight `B Z' - lam ^ 2 Z B'` is nonnegative
  have hD : ∀ u, 0 ≤ B u * Z' - lam ^ 2 * Z * B' u := by
    intro u
    have e2 : lam * (lam * Z) * B' u ≤ lam * (κ * Z') * B' u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamZ hlam) (hB'0 u)
    have e4 : Z' * (lam * (κ * B' u)) ≤ Z' * B u :=
      mul_le_mul_of_nonneg_left (h1 u) hZ'.le
    linarith [e2, e4]
  -- the pieces
  have h1i : Integrable (fun u ↦ Z' * (B u * Γ u)) ν := hBΓ.const_mul Z'
  have h2i : Integrable (fun u ↦ a * Z' * B u) ν := hB.const_mul (a * Z')
  have h3i : Integrable (fun u ↦ lam ^ 2 * Z * (B' u * Γ u)) ν :=
    hB'Γ.const_mul (lam ^ 2 * Z)
  have h4i : Integrable (fun u ↦ lam ^ 2 * Z * a * B' u) ν := hB'.const_mul (lam ^ 2 * Z * a)
  have h12 : Integrable (fun u ↦ Z' * (B u * Γ u) - a * Z' * B u) ν := h1i.sub h2i
  have h123 : Integrable
      (fun u ↦ Z' * (B u * Γ u) - a * Z' * B u - lam ^ 2 * Z * (B' u * Γ u)) ν :=
    h12.sub h3i
  have hL : Integrable
      (fun u ↦ Z' * (B u * Γ u) - a * Z' * B u - lam ^ 2 * Z * (B' u * Γ u) +
        lam ^ 2 * Z * a * B' u) ν := h123.add h4i
  have h5i : Integrable (fun u ↦ K * Z' * B u) ν := hB.const_mul (K * Z')
  have h6i : Integrable (fun u ↦ K * lam ^ 2 * Z * B' u) ν := hB'.const_mul (K * lam ^ 2 * Z)
  have hR : Integrable (fun u ↦ K * Z' * B u - K * lam ^ 2 * Z * B' u) ν := h5i.sub h6i
  have hpt : ∀ u, Z' * (B u * Γ u) - a * Z' * B u - lam ^ 2 * Z * (B' u * Γ u) +
      lam ^ 2 * Z * a * B' u ≤ K * Z' * B u - K * lam ^ 2 * Z * B' u := by
    intro u
    have h := mul_le_mul_of_nonneg_left (hΓ u) (hD u)
    linarith [h]
  have hmono := integral_mono hL hR hpt
  rw [integral_add h123 h4i, integral_sub h12 h3i, integral_sub h1i h2i,
    integral_sub h5i h6i] at hmono
  simp only [integral_const_mul] at hmono
  rw [hSeq, hZeq, hS'eq, hZ'eq] at hmono
  have key : Z' * (S - a * Z) ≤ Z' * ((1 - lam ^ 2) * K * Z) := by
    have e : lam ^ 2 * Z * S' = lam ^ 2 * Z * a * Z' := by rw [← haZ']; ring
    linarith [hmono, e]
  have h3 : S - a * Z ≤ (1 - lam ^ 2) * K * Z := le_of_mul_le_mul_left key hZ'
  have hrew : (S - a * Z) / Z = S / Z - a := by
    rw [sub_div, mul_div_assoc, div_self hZne, mul_one]
  rw [← hrew, div_le_iff₀ hZ]
  exact h3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`OMS1`). The weight at a cut -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`OMS1` (`iterTrajBoltzmann_patch_levelAbove_factor`).** THE WEIGHT AT A CUT: for
    `j₀ < r`, with the links above the level `j₀` patched from `u`, the ladder's weight is a
    positive number `c V ω` of the pair, times a positive function `R u` of the patched
    values, times the kernel of the rung `j₀` at (the level `j₀ + 1` of `u`, the level `j₀`
    of the pair). -/
theorem iterTrajBoltzmann_patch_levelAbove_factor {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) :
    ∃ (c : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ)
      (R : (Subtype (levelAbovePred Nc r j₀) → G) → ℝ)
      (up : (Subtype (levelAbovePred Nc r j₀) → G) → Link4D (scaleBox4D (j₀ + 1) Nc) → G),
      (∀ V ω, 0 < c V ω) ∧ (∀ u, 0 < R u) ∧
      (∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G)
          (u : Subtype (levelAbovePred Nc r j₀) → G),
        trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) (j₀ + 1) hj = up u) ∧
      ∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G)
          (u : Subtype (levelAbovePred Nc r j₀) → G),
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω) =
          c V ω * (R u * stapledBlockKer G (Nf := scaleBox4D (j₀ + 1) Nc)
            (Nc := scaleBox4D j₀ Nc) s (aSeq j₀) (up u)
            (trajLevelConfig V ω j₀ hj.le)) := by
  classical
  -- a reference pair, from which the factors that read `u` alone are written
  let V₀ : Link4D Nc → G := fun _ ↦ 1
  let ω₀ : TrajLink4D Nc r → G := fun _ ↦ 1
  -- the kernel of the step `i` at a pair
  let f : (Link4D Nc → G) → (TrajLink4D Nc r → G) → Fin r → ℝ := fun W η i ↦
    stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s (aSeq i.1)
      (trajLevelConfig W η (i.1 + 1) i.isLt) (trajLevelConfig W η i.1 i.isLt.le)
  have hf_pos : ∀ W η i, 0 < f W η i := fun W η i ↦ stapledBlockKer_pos G hs (aSeq i.1) _ _
  -- the steps below the rung, at or above it, above it, and the rung itself
  let Slo : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ i.1 < j₀)
  let Sge : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < j₀)
  let Shi : Finset (Fin r) := Sge.filter (fun i : Fin r ↦ j₀ < i.1)
  let Smid : Finset (Fin r) := Sge.filter (fun i : Fin r ↦ ¬ j₀ < i.1)
  let i₀ : Fin r := ⟨j₀, hj⟩
  have hmid : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      ∏ i ∈ Smid, f W η i = f W η i₀ := by
    intro W η
    have hi₀ : i₀ ∈ Smid :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl j₀⟩,
        lt_irrefl j₀⟩
    refine Finset.prod_eq_single_of_mem i₀ hi₀ fun i hi hne ↦ ?_
    exfalso
    have h1 : ¬ i.1 < j₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have h2 : ¬ j₀ < i.1 := (Finset.mem_filter.mp hi).2
    exact hne (Fin.ext (by change i.1 = j₀; omega))
  have hsplit : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      ∏ i : Fin r, f W η i =
        (∏ i ∈ Slo, f W η i) * ((∏ i ∈ Shi, f W η i) * f W η i₀) := by
    intro W η
    have h1 : (∏ i ∈ Slo, f W η i) * ∏ i ∈ Sge, f W η i = ∏ i : Fin r, f W η i :=
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ i.1 < j₀)
        (fun i ↦ f W η i)
    have h2 : (∏ i ∈ Shi, f W η i) * ∏ i ∈ Smid, f W η i = ∏ i ∈ Sge, f W η i :=
      Finset.prod_filter_mul_prod_filter_not Sge (fun i : Fin r ↦ j₀ < i.1)
        (fun i ↦ f W η i)
    rw [← h1, ← h2, hmid W η]
  refine ⟨fun W η ↦ ∏ i ∈ Slo, f W η i,
    fun u ↦ wilsonBoltzmann4D s β
        (trajTopConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀)) *
      ∏ i ∈ Shi, f V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) i,
    fun u ↦ trajLevelConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) (j₀ + 1) hj,
    fun W η ↦ Finset.prod_pos fun i _ ↦ hf_pos W η i,
    fun u ↦ mul_pos (wilsonBoltzmann4D_pos s β _) (Finset.prod_pos fun i _ ↦ hf_pos _ _ i),
    fun V ω u ↦ trajLevelConfig_patch_levelAbove_of_lt j₀ V V₀ u ω ω₀ (j₀ + 1) hj
      (Nat.lt_succ_self j₀),
    fun V ω u ↦ ?_⟩
  -- the steps below the rung read the pair alone
  have hlo : ∏ i ∈ Slo, f V (patchTraj (levelAbovePred Nc r j₀) u ω) i =
      ∏ i ∈ Slo, f V ω i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i.1 < j₀ := (Finset.mem_filter.mp hi).2
    change stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) (i.1 + 1) i.isLt)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) i.1 i.isLt.le) =
      stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1) (trajLevelConfig V ω (i.1 + 1) i.isLt)
        (trajLevelConfig V ω i.1 i.isLt.le)
    rw [trajLevelConfig_patch_levelAbove_of_le j₀ V u ω (i.1 + 1) i.isLt (by omega),
      trajLevelConfig_patch_levelAbove_of_le j₀ V u ω i.1 i.isLt.le (by omega)]
  -- the steps above the rung read the patched values alone
  have hhi : ∏ i ∈ Shi, f V (patchTraj (levelAbovePred Nc r j₀) u ω) i =
      ∏ i ∈ Shi, f V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : j₀ < i.1 := (Finset.mem_filter.mp hi).2
    change stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) (i.1 + 1) i.isLt)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) i.1 i.isLt.le) =
      stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) (i.1 + 1) i.isLt)
        (trajLevelConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) i.1 i.isLt.le)
    rw [trajLevelConfig_patch_levelAbove_of_lt j₀ V V₀ u ω ω₀ (i.1 + 1) i.isLt (by omega),
      trajLevelConfig_patch_levelAbove_of_lt j₀ V V₀ u ω ω₀ i.1 i.isLt.le (by omega)]
  -- the rung itself: the upper level from the patched values, the lower level from the pair
  have hmidv : f V (patchTraj (levelAbovePred Nc r j₀) u ω) i₀ =
      stapledBlockKer G (Nf := scaleBox4D (j₀ + 1) Nc) (Nc := scaleBox4D j₀ Nc) s (aSeq j₀)
        (trajLevelConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) (j₀ + 1) hj)
        (trajLevelConfig V ω j₀ hj.le) := by
    change stapledBlockKer G (Nf := scaleBox4D (j₀ + 1) Nc) (Nc := scaleBox4D j₀ Nc) s
        (aSeq j₀)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) (j₀ + 1) hj)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) j₀ hj.le) = _
    rw [trajLevelConfig_patch_levelAbove_of_lt j₀ V V₀ u ω ω₀ (j₀ + 1) hj
        (Nat.lt_succ_self j₀),
      trajLevelConfig_patch_levelAbove_of_le j₀ V u ω j₀ hj.le le_rfl]
  -- the finest level is read from the patched values
  have htop : trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) =
      trajTopConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) :=
    trajLevelConfig_patch_levelAbove_of_lt j₀ V V₀ u ω ω₀ r le_rfl hj
  have hB : iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω) =
      wilsonBoltzmann4D s β (trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω)) *
        ∏ i : Fin r, f V (patchTraj (levelAbovePred Nc r j₀) u ω) i := rfl
  have key : iterTrajBoltzmann G s aSeq β Nc r V
        (patchTraj (levelAbovePred Nc r j₀) u ω) =
      (∏ i ∈ Slo, f V ω i) *
        ((wilsonBoltzmann4D s β
            (trajTopConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀)) *
          ∏ i ∈ Shi, f V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) i) *
        stapledBlockKer G (Nf := scaleBox4D (j₀ + 1) Nc) (Nc := scaleBox4D j₀ Nc) s
          (aSeq j₀)
          (trajLevelConfig V₀ (patchTraj (levelAbovePred Nc r j₀) u ω₀) (j₀ + 1) hj)
          (trajLevelConfig V ω j₀ hj.le)) := by
    rw [hB, hsplit, hlo, hhi, hmidv, htop]
    ring
  exact key

/-! ## Section 2 (`OMS2`). The Markov property -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`OMS2` (`levelBlock_finest_eq`).** The level block at the finest level is the function
    at the finest configuration. -/
theorem levelBlock_finest_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r r φ V ω = φ (trajTopConfig V ω) := by
  have hprob : IsProbabilityMeasure (trajSetHaar G Nc r (levelAbovePred Nc r r)) := by
    unfold trajSetHaar; infer_instance
  have hp : ∀ u : Subtype (levelAbovePred Nc r r) → G,
      patchTraj (levelAbovePred Nc r r) u ω = ω := fun u ↦ funext fun p ↦
    patchTraj_of_neg (levelAbovePred Nc r r) u ω (by
      change ¬ (r ≤ p.1.1)
      exact Nat.not_le.mpr p.1.isLt)
  have hW := iterTrajBoltzmann_pos G hs aSeq β Nc r V ω
  unfold levelBlock trajCondExpect trajCondPartition
  simp_rw [hp]
  simp only [integral_const, probReal_univ, one_smul]
  exact mul_div_cancel_left₀ _ hW.ne'

omit [T2Space G] [SecondCountableTopology G] in
/-- **`OMS2` (`levelBlock_eq_of_levelConfig_eq`).** THE MARKOV PROPERTY: the level block at
    the level `J ≤ r` of every function of the finest configuration takes the same value at
    two pairs (coarsest field, trajectory) whose configurations of the level `J` agree. -/
theorem levelBlock_eq_of_levelConfig_eq {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {J : ℕ} (hJ : J ≤ r)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    {V V' : Link4D Nc → G} {ω ω' : TrajLink4D Nc r → G}
    (hlev : trajLevelConfig V ω J hJ = trajLevelConfig V' ω' J hJ) :
    levelBlock s aSeq β Nc r J φ V ω = levelBlock s aSeq β Nc r J φ V' ω' := by
  rcases Nat.lt_or_ge J r with hlt | hge
  · -- a level below the finest: the weights with the links above `J` patched are proportional
    obtain ⟨c, R, up, hc_pos, _hR_pos, _hup, hfac⟩ :=
      iterTrajBoltzmann_patch_levelAbove_factor hs aSeq β Nc r hlt
    have hlev' : trajLevelConfig V ω J hlt.le = trajLevelConfig V' ω' J hlt.le := hlev
    have hc' : c V' ω' ≠ 0 := (hc_pos V' ω').ne'
    have hk : c V ω / c V' ω' ≠ 0 := (div_pos (hc_pos V ω) (hc_pos V' ω')).ne'
    have hprop : ∀ u : Subtype (levelAbovePred Nc r J) → G,
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r J) u ω) =
          c V ω / c V' ω' *
            iterTrajBoltzmann G s aSeq β Nc r V'
              (patchTraj (levelAbovePred Nc r J) u ω') := by
      intro u
      rw [hfac V ω u, hfac V' ω' u, hlev', div_mul_eq_mul_div, eq_div_iff hc']
      ring
    have htop : ∀ u : Subtype (levelAbovePred Nc r J) → G,
        trajTopConfig V (patchTraj (levelAbovePred Nc r J) u ω) =
          trajTopConfig V' (patchTraj (levelAbovePred Nc r J) u ω') := fun u ↦
      trajLevelConfig_patch_levelAbove_of_lt J V V' u ω ω' r le_rfl hlt
    have hnum : (fun u : Subtype (levelAbovePred Nc r J) → G ↦
          iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r J) u ω) *
            φ (trajTopConfig V (patchTraj (levelAbovePred Nc r J) u ω))) =
        fun u ↦ c V ω / c V' ω' * (iterTrajBoltzmann G s aSeq β Nc r V'
            (patchTraj (levelAbovePred Nc r J) u ω') *
          φ (trajTopConfig V' (patchTraj (levelAbovePred Nc r J) u ω'))) := by
      funext u
      rw [hprop u, htop u]
      ring
    have hden : (fun u : Subtype (levelAbovePred Nc r J) → G ↦
          iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r J) u ω)) =
        fun u ↦ c V ω / c V' ω' * iterTrajBoltzmann G s aSeq β Nc r V'
          (patchTraj (levelAbovePred Nc r J) u ω') := funext hprop
    change (∫ u : Subtype (levelAbovePred Nc r J) → G,
          iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r J) u ω) *
            φ (trajTopConfig V (patchTraj (levelAbovePred Nc r J) u ω))
          ∂(trajSetHaar G Nc r (levelAbovePred Nc r J))) /
        (∫ u : Subtype (levelAbovePred Nc r J) → G,
          iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r J) u ω)
          ∂(trajSetHaar G Nc r (levelAbovePred Nc r J))) =
      (∫ u : Subtype (levelAbovePred Nc r J) → G,
          iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r J) u ω') *
            φ (trajTopConfig V' (patchTraj (levelAbovePred Nc r J) u ω'))
          ∂(trajSetHaar G Nc r (levelAbovePred Nc r J))) /
        (∫ u : Subtype (levelAbovePred Nc r J) → G,
          iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r J) u ω')
          ∂(trajSetHaar G Nc r (levelAbovePred Nc r J)))
    rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hk]
  · -- the finest level: the level block is the function at the finest configuration
    obtain rfl : J = r := le_antisymm hJ hge
    rw [levelBlock_finest_eq hs aSeq β Nc _ φ V ω, levelBlock_finest_eq hs aSeq β Nc _ φ V' ω']
    exact congrArg φ hlev

/-! ## Section 3 (`OMS3`). The contraction of one rung -/

/-- **`OMS3` (`levelBlock_oscLe_of_kernel_ratio`).** THE CONTRACTION OF ONE RUNG: for
    `j < r` and a continuous function, FROM `lam * K_j(U, X') ≤ K_j(U, X)` for the kernel of
    the rung `j` at every upper configuration and every two lower configurations, and the
    oscillation at most `K` of the level block at `j + 1`: the level block at `j` has
    oscillation at most `(1 - lam ^ 2) K`. -/
theorem levelBlock_oscLe_of_kernel_ratio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j : ℕ} (hj : j < r) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hker : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (X X' : Link4D (scaleBox4D j Nc) → G),
      lam * stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
          (aSeq j) U X' ≤
        stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
          (aSeq j) U X)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r (j + 1) φ) K) :
    OscLe (levelBlock s aSeq β Nc r j φ) ((1 - lam ^ 2) * K) := by
  intro V ω V' ω'
  have hprob : IsProbabilityMeasure (trajSetHaar G Nc r (levelAbovePred Nc r j)) := by
    unfold trajSetHaar; infer_instance
  obtain ⟨c, R, up, hc_pos, hR_pos, _hup, hfac⟩ :=
    iterTrajBoltzmann_patch_levelAbove_factor hs aSeq β Nc r hj
  -- continuity in the patched values
  have hpatch : ∀ η : TrajLink4D Nc r → G,
      Continuous (fun u : Subtype (levelAbovePred Nc r j) → G ↦
        patchTraj (levelAbovePred Nc r j) u η) := fun η ↦
    (continuous_patchTraj_pair G (levelAbovePred Nc r j)).comp
      ((continuous_const :
        Continuous fun _ : Subtype (levelAbovePred Nc r j) → G ↦ η).prodMk continuous_id)
  have hBc : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      Continuous (fun u : Subtype (levelAbovePred Nc r j) → G ↦
        iterTrajBoltzmann G s aSeq β Nc r W (patchTraj (levelAbovePred Nc r j) u η)) :=
    fun W η ↦ (continuous_iterTrajBoltzmann G hs aSeq β Nc r W).comp (hpatch η)
  have hΓc : Continuous (fun u : Subtype (levelAbovePred Nc r j) → G ↦
      levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω)) :=
    (continuous_levelBlock hs aSeq β Nc r (j + 1) hφ V).comp (hpatch ω)
  have hint : ∀ {F : (Subtype (levelAbovePred Nc r j) → G) → ℝ}, Continuous F →
      Integrable F (trajSetHaar G Nc r (levelAbovePred Nc r j)) := fun hF ↦
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the Markov property at the level `j + 1`
  have hΓ' : ∀ u : Subtype (levelAbovePred Nc r j) → G,
      levelBlock s aSeq β Nc r (j + 1) φ V' (patchTraj (levelAbovePred Nc r j) u ω') =
        levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω) :=
    fun u ↦ levelBlock_eq_of_levelConfig_eq hs aSeq β Nc r hj φ
      (trajLevelConfig_patch_levelAbove_of_lt j V' V u ω' ω (j + 1) hj (Nat.lt_succ_self j))
  -- the tower rule: the level block at `j` is the conditional mean of the one at `j + 1`
  have hsub : ∀ q : TrajLink4D Nc r,
      levelAbovePred Nc r (j + 1) q → levelAbovePred Nc r j q :=
    fun q hq ↦ Nat.le_of_succ_le (show j + 1 ≤ q.1.1 from hq)
  have htower : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      levelBlock s aSeq β Nc r j φ W η =
        (∫ u : Subtype (levelAbovePred Nc r j) → G,
            iterTrajBoltzmann G s aSeq β Nc r W (patchTraj (levelAbovePred Nc r j) u η) *
              levelBlock s aSeq β Nc r (j + 1) φ W (patchTraj (levelAbovePred Nc r j) u η)
            ∂(trajSetHaar G Nc r (levelAbovePred Nc r j))) /
          ∫ u : Subtype (levelAbovePred Nc r j) → G,
            iterTrajBoltzmann G s aSeq β Nc r W (patchTraj (levelAbovePred Nc r j) u η)
            ∂(trajSetHaar G Nc r (levelAbovePred Nc r j)) := fun W η ↦
    (trajCondExpect_tower G hs aSeq β Nc r (levelAbovePred Nc r (j + 1))
      (levelAbovePred Nc r j) hsub W (hφ.comp (continuous_trajTopConfig G W)) η).symm
  have hfun : (fun u : Subtype (levelAbovePred Nc r j) → G ↦
        iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j) u ω') *
          levelBlock s aSeq β Nc r (j + 1) φ V' (patchTraj (levelAbovePred Nc r j) u ω')) =
      fun u ↦ iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j) u ω') *
        levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω) :=
    funext fun u ↦ by rw [hΓ' u]
  have htow' := htower V' ω'
  rw [hfun] at htow'
  -- the two weights are within the ratio, up to the factor of the lower steps
  have hcc : ∀ y : ℝ, c V ω / c V' ω' * (c V' ω' * y) = c V ω * y := by
    intro y
    rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (c V' ω')⁻¹,
      inv_mul_cancel₀ (hc_pos V' ω').ne', one_mul]
  have h1 : ∀ u : Subtype (levelAbovePred Nc r j) → G,
      lam * (c V ω / c V' ω' *
          iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j) u ω')) ≤
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j) u ω) := by
    intro u
    rw [hfac V ω u, hfac V' ω' u, hcc]
    have hk := hker (up u) (trajLevelConfig V ω j hj.le) (trajLevelConfig V' ω' j hj.le)
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (hR_pos u).le) (hc_pos V ω).le
    linarith [h3]
  have h2 : ∀ u : Subtype (levelAbovePred Nc r j) → G,
      lam * iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j) u ω) ≤
        c V ω / c V' ω' *
          iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j) u ω') := by
    intro u
    rw [hfac V ω u, hfac V' ω' u, hcc]
    have hk := hker (up u) (trajLevelConfig V' ω' j hj.le) (trajLevelConfig V ω j hj.le)
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (hR_pos u).le) (hc_pos V ω).le
    linarith [h3]
  -- the inner function stays within `K` of the mean at the other pair
  have hΓK : ∀ u : Subtype (levelAbovePred Nc r j) → G,
      levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω) -
        levelBlock s aSeq β Nc r j φ V' ω' ≤ K := by
    intro u
    have hlow : ∀ ω₂ : TrajLink4D Nc r → G,
        levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω) - K ≤
          levelBlock s aSeq β Nc r (j + 1) φ V' ω₂ := by
      intro ω₂
      have := hK V (patchTraj (levelAbovePred Nc r j) u ω) V' ω₂
      linarith
    have hmean := le_trajCondExpect_of_le hs aSeq β Nc r (levelAbovePred Nc r j) V'
      (continuous_levelBlock hs aSeq β Nc r (j + 1) hφ V') hlow ω'
    have htw : trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r j)
        (levelBlock s aSeq β Nc r (j + 1) φ V') V' ω' = levelBlock s aSeq β Nc r j φ V' ω' :=
      trajCondExpect_tower G hs aSeq β Nc r (levelAbovePred Nc r (j + 1))
        (levelAbovePred Nc r j) hsub V' (hφ.comp (continuous_trajTopConfig G V')) ω'
    rw [htw] at hmean
    linarith
  have hmain := ratio_mean_sub_le (trajSetHaar G Nc r (levelAbovePred Nc r j))
    (fun u ↦ iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j) u ω))
    (fun u ↦ iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j) u ω'))
    (fun u ↦ levelBlock s aSeq β Nc r (j + 1) φ V (patchTraj (levelAbovePred Nc r j) u ω))
    (hint (hBc V ω)) (hint (hBc V' ω')) (hint ((hBc V ω).mul hΓc))
    (hint ((hBc V' ω').mul hΓc))
    (fun u ↦ (iterTrajBoltzmann_pos G hs aSeq β Nc r V' _).le) hlam rfl rfl rfl rfl
    (trajCondPartition_pos G hs aSeq β Nc r (levelAbovePred Nc r j) V ω)
    (trajCondPartition_pos G hs aSeq β Nc r (levelAbovePred Nc r j) V' ω')
    h1 h2 htow' hΓK
  rw [htower V ω]
  exact hmain

/-! ## Section 4 (`OMS4`). The ratio of the stapled kernel -/

/-- **`OMS4` (`stapledBlockKer_ratio_ge`).** THE RATIO OF THE STAPLED KERNEL: for `|s| ≤ b`
    the kernel of sharpness `a` at two lower configurations is within the ratio
    `exp (-(4 |a| b n))`, `n` the number of coarse links. -/
theorem stapledBlockKer_ratio_ge {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ) (U : Link4D Nf → G)
    (X X' : Link4D Nc → G) :
    Real.exp (-(4 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) *
        stapledBlockKer G s a U X' ≤ stapledBlockKer G s a U X := by
  have h :=
    Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D.stapledBlockKer_two_sided G hs hb a U X
  have h' :=
    Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D.stapledBlockKer_two_sided G hs hb a U X'
  calc Real.exp (-(4 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) *
        stapledBlockKer G s a U X'
      ≤ Real.exp (-(4 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) *
          Real.exp (2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)) :=
        mul_le_mul_of_nonneg_left h'.2 (Real.exp_pos _).le
    _ = Real.exp (-(2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ stapledBlockKer G s a U X := h.1

/-- **`OMS4` (`levelBlock_oscLe_of_sharpness`).** For `|s| ≤ b`, `j < r` and a continuous
    function: FROM the oscillation at most `K` of the level block at `j + 1`, the level block
    at `j` has oscillation at most `(1 - exp (-(8 |a_j| b n_j))) K`, `n_j` the number of
    links of the level `j`. -/
theorem levelBlock_oscLe_of_sharpness {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {j : ℕ} (hj : j < r) {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hφ : Continuous φ) {K : ℝ} (hK : OscLe (levelBlock s aSeq β Nc r (j + 1) φ) K) :
    OscLe (levelBlock s aSeq β Nc r j φ)
      ((1 - Real.exp (-(8 * (|aSeq j| * b) *
        (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ)))) * K) := by
  have h := levelBlock_oscLe_of_kernel_ratio hs aSeq β Nc r hj (Real.exp_pos _).le
    (fun U X X' ↦ stapledBlockKer_ratio_ge hs hb (aSeq j) U X X') hφ hK
  have hsq : Real.exp (-(4 * (|aSeq j| * b) *
        (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ))) ^ 2 =
      Real.exp (-(8 * (|aSeq j| * b) * (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rwa [hsq] at h

/-! ## Section 5 (`OMS5`). Cells, and the soft rung statement at a positive sharpness -/

/-- **`OMS5` (`levelBlock_finset_sum`).** The level block of a finite sum of continuous
    functions is the sum of the level blocks. -/
theorem levelBlock_finset_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ) {ι' : Type*} (t : Finset ι')
    (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ) (hφ' : ∀ c' ∈ t, Continuous (φ' c'))
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U) V ω =
      ∑ c' ∈ t, levelBlock s aSeq β Nc r j (φ' c') V ω :=
  trajCondExpect_finset_sum hs aSeq β Nc r (levelAbovePred Nc r j) V t
    (fun c' ω' ↦ φ' c' (trajTopConfig V ω'))
    (fun c' hc' ↦ (hφ' c' hc').comp (continuous_trajTopConfig G V)) ω

/-- **`OMS5` (`levelBlock_oscLe_sum_children_of_kernel_ratio`).** A cell that is the sum of
    the children of a finite set `t`, each with a level block at `j + 1` of oscillation at
    most `K`, has a level block at `j` of oscillation at most `t.card (1 - lam ^ 2) K`, FROM
    the ratio `lam` of the kernel of the rung `j`. -/
theorem levelBlock_oscLe_sum_children_of_kernel_ratio {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j : ℕ}
    (hj : j < r) {lam : ℝ} (hlam : 0 ≤ lam)
    (hker : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (X X' : Link4D (scaleBox4D j Nc) → G),
      lam * stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
          (aSeq j) U X' ≤
        stapledBlockKer G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
          (aSeq j) U X)
    {ι' : Type*} (t : Finset ι') (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ' : ∀ c' ∈ t, Continuous (φ' c')) {K : ℝ}
    (hK : ∀ c' ∈ t, OscLe (levelBlock s aSeq β Nc r (j + 1) (φ' c')) K) :
    OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U))
      ((t.card : ℝ) * ((1 - lam ^ 2) * K)) := by
  intro V ω V' ω'
  rw [levelBlock_finset_sum hs aSeq β Nc r j t φ' hφ' V ω,
    levelBlock_finset_sum hs aSeq β Nc r j t φ' hφ' V' ω', ← Finset.sum_sub_distrib]
  calc ∑ c' ∈ t, (levelBlock s aSeq β Nc r j (φ' c') V ω -
        levelBlock s aSeq β Nc r j (φ' c') V' ω')
      ≤ ∑ _c' ∈ t, (1 - lam ^ 2) * K := Finset.sum_le_sum fun c' hc' ↦
        levelBlock_oscLe_of_kernel_ratio hs aSeq β Nc r hj hlam hker (hφ' c' hc')
          (hK c' hc') V ω V' ω'
    _ = (t.card : ℝ) * ((1 - lam ^ 2) * K) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **`OMS5` (`softRung_of_small_sharpness`).** THE SOFT RUNG STATEMENT AT A POSITIVE
    SHARPNESS: for `|s| ≤ b`, a rung `j < r` with `|a_j| b n_j ≤ 1 / 256` (`n_j` the number of
    links of the level `j`), and cells at the level `j` that are the sums of at most 16
    children each: for every `K ≥ 0`, FROM the oscillation at most `K` of the level blocks at
    `j + 1` of the children, the level blocks at `j` of the cells have oscillation at most
    `K / 2`. -/
theorem softRung_of_small_sharpness {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {j : ℕ} (hj : j < r)
    (hsmall : |aSeq j| * b * (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ) ≤ 1 / 256)
    {ι ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ) (parent : ι' → ι)
    (hφ' : ∀ c', Continuous (φ' c'))
    (hsum : ∀ (c : ι) (U : Link4D (scaleBox4D r Nc) → G),
      φ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent c' = c), φ' c' U)
    (hcard : ∀ c : ι, (Finset.univ.filter (fun c' ↦ parent c' = c)).card ≤ 16) :
    ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι', OscLe (levelBlock s aSeq β Nc r (j + 1) (φ' c')) K) →
      ∀ c : ι, OscLe (levelBlock s aSeq β Nc r j (φ c)) (K / 2) := by
  intro K hK0 hK c
  have hfun : φ c = fun U ↦ ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent c' = c), φ' c' U :=
    funext (hsum c)
  rw [hfun]
  have h := levelBlock_oscLe_sum_children_of_kernel_ratio hs aSeq β Nc r hj
    (Real.exp_pos _).le (fun U X X' ↦ stapledBlockKer_ratio_ge hs hb (aSeq j) U X X')
    (Finset.univ.filter (fun c' ↦ parent c' = c)) φ' (fun c' _ ↦ hφ' c') (fun c' _ ↦ hK c')
  refine h.mono ?_
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hx0 : 0 ≤ |aSeq j| * b * (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hb0) (Nat.cast_nonneg _)
  have hsq : Real.exp (-(4 * (|aSeq j| * b) *
        (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ))) ^ 2 =
      Real.exp (-(8 * (|aSeq j| * b * (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ)))) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h1 : 1 - Real.exp (-(8 * (|aSeq j| * b *
      (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ)))) ≤ 1 / 32 := by
    have := Real.add_one_le_exp
      (-(8 * (|aSeq j| * b * (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ))))
    linarith
  have h0 : 0 ≤ 1 - Real.exp (-(8 * (|aSeq j| * b *
      (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ)))) := by
    have hle : Real.exp (-(8 * (|aSeq j| * b *
        (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ)))) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at hle
    linarith
  have hcard' : ((Finset.univ.filter (fun c' ↦ parent c' = c)).card : ℝ) ≤ 16 := by
    exact_mod_cast hcard c
  rw [hsq]
  calc ((Finset.univ.filter (fun c' ↦ parent c' = c)).card : ℝ) *
        ((1 - Real.exp (-(8 * (|aSeq j| * b *
          (Fintype.card (Link4D (scaleBox4D j Nc)) : ℝ))))) * K)
      ≤ 16 * (1 / 32 * K) :=
        mul_le_mul hcard' (mul_le_mul_of_nonneg_right h1 hK0) (mul_nonneg h0 hK0)
          (by norm_num)
    _ = K / 2 := by ring

end

end Aperanton.OneRungMarkovStepAndKernelRatioContraction4D
