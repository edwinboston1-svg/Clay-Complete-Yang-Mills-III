/-
  Aperanton.ZeroSharpnessRungCutsTheLadder4D
  A rung of sharpness zero cuts the ladder. When the kernel of one block step has sharpness
  zero, the ladder's weight is a factor that reads the levels above the rung times a factor
  that reads the levels at and below it; the conditional mean over the links above the rung
  does not read the coarsest field nor the lower links. So every level block at that rung,
  and at every level below it, is constant, and the rung statement holds there with the
  factor zero.
-/
import Aperanton.PinnedBlockOscillationAlongTheRungs4D

/-!
# A rung of sharpness zero cuts the ladder

## What it binds

The ladder of `r` block steps over a coarsest box with the weight `iterTrajBoltzmann` (Wilson's
weight at the finest level times the kernels `stapledBlockKer` of the block steps, the step
`i` with the sharpness `aSeq i`), the conditional mean over the ladder's links above a level
`trajCondExpect`, the level block `levelBlock` and the oscillation `OscLe` of root 971, the
pinned block `pinnedBlock` of root 970.

## What the module proves

* `ZSR1` (`trajLevelConfig_patch_levelAbove_of_le`,
  `trajLevelConfig_patch_levelAbove_of_lt`,
  `iterTrajBoltzmann_patch_levelAbove_proportional`). THE WEIGHT FACTORS AT THE RUNG. With the
  links above the level `j₀` patched from `u`: a level at or below `j₀` is read from the
  trajectory alone, a level above `j₀` from `u` alone. So when `aSeq j₀ = 0` and `j₀ < r`, for
  any two pairs (coarsest field, trajectory) there is `k > 0` with
  `weight(V, patch u ω) = k · weight(V', patch u ω')` at every `u`.
* `ZSR2` (`levelBlock_eq_of_zero_sharpness`, `levelBlock_oscLe_zero_of_zero_sharpness`,
  `softRung_of_zero_sharpness`). THE CUT. When `aSeq j₀ = 0` and `j₀ < r`, the level block at
  the level `j₀` of every function of the finest configuration takes one value at all
  coarsest fields and trajectories: its oscillation is `0`. So the rung statement of root 971
  holds at that rung with the factor `0`, and with it the soft rung statement (the factor
  `1 / 2`): FROM nothing.
* `ZSR3` (`levelBlock_eq_of_zero_sharpness_above`, `pinnedBlock_eq_of_zero_sharpness_rung`).
  BELOW THE CUT. For a continuous function, the level block at every level `j ≤ j₀` is
  constant as well, and so is the pinned block: one rung of sharpness zero anywhere in the
  ladder makes the pinned block of every continuous function constant in the coarsest field.

## How it meets the other roots

It is the bed of Task X1-b of the plan of the seven statements (the soft rung statement):
the case of the factor `0`. Root 970's bed `pinnedBlock_zero_sharpness_eq_ymExpect4D` (every
sharpness zero) is the case of all rungs; here one rung is enough. It also reads the two
numbers of root 970 against each other: the sharpness sequences of the two ladders are free
there, and with one sharpness zero the oscillation of the pinned block is `0`, so the bound
of root 970 is the mismatch of the centres alone. The count read from root 961 stays seven.

## Its strength

Every statement of the module has no hypothesis beyond the ones it names (`aSeq j₀ = 0`,
`j₀ < r`, and continuity in `ZSR3`). The soft rung statement at a positive sharpness is not a
statement of this module.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function, every coupling, every coarsest box with nonzero sides, every number of
block steps, every sharpness sequence with one zero below `r`.
-/

set_option autoImplicit false

namespace Aperanton.ZeroSharpnessRungCutsTheLadder4D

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

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`ZSR1`). The weight factors at the rung -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`ZSR1` (`trajLevelConfig_patch_levelAbove_of_le`).** With the links above the level `j₀`
    patched, a level at or below `j₀` is read from the trajectory alone. -/
theorem trajLevelConfig_patch_levelAbove_of_le {Nc : Fin 4 → ℕ} {r : ℕ} (j₀ : ℕ)
    (V : Link4D Nc → G) (u : Subtype (levelAbovePred Nc r j₀) → G)
    (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r), k ≤ j₀ →
      trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) k hk =
        trajLevelConfig V ω k hk
  | 0, _, _ => rfl
  | m + 1, hk, hkj => by
      funext e
      change patchTraj (levelAbovePred Nc r j₀) u ω ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩ =
        ω ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩
      refine patchTraj_of_neg (levelAbovePred Nc r j₀) u ω ?_
      change ¬ (j₀ ≤ m)
      omega

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`ZSR1` (`trajLevelConfig_patch_levelAbove_of_lt`).** With the links above the level `j₀`
    patched, a level above `j₀` is read from the patched values alone. -/
theorem trajLevelConfig_patch_levelAbove_of_lt {Nc : Fin 4 → ℕ} {r : ℕ} (j₀ : ℕ)
    (V V' : Link4D Nc → G) (u : Subtype (levelAbovePred Nc r j₀) → G)
    (ω ω' : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r), j₀ < k →
      trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) k hk =
        trajLevelConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω') k hk
  | 0, _, hjk => absurd hjk (Nat.not_lt_zero j₀)
  | m + 1, hk, hjk => by
      funext e
      have hpos : levelAbovePred Nc r j₀ ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩ := by
        change j₀ ≤ m
        omega
      change patchTraj (levelAbovePred Nc r j₀) u ω ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩ =
        patchTraj (levelAbovePred Nc r j₀) u ω' ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩
      rw [patchTraj_of_pos (levelAbovePred Nc r j₀) u ω hpos,
        patchTraj_of_pos (levelAbovePred Nc r j₀) u ω' hpos]

/-- **`ZSR1` (`iterTrajBoltzmann_patch_levelAbove_proportional`).** THE WEIGHT FACTORS AT A
    RUNG OF SHARPNESS ZERO: for any two pairs (coarsest field, trajectory) the ladder's
    weights with the links above the rung patched from `u` are proportional, with one
    positive constant for every `u`. -/
theorem iterTrajBoltzmann_patch_levelAbove_proportional {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) (ha : aSeq j₀ = 0) (V V' : Link4D Nc → G)
    (ω ω' : TrajLink4D Nc r → G) :
    ∃ k : ℝ, 0 < k ∧ ∀ u : Subtype (levelAbovePred Nc r j₀) → G,
      iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω) =
        k * iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j₀) u ω') := by
  -- the kernel of the step `i` at a pair
  let f : (Link4D Nc → G) → (TrajLink4D Nc r → G) → Fin r → ℝ := fun W η i ↦
    stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s (aSeq i.1)
      (trajLevelConfig W η (i.1 + 1) i.isLt) (trajLevelConfig W η i.1 i.isLt.le)
  have hf_pos : ∀ W η i, 0 < f W η i := fun W η i ↦ stapledBlockKer_pos G hs (aSeq i.1) _ _
  -- the product of the kernels below the rung, and of the kernels at and above it
  let c : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ := fun W η ↦
    ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < j₀), f W η i
  let d : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ := fun W η ↦
    ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < j₀), f W η i
  have hc_pos : ∀ W η, 0 < c W η := fun W η ↦ Finset.prod_pos fun i _ ↦ hf_pos W η i
  have hB : ∀ W η, iterTrajBoltzmann G s aSeq β Nc r W η =
      wilsonBoltzmann4D s β (trajTopConfig W η) * (c W η * d W η) := by
    intro W η
    have hsplit : c W η * d W η = ∏ i : Fin r, f W η i :=
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ i.1 < j₀)
        (fun i ↦ f W η i)
    rw [hsplit]
    rfl
  refine ⟨c V ω / c V' ω', div_pos (hc_pos V ω) (hc_pos V' ω'), fun u ↦ ?_⟩
  -- the lower kernels do not read the patch
  have hc_eq : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      c W (patchTraj (levelAbovePred Nc r j₀) u η) = c W η := by
    intro W η
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i.1 < j₀ := (Finset.mem_filter.mp hi).2
    change stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig W (patchTraj (levelAbovePred Nc r j₀) u η) (i.1 + 1) i.isLt)
        (trajLevelConfig W (patchTraj (levelAbovePred Nc r j₀) u η) i.1 i.isLt.le) =
      stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1) (trajLevelConfig W η (i.1 + 1) i.isLt)
        (trajLevelConfig W η i.1 i.isLt.le)
    rw [trajLevelConfig_patch_levelAbove_of_le j₀ W u η (i.1 + 1) i.isLt (by omega),
      trajLevelConfig_patch_levelAbove_of_le j₀ W u η i.1 i.isLt.le (by omega)]
  -- the kernels at and above the rung do not read the pair
  have hd_eq : d V (patchTraj (levelAbovePred Nc r j₀) u ω) =
      d V' (patchTraj (levelAbovePred Nc r j₀) u ω') := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : ¬ i.1 < j₀ := (Finset.mem_filter.mp hi).2
    change stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) (i.1 + 1) i.isLt)
        (trajLevelConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) i.1 i.isLt.le) =
      stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s
        (aSeq i.1)
        (trajLevelConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω') (i.1 + 1) i.isLt)
        (trajLevelConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω') i.1 i.isLt.le)
    by_cases hij : i.1 = j₀
    · have ha' : aSeq i.1 = 0 := by rw [hij]; exact ha
      rw [ha', stapledBlockKer_zero, stapledBlockKer_zero]
    · rw [trajLevelConfig_patch_levelAbove_of_lt j₀ V V' u ω ω' (i.1 + 1) i.isLt (by omega),
        trajLevelConfig_patch_levelAbove_of_lt j₀ V V' u ω ω' i.1 i.isLt.le (by omega)]
  -- the finest level is read from the patch
  have htop : trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) =
      trajTopConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω') :=
    trajLevelConfig_patch_levelAbove_of_lt j₀ V V' u ω ω' r le_rfl hj
  rw [hB, hB, hc_eq V ω, hc_eq V' ω', hd_eq, htop]
  have hc' := (hc_pos V' ω').ne'
  field_simp

/-! ## Section 2 (`ZSR2`). The cut -/

/-- **`ZSR2` (`levelBlock_eq_of_zero_sharpness`).** THE CUT: at a rung of sharpness zero the
    level block of every function of the finest configuration takes one value at all
    coarsest fields and trajectories. -/
theorem levelBlock_eq_of_zero_sharpness {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) (ha : aSeq j₀ = 0) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V V' : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r j₀ φ V ω = levelBlock s aSeq β Nc r j₀ φ V' ω' := by
  obtain ⟨k, hk, hprop⟩ :=
    iterTrajBoltzmann_patch_levelAbove_proportional hs aSeq β Nc r hj ha V V' ω ω'
  have htop : ∀ u : Subtype (levelAbovePred Nc r j₀) → G,
      trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω) =
        trajTopConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω') := fun u ↦
    trajLevelConfig_patch_levelAbove_of_lt j₀ V V' u ω ω' r le_rfl hj
  have hnum : (fun u : Subtype (levelAbovePred Nc r j₀) → G ↦
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω) *
          φ (trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω))) =
      fun u ↦ k * (iterTrajBoltzmann G s aSeq β Nc r V'
          (patchTraj (levelAbovePred Nc r j₀) u ω') *
        φ (trajTopConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω'))) := by
    funext u
    rw [hprop u, htop u]
    ring
  have hden : (fun u : Subtype (levelAbovePred Nc r j₀) → G ↦
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω)) =
      fun u ↦ k * iterTrajBoltzmann G s aSeq β Nc r V'
        (patchTraj (levelAbovePred Nc r j₀) u ω') := funext hprop
  change (∫ u : Subtype (levelAbovePred Nc r j₀) → G,
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω) *
          φ (trajTopConfig V (patchTraj (levelAbovePred Nc r j₀) u ω))
        ∂(trajSetHaar G Nc r (levelAbovePred Nc r j₀))) /
      (∫ u : Subtype (levelAbovePred Nc r j₀) → G,
        iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (levelAbovePred Nc r j₀) u ω)
        ∂(trajSetHaar G Nc r (levelAbovePred Nc r j₀))) =
    (∫ u : Subtype (levelAbovePred Nc r j₀) → G,
        iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j₀) u ω') *
          φ (trajTopConfig V' (patchTraj (levelAbovePred Nc r j₀) u ω'))
        ∂(trajSetHaar G Nc r (levelAbovePred Nc r j₀))) /
      (∫ u : Subtype (levelAbovePred Nc r j₀) → G,
        iterTrajBoltzmann G s aSeq β Nc r V' (patchTraj (levelAbovePred Nc r j₀) u ω')
        ∂(trajSetHaar G Nc r (levelAbovePred Nc r j₀)))
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hk.ne']

/-- **`ZSR2` (`levelBlock_oscLe_zero_of_zero_sharpness`).** At a rung of sharpness zero every
    level block has oscillation `0`. -/
theorem levelBlock_oscLe_zero_of_zero_sharpness {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) (ha : aSeq j₀ = 0) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    OscLe (levelBlock s aSeq β Nc r j₀ φ) 0 := by
  intro V ω V' ω'
  rw [levelBlock_eq_of_zero_sharpness hs aSeq β Nc r hj ha φ V V' ω ω', sub_self]

/-- **`ZSR2` (`softRung_of_zero_sharpness`).** THE SOFT RUNG STATEMENT AT A RUNG OF SHARPNESS
    ZERO, FROM NOTHING: for cells at the level `j₀` and every `K ≥ 0`, the level blocks at
    `j₀` have oscillation at most `K / 2` (in fact `0`), whatever the level blocks at
    `j₀ + 1` are. -/
theorem softRung_of_zero_sharpness {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) (ha : aSeq j₀ = 0) {ι : Type*}
    (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ) {K : ℝ} (hK : 0 ≤ K) (c : ι) :
    OscLe (levelBlock s aSeq β Nc r j₀ (φ c)) (K / 2) :=
  (levelBlock_oscLe_zero_of_zero_sharpness hs aSeq β Nc r hj ha (φ c)).mono (by positivity)

/-! ## Section 3 (`ZSR3`). Below the cut -/

/-- **`ZSR3` (`levelBlock_eq_of_zero_sharpness_above`).** BELOW THE CUT: for a continuous
    function, the level block at every level `j ≤ j₀` takes one value at all coarsest fields
    and trajectories when the rung `j₀ < r` has sharpness zero. -/
theorem levelBlock_eq_of_zero_sharpness_above {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j j₀ : ℕ}
    (hjj : j ≤ j₀) (hj : j₀ < r) (ha : aSeq j₀ = 0)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (V V' : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r j φ V ω = levelBlock s aSeq β Nc r j φ V' ω' := by
  have hsub : ∀ q : TrajLink4D Nc r,
      levelAbovePred Nc r j₀ q → levelAbovePred Nc r j q :=
    fun q hq ↦ le_trans hjj (show j₀ ≤ q.1.1 from hq)
  have hval : ∀ (W : Link4D Nc → G) (η : TrajLink4D Nc r → G),
      levelBlock s aSeq β Nc r j φ W η = levelBlock s aSeq β Nc r j₀ φ V ω := by
    intro W η
    have hΨ : Continuous (fun η' : TrajLink4D Nc r → G ↦ φ (trajTopConfig W η')) :=
      hφ.comp (continuous_trajTopConfig G W)
    have htower := trajCondExpect_tower G hs aSeq β Nc r (levelAbovePred Nc r j₀)
      (levelAbovePred Nc r j) hsub W hΨ η
    have hinner : (trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r j₀)
        (fun η' ↦ φ (trajTopConfig W η')) W) =
        fun _ ↦ levelBlock s aSeq β Nc r j₀ φ V ω := by
      funext η'
      exact levelBlock_eq_of_zero_sharpness hs aSeq β Nc r hj ha φ W V η' ω
    rw [hinner, trajCondExpect_const G hs aSeq β Nc r (levelAbovePred Nc r j) W η] at htower
    exact htower.symm
  rw [hval V ω, hval V' ω']

/-- **`ZSR3` (`pinnedBlock_eq_of_zero_sharpness_rung`).** ONE RUNG OF SHARPNESS ZERO MAKES
    THE PINNED BLOCK CONSTANT: for a continuous function and a rung `j₀ < r` with
    `aSeq j₀ = 0`, the pinned block takes one value at all coarsest fields. -/
theorem pinnedBlock_eq_of_zero_sharpness_rung {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {j₀ : ℕ}
    (hj : j₀ < r) (ha : aSeq j₀ = 0)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (V V' : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ V = pinnedBlock s aSeq β Nc r φ V' := by
  have hω : Nonempty (TrajLink4D Nc r → G) := ⟨fun _ ↦ 1⟩
  obtain ⟨ω⟩ := hω
  rw [pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V ω,
    pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V' ω]
  exact levelBlock_eq_of_zero_sharpness_above hs aSeq β Nc r (Nat.zero_le j₀) hj ha hφ
    V V' ω ω

end

end Aperanton.ZeroSharpnessRungCutsTheLadder4D
