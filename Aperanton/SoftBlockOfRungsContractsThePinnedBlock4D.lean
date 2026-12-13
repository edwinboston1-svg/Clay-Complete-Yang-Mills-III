/-
  Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
  A block of soft rungs at the bottom of the ladder contracts the pinned block, with no
  hypothesis on the weight above the block. For `2 ≤ J ≤ r` and sharpness at most `amax` at the
  rungs `1` to `J - 1` with `1152 (1 - exp (-(8 amax b))) < 1` (it holds at
  `amax b < 1 / 9216`), the level block at the level `0` of every continuous function has
  oscillation at most `(1 - softLam ^ 2)` times the oscillation of its level block at `J`.
  The threshold of the sharpness is one number: it reads neither the size of a box nor the
  level. The sharpness of the rung `0` is free.
-/
import Aperanton.OneRungMarkovStepAndKernelRatioContraction4D
import Aperanton.DobrushinMeasure
import Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

/-!
# A block of soft rungs contracts the pinned block

## What it binds

The ladder of `r` block steps over a coarsest box with the weight `iterTrajBoltzmann` (Wilson's
weight at the finest level times the kernels `stapledBlockKer` of the block steps), the
conditional mean over a set of the ladder's links `trajCondExpect` with its product rule
`iterTrajExpect_mul_trajCondExpect_eq`, the level block `levelBlock`, the oscillation `OscLe`
and the pinned block `pinnedBlock` of roots 970 and 971, the Markov property of root 974, and
the strong-coupling covariance bound of a plaquette weight over a compact spin space,
`Aperanton.Measure.cov_le_factor`.

## What the module proves

* `SBR1` (`lowPred`, `linkFactor`, `linkPlaq`, `linkFactor_congr`,
  `iterTrajBoltzmann_eq_bot_low_up`, `iterTrajBoltzmann_patch_low_eq`). THE WEIGHT AT A CUT
  BELOW `J`. The low links are the ladder's links of the levels `1` to `J - 1`. The ladder's
  weight is Wilson's weight at the finest level, times the kernel of the lowest step, times the
  product over the low links of their kernel factors, times the kernels of the rungs at and
  above `J`; with the low links patched from `u` the first and the last factor do not read `u`.
* `SBR2` (`card_filter_fineBlock_pair_le`, `card_filter_link_reading_block_le`,
  `card_lowPlaq_le`, `card_readers_le`). THE COUNTS OF ONE BLOCK STEP. The kernel factor of a
  link reads the link and at most 128 links of the next level; a link is read by its own
  factor and by at most 8 factors of the level below.
* `SBR3` (`lowWeight_factorWeight`, `card_lowPlaqFamily_containing_le`,
  `rangeOne_lowPlaqFamily`, `lowWeight_eq_lowTilt_mul`, `lowTilt_update_of_not_top`). THE LOW
  SYSTEM IS A PLAQUETTE WEIGHT. At a fixed upper configuration the product of the kernel
  factors of the low links is a plaquette weight in the sense of `Aperanton.Measure.FactorWeight`
  with factors between `exp (-(2 amax b))` and `exp (2 amax b)`, plaquettes of at most 129
  links, at most 9 plaquettes on a link, and plaquettes that join links of one level or of two
  consecutive levels. The weight at another upper configuration is this one times a tilt that
  reads the links of the level `J - 1` alone.
* `SBR4` (`lowLik`, `lowLik_bounds`, `lowLik_flat`, `softAlpha`, `softErr`). THE LIKELIHOOD OF
  THE COARSEST FIELD IS FLAT IN THE LEVEL `J`. The likelihood of a coarsest field `V` at an
  upper configuration is the mean of the kernel of the lowest step under the low system. At
  two upper configurations the likelihoods of one `V` differ by at most
  `softErr = N D α ^ (J - 2) / (1 - α)`, `α = softAlpha amax b = 1152 (1 - exp (-(8 amax b)))`,
  `N` the number of links of the level `J - 1`, `D` the number of links of the level `1` times
  the oscillation of the kernel of the lowest step.
* `SBR5` (`botRatio`, `iterTrajBoltzmann_eq_mul_botRatio`, `lowRho`, `lowRho_eq`,
  `lowRho_congr`, `lowRho_flat`). THE CHANGE OF THE COARSEST FIELD. The ladder's weight at a
  coarsest field `Vo` is its weight at `Vb` times the ratio of the kernel of the lowest step.
  The conditional mean of that ratio over the low links is the ratio of the two likelihoods; it
  reads the levels up to `J` alone, and its values at two upper configurations are within the
  factor `softLam = (m / (m + softErr)) ^ 2`, `m` the lower bound of the kernel of the lowest
  step.
* `SBR6` (`softBlock_pinnedBlock_sub_le`, `levelBlock_zero_oscLe_of_softBlock`,
  `softBlock_cells_oscLe`). THE SOFT BLOCK. For `2 ≤ J ≤ r`, sharpness at most `amax` at the
  rungs `1` to `J - 1`, `softAlpha amax b < 1`, and a continuous function `φ`: FROM the
  oscillation at most `K` of the level block at `J`, the level block at `0` has oscillation at
  most `(1 - softLam ^ 2) K`. Base cells that are each the sum of at most `D` cells of the
  level `J` have level blocks at `0` of oscillation at most `D (1 - softLam ^ 2) K`.
* `SBR7` (`levelBlock_oscLe_of_rungs_above`, `prod_Ico_two_regimes_le`,
  `levelBlock_oscLe_of_softBlock_and_stiff_rungs`, `BaseCellsOscHyp`, `SoftBlockRungsHyp`,
  `baseCellsOsc_of_softBlockRungs`, `baseCellsOsc_of_threeRegimeRungs`,
  `unboundedCold_of_baseCells_osc`). THE SOFT BLOCK UNDER THE RUNGS ABOVE IT, AND THE WALK.
  With the rung statement of factor `1 + ε j` at the stiff rungs `J ≤ j < r` and at most `n_x`
  other rungs `J ≤ j < r`, the base cells have level blocks at `0` of oscillation at most
  `D (1 - softLam ^ 2) K_fine 16 ^ n_x exp (Σ ε j)`. The walk to unbounded cold is stated FROM
  base cells of bounded oscillation and the mismatch of the two boxes; such base cells come
  FROM the bundle with a soft block, or FROM the three regimes of root 971.

## How it meets the other roots

Root 974 bounds one rung on the total oscillation with a factor that reads the number of links
of the level. This module reads a block of rungs at once: the change of the coarsest field
reaches the level `J` through the likelihood alone, and the likelihood is the mean of an
observable of the level `1` under a product of normalized kernels, whose dependence on the
level `J` decays as `α ^ (J - 2)` by the covariance bound of a plaquette weight. The weight
above the level `J` enters nowhere. In the bundle `SoftBlockRungsHyp` the rungs below `J`
carry no rung statement: they are read through the sharpness. The walk of root 971 is
recovered by `baseCellsOsc_of_threeRegimeRungs`. The count read from root 961 stays seven.

## Its strength

`SBR1` to `SBR6` have no hypothesis beyond the ones they name: continuity, `|s| ≤ b`,
`2 ≤ J ≤ r`, the bound `amax` of the sharpness at the rungs `1` to `J - 1`,
`softAlpha amax b < 1`. The constant `softLam` reads the coarsest box, `J`, `amax`, `b` and the
sharpness of the rung `0`; it reads no level above `J`. In `SBR7` the statement of the stiff
rungs above `J` and the mismatch of the two boxes are hypotheses; no statement of the module
derives one of them.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function bounded by `b`, every coupling, every coarsest box with nonzero sides,
every number of block steps `r ≥ 2`, every `J` with `2 ≤ J ≤ r`, every sharpness sequence with
`|a_i| ≤ amax` at `1 ≤ i < J`; the walk for compact connected simple Lie groups with the
plaquette function of the carrier.
-/

set_option autoImplicit false

namespace Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D
open Aperanton.OneRungMarkovStepAndKernelRatioContraction4D

noncomputable section

/-! ## Section 1 (`SBR1`). The low links, the kernel factor of a link and its plaquette -/

section LowLinks

/-- A product over `Fin (n + 1)` of the members below a bound `J ≤ n + 1` is the member `0`
    times the product of the shifted members. -/
theorem fin_prod_shift (n : ℕ) (B : Fin (n + 1) → ℝ) (J : ℕ) (hJ1 : 1 ≤ J) (hJ : J ≤ n + 1) :
    ∏ i : Fin (n + 1), (if i.1 < J then B i else 1) =
      B 0 * ∏ j : Fin (n + 1),
        (if h : j.1 + 1 < J then B ⟨j.1 + 1, lt_of_lt_of_le h hJ⟩ else 1) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun j : Fin (n + 1) ↦
    (if h : j.1 + 1 < J then B ⟨j.1 + 1, lt_of_lt_of_le h hJ⟩ else 1))]
  have h0 : (if ((0 : Fin (n + 1)) : ℕ) < J then B 0 else 1) = B 0 := by
    rw [ite_eq_left]
    exact hJ1
  have hlast : (if h : (Fin.last n).1 + 1 < J then
      B ⟨(Fin.last n).1 + 1, lt_of_lt_of_le h hJ⟩ else 1) = 1 := by
    rw [dite_eq_right]
    rw [Fin.val_last]
    omega
  rw [h0, hlast, mul_one]
  congr 1

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The low links of the ladder at the cut `J`: the links of the levels `1` to `J - 1`. -/
def lowPred (Nc : Fin 4 → ℕ) (r J : ℕ) (q : TrajLink4D Nc r) : Prop := q.1.1 + 1 < J

instance instDecidablePredLowPred (Nc : Fin 4 → ℕ) (r J : ℕ) :
    DecidablePred (lowPred Nc r J) :=
  fun q ↦ inferInstanceAs (Decidable (q.1.1 + 1 < J))

/-- The type of the low links at the cut `J`. -/
abbrev LowLink (Nc : Fin 4 → ℕ) (r J : ℕ) : Type := Subtype (lowPred Nc r J)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- An update of one patched value is the update of the patch at that link. -/
theorem patchTraj_update {Nc : Fin 4 → ℕ} {r : ℕ} (P : TrajLink4D Nc r → Prop)
    [DecidablePred P] (u : Subtype P → G) (ω : TrajLink4D Nc r → G) (t : Subtype P) (g : G) :
    patchTraj P (Function.update u t g) ω = Function.update (patchTraj P u ω) t.1 g := by
  funext x
  by_cases hx : x = t.1
  · subst hx
    rw [Function.update_self, patchTraj_of_pos P _ ω t.2]
    exact Function.update_self ..
  · rw [Function.update_of_ne hx]
    by_cases hP : P x
    · rw [patchTraj_of_pos P _ ω hP, patchTraj_of_pos P u ω hP, Function.update_of_ne]
      intro h
      exact hx (congrArg Subtype.val h)
    · rw [patchTraj_of_neg P _ ω hP, patchTraj_of_neg P u ω hP]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- With the low links patched, a level at or above the cut is read from the trajectory. -/
theorem trajLevelConfig_patch_low_of_ge {Nc : Fin 4 → ℕ} {r : ℕ} (J : ℕ)
    (V : Link4D Nc → G) (u : LowLink Nc r J → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r), J ≤ k →
      trajLevelConfig V (patchTraj (lowPred Nc r J) u ω) k hk = trajLevelConfig V ω k hk
  | 0, _, _ => rfl
  | m + 1, hk, hJk => by
      funext e
      change patchTraj (lowPred Nc r J) u ω ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩ =
        ω ⟨⟨m, Nat.lt_of_succ_le hk⟩, e⟩
      refine patchTraj_of_neg (lowPred Nc r J) u ω ?_
      change ¬ (m + 1 < J)
      omega

/-- The kernel factor of a link `q` of the trajectory below the finest level: the stapled
    link kernel of the block step above `q`, at the configuration of the next level and the
    value at `q`. -/
def linkFactor (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (η : TrajLink4D Nc r → G) (q : TrajLink4D Nc r) (h : q.1.1 + 1 < r) : ℝ :=
  stapledLinkKer G (Nf := scaleBox4D (q.1.1 + 1 + 1) Nc) (Nc := scaleBox4D (q.1.1 + 1) Nc) s
    (aSeq (q.1.1 + 1)) (fun e ↦ η ⟨⟨q.1.1 + 1, h⟩, e⟩) q.2 (η q)

/-- The links that the kernel factor of `q` reads: `q` and the links of the next level whose
    block is one of the two blocks of `q`. -/
def linkPlaq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (q : TrajLink4D Nc r)
    (h : q.1.1 + 1 < r) : Finset (TrajLink4D Nc r) :=
  insert q ((Finset.univ.filter (fun e : Link4D (scaleBox4D (q.1.1 + 1 + 1) Nc) ↦
      fineBlock4D (Nc := scaleBox4D (q.1.1 + 1) Nc) (Nf := scaleBox4D (q.1.1 + 1 + 1) Nc)
        (fun _ ↦ rfl) e.1 = q.2.1 ∨
      fineBlock4D (Nc := scaleBox4D (q.1.1 + 1) Nc) (Nf := scaleBox4D (q.1.1 + 1 + 1) Nc)
        (fun _ ↦ rfl) e.1 = shiftSite4D q.2.1 q.2.2)).image
    (fun e ↦ (⟨⟨q.1.1 + 1, h⟩, e⟩ : TrajLink4D Nc r)))

omit [T2Space G] [SecondCountableTopology G] in
/-- The kernel factor of `q` reads the trajectory on the links of `linkPlaq` alone. -/
theorem linkFactor_congr (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {η₁ η₂ : TrajLink4D Nc r → G} (q : TrajLink4D Nc r) (h : q.1.1 + 1 < r)
    (hη : ∀ x ∈ linkPlaq Nc r q h, η₁ x = η₂ x) :
    linkFactor s aSeq Nc r η₁ q h = linkFactor s aSeq Nc r η₂ q h := by
  unfold linkFactor
  have hq : η₁ q = η₂ q := hη q (Finset.mem_insert_self _ _)
  rw [hq]
  exact (stapledLinkKer_congr_pair G (Nc := scaleBox4D (q.1.1 + 1) Nc)
    (Nf := scaleBox4D (q.1.1 + 1 + 1) Nc) (fun _ ↦ rfl) s (aSeq (q.1.1 + 1)) q.2
    (fun e he ↦ hη _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))) (η₂ q)).2.2

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A link of `linkPlaq q` is `q` or a link of the next level. -/
theorem level_of_mem_linkPlaq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (q : TrajLink4D Nc r) (h : q.1.1 + 1 < r) {x : TrajLink4D Nc r}
    (hx : x ∈ linkPlaq Nc r q h) : x = q ∨ x.1.1 = q.1.1 + 1 := by
  unfold linkPlaq at hx
  rcases Finset.mem_insert.mp hx with hxq | hxi
  · exact Or.inl hxq
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxi
    exact Or.inr rfl

end LowLinks

/-! ## Section 1 (`SBR1`, continued). The weight at a cut below `J` -/

section WeightAtTheCut

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The kernel of the lowest block step at a trajectory: from the level `1` to the coarsest
    field. -/
def botKer (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (hr : 0 < r) (V : Link4D Nc → G) (η : TrajLink4D Nc r → G) : ℝ :=
  stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0)
    (fun e ↦ η ⟨⟨0, hr⟩, e⟩) V

/-- The product of the kernel factors of the low links at the cut `J`. -/
def lowFactorProd (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ : J ≤ r) (η : TrajLink4D Nc r → G) : ℝ :=
  ∏ q : LowLink Nc r J, linkFactor s aSeq Nc r η q.1 (lt_of_lt_of_le q.2 hJ)

/-- The product of the kernels of the block steps at and above the cut `J`. -/
def upKerProd (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (V : Link4D Nc → G) (η : TrajLink4D Nc r → G) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬ i.1 < J),
    stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s (aSeq i.1)
      (trajLevelConfig V η (i.1 + 1) i.isLt) (trajLevelConfig V η i.1 i.isLt.le)

omit [T2Space G] [SecondCountableTopology G] in
/-- THE WEIGHT OF THE LADDER AT A CUT `1 ≤ J ≤ r`: Wilson's weight at the finest level, times
    the kernel of the lowest step, times the kernel factors of the low links, times the
    kernels of the steps at and above the cut. -/
theorem iterTrajBoltzmann_eq_bot_low_up {s : G → ℝ} (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ1 : 1 ≤ J) (hJ : J ≤ r)
    (V : Link4D Nc → G) (η : TrajLink4D Nc r → G) :
    iterTrajBoltzmann G s aSeq β Nc r V η =
      wilsonBoltzmann4D s β (trajTopConfig V η) *
        (botKer s aSeq Nc r (lt_of_lt_of_le hJ1 hJ) V η * lowFactorProd s aSeq Nc r J hJ η *
          upKerProd s aSeq Nc r J V η) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let B : Fin (n + 1) → ℝ := fun i ↦
    stapledBlockKer G (Nf := scaleBox4D (i.1 + 1) Nc) (Nc := scaleBox4D i.1 Nc) s (aSeq i.1)
      (trajLevelConfig V η (i.1 + 1) i.isLt) (trajLevelConfig V η i.1 i.isLt.le)
  have hB : iterTrajBoltzmann G s aSeq β Nc (n + 1) V η =
      wilsonBoltzmann4D s β (trajTopConfig V η) * ∏ i : Fin (n + 1), B i := rfl
  have hsplit : (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < J), B i) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i.1 < J), B i =
      ∏ i : Fin (n + 1), B i :=
    Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i.1 < J) B
  have hlowB : ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < J), B i =
      B 0 * ∏ j : Fin (n + 1),
        (if h : j.1 + 1 < J then B ⟨j.1 + 1, lt_of_lt_of_le h hJ⟩ else 1) := by
    rw [Finset.prod_filter]
    exact fin_prod_shift n B J hJ1 hJ
  have hlf : lowFactorProd s aSeq Nc (n + 1) J hJ η =
      ∏ j : Fin (n + 1),
        (if h : j.1 + 1 < J then B ⟨j.1 + 1, lt_of_lt_of_le h hJ⟩ else 1) := by
    let LFt : TrajLink4D Nc (n + 1) → ℝ := fun q ↦
      if h : q.1.1 + 1 < J then linkFactor s aSeq Nc (n + 1) η q (lt_of_lt_of_le h hJ) else 1
    have h1 : lowFactorProd s aSeq Nc (n + 1) J hJ η =
        ∏ q : LowLink Nc (n + 1) J, LFt q.1 := by
      unfold lowFactorProd
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      change linkFactor s aSeq Nc (n + 1) η q.1 (lt_of_lt_of_le q.2 hJ) =
        (if h : q.1.1.1 + 1 < J then
          linkFactor s aSeq Nc (n + 1) η q.1 (lt_of_lt_of_le h hJ) else 1)
      rw [dite_eq_left (show q.1.1.1 + 1 < J from q.2)]
    have h2 : ∏ q : LowLink Nc (n + 1) J, LFt q.1 =
        ∏ q ∈ Finset.univ.filter (lowPred Nc (n + 1) J), LFt q :=
      (Finset.prod_subtype (Finset.univ.filter (lowPred Nc (n + 1) J))
        (fun x ↦ by simp) LFt).symm
    have h3 : ∏ q ∈ Finset.univ.filter (lowPred Nc (n + 1) J), LFt q =
        ∏ q : TrajLink4D Nc (n + 1), LFt q := by
      refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      have hnot : ¬ (q.1.1 + 1 < J) := fun h ↦
        hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right hnot
    have h4 : ∏ q : TrajLink4D Nc (n + 1), LFt q =
        ∏ j : Fin (n + 1), ∏ ℓ : Link4D (scaleBox4D (j.1 + 1) Nc), LFt ⟨j, ℓ⟩ :=
      Fintype.prod_sigma _
    rw [h1, h2, h3, h4]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : j.1 + 1 < J
    · rw [dite_eq_left h]
      have hl : ∀ ℓ : Link4D (scaleBox4D (j.1 + 1) Nc), LFt ⟨j, ℓ⟩ =
          linkFactor s aSeq Nc (n + 1) η ⟨j, ℓ⟩ (lt_of_lt_of_le h hJ) :=
        fun ℓ ↦ dite_eq_left h
      simp_rw [hl]
      rfl
    · rw [dite_eq_right h]
      have hl : ∀ ℓ : Link4D (scaleBox4D (j.1 + 1) Nc), LFt ⟨j, ℓ⟩ = 1 :=
        fun ℓ ↦ dite_eq_right h
      simp_rw [hl]
      exact Finset.prod_const_one
  have hB0 : B 0 = botKer s aSeq Nc (n + 1) (lt_of_lt_of_le hJ1 hJ) V η := rfl
  rw [hB, ← hsplit, hlowB, hB0, ← hlf]
  rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- THE WEIGHT WITH THE LOW LINKS PATCHED: a number of the pair (coarsest field, trajectory)
    times the kernel of the lowest step times the kernel factors of the low links. -/
theorem iterTrajBoltzmann_patch_low_eq {s : G → ℝ} (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ1 : 1 ≤ J) (hJ : J ≤ r)
    (V : Link4D Nc → G) (u : LowLink Nc r J → G) (ω : TrajLink4D Nc r → G) :
    iterTrajBoltzmann G s aSeq β Nc r V (patchTraj (lowPred Nc r J) u ω) =
      (wilsonBoltzmann4D s β (trajTopConfig V ω) * upKerProd s aSeq Nc r J V ω) *
        (botKer s aSeq Nc r (lt_of_lt_of_le hJ1 hJ) V (patchTraj (lowPred Nc r J) u ω) *
          lowFactorProd s aSeq Nc r J hJ (patchTraj (lowPred Nc r J) u ω)) := by
  have htop : trajTopConfig V (patchTraj (lowPred Nc r J) u ω) = trajTopConfig V ω :=
    trajLevelConfig_patch_low_of_ge J V u ω r le_rfl hJ
  have hup : upKerProd s aSeq Nc r J V (patchTraj (lowPred Nc r J) u ω) =
      upKerProd s aSeq Nc r J V ω := by
    unfold upKerProd
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : ¬ i.1 < J := (Finset.mem_filter.mp hi).2
    rw [trajLevelConfig_patch_low_of_ge J V u ω (i.1 + 1) i.isLt (by omega),
      trajLevelConfig_patch_low_of_ge J V u ω i.1 i.isLt.le (by omega)]
  rw [iterTrajBoltzmann_eq_bot_low_up aSeq β Nc r J hJ1 hJ V, htop, hup]
  ring

end WeightAtTheCut

/-! ## Section 2 (`SBR2`). The counts of one block step -/

section Counts

/-- The shift of a site along an axis is injective. -/
theorem shiftSite4D_left_injective {N : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Site4D N ↦ shiftSite4D x μ) := by
  intro x y h
  funext ν
  have hν : Function.update x μ (x μ + 1) ν = Function.update y μ (y μ + 1) ν :=
    congrFun h ν
  by_cases hνμ : ν = μ
  · subst hνμ
    rw [Function.update_self, Function.update_self] at hν
    exact add_right_cancel hν
  · rw [Function.update_of_ne hνμ, Function.update_of_ne hνμ] at hν
    exact hν

/-- At most 128 fine links have their block among two given blocks. -/
theorem card_filter_fineBlock_pair_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x x' : Site4D Nc) :
    (Finset.univ.filter (fun e : Link4D Nf ↦
      fineBlock4D hNf e.1 = x ∨ fineBlock4D hNf e.1 = x')).card ≤ 128 := by
  let f : Link4D Nf → Bool × (Fin 4 → Bool) × Fin 4 := fun e ↦
    (decide (fineBlock4D hNf e.1 = x), ((blockSiteEquiv hNf).symm e.1).2, e.2)
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun e : Link4D Nf ↦
      fineBlock4D hNf e.1 = x ∨ fineBlock4D hNf e.1 = x')) := by
    intro e he e' he' hf
    have hc := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have hc' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
    have h1 : decide (fineBlock4D hNf e.1 = x) = decide (fineBlock4D hNf e'.1 = x) :=
      (Prod.ext_iff.mp hf).1
    have h2 : ((blockSiteEquiv hNf).symm e.1).2 = ((blockSiteEquiv hNf).symm e'.1).2 :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp hf).2).1
    have h3 : e.2 = e'.2 := (Prod.ext_iff.mp (Prod.ext_iff.mp hf).2).2
    have hiff : fineBlock4D hNf e.1 = x ↔ fineBlock4D hNf e'.1 = x := decide_eq_decide.mp h1
    have hblk : fineBlock4D hNf e.1 = fineBlock4D hNf e'.1 := by
      by_cases hx : fineBlock4D hNf e.1 = x
      · rw [hx, hiff.mp hx]
      · have hx' : ¬ fineBlock4D hNf e'.1 = x := fun h ↦ hx (hiff.mpr h)
        rcases hc with h | h
        · exact absurd h hx
        · rcases hc' with h' | h'
          · exact absurd h' hx'
          · rw [h, h']
    have hsite : e.1 = e'.1 :=
      (blockSiteEquiv hNf).symm.injective (Prod.ext hblk h2)
    exact Prod.ext hsite h3
  calc (Finset.univ.filter (fun e : Link4D Nf ↦
        fineBlock4D hNf e.1 = x ∨ fineBlock4D hNf e.1 = x')).card
      ≤ (Finset.univ : Finset (Bool × (Fin 4 → Bool) × Fin 4)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 128 := by simp

/-- At most 8 links have a given site as their base or as the end of their step. -/
theorem card_filter_link_reading_block_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : Site4D N) :
    (Finset.univ.filter (fun ℓ : Link4D N ↦ x = ℓ.1 ∨ x = shiftSite4D ℓ.1 ℓ.2)).card ≤ 8 := by
  let f : Link4D N → Fin 4 × Bool := fun ℓ ↦ (ℓ.2, decide (x = ℓ.1))
  have hinj : Set.InjOn f ↑(Finset.univ.filter (fun ℓ : Link4D N ↦
      x = ℓ.1 ∨ x = shiftSite4D ℓ.1 ℓ.2)) := by
    intro ℓ hℓ ℓ' hℓ' hf
    have hc := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)).2
    have hc' := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ')).2
    have h1 : ℓ.2 = ℓ'.2 := (Prod.ext_iff.mp hf).1
    have h2 : decide (x = ℓ.1) = decide (x = ℓ'.1) := (Prod.ext_iff.mp hf).2
    have hiff : x = ℓ.1 ↔ x = ℓ'.1 := decide_eq_decide.mp h2
    have hsite : ℓ.1 = ℓ'.1 := by
      by_cases hx : x = ℓ.1
      · rw [← hx, ← hiff.mp hx]
      · have hx' : ¬ x = ℓ'.1 := fun h ↦ hx (hiff.mpr h)
        rcases hc with h | h
        · exact absurd h hx
        · rcases hc' with h' | h'
          · exact absurd h' hx'
          · have hsh : shiftSite4D ℓ.1 ℓ.2 = shiftSite4D ℓ'.1 ℓ.2 := by
              rw [← h, h', h1]
            exact shiftSite4D_left_injective ℓ.2 hsh
    exact Prod.ext hsite h1
  calc (Finset.univ.filter (fun ℓ : Link4D N ↦ x = ℓ.1 ∨ x = shiftSite4D ℓ.1 ℓ.2)).card
      ≤ (Finset.univ : Finset (Fin 4 × Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 8 := by simp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- The stapled link kernel is continuous in the fine configuration and the coarse value. -/
theorem continuous_stapledLinkKer_pair (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun p : (Link4D Nf → G) × G ↦ stapledLinkKer G s a p.1 ℓ p.2 := by
  have hact : Continuous fun p : (Link4D Nf → G) × G ↦ stapledLinkAct s a p.1 ℓ p.2 := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦
        hs.comp (((continuous_stapledPathHolonomy G ℓ η σ).comp continuous_fst).inv.mul
          continuous_snd))
  have hden : Continuous fun p : (Link4D Nf → G) × G ↦ stapledLinkNorm G s a p.1 ℓ :=
    (continuous_stapledLinkNorm G Nf Nc hs a ℓ).comp continuous_fst
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp hact).div hden
    fun p ↦ (stapledLinkNorm_pos G hs a p.1 ℓ).ne'

omit [T2Space G] in
/-- The kernel factor of a link is continuous in the trajectory. -/
theorem continuous_linkFactor {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (q : TrajLink4D Nc r) (h : q.1.1 + 1 < r) :
    Continuous fun η : TrajLink4D Nc r → G ↦ linkFactor s aSeq Nc r η q h := by
  have hf : Continuous fun η : TrajLink4D Nc r → G ↦
      ((fun e : Link4D (scaleBox4D (q.1.1 + 1 + 1) Nc) ↦ η ⟨⟨q.1.1 + 1, h⟩, e⟩), η q) :=
    (continuous_pi fun e ↦
      continuous_apply (⟨⟨q.1.1 + 1, h⟩, e⟩ : TrajLink4D Nc r)).prodMk (continuous_apply q)
  unfold linkFactor
  exact (continuous_stapledLinkKer_pair (scaleBox4D (q.1.1 + 1 + 1) Nc)
    (scaleBox4D (q.1.1 + 1) Nc) hs (aSeq (q.1.1 + 1)) q.2).comp hf

/-- The plaquette of a low link: the low links that its kernel factor reads. -/
def lowPlaq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (q : LowLink Nc r J) : Finset (LowLink Nc r J) :=
  (linkPlaq Nc r q.1 (lt_of_lt_of_le q.2 hJ)).subtype (lowPred Nc r J)

/-- The family of the plaquettes of the low links. -/
def lowPlaqFamily (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) :
    Finset (Finset (LowLink Nc r J)) :=
  Finset.univ.image (lowPlaq Nc r J hJ)

/-- The factor of a plaquette of the low system at the upper configuration `ω`. -/
def lowFactor (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) (ω : TrajLink4D Nc r → G) (p : Finset (LowLink Nc r J))
    (u : LowLink Nc r J → G) : ℝ :=
  ∏ q ∈ Finset.univ.filter (fun q : LowLink Nc r J ↦ lowPlaq Nc r J hJ q = p),
    linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u ω) q.1 (lt_of_lt_of_le q.2 hJ)

/-- The weight of the low system at the upper configuration `ω`: the product of the kernel
    factors of the low links. -/
def lowWeight (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) (ω : TrajLink4D Nc r → G) (u : LowLink Nc r J → G) : ℝ :=
  lowFactorProd s aSeq Nc r J hJ (patchTraj (lowPred Nc r J) u ω)

theorem mem_lowPlaq_self (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (q : LowLink Nc r J) : q ∈ lowPlaq Nc r J hJ q :=
  Finset.mem_subtype.mpr (Finset.mem_insert_self _ _)

theorem level_of_mem_lowPlaq (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    {t q : LowLink Nc r J} (ht : t ∈ lowPlaq Nc r J hJ q) :
    t = q ∨ t.1.1.1 = q.1.1.1 + 1 := by
  rcases level_of_mem_linkPlaq Nc r q.1 _ (Finset.mem_subtype.mp ht) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr h

theorem lowPlaq_injective (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) :
    Function.Injective (lowPlaq Nc r J hJ) := by
  intro q q' h
  have h1 : q ∈ lowPlaq Nc r J hJ q' := by
    rw [← h]
    exact mem_lowPlaq_self Nc r J hJ q
  have h2 : q' ∈ lowPlaq Nc r J hJ q := by
    rw [h]
    exact mem_lowPlaq_self Nc r J hJ q'
  rcases level_of_mem_lowPlaq Nc r J hJ h1 with h1 | h1
  · exact h1
  · rcases level_of_mem_lowPlaq Nc r J hJ h2 with h2 | h2
    · exact h2.symm
    · omega

/-- A plaquette of the low system has at most 129 links. -/
theorem card_lowPlaq_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (q : LowLink Nc r J) : (lowPlaq Nc r J hJ q).card ≤ 129 := by
  unfold lowPlaq
  rw [Finset.card_subtype]
  refine (Finset.card_filter_le _ _).trans ?_
  unfold linkPlaq
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact Finset.card_image_le.trans
    (card_filter_fineBlock_pair_le (Nc := scaleBox4D (q.1.1.1 + 1) Nc)
      (Nf := scaleBox4D (q.1.1.1 + 1 + 1) Nc) (fun _ ↦ rfl) q.1.2.1
      (shiftSite4D q.1.2.1 q.1.2.2))

/-- At most 9 low links have a given low link in their plaquette. -/
theorem card_readers_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (t : LowLink Nc r J) :
    (Finset.univ.filter (fun q : LowLink Nc r J ↦ t ∈ lowPlaq Nc r J hJ q)).card ≤ 9 := by
  obtain ⟨⟨⟨kt, hkt⟩, et⟩, ht⟩ := t
  cases kt with
  | zero =>
    have hsub : Finset.univ.filter (fun q : LowLink Nc r J ↦
        (⟨⟨⟨0, hkt⟩, et⟩, ht⟩ : LowLink Nc r J) ∈ lowPlaq Nc r J hJ q) ⊆
        {(⟨⟨⟨0, hkt⟩, et⟩, ht⟩ : LowLink Nc r J)} := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      rcases level_of_mem_lowPlaq Nc r J hJ hq' with h | h
      · exact Finset.mem_singleton.mpr h.symm
      · exfalso
        change (0 : ℕ) = q.1.1.1 + 1 at h
        omega
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k =>
    have hlow : k + 1 < J := by
      have : k + 1 + 1 < J := ht
      omega
    let Φ : Link4D (scaleBox4D (k + 1) Nc) → LowLink Nc r J := fun ℓ ↦
      ⟨⟨⟨k, by omega⟩, ℓ⟩, hlow⟩
    have hsub : Finset.univ.filter (fun q : LowLink Nc r J ↦
        (⟨⟨⟨k + 1, hkt⟩, et⟩, ht⟩ : LowLink Nc r J) ∈ lowPlaq Nc r J hJ q) ⊆
        insert (⟨⟨⟨k + 1, hkt⟩, et⟩, ht⟩ : LowLink Nc r J)
          ((Finset.univ.filter (fun ℓ : Link4D (scaleBox4D (k + 1) Nc) ↦
            fineBlock4D (Nc := scaleBox4D (k + 1) Nc) (Nf := scaleBox4D (k + 1 + 1) Nc)
              (fun _ ↦ rfl) et.1 = ℓ.1 ∨
            fineBlock4D (Nc := scaleBox4D (k + 1) Nc) (Nf := scaleBox4D (k + 1 + 1) Nc)
              (fun _ ↦ rfl) et.1 = shiftSite4D ℓ.1 ℓ.2)).image Φ) := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hmem : (⟨⟨k + 1, hkt⟩, et⟩ : TrajLink4D Nc r) ∈
          linkPlaq Nc r q.1 (lt_of_lt_of_le q.2 hJ) := Finset.mem_subtype.mp hq'
      unfold linkPlaq at hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h.symm))
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
        have hcond := (Finset.mem_filter.mp he).2
        obtain ⟨⟨⟨kq, hkq⟩, ℓq⟩, hq2⟩ := q
        have hk : kq = k := by
          have := congrArg (fun x : TrajLink4D Nc r ↦ x.1.1) heq
          simpa using this
        subst hk
        have he' : e = et := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        subst he'
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨ℓq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, rfl⟩))
    have h8 := (Finset.card_image_le
      (s := Finset.univ.filter (fun ℓ : Link4D (scaleBox4D (k + 1) Nc) ↦
        fineBlock4D (Nc := scaleBox4D (k + 1) Nc) (Nf := scaleBox4D (k + 1 + 1) Nc)
          (fun _ ↦ rfl) et.1 = ℓ.1 ∨
        fineBlock4D (Nc := scaleBox4D (k + 1) Nc) (Nf := scaleBox4D (k + 1 + 1) Nc)
          (fun _ ↦ rfl) et.1 = shiftSite4D ℓ.1 ℓ.2)) (f := Φ)).trans
      (card_filter_link_reading_block_le
        (fineBlock4D (Nc := scaleBox4D (k + 1) Nc) (Nf := scaleBox4D (k + 1 + 1) Nc)
          (fun _ ↦ rfl) et.1))
    have h9 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

end Counts

/-! ## Section 3 (`SBR3`). The low system is a plaquette weight -/

section FactorWeight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
theorem linkFactor_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (η : TrajLink4D Nc r → G) (q : TrajLink4D Nc r)
    (h : q.1.1 + 1 < r) : 0 < linkFactor s aSeq Nc r η q h :=
  stapledLinkKer_pos G hs _ _ _ _

/-- The factor of a plaquette of the low system lies between `exp (-(2 amax b))` and
    `exp (2 amax b)`. -/
theorem lowFactor_bounds {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) {amax : ℝ}
    (hamax0 : 0 ≤ amax) (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (ω : TrajLink4D Nc r → G) (p : Finset (LowLink Nc r J)) (u : LowLink Nc r J → G) :
    Real.exp (-(2 * (amax * b))) ≤ lowFactor s aSeq Nc r J hJ ω p u ∧
      lowFactor s aSeq Nc r J hJ ω p u ≤ Real.exp (2 * (amax * b)) := by
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hβ : 0 ≤ 2 * (amax * b) := by positivity
  unfold lowFactor
  rcases (Finset.univ.filter
      (fun q : LowLink Nc r J ↦ lowPlaq Nc r J hJ q = p)).eq_empty_or_nonempty with
    hemp | ⟨q₀, hq₀⟩
  · rw [hemp, Finset.prod_empty]
    constructor
    · calc Real.exp (-(2 * (amax * b))) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    · calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (2 * (amax * b)) := Real.exp_le_exp.mpr hβ
  · have hq₀p : lowPlaq Nc r J hJ q₀ = p := (Finset.mem_filter.mp hq₀).2
    have hsing : Finset.univ.filter
        (fun q : LowLink Nc r J ↦ lowPlaq Nc r J hJ q = p) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact lowPlaq_injective Nc r J hJ (h.trans hq₀p.symm)
      · intro h
        rw [h]
        exact hq₀p
    rw [hsing, Finset.prod_singleton]
    have hidx : |aSeq (q₀.1.1.1 + 1)| ≤ amax := hamax _ (by omega) q₀.2
    have h2 := Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D.stapledLinkKer_two_sided G
      hs hb (aSeq (q₀.1.1.1 + 1))
      (fun e ↦ patchTraj (lowPred Nc r J) u ω ⟨⟨q₀.1.1.1 + 1, lt_of_lt_of_le q₀.2 hJ⟩, e⟩)
      q₀.1.2 (patchTraj (lowPred Nc r J) u ω q₀.1)
    have hle : |aSeq (q₀.1.1.1 + 1)| * b ≤ amax * b := mul_le_mul_of_nonneg_right hidx hb0
    unfold linkFactor
    constructor
    · exact le_trans (Real.exp_le_exp.mpr (by linarith)) h2.1
    · exact le_trans h2.2 (Real.exp_le_exp.mpr (by linarith))

/-- THE LOW SYSTEM IS A FACTOR WEIGHT: the weight of the low system at an upper configuration
    is the product over the plaquettes of the low links of factors that read their plaquette
    alone and lie between `exp (-(2 amax b))` and `exp (2 amax b)`. -/
theorem lowWeight_factorWeight {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (ω : TrajLink4D Nc r → G) :
    Aperanton.Measure.FactorWeight (lowWeight s aSeq Nc r J hJ ω) (lowPlaqFamily Nc r J hJ)
      (lowFactor s aSeq Nc r J hJ ω) (2 * (amax * b)) := by
  have hpatch : Continuous (fun u : LowLink Nc r J → G ↦ patchTraj (lowPred Nc r J) u ω) :=
    (continuous_patchTraj_pair G (lowPred Nc r J)).comp
      ((continuous_const : Continuous fun _ : LowLink Nc r J → G ↦ ω).prodMk continuous_id)
  refine ⟨fun u ↦ ?_, fun p _ ↦ ?_, fun p _ t ht u g ↦ ?_,
    fun p _ u ↦ (lowFactor_bounds hs hb aSeq Nc r J hJ hamax0 hamax ω p u).1,
    fun p _ u ↦ (lowFactor_bounds hs hb aSeq Nc r J hJ hamax0 hamax ω p u).2⟩
  · unfold lowWeight lowFactorProd
    exact (Finset.prod_fiberwise_of_maps_to (g := lowPlaq Nc r J hJ)
      (t := lowPlaqFamily Nc r J hJ)
      (fun q _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ q))
      (fun q : LowLink Nc r J ↦ linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u ω) q.1
        (lt_of_lt_of_le q.2 hJ))).symm
  · have hc : Continuous (fun u : LowLink Nc r J → G ↦ lowFactor s aSeq Nc r J hJ ω p u) := by
      unfold lowFactor
      exact continuous_finsetProd _ fun q _ ↦
        (continuous_linkFactor hs aSeq Nc r q.1 _).comp hpatch
    exact hc.measurable
  · unfold lowFactor
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp : lowPlaq Nc r J hJ q = p := (Finset.mem_filter.mp hq).2
    refine linkFactor_congr s aSeq Nc r q.1 _ fun x hx ↦ ?_
    rw [patchTraj_update, Function.update_of_ne]
    intro hxt
    apply ht
    rw [← hqp]
    refine Finset.mem_subtype.mpr ?_
    rw [← hxt]
    exact hx

/-- At most 9 plaquettes of the low system hold a given low link. -/
theorem card_lowPlaqFamily_containing_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) (t : LowLink Nc r J) :
    ((lowPlaqFamily Nc r J hJ).filter (fun p ↦ t ∈ p)).card ≤ 9 := by
  have hsub : (lowPlaqFamily Nc r J hJ).filter (fun p ↦ t ∈ p) ⊆
      (Finset.univ.filter (fun q : LowLink Nc r J ↦ t ∈ lowPlaq Nc r J hJ q)).image
        (lowPlaq Nc r J hJ) := by
    intro p hp
    obtain ⟨hpP, htp⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hpP
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_readers_le Nc r J hJ t))

/-- The plaquettes of the low system join links of one level or of two consecutive levels:
    the interdependence matrix of the family has range one in the level. -/
theorem rangeOne_lowPlaqFamily (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (β₁ : ℝ) :
    RangeOne (Aperanton.Measure.factorC (lowPlaqFamily Nc r J hJ) β₁)
      (fun t : LowLink Nc r J ↦ t.1.1.1) := by
  intro t₁ t₂ h
  have h' : t₁.1.1.1 + 1 < t₂.1.1.1 := h
  have hne : t₁ ≠ t₂ := by
    intro heq
    rw [heq] at h'
    omega
  have hn : Aperanton.Measure.ncommon (lowPlaqFamily Nc r J hJ) t₁ t₂ = 0 := by
    unfold Aperanton.Measure.ncommon
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p hp ↦ ?_)
    obtain ⟨hpP, hboth⟩ := (@Finset.mem_filter (Finset (LowLink Nc r J))
      (fun p ↦ t₁ ∈ p ∧ t₂ ∈ p) (fun _ ↦ inferInstance) (lowPlaqFamily Nc r J hJ) p).mp hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hpP
    have e1 : t₁.1.1.1 = q.1.1.1 ∨ t₁.1.1.1 = q.1.1.1 + 1 := by
      rcases level_of_mem_lowPlaq Nc r J hJ hboth.1 with a | a
      · exact Or.inl (by rw [a])
      · exact Or.inr a
    have e2 : t₂.1.1.1 = q.1.1.1 ∨ t₂.1.1.1 = q.1.1.1 + 1 := by
      rcases level_of_mem_lowPlaq Nc r J hJ hboth.2 with a | a
      · exact Or.inl (by rw [a])
      · exact Or.inr a
    omega
  simp [Aperanton.Measure.factorC, hne, hn]

omit [IsTopologicalGroup G] [T2Space G] in
/-- A continuous positive function of the configurations of a finite set of links is a weight
    of the Dobrushin frame. -/
theorem exists_weight_of_continuous_pos {S : Type*} [Finite S] {W : (S → G) → ℝ}
    (hW : Continuous W) (hpos : ∀ u, 0 < W u) :
    ∃ m M : ℝ, Aperanton.Measure.Weight W m M := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hW.continuousOn
  obtain ⟨u₁, -, hu₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hW.continuousOn
  exact ⟨W u₀, W u₁, hW.measurable, hpos u₀, fun u ↦ hu₀ (Set.mem_univ u),
    fun u ↦ hu₁ (Set.mem_univ u)⟩

/-- The tilt of the low system between two upper configurations: the product over the low
    links of the ratios of their kernel factors. -/
def lowTilt (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) (ω ω' : TrajLink4D Nc r → G) (u : LowLink Nc r J → G) : ℝ :=
  ∏ q : LowLink Nc r J,
    (linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u ω') q.1 (lt_of_lt_of_le q.2 hJ) /
      linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u ω) q.1 (lt_of_lt_of_le q.2 hJ))

omit [T2Space G] [SecondCountableTopology G] in
/-- The weight of the low system at `ω'` is the tilt times the weight at `ω`. -/
theorem lowWeight_eq_lowTilt_mul {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (ω ω' : TrajLink4D Nc r → G) (u : LowLink Nc r J → G) :
    lowWeight s aSeq Nc r J hJ ω' u =
      lowTilt s aSeq Nc r J hJ ω ω' u * lowWeight s aSeq Nc r J hJ ω u := by
  unfold lowWeight lowFactorProd lowTilt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [div_mul_cancel₀ _ (linkFactor_pos hs aSeq Nc r _ q.1 _).ne']

omit [T2Space G] [SecondCountableTopology G] in
/-- The tilt reads the low configuration at the links of the highest low level alone. -/
theorem lowTilt_update_of_not_top {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (ω ω' : TrajLink4D Nc r → G) (t : LowLink Nc r J) (ht : ¬ (t.1.1.1 + 1 + 1 = J))
    (u : LowLink Nc r J → G) (x : G) :
    lowTilt s aSeq Nc r J hJ ω ω' (Function.update u t x) =
      lowTilt s aSeq Nc r J hJ ω ω' u := by
  unfold lowTilt
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hqJ : q.1.1.1 + 1 < J := q.2
  rcases Nat.lt_or_ge (q.1.1.1 + 1 + 1) J with hlt | hge
  · have h1 : ∀ u' : LowLink Nc r J → G,
        linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u' ω') q.1
            (lt_of_lt_of_le q.2 hJ) =
          linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u' ω) q.1
            (lt_of_lt_of_le q.2 hJ) := by
      intro u'
      refine linkFactor_congr s aSeq Nc r q.1 _ fun y hy ↦ ?_
      have hylow : lowPred Nc r J y := by
        rcases level_of_mem_linkPlaq Nc r q.1 _ hy with h | h
        · rw [h]
          exact q.2
        · change y.1.1 + 1 < J
          omega
      rw [patchTraj_of_pos _ u' ω' hylow, patchTraj_of_pos _ u' ω hylow]
    rw [h1 (Function.update u t x), h1 u,
      div_self (linkFactor_pos hs aSeq Nc r _ q.1 _).ne',
      div_self (linkFactor_pos hs aSeq Nc r _ q.1 _).ne']
  · have hqtop : q.1.1.1 + 1 + 1 = J := by omega
    have h2 : ∀ ω'' : TrajLink4D Nc r → G,
        linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) (Function.update u t x) ω'') q.1
            (lt_of_lt_of_le q.2 hJ) =
          linkFactor s aSeq Nc r (patchTraj (lowPred Nc r J) u ω'') q.1
            (lt_of_lt_of_le q.2 hJ) := by
      intro ω''
      refine linkFactor_congr s aSeq Nc r q.1 _ fun y hy ↦ ?_
      rw [patchTraj_update, Function.update_of_ne]
      intro hyt
      rcases level_of_mem_linkPlaq Nc r q.1 _ hy with h | h
      · apply ht
        rw [← hyt, h]
        exact hqtop
      · have hlow : t.1.1.1 + 1 < J := t.2
        rw [← hyt] at hlow
        omega
    rw [h2 ω', h2 ω]

end FactorWeight

/-! ## Section 4 (`SBR4`). The likelihood of the coarsest field is flat in the level `J` -/

section Likelihood

/-- Two positive numbers that each move by at most `E` between two instances, each at least
    `m`: the ratio at one instance is at least `(m / (m + E)) ^ 2` times the ratio at the
    other. -/
theorem ratio_flat {m E x x' y y' : ℝ} (hm : 0 < m) (hE : 0 ≤ E)
    (hx : m ≤ x) (hy : m ≤ y) (hy' : m ≤ y')
    (hxx : |x' - x| ≤ E) (hyy : |y' - y| ≤ E) :
    (m / (m + E)) ^ 2 * (x' / y') ≤ x / y := by
  have hmE : 0 < m + E := by linarith
  have hc0 : 0 ≤ m / (m + E) := (div_pos hm hmE).le
  have hx'le : x' ≤ x + E := by linarith [(abs_le.mp hxx).2]
  have hyle : y ≤ y' + E := by linarith [(abs_le.mp hyy).1]
  have hypos : 0 < y := lt_of_lt_of_le hm hy
  have hy'pos : 0 < y' := lt_of_lt_of_le hm hy'
  have hxpos : 0 < x := lt_of_lt_of_le hm hx
  have h1 : m / (m + E) * x' ≤ x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmE]
    nlinarith [mul_le_mul_of_nonneg_left hx'le hm.le, mul_le_mul_of_nonneg_right hx hE]
  have h2 : m / (m + E) * y ≤ y' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmE]
    nlinarith [mul_le_mul_of_nonneg_left hyle hm.le, mul_le_mul_of_nonneg_right hy' hE]
  rw [show (m / (m + E)) ^ 2 * (x' / y') = (m / (m + E) * x') * (m / (m + E)) / y' by ring,
    div_le_div_iff₀ hy'pos hypos]
  calc m / (m + E) * x' * (m / (m + E)) * y = (m / (m + E) * x') * (m / (m + E) * y) := by ring
    _ ≤ x * y' := mul_le_mul h1 h2 (mul_nonneg hc0 hypos.le) hxpos.le

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The kernel of the lowest step as a function of the low links: it reads the links of the
    level 1. -/
def lowObs (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hr : 0 < r) (h1J : 1 < J) (V : Link4D Nc → G) (u : LowLink Nc r J → G) : ℝ :=
  stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0)
    (fun e ↦ u ⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩) V

omit [T2Space G] [SecondCountableTopology G] in
/-- With the low links patched, the kernel of the lowest step reads the patch alone. -/
theorem botKer_patch_low (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hr : 0 < r) (h1J : 1 < J) (V : Link4D Nc → G) (u : LowLink Nc r J → G)
    (ω : TrajLink4D Nc r → G) :
    botKer s aSeq Nc r hr V (patchTraj (lowPred Nc r J) u ω) =
      lowObs s aSeq Nc r J hr h1J V u := by
  have hU : (fun e : Link4D (scaleBox4D 1 Nc) ↦
        patchTraj (lowPred Nc r J) u ω ⟨⟨0, hr⟩, e⟩) =
      fun e ↦ u ⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩ :=
    funext fun e ↦ patchTraj_of_pos (lowPred Nc r J) u ω
      (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)
  exact congrArg (fun U : Link4D (scaleBox4D 1 Nc) → G ↦
    stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V) hU

/-- The lower bound of the kernel of the lowest step. -/
def botLo (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ℝ :=
  Real.exp (-(2 * (|aSeq 0| * b) * (Fintype.card (Link4D Nc) : ℝ)))

/-- The upper bound of the kernel of the lowest step. -/
def botHi (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : ℝ :=
  Real.exp (2 * (|aSeq 0| * b) * (Fintype.card (Link4D Nc) : ℝ))

theorem botLo_pos (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    0 < botLo aSeq b Nc := Real.exp_pos _

theorem lowObs_bounds {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hr : 0 < r) (h1J : 1 < J)
    (V : Link4D Nc → G) (u : LowLink Nc r J → G) :
    botLo aSeq b Nc ≤ lowObs s aSeq Nc r J hr h1J V u ∧
      lowObs s aSeq Nc r J hr h1J V u ≤ botHi aSeq b Nc :=
  Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D.stapledBlockKer_two_sided G hs hb
    (aSeq 0) _ V

omit [T2Space G] in
theorem continuous_lowObs {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hr : 0 < r) (h1J : 1 < J) (V : Link4D Nc → G) :
    Continuous (lowObs s aSeq Nc r J hr h1J V) := by
  have hU : Continuous fun u : LowLink Nc r J → G ↦
      (fun e : Link4D (scaleBox4D 1 Nc) ↦
        u ⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩) :=
    continuous_pi fun e ↦ continuous_apply
      (⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩ : LowLink Nc r J)
  exact (continuous_stapledBlockKer_left G (Nf := scaleBox4D 1 Nc) (Nc := Nc) hs (aSeq 0) V).comp
    hU

/-- The Dobrushin constant of the low system: `9 * 128 * (1 - exp (-(8 amax b)))`. -/
def softAlpha (amax b : ℝ) : ℝ :=
  (((9 : ℕ) : ℝ) * (((129 : ℕ) : ℝ) - 1)) * (1 - Real.exp (-(4 * (2 * (amax * b)))))

theorem softAlpha_eq (amax b : ℝ) :
    softAlpha amax b = 1152 * (1 - Real.exp (-(8 * (amax * b)))) := by
  have h : (4 * (2 * (amax * b))) = 8 * (amax * b) := by ring
  unfold softAlpha
  rw [h]
  norm_num

/-- The Dobrushin constant of the low system is at most `9216 amax b`: it is below 1 at every
    sharpness with `amax b < 1 / 9216`. -/
theorem softAlpha_le (amax b : ℝ) : softAlpha amax b ≤ 9216 * (amax * b) := by
  rw [softAlpha_eq]
  have h := Real.add_one_le_exp (-(8 * (amax * b)))
  linarith

/-- The number of the low links of the highest low level (the level `J - 1`). -/
def softTopCount (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) : ℝ :=
  ∑ t : LowLink Nc r J, if t.1.1.1 + 1 + 1 = J then (1 : ℝ) else 0

/-- The sum over the links of the level 1 of the oscillation of the kernel of the lowest
    step. -/
def softBotOsc (aSeq : ℕ → ℝ) (b : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) : ℝ :=
  ∑ t : LowLink Nc r J, if t.1.1.1 = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0

/-- The flatness error of the low system: the count of the highest low level times the
    oscillation at the level 1 times `α ^ (J - 2) / (1 - α)`. -/
def softErr (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) : ℝ :=
  softTopCount Nc r J * softBotOsc aSeq b Nc r J * softAlpha amax b ^ (J - 2) /
    (1 - softAlpha amax b)

/-- THE LIKELIHOOD OF THE COARSEST FIELD AT A CONFIGURATION OF THE LEVEL `J`: the mean of the
    kernel of the lowest step under the weight of the low system. -/
def lowLik (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hJ : J ≤ r) (hr : 0 < r) (h1J : 1 < J) (V : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) : ℝ :=
  Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
    (lowObs s aSeq Nc r J hr h1J V)

/-- The likelihood lies between the bounds of the kernel of the lowest step. -/
theorem lowLik_bounds {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (hr : 0 < r)
    (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    botLo aSeq b Nc ≤ lowLik s aSeq Nc r J hJ hr h1J V ω ∧
      lowLik s aSeq Nc r J hJ hr h1J V ω ≤ botHi aSeq b Nc := by
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hβ1 : 0 ≤ 2 * (amax * b) := by positivity
  have hW := (lowWeight_factorWeight hs hb aSeq Nc r J hJ hamax0 hamax ω).weight hβ1
  have hf : Aperanton.Measure.Obs (lowObs s aSeq Nc r J hr h1J V) (botHi aSeq b Nc) :=
    ⟨(continuous_lowObs hs aSeq Nc r J hr h1J V).measurable, fun u ↦ by
      rw [abs_of_pos (lt_of_lt_of_le (botLo_pos aSeq b Nc)
        (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).1)]
      exact (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).2⟩
  exact ⟨Aperanton.Measure.le_gibbs_of_le hW hf _
      (fun u ↦ (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).1),
    Aperanton.Measure.gibbs_le_of_le hW hf _
      (fun u ↦ (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).2)⟩

/-- THE LIKELIHOOD IS FLAT IN THE LEVEL `J`: at two configurations of the upper levels the
    likelihoods of one coarsest field differ by at most the flatness error. -/
theorem lowLik_flat {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (hr : 0 < r)
    (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (hα : softAlpha amax b < 1) (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    |lowLik s aSeq Nc r J hJ hr h1J V ω' - lowLik s aSeq Nc r J hJ hr h1J V ω| ≤
      softErr aSeq b amax Nc r J := by
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hβ1 : 0 ≤ 2 * (amax * b) := by positivity
  have hFW := lowWeight_factorWeight hs hb aSeq Nc r J hJ hamax0 hamax ω
  have hW := hFW.weight hβ1
  have hpatch : ∀ η : TrajLink4D Nc r → G,
      Continuous (fun u : LowLink Nc r J → G ↦ patchTraj (lowPred Nc r J) u η) := fun η ↦
    (continuous_patchTraj_pair G (lowPred Nc r J)).comp
      ((continuous_const : Continuous fun _ : LowLink Nc r J → G ↦ η).prodMk continuous_id)
  -- the observable
  have hf : Aperanton.Measure.Obs (lowObs s aSeq Nc r J hr h1J V) (botHi aSeq b Nc) :=
    ⟨(continuous_lowObs hs aSeq Nc r J hr h1J V).measurable, fun u ↦ by
      rw [abs_of_pos (lt_of_lt_of_le (botLo_pos aSeq b Nc)
        (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).1)]
      exact (lowObs_bounds hs hb aSeq Nc r J hr h1J V u).2⟩
  have hfd : Aperanton.Measure.OscBound (lowObs s aSeq Nc r J hr h1J V)
      (fun t : LowLink Nc r J ↦
        if t.1.1.1 = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0) := by
    intro t u g g'
    by_cases ht : t.1.1.1 = 0
    · change _ ≤ (if t.1.1.1 = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0)
      rw [ite_eq_left ht]
      have h1 := lowObs_bounds hs hb aSeq Nc r J hr h1J V (Function.update u t g)
      have h2 := lowObs_bounds hs hb aSeq Nc r J hr h1J V (Function.update u t g')
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · change _ ≤ (if t.1.1.1 = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0)
      rw [ite_eq_right ht]
      have hne : ∀ e : Link4D (scaleBox4D 1 Nc),
          (⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩ : LowLink Nc r J) ≠ t :=
        fun e h ↦ ht (congrArg (fun x : LowLink Nc r J ↦ x.1.1.1) h).symm
      have heq : lowObs s aSeq Nc r J hr h1J V (Function.update u t g) =
          lowObs s aSeq Nc r J hr h1J V (Function.update u t g') := by
        have hU : (fun e : Link4D (scaleBox4D 1 Nc) ↦ Function.update u t g
              ⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩) =
            fun e ↦ Function.update u t g'
              ⟨⟨⟨0, hr⟩, e⟩, (show lowPred Nc r J ⟨⟨0, hr⟩, e⟩ from h1J)⟩ :=
          funext fun e ↦ by
            rw [Function.update_of_ne (hne e), Function.update_of_ne (hne e)]
        exact congrArg (fun U : Link4D (scaleBox4D 1 Nc) → G ↦
          stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := Nc) s (aSeq 0) U V) hU
      rw [heq, sub_self, abs_zero]
  -- the tilt
  have hgc : Continuous (lowTilt s aSeq Nc r J hJ ω ω') := by
    unfold lowTilt
    exact continuous_finsetProd _ fun q _ ↦
      ((continuous_linkFactor hs aSeq Nc r q.1 _).comp (hpatch ω')).div
        ((continuous_linkFactor hs aSeq Nc r q.1 _).comp (hpatch ω))
        fun u ↦ (linkFactor_pos hs aSeq Nc r _ q.1 _).ne'
  have hgpos : ∀ u, 0 < lowTilt s aSeq Nc r J hJ ω ω' u := fun u ↦
    Finset.prod_pos fun q _ ↦
      div_pos (linkFactor_pos hs aSeq Nc r _ q.1 _) (linkFactor_pos hs aSeq Nc r _ q.1 _)
  obtain ⟨mg, Mg, hg⟩ := exists_weight_of_continuous_pos hgc hgpos
  have hcov := Aperanton.Measure.cov_le_factor (μ := probHaar G) hFW hβ1 9 129
    (fun t ↦ card_lowPlaqFamily_containing_le Nc r J hJ t)
    (fun p hp ↦ by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      exact card_lowPlaq_le Nc r J hJ q)
    (by norm_num) hα
    (fun t : LowLink Nc r J ↦ t.1.1.1) (rangeOne_lowPlaqFamily Nc r J hJ _)
    hf (fun t : LowLink Nc r J ↦
      if t.1.1.1 = 0 then botHi aSeq b Nc - botLo aSeq b Nc else 0) hfd 0 (J - 2)
    (fun t ht ↦ ite_eq_right (Nat.pos_iff_ne_zero.mp ht))
    hg (fun t : LowLink Nc r J ↦ t.1.1.1 + 1 + 1 = J)
    (fun t ht u x ↦ lowTilt_update_of_not_top hs aSeq Nc r J hJ ω ω' t ht u x)
    (fun t ht h ↦ by
      have ht' : t.1.1.1 < 0 + (J - 2) := ht
      have h' : t.1.1.1 + 1 + 1 = J := h
      omega)
  have hcov' : |Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
        (fun u ↦ lowObs s aSeq Nc r J hr h1J V u * lowTilt s aSeq Nc r J hJ ω ω' u) -
      Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowObs s aSeq Nc r J hr h1J V) *
        Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowTilt s aSeq Nc r J hJ ω ω')| ≤
      Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowTilt s aSeq Nc r J hJ ω ω') * softErr aSeq b amax Nc r J := hcov
  -- the tilted mean is the ratio
  have hgobs : Aperanton.Measure.Obs (lowTilt s aSeq Nc r J hJ ω ω') Mg :=
    ⟨hg.meas, fun u ↦ hg.abs_le u⟩
  have hgg : 0 < Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
      (lowTilt s aSeq Nc r J hJ ω ω') :=
    lt_of_lt_of_le hg.mpos (Aperanton.Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  have hZ := Aperanton.Measure.integral_W_pos (μ := probHaar G) hW
  have htilt : lowLik s aSeq Nc r J hJ hr h1J V ω' =
      Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (fun u ↦ lowObs s aSeq Nc r J hr h1J V u * lowTilt s aSeq Nc r J hJ ω ω' u) /
        Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowTilt s aSeq Nc r J hJ ω ω') := by
    have hW' : lowWeight s aSeq Nc r J hJ ω' =
        fun u ↦ lowTilt s aSeq Nc r J hJ ω ω' u * lowWeight s aSeq Nc r J hJ ω u :=
      funext fun u ↦ lowWeight_eq_lowTilt_mul hs aSeq Nc r J hJ ω ω' u
    unfold lowLik
    rw [hW']
    simp only [Aperanton.Measure.gibbs]
    have hnum : ∫ u, lowTilt s aSeq Nc r J hJ ω ω' u * lowWeight s aSeq Nc r J hJ ω u *
          lowObs s aSeq Nc r J hr h1J V u ∂(Aperanton.Measure.conf (probHaar G)) =
        ∫ u, lowWeight s aSeq Nc r J hJ ω u *
          (lowObs s aSeq Nc r J hr h1J V u * lowTilt s aSeq Nc r J hJ ω ω' u)
          ∂(Aperanton.Measure.conf (probHaar G)) := by
      apply integral_congr_ae
      filter_upwards with u
      ring
    have hden : ∫ u, lowTilt s aSeq Nc r J hJ ω ω' u * lowWeight s aSeq Nc r J hJ ω u
          ∂(Aperanton.Measure.conf (probHaar G)) =
        ∫ u, lowWeight s aSeq Nc r J hJ ω u * lowTilt s aSeq Nc r J hJ ω ω' u
          ∂(Aperanton.Measure.conf (probHaar G)) := by
      apply integral_congr_ae
      filter_upwards with u
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']
  have hkey : lowLik s aSeq Nc r J hJ hr h1J V ω' - lowLik s aSeq Nc r J hJ hr h1J V ω =
      (Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (fun u ↦ lowObs s aSeq Nc r J hr h1J V u * lowTilt s aSeq Nc r J hJ ω ω' u) -
        Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
            (lowObs s aSeq Nc r J hr h1J V) *
          Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
            (lowTilt s aSeq Nc r J hJ ω ω')) /
        Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowTilt s aSeq Nc r J hJ ω ω') := by
    rw [htilt, sub_div, mul_div_assoc, div_self hgg.ne', mul_one]
    rfl
  rw [hkey, abs_div, abs_of_pos hgg, div_le_iff₀ hgg]
  calc _ ≤ _ := hcov'
    _ = softErr aSeq b amax Nc r J *
        Aperanton.Measure.gibbs (probHaar G) (lowWeight s aSeq Nc r J hJ ω)
          (lowTilt s aSeq Nc r J hJ ω ω') := mul_comm _ _

end Likelihood

/-! ## Section 5 (`SBR5`). The change of the coarsest field -/

section ChangeOfTheCoarsestField

/-- The mean of `Γ` under the weight `B` minus its mean `a` under the weight `B'` is at most
    `(1 - lam ^ 2) K`, when each weight is at least `lam` times the other up to one factor
    `κ` and `Γ - a ≤ K`. -/
theorem ratio_mean_sub_le_of_two_sided {α : Type*} [MeasurableSpace α] (ν : Measure α)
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
  have hlamZ : lam * Z ≤ κ * Z' := by
    have h := integral_mono (hB.const_mul lam) (hB'.const_mul κ) h2
    rwa [integral_const_mul, integral_const_mul, hZeq, hZ'eq] at h
  have hD : ∀ u, 0 ≤ B u * Z' - lam ^ 2 * Z * B' u := by
    intro u
    have e2 : lam * (lam * Z) * B' u ≤ lam * (κ * Z') * B' u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamZ hlam) (hB'0 u)
    have e4 : Z' * (lam * (κ * B' u)) ≤ Z' * B u :=
      mul_le_mul_of_nonneg_left (h1 u) hZ'.le
    linarith [e2, e4]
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

/-- A cancellation used for the numerator of the conditional mean over the low links. -/
theorem low_num_aux (C ob F oo : ℝ) (h : ob ≠ 0) :
    C * (ob * F) * (oo / ob) = C * (F * oo) := by
  have h1 : oo / ob * ob = oo := div_mul_cancel₀ oo h
  calc C * (ob * F) * (oo / ob) = C * F * (oo / ob * ob) := by ring
    _ = C * (F * oo) := by rw [h1]; ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A level above the level 0 does not read the coarsest field. -/
theorem trajLevelConfig_eq_of_pos {Nc : Fin 4 → ℕ} {r : ℕ} (V V' : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r), 0 < k → trajLevelConfig V ω k hk = trajLevelConfig V' ω k hk
  | 0, _, h => absurd h (lt_irrefl 0)
  | _ + 1, _, _ => rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- With at least one rung the finest configuration does not read the coarsest field. -/
theorem trajTopConfig_eq_of_pos {Nc : Fin 4 → ℕ} {r : ℕ} (V V' : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) (hr : 0 < r) : trajTopConfig V ω = trajTopConfig V' ω :=
  trajLevelConfig_eq_of_pos V V' ω r le_rfl hr

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The finest configuration reads the trajectory off the low links, when `J ≤ r`. -/
theorem trajTopConfig_congr_off_low {Nc : Fin 4 → ℕ} {r : ℕ} (J : ℕ) (hJ : J ≤ r) (hr : 0 < r)
    (V : Link4D Nc → G) {ω₁ ω₂ : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r, ¬ lowPred Nc r J q → ω₁ q = ω₂ q) :
    trajTopConfig V ω₁ = trajTopConfig V ω₂ := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  funext e
  exact h ⟨⟨n, Nat.lt_succ_self n⟩, e⟩ (fun hlow ↦ by
    have h' : n + 1 < J := hlow
    omega)

omit [T2Space G] [SecondCountableTopology G] in
theorem botKer_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (V : Link4D Nc → G) (η : TrajLink4D Nc r → G) :
    0 < botKer s aSeq Nc r hr V η :=
  stapledBlockKer_pos G hs _ _ _

omit [T2Space G] in
theorem continuous_botKer {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (V : Link4D Nc → G) :
    Continuous (botKer s aSeq Nc r hr V) := by
  have hU : Continuous fun η : TrajLink4D Nc r → G ↦
      (fun e : Link4D (scaleBox4D 1 Nc) ↦ η ⟨⟨0, hr⟩, e⟩) :=
    continuous_pi fun e ↦ continuous_apply (⟨⟨0, hr⟩, e⟩ : TrajLink4D Nc r)
  exact (continuous_stapledBlockKer_left G (Nf := scaleBox4D 1 Nc) (Nc := Nc) hs (aSeq 0) V).comp
    hU

omit [T2Space G] [SecondCountableTopology G] in
theorem upKerProd_pos {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (V : Link4D Nc → G) (η : TrajLink4D Nc r → G) :
    0 < upKerProd s aSeq Nc r J V η :=
  Finset.prod_pos fun _ _ ↦ stapledBlockKer_pos G hs _ _ _

omit [T2Space G] [SecondCountableTopology G] in
/-- The kernels of the rungs at and above `J ≥ 1` do not read the coarsest field. -/
theorem upKerProd_eq (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ1 : 1 ≤ J) (V V' : Link4D Nc → G) (η : TrajLink4D Nc r → G) :
    upKerProd s aSeq Nc r J V η = upKerProd s aSeq Nc r J V' η := by
  unfold upKerProd
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : ¬ i.1 < J := (Finset.mem_filter.mp hi).2
  rw [trajLevelConfig_eq_of_pos V V' η (i.1 + 1) i.isLt (Nat.succ_pos _),
    trajLevelConfig_eq_of_pos V V' η i.1 i.isLt.le (by omega)]

/-- The ratio of the kernel of the lowest step at two coarsest fields. -/
def botRatio (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (hr : 0 < r) (Vb Vo : Link4D Nc → G) (η : TrajLink4D Nc r → G) : ℝ :=
  botKer s aSeq Nc r hr Vo η / botKer s aSeq Nc r hr Vb η

omit [T2Space G] in
theorem continuous_botRatio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r) (Vb Vo : Link4D Nc → G) :
    Continuous (botRatio s aSeq Nc r hr Vb Vo) :=
  (continuous_botKer hs aSeq Nc r hr Vo).div (continuous_botKer hs aSeq Nc r hr Vb)
    fun η ↦ (botKer_pos hs aSeq Nc r hr Vb η).ne'

omit [T2Space G] [SecondCountableTopology G] in
/-- THE WEIGHT AT ANOTHER COARSEST FIELD: the ladder's weight at `Vo` is its weight at `Vb`
    times the ratio of the kernel of the lowest step. -/
theorem iterTrajBoltzmann_eq_mul_botRatio {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (hr : 0 < r)
    (Vb Vo : Link4D Nc → G) (η : TrajLink4D Nc r → G) :
    iterTrajBoltzmann G s aSeq β Nc r Vo η =
      iterTrajBoltzmann G s aSeq β Nc r Vb η * botRatio s aSeq Nc r hr Vb Vo η := by
  have hkb := botKer_pos hs aSeq Nc r hr Vb η
  have h : iterTrajBoltzmann G s aSeq β Nc r Vo η * botKer s aSeq Nc r hr Vb η =
      iterTrajBoltzmann G s aSeq β Nc r Vb η * botKer s aSeq Nc r hr Vo η := by
    rw [iterTrajBoltzmann_eq_bot_low_up aSeq β Nc r 1 le_rfl hr Vo η,
      iterTrajBoltzmann_eq_bot_low_up aSeq β Nc r 1 le_rfl hr Vb η,
      upKerProd_eq s aSeq Nc r 1 le_rfl Vo Vb η, trajTopConfig_eq_of_pos Vo Vb η hr]
    ring
  unfold botRatio
  rw [← mul_div_assoc, eq_div_iff hkb.ne']
  exact h

omit [T2Space G] [SecondCountableTopology G] in
/-- The weight of the low system reads the upper configuration at the levels up to `J`. -/
theorem lowWeight_congr (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ : J ≤ r) {ω₁ ω₂ : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r, q.1.1 < J → ω₁ q = ω₂ q) (u : LowLink Nc r J → G) :
    lowWeight s aSeq Nc r J hJ ω₁ u = lowWeight s aSeq Nc r J hJ ω₂ u := by
  unfold lowWeight lowFactorProd
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  refine linkFactor_congr s aSeq Nc r q.1 _ fun y hy ↦ ?_
  by_cases hyl : lowPred Nc r J y
  · rw [patchTraj_of_pos _ u ω₁ hyl, patchTraj_of_pos _ u ω₂ hyl]
  · rw [patchTraj_of_neg _ u ω₁ hyl, patchTraj_of_neg _ u ω₂ hyl]
    apply h
    rcases level_of_mem_linkPlaq Nc r q.1 _ hy with e | e
    · exact absurd (by rw [e]; exact q.2) hyl
    · have hq : q.1.1.1 + 1 < J := q.2
      omega

/-- THE CONDITIONAL MEAN OF THE RATIO over the low links: the function of the upper levels
    that carries the change of the coarsest field. -/
def lowRho (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ)
    (hr : 0 < r) (Vb Vo : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  trajCondExpect G s aSeq β Nc r (lowPred Nc r J) (botRatio s aSeq Nc r hr Vb Vo) Vb ω

/-- THE CONDITIONAL MEAN OF THE RATIO IS THE RATIO OF THE LIKELIHOODS. -/
theorem lowRho_eq {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (hr : 0 < r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (Vb Vo : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    lowRho s aSeq β Nc r J hr Vb Vo ω =
      lowLik s aSeq Nc r J hJ hr h1J Vo ω / lowLik s aSeq Nc r J hJ hr h1J Vb ω := by
  have hb0 : 0 ≤ b := (abs_nonneg (s 1)).trans (hb 1)
  have hβ1 : 0 ≤ 2 * (amax * b) := by positivity
  have hW := (lowWeight_factorWeight hs hb aSeq Nc r J hJ hamax0 hamax ω).weight hβ1
  have hZ := Aperanton.Measure.integral_W_pos (μ := probHaar G) hW
  have hC : 0 < wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω :=
    mul_pos (wilsonBoltzmann4D_pos s β _) (upKerProd_pos hs aSeq Nc r J Vb ω)
  have hnum : (fun u : LowLink Nc r J → G ↦
        iterTrajBoltzmann G s aSeq β Nc r Vb (patchTraj (lowPred Nc r J) u ω) *
          botRatio s aSeq Nc r hr Vb Vo (patchTraj (lowPred Nc r J) u ω)) =
      fun u ↦ (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
        (lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vo u) := by
    funext u
    have hpos : 0 < lowObs s aSeq Nc r J hr h1J Vb u :=
      lt_of_lt_of_le (botLo_pos aSeq b Nc) (lowObs_bounds hs hb aSeq Nc r J hr h1J Vb u).1
    rw [iterTrajBoltzmann_patch_low_eq aSeq β Nc r J h1J.le hJ Vb u ω]
    unfold botRatio lowWeight
    rw [botKer_patch_low s aSeq Nc r J hr h1J Vb u ω,
      botKer_patch_low s aSeq Nc r J hr h1J Vo u ω]
    exact low_num_aux _ _ _ _ hpos.ne'
  have hden : (fun u : LowLink Nc r J → G ↦
        iterTrajBoltzmann G s aSeq β Nc r Vb (patchTraj (lowPred Nc r J) u ω)) =
      fun u ↦ (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
        (lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vb u) := by
    funext u
    rw [iterTrajBoltzmann_patch_low_eq aSeq β Nc r J h1J.le hJ Vb u ω]
    unfold lowWeight
    rw [botKer_patch_low s aSeq Nc r J hr h1J Vb u ω]
    ring
  have e1 : ∫ u : LowLink Nc r J → G,
        (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
          (lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vo u)
        ∂(trajSetHaar G Nc r (lowPred Nc r J)) =
      (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
        ∫ u : LowLink Nc r J → G,
          lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vo u
          ∂(Aperanton.Measure.conf (probHaar G)) := integral_const_mul _ _
  have e2 : ∫ u : LowLink Nc r J → G,
        (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
          (lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vb u)
        ∂(trajSetHaar G Nc r (lowPred Nc r J)) =
      (wilsonBoltzmann4D s β (trajTopConfig Vb ω) * upKerProd s aSeq Nc r J Vb ω) *
        ∫ u : LowLink Nc r J → G,
          lowWeight s aSeq Nc r J hJ ω u * lowObs s aSeq Nc r J hr h1J Vb u
          ∂(Aperanton.Measure.conf (probHaar G)) := integral_const_mul _ _
  unfold lowRho trajCondExpect trajCondPartition
  rw [hnum, hden, e1, e2, mul_div_mul_left _ _ hC.ne']
  unfold lowLik Aperanton.Measure.gibbs
  rw [div_div_div_cancel_right₀ hZ.ne']

/-- The conditional mean of the ratio reads the upper configuration at the levels up to `J`. -/
theorem lowRho_congr {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (hr : 0 < r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (Vb Vo : Link4D Nc → G) {ω₁ ω₂ : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r, q.1.1 < J → ω₁ q = ω₂ q) :
    lowRho s aSeq β Nc r J hr Vb Vo ω₁ = lowRho s aSeq β Nc r J hr Vb Vo ω₂ := by
  rw [lowRho_eq hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω₁,
    lowRho_eq hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω₂]
  have hW : lowWeight s aSeq Nc r J hJ ω₁ = lowWeight s aSeq Nc r J hJ ω₂ :=
    funext fun u ↦ lowWeight_congr s aSeq Nc r J hJ h u
  unfold lowLik
  rw [hW]

/-- The contraction constant of the soft block: the square of `botLo / (botLo + softErr)`. -/
def softLam (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) : ℝ :=
  (botLo aSeq b Nc / (botLo aSeq b Nc + softErr aSeq b amax Nc r J)) ^ 2

/-- THE CONDITIONAL MEAN OF THE RATIO IS FLAT: its values at two upper configurations are
    within the factor `softLam`. -/
theorem lowRho_flat {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (hr : 0 < r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    (Vb Vo : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    softLam aSeq b amax Nc r J * lowRho s aSeq β Nc r J hr Vb Vo ω' ≤
      lowRho s aSeq β Nc r J hr Vb Vo ω := by
  rw [lowRho_eq hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω,
    lowRho_eq hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω']
  have hE : 0 ≤ softErr aSeq b amax Nc r J :=
    (abs_nonneg _).trans (lowLik_flat hs hb aSeq Nc r J hJ hr h1J hamax0 hamax hα Vb ω ω)
  exact ratio_flat (botLo_pos aSeq b Nc) hE
    (lowLik_bounds hs hb aSeq Nc r J hJ hr h1J hamax0 hamax Vo ω).1
    (lowLik_bounds hs hb aSeq Nc r J hJ hr h1J hamax0 hamax Vb ω).1
    (lowLik_bounds hs hb aSeq Nc r J hJ hr h1J hamax0 hamax Vb ω').1
    (lowLik_flat hs hb aSeq Nc r J hJ hr h1J hamax0 hamax hα Vo ω ω')
    (lowLik_flat hs hb aSeq Nc r J hJ hr h1J hamax0 hamax hα Vb ω ω')

theorem lowRho_pos {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (hr : 0 < r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (Vb Vo : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    0 < lowRho s aSeq β Nc r J hr Vb Vo ω := by
  rw [lowRho_eq hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω]
  exact div_pos
    (lt_of_lt_of_le (botLo_pos aSeq b Nc)
      (lowLik_bounds hs hb aSeq Nc r J hJ hr h1J hamax0 hamax Vo ω).1)
    (lt_of_lt_of_le (botLo_pos aSeq b Nc)
      (lowLik_bounds hs hb aSeq Nc r J hJ hr h1J hamax0 hamax Vb ω).1)

end ChangeOfTheCoarsestField

/-! ## Section 6 (`SBR6`). The soft block -/

section SoftBlock

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The flatness error is nonnegative. -/
theorem softErr_nonneg {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1) :
    0 ≤ softErr aSeq b amax Nc r J :=
  (abs_nonneg _).trans (lowLik_flat hs hb aSeq Nc r J hJ (by omega) h1J hamax0 hamax hα
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))

theorem softLam_nonneg (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) : 0 ≤ softLam aSeq b amax Nc r J := sq_nonneg _

theorem softLam_le_one (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hE : 0 ≤ softErr aSeq b amax Nc r J) : softLam aSeq b amax Nc r J ≤ 1 := by
  have hm := botLo_pos aSeq b Nc
  have hc0 : 0 ≤ botLo aSeq b Nc / (botLo aSeq b Nc + softErr aSeq b amax Nc r J) :=
    div_nonneg hm.le (by linarith)
  have hc1 : botLo aSeq b Nc / (botLo aSeq b Nc + softErr aSeq b amax Nc r J) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  unfold softLam
  exact pow_le_one₀ hc0 hc1

theorem one_sub_softLam_sq_nonneg (aSeq : ℕ → ℝ) (b amax : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hE : 0 ≤ softErr aSeq b amax Nc r J) :
    0 ≤ 1 - softLam aSeq b amax Nc r J ^ 2 := by
  have h0 := softLam_nonneg aSeq b amax Nc r J
  have h1 := softLam_le_one aSeq b amax Nc r J hE
  nlinarith [h0, h1]

/-- **THE SOFT BLOCK, ON THE PINNED BLOCK.** For `2 ≤ J ≤ r`, sharpness at most `amax` at the
    rungs `1` to `J - 1` with `softAlpha amax b < 1`, and a continuous function `φ` whose
    level block at `J` has oscillation at most `K`: the pinned blocks of `φ` at two coarsest
    fields differ by at most `(1 - softLam ^ 2) K`. -/
theorem softBlock_pinnedBlock_sub_le {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) (Vb Vo : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r φ Vo - pinnedBlock s aSeq β Nc r φ Vb ≤
      (1 - softLam aSeq b amax Nc r J ^ 2) * K := by
  have hr : 0 < r := by omega
  have hprob : IsProbabilityMeasure (trajHaar4D G Nc r) := by
    unfold trajHaar4D; infer_instance
  have hint : ∀ {F : (TrajLink4D Nc r → G) → ℝ}, Continuous F →
      Integrable F (trajHaar4D G Nc r) := fun hF ↦
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hposint : ∀ {F : (TrajLink4D Nc r → G) → ℝ}, Continuous F → (∀ ω, 0 < F ω) →
      0 < ∫ ω, F ω ∂(trajHaar4D G Nc r) := by
    intro F hF hFpos
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
    have hmono := integral_mono (integrable_const (F x₀)) (hint hF)
      (fun x ↦ hx₀ (Set.mem_univ x))
    simp only [integral_const, probReal_univ, one_smul] at hmono
    exact lt_of_lt_of_le (hFpos x₀) hmono
  have hcongr : ∀ {A B : (TrajLink4D Nc r → G) → ℝ}, (∀ ω, A ω = B ω) →
      ∫ ω, A ω ∂(trajHaar4D G Nc r) = ∫ ω, B ω ∂(trajHaar4D G Nc r) := fun h ↦
    congrArg (fun F : (TrajLink4D Nc r → G) → ℝ ↦ ∫ ω, F ω ∂(trajHaar4D G Nc r)) (funext h)
  -- continuity and positivity
  have hΦc : Continuous (fun ω : TrajLink4D Nc r → G ↦ φ (trajTopConfig Vb ω)) :=
    hφ.comp (continuous_trajTopConfig G Vb)
  have hψc := continuous_botRatio hs aSeq Nc r hr Vb Vo
  have hρc : Continuous (lowRho s aSeq β Nc r J hr Vb Vo) :=
    (continuous_trajCondExpect G hs aSeq β Nc r (lowPred Nc r J) Vb hψc).2
  have hΓc : Continuous (levelBlock s aSeq β Nc r J φ Vb) :=
    continuous_levelBlock hs aSeq β Nc r J hφ Vb
  have hWc := continuous_iterTrajBoltzmann G hs aSeq β Nc r Vb
  have hWpos : ∀ ω, 0 < iterTrajBoltzmann G s aSeq β Nc r Vb ω := fun ω ↦
    iterTrajBoltzmann_pos G hs aSeq β Nc r Vb ω
  have hρpos : ∀ ω, 0 < lowRho s aSeq β Nc r J hr Vb Vo ω := fun ω ↦
    lowRho_pos hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo ω
  have hZb : 0 < ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω ∂(trajHaar4D G Nc r) :=
    hposint hWc hWpos
  have hZρ : 0 < ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
      lowRho s aSeq β Nc r J hr Vb Vo ω ∂(trajHaar4D G Nc r) :=
    hposint (hWc.mul hρc) fun ω ↦ mul_pos (hWpos ω) (hρpos ω)
  -- the law of the conditional mean, as an equality of integrals
  have hE : ∀ {X₁ X₂ : (TrajLink4D Nc r → G) → ℝ},
      iterTrajExpect G s aSeq β Nc r Vb X₁ = iterTrajExpect G s aSeq β Nc r Vb X₂ →
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * X₁ ω ∂(trajHaar4D G Nc r) =
        ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * X₂ ω ∂(trajHaar4D G Nc r) := by
    intro X₁ X₂ h
    unfold iterTrajExpect iterTrajPartition at h
    exact (div_left_inj' hZb.ne').mp h
  have hI2 : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (φ (trajTopConfig Vb ω) * botRatio s aSeq Nc r hr Vb Vo ω) ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (φ (trajTopConfig Vb ω) * lowRho s aSeq β Nc r J hr Vb Vo ω)
        ∂(trajHaar4D G Nc r) :=
    hE (iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (lowPred Nc r J) Vb
      (G_ext := fun ω ↦ φ (trajTopConfig Vb ω)) (Ψ := botRatio s aSeq Nc r hr Vb Vo) hΦc hψc
      (fun _ _ h ↦ congrArg φ (trajTopConfig_congr_off_low J hJ hr Vb h)))
  have hI3 : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        ((1 : ℝ) * botRatio s aSeq Nc r hr Vb Vo ω) ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        ((1 : ℝ) * lowRho s aSeq β Nc r J hr Vb Vo ω) ∂(trajHaar4D G Nc r) :=
    hE (iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (lowPred Nc r J) Vb
      (G_ext := fun _ ↦ (1 : ℝ)) (Ψ := botRatio s aSeq Nc r hr Vb Vo) continuous_const hψc
      (fun _ _ _ ↦ rfl))
  have hI4 : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (lowRho s aSeq β Nc r J hr Vb Vo ω * φ (trajTopConfig Vb ω)) ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        (lowRho s aSeq β Nc r J hr Vb Vo ω * levelBlock s aSeq β Nc r J φ Vb ω)
        ∂(trajHaar4D G Nc r) :=
    hE (iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (levelAbovePred Nc r J) Vb
      (G_ext := lowRho s aSeq β Nc r J hr Vb Vo) (Ψ := fun ω ↦ φ (trajTopConfig Vb ω))
      hρc hΦc
      (fun _ _ h ↦ lowRho_congr hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax Vb Vo
        (fun q hq ↦ h q (fun hab ↦ by
          have h' : J ≤ q.1.1 := hab
          omega))))
  have hI5 : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        ((1 : ℝ) * φ (trajTopConfig Vb ω)) ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
        ((1 : ℝ) * levelBlock s aSeq β Nc r J φ Vb ω) ∂(trajHaar4D G Nc r) :=
    hE (iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r (levelAbovePred Nc r J) Vb
      (G_ext := fun _ ↦ (1 : ℝ)) (Ψ := fun ω ↦ φ (trajTopConfig Vb ω)) continuous_const hΦc
      (fun _ _ _ ↦ rfl))
  -- the weight at the other coarsest field
  have hWo : ∀ ω, iterTrajBoltzmann G s aSeq β Nc r Vo ω =
      iterTrajBoltzmann G s aSeq β Nc r Vb ω * botRatio s aSeq Nc r hr Vb Vo ω := fun ω ↦
    iterTrajBoltzmann_eq_mul_botRatio hs aSeq β Nc r hr Vb Vo ω
  have hnumeq : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vo ω * φ (trajTopConfig Vo ω)
        ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω *
        levelBlock s aSeq β Nc r J φ Vb ω ∂(trajHaar4D G Nc r) := by
    calc ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vo ω * φ (trajTopConfig Vo ω)
          ∂(trajHaar4D G Nc r)
        = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            (φ (trajTopConfig Vb ω) * botRatio s aSeq Nc r hr Vb Vo ω)
            ∂(trajHaar4D G Nc r) := hcongr fun ω ↦ by
          rw [hWo ω, trajTopConfig_eq_of_pos Vo Vb ω hr]
          ring
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            (φ (trajTopConfig Vb ω) * lowRho s aSeq β Nc r J hr Vb Vo ω)
            ∂(trajHaar4D G Nc r) := hI2
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            (lowRho s aSeq β Nc r J hr Vb Vo ω * φ (trajTopConfig Vb ω))
            ∂(trajHaar4D G Nc r) := hcongr fun ω ↦ by ring
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            (lowRho s aSeq β Nc r J hr Vb Vo ω * levelBlock s aSeq β Nc r J φ Vb ω)
            ∂(trajHaar4D G Nc r) := hI4
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω *
            levelBlock s aSeq β Nc r J φ Vb ω ∂(trajHaar4D G Nc r) :=
          hcongr fun ω ↦ by ring
  have hdeneq : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vo ω ∂(trajHaar4D G Nc r) =
      ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω
        ∂(trajHaar4D G Nc r) := by
    calc ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vo ω ∂(trajHaar4D G Nc r)
        = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            ((1 : ℝ) * botRatio s aSeq Nc r hr Vb Vo ω) ∂(trajHaar4D G Nc r) :=
          hcongr fun ω ↦ by rw [hWo ω, one_mul]
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
            ((1 : ℝ) * lowRho s aSeq β Nc r J hr Vb Vo ω) ∂(trajHaar4D G Nc r) := hI3
      _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω
            ∂(trajHaar4D G Nc r) := hcongr fun ω ↦ by rw [one_mul]
  -- the pinned block at the base field through the level block at `J`
  have ha : pinnedBlock s aSeq β Nc r φ Vb =
      (∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * levelBlock s aSeq β Nc r J φ Vb ω
          ∂(trajHaar4D G Nc r)) /
        ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω ∂(trajHaar4D G Nc r) := by
    have h5 : ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * φ (trajTopConfig Vb ω)
          ∂(trajHaar4D G Nc r) =
        ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * levelBlock s aSeq β Nc r J φ Vb ω
          ∂(trajHaar4D G Nc r) := by
      calc ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * φ (trajTopConfig Vb ω)
            ∂(trajHaar4D G Nc r)
          = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
              ((1 : ℝ) * φ (trajTopConfig Vb ω)) ∂(trajHaar4D G Nc r) :=
            hcongr fun ω ↦ by rw [one_mul]
        _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω *
              ((1 : ℝ) * levelBlock s aSeq β Nc r J φ Vb ω) ∂(trajHaar4D G Nc r) := hI5
        _ = ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * levelBlock s aSeq β Nc r J φ Vb ω
              ∂(trajHaar4D G Nc r) := hcongr fun ω ↦ by rw [one_mul]
    unfold pinnedBlock iterTrajExpect iterTrajPartition
    rw [h5]
  have hVo : pinnedBlock s aSeq β Nc r φ Vo =
      (∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω *
          levelBlock s aSeq β Nc r J φ Vb ω ∂(trajHaar4D G Nc r)) /
        ∫ ω, iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω
          ∂(trajHaar4D G Nc r) := by
    unfold pinnedBlock iterTrajExpect iterTrajPartition
    rw [hnumeq, hdeneq]
  -- the level block at `J` stays within `K` of the pinned block at the base field
  have hΓK : ∀ ω : TrajLink4D Nc r → G,
      levelBlock s aSeq β Nc r J φ Vb ω - pinnedBlock s aSeq β Nc r φ Vb ≤ K := by
    intro ω
    have hlow : ∀ ω₂ : TrajLink4D Nc r → G,
        levelBlock s aSeq β Nc r J φ Vb ω - K ≤ levelBlock s aSeq β Nc r J φ Vb ω₂ := by
      intro ω₂
      have := hK Vb ω Vb ω₂
      linarith
    have hsub : ∀ q : TrajLink4D Nc r,
        levelAbovePred Nc r J q → levelAbovePred Nc r 0 q := fun q _ ↦ Nat.zero_le _
    have hmean := le_trajCondExpect_of_le hs aSeq β Nc r (levelAbovePred Nc r 0) Vb hΓc hlow ω
    have htw : trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r 0)
        (levelBlock s aSeq β Nc r J φ Vb) Vb ω = levelBlock s aSeq β Nc r 0 φ Vb ω :=
      trajCondExpect_tower G hs aSeq β Nc r (levelAbovePred Nc r J)
        (levelAbovePred Nc r 0) hsub Vb hΦc ω
    rw [htw, ← pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ Vb ω] at hmean
    linarith
  -- the two weights are within the ratio
  have hflat := lowRho_flat hs hb aSeq β Nc r J hJ hr h1J hamax0 hamax hα Vb Vo
  have h1 : ∀ ω : TrajLink4D Nc r → G,
      softLam aSeq b amax Nc r J * (lowRho s aSeq β Nc r J hr Vb Vo (fun _ ↦ 1) *
          iterTrajBoltzmann G s aSeq β Nc r Vb ω) ≤
        iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (hflat ω (fun _ ↦ 1)) (hWpos ω).le
    linarith [h]
  have h2 : ∀ ω : TrajLink4D Nc r → G,
      softLam aSeq b amax Nc r J * (iterTrajBoltzmann G s aSeq β Nc r Vb ω *
          lowRho s aSeq β Nc r J hr Vb Vo ω) ≤
        lowRho s aSeq β Nc r J hr Vb Vo (fun _ ↦ 1) *
          iterTrajBoltzmann G s aSeq β Nc r Vb ω := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (hflat (fun _ ↦ 1) ω) (hWpos ω).le
    linarith [h]
  have hmain := ratio_mean_sub_le_of_two_sided (trajHaar4D G Nc r)
    (fun ω ↦ iterTrajBoltzmann G s aSeq β Nc r Vb ω * lowRho s aSeq β Nc r J hr Vb Vo ω)
    (fun ω ↦ iterTrajBoltzmann G s aSeq β Nc r Vb ω)
    (fun ω ↦ levelBlock s aSeq β Nc r J φ Vb ω)
    (hint (hWc.mul hρc)) (hint hWc) (hint ((hWc.mul hρc).mul hΓc)) (hint (hWc.mul hΓc))
    (fun ω ↦ (hWpos ω).le) (softLam_nonneg aSeq b amax Nc r J) rfl rfl rfl rfl hZρ hZb
    h1 h2 ha hΓK
  rw [hVo]
  exact hmain

/-- **THE SOFT BLOCK.** For `2 ≤ J ≤ r`, sharpness at most `amax` at the rungs `1` to
    `J - 1` with `softAlpha amax b < 1`, and a continuous function `φ`: FROM the oscillation
    at most `K` of the level block at `J`, the level block at `0` has oscillation at most
    `(1 - softLam ^ 2) K`. No hypothesis on the weight above the level `J`. -/
theorem levelBlock_zero_oscLe_of_softBlock {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) :
    OscLe (levelBlock s aSeq β Nc r 0 φ) ((1 - softLam aSeq b amax Nc r J ^ 2) * K) := by
  intro V ω V' ω'
  rw [← pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V ω,
    ← pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V' ω']
  exact softBlock_pinnedBlock_sub_le hs hb aSeq β Nc r J hJ h1J hamax0 hamax hα hφ hK V' V

/-- **THE SOFT BLOCK ON CELLS.** Base cells that are each the sum of at most `D` cells of the
    level `J`: FROM the oscillation at most `K` of the level blocks at `J` of the cells of the
    level `J`, the level blocks at `0` of the base cells have oscillation at most
    `D (1 - softLam ^ 2) K`. -/
theorem softBlock_cells_oscLe {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    {ι ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (φ₀ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (φJ : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ) (anc : ι' → ι)
    (hφJ : ∀ c', Continuous (φJ c'))
    (hsum : ∀ (c : ι) (U : Link4D (scaleBox4D r Nc) → G),
      φ₀ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c), φJ c' U)
    {D : ℕ} (hcard : ∀ c : ι, (Finset.univ.filter (fun c' ↦ anc c' = c)).card ≤ D) :
    ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι', OscLe (levelBlock s aSeq β Nc r J (φJ c')) K) →
      ∀ c : ι, OscLe (levelBlock s aSeq β Nc r 0 (φ₀ c))
        ((D : ℝ) * ((1 - softLam aSeq b amax Nc r J ^ 2) * K)) := by
  intro K hK0 hK c V ω V' ω'
  have hE := softErr_nonneg hs hb aSeq Nc r J hJ h1J hamax0 hamax hα
  have hfac : 0 ≤ (1 - softLam aSeq b amax Nc r J ^ 2) * K :=
    mul_nonneg (one_sub_softLam_sq_nonneg aSeq b amax Nc r J hE) hK0
  have hfun : φ₀ c = fun U ↦ ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c), φJ c' U :=
    funext (hsum c)
  rw [hfun, levelBlock_finset_sum hs aSeq β Nc r 0 _ φJ (fun c' _ ↦ hφJ c') V ω,
    levelBlock_finset_sum hs aSeq β Nc r 0 _ φJ (fun c' _ ↦ hφJ c') V' ω',
    ← Finset.sum_sub_distrib]
  have hcard' : ((Finset.univ.filter (fun c' ↦ anc c' = c)).card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hcard c
  calc ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c),
        (levelBlock s aSeq β Nc r 0 (φJ c') V ω - levelBlock s aSeq β Nc r 0 (φJ c') V' ω')
      ≤ ∑ _c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c),
          (1 - softLam aSeq b amax Nc r J ^ 2) * K := Finset.sum_le_sum fun c' _ ↦
        levelBlock_zero_oscLe_of_softBlock hs hb aSeq β Nc r J hJ h1J hamax0 hamax hα
          (hφJ c') (hK c') V ω V' ω'
    _ = ((Finset.univ.filter (fun c' ↦ anc c' = c)).card : ℝ) *
          ((1 - softLam aSeq b amax Nc r J ^ 2) * K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * ((1 - softLam aSeq b amax Nc r J ^ 2) * K) :=
        mul_le_mul_of_nonneg_right hcard' hfac

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE RUNGS ABOVE A LEVEL.** For cells at the levels `J` to `r` with a rung statement of
    factor `Θ j` at every rung `J ≤ j < r` and a bound `K_fine` at the finest level, the level
    blocks at `J` of the cells of the level `J` have oscillation at most
    `K_fine ∏_{J ≤ j < r} Θ j`. -/
theorem levelBlock_oscLe_of_rungs_above {s : G → ℝ} (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r)
    (ι : ℕ → Type*) (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j) {K_fine : ℝ} (hKf : 0 ≤ K_fine)
    (hfine : ∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine)
    (hrung : ∀ j, J ≤ j → j < r → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) (Θ j * K)) :
    ∀ c : ι J, OscLe (levelBlock s aSeq β Nc r J (φ J c))
      (K_fine * ∏ j ∈ Finset.Ico J r, Θ j) := by
  have key : ∀ (k j : ℕ), j + k = r → J ≤ j → ∀ c : ι j,
      OscLe (levelBlock s aSeq β Nc r j (φ j c))
        (K_fine * ∏ i ∈ Finset.Ico j r, Θ i) := by
    intro k
    induction k with
    | zero =>
      intro j hj _ c
      have hjr : j = r := by omega
      subst hjr
      simpa using hfine c
    | succ k ih =>
      intro j hj hJj c
      have hlt : j < r := by omega
      have hnext := ih (j + 1) (by omega) (by omega)
      have hK0 : 0 ≤ K_fine * ∏ i ∈ Finset.Ico (j + 1) r, Θ i :=
        mul_nonneg hKf (Finset.prod_nonneg fun i _ ↦ hΘ i)
      have h := hrung j hJj hlt _ hK0 hnext c
      rw [Finset.prod_eq_prod_Ico_succ_bot hlt]
      exact h.mono (le_of_eq (by ring))
  exact fun c ↦ key (r - J) J (by omega) le_rfl c

end SoftBlock

/-! ## Section 7 (`SBR7`). The soft block under the rungs above it, and the walk -/

section RungsAboveAndWalk

/-- With the factor `1 + ε j` at the stiff rungs and `16` at the others, the product of the
    factors of the rungs `J ≤ j < r` is at most `16 ^ (number of other rungs) exp (Σ ε j)`. -/
theorem prod_Ico_two_regimes_le (stiff : ℕ → Prop) [DecidablePred stiff] (ε : ℕ → ℝ)
    (hε : ∀ j, 0 ≤ ε j) (J r : ℕ) :
    ∏ j ∈ Finset.Ico J r, (if stiff j then 1 + ε j else (16 : ℝ)) ≤
      (16 : ℝ) ^ ((Finset.Ico J r).filter (fun j ↦ ¬ stiff j)).card *
        Real.exp (∑ j ∈ Finset.Ico J r, ε j) := by
  rw [Finset.prod_ite]
  have h1 : ∏ j ∈ (Finset.Ico J r).filter stiff, (1 + ε j) ≤
      Real.exp (∑ j ∈ Finset.Ico J r, ε j) := by
    calc ∏ j ∈ (Finset.Ico J r).filter stiff, (1 + ε j)
        ≤ ∏ j ∈ (Finset.Ico J r).filter stiff, Real.exp (ε j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hε j])
            (fun j _ ↦ by linarith [Real.add_one_le_exp (ε j)])
      _ = Real.exp (∑ j ∈ (Finset.Ico J r).filter stiff, ε j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ j ∈ Finset.Ico J r, ε j) := Real.exp_le_exp.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ hε j)
  rw [Finset.prod_const, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SOFT BLOCK UNDER THE RUNGS ABOVE IT.** Cells at the levels `J` to `r` (at most 16
    children each), base cells that are each the sum of at most `D` cells of the level `J`:
    FROM the rung statement with the factor `1 + ε j` at the stiff rungs `J ≤ j < r`, at most
    `n_x` rungs `J ≤ j < r` that are not stiff, the bound `K_fine` at the finest level, and
    sharpness at most `amax` at the rungs `1` to `J - 1` with `softAlpha amax b < 1`: the
    level blocks at `0` of the base cells have oscillation at most
    `D (1 - softLam ^ 2) K_fine 16 ^ n_x exp (Σ ε j)`. -/
theorem levelBlock_oscLe_of_softBlock_and_stiff_rungs {s : G → ℝ} (hs : Continuous s)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ j c, Continuous (φ j c)) (parent : ∀ j, ι (j + 1) → ι j)
    (hsum : ∀ j, J ≤ j → j < r → ∀ (c : ι j) (U : Link4D (scaleBox4D r Nc) → G),
      φ j c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U)
    (hchild : ∀ j, J ≤ j → j < r → ∀ c : ι j,
      (Finset.univ.filter (fun c' ↦ parent j c' = c)).card ≤ 16)
    {ι₀ : Type*} [DecidableEq ι₀] (φ₀ : ι₀ → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (anc : ι J → ι₀)
    (hsum₀ : ∀ (c : ι₀) (U : Link4D (scaleBox4D r Nc) → G),
      φ₀ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c), φ J c' U)
    {D : ℕ} (hcard₀ : ∀ c : ι₀, (Finset.univ.filter (fun c' ↦ anc c' = c)).card ≤ D)
    (stiff : ℕ → Prop) [DecidablePred stiff] (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j) {n_x : ℕ}
    (hband : ((Finset.Ico J r).filter (fun j ↦ ¬ stiff j)).card ≤ n_x)
    (hstiff : ∀ j, J ≤ j → j < r → stiff j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) ((1 + ε j) * K))
    {K_fine : ℝ} (hKf : 0 ≤ K_fine)
    (hfine : ∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine) :
    ∀ c : ι₀, OscLe (levelBlock s aSeq β Nc r 0 (φ₀ c))
      ((D : ℝ) * ((1 - softLam aSeq b amax Nc r J ^ 2) *
        (K_fine * (16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.Ico J r, ε j)))) := by
  have hΘ : ∀ j, (0 : ℝ) ≤ (if stiff j then 1 + ε j else 16) := by
    intro j
    by_cases h : stiff j
    · rw [ite_eq_left h]
      linarith [hε j]
    · rw [ite_eq_right h]
      norm_num
  have hrung : ∀ j, J ≤ j → j < r → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c))
        ((if stiff j then 1 + ε j else 16) * K) := by
    intro j hJj hlt K hK hch c
    by_cases hst : stiff j
    · rw [ite_eq_left hst]
      exact hstiff j hJj hlt hst K hK hch c
    · rw [ite_eq_right hst]
      have hfun : φ j c =
          fun U ↦ ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U :=
        funext (hsum j hJj hlt c)
      rw [hfun]
      refine (levelBlock_oscLe_sum_children hs aSeq β Nc r j _ (φ (j + 1))
        (fun c' _ ↦ hφ (j + 1) c') (fun c' _ ↦ hch c')).mono ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hchild j hJj hlt c) hK
  have hup := levelBlock_oscLe_of_rungs_above aSeq β Nc r J hJ ι φ _ hΘ hKf hfine hrung
  have hprod := prod_Ico_two_regimes_le stiff ε hε J r
  have h16 : (16 : ℝ) ^ ((Finset.Ico J r).filter (fun j ↦ ¬ stiff j)).card ≤
      (16 : ℝ) ^ n_x := pow_le_pow_right₀ (by norm_num) hband
  have hKup : ∀ c : ι J, OscLe (levelBlock s aSeq β Nc r J (φ J c))
      (K_fine * (16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.Ico J r, ε j)) := fun c ↦
    (hup c).mono (by
      calc K_fine * ∏ j ∈ Finset.Ico J r, (if stiff j then 1 + ε j else (16 : ℝ))
          ≤ K_fine * ((16 : ℝ) ^ ((Finset.Ico J r).filter (fun j ↦ ¬ stiff j)).card *
              Real.exp (∑ j ∈ Finset.Ico J r, ε j)) := mul_le_mul_of_nonneg_left hprod hKf
        _ ≤ K_fine * ((16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.Ico J r, ε j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le) hKf
        _ = K_fine * (16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.Ico J r, ε j) := by ring)
  exact softBlock_cells_oscLe hs hb aSeq β Nc r J hJ h1J hamax0 hamax hα φ₀ (φ J) anc
    (hφ J) hsum₀ hcard₀ _ (by positivity) hKup

/-- **BASE CELLS OF BOUNDED OSCILLATION** of one ladder at one coupling: at most `C` continuous
    cells that sum to the plaquette sum, with level blocks at the level `0` of oscillation at
    most `K₀`. -/
def BaseCellsOscHyp (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (K₀ : ℝ) (C : ℕ) : Prop :=
  ∃ (ι₀ : Type) (_ : Fintype ι₀) (φ₀ : ι₀ → (Link4D (scaleBox4D r Nc) → G) → ℝ),
    (∀ c, Continuous (φ₀ c)) ∧ (∀ U, ∑ c, φ₀ c U = plaqSum s U) ∧
    Fintype.card ι₀ ≤ C ∧ ∀ c, OscLe (levelBlock s aSeq β Nc r 0 (φ₀ c)) K₀

/-- **THE RUNG STATEMENTS OF ONE LADDER WITH A SOFT BLOCK** at one coupling: cells at the
    levels `J` to `r` (at most 16 children each), at most `C` base cells that sum to the
    plaquette sum, each the sum of at most `D` cells of the level `J`; stiff rungs
    `J ≤ j < r` with the rung statement of factor `1 + ε j`, at most `n_x` rungs `J ≤ j < r`
    that are not stiff; `Σ ε j ≤ E`; the bound `K_fine` at the finest level. The rungs below
    `J` carry no statement: they are read through the sharpness alone. -/
def SoftBlockRungsHyp (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r J : ℕ) (K_fine : ℝ) (n_x : ℕ) (E : ℝ) (C D : ℕ) : Prop :=
  ∃ (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (_ : ∀ j, DecidableEq (ι j))
    (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ) (parent : ∀ j, ι (j + 1) → ι j)
    (ι₀ : Type) (_ : Fintype ι₀) (_ : DecidableEq ι₀)
    (φ₀ : ι₀ → (Link4D (scaleBox4D r Nc) → G) → ℝ) (anc : ι J → ι₀)
    (stiff : ℕ → Prop) (_ : DecidablePred stiff) (ε : ℕ → ℝ),
    (∀ j c, Continuous (φ j c)) ∧
    (∀ c, Continuous (φ₀ c)) ∧
    (∀ U, ∑ c, φ₀ c U = plaqSum s U) ∧
    Fintype.card ι₀ ≤ C ∧
    (∀ (c : ι₀) (U : Link4D (scaleBox4D r Nc) → G),
      φ₀ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ anc c' = c), φ J c' U) ∧
    (∀ c : ι₀, (Finset.univ.filter (fun c' ↦ anc c' = c)).card ≤ D) ∧
    (∀ j, J ≤ j → j < r → ∀ (c : ι j) (U : Link4D (scaleBox4D r Nc) → G),
      φ j c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U) ∧
    (∀ j, J ≤ j → j < r → ∀ c : ι j,
      (Finset.univ.filter (fun c' ↦ parent j c' = c)).card ≤ 16) ∧
    (∀ j, 0 ≤ ε j) ∧
    (∑ j ∈ Finset.Ico J r, ε j ≤ E) ∧
    ((Finset.Ico J r).filter (fun j ↦ ¬ stiff j)).card ≤ n_x ∧
    (∀ j, J ≤ j → j < r → stiff j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) ((1 + ε j) * K)) ∧
    (∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine)

/-- **THE BASE CELLS FROM A SOFT BLOCK.** FROM the rung statements of a ladder with a soft
    block, the sharpness at most `amax` at the rungs `1` to `J - 1`, `softAlpha amax b < 1`
    and the number `D (1 - softLam ^ 2) K_fine 16 ^ n_x exp E ≤ K₀`: base cells of oscillation
    at most `K₀`. -/
theorem baseCellsOsc_of_softBlockRungs {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) {aSeq : ℕ → ℝ} {β : ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {r J : ℕ} (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ} (hamax0 : 0 ≤ amax)
    (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax) (hα : softAlpha amax b < 1)
    {K_fine : ℝ} {n_x : ℕ} {E : ℝ} {C D : ℕ} (hKf : 0 ≤ K_fine)
    (h : SoftBlockRungsHyp s aSeq β Nc r J K_fine n_x E C D) {K₀ : ℝ}
    (hK₀ : (D : ℝ) * ((1 - softLam aSeq b amax Nc r J ^ 2) *
      (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) ≤ K₀) :
    BaseCellsOscHyp s aSeq β Nc r K₀ C := by
  obtain ⟨ι, hF, hDec, φ, parent, ι₀, hF₀, hD₀, φ₀, anc, stiff, hds, ε, hc, hc₀, hsum0,
    hcard, hsumanc, hcardanc, hsum, hchild, hε, hE, hband, hstiff, hfine⟩ := h
  have hmain := levelBlock_oscLe_of_softBlock_and_stiff_rungs hs hb aSeq β Nc r J hJ h1J
    hamax0 hamax hα ι φ hc parent hsum hchild φ₀ anc hsumanc hcardanc stiff ε hε hband
    hstiff hKf hfine
  have hE' := softErr_nonneg hs hb aSeq Nc r J hJ h1J hamax0 hamax hα
  have h1 := one_sub_softLam_sq_nonneg aSeq b amax Nc r J hE'
  have h16 : (0 : ℝ) ≤ K_fine * (16 : ℝ) ^ n_x := mul_nonneg hKf (by positivity)
  refine ⟨ι₀, hF₀, φ₀, hc₀, hsum0, hcard, fun c ↦ (hmain c).mono (le_trans ?_ hK₀)⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) h16) h1) (Nat.cast_nonneg D)

/-- **THE BASE CELLS FROM THE THREE REGIMES** of root 971, FROM the number
    `K_fine 16 ^ n_x exp E ≤ K₀`. -/
theorem baseCellsOsc_of_threeRegimeRungs {s : G → ℝ} (hs : Continuous s) {aSeq : ℕ → ℝ}
    {β : ℝ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ} {K_fine : ℝ} {n_x : ℕ} {E : ℝ}
    {C : ℕ} (hKf : 0 ≤ K_fine) (h : ThreeRegimeRungsHyp s aSeq β Nc r K_fine n_x E C)
    {K₀ : ℝ} (hK₀ : K_fine * (16 : ℝ) ^ n_x * Real.exp E ≤ K₀) :
    BaseCellsOscHyp s aSeq β Nc r K₀ C := by
  obtain ⟨ι₀, hF₀, φ₀, hc₀, hsum0, hcard, ho⟩ := threeRegimeRungs_baseCells hs hKf h
  exact ⟨ι₀, hF₀, φ₀, hc₀, hsum0, hcard, fun c ↦ (ho c).mono hK₀⟩

/-- **THE WALK FROM BASE CELLS OF BOUNDED OSCILLATION.** For a compact connected simple Lie
    group: FROM base cells of oscillation at most `K₀` for the ladders of the half box and of
    the full box, and the mismatch at most `ρ (k + 1)` of the pinned blocks of the whole
    plaquette sum at two reference coarsest fields, at the side `2 ^ k * M_b` and at every
    coupling of the sublevel of that side: unbounded cold. -/
theorem unboundedCold_of_baseCells_osc
    (L : IsCompactConnectedSimpleLieGroup G) {M_b : ℕ} [NeZero M_b]
    {C_h C_f : ℕ} {K₀ ρ : ℝ} (hK₀ : 0 ≤ K₀)
    (hc : 0 < ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) + ρ)
    (hreg : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M_b) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
      ∃ (aSeq_h aSeq_f : ℕ → ℝ) (V₀_h : Link4D (boxHalf4D M_b) → G)
        (V₀_f : Link4D (boxFull4D M_b) → G),
        BaseCellsOscHyp L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k K₀ C_h ∧
        BaseCellsOscHyp L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k K₀ C_f ∧
        |2 * pinnedBlock L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_h -
            pinnedBlock L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_f| ≤ ρ * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hs := L.carrier.continuous_wilsonPlaq
  refine unboundedCold_of_linear_slopes G L (NeZero.pos M_b) hc fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq_h, aSeq_f, V₀_h, V₀_f, ⟨ι_h, hF_h, φ_h, hc_h, hs_h, hcard_h, ho_h⟩,
    ⟨ι_f, hF_f, φ_f, hc_f, hs_f, hcard_f, ho_f⟩, hsh⟩ := hreg k β hβ hcold
  have h := abs_defectSlope_le_of_levelBlock_osc hs aSeq_h aSeq_f β k φ_h φ_f hc_h hc_f
    hs_h hs_f V₀_h V₀_f ho_h ho_f hsh
  have hK0' : (0 : ℝ) ≤ 2 * K₀ := by linarith
  have hch : (Fintype.card ι_h : ℝ) ≤ (C_h : ℝ) := by exact_mod_cast hcard_h
  have hcf : (Fintype.card ι_f : ℝ) ≤ (C_f : ℝ) := by exact_mod_cast hcard_f
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hA : ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K₀) ≤
      ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) :=
    mul_le_mul_of_nonneg_right (by linarith) hK0'
  have hA0 : (0 : ℝ) ≤ ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) :=
    mul_nonneg (by positivity) hK0'
  have hAk : ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) ≤
      ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) * ((k : ℝ) + 1) :=
    le_mul_of_one_le_right hA0 hk1
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)
      ≤ |defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)| := le_abs_self _
    _ ≤ ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K₀) +
          ρ * ((k : ℝ) + 1) := h
    _ ≤ ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) * ((k : ℝ) + 1) + ρ * ((k : ℝ) + 1) := by
        linarith
    _ = (((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * K₀) + ρ) * ((k : ℝ) + 1) := by ring

end RungsAboveAndWalk

end

end Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
