/-
  Aperanton.PinnedBlockOscillationAlongTheRungs4D
  The oscillation of the pinned block followed rung by rung. The level block of a function of
  the finest configuration is its conditional mean over the ladder's links above a level.
  A cell's level block is the conditional mean of the sum of its children's level blocks one
  level up; its oscillation is at most the number of children times theirs. From the rung
  statements of three regimes (a factor `1 + ε` at the stiff rungs, `1 / 2` at the soft
  rungs, the free factor `16` at a bounded number of rungs), a bound of the oscillation of
  the pinned blocks of the base cells; from it and the mismatch at a reference coarsest
  field, the slope of the swap defect and unbounded cold.
-/
import Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

/-!
# The oscillation of the pinned block along the rungs

## What it binds

The ladder of `r` block steps over a coarsest box, the conditional mean over a set of the
ladder's links `trajCondExpect` with its tower rule, the pinned block `pinnedBlock` of root
970 and its bound of the slope `defectSlope` of the swap defect, the last cold coupling
`lastColdOf` and the statement `UnboundedCold`.

## What the module proves

* `PBR1` (`le_trajCondExpect_of_le`, `trajCondExpect_le_of_le`, `trajCondExpect_finset_sum`,
  `trajCondExpect_sub_le_of_pairwise`). THE CONDITIONAL MEAN OVER A SET OF THE LADDER'S
  LINKS: a lower (upper) bound of a continuous function is a lower (upper) bound of its
  conditional mean; the conditional mean of a finite sum of continuous functions is the sum
  of the conditional means; two continuous functions whose values differ by at most `C` at
  every pair of trajectories have conditional means that differ by at most `C`, at every two
  coarsest fields.
* `PBR2` (`levelAbovePred`, `levelBlock`, `continuous_levelBlock`, `OscLe`, `OscLe.mono`,
  `levelBlock_oscLe_of_range`, `levelBlock_eq_trajCondExpect_sum_children`,
  `levelBlock_oscLe_sum_children`, `pinnedBlock_eq_levelBlock_zero`,
  `pinnedBlock_finset_sum`). THE LEVEL BLOCK of a function `φ` of the finest configuration
  at the level `j`: the conditional mean of `φ` over the ladder's links of the levels above
  `j`. `OscLe F K`: the values of `F` at any two pairs (coarsest field, trajectory) differ by
  at most `K`. A function with values in `[m, M]` has every level block of oscillation at
  most `M - m`. THE TOWER OF A CELL: the level block at `j` of a sum over children is the
  conditional mean over the links above `j` of the sum of the children's level blocks at
  `j + 1`. THE FREE FACTOR: so its oscillation is at most the number of children times a
  common bound of theirs. At the level `0` the level block is the pinned block of root 970
  at every trajectory, and the pinned block of a finite sum is the sum of the pinned blocks.
* `PBR3` (`levelBlock_oscLe_of_rungs`, `prod_three_regimes_le`,
  `levelBlock_oscLe_of_three_regimes`). THE COMPOSITION ALONG THE RUNGS. For cells at every
  level with a rung statement of factor `Θ j` at every rung `j < r` and a bound `K_fine` at
  the finest level: the level blocks of the cells at the level `0` have oscillation at most
  `K_fine ∏ Θ j`. With the factor `1 + ε j` at the stiff rungs, `1 / 2` at the soft rungs
  and `16` at the others, the product is at most `16 ^ (number of other rungs) exp (Σ ε j)`.
  THE THREE REGIMES: for cells with at most 16 children each, FROM the rung statement with
  the factor `1 + ε j` at the stiff rungs and with the factor `1 / 2` at the soft rungs, at
  most `n_x` rungs that are neither, and `K_fine` at the finest level: the level blocks of
  the cells at the level `0` have oscillation at most `K_fine 16 ^ n_x exp (Σ ε j)`. The
  rungs that are neither stiff nor soft need no hypothesis: the free factor.
* `PBR4` (`abs_defectSlope_le_of_levelBlock_osc`, `ThreeRegimeRungsHyp`,
  `threeRegimeRungs_baseCells`, `unboundedCold_of_three_regimes`). THE SLOPE AND THE WALK. On
  the side `2 ^ r * M_b`: FROM cells of the half box and of the full box that sum to the
  plaquette sum with level blocks at the level `0` of oscillation at most `K`, and the
  mismatch `|2 G_h(V₀) - G_f(V₀')| ≤ ρ` of the pinned blocks of the whole plaquette sum at
  two reference coarsest fields: `|slope| ≤ (card_h + card_f / 2) (2 K) + ρ`.
  `ThreeRegimeRungsHyp` bundles, for one box at one coupling, cells at every level with the
  three regime statements, at most `C` cells at the level `0`, `Σ ε j ≤ E`. For a compact
  connected simple Lie group: FROM `ThreeRegimeRungsHyp` for the half box and the full box
  with one `(K_fine, n_x, E)` and the mismatch at most `ρ (k + 1)` at the side `2 ^ k * M_b`,
  at every coupling of the sublevel of that side: unbounded cold.

## How it meets the other roots

It is Task X1-a of the plan of the seven statements (Phase X, the statement S2): the
composition of the three regimes of rungs into the two numbers that root 970 asks. The
mismatch is free of the cells (`pinnedBlock_finset_sum`). The stiff regime is the statement
of part (b) of the rung tool on block sums (Task A4); the soft regime is Task X1-b; the
number of rungs that are neither is Task X1-c. The count read from root 961 stays seven.

## Its strength

`PBR1`, `PBR2` and the first two statements of `PBR3` have no hypothesis beyond the
continuity and the bounds they name. `levelBlock_oscLe_of_three_regimes` takes the rung
statements of the stiff and of the soft rungs as hypotheses; `PBR4` takes them (through
`ThreeRegimeRungsHyp`) and the mismatch at every coupling of every sublevel; no statement
of the module derives one of them.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function, every coupling, every coarsest box with nonzero sides, every number of
block steps, every decidable set of the ladder's links, every finite family of continuous
cell functions; the slope on the sides `2 ^ r * M_b`, `M_b ≠ 0`; the walk for compact
connected simple Lie groups with the plaquette function of the carrier.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBlockOscillationAlongTheRungs4D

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
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`PBR1`). The conditional mean over a set of the ladder's links -/

/-- **`PBR1` (`le_trajCondExpect_of_le`).** A lower bound of a continuous function of the
    trajectory is a lower bound of its conditional mean over a set of the ladder's links. -/
theorem le_trajCondExpect_of_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {m : ℝ}
    (hm : ∀ ω, m ≤ Ψ ω) (ω : TrajLink4D Nc r → G) :
    m ≤ trajCondExpect G s aSeq β Nc r P Ψ V ω := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hZ := trajCondPartition_pos G hs aSeq β Nc r P V ω
  have hpatch : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hB : Continuous (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V).comp hpatch
  have hΨp : Continuous (fun u_in : Subtype P → G ↦ Ψ (patchTraj P u_in ω)) :=
    hΨ.comp hpatch
  unfold trajCondExpect
  rw [le_div_iff₀ hZ]
  unfold trajCondPartition
  rw [← integral_const_mul]
  refine integral_mono
    ((continuous_const.mul hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hB.mul hΨp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun u_in ↦ ?_
  have hw := iterTrajBoltzmann_pos G hs aSeq β Nc r V (patchTraj P u_in ω)
  calc m * iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω)
      = iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω) * m := mul_comm _ _
    _ ≤ iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω) *
          Ψ (patchTraj P u_in ω) := mul_le_mul_of_nonneg_left (hm _) hw.le

/-- **`PBR1` (`trajCondExpect_le_of_le`).** An upper bound of a continuous function of the
    trajectory is an upper bound of its conditional mean over a set of the ladder's links. -/
theorem trajCondExpect_le_of_le {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ) {M : ℝ}
    (hM : ∀ ω, Ψ ω ≤ M) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β Nc r P Ψ V ω ≤ M := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hZ := trajCondPartition_pos G hs aSeq β Nc r P V ω
  have hpatch : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hB : Continuous (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V).comp hpatch
  have hΨp : Continuous (fun u_in : Subtype P → G ↦ Ψ (patchTraj P u_in ω)) :=
    hΨ.comp hpatch
  unfold trajCondExpect
  rw [div_le_iff₀ hZ]
  unfold trajCondPartition
  rw [← integral_const_mul]
  refine integral_mono
    ((hB.mul hΨp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun u_in ↦ ?_
  have hw := iterTrajBoltzmann_pos G hs aSeq β Nc r V (patchTraj P u_in ω)
  calc iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω) * Ψ (patchTraj P u_in ω)
      ≤ iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω) * M :=
        mul_le_mul_of_nonneg_left (hM _) hw.le
    _ = M * iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω) := mul_comm _ _

/-- **`PBR1` (`trajCondExpect_finset_sum`).** The conditional mean of a finite sum of
    continuous functions is the sum of the conditional means. -/
theorem trajCondExpect_finset_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)
    {ι : Type*} (t : Finset ι) (Ψ : ι → (TrajLink4D Nc r → G) → ℝ)
    (hΨ : ∀ i ∈ t, Continuous (Ψ i)) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β Nc r P (fun ω' ↦ ∑ i ∈ t, Ψ i ω') V ω =
      ∑ i ∈ t, trajCondExpect G s aSeq β Nc r P (Ψ i) V ω := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hpatch : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hB : Continuous (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β Nc r V (patchTraj P u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β Nc r V).comp hpatch
  unfold trajCondExpect
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum t fun i hi ↦
    (hB.mul ((hΨ i hi).comp hpatch)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **`PBR1` (`trajCondExpect_sub_le_of_pairwise`).** Two continuous functions of the
    trajectory whose values differ by at most `C` at every pair of trajectories have
    conditional means that differ by at most `C`, at every two coarsest fields. -/
theorem trajCondExpect_sub_le_of_pairwise {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂) {C : ℝ}
    (hpair : ∀ ω₁ ω₂ : TrajLink4D Nc r → G, Ψ₁ ω₁ - Ψ₂ ω₂ ≤ C)
    (V V' : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β Nc r P Ψ₁ V ω - trajCondExpect G s aSeq β Nc r P Ψ₂ V' ω' ≤
      C := by
  have hlow : ∀ ω₂ : TrajLink4D Nc r → G,
      trajCondExpect G s aSeq β Nc r P Ψ₁ V ω - C ≤ Ψ₂ ω₂ := by
    intro ω₂
    have hup : trajCondExpect G s aSeq β Nc r P Ψ₁ V ω ≤ Ψ₂ ω₂ + C :=
      trajCondExpect_le_of_le hs aSeq β Nc r P V h₁
        (fun ω₁ ↦ by have := hpair ω₁ ω₂; linarith) ω
    linarith
  have h2 := le_trajCondExpect_of_le hs aSeq β Nc r P V' h₂ hlow ω'
  linarith

/-! ## Section 2 (`PBR2`). The level block -/

/-- The links of the ladder at the levels above `j` (the levels `j + 1` to `r`). -/
def levelAbovePred (Nc : Fin 4 → ℕ) (r j : ℕ) (q : TrajLink4D Nc r) : Prop :=
  j ≤ q.1.1

instance instDecidablePredLevelAbovePred (Nc : Fin 4 → ℕ) (r j : ℕ) :
    DecidablePred (levelAbovePred Nc r j) :=
  fun q ↦ inferInstanceAs (Decidable (j ≤ q.1.1))

/-- **`PBR2` (`levelBlock`).** THE LEVEL BLOCK of a function `φ` of the finest configuration
    at the level `j`: the conditional mean of `φ` over the ladder's links of the levels above
    `j`, the coarsest field and the links of the levels up to `j` fixed. -/
def levelBlock (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r j : ℕ) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : ℝ :=
  trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r j)
    (fun ω' ↦ φ (trajTopConfig V ω')) V ω

/-- **`PBR2` (`continuous_levelBlock`).** The level block of a continuous `φ` is continuous
    in the trajectory. -/
theorem continuous_levelBlock {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (V : Link4D Nc → G) :
    Continuous (levelBlock s aSeq β Nc r j φ V) :=
  (continuous_trajCondExpect G hs aSeq β Nc r (levelAbovePred Nc r j) V
    (hφ.comp (continuous_trajTopConfig G V))).2

/-- **`PBR2` (`OscLe`).** A bound `K` of the oscillation of a function of the coarsest field
    and the trajectory: its values at any two pairs differ by at most `K`. -/
def OscLe {Nc : Fin 4 → ℕ} {r : ℕ}
    (F : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ) (K : ℝ) : Prop :=
  ∀ (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (V' : Link4D Nc → G)
    (ω' : TrajLink4D Nc r → G), F V ω - F V' ω' ≤ K

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`PBR2` (`OscLe.mono`).** A bound of the oscillation may be enlarged. -/
theorem OscLe.mono {Nc : Fin 4 → ℕ} {r : ℕ}
    {F : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ} {K K' : ℝ}
    (h : OscLe F K) (hKK : K ≤ K') : OscLe F K' :=
  fun V ω V' ω' ↦ (h V ω V' ω').trans hKK

/-- **`PBR2` (`levelBlock_oscLe_of_range`).** A continuous function with values in `[m, M]`
    has every level block of oscillation at most `M - m`. -/
theorem levelBlock_oscLe_of_range {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {m M : ℝ}
    (hrange : ∀ U, m ≤ φ U ∧ φ U ≤ M) :
    OscLe (levelBlock s aSeq β Nc r j φ) (M - m) := by
  intro V ω V' ω'
  have h1 : levelBlock s aSeq β Nc r j φ V ω ≤ M :=
    trajCondExpect_le_of_le hs aSeq β Nc r (levelAbovePred Nc r j) V
      (hφ.comp (continuous_trajTopConfig G V)) (fun _ ↦ (hrange _).2) ω
  have h2 : m ≤ levelBlock s aSeq β Nc r j φ V' ω' :=
    le_trajCondExpect_of_le hs aSeq β Nc r (levelAbovePred Nc r j) V'
      (hφ.comp (continuous_trajTopConfig G V')) (fun _ ↦ (hrange _).1) ω'
  linarith

/-- **`PBR2` (`levelBlock_eq_trajCondExpect_sum_children`).** THE TOWER OF A CELL: the level
    block at `j` of a sum over children is the conditional mean over the links above `j` of
    the sum of the children's level blocks at `j + 1`. -/
theorem levelBlock_eq_trajCondExpect_sum_children {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {ι' : Type*} (t : Finset ι') (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ' : ∀ c' ∈ t, Continuous (φ' c')) (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U) V ω =
      trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r j)
        (fun ω' ↦ ∑ c' ∈ t, levelBlock s aSeq β Nc r (j + 1) (φ' c') V ω') V ω := by
  have hsub : ∀ q : TrajLink4D Nc r,
      levelAbovePred Nc r (j + 1) q → levelAbovePred Nc r j q :=
    fun q hq ↦ Nat.le_of_succ_le (show j + 1 ≤ q.1.1 from hq)
  have hΨ : Continuous (fun ω' : TrajLink4D Nc r → G ↦
      ∑ c' ∈ t, φ' c' (trajTopConfig V ω')) :=
    continuous_finsetSum t fun c' hc' ↦ (hφ' c' hc').comp (continuous_trajTopConfig G V)
  have htower := trajCondExpect_tower G hs aSeq β Nc r (levelAbovePred Nc r (j + 1))
    (levelAbovePred Nc r j) hsub V hΨ ω
  have hinner : (trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r (j + 1))
      (fun ω' ↦ ∑ c' ∈ t, φ' c' (trajTopConfig V ω')) V) =
      fun ω' ↦ ∑ c' ∈ t, levelBlock s aSeq β Nc r (j + 1) (φ' c') V ω' := by
    funext ω'
    exact trajCondExpect_finset_sum hs aSeq β Nc r (levelAbovePred Nc r (j + 1)) V t
      (fun c' ω'' ↦ φ' c' (trajTopConfig V ω''))
      (fun c' hc' ↦ (hφ' c' hc').comp (continuous_trajTopConfig G V)) ω'
  rw [hinner] at htower
  exact htower.symm

/-- **`PBR2` (`levelBlock_oscLe_sum_children`).** THE FREE FACTOR: the oscillation of the
    level block at `j` of a sum over children is at most the number of children times a
    common bound of the oscillations of the children's level blocks at `j + 1`. -/
theorem levelBlock_oscLe_sum_children {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {ι' : Type*} (t : Finset ι') (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ' : ∀ c' ∈ t, Continuous (φ' c')) {K : ℝ}
    (hK : ∀ c' ∈ t, OscLe (levelBlock s aSeq β Nc r (j + 1) (φ' c')) K) :
    OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U)) ((t.card : ℝ) * K) := by
  intro V ω V' ω'
  rw [levelBlock_eq_trajCondExpect_sum_children hs aSeq β Nc r j t φ' hφ' V ω,
    levelBlock_eq_trajCondExpect_sum_children hs aSeq β Nc r j t φ' hφ' V' ω']
  have hc : ∀ W : Link4D Nc → G, Continuous (fun ω'' : TrajLink4D Nc r → G ↦
      ∑ c' ∈ t, levelBlock s aSeq β Nc r (j + 1) (φ' c') W ω'') := fun W ↦
    continuous_finsetSum t fun c' hc' ↦
      continuous_levelBlock hs aSeq β Nc r (j + 1) (hφ' c' hc') W
  refine trajCondExpect_sub_le_of_pairwise hs aSeq β Nc r (levelAbovePred Nc r j)
    (hc V) (hc V') (fun ω₁ ω₂ ↦ ?_) V V' ω ω'
  rw [← Finset.sum_sub_distrib]
  calc ∑ c' ∈ t, (levelBlock s aSeq β Nc r (j + 1) (φ' c') V ω₁ -
        levelBlock s aSeq β Nc r (j + 1) (φ' c') V' ω₂)
      ≤ ∑ _c' ∈ t, K := Finset.sum_le_sum fun c' hc' ↦ hK c' hc' V ω₁ V' ω₂
    _ = (t.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **`PBR2` (`pinnedBlock_eq_levelBlock_zero`).** At the level `0` the level block of a
    continuous `φ` is its pinned block, at every trajectory. -/
theorem pinnedBlock_eq_levelBlock_zero {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    pinnedBlock s aSeq β Nc r φ V = levelBlock s aSeq β Nc r 0 φ V ω := by
  have hΨ : Continuous (fun ω' : TrajLink4D Nc r → G ↦ φ (trajTopConfig V ω')) :=
    hφ.comp (continuous_trajTopConfig G V)
  have hfun : (fun ω' : TrajLink4D Nc r → G ↦ (1 : ℝ) *
      trajCondExpect G s aSeq β Nc r (levelAbovePred Nc r 0)
        (fun ω'' ↦ φ (trajTopConfig V ω'')) V ω') =
      fun _ ↦ levelBlock s aSeq β Nc r 0 φ V ω := by
    funext ω'
    rw [one_mul]
    exact trajCondExpect_congr_off G s aSeq β Nc r (levelAbovePred Nc r 0) _ V
      (fun q hq ↦ absurd (Nat.zero_le q.1.1) hq)
  have hfun1 : (fun ω' : TrajLink4D Nc r → G ↦ (1 : ℝ) * φ (trajTopConfig V ω')) =
      fun ω' ↦ φ (trajTopConfig V ω') := by
    funext ω'
    rw [one_mul]
  have hlaw := iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β Nc r
    (levelAbovePred Nc r 0) V (G_ext := fun _ ↦ (1 : ℝ))
    (Ψ := fun ω' ↦ φ (trajTopConfig V ω')) continuous_const hΨ (fun _ _ _ ↦ rfl)
  rw [hfun1, hfun, iterTrajExpect_const G hs aSeq β Nc r V] at hlaw
  exact hlaw

/-- **`PBR2` (`pinnedBlock_finset_sum`).** The pinned block of a finite sum of continuous
    functions is the sum of the pinned blocks. -/
theorem pinnedBlock_finset_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ι : Type*} (t : Finset ι) (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ c ∈ t, Continuous (φ c)) (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r (fun U ↦ ∑ c ∈ t, φ c U) V =
      ∑ c ∈ t, pinnedBlock s aSeq β Nc r (φ c) V := by
  have hω : Nonempty (TrajLink4D Nc r → G) := ⟨fun _ ↦ 1⟩
  obtain ⟨ω⟩ := hω
  rw [pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r
    (continuous_finsetSum t fun c hc ↦ hφ c hc) V ω]
  have hsum := trajCondExpect_finset_sum hs aSeq β Nc r (levelAbovePred Nc r 0) V t
    (fun c ω'' ↦ φ c (trajTopConfig V ω''))
    (fun c hc ↦ (hφ c hc).comp (continuous_trajTopConfig G V)) ω
  refine hsum.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
  exact (pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r (hφ c hc) V ω).symm

/-! ## Section 3 (`PBR3`). The composition along the rungs -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`PBR3` (`levelBlock_oscLe_of_rungs`).** For cells at every level with a rung statement
    of factor `Θ j` at every rung `j < r` and a bound `K_fine` at the finest level, the level
    blocks of the cells at the level `0` have oscillation at most `K_fine ∏ Θ j`. -/
theorem levelBlock_oscLe_of_rungs {s : G → ℝ} (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (ι : ℕ → Type*) (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (Θ : ℕ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j) {K_fine : ℝ} (hKf : 0 ≤ K_fine)
    (hfine : ∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine)
    (hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) (Θ j * K)) :
    ∀ c : ι 0, OscLe (levelBlock s aSeq β Nc r 0 (φ 0 c))
      (K_fine * ∏ j ∈ Finset.range r, Θ j) := by
  have key : ∀ (k j : ℕ), j + k = r → ∀ c : ι j,
      OscLe (levelBlock s aSeq β Nc r j (φ j c))
        (K_fine * ∏ i ∈ Finset.Ico j r, Θ i) := by
    intro k
    induction k with
    | zero =>
      intro j hj c
      have hjr : j = r := by omega
      subst hjr
      simpa using hfine c
    | succ k ih =>
      intro j hj c
      have hlt : j < r := by omega
      have hnext := ih (j + 1) (by omega)
      have hK0 : 0 ≤ K_fine * ∏ i ∈ Finset.Ico (j + 1) r, Θ i :=
        mul_nonneg hKf (Finset.prod_nonneg fun i _ ↦ hΘ i)
      have h := hrung j hlt _ hK0 hnext c
      rw [Finset.prod_eq_prod_Ico_succ_bot hlt]
      exact h.mono (le_of_eq (by ring))
  intro c
  have h0 := key r 0 (by omega) c
  rwa [← Finset.range_eq_Ico] at h0

/-- **`PBR3` (`prod_three_regimes_le`).** With the factor `1 + ε j` at the stiff rungs,
    `1 / 2` at the soft rungs and `16` at the others, the product of the factors of the
    first `r` rungs is at most `16 ^ (number of other rungs) exp (Σ ε j)`. -/
theorem prod_three_regimes_le (stiff soft : ℕ → Prop) [DecidablePred stiff]
    [DecidablePred soft] (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j) (r : ℕ) :
    ∏ j ∈ Finset.range r,
        (if stiff j then 1 + ε j else if soft j then (1 / 2 : ℝ) else 16) ≤
      (16 : ℝ) ^ ((Finset.range r).filter (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card *
        Real.exp (∑ j ∈ Finset.range r, ε j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hR : 0 ≤ (16 : ℝ) ^
        ((Finset.range r).filter (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card *
        Real.exp (∑ j ∈ Finset.range r, ε j) := by positivity
    have hexp1 : 1 ≤ Real.exp (ε r) := Real.one_le_exp (hε r)
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hst : stiff r
    · rw [ite_eq_left hst, ite_eq_right (fun h ↦ h.1 hst)]
      have h1 : 1 + ε r ≤ Real.exp (ε r) := by linarith [Real.add_one_le_exp (ε r)]
      exact (mul_le_mul ih h1 (by linarith [hε r]) hR).trans_eq (by ring)
    · rw [ite_eq_right hst]
      by_cases hso : soft r
      · rw [ite_eq_left hso, ite_eq_right (fun h ↦ h.2 hso)]
        exact (mul_le_mul ih (by linarith : (1 / 2 : ℝ) ≤ Real.exp (ε r)) (by norm_num)
          hR).trans_eq (by ring)
      · rw [ite_eq_right hso, ite_eq_left ⟨hst, hso⟩, Finset.card_insert_of_notMem
          (fun h ↦ absurd (Finset.mem_range.mp (Finset.mem_filter.mp h).1) (lt_irrefl r))]
        have h1 := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 16)
        have h2 := le_mul_of_one_le_right (mul_nonneg hR (by norm_num : (0 : ℝ) ≤ 16)) hexp1
        exact (h1.trans h2).trans_eq (by ring)

/-- **`PBR3` (`levelBlock_oscLe_of_three_regimes`).** THE THREE REGIMES. For cells with at
    most 16 children each: FROM the rung statement with the factor `1 + ε j` at the stiff
    rungs and with the factor `1 / 2` at the soft rungs, at most `n_x` rungs that are
    neither, and the bound `K_fine` at the finest level: the level blocks of the cells at
    the level `0` have oscillation at most `K_fine 16 ^ n_x exp (Σ ε j)`. -/
theorem levelBlock_oscLe_of_three_regimes {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ j c, Continuous (φ j c)) (parent : ∀ j, ι (j + 1) → ι j)
    (hsum : ∀ j, j < r → ∀ (c : ι j) (U : Link4D (scaleBox4D r Nc) → G),
      φ j c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U)
    (hchild : ∀ j, j < r → ∀ c : ι j,
      (Finset.univ.filter (fun c' ↦ parent j c' = c)).card ≤ 16)
    (stiff soft : ℕ → Prop) [DecidablePred stiff] [DecidablePred soft]
    (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j) {n_x : ℕ}
    (hband : ((Finset.range r).filter (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card ≤ n_x)
    (hstiff : ∀ j, j < r → stiff j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) ((1 + ε j) * K))
    (hsoft : ∀ j, j < r → soft j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) (K / 2))
    {K_fine : ℝ} (hKf : 0 ≤ K_fine)
    (hfine : ∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine) :
    ∀ c : ι 0, OscLe (levelBlock s aSeq β Nc r 0 (φ 0 c))
      (K_fine * (16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.range r, ε j)) := by
  have hΘ : ∀ j, (0 : ℝ) ≤ (if stiff j then 1 + ε j else if soft j then (1 / 2 : ℝ) else 16) := by
    intro j
    split_ifs
    · linarith [hε j]
    · norm_num
    · norm_num
  have hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c))
        ((if stiff j then 1 + ε j else if soft j then (1 / 2 : ℝ) else 16) * K) := by
    intro j hlt K hK hch c
    by_cases hst : stiff j
    · rw [ite_eq_left hst]
      exact hstiff j hlt hst K hK hch c
    · rw [ite_eq_right hst]
      by_cases hso : soft j
      · rw [ite_eq_left hso]
        exact (hsoft j hlt hso K hK hch c).mono (le_of_eq (by ring))
      · rw [ite_eq_right hso]
        have hfun : φ j c = fun U ↦
            ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U :=
          funext (hsum j hlt c)
        rw [hfun]
        refine (levelBlock_oscLe_sum_children hs aSeq β Nc r j
          (Finset.univ.filter (fun c' ↦ parent j c' = c)) (φ (j + 1))
          (fun c' _ ↦ hφ (j + 1) c') (fun c' _ ↦ hch c')).mono ?_
        have hcard : ((Finset.univ.filter (fun c' ↦ parent j c' = c)).card : ℝ) ≤ 16 := by
          exact_mod_cast hchild j hlt c
        exact mul_le_mul_of_nonneg_right hcard hK
  have hmain := levelBlock_oscLe_of_rungs aSeq β Nc r ι φ
    (fun j ↦ if stiff j then 1 + ε j else if soft j then (1 / 2 : ℝ) else 16) hΘ hKf hfine
    hrung
  intro c
  refine (hmain c).mono ?_
  have hprod := prod_three_regimes_le stiff soft ε hε r
  have hpow : (16 : ℝ) ^ ((Finset.range r).filter (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card ≤
      (16 : ℝ) ^ n_x := pow_le_pow_right₀ (by norm_num) hband
  have hexp : 0 ≤ Real.exp (∑ j ∈ Finset.range r, ε j) := (Real.exp_pos _).le
  calc K_fine * ∏ j ∈ Finset.range r,
        (if stiff j then 1 + ε j else if soft j then (1 / 2 : ℝ) else 16)
      ≤ K_fine * ((16 : ℝ) ^ ((Finset.range r).filter
          (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card * Real.exp (∑ j ∈ Finset.range r, ε j)) :=
        mul_le_mul_of_nonneg_left hprod hKf
    _ ≤ K_fine * ((16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.range r, ε j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hexp) hKf
    _ = K_fine * (16 : ℝ) ^ n_x * Real.exp (∑ j ∈ Finset.range r, ε j) := by ring

/-! ## Section 4 (`PBR4`). The slope and the walk -/

/-- **`PBR4` (`abs_defectSlope_le_of_levelBlock_osc`).** On the side `2 ^ r * M_b`: FROM cells
    of the half box and of the full box that sum to the plaquette sum, with level blocks at
    the level `0` of oscillation at most `K`, and the mismatch at most `ρ` of the pinned
    blocks of the whole plaquette sum at two reference coarsest fields: the slope of the
    swap defect is at most `(card_h + card_f / 2) (2 K) + ρ` in absolute value. -/
theorem abs_defectSlope_le_of_levelBlock_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    {ι_h ι_f : Type*} [Fintype ι_h] [Fintype ι_f]
    (φ_h : ι_h → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : ι_f → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U) {K ρ : ℝ}
    (V₀_h : Link4D (boxHalf4D M_b) → G) (V₀_f : Link4D (boxFull4D M_b) → G)
    (hosc_h : ∀ c, OscLe (levelBlock s aSeq_h β (boxHalf4D M_b) r 0 (φ_h c)) K)
    (hosc_f : ∀ c, OscLe (levelBlock s aSeq_f β (boxFull4D M_b) r 0 (φ_f c)) K)
    (hshield : |2 * pinnedBlock s aSeq_h β (boxHalf4D M_b) r (plaqSum s) V₀_h -
        pinnedBlock s aSeq_f β (boxFull4D M_b) r (plaqSum s) V₀_f| ≤ ρ) :
    |defectSlope s β (2 ^ r * M_b)| ≤
      ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * (2 * K) + ρ := by
  have hfun_h : (plaqSum s : (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_h c U := funext fun U ↦ (hsum_h U).symm
  have hfun_f : (plaqSum s : (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_f c U := funext fun U ↦ (hsum_f U).symm
  have hcent_h : pinnedBlock s aSeq_h β (boxHalf4D M_b) r (plaqSum s) V₀_h =
      ∑ c, pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V₀_h := by
    rw [hfun_h]
    exact pinnedBlock_finset_sum hs aSeq_h β (boxHalf4D M_b) r Finset.univ φ_h
      (fun c _ ↦ hφ_h c) V₀_h
  have hcent_f : pinnedBlock s aSeq_f β (boxFull4D M_b) r (plaqSum s) V₀_f =
      ∑ c, pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V₀_f := by
    rw [hfun_f]
    exact pinnedBlock_finset_sum hs aSeq_f β (boxFull4D M_b) r Finset.univ φ_f
      (fun c _ ↦ hφ_f c) V₀_f
  rw [hcent_h, hcent_f] at hshield
  have habs_h : ∀ (c : ι_h) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V -
        pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V₀_h| ≤ 2 * K / 2 := by
    intro c V
    have hω : Nonempty (TrajLink4D (boxHalf4D M_b) r → G) := ⟨fun _ ↦ 1⟩
    obtain ⟨ω⟩ := hω
    rw [pinnedBlock_eq_levelBlock_zero hs aSeq_h β (boxHalf4D M_b) r (hφ_h c) V ω,
      pinnedBlock_eq_levelBlock_zero hs aSeq_h β (boxHalf4D M_b) r (hφ_h c) V₀_h ω]
    have h1 := hosc_h c V ω V₀_h ω
    have h2 := hosc_h c V₀_h ω V ω
    rw [abs_le]
    constructor <;> linarith
  have habs_f : ∀ (c : ι_f) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V -
        pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V₀_f| ≤ 2 * K / 2 := by
    intro c V
    have hω : Nonempty (TrajLink4D (boxFull4D M_b) r → G) := ⟨fun _ ↦ 1⟩
    obtain ⟨ω⟩ := hω
    rw [pinnedBlock_eq_levelBlock_zero hs aSeq_f β (boxFull4D M_b) r (hφ_f c) V ω,
      pinnedBlock_eq_levelBlock_zero hs aSeq_f β (boxFull4D M_b) r (hφ_f c) V₀_f ω]
    have h1 := hosc_f c V ω V₀_f ω
    have h2 := hosc_f c V₀_f ω V ω
    rw [abs_le]
    constructor <;> linarith
  exact abs_defectSlope_le_of_pinnedBlock_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
    hsum_h hsum_f _ _ habs_h habs_f hshield

/-- **`PBR4` (`ThreeRegimeRungsHyp`).** THE THREE REGIME STATEMENTS OF ONE LADDER at one
    coupling: cells at every level (at most `C` at the level `0`, at most 16 children each)
    whose level-`0` cells sum to the plaquette sum; stiff rungs with the rung statement of
    factor `1 + ε j`, soft rungs with the rung statement of factor `1 / 2`, at most `n_x`
    rungs that are neither; `Σ ε j ≤ E`; the bound `K_fine` at the finest level. -/
def ThreeRegimeRungsHyp (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (K_fine : ℝ) (n_x : ℕ) (E : ℝ) (C : ℕ) : Prop :=
  ∃ (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (_ : ∀ j, DecidableEq (ι j))
    (φ : ∀ j, ι j → (Link4D (scaleBox4D r Nc) → G) → ℝ) (parent : ∀ j, ι (j + 1) → ι j)
    (stiff soft : ℕ → Prop) (_ : DecidablePred stiff) (_ : DecidablePred soft)
    (ε : ℕ → ℝ),
    (∀ j c, Continuous (φ j c)) ∧
    (∀ U, ∑ c, φ 0 c U = plaqSum s U) ∧
    Fintype.card (ι 0) ≤ C ∧
    (∀ j, j < r → ∀ (c : ι j) (U : Link4D (scaleBox4D r Nc) → G),
      φ j c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent j c' = c), φ (j + 1) c' U) ∧
    (∀ j, j < r → ∀ c : ι j,
      (Finset.univ.filter (fun c' ↦ parent j c' = c)).card ≤ 16) ∧
    (∀ j, 0 ≤ ε j) ∧
    (∑ j ∈ Finset.range r, ε j ≤ E) ∧
    ((Finset.range r).filter (fun j ↦ ¬ stiff j ∧ ¬ soft j)).card ≤ n_x ∧
    (∀ j, j < r → stiff j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) ((1 + ε j) * K)) ∧
    (∀ j, j < r → soft j → ∀ K : ℝ, 0 ≤ K →
      (∀ c' : ι (j + 1), OscLe (levelBlock s aSeq β Nc r (j + 1) (φ (j + 1) c')) K) →
      ∀ c : ι j, OscLe (levelBlock s aSeq β Nc r j (φ j c)) (K / 2)) ∧
    (∀ c : ι r, OscLe (levelBlock s aSeq β Nc r r (φ r c)) K_fine)

/-- **`PBR4` (`threeRegimeRungs_baseCells`).** FROM the three regime statements of a ladder:
    base cells, at most `C` of them, continuous, that sum to the plaquette sum, with level
    blocks at the level `0` of oscillation at most `K_fine 16 ^ n_x exp E`. -/
theorem threeRegimeRungs_baseCells {s : G → ℝ} (hs : Continuous s) {aSeq : ℕ → ℝ} {β : ℝ}
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ} {K_fine : ℝ} {n_x : ℕ} {E : ℝ} {C : ℕ}
    (hKf : 0 ≤ K_fine) (h : ThreeRegimeRungsHyp s aSeq β Nc r K_fine n_x E C) :
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (φ₀ : ι₀ → (Link4D (scaleBox4D r Nc) → G) → ℝ),
      (∀ c, Continuous (φ₀ c)) ∧ (∀ U, ∑ c, φ₀ c U = plaqSum s U) ∧
      Fintype.card ι₀ ≤ C ∧
      ∀ c, OscLe (levelBlock s aSeq β Nc r 0 (φ₀ c))
        (K_fine * (16 : ℝ) ^ n_x * Real.exp E) := by
  obtain ⟨ι, hF, hD, φ, parent, stiff, soft, hds, hdso, ε, hc, hsum0, hcard, hsum, hchild,
    hε, hE, hband, hstiff, hsoft, hfine⟩ := h
  have hmain := levelBlock_oscLe_of_three_regimes hs aSeq β Nc r ι φ hc parent hsum hchild
    stiff soft ε hε hband hstiff hsoft hKf hfine
  refine ⟨ι 0, hF 0, φ 0, hc 0, hsum0, hcard, fun c ↦ (hmain c).mono ?_⟩
  have h16 : (0 : ℝ) ≤ K_fine * (16 : ℝ) ^ n_x := mul_nonneg hKf (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) h16

/-- **`PBR4` (`unboundedCold_of_three_regimes`).** THE WALK FROM THE THREE REGIMES. For a
    compact connected simple Lie group: FROM the three regime statements of the ladders of
    the half box and of the full box with one `(K_fine, n_x, E)`, and the mismatch at most
    `ρ (k + 1)` of the pinned blocks of the whole plaquette sum at two reference coarsest
    fields, at the side `2 ^ k * M_b` and at every coupling of the sublevel of that side:
    unbounded cold. -/
theorem unboundedCold_of_three_regimes
    (L : IsCompactConnectedSimpleLieGroup G) {M_b : ℕ} [NeZero M_b]
    {C_h C_f n_x : ℕ} {K_fine E ρ : ℝ} (hKf : 0 ≤ K_fine)
    (hc : 0 < ((C_h : ℝ) + (C_f : ℝ) / 2) *
      (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) + ρ)
    (hreg : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M_b) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
      ∃ (aSeq_h aSeq_f : ℕ → ℝ) (V₀_h : Link4D (boxHalf4D M_b) → G)
        (V₀_f : Link4D (boxFull4D M_b) → G),
        ThreeRegimeRungsHyp L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k K_fine n_x E
          C_h ∧
        ThreeRegimeRungsHyp L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k K_fine n_x E
          C_f ∧
        |2 * pinnedBlock L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_h -
            pinnedBlock L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_f| ≤ ρ * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hs := L.carrier.continuous_wilsonPlaq
  refine unboundedCold_of_linear_slopes G L (NeZero.pos M_b) hc fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq_h, aSeq_f, V₀_h, V₀_f, hreg_h, hreg_f, hsh⟩ := hreg k β hβ hcold
  obtain ⟨ι_h, hF_h, φ_h, hc_h, hs_h, hcard_h, ho_h⟩ :=
    threeRegimeRungs_baseCells hs hKf hreg_h
  obtain ⟨ι_f, hF_f, φ_f, hc_f, hs_f, hcard_f, ho_f⟩ :=
    threeRegimeRungs_baseCells hs hKf hreg_f
  have h := abs_defectSlope_le_of_levelBlock_osc hs aSeq_h aSeq_f β k φ_h φ_f hc_h hc_f
    hs_h hs_f V₀_h V₀_f ho_h ho_f hsh
  have hK0 : (0 : ℝ) ≤ 2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hKf (by positivity)) (Real.exp_pos _).le)
  have hch : (Fintype.card ι_h : ℝ) ≤ (C_h : ℝ) := by exact_mod_cast hcard_h
  have hcf : (Fintype.card ι_f : ℝ) ≤ (C_f : ℝ) := by exact_mod_cast hcard_f
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hA : ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) *
      (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) ≤
      ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) :=
    mul_le_mul_of_nonneg_right (by linarith) hK0
  have hA0 : (0 : ℝ) ≤ ((C_h : ℝ) + (C_f : ℝ) / 2) *
      (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) :=
    mul_nonneg (by positivity) hK0
  have hAk : ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) ≤
      ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) *
        ((k : ℝ) + 1) := le_mul_of_one_le_right hA0 hk1
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)
      ≤ |defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)| := le_abs_self _
    _ ≤ ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) *
          (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) + ρ * ((k : ℝ) + 1) := h
    _ ≤ ((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) *
          ((k : ℝ) + 1) + ρ * ((k : ℝ) + 1) := by linarith
    _ = (((C_h : ℝ) + (C_f : ℝ) / 2) * (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) + ρ) *
          ((k : ℝ) + 1) := by ring

end

end Aperanton.PinnedBlockOscillationAlongTheRungs4D
