/-
  Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
  The slope of the swap defect read through the ladder. The mean action of a box is the mean,
  under the weight of the coarsest field, of the pinned blocks: the ladder's means of the cell
  sums at a fixed coarsest field. From a bound of the oscillation of the pinned blocks of the
  half box and of the full box, and a bound of the mismatch of their centres, a bound of the
  slope; with bounds linear in the number of doublings, unbounded cold.
-/
import Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
import Aperanton.RungOrbitUnboundedCold4D

/-!
# The slope of the swap defect through the pinned block

## What it binds

The swap defect `swapDefect4D` of the half box `(L, 2L, 2L, 2L)` and the full box
`(2L, 2L, 2L, 2L)` and its slope in the coupling `defectSlope` (twice the mean action of the
half box minus the mean action of the full box, `hasDerivAt_swapDefect4D`), Wilson's
expectation `ymExpect4D` of the plaquette sum `plaqSum`, the ladder of `r` block steps over a
coarsest box with its weight of the coarsest field `iterStapledBoltzmann4D` and its mean at a
fixed coarsest field `iterTrajExpect`, the last cold coupling `lastColdOf` and the statement
`UnboundedCold`.

## What the module proves

* `SPB1` (`pinnedBlock`, `ymExpect4D_eq_coarse_integral_pinnedBlock`,
  `ymExpect4D_le_of_pinnedBlock_le`, `le_ymExpect4D_of_le_pinnedBlock`,
  `abs_ymExpect4D_sum_sub_le_of_pinnedBlock`). THE MEAN THROUGH THE PINNED BLOCK. The pinned
  block of a function `φ` of the finest configuration is the ladder's mean of `φ` at a fixed
  coarsest field `V`. For a continuous `φ`, Wilson's mean of `φ` on the finest box is the
  integral of the pinned block against the weight of the coarsest field, divided by the
  partition function. So an upper bound of the pinned block at every `V` is an upper bound of
  Wilson's mean, and the same for a lower bound; for a finite family of cell functions whose
  pinned blocks stay within `δ` of centres `g c` at every `V`, Wilson's mean of the sum is
  within `card · δ` of the sum of the centres.
* `SPB2` (`abs_defectSlope_le_of_pinnedBlock_osc`,
  `abs_defectSlope_le_of_pinnedBlock_osc_baseCells`,
  `swapDefect4D_slope_le_of_pinnedBlock_osc`). THE SLOPE THROUGH THE PINNED BLOCKS. On the
  side `2 ^ r * M_b`, with the half box and the full box each reached by `r` block steps from
  the base boxes of the side `M_b`: FROM cell functions of each box that sum to the plaquette
  sum, pinned blocks within `K₀ / 2` of centres at every coarsest field (an oscillation at
  most `K₀` of each pinned block), and the mismatch of the centres
  `|2 Σ g_h − Σ g_f| ≤ ρ` (the shield's remainder): the slope of the swap defect is at most
  `(card_h + card_f / 2) K₀ + ρ` in absolute value. With one cell at each site of the base
  boxes this is `16 M_b ^ 4 K₀ + ρ`, and at `M_b = 8` (sixteen cells a side in the full base
  box) it is `65536 K₀ + ρ`.
* `SPB3` (`unboundedCold_of_pinnedBlock_osc_linear`). THE WALK. For a compact connected
  simple Lie group: FROM the hypotheses of `SPB2` with `K₀ (k + 1)` and `ρ (k + 1)` at the
  side `2 ^ k * M_b`, at every coupling of the sublevel of that side (at or above its last
  cold coupling, with the defect at most `1 / 75`), and `16 M_b ^ 4 K₀ + ρ > 0`: unbounded
  cold.
* `SPB4` (`pinnedBlock_zero_rungs`, `pinnedBlock_zero_sharpness_eq_ymExpect4D`,
  `su2_exists_pinnedBlock_const_and_slope_pos`). THE BEDS. With no rung the pinned block of
  `φ` is `φ`. With at least one rung and every sharpness `0`, the pinned block of a
  continuous `φ` is Wilson's mean of `φ` at every coarsest field: it does not move, the
  centres are Wilson's means of the cells, `K₀ = 0`, and the bound of `SPB2` is
  `|slope| ≤ ρ` with `ρ` the absolute value of the slope itself: the bound is attained, and
  all of the slope sits in the mismatch of the centres. THE MISMATCH CANNOT BE LEFT OUT: for
  SU(2), on every side `2 ^ (r + 1) * M_b` and beyond every coupling there is a coupling at
  which every pinned block of the ladder at the sharpness `0` has oscillation `0` and the
  slope is positive (the library's `su2Slope_pos_beyond`).

## How it meets the other roots

It is Task X0 of the plan of the seven statements (Phase X, the statement S2). The library's
walks (`unboundedCold_of_linear_slopes`, root 701's criterion) ask a bound of the slope on
the sublevel of every doubling; `SPB2` gives that bound from the ladder's coin, the
oscillation of the pinned block in the coarsest field, which is what the rung theorem
estimates rung by rung (Task X1). The disintegration is root 845's
(`iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect`) with the top marginal
`iterTowerExpect4D_topConfig_eq_ymExpect4D`. The count read from root 961 stays seven.

## Its strength

`SPB1` and `SPB4` have no hypothesis beyond the continuity they name. `SPB2` takes the
bounds of the pinned blocks and the mismatch of the centres as hypotheses; `SPB3` takes them
at every coupling of every sublevel; no statement of the module derives one of them. The
sharpness sequences of the two ladders are free in `SPB2` and `SPB3`.

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every continuous
plaquette function, every coupling, every coarsest box with nonzero sides, every number of
block steps, every finite family of continuous cell functions; `SPB2` on the sides
`2 ^ r * M_b`, `M_b ≠ 0`; `SPB3` for compact connected simple Lie groups with the plaquette
function of the carrier.
-/

set_option autoImplicit false

namespace Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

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
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`SPB1`). The mean through the pinned block -/

/-- **`SPB1` (`pinnedBlock`).** THE PINNED BLOCK of a function `φ` of the finest
    configuration: the ladder's mean of `φ` at a fixed coarsest field `V`. -/
def pinnedBlock (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  iterTrajExpect G s aSeq β Nc r V (fun ω ↦ φ (trajTopConfig V ω))

/-- **`SPB1` (`ymExpect4D_eq_coarse_integral_pinnedBlock`).** Wilson's mean of a continuous
    `φ` on the finest box is the integral of its pinned block against the weight of the
    coarsest field, divided by the partition function of the finest box. -/
theorem ymExpect4D_eq_coarse_integral_pinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (scaleBox4D r Nc) φ =
      (∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β Nc r V *
          pinnedBlock s aSeq β Nc r φ V ∂(linkHaar4D G Nc)) /
        wilsonPartition4D G s β (scaleBox4D r Nc) := by
  have hΨ : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      φ (trajTopConfig q.1 q.2)) := hφ.comp (continuous_trajTopConfig_joint G Nc r)
  have hcoarse :=
    (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β).1 Nc r hΨ
  have htop : (fun tr : ScaleTower4D G Nc r ↦
        φ (trajTopConfig (towerToTrajHomeomorph G Nc r tr).1
          (towerToTrajHomeomorph G Nc r tr).2)) =
      fun tr ↦ φ (towerTopConfig r tr) := by
    funext tr
    rw [(towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β Nc r tr).2.1]
  rw [← iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β Nc r hφ, ← htop]
  exact hcoarse

/-- The pinned block of `φ - C` is the pinned block of `φ` minus `C`. -/
private lemma pinnedBlock_sub_const {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) (C : ℝ)
    (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc r (fun U ↦ φ U - C) V = pinnedBlock s aSeq β Nc r φ V - C := by
  have h := iterTrajExpect_sub_cont G hs aSeq β Nc r V
    (Ψ₁ := fun ω ↦ φ (trajTopConfig V ω)) (Ψ₂ := fun _ ↦ C)
    (hφ.comp (continuous_trajTopConfig G V)) continuous_const
  rw [iterTrajExpect_const G hs aSeq β Nc r V C] at h
  exact h

/-- The weight of the coarsest field is positive. -/
private lemma iterStapledBoltzmann4D_pos_spb {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V : Link4D Nc → G) : 0 < iterStapledBoltzmann4D G s aSeq β Nc r V :=
  iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β)
    (fun _ ↦ Real.exp_pos _) V

/-- Wilson's mean of `φ - C` is Wilson's mean of `φ` minus `C`. -/
private lemma ymExpect4D_sub_const_spb {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {φ : (Link4D N → G) → ℝ} (hφ : Continuous φ)
    (C : ℝ) :
    ymExpect4D G s β N (fun U ↦ φ U - C) = ymExpect4D G s β N φ - C := by
  have h := ymExpect4D_sub (G := G) hs β (F := φ) (H := fun _ ↦ C) hφ continuous_const
  rw [ymExpect4D_const hs β C] at h
  exact h

/-- **`SPB1` (`ymExpect4D_le_of_pinnedBlock_le`).** An upper bound of the pinned block at
    every coarsest field is an upper bound of Wilson's mean. -/
theorem ymExpect4D_le_of_pinnedBlock_le {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hle : ∀ V : Link4D Nc → G, pinnedBlock s aSeq β Nc r φ V ≤ C) :
    ymExpect4D G s β (scaleBox4D r Nc) φ ≤ C := by
  have hφC : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ φ U - C) :=
    hφ.sub continuous_const
  have hint : (∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β Nc r V *
      pinnedBlock s aSeq β Nc r (fun U ↦ φ U - C) V ∂(linkHaar4D G Nc)) ≤ 0 := by
    refine integral_nonpos fun V ↦ ?_
    have hw := iterStapledBoltzmann4D_pos_spb hs aSeq β Nc r V
    have hp : pinnedBlock s aSeq β Nc r (fun U ↦ φ U - C) V ≤ 0 := by
      rw [pinnedBlock_sub_const hs aSeq β Nc r hφ C V]
      exact sub_nonpos.mpr (hle V)
    exact mul_nonpos_of_nonneg_of_nonpos hw.le hp
  have hZ := wilsonPartition4D_pos G hs β (scaleBox4D r Nc)
  have h3 : ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ φ U - C) ≤ 0 := by
    rw [ymExpect4D_eq_coarse_integral_pinnedBlock hs aSeq β Nc r hφC]
    exact div_nonpos_of_nonpos_of_nonneg hint hZ.le
  rw [ymExpect4D_sub_const_spb hs β hφ C] at h3
  linarith

/-- **`SPB1` (`le_ymExpect4D_of_le_pinnedBlock`).** A lower bound of the pinned block at
    every coarsest field is a lower bound of Wilson's mean. -/
theorem le_ymExpect4D_of_le_pinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hge : ∀ V : Link4D Nc → G, C ≤ pinnedBlock s aSeq β Nc r φ V) :
    C ≤ ymExpect4D G s β (scaleBox4D r Nc) φ := by
  have hφC : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ φ U - C) :=
    hφ.sub continuous_const
  have hint : 0 ≤ (∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β Nc r V *
      pinnedBlock s aSeq β Nc r (fun U ↦ φ U - C) V ∂(linkHaar4D G Nc)) := by
    refine integral_nonneg fun V ↦ ?_
    have hw := iterStapledBoltzmann4D_pos_spb hs aSeq β Nc r V
    have hp : 0 ≤ pinnedBlock s aSeq β Nc r (fun U ↦ φ U - C) V := by
      rw [pinnedBlock_sub_const hs aSeq β Nc r hφ C V]
      exact sub_nonneg.mpr (hge V)
    exact mul_nonneg hw.le hp
  have hZ := wilsonPartition4D_pos G hs β (scaleBox4D r Nc)
  have h3 : 0 ≤ ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ φ U - C) := by
    rw [ymExpect4D_eq_coarse_integral_pinnedBlock hs aSeq β Nc r hφC]
    exact div_nonneg hint hZ.le
  rw [ymExpect4D_sub_const_spb hs β hφ C] at h3
  linarith

/-- **`SPB1` (`abs_ymExpect4D_sum_sub_le_of_pinnedBlock`).** For a finite family of
    continuous cell functions whose pinned blocks stay within `δ` of centres `g c` at every
    coarsest field, Wilson's mean of the sum is within `card · δ` of the sum of the centres. -/
theorem abs_ymExpect4D_sum_sub_le_of_pinnedBlock {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {ι : Type*} [Fintype ι] (φ : ι → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ : ∀ c, Continuous (φ c)) (g : ι → ℝ) {δ : ℝ}
    (hosc : ∀ (c : ι) (V : Link4D Nc → G),
      |pinnedBlock s aSeq β Nc r (φ c) V - g c| ≤ δ) :
    |ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ∑ c, φ c U) - ∑ c, g c| ≤
      (Fintype.card ι : ℝ) * δ := by
  have hterm : ∀ c : ι, |ymExpect4D G s β (scaleBox4D r Nc) (φ c) - g c| ≤ δ := by
    intro c
    have hup := ymExpect4D_le_of_pinnedBlock_le hs aSeq β Nc r (hφ c) (C := g c + δ)
      (fun V ↦ by have := (abs_le.mp (hosc c V)).2; linarith)
    have hlo := le_ymExpect4D_of_le_pinnedBlock hs aSeq β Nc r (hφ c) (C := g c - δ)
      (fun V ↦ by have := (abs_le.mp (hosc c V)).1; linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [ymExpect4D_sum hs β Finset.univ φ (fun c _ ↦ hφ c), ← Finset.sum_sub_distrib]
  calc |∑ c, (ymExpect4D G s β (scaleBox4D r Nc) (φ c) - g c)|
      ≤ ∑ c, |ymExpect4D G s β (scaleBox4D r Nc) (φ c) - g c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : ι, δ := Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (Fintype.card ι : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Section 2 (`SPB2`). The slope through the pinned blocks -/

omit [T2Space G] [SecondCountableTopology G] in
/-- Wilson's mean of the plaquette sum on two boxes that are equal. -/
private lemma ymExpect4D_plaqSum_congr_box {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (s : G → ℝ) (β : ℝ) :
    ymExpect4D G s β N₂ (plaqSum s) = ymExpect4D G s β N₁ (plaqSum s) := by
  subst h
  rfl

/-- **`SPB2` (`abs_defectSlope_le_of_pinnedBlock_osc`).** THE SLOPE THROUGH THE PINNED
    BLOCKS. On the side `2 ^ r * M_b`: FROM cell functions of the half box and of the full
    box that sum to the plaquette sum, pinned blocks within `K₀ / 2` of centres at every
    coarsest field of the base boxes, and the mismatch `|2 Σ g_h - Σ g_f| ≤ ρ` of the
    centres: the slope of the swap defect is at most `(card_h + card_f / 2) K₀ + ρ` in
    absolute value. -/
theorem abs_defectSlope_le_of_pinnedBlock_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    {ι_h ι_f : Type*} [Fintype ι_h] [Fintype ι_f]
    (φ_h : ι_h → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : ι_f → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : ι_h → ℝ) (g_f : ι_f → ℝ) {K₀ ρ : ℝ}
    (hosc_h : ∀ (c : ι_h) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : ι_f) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V - g_f c| ≤ K₀ / 2)
    (hshield : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ) :
    |defectSlope s β (2 ^ r * M_b)| ≤
      ((Fintype.card ι_h : ℝ) + (Fintype.card ι_f : ℝ) / 2) * K₀ + ρ := by
  have hL : 0 < 2 ^ r * M_b := Nat.mul_pos (pow_pos two_pos r) (NeZero.pos M_b)
  have : NeZero (2 ^ r * M_b) := ⟨hL.ne'⟩
  have hH : meanActionHalf s β (2 ^ r * M_b) =
      ymExpect4D G s β (scaleBox4D r (boxHalf4D M_b)) (plaqSum s) := by
    rw [meanActionHalf_of_pos s β hL]
    exact ymExpect4D_plaqSum_congr_box (scaleBox4D_boxHalf4D r M_b) s β
  have hF : meanActionFull s β (2 ^ r * M_b) =
      ymExpect4D G s β (scaleBox4D r (boxFull4D M_b)) (plaqSum s) := by
    rw [meanActionFull_of_pos s β hL]
    exact ymExpect4D_plaqSum_congr_box (scaleBox4D_boxFull4D r M_b) s β
  have hfun_h : (plaqSum s : (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_h c U := funext fun U ↦ (hsum_h U).symm
  have hfun_f : (plaqSum s : (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ) =
      fun U ↦ ∑ c, φ_f c U := funext fun U ↦ (hsum_f U).symm
  have hEh := abs_ymExpect4D_sum_sub_le_of_pinnedBlock hs aSeq_h β (boxHalf4D M_b) r φ_h
    hφ_h g_h hosc_h
  have hEf := abs_ymExpect4D_sum_sub_le_of_pinnedBlock hs aSeq_f β (boxFull4D M_b) r φ_f
    hφ_f g_f hosc_f
  rw [← hfun_h] at hEh
  rw [← hfun_f] at hEf
  unfold defectSlope
  rw [hH, hF]
  have h1 := abs_le.mp hEh
  have h2 := abs_le.mp hEf
  have h3 := abs_le.mp hshield
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The number of sites of the half base box and of the full base box. -/
private lemma card_site4D_boxHalf_boxFull (M_b : ℕ) [NeZero M_b] :
    (Fintype.card (Site4D (boxHalf4D M_b)) : ℝ) = 8 * (M_b : ℝ) ^ 4 ∧
    (Fintype.card (Site4D (boxFull4D M_b)) : ℝ) = 16 * (M_b : ℝ) ^ 4 := by
  refine ⟨?_, ?_⟩
  · rw [card_site4D, Nat.cast_prod, boxHalf4D_prod]
  · rw [card_site4D, Nat.cast_prod, boxFull4D_prod]

/-- **`SPB2` (`abs_defectSlope_le_of_pinnedBlock_osc_baseCells`).** With one cell at each
    site of the base boxes of the side `M_b`: the slope of the swap defect on the side
    `2 ^ r * M_b` is at most `16 M_b ^ 4 K₀ + ρ` in absolute value. -/
theorem abs_defectSlope_le_of_pinnedBlock_osc_baseCells {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    (φ_h : Site4D (boxHalf4D M_b) → (Link4D (scaleBox4D r (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : Site4D (boxFull4D M_b) → (Link4D (scaleBox4D r (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : Site4D (boxHalf4D M_b) → ℝ) (g_f : Site4D (boxFull4D M_b) → ℝ) {K₀ ρ : ℝ}
    (hosc_h : ∀ (c : Site4D (boxHalf4D M_b)) (V : Link4D (boxHalf4D M_b) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D M_b) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : Site4D (boxFull4D M_b)) (V : Link4D (boxFull4D M_b) → G),
      |pinnedBlock s aSeq_f β (boxFull4D M_b) r (φ_f c) V - g_f c| ≤ K₀ / 2)
    (hshield : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ) :
    |defectSlope s β (2 ^ r * M_b)| ≤ 16 * (M_b : ℝ) ^ 4 * K₀ + ρ := by
  have h := abs_defectSlope_le_of_pinnedBlock_osc hs aSeq_h aSeq_f β r φ_h φ_f hφ_h hφ_f
    hsum_h hsum_f g_h g_f hosc_h hosc_f hshield
  obtain ⟨hch, hcf⟩ := card_site4D_boxHalf_boxFull M_b
  rw [hch, hcf] at h
  calc |defectSlope s β (2 ^ r * M_b)|
      ≤ (8 * (M_b : ℝ) ^ 4 + 16 * (M_b : ℝ) ^ 4 / 2) * K₀ + ρ := h
    _ = 16 * (M_b : ℝ) ^ 4 * K₀ + ρ := by ring

/-- **`SPB2` (`swapDefect4D_slope_le_of_pinnedBlock_osc`).** THE FORM OF THE PLAN: with the
    base boxes of the side `8` (sixteen cells a side in the full base box), the slope of the
    swap defect on the side `2 ^ r * 8` is at most `65536 K₀ + ρ` in absolute value. -/
theorem swapDefect4D_slope_le_of_pinnedBlock_osc {s : G → ℝ} (hs : Continuous s)
    (aSeq_h aSeq_f : ℕ → ℝ) (β : ℝ) (r : ℕ)
    (φ_h : Site4D (boxHalf4D 8) → (Link4D (scaleBox4D r (boxHalf4D 8)) → G) → ℝ)
    (φ_f : Site4D (boxFull4D 8) → (Link4D (scaleBox4D r (boxFull4D 8)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U)
    (g_h : Site4D (boxHalf4D 8) → ℝ) (g_f : Site4D (boxFull4D 8) → ℝ) {K₀ ρ : ℝ}
    (hosc_h : ∀ (c : Site4D (boxHalf4D 8)) (V : Link4D (boxHalf4D 8) → G),
      |pinnedBlock s aSeq_h β (boxHalf4D 8) r (φ_h c) V - g_h c| ≤ K₀ / 2)
    (hosc_f : ∀ (c : Site4D (boxFull4D 8)) (V : Link4D (boxFull4D 8) → G),
      |pinnedBlock s aSeq_f β (boxFull4D 8) r (φ_f c) V - g_f c| ≤ K₀ / 2)
    (hshield : |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ) :
    |defectSlope s β (2 ^ r * 8)| ≤ 65536 * K₀ + ρ := by
  have h := abs_defectSlope_le_of_pinnedBlock_osc_baseCells hs aSeq_h aSeq_f β (M_b := 8) r
    φ_h φ_f hφ_h hφ_f hsum_h hsum_f g_h g_f hosc_h hosc_f hshield
  have h8 : (16 : ℝ) * ((8 : ℕ) : ℝ) ^ 4 = 65536 := by norm_num
  rw [h8] at h
  exact h

/-! ## Section 3 (`SPB3`). The walk -/

/-- **`SPB3` (`unboundedCold_of_pinnedBlock_osc_linear`).** THE WALK. For a compact
    connected simple Lie group: FROM the hypotheses of `SPB2` with `K₀ (k + 1)` and
    `ρ (k + 1)` at the side `2 ^ k * M_b`, at every coupling of the sublevel of that side,
    and `16 M_b ^ 4 K₀ + ρ > 0`: unbounded cold. -/
theorem unboundedCold_of_pinnedBlock_osc_linear
    (L : IsCompactConnectedSimpleLieGroup G) {M_b : ℕ} [NeZero M_b] {K₀ ρ : ℝ}
    (hc : 0 < 16 * (M_b : ℝ) ^ 4 * K₀ + ρ)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M_b) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
      ∃ (aSeq_h aSeq_f : ℕ → ℝ)
        (φ_h : Site4D (boxHalf4D M_b) → (Link4D (scaleBox4D k (boxHalf4D M_b)) → G) → ℝ)
        (φ_f : Site4D (boxFull4D M_b) → (Link4D (scaleBox4D k (boxFull4D M_b)) → G) → ℝ)
        (g_h : Site4D (boxHalf4D M_b) → ℝ) (g_f : Site4D (boxFull4D M_b) → ℝ),
        (∀ c, Continuous (φ_h c)) ∧ (∀ c, Continuous (φ_f c)) ∧
        (∀ U, ∑ c, φ_h c U = plaqSum L.carrier.wilsonPlaq U) ∧
        (∀ U, ∑ c, φ_f c U = plaqSum L.carrier.wilsonPlaq U) ∧
        (∀ (c : Site4D (boxHalf4D M_b)) (V : Link4D (boxHalf4D M_b) → G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k (φ_h c) V - g_h c| ≤
            K₀ * ((k : ℝ) + 1) / 2) ∧
        (∀ (c : Site4D (boxFull4D M_b)) (V : Link4D (boxFull4D M_b) → G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k (φ_f c) V - g_f c| ≤
            K₀ * ((k : ℝ) + 1) / 2) ∧
        |2 * ∑ c, g_h c - ∑ c, g_f c| ≤ ρ * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_slopes G L (NeZero.pos M_b) hc fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq_h, aSeq_f, φ_h, φ_f, g_h, g_f, hc_h, hc_f, hs_h, hs_f, ho_h, ho_f, hsh⟩ :=
    hpin k β hβ hcold
  have h := abs_defectSlope_le_of_pinnedBlock_osc_baseCells
    L.carrier.continuous_wilsonPlaq aSeq_h aSeq_f β k φ_h φ_f hc_h hc_f hs_h hs_f g_h g_f
    ho_h ho_f hsh
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)
      ≤ |defectSlope L.carrier.wilsonPlaq β (2 ^ k * M_b)| := le_abs_self _
    _ ≤ 16 * (M_b : ℝ) ^ 4 * (K₀ * ((k : ℝ) + 1)) + ρ * ((k : ℝ) + 1) := h
    _ = (16 * (M_b : ℝ) ^ 4 * K₀ + ρ) * ((k : ℝ) + 1) := by ring

/-! ## Section 4 (`SPB4`). Two beds -/

/-- **`SPB4` (`pinnedBlock_zero_rungs`).** With no rung the pinned block of `φ` is `φ`. -/
theorem pinnedBlock_zero_rungs {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (φ : (Link4D (scaleBox4D 0 Nc) → G) → ℝ)
    (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc 0 φ V = φ V :=
  iterTrajExpect_const G hs aSeq β Nc 0 V (φ V)

/-- **`SPB4` (`pinnedBlock_zero_sharpness_eq_ymExpect4D`).** With at least one rung and
    every sharpness `0`, the pinned block of a continuous `φ` is Wilson's mean of `φ` at
    every coarsest field. -/
theorem pinnedBlock_zero_sharpness_eq_ymExpect4D {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hφ : Continuous φ)
    (V : Link4D Nc → G) :
    pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) φ V =
      ymExpect4D G s β (scaleBox4D (r + 1) Nc) φ := by
  have hB : ∀ (W : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G),
      iterTrajBoltzmann G s (fun _ ↦ 0) β Nc (r + 1) W ω =
        wilsonBoltzmann4D s β (trajTopConfig W ω) := by
    intro W ω
    unfold iterTrajBoltzmann
    rw [Finset.prod_eq_one fun j _ ↦ stapledBlockKer_zero G s _ _, mul_one]
  have hconst : ∀ V' : Link4D Nc → G,
      pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) φ V' =
        pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) φ V := by
    intro V'
    unfold pinnedBlock iterTrajExpect iterTrajPartition
    simp only [hB]
    rfl
  refine le_antisymm ?_ ?_
  · exact le_ymExpect4D_of_le_pinnedBlock hs (fun _ ↦ 0) β Nc (r + 1) hφ
      (fun V' ↦ (hconst V').ge)
  · exact ymExpect4D_le_of_pinnedBlock_le hs (fun _ ↦ 0) β Nc (r + 1) hφ
      (fun V' ↦ (hconst V').le)

/-- **`SPB4` (`su2_exists_pinnedBlock_const_and_slope_pos`).** THE MISMATCH OF THE CENTRES
    CANNOT BE LEFT OUT. For SU(2), on every side `2 ^ (r + 1) * M_b` and beyond every
    coupling, there is a coupling at which every pinned block of the ladder at the sharpness
    `0` is constant in the coarsest field (oscillation `0`) and the slope of the swap defect
    is positive. So a bound of the slope by a multiple of the oscillation alone is false. -/
theorem su2_exists_pinnedBlock_const_and_slope_pos {M_b : ℕ} [NeZero M_b] (r : ℕ)
    (β₀ : ℝ) :
    ∃ β : ℝ, β₀ < β ∧
      (∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
        {φ : (Link4D (scaleBox4D (r + 1) Nc) → SU2Group) → ℝ}, Continuous φ →
        ∀ V V' : Link4D Nc → SU2Group,
          pinnedBlock su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (fun _ ↦ 0) β
              Nc (r + 1) φ V =
            pinnedBlock su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (fun _ ↦ 0) β
              Nc (r + 1) φ V') ∧
      0 < defectSlope (G := SU2Group) su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 ^ (r + 1) * M_b) := by
  obtain ⟨β, hβ, hpos⟩ := su2Slope_pos_beyond (N := 2 ^ (r + 1) * M_b)
    (Nat.mul_pos (pow_pos two_pos _) (NeZero.pos M_b)) β₀
  refine ⟨β, hβ, fun Nc _ φ hφ V V' ↦ ?_, hpos⟩
  rw [pinnedBlock_zero_sharpness_eq_ymExpect4D su2_continuous_plaq β Nc r hφ V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D su2_continuous_plaq β Nc r hφ V']

end

end Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
