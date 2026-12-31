/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FloorsOfTheWordAndLoopChannelsFromTheScalarChannelByZeroOrOneFiniteRenormalization4D
import Aperanton.PowersOfTheLatticeLaplacianOfAnInversePowerLawAndTheFloorOfTheirDeterminant4D

/-!
# Independent states made from the scalar field by the powers of the lattice Laplacian

Namespace `Aperanton.IndependentScalarStates4D`.

The second premise of the end theorems gives the scalar field, the centred cube field of the
plaquettes times its scale, a short-distance law of its two-point function. Here this one law is
shown to give any number of independent states: the powers of the lattice Laplacian of the scalar
field, in units of the inverse spacing, paired with the scalar field at test functions at different
times, form a matrix whose determinant stays away from zero at all large rungs of the schedule.

## What it proves

1. `corr_lapField`, `corr_lapField_iterate`: the two-point function of the `j`-th power of the
   lattice Laplacian of a field (`lapField`) with another field is the `j`-th power of the second
   difference sum, at the step of the spacing, of the two-point function in its first point. This is
   exact at every spacing: a step of one spacing moves the cell by one (`cell_step`).
2. `pairing_lapField`: at a real test function that is a product the powers pass to the test
   function at the first point.
3. `pairing_scale`: the pairing at the scale `r` is `r^8 Λ r^(-2i)` times the pairing at the scale
   one of the two-point function read at the scale `r` and divided by `Λ`.
4. `near_of_law`: THE LAW AT A SMALL SCALE. The law is `c / (|x|^8 (1 + log² (1 / |x|)))`. Read at
   the scale `r` and divided by its value at the distance `r` it is close to `|y|^(-8)`, for `|y|`
   between one half and a fixed bound: the logarithm changes little between the scales `r` and
   `r |y|` when `r` is small (`exists_log_bound`).
5. `exists_real_floor`: the floor of the determinants for every sequence of two-point functions with
   spacings that tend to zero and with this law, from the floor of root 2750 (`exists_det_floor`).
6. `exists_independent_floor`: THE STATES ARE INDEPENDENT IN EVERY NUMBER. From the second premise
   with moment bounds along the schedule: in every dimension `D` there are time-positive test
   functions `f` and `g j` at which the matrix of the pairs of the fields `lapRowField i`, `i < D`,
   with the scalar field has a determinant of at least one number `v > 0` in absolute value at all
   large rungs.

## The constants at the values the hypotheses force

The scale `r` is fixed first, by the law at the error `ε c / 16` and by the size of the logarithm;
then the rung is taken large. The floor is `∏ i, r^8 Λ r^(-2i)` times the floor of root 2750,
`Λ = c / (r^8 (1 + log² (1 / r)))`: one positive number for each `D`, the same at all large rungs.

## The controls

With the scalar field in the place of all its powers the matrix has equal rows and, from `D = 2` on,
the determinant zero: the powers are what makes the states independent. With twice the spacing in
the place of the spacing statement 1 is false: that is the forged claim.

## The field it works towards

The independent families of channels in the third premise of the end theorems of SU(2)
(`ChannelFamiliesOfTheTowerAtTheLatticeHyp`).
-/

set_option autoImplicit false

namespace Aperanton.IndependentScalarStates4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open scoped ContDiff
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
  (iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.AlignedRows4D
open Aperanton.LatticeLaplacianPowers4D

/-! ## Section 1. The lattice Laplacian of a field, and its two-point function -/

section Sites

variable {N : Fin 4 → ℕ}

/-- **THE SUM OF THE SECOND DIFFERENCES** of a function on the sites along the four axes. -/
def siteLap (φ : Site4D N → ℝ) (x : Site4D N) : ℝ :=
  ∑ μ : Fin 4, (φ (x + Pi.single μ 1) + φ (x - Pi.single μ 1) - 2 * φ x)

variable {G : Type*}

/-- **THE LATTICE LAPLACIAN OF A FIELD**, in units of the spacing. -/
def lapField (ψ : Site4D N → (Link4D N → G) → ℝ) : Site4D N → (Link4D N → G) → ℝ :=
  fun x U ↦ siteLap (fun y ↦ ψ y U) x

/-- The powers of the Laplacian of a field, at one configuration of the links. -/
theorem lapField_iterate_apply (j : ℕ) : ∀ (ψ : Site4D N → (Link4D N → G) → ℝ) (x : Site4D N)
    (U : Link4D N → G), (lapField^[j] ψ) x U = (siteLap^[j] fun y ↦ ψ y U) x := by
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
      intro ψ x U
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      rfl

/-- The Laplacian of a field that is continuous in the links is continuous in the links. -/
theorem continuous_lapField [TopologicalSpace G] {ψ : Site4D N → (Link4D N → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (x : Site4D N) : Continuous (lapField ψ x) := by
  unfold lapField siteLap
  exact continuous_finsetSum _ fun μ _ ↦ ((hψ _).add (hψ _)).sub (continuous_const.mul (hψ _))

/-- The powers of the Laplacian of a continuous field are continuous in the links. -/
theorem continuous_lapField_iterate [TopologicalSpace G] {ψ : Site4D N → (Link4D N → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (j : ℕ) : ∀ x : Site4D N, Continuous ((lapField^[j] ψ) x) := by
  induction j with
  | zero => exact hψ
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact continuous_lapField ih

end Sites

section Correlator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The two-point function of two fields at a pair of points. -/
theorem corr_pair (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ₁ φ₂ : Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN 2) :
    latticeMixedSiteCorr s β N a 2 ![φ₁, φ₂] x =
      ymExpect4D G s β N fun U ↦
        φ₁ (idxSite N (cellIdx a 2 x 0)) U * φ₂ (idxSite N (cellIdx a 2 x 1)) U := by
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
  exact Fin.prod_univ_two _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **A STEP OF ONE SPACING MOVES THE CELL BY ONE.** -/
theorem cell_step {N : Fin 4 → ℕ} {a : ℝ} (ha : a ≠ 0) (x : SpacetimeN 2) (μ : Fin 4) :
    idxSite N (cellIdx a 2 (x + firstVec (a • axisVec μ)) 0) =
        idxSite N (cellIdx a 2 x 0) + Pi.single μ 1 ∧
      idxSite N (cellIdx a 2 (x - firstVec (a • axisVec μ)) 0) =
        idxSite N (cellIdx a 2 x 0) - Pi.single μ 1 := by
  have h0 : ∀ ν : Fin 4, firstVec (a • axisVec μ) 0 ν = if ν = μ then a else 0 := by
    intro ν
    rw [firstVec_zero]
    by_cases h : ν = μ
    · subst h; simp [axisVec]
    · simp [axisVec, h]
  constructor <;> funext ν
  · change ((⌊(x 0 ν + firstVec (a • axisVec μ) 0 ν) / a⌋ : ℤ) : ZMod (N ν)) =
      ((⌊x 0 ν / a⌋ : ℤ) : ZMod (N ν)) + (Pi.single μ 1 : Site4D N) ν
    rw [h0 ν]
    by_cases h : ν = μ
    · subst h
      rw [ite_eq_left rfl, add_div, div_self ha, Int.floor_add_one, Pi.single_eq_same]
      push_cast
      rfl
    · rw [ite_eq_right h, add_zero, Pi.single_eq_of_ne h, add_zero]
  · change ((⌊(x 0 ν - firstVec (a • axisVec μ) 0 ν) / a⌋ : ℤ) : ZMod (N ν)) =
      ((⌊x 0 ν / a⌋ : ℤ) : ZMod (N ν)) - (Pi.single μ 1 : Site4D N) ν
    rw [h0 ν]
    by_cases h : ν = μ
    · subst h
      rw [ite_eq_left rfl, sub_div, div_self ha, Int.floor_sub_one, Pi.single_eq_same]
      push_cast
      rfl
    · rw [ite_eq_right h, sub_zero, Pi.single_eq_of_ne h, sub_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A step of the first point leaves the cell of the second point. -/
theorem cell_second (a : ℝ) (x : SpacetimeN 2) (v : Fin 4 → ℝ) :
    cellIdx a 2 (x + firstVec v) 1 = cellIdx a 2 x 1 ∧
      cellIdx a 2 (x - firstVec v) 1 = cellIdx a 2 x 1 := by
  constructor <;> funext ν
  · change ⌊(x 1 ν + firstVec v 1 ν) / a⌋ = ⌊x 1 ν / a⌋
    rw [firstVec_one, Pi.zero_apply, add_zero]
  · change ⌊(x 1 ν - firstVec v 1 ν) / a⌋ = ⌊x 1 ν / a⌋
    rw [firstVec_one, Pi.zero_apply, sub_zero]

/-- **THE TWO-POINT FUNCTION OF THE LAPLACIAN OF A FIELD** is the second difference sum, at the step
of the spacing, of the two-point function of the field in its first point. -/
theorem corr_lapField {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {a : ℝ} (ha : a ≠ 0) {ψ W : Site4D N → (Link4D N → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (hW : ∀ x, Continuous (W x)) :
    latticeMixedSiteCorr s β N a 2 ![lapField ψ, W] =
      pairLap a (latticeMixedSiteCorr s β N a 2 ![ψ, W]) := by
  funext x
  let p := idxSite N (cellIdx a 2 x 0)
  let q := idxSite N (cellIdx a 2 x 1)
  have hc : ∀ y : Site4D N, Continuous fun U : Link4D N → G ↦ ψ y U * W q U := fun y ↦
    (hψ y).mul (hW q)
  have h1 : ∀ μ : Fin 4, latticeMixedSiteCorr s β N a 2 ![ψ, W] (x + firstVec (a • axisVec μ)) =
      ymExpect4D G s β N fun U ↦ ψ (p + Pi.single μ 1) U * W q U := by
    intro μ
    rw [corr_pair, (cell_step ha x μ).1, (cell_second a x _).1]
  have h2 : ∀ μ : Fin 4, latticeMixedSiteCorr s β N a 2 ![ψ, W] (x - firstVec (a • axisVec μ)) =
      ymExpect4D G s β N fun U ↦ ψ (p - Pi.single μ 1) U * W q U := by
    intro μ
    rw [corr_pair, (cell_step ha x μ).2, (cell_second a x _).2]
  have h3 : latticeMixedSiteCorr s β N a 2 ![ψ, W] x =
      ymExpect4D G s β N fun U ↦ ψ p U * W q U := corr_pair s β N a ψ W x
  unfold pairLap
  rw [corr_pair]
  have h4 : (fun U : Link4D N → G ↦ lapField ψ p U * W q U) = fun U ↦
      ∑ μ : Fin 4, (ψ (p + Pi.single μ 1) U * W q U + ψ (p - Pi.single μ 1) U * W q U -
        2 * (ψ p U * W q U)) := by
    funext U
    unfold lapField siteLap
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  change ymExpect4D G s β N (fun U ↦ lapField ψ p U * W q U) = _
  rw [h4]
  refine (ymExpect4D_sum hs β Finset.univ (fun (μ : Fin 4) (U : Link4D N → G) ↦
    ψ (p + Pi.single μ 1) U * W q U + ψ (p - Pi.single μ 1) U * W q U - 2 * (ψ p U * W q U))
    fun μ _ ↦ ((hc _).add (hc _)).sub (continuous_const.mul (hc p))).trans ?_
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [h1, h2, h3]
  refine (WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
    ((hc _).add (hc _)) (continuous_const.mul (hc p))).trans ?_
  exact congrArg₂ (fun u v : ℝ ↦ u - v)
    (WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (hc _) (hc _))
    (WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N 2 _)

/-- **THE TWO-POINT FUNCTION OF THE POWERS OF THE LAPLACIAN OF A FIELD.** -/
theorem corr_lapField_iterate {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {a : ℝ} (ha : a ≠ 0) {ψ W : Site4D N → (Link4D N → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (hW : ∀ x, Continuous (W x)) (j : ℕ) :
    latticeMixedSiteCorr s β N a 2 ![lapField^[j] ψ, W] =
      (pairLap a)^[j] (latticeMixedSiteCorr s β N a 2 ![ψ, W]) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        corr_lapField hs β ha (continuous_lapField_iterate hψ j) hW, ih]

/-- A two-point function of the lattice is bounded and measurable. -/
theorem bddMeas_corr (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φs : Fin 2 → Site4D N → (Link4D N → G) → ℝ) :
    BddMeas (latticeMixedSiteCorr s β N a 2 φs) :=
  ⟨measurable_latticeMixedSiteCorr s β N a 2 φs, _,
    fun x ↦ abs_latticeMixedSiteCorr_le s β N a 2 φs x⟩

/-- **THE PAIRING OF A POWER OF THE LAPLACIAN OF A FIELD** with a field `W`, at a real test function
that is a product: the powers pass to the test function at the first point. -/
theorem pairing_lapField {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {a : ℝ} (ha : a ≠ 0) {ψ W : Site4D N → (Link4D N → G) → ℝ}
    (hψ : ∀ x, Continuous (ψ x)) (hW : ∀ x, Continuous (W x)) (j : ℕ) (c : ℝ)
    {A B : (Fin 4 → ℝ) → ℝ} (hA : Continuous A) (hAs : HasCompactSupport A) (hB : Continuous B)
    (hBs : HasCompactSupport B) (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF : ∀ x : SpacetimeN 2, F x = ((A (x 0) * B (x 1) : ℝ) : ℂ)) :
    latticeMixedSchwinger s β N a 2 ![fun x U ↦ c * (lapField^[j] ψ) x U, W] F =
      ((∫ x : SpacetimeN 2, c * ((stepLap a)^[j] A (x 0) * B (x 1) *
        latticeMixedSiteCorr s β N a 2 ![ψ, W] x) : ℝ) : ℂ) := by
  have h1 : ∀ x : SpacetimeN 2,
      latticeMixedSiteCorr s β N a 2 ![fun x U ↦ c * (lapField^[j] ψ) x U, W] x =
        c * (pairLap a)^[j] (latticeMixedSiteCorr s β N a 2 ![ψ, W]) x := by
    intro x
    rw [← corr_lapField_iterate hs β ha hψ hW j, corr_pair, corr_pair,
      ← WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c]
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    ring
  rw [latticeMixedSchwinger_apply_siteCorr, integral_const_mul,
    integral_iterate_mul hA hAs hB hBs a j (bddMeas_corr s β N a _), ← integral_const_mul,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hF, h1]
  push_cast
  ring

end Correlator

/-! ## Section 2. The pairings at a small scale, and the law of the two-point function there -/

section Scale

/-- The second difference sum of a function read at the scale `r`. -/
theorem stepLap_scale (r a : ℝ) (j : ℕ) : ∀ (u : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ),
    (stepLap a)^[j] (fun y ↦ u (r⁻¹ • y)) z = (stepLap (a / r))^[j] u (r⁻¹ • z) := by
  have h1 : ∀ u : (Fin 4 → ℝ) → ℝ,
      stepLap a (fun y ↦ u (r⁻¹ • y)) = fun y ↦ stepLap (a / r) u (r⁻¹ • y) := by
    intro u
    funext y
    unfold stepLap
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only
    rw [smul_add, smul_sub, smul_smul, show r⁻¹ * a = a / r by rw [div_eq_inv_mul]]
  induction j with
  | zero => exact fun _ _ ↦ rfl
  | succ j ih =>
      intro u z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1 u, ih]

/-- **THE PAIRING AT THE SCALE `r`** is the pairing at the scale one of the two-point function read
at the scale `r`, times powers of `r`. -/
theorem pairing_scale {r : ℝ} (hr : 0 < r) (a : ℝ) (i : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (A B : (Fin 4 → ℝ) → ℝ) (S : (Fin 2 → Fin 4 → ℝ) → ℝ) :
    ∫ x : Fin 2 → Fin 4 → ℝ, ((a ^ 2) ^ i)⁻¹ *
        ((stepLap a)^[i] (fun z ↦ A (r⁻¹ • z)) (x 0) * B (r⁻¹ • x 1) * S x) =
      (r ^ 8 * Λ * ((r ^ 2) ^ i)⁻¹) * ∫ y : Fin 2 → Fin 4 → ℝ, (((a / r) ^ 2) ^ i)⁻¹ *
        ((stepLap (a / r))^[i] A (y 0) * B (y 1) * (S (r • y) / Λ)) := by
  let H : (Fin 2 → Fin 4 → ℝ) → ℝ := fun y ↦ ((a ^ 2) ^ i)⁻¹ *
    ((stepLap (a / r))^[i] A (y 0) * B (y 1) * S (r • y))
  have h1 : ∀ x : Fin 2 → Fin 4 → ℝ, ((a ^ 2) ^ i)⁻¹ *
      ((stepLap a)^[i] (fun z ↦ A (r⁻¹ • z)) (x 0) * B (r⁻¹ • x 1) * S x) = H (r⁻¹ • x) := by
    intro x
    change _ = ((a ^ 2) ^ i)⁻¹ *
      ((stepLap (a / r))^[i] A (r⁻¹ • x 0) * B (r⁻¹ • x 1) * S (r • r⁻¹ • x))
    rw [stepLap_scale, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h2 : ((a ^ 2) ^ i)⁻¹ = ((r ^ 2) ^ i)⁻¹ * (((a / r) ^ 2) ^ i)⁻¹ := by
    rw [← mul_inv, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ hr.ne']
  have h3 : Module.finrank ℝ (Fin 2 → Fin 4 → ℝ) = 8 := by
    rw [Module.finrank_pi_fintype ℝ]
    simp
  rw [integral_congr_ae (Eventually.of_forall h1), Measure.integral_comp_inv_smul, h3,
    abs_of_pos (pow_pos hr 8), smul_eq_mul, mul_assoc (r ^ 8), mul_assoc (r ^ 8)]
  refine congrArg (fun q : ℝ ↦ r ^ 8 * q) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ((a ^ 2) ^ i)⁻¹ * ((stepLap (a / r))^[i] A (y 0) * B (y 1) * S (r • y)) =
    Λ * ((r ^ 2) ^ i)⁻¹ * ((((a / r) ^ 2) ^ i)⁻¹ *
      ((stepLap (a / r))^[i] A (y 0) * B (y 1) * (S (r • y) / Λ)))
  rw [h2]
  field_simp

/-- The factor of the law changes little between the scales `r` and `r q`, for bounded `log q`. -/
theorem exists_log_bound {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ T l : ℝ, L₀ ≤ T → |l| ≤ b →
      |(1 + T ^ 2) / (1 + (T - l) ^ 2) - 1| ≤ ε ∧ 1 + T ^ 2 ≤ 8 * (T - l) ^ 2 := by
  have h0 : 0 ≤ 10 * b / ε := by positivity
  refine ⟨2 * b + 10 * b / ε + 1, by linarith, fun T l hT hl ↦ ?_⟩
  have h1 : 1 ≤ T := by linarith
  have h2 : 2 * b ≤ T := by linarith
  have h3 : 10 * b ≤ ε * T := by
    have h4 : 10 * b / ε ≤ T := by linarith
    linarith [(div_le_iff₀ hε).1 h4]
  obtain ⟨h4, h5⟩ := abs_le.1 hl
  have h6 : T / 2 ≤ T - l := by linarith
  have h7 : T ^ 2 / 4 ≤ (T - l) ^ 2 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  have h8 : 0 < 1 + (T - l) ^ 2 := by positivity
  rw [div_sub_one h8.ne', abs_div, abs_of_pos h8, div_le_iff₀ h8,
    show 1 + T ^ 2 - (1 + (T - l) ^ 2) = l * (2 * T - l) by ring, abs_mul]
  have h10 : |2 * T - l| ≤ 5 / 2 * T := abs_le.2 ⟨by linarith, by linarith⟩
  have h11 : |l| * |2 * T - l| ≤ b * (5 / 2 * T) := mul_le_mul hl h10 (abs_nonneg _) hb
  have h12 : 10 * b * T ≤ ε * T * T := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h13 : ε * (T ^ 2 / 4) ≤ ε * (1 + (T - l) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  nlinarith

/-- **THE LAW OF THE TWO-POINT FUNCTION, READ AT A SMALL SCALE.** When a number `S` is within the
error of the short-distance law of its value at the distance `r q`, with `q` between one half and
a fixed bound, then `S` divided by the value of the law at `r` is close to `q^(-8)`. -/
theorem near_of_law {c : ℝ} (hc : 0 < c) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' L₀ : ℝ, 0 < ε' ∧ 0 < L₀ ∧ ∀ (r q S : ℝ) (k : ℕ), 0 < r → L₀ ≤ Real.log (1 / r) →
      k < D → 1 / 2 ≤ q → q ≤ 2 * (D + 1) →
      (r * (k + 1)) ^ 8 * Real.log (1 / (r * (k + 1))) ^ 2 *
        |S - twoPointRadialAF c (r * q)| ≤ ε' →
      |S / twoPointRadialAF c r - (q ^ 8)⁻¹| ≤ ε := by
  have hD : (0 : ℝ) ≤ D := D.cast_nonneg
  have hb : 0 ≤ Real.log (2 * (D + 1)) := Real.log_nonneg (by linarith)
  obtain ⟨L₀, hL₀, h⟩ := exists_log_bound hb (show 0 < ε / 512 by linarith)
  refine ⟨ε * c / 16, L₀, by positivity, hL₀, fun r q S k hr hT hk hq hq' hS ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hkD : (k : ℝ) + 1 ≤ D := by exact_mod_cast hk
  have hq0 : 0 < q := by linarith
  have hlog : ∀ p : ℝ, 0 < p → Real.log (1 / (r * p)) = Real.log (1 / r) - Real.log p := by
    intro p hp
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hr.ne' hp.ne']
    ring
  set T : ℝ := Real.log (1 / r) with hTdef
  have hlq : |Real.log q| ≤ Real.log (2 * (D + 1)) := by
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hq0 hq'⟩
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) (le_trans ?_ hq)
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hlk : |Real.log ((k : ℝ) + 1)| ≤ Real.log (2 * (D + 1)) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log hk1 (by linarith)
  obtain ⟨h1, -⟩ := h T _ hT hlq
  obtain ⟨-, h2⟩ := h T _ hT hlk
  have hr8 : 0 < r ^ 8 := pow_pos hr 8
  have hT1 : 0 < 1 + T ^ 2 := by positivity
  have hT2 : 0 < 1 + (T - Real.log q) ^ 2 := by positivity
  have hΛ : twoPointRadialAF c r = c / (r ^ 8 * (1 + T ^ 2)) := rfl
  have hP : twoPointRadialAF c (r * q) =
      c / ((r * q) ^ 8 * (1 + (T - Real.log q) ^ 2)) := by
    unfold twoPointRadialAF
    rw [hlog q hq0]
  rw [hlog _ hk1] at hS
  have hΛ0 : 0 < c / (r ^ 8 * (1 + T ^ 2)) := div_pos hc (mul_pos hr8 hT1)
  have e1 : S / twoPointRadialAF c r - (q ^ 8)⁻¹ =
      (S - twoPointRadialAF c (r * q)) * (r ^ 8 * (1 + T ^ 2) / c) +
        (q ^ 8)⁻¹ * ((1 + T ^ 2) / (1 + (T - Real.log q) ^ 2) - 1) := by
    rw [hΛ, hP]
    field_simp
    ring
  have h3 : |(S - twoPointRadialAF c (r * q)) * (r ^ 8 * (1 + T ^ 2) / c)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (div_pos (mul_pos hr8 hT1) hc)]
    have h4 : r ^ 8 * (1 + T ^ 2) ≤
        8 * ((r * (k + 1)) ^ 8 * (T - Real.log ((k : ℝ) + 1)) ^ 2) := by
      have h5 : r ^ 8 ≤ (r * ((k : ℝ) + 1)) ^ 8 :=
        pow_le_pow_left₀ hr.le (le_mul_of_one_le_right hr.le (by linarith)) 8
      calc r ^ 8 * (1 + T ^ 2) ≤ (r * ((k : ℝ) + 1)) ^ 8 *
            (8 * (T - Real.log ((k : ℝ) + 1)) ^ 2) :=
          mul_le_mul h5 h2 hT1.le (pow_nonneg (mul_nonneg hr.le hk1.le) 8)
        _ = _ := by ring
    have h6 : |S - twoPointRadialAF c (r * q)| * (r ^ 8 * (1 + T ^ 2)) ≤ 8 * (ε * c / 16) := by
      calc |S - twoPointRadialAF c (r * q)| * (r ^ 8 * (1 + T ^ 2))
          ≤ |S - twoPointRadialAF c (r * q)| *
            (8 * ((r * (k + 1)) ^ 8 * (T - Real.log ((k : ℝ) + 1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = 8 * ((r * (k + 1)) ^ 8 * (T - Real.log ((k : ℝ) + 1)) ^ 2 *
            |S - twoPointRadialAF c (r * q)|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hS (by norm_num)
    rw [← mul_div_assoc, div_le_iff₀ hc]
    linarith
  have h7 : |(q ^ 8)⁻¹ * ((1 + T ^ 2) / (1 + (T - Real.log q) ^ 2) - 1)| ≤ ε / 2 := by
    have h8 : (q ^ 8)⁻¹ ≤ 256 := by
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      calc ((256 : ℝ))⁻¹ = (1 / 2) ^ 8 := by norm_num
        _ ≤ q ^ 8 := pow_le_pow_left₀ (by norm_num) hq 8
    rw [abs_mul, abs_of_pos (inv_pos.2 (pow_pos hq0 8))]
    calc (q ^ 8)⁻¹ * |(1 + T ^ 2) / (1 + (T - Real.log q) ^ 2) - 1| ≤ 256 * (ε / 512) :=
          mul_le_mul h8 h1 (abs_nonneg _) (by norm_num)
      _ = ε / 2 := by ring
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

/-- The square of the Euclidean norm is at most four times the square of the largest coordinate. -/
theorem normSq_le (z : Fin 4 → ℝ) : normSq z ≤ 4 * ‖z‖ ^ 2 := by
  have h1 : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), z μ ^ 2 ≤ ‖z‖ ^ 2 := fun μ _ ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z μ) 2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The square of the Euclidean norm at a scale. -/
theorem normSq_smul (r : ℝ) (z : Fin 4 → ℝ) : normSq (r • z) = r ^ 2 * normSq z := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- The largest coordinate of a point of the axis. -/
theorem norm_axisPoint (j : ℕ) : ‖axisPoint j‖ = (j : ℝ) + 1 := by
  unfold axisPoint
  rw [norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **THE POINTS OF THE PAIRS**: for a first point near the origin and a second point near the point
`j` of the axis, the Euclidean distance `q` lies between one half and a bound that depends on the
dimension `D` alone, and the points at the scale `r` lie in the balls of the law. -/
theorem points_of_pairs {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {D j : ℕ} (hj : j < D)
    {y : Fin 2 → Fin 4 → ℝ} (h0 : ‖y 0‖ ≤ 2 * δ) (h1 : ‖y 1 - axisPoint j‖ ≤ δ) {r : ℝ}
    (hr : 0 < r) :
    1 / 2 ≤ √(normSq (y 1 - y 0)) ∧ √(normSq (y 1 - y 0)) ≤ 2 * (D + 1) ∧
      invPow 4 (y 1 - y 0) = (√(normSq (y 1 - y 0)) ^ 8)⁻¹ ∧
      euclidNorm4 ((r • y) 0 - (r • y) 1) = r * √(normSq (y 1 - y 0)) ∧
      euclidNormSq4 ((r • y) 0) ≤ (4 * δ * r) ^ 2 ∧
      euclidNormSq4 ((r • y) 1 - ![r * (j + 1), 0, 0, 0]) ≤ (4 * δ * r) ^ 2 := by
  have hj1 : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  have hd : ‖y 1 - y 0 - axisPoint j‖ ≤ 3 * δ := by
    rw [sub_right_comm]
    linarith [norm_sub_le (y 1 - axisPoint j) (y 0)]
  have hw0 : 0 ≤ normSq (y 1 - y 0) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq1 : 1 / 4 ≤ normSq (y 1 - y 0) :=
    quarter_le_normSq (j := j) (by rw [dist_eq_norm]; linarith)
  have hq2 : normSq (y 1 - y 0) ≤ (2 * ((D : ℝ) + 1)) ^ 2 := by
    have h2 : ‖y 1 - y 0‖ ≤ (D : ℝ) + 1 := by
      have h3 := norm_add_le (y 1 - y 0 - axisPoint j) (axisPoint j)
      rw [sub_add_cancel, norm_axisPoint] at h3
      linarith
    refine (normSq_le _).trans ?_
    rw [mul_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _)
      (by norm_num)
  have hsmall : ∀ {v : Fin 4 → ℝ}, ‖v‖ ≤ 2 * δ → normSq (r • v) ≤ (4 * δ * r) ^ 2 := by
    intro v hv
    rw [normSq_smul]
    have h3 : ‖v‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    nlinarith [normSq_le v, sq_nonneg r]
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by positivity, hq2⟩, ?_, ?_,
    hsmall h0, ?_⟩
  · unfold invPow
    rw [show √(normSq (y 1 - y 0)) ^ 8 = (√(normSq (y 1 - y 0)) ^ 2) ^ 4 by ring,
      Real.sq_sqrt hw0]
  · change √(normSq ((r • y) 0 - (r • y) 1)) = _
    have h2 : (r • y) 0 - (r • y) 1 = (-r) • (y 1 - y 0) := by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, neg_smul, ← smul_neg, neg_sub]
    rw [h2, normSq_smul, neg_sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  · have h2 : (r • y) 1 - ![r * ((j : ℝ) + 1), 0, 0, 0] = r • (y 1 - axisPoint j) := by
      rw [smul_sub, Pi.smul_apply]
      congr 1
      funext μ
      fin_cases μ <;> simp [axisPoint, axisVec]
    rw [h2]
    exact hsmall (by linarith)

end Scale

/-! ## Section 3. The test functions -/

section Tests

/-- The smooth bump on a cube is a real function. -/
theorem cubeBump_real {r : ℝ} (hr : 0 < r) (c v : Spacetime4) :
    cubeBump4D r hr c v = (((cubeBump4D r hr c v).re : ℝ) : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm
    ((cubeBump4D_im_eq_zero r hr c v).trans (Complex.ofReal_im _).symm)

/-- The real part of the bump is smooth with compact support. -/
theorem cubeBump_re {r : ℝ} (hr : 0 < r) (c : Spacetime4) :
    ContDiff ℝ ∞ (fun v ↦ (cubeBump4D r hr c v).re) ∧
      HasCompactSupport fun v ↦ (cubeBump4D r hr c v).re :=
  ⟨Complex.reCLM.contDiff.comp (cubeBump4DRaw_contDiff r hr c),
    (cubeBump4DRaw_hasCompactSupport r hr c).comp_left Complex.zero_re⟩

/-- Where the real part of the bump does not vanish the point lies in the cube. -/
theorem coord_of_re_ne_zero {r : ℝ} (hr : 0 < r) {c v : Spacetime4}
    (h : (cubeBump4D r hr c v).re ≠ 0) (μ : Fin 4) : |v μ - c μ| < r :=
  cubeBump4DRaw_coord_lt_of_ne_zero hr (fun h0 ↦ h (by
    rw [cubeBump4D_apply, h0, Complex.zero_re])) μ

/-- The time reflection is its own inverse. -/
theorem timeRefl_timeRefl (v : Spacetime4) : timeReflEquiv4 (timeReflEquiv4 v) = v := by
  funext μ
  change (if μ = 0 then -(if (0 : Fin 4) = 0 then -v 0 else v 0) else
    if μ = 0 then -v 0 else v μ) = v μ
  by_cases h : μ = 0
  · subst h; simp
  · simp [h]

/-- **THE FIRST TEST FUNCTION** at the scale one, read through the time reflection: a bump of the
radius `ρ` around the time `2 ρ`. -/
def firstTest (ρ : ℝ) (hρ : 0 < ρ) (z : Fin 4 → ℝ) : ℝ :=
  (cubeBump4D ρ hρ ((2 * ρ) • axisVec 0) (timeReflEquiv4 z)).re

/-- **THE SECOND TEST FUNCTIONS** at the scale one: bumps of the radius `δ` around the points of the
time axis. -/
def secondTest (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (z : Fin 4 → ℝ) : ℝ :=
  (cubeBump4D δ hδ (axisPoint j) z).re

/-- The first test function is smooth, has compact support, is not negative, and lives within
`3 ρ` of the origin. -/
theorem firstTest_props {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (firstTest ρ hρ) ∧ HasCompactSupport (firstTest ρ hρ) ∧
      (∀ z, 0 ≤ firstTest ρ hρ z) ∧ ∀ z, firstTest ρ hρ z ≠ 0 → ‖z‖ ≤ 3 * ρ := by
  obtain ⟨h1, h2⟩ := cubeBump_re hρ ((2 * ρ) • axisVec 0)
  refine ⟨h1.comp timeReflEquiv4.contDiff, h2.comp_homeomorph timeReflEquiv4.toHomeomorph,
    fun z ↦ cubeBump4D_re_nonneg _ _ _ _, fun z hz ↦ ?_⟩
  have h3 := coord_of_re_ne_zero hρ hz
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro μ
  rw [Real.norm_eq_abs]
  by_cases h : μ = 0
  · subst h
    have h4 : |-(z 0) - (2 * ρ) * 1| < ρ := by
      have h5 := h3 0
      rwa [show timeReflEquiv4 z 0 = -(z 0) from rfl, Pi.smul_apply, smul_eq_mul,
        show axisVec 0 0 = (1 : ℝ) from Pi.single_eq_same _ _] at h5
    obtain ⟨h5, h6⟩ := abs_lt.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h4 : |z μ - (2 * ρ) * 0| < ρ := by
      have h5 := h3 μ
      rwa [show timeReflEquiv4 z μ = z μ from ite_eq_right h, Pi.smul_apply, smul_eq_mul,
        show axisVec 0 μ = (0 : ℝ) from Pi.single_eq_of_ne h _] at h5
    rw [mul_zero, sub_zero] at h4
    linarith

/-- The second test functions are smooth, have compact support, are not negative, and live within
`δ` of the points of the axis. -/
theorem secondTest_props {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Continuous (secondTest δ hδ j) ∧ HasCompactSupport (secondTest δ hδ j) ∧
      (∀ z, 0 ≤ secondTest δ hδ j z) ∧ ∀ z, secondTest δ hδ j z ≠ 0 → ‖z - axisPoint j‖ ≤ δ := by
  obtain ⟨h1, h2⟩ := cubeBump_re hδ (axisPoint j)
  refine ⟨h1.continuous, h2, fun z ↦ cubeBump4D_re_nonneg _ _ _ _, fun z hz ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg hδ.le]
  intro μ
  rw [Real.norm_eq_abs]
  exact (coord_of_re_ne_zero hδ hz μ).le

/-- The integral of the product of the test functions is positive. -/
theorem integral_tests_pos {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (j : ℕ) :
    0 < ∫ x : Fin 2 → Fin 4 → ℝ, firstTest ρ hρ (x 0) * secondTest δ hδ j (x 1) := by
  obtain ⟨h1, h2, h3, -⟩ := firstTest_props hρ
  obtain ⟨h4, h5, h6, -⟩ := secondTest_props hδ j
  obtain ⟨h7, h8⟩ := prod_cont_compact h1.continuous h2 h4 h5
  refine h7.integral_pos_of_hasCompactSupport_nonneg_nonzero h8
    (x := ![timeReflEquiv4 ((2 * ρ) • axisVec 0), axisPoint j])
    (fun x ↦ mul_nonneg (h3 _) (h6 _)) (mul_pos ?_ ?_).ne'
  · change 0 < (cubeBump4D ρ hρ ((2 * ρ) • axisVec 0)
      (timeReflEquiv4 (timeReflEquiv4 ((2 * ρ) • axisVec 0)))).re
    rw [timeRefl_timeRefl]
    exact cubeBump4D_re_center_pos ρ hρ _
  · exact cubeBump4D_re_center_pos δ hδ _

/-- A test function read at the scale `r`. -/
def atScale (r : ℝ) (hr : r ≠ 0) (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr))) f

/-- The value of a test function read at the scale `r`. -/
theorem atScale_apply {r : ℝ} (hr : r ≠ 0) (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    atScale r hr f v = f (r⁻¹ • v) := rfl

/-- **A BUMP AT A POSITIVE TIME, READ AT THE SCALE `r`, IS A TIME-POSITIVE TEST FUNCTION.** -/
theorem timePositive_atScale {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {c : Spacetime4} {T τ : ℝ}
    (hT : ∀ v : Spacetime4, (∀ μ, |v μ - c μ| < ρ) → ‖v‖ ≤ T) (hτ : τ + ρ ≤ c 0) :
    TimePositive (r * (2 * T)) (r * τ) (atScale r hr.ne' (cubeBump4D ρ hρ c)) := by
  have h1 : ∀ v : Spacetime4, atScale r hr.ne' (cubeBump4D ρ hρ c) v ≠ 0 →
      ∀ μ, |(r⁻¹ • v) μ - c μ| < ρ := fun v hv ↦
    cubeBump4DRaw_coord_lt_of_ne_zero hρ hv
  have h2 : ∀ v : Spacetime4, v = r • r⁻¹ • v := fun v ↦ by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h3 := hT _ (h1 v hv)
    change normSq v ≤ _
    rw [h2 v, normSq_smul, mul_pow]
    refine mul_le_mul_of_nonneg_left ((normSq_le _).trans ?_) (sq_nonneg r)
    rw [mul_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _)
      (by norm_num)
  · have h3 := (abs_lt.1 (h1 v hv 0)).1
    rw [h2 v, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hr.le

end Tests

/-! ## Section 4. The floor of the determinant along a sequence of two-point functions -/

section Floor

/-- **THE FLOOR ALONG A SEQUENCE OF TWO-POINT FUNCTIONS THAT FOLLOWS THE SHORT-DISTANCE LAW.** For
bounded measurable functions `S m` of two points with spacings `a m` that tend to zero, and with
the law `c / (|x|^8 (1 + log² (1 / |x|)))` at short distances in the sense of the second premise:
in every dimension `D` there are a radius `δ` and a scale `r` at which the determinants of the
pairings of `S m` with the powers `i < D` of the lattice Laplacian of the first test function,
divided by `a m ^ (2 i)`, and with the second test functions stay at or above one positive number
at all large `m`. -/
theorem exists_real_floor {S : ℕ → (Fin 2 → Fin 4 → ℝ) → ℝ} (hS : ∀ m, BddMeas (S m)) {a : ℕ → ℝ}
    (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ →
      4 * δ ≤ r → ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2, euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * Real.log (1 / r) ^ 2 *
          |S m x - twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε) (D : ℕ) :
    ∃ (δ r v : ℝ) (hδ : 0 < δ), 0 < r ∧ δ ≤ 1 / 16 ∧ 0 < v ∧ ∀ᶠ m : ℕ in atTop,
      v ≤ |(Matrix.of fun i j : Fin D ↦ ∫ x : Fin 2 → Fin 4 → ℝ, ((a m ^ 2) ^ (i : ℕ))⁻¹ *
        ((stepLap (a m))^[i] (fun z ↦ firstTest (δ / 4) (by linarith) (r⁻¹ • z)) (x 0) *
          secondTest δ hδ j (r⁻¹ • x 1) * S m x)).det| := by
  obtain ⟨δ, hδ, hδ', hdet⟩ := exists_det_floor D
  have hρ : 0 < δ / 4 := by linarith
  obtain ⟨hF1, hF2, hF3, hF4⟩ := firstTest_props hρ
  obtain ⟨ε, h₁, v, hε, hh₁, hv, hfl⟩ := hdet (F := firstTest (δ / 4) hρ)
    (G := fun j : Fin D ↦ secondTest δ hδ j) hF1 hF2 hF3
    (fun z hz ↦ (hF4 z hz).trans (by linarith)) (fun j ↦ (secondTest_props hδ j).1)
    (fun j ↦ (secondTest_props hδ j).2.1) (fun j ↦ (secondTest_props hδ j).2.2.1)
    (fun j ↦ (secondTest_props hδ j).2.2.2) (fun j ↦ integral_tests_pos hρ hδ j)
  obtain ⟨ε', L₀, hε', hL₀, hnear⟩ := near_of_law hc D hε
  obtain ⟨r₀, hr₀, hlaw'⟩ := hlaw ε' hε'
  have hD : (0 : ℝ) < D + 1 := by positivity
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r * (D + 1) ≤ r₀ ∧ L₀ ≤ Real.log (1 / r) := by
    refine ⟨min (r₀ / (D + 1)) (Real.exp (-L₀)), lt_min (div_pos hr₀ hD) (Real.exp_pos _), ?_, ?_⟩
    · exact (le_div_iff₀ hD).1 (min_le_left _ _)
    · have h1 : Real.log (min (r₀ / (D + 1)) (Real.exp (-L₀))) ≤ -L₀ :=
        (Real.log_le_log (lt_min (div_pos hr₀ hD) (Real.exp_pos _)) (min_le_right _ _)).trans_eq
          (Real.log_exp _)
      rw [one_div, Real.log_inv]
      linarith
  have hΛ : 0 < twoPointRadialAF c r := by
    unfold twoPointRadialAF
    positivity
  have hfac : ∀ i : Fin D, 0 < r ^ 8 * twoPointRadialAF c r * ((r ^ 2) ^ (i : ℕ))⁻¹ := fun i ↦ by
    positivity
  refine ⟨δ, r, (∏ i : Fin D, r ^ 8 * twoPointRadialAF c r * ((r ^ 2) ^ (i : ℕ))⁻¹) * v, hδ, hr,
    hδ', mul_pos (Finset.prod_pos fun i _ ↦ hfac i) hv, ?_⟩
  have hev : ∀ᶠ m : ℕ in atTop, ∀ j : Fin D, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ (4 * δ * r) ^ 2 →
      euclidNormSq4 (x 1 - ![r * ((j : ℕ) + 1), 0, 0, 0]) ≤ (4 * δ * r) ^ 2 →
      (r * ((j : ℕ) + 1)) ^ 8 * Real.log (1 / (r * ((j : ℕ) + 1))) ^ 2 *
        |S m x - twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε' := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hjD : ((j : ℕ) : ℝ) ≤ D := by exact_mod_cast j.2.le
    refine hlaw' (r * ((j : ℕ) + 1)) (by positivity)
      ((mul_le_mul_of_nonneg_left (by linarith) hr.le).trans hr1) (by positivity) ?_
    nlinarith
  filter_upwards [hev, ha0.eventually (gt_mem_nhds (mul_pos hh₁ hr))] with m h1 h2
  have h3 := hfl (a m / r) (div_pos (ha m) hr) ((div_lt_iff₀ hr).2 h2)
    (fun y ↦ S m (r • y) / twoPointRadialAF c r)
    ⟨((hS m).1.comp (measurable_const_smul r)).div_const _, ?_⟩ ?_
  · have h4 : (Matrix.of fun i j : Fin D ↦ ∫ x : Fin 2 → Fin 4 → ℝ, ((a m ^ 2) ^ (i : ℕ))⁻¹ *
        ((stepLap (a m))^[i] (fun z ↦ firstTest (δ / 4) hρ (r⁻¹ • z)) (x 0) *
          secondTest δ hδ j (r⁻¹ • x 1) * S m x)) =
        Matrix.of fun i j : Fin D ↦ (r ^ 8 * twoPointRadialAF c r * ((r ^ 2) ^ (i : ℕ))⁻¹) *
          (Matrix.of fun i j : Fin D ↦ ∫ y : Fin 2 → Fin 4 → ℝ, (((a m / r) ^ 2) ^ (i : ℕ))⁻¹ *
            ((stepLap (a m / r))^[i] (firstTest (δ / 4) hρ) (y 0) * secondTest δ hδ j (y 1) *
              (S m (r • y) / twoPointRadialAF c r))) i j := by
      ext i j
      exact pairing_scale hr (a m) i hΛ.ne' _ _ _
    rw [h4, Matrix.det_mul_column, abs_mul, abs_of_pos (Finset.prod_pos fun i _ ↦ hfac i)]
    exact mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg fun i _ ↦ (hfac i).le)
  · obtain ⟨B, hB⟩ := (hS m).2
    refine ⟨B / twoPointRadialAF c r, fun y ↦ ?_⟩
    rw [abs_div, abs_of_pos hΛ]
    exact div_le_div_of_nonneg_right (hB _) hΛ.le
  · intro j y hy0 hy1
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := points_of_pairs hδ hδ' j.2 hy0 hy1 hr
    have h4 := h1 j (r • y) q5 q6
    rw [q4] at h4
    rw [q3]
    exact hnear r _ (S m (r • y)) j hr hr2 j.2 q1 q2 h4

end Floor

/-! ## Section 5. The scalar field of a schedule -/

section Schedule

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (L : IsCompactConnectedSimpleLieGroup G) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
  (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)

/-- **THE FIELD OF THE `j`-TH POWER OF THE LAPLACIAN**: the `j`-th power of the lattice Laplacian of
the scalar field at every rung, in units of the inverse spacing. -/
def lapRowField (j : ℕ) : RungField G M₁ K := fun m x U ↦
  ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ j)⁻¹ *
    (lapField^[j] (scalarField L ℓ_conf M₁ β_cross δβ K m)) x U

/-- The power zero is the scalar field. -/
theorem lapRowField_zero :
    lapRowField L ℓ_conf M₁ β_cross δβ K 0 = scalarField L ℓ_conf M₁ β_cross δβ K := by
  funext m x U
  unfold lapRowField
  rw [pow_zero, inv_one, one_mul]
  rfl

/-- The fields of the powers are continuous in the links. -/
theorem continuous_lapRowField (j m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))) :
    Continuous (lapRowField L ℓ_conf M₁ β_cross δβ K j m x) :=
  continuous_const.mul
    (continuous_lapField_iterate (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m) j x)

/-- **THE SHORT-DISTANCE LAW OF THE SCALAR FIELD FROM THE SECOND PREMISE.** -/
theorem law_of_scalarField {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    (hℓ : 0 < ℓ_conf)
    (h : CoverAnnulusOrdersLayer2AHyp L F_sc ℓ_conf M₁ K (twoLoopBetaSchedule G L β_cross δβ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r → ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 → euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * Real.log (1 / r) ^ 2 *
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
              ![scalarField L ℓ_conf M₁ β_cross δβ K m, scalarField L ℓ_conf M₁ β_cross δβ K m]
              x - twoPointRadialAF c (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  obtain ⟨_, _, aSeq, s₁, _, _, _, _, _, _, _, _, hcoarse, _⟩ := h
  obtain ⟨hc, hlaw, -⟩ :=
    iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2 L F_sc hℓ K
      (twoLoopBetaSchedule G L β_cross δβ) aSeq s₁ hcoarse
  rw [hplaq, hcR] at hlaw
  rw [hcR] at hc
  have h3 : ∀ (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      faithfulRescaledCubeField F_sc Z β N = rescaledCubeField L.carrier Z β N := by
    intro Z β N _
    unfold faithfulRescaledCubeField rescaledCubeField
    rw [hplaq]
  have h2 : ∀ m : ℕ, (![scalarField L ℓ_conf M₁ β_cross δβ K m,
      scalarField L ℓ_conf M₁ β_cross δβ K m] : Fin 2 →
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) =
      fun _ ↦ scalarField L ℓ_conf M₁ β_cross δβ K m := by
    intro m
    funext i
    fin_cases i <;> rfl
  refine ⟨_, hc, fun ε hε ↦ ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := hlaw ε hε
  refine ⟨r₀, hr₀, fun r hr hr' {δ} hδ hδ' ↦ ?_⟩
  filter_upwards [h1 r hr hr' hδ hδ'] with m hm x hx0 hx1
  have h4 := hm x hx0 hx1
  rw [h3] at h4
  rw [h2 m]
  exact h4

/-- **THE STATES MADE FROM THE SCALAR FIELD BY THE POWERS OF THE LATTICE LAPLACIAN ARE INDEPENDENT,
IN EVERY NUMBER.** From the second premise with moment bounds along the schedule: in every dimension
`D` there are time-positive test functions `f` and `g j` at which the `D × D` matrix of the pairs
of the powers `i < D` of the lattice Laplacian of the scalar field, in units of the inverse
spacing, with the scalar field has a determinant that stays at or above one positive number in
absolute value at all large rungs. -/
theorem exists_independent_floor {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    (hℓ : 0 < ℓ_conf)
    (h : CoverAnnulusOrdersLayer2AHyp L F_sc ℓ_conf M₁ K (twoLoopBetaSchedule G L β_cross δβ))
    (D : ℕ) :
    ∃ (R t v : ℝ) (hR : 0 < R) (ht : 0 < t) (f : SchwartzMap Spacetime4 ℂ)
      (hf : TimePositive R t f) (gs : Fin D → SchwartzMap Spacetime4 ℂ)
      (hgs : ∀ j, TimePositive R t (gs j)), 0 < v ∧
      ∀ᶠ m : ℕ in atTop, v ≤ ‖(Matrix.of fun i j : Fin D ↦
        rungPair L ℓ_conf M₁ β_cross δβ K (lapRowField L ℓ_conf M₁ β_cross δβ K i)
          (scalarField L ℓ_conf M₁ β_cross δβ K) (reflPairOf hR ht hf (hgs j)).1 m).det‖ := by
  obtain ⟨c, hc, hlaw⟩ := law_of_scalarField L ℓ_conf M₁ β_cross δβ K F_sc hplaq hcR hℓ h
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  obtain ⟨δ, r, v, hδ, hr, hδ', hv, hfl⟩ := exists_real_floor
    (fun m ↦ bddMeas_corr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
      ![scalarField L ℓ_conf M₁ β_cross δβ K m, scalarField L ℓ_conf M₁ β_cross δβ K m])
    hsp.1 hsp.2.2.2 hc hlaw D
  have hρ : 0 < δ / 4 := by linarith
  have hD : (0 : ℝ) ≤ D := D.cast_nonneg
  have hf : TimePositive (r * (2 * ((D : ℝ) + 2))) (r * (δ / 4))
      (atScale r hr.ne' (cubeBump4D (δ / 4) hρ ((2 * (δ / 4)) • axisVec 0))) := by
    refine timePositive_atScale hr hρ (fun w hw ↦ ?_) ?_
    · have h1 : ‖w - (2 * (δ / 4)) • axisVec 0‖ ≤ δ / 4 := by
        rw [pi_norm_le_iff_of_nonneg hρ.le]
        exact fun μ ↦ (hw μ).le
      have h2 : ‖(2 * (δ / 4)) • axisVec 0‖ ≤ 1 := by
        rw [norm_smul, norm_axisVec, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have h3 := norm_add_le (w - (2 * (δ / 4)) • axisVec 0) ((2 * (δ / 4)) • axisVec 0)
      rw [sub_add_cancel] at h3
      linarith
    · rw [Pi.smul_apply, smul_eq_mul, show axisVec 0 0 = (1 : ℝ) from Pi.single_eq_same _ _]
      linarith
  have hgs : ∀ j : Fin D, TimePositive (r * (2 * ((D : ℝ) + 2))) (r * (δ / 4))
      (atScale r hr.ne' (cubeBump4D δ hδ (axisPoint j))) := by
    intro j
    have hjD : ((j : ℕ) : ℝ) + 1 ≤ D := by exact_mod_cast j.2
    refine timePositive_atScale hr hδ (fun w hw ↦ ?_) ?_
    · have h1 : ‖w - axisPoint j‖ ≤ δ := by
        rw [pi_norm_le_iff_of_nonneg hδ.le]
        exact fun μ ↦ (hw μ).le
      have h3 := norm_add_le (w - axisPoint j) (axisPoint j)
      rw [sub_add_cancel, norm_axisPoint] at h3
      linarith
    · rw [axisPoint_zero]
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  refine ⟨_, _, v, by positivity, mul_pos hr hρ, _, hf, _, hgs, hv, ?_⟩
  filter_upwards [hfl] with m hm
  refine hm.trans (le_of_eq ?_)
  have hentry : (Matrix.of fun i j : Fin D ↦
      rungPair L ℓ_conf M₁ β_cross δβ K (lapRowField L ℓ_conf M₁ β_cross δβ K i)
        (scalarField L ℓ_conf M₁ β_cross δβ K)
        (reflPairOf (by positivity) (mul_pos hr hρ) hf (hgs j)).1 m) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun i j : Fin D ↦ ∫ x : Fin 2 → Fin 4 → ℝ,
        ((twoLoopSpacing ℓ_conf M₁ m ^ 2) ^ (i : ℕ))⁻¹ *
          ((stepLap (twoLoopSpacing ℓ_conf M₁ m))^[i]
            (fun z ↦ firstTest (δ / 4) hρ (r⁻¹ • z)) (x 0) * secondTest δ hδ j (r⁻¹ • x 1) *
            latticeMixedSiteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
              ![scalarField L ℓ_conf M₁ β_cross δβ K m,
                scalarField L ℓ_conf M₁ β_cross δβ K m] x)) := by
    ext i j
    have hscale : Continuous fun z : Fin 4 → ℝ ↦ r⁻¹ • z := continuous_const_smul r⁻¹
    obtain ⟨hF1, hF2, -, -⟩ := firstTest_props hρ
    obtain ⟨hG1, hG2, -, -⟩ := secondTest_props hδ j
    refine pairing_lapField L.carrier.continuous_wilsonPlaq _ (hsp.1 m).ne'
      (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m)
      (continuous_scalarField L ℓ_conf M₁ β_cross δβ K m) i _
      (A := fun z ↦ firstTest (δ / 4) hρ (r⁻¹ • z)) (B := fun z ↦ secondTest δ hδ j (r⁻¹ • z))
      (hF1.continuous.comp hscale)
      (hF2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')))
      (hG1.comp hscale)
      (hG2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))) _ fun x ↦ ?_
    rw [reflPairOf_apply, atScale_apply, atScale_apply, ← map_smul, cubeBump_real hρ,
      cubeBump_real hδ, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rfl
  rw [hentry, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]

end Schedule

end

end Aperanton.IndependentScalarStates4D
