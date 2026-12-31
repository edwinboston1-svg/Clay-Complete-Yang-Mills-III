/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitsOfTheCorrelatorsHaveTwoMirrorsAndTheSymmetriesOfTheLattice4D
import Aperanton.WilsonShellEnergyFromOneSeparatedPair4D

/-!
# A change of length unit for the Wilson correlators and their limits

Keep the carrier, lattice sizes, couplings and cells fixed. Multiplying the physical
reference length by `s > 0` multiplies the spacing by `s` and the centred cube field by
`s⁻⁴`. For the SU(2) pair, the two cell indices are unchanged and `r⁸ C(r)` is invariant.
At every order the same law passes to the off-diagonal limits with the points
rescaled as well. This compares two choices of length unit for the same Wilson data.

For the pair, a logarithmic decay rate, when it exists, transforms by `m ↦ m / s`.
All positive numerical rates are obtained by changing the unit, while the product of
the initial spacing and the rate stays fixed. An external mass held numerically fixed
does not have this property. No existence of a continuum limit, isolated glueball pole,
or value of the dimensionless product is asserted.
-/

set_option autoImplicit false

open Filter Topology

namespace Aperanton.ChangeOfLengthUnitForTheWilsonCorrelatorsAndTheirLimits4D

open Aperanton.ClayYangMillsDefs (SpacetimeN)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D (canonicalCubeScale)
open Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField)
open Aperanton.ClaySpecLatticeVariance4D (aff)
open Aperanton.LatticePlanarSquareCumulant4D (siteCorrSites_smul)
open Aperanton.UVCurvedCollarAndLatticeAF4D (gridMidpointN)
open Aperanton.MidpointClauseAtALogarithmicResolution4D (rungCorr)
open Aperanton.LimitsHaveTwoMirrors4D (FilterLimit)
open Aperanton.WilsonShellEnergyFromOneSeparatedPair4D (axis locations pair_scale physical)

noncomputable section

variable {s ℓ : ℝ} {k : ℕ}

theorem spacing_mul (s ℓ : ℝ) (M j : ℕ) :
    twoLoopSpacing (s * ℓ) M j = s * twoLoopSpacing ℓ M j := by
  unfold twoLoopSpacing
  rw [mul_div_assoc]

theorem cubeScale_mul (s ℓ c : ℝ) (M j : ℕ) :
    canonicalCubeScale c (twoLoopSpacing (s * ℓ) M) j =
      s⁻¹ ^ 4 * canonicalCubeScale c (twoLoopSpacing ℓ M) j := by
  unfold canonicalCubeScale
  rw [spacing_mul, mul_inv, mul_pow]
  ring

lemma axis_smul (s t : ℝ) : s • axis t = axis (s * t) := by
  funext i μ
  fin_cases i <;> fin_cases μ <;> simp [axis]

/-- The dimensionless SU(2) cube pair is unchanged, including at cell boundaries. -/
theorem su2_physical_pair (hs : 0 < s) (M : ℕ) [NeZero M] (ℓ : ℝ) (β : ℕ → ℝ)
    (j : ℕ) (r : ℝ) :
    (s * r) ^ 8 * physical M (s * ℓ) β j (s * r) =
      r ^ 8 * physical M ℓ β j r := by
  have loc (N : ℕ) (a : ℝ) :
      locations N (s * a) (axis (s * r)) = locations N a (axis r) := by
    rw [← axis_smul]
    funext i
    unfold locations
    congr 1
    funext μ
    change ⌊s * axis r i μ / (s * a)⌋ = ⌊axis r i μ / a⌋
    rw [mul_div_mul_left _ _ hs.ne']
  unfold physical
  rw [pair_scale, pair_scale, spacing_mul, loc, mul_inv]
  field_simp

/-- The simultaneous change of coordinates and field units at order `k`. -/
def dilate (s : ℝ) (C : SpacetimeN k → ℝ) (x : SpacetimeN k) : ℝ :=
  (s⁻¹ ^ 4) ^ k * C (s⁻¹ • x)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (F : FaithfulGaugeCarrier G d) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ)

/-- Homogeneity of the actual Wilson expectation at fixed cells and arbitrary coupling. -/
theorem rungCorr_mul (s ℓ : ℝ) (k j : ℕ) (n : Fin k → Fin 4 → ℤ) :
    rungCorr F (s * ℓ) M K β k j n =
      (s⁻¹ ^ 4) ^ k * rungCorr F ℓ M K β k j n := by
  unfold rungCorr
  rw [cubeScale_mul, ← siteCorrSites_smul]
  congr 1
  funext y U
  unfold faithfulRescaledCubeField aff
  rw [mul_assoc]

/-- Every off-diagonal limit transforms on the very same filter of rungs. -/
theorem filterLimit_dilate (hs : 0 < s) {U : Filter ℕ} {C : SpacetimeN k → ℝ}
    (h : FilterLimit (twoLoopSpacing ℓ M) (rungCorr F ℓ M K β k) U C) :
    FilterLimit (twoLoopSpacing (s * ℓ) M) (rungCorr F (s * ℓ) M K β k) U (dilate s C) := by
  intro x hx n hn
  have hi : Function.Injective (s⁻¹ • x) := by
    intro i j hij
    apply hx
    change s⁻¹ • x i = s⁻¹ • x j at hij
    simpa [smul_smul, hs.ne'] using congrArg (fun v ↦ s • v) hij
  have hmid : Tendsto (fun j ↦ gridMidpointN (twoLoopSpacing ℓ M j) k (n j))
      U (𝓝 (s⁻¹ • x)) := by
    refine ((tendsto_const_nhds (x := s⁻¹)).smul hn).congr fun j ↦ ?_
    funext i μ
    simp only [Pi.smul_apply, smul_eq_mul, gridMidpointN, spacing_mul]
    field_simp
  exact ((h _ hi n hmid).const_mul ((s⁻¹ ^ 4) ^ k)).congr fun j ↦
    (rungCorr_mul F M K β s ℓ k j (n j)).symm

/-- The logarithmic rate along the time axis. Eventual nonvanishing excludes a rate
    obtained by evaluating Lean's total logarithm at zero. -/
def AxisLogRate (C : SpacetimeN 2 → ℝ) (m : ℝ) : Prop :=
  (∀ᶠ t : ℝ in atTop, C (axis t) ≠ 0) ∧
    Tendsto (fun t ↦ -Real.log |C (axis t)| / t) atTop (𝓝 m)

theorem dilate_axis (s : ℝ) (C : SpacetimeN 2 → ℝ) (t : ℝ) :
    dilate s C (axis t) = (s⁻¹ ^ 4) ^ 2 * C (axis (s⁻¹ * t)) := by
  rw [dilate, axis_smul]

/-- The pair's eighth power contributes only a constant to the logarithm. -/
theorem AxisLogRate.dilate_of_pos {C : SpacetimeN 2 → ℝ} {m : ℝ}
    (h : AxisLogRate C m) (hs : 0 < s) : AxisLogRate (dilate s C) (m / s) := by
  have ht : Tendsto (fun t : ℝ ↦ s⁻¹ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr hs)
  have hev : ∀ᶠ t : ℝ in atTop, C (axis (s⁻¹ * t)) ≠ 0 := ht.eventually h.1
  have hc : 0 < (s⁻¹ ^ 4) ^ 2 := by positivity
  constructor
  · filter_upwards [hev] with t hne
    rw [dilate_axis]
    exact mul_ne_zero hc.ne' hne
  · have hzero : Tendsto (fun t : ℝ ↦ Real.log ((s⁻¹ ^ 4) ^ 2) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim := ((h.2.comp ht).div_const s).sub hzero
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t hne ht0
    simp only [Function.comp_apply, dilate_axis, abs_mul, abs_of_pos hc,
      Real.log_mul hc.ne' (abs_ne_zero.mpr hne)]
    field_simp
    ring

/-- The dimensionless rate is unchanged at every rung. -/
theorem spacing_mul_rate (hs : 0 < s) (ℓ m : ℝ) (M j : ℕ) :
    twoLoopSpacing (s * ℓ) M j * (m / s) = twoLoopSpacing ℓ M j * m := by
  rw [spacing_mul]
  field_simp

/-- For any positive target number the same Wilson data admit that numerical
    value of an existing positive decay rate, with the same initial spacing times rate. -/
theorem any_positive_rate_by_change_of_unit (hℓ : 0 < ℓ) {U : Filter ℕ}
    {C : SpacetimeN 2 → ℝ} {m : ℝ} (hm : 0 < m)
    (h : FilterLimit (twoLoopSpacing ℓ M) (rungCorr F ℓ M K β 2) U C)
    (hr : AxisLogRate C m) {r : ℝ} (hr0 : 0 < r) :
    ∃ ℓ' : ℝ, 0 < ℓ' ∧ twoLoopSpacing ℓ' M 0 * r = twoLoopSpacing ℓ M 0 * m ∧
      ∃ C', FilterLimit (twoLoopSpacing ℓ' M) (rungCorr F ℓ' M K β 2) U C' ∧
        AxisLogRate C' r := by
  have hs := div_pos hm hr0
  have he : m / (m / r) = r := by field_simp
  refine ⟨m / r * ℓ, mul_pos hs hℓ, ?_, _, filterLimit_dilate F M K β hs h, ?_⟩
  · simpa only [he] using spacing_mul_rate hs ℓ m M 0
  · simpa only [he] using hr.dilate_of_pos hs

/-- A fixed nonzero external mass cannot keep the same product with the initial
    spacing in two different length units. -/
theorem fixed_mass_product_eq_iff (hℓ : 0 < ℓ) {p : ℝ} (hp : p ≠ 0) :
    twoLoopSpacing (s * ℓ) M 0 * p = twoLoopSpacing ℓ M 0 * p ↔ s = 1 := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 0
  rw [spacing_mul, mul_assoc]
  exact mul_eq_right₀ (mul_ne_zero ha.ne' hp)

end

end Aperanton.ChangeOfLengthUnitForTheWilsonCorrelatorsAndTheirLimits4D
