/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D

/-!
# The two-sheet pinned partition function does not depend on the pinned element; the pinned
  centre-twist deficit and the pinned stiffness of `SU(2)` are zero
  (`Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D`, `PSG1`–`PSG5`)

Staked before the first compile in
`STDLIB/build/aperanton/exothen2/unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`, section 9
(commit `af95424261`).

`(UNB)` is not proved. `(A)` is not proved.

## Why

`PinnedBoundaryHolonomyReflectionPositivity4D` pins the links `(x, 1)` with `x 0 = 1`, `x 1 = 0`
and their time reflections by the weight `exp (β_pin * ∑ s (g⁻¹ * U (x, 1)))`. These are single
links with pairwise disjoint endpoints, and every link is integrated with Haar measure. A gauge
function supported on ONE of the two sheets multiplies that sheet's pinned links on the left and
touches no pinned link of the other sheet. So the pinned element of one sheet can be moved
freely (`W = 0`: Elitzur's theorem for a product of functions of links with disjoint endpoints).

## What this file proves

* `PSG1` (`twoPinPartition4D_reflSeam_shift`): for every compact group, every class function
  `s`, `3 ≤ N 0`, `2 ≤ N 1` and every `h`:
  `twoPinPartition4D G s β β_pin N g₁ g₂ = twoPinPartition4D G s β β_pin N (h⁻¹ * g₁) g₂`.
* `PSG2` (`pinnedHolonomyZ4D_eq_one`, `twoPinPartition4D_eq_one_one`):
  `pinnedHolonomyZ4D G s β β_pin N g = pinnedHolonomyZ4D G s β β_pin N 1` for every `g`, and
  `twoPinPartition4D` takes one value.
* `PSG3` (`su2_pinned_centre_twist_deficit_eq_zero`,
  `su2_ymExpect4D_pinned_twist_deficit_eq_zero`): for `SU(2)` the pinned centre-twist deficit
  `1 - Z_pin(-1) / Z_pin(1)` is `0`, and so is the same deficit written with `ymExpect4D`.
* `PSG4` (`su2PinnedMeanCurrent4D_eq_zero`): the pinned mean current is `0` at every angle.
* `PSG5` (`su2PinnedStiffness4D_eq_zero`): `su2PinnedStiffness4D β β_pin N hunit = 0`.

## What follows for the library, and what this file does not prove

`su2_pinned_casimir_stiffness_bound_50_3_d` and
`su2_ymExpect4D_pinned_twist_le_two_stiffness`
(`SU2PinnedCharacterPositivityAndCasimirStiffness4D`) read `0 ≤ 2 * 0` at every coupling and
every box, and the Cramér–Rao bound of `SU2HaarLieIBPCasimirAndWittenStein4D` bounds `0` from
above. They are true and they measure nothing: no statement about the periodic box follows from
them. A pinned box with content needs pins on links that form closed loops (then only a
simultaneous conjugation is a gauge change) and two sheets far apart; that box is not built
here. No bound of a twist ratio or of a swap defect is proved here.
-/

set_option autoImplicit false

namespace Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D

noncomputable section

/-! ## Section 1 (`PSG1`, `PSG2`): one gauge change on the reflected sheet -/

/-- `1 ≠ -1` in `ZMod n` once `3 ≤ n`. -/
lemma zmod_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ -1 := by
  intro h
  have h11 : (1 : ZMod n) + 1 = 0 := by
    calc (1 : ZMod n) + 1 = 1 + -1 := by rw [← h]
      _ = 0 := add_neg_cancel 1
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    rw [← h11]
    norm_num
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- The gauge function equal to `h` on the reflected pinned sheet `{y | y 0 = -1 ∧ y 1 = 0}`
    and `1` elsewhere. -/
def reflSeamGauge {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h : G) (y : Site4D N) : G :=
  if y 0 = -1 ∧ y 1 = 0 then h else 1

/-- On a pinned link of the reflected sheet the gauge change by `reflSeamGauge h` is the left
    multiplication by `h`. -/
lemma reflLinkConfig0_gaugeTransform_reflSeamGauge
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN1 : 2 ≤ N 1) (h : G) (U : Link4D N → G) {x : Site4D N} (hx : x ∈ pinSliceSites N) :
    reflLinkConfig0 (gaugeTransform4D (reflSeamGauge h) U) (x, 1) =
      h * reflLinkConfig0 U (x, 1) := by
  have : Fact (1 < N 1) := ⟨by omega⟩
  have hx0 : x 0 = 1 := ((Finset.mem_filter.mp hx).2).1
  have hx1 : x 1 = 0 := ((Finset.mem_filter.mp hx).2).2
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have hr0 : (reflSite0 x) 0 = -1 := by
    unfold reflSite0
    rw [Function.update_self, hx0]
  have hr1 : (reflSite0 x) 1 = 0 := by
    unfold reflSite0
    rw [Function.update_of_ne h10, hx1]
  have hs1 : (shiftSite4D (reflSite0 x) 1) 1 ≠ 0 := by
    unfold shiftSite4D
    rw [Function.update_self, hr1, zero_add]
    exact one_ne_zero
  have hg1 : reflSeamGauge h (reflSite0 x) = h := by
    unfold reflSeamGauge
    split_ifs with hc
    · rfl
    · exact absurd ⟨hr0, hr1⟩ hc
  have hg2 : reflSeamGauge h (shiftSite4D (reflSite0 x) 1) = 1 := by
    unfold reflSeamGauge
    split_ifs with hc
    · exact absurd hc.2 hs1
    · rfl
  unfold reflLinkConfig0 gaugeTransform4D
  simp only [h10, ↓reduceIte, reflLinkPerm0_apply]
  rw [hg1, hg2, inv_one, mul_one]

/-- The pin of the reflected sheet: the pinned element is moved by `h⁻¹`. -/
lemma posHalfPinWeight_refl_reflSeamGauge
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN1 : 2 ≤ N 1) (s : G → ℝ) (β_pin : ℝ) (g h : G) (U : Link4D N → G) :
    posHalfPinWeight s β_pin g (reflLinkConfig0 (gaugeTransform4D (reflSeamGauge h) U)) =
      posHalfPinWeight s β_pin (h⁻¹ * g) (reflLinkConfig0 U) := by
  unfold posHalfPinWeight
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [reflLinkConfig0_gaugeTransform_reflSeamGauge hN1 h U hx]
  congr 1
  group

/-- The pin of the other sheet is not touched. -/
lemma posHalfPinWeight_reflSeamGauge
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (s : G → ℝ) (β_pin : ℝ) (g h : G) (U : Link4D N → G) :
    posHalfPinWeight s β_pin g (gaugeTransform4D (reflSeamGauge h) U) =
      posHalfPinWeight s β_pin g U := by
  have : Fact (1 < N 1) := ⟨by omega⟩
  unfold posHalfPinWeight
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : x 0 = 1 := ((Finset.mem_filter.mp hx).2).1
  have hx1 : x 1 = 0 := ((Finset.mem_filter.mp hx).2).2
  have hne : (1 : ZMod (N 0)) ≠ -1 := zmod_one_ne_neg_one hN0
  have hg1 : reflSeamGauge h x = 1 := by
    unfold reflSeamGauge
    split_ifs with hc
    · exact absurd (hx0 ▸ hc.1) hne
    · rfl
  have hsh1 : (shiftSite4D x 1) 1 ≠ 0 := by
    unfold shiftSite4D
    rw [Function.update_self, hx1, zero_add]
    exact one_ne_zero
  have hg2 : reflSeamGauge h (shiftSite4D x 1) = 1 := by
    unfold reflSeamGauge
    split_ifs with hc
    · exact absurd hc.2 hsh1
    · rfl
  have hgt : gaugeTransform4D (reflSeamGauge h) U (x, 1) = U (x, 1) := by
    change reflSeamGauge h x * U (x, 1) * (reflSeamGauge h (shiftSite4D x 1))⁻¹ = U (x, 1)
    rw [hg1, hg2, inv_one, mul_one, one_mul]
  rw [hgt]

section GeneralGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **`PSG1` (`twoPinPartition4D_reflSeam_shift`).** A gauge change on the reflected sheet alone
    moves that sheet's pinned element: `Z_two(g₁, g₂) = Z_two(h⁻¹ * g₁, g₂)` for every `h`. -/
theorem twoPinPartition4D_reflSeam_shift
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β β_pin : ℝ) (g₁ g₂ h : G) :
    twoPinPartition4D G s β β_pin N g₁ g₂ =
      twoPinPartition4D G s β β_pin N (h⁻¹ * g₁) g₂ := by
  unfold twoPinPartition4D
  set me := (gaugeHomeomorph4D G (N := N) (reflSeamGauge h)).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) (reflSeamGauge h)
  conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β (gaugeTransform4D (reflSeamGauge h) U) *
      (posHalfPinWeight s β_pin g₁ (reflLinkConfig0 (gaugeTransform4D (reflSeamGauge h) U)) *
        posHalfPinWeight s β_pin g₂ (gaugeTransform4D (reflSeamGauge h) U)) = _
  rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β (reflSeamGauge h) U,
    posHalfPinWeight_refl_reflSeamGauge hN1 s β_pin g₁ h U,
    posHalfPinWeight_reflSeamGauge hN0 hN1 s β_pin g₂ h U]

omit [T2Space G] in
/-- **`PSG2a` (`pinnedHolonomyZ4D_eq_one`).** The pinned partition function does not depend on
    the pinned element. -/
theorem pinnedHolonomyZ4D_eq_one
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β β_pin : ℝ) (g : G) :
    pinnedHolonomyZ4D G s β β_pin N g = pinnedHolonomyZ4D G s β β_pin N 1 := by
  unfold pinnedHolonomyZ4D
  rw [twoPinPartition4D_reflSeam_shift G hN0 hN1 hs_conj β β_pin g 1 g, inv_mul_cancel]

omit [T2Space G] in
/-- **`PSG2b` (`twoPinPartition4D_eq_one_one`).** The two-sheet partition function takes one
    value. -/
theorem twoPinPartition4D_eq_one_one
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β β_pin : ℝ) (g₁ g₂ : G) :
    twoPinPartition4D G s β β_pin N g₁ g₂ = twoPinPartition4D G s β β_pin N 1 1 := by
  rw [twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv G hN1 hs hs_conj β β_pin g₁ g₂,
    pinnedHolonomyZ4D_eq_one G hN0 hN1 hs_conj β β_pin (g₂⁻¹ * g₁)]
  rfl

end GeneralGroup

/-! ## Section 2 (`PSG3`): the pinned centre-twist deficit of `SU(2)` is zero -/

/-- **`PSG3a` (`su2_pinned_centre_twist_deficit_eq_zero`).** -/
theorem su2_pinned_centre_twist_deficit_eq_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 = 0 := by
  have hpos := pinnedHolonomyZ4D_pos SU2Group (continuous_charPlaq SU2Group su2FundRep)
    β β_pin (N := N) 1
  rw [pinnedHolonomyZ4D_eq_one SU2Group hN0 hN1 (charPlaq_conj SU2Group su2FundRep) β β_pin
    su2NegOne, div_self hpos.ne', sub_self]

/-- **`PSG3b` (`su2_ymExpect4D_pinned_twist_deficit_eq_zero`).** The same deficit written with
    `ymExpect4D`, the left side of `su2_ymExpect4D_pinned_twist_le_two_stiffness`. -/
theorem su2_ymExpect4D_pinned_twist_deficit_eq_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ) :
    1 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin su2NegOne (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) /
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) = 0 := by
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  have hZ : 0 < wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N :=
    wilsonPartition4D_pos SU2Group hs β N
  have hneg := pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D SU2Group hs β β_pin
    (N := N) su2NegOne
  have hone := pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D SU2Group hs β β_pin
    (N := N) 1
  have hconst := pinnedHolonomyZ4D_eq_one SU2Group hN0 hN1 (charPlaq_conj SU2Group su2FundRep)
    β β_pin (N := N) su2NegOne
  have hpos := pinnedHolonomyZ4D_pos SU2Group hs β β_pin (N := N) 1
  have heq : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin su2NegOne (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) =
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) :=
    mul_left_cancel₀ hZ.ne' (by rw [← hneg, ← hone, hconst])
  have hE1 : 0 < ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) := by
    rw [hone] at hpos
    exact (mul_pos_iff_of_pos_left hZ).mp hpos
  rw [heq, div_self hE1.ne', sub_self]

/-! ## Section 3 (`PSG4`, `PSG5`): the mean current and the stiffness are zero -/

/-- The character of `a_θ * u`. -/
lemma charPlaq_su2AxisGroup_mul {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (θ : ℝ) (u : SU2Group) :
    charPlaq SU2Group su2FundRep (su2AxisGroup hunit θ * u) =
      Real.cos θ * charPlaq SU2Group su2FundRep u +
        Real.sin θ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re := by
  unfold charPlaq ContUnitaryRep.char
  change (Matrix.trace (su2AxisExp n₁ n₂ n₃ θ * u.1.1)).re =
    Real.cos θ * (Matrix.trace u.1.1).re +
      Real.sin θ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re
  have hlin : su2AxisExp n₁ n₂ n₃ θ * u.1.1 =
      (Real.cos θ : ℂ) • u.1.1 +
        (Real.sin θ : ℂ) • ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1) := by
    unfold su2AxisExp
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, mul_comm (Real.sin θ : ℂ) Complex.I]
  have hsmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
    fun r z ↦ by simp [smul_eq_mul]
  rw [hlin, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, hsmul, hsmul]

/-- The current component of `a_θ * u`. -/
lemma pauliCurrent_su2AxisGroup_mul {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (θ : ℝ) (u : SU2Group) :
    (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * (su2AxisGroup hunit θ * u).1.1)).re =
      Real.cos θ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re -
        Real.sin θ * charPlaq SU2Group su2FundRep u := by
  unfold charPlaq ContUnitaryRep.char
  change (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) *
      (su2AxisExp n₁ n₂ n₃ θ * u.1.1))).re =
    Real.cos θ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re -
      Real.sin θ * (Matrix.trace u.1.1).re
  have hP2 : su2PauliDot n₁ n₂ n₃ * su2PauliDot n₁ n₂ n₃ = 1 := by
    have h := (su2AxisTwist_at_pi_eq_neg_one_and_periodic hunit).1
    rwa [sq] at h
  have e1 : su2AxisExp n₁ n₂ n₃ θ * u.1.1 =
      (Real.cos θ : ℂ) • u.1.1 +
        (Complex.I * (Real.sin θ : ℂ)) • (su2PauliDot n₁ n₂ n₃ * u.1.1) := by
    unfold su2AxisExp
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  have e2 : (Complex.I • su2PauliDot n₁ n₂ n₃) * (su2PauliDot n₁ n₂ n₃ * u.1.1) =
      Complex.I • u.1.1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
  have e3 : (Complex.I * (Real.sin θ : ℂ)) * Complex.I = -(Real.sin θ : ℂ) := by
    linear_combination (Real.sin θ : ℂ) * Complex.I_mul_I
  have hlin : (Complex.I • su2PauliDot n₁ n₂ n₃) * (su2AxisExp n₁ n₂ n₃ θ * u.1.1) =
      (Real.cos θ : ℂ) • ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1) -
        (Real.sin θ : ℂ) • u.1.1 := by
    rw [e1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, e2, smul_smul, e3, neg_smul,
      sub_eq_add_neg]
  have hsmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
    fun r z ↦ by simp [smul_eq_mul]
  rw [hlin, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Complex.sub_re, hsmul, hsmul]

/-- The gauge change of the reflected sheet by the axis element `a_t` carries the current
    observable at the angle `t` to the one at the angle `0`. -/
lemma su2PinCurrentObs_gaugeTransform_reflSeamGauge
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1) (β_pin : ℝ) {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) (U : Link4D N → SU2Group) :
    su2PinCurrentObs β_pin n₁ n₂ n₃ t
        (gaugeTransform4D (reflSeamGauge (su2AxisGroup hunit t)) U) =
      su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U := by
  unfold su2PinCurrentObs
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [reflLinkConfig0_gaugeTransform_reflSeamGauge hN1 (su2AxisGroup hunit t) U hx,
    charPlaq_su2AxisGroup_mul hunit t, pauliCurrent_su2AxisGroup_mul hunit t,
    Real.sin_zero, Real.cos_zero]
  linear_combination
    (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * (reflLinkConfig0 U (x, 1)).1.1)).re *
      Real.sin_sq_add_cos_sq t

/-- The numerator of the mean current at the angle `t` is the numerator with both sheets
    pinned to `1` and the current at the angle `0`. -/
lemma su2PinnedCurrentIntegral_eq
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) :
    (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
              (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
          su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)) =
      ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
          su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U ∂(linkHaar4D SU2Group N) := by
  set me := (gaugeHomeomorph4D SU2Group (N := N)
    (reflSeamGauge (su2AxisGroup hunit t))).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D SU2Group N) (linkHaar4D SU2Group N) :=
    measurePreserving_gaugeTransform4D SU2Group (N := N) (reflSeamGauge (su2AxisGroup hunit t))
  conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β
        (gaugeTransform4D (reflSeamGauge (su2AxisGroup hunit t)) U) *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 (gaugeTransform4D (reflSeamGauge (su2AxisGroup hunit t)) U)) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1
          (gaugeTransform4D (reflSeamGauge (su2AxisGroup hunit t)) U)) *
      su2PinCurrentObs β_pin n₁ n₂ n₃ t
        (gaugeTransform4D (reflSeamGauge (su2AxisGroup hunit t)) U) = _
  rw [wilsonBoltzmann4D_gauge_invariant (charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep) β (reflSeamGauge (su2AxisGroup hunit t)) U,
    posHalfPinWeight_refl_reflSeamGauge hN1 (charPlaq SU2Group su2FundRep) β_pin
      (su2AxisGroup hunit t) (su2AxisGroup hunit t) U,
    inv_mul_cancel,
    posHalfPinWeight_reflSeamGauge hN0 hN1 (charPlaq SU2Group su2FundRep) β_pin 1
      (su2AxisGroup hunit t) U,
    su2PinCurrentObs_gaugeTransform_reflSeamGauge hN1 β_pin hunit t U]

/-- **`PSG4` (`su2PinnedMeanCurrent4D_eq_zero`).** The pinned mean current is zero at every
    angle. -/
theorem su2PinnedMeanCurrent4D_eq_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) :
    su2PinnedMeanCurrent4D β β_pin N hunit t = 0 := by
  have h0 := (hasDerivAt_su2PinnedMeanCurrent_zero hN1 β β_pin hunit).1
  have hpos0 := pinnedHolonomyZ4D_pos SU2Group (continuous_charPlaq SU2Group su2FundRep)
    β β_pin (N := N) (su2AxisGroup hunit 0)
  unfold su2PinnedMeanCurrent4D at h0 ⊢
  have hJ0 := (div_eq_zero_iff.mp h0).resolve_right hpos0.ne'
  rw [su2PinnedCurrentIntegral_eq hN0 hN1 β β_pin hunit 0] at hJ0
  rw [su2PinnedCurrentIntegral_eq hN0 hN1 β β_pin hunit t, hJ0, zero_div]

/-- **`PSG5` (`su2PinnedStiffness4D_eq_zero`).** The pinned stiffness of `SU(2)` is zero at every
    coupling and on every box with `3 ≤ N 0` and `2 ≤ N 1`. -/
theorem su2PinnedStiffness4D_eq_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    su2PinnedStiffness4D β β_pin N hunit = 0 := by
  have hd := (hasDerivAt_su2PinnedMeanCurrent_zero hN1 β β_pin hunit).2
  have hfun : su2PinnedMeanCurrent4D β β_pin N hunit = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ su2PinnedMeanCurrent4D_eq_zero hN0 hN1 β β_pin hunit t
  rw [hfun] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

end

end Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D
