/-
  Aperanton/HaarVarPositive4D.lean

  THE HAAR VARIANCE OF A CONTINUOUS FUNCTION IS ZERO ONLY WHEN THE FUNCTION IS CONSTANT; IT IS
  POSITIVE AT THE PLAQUETTE FUNCTION OF EVERY CARRIER; THE FLOOR OF THE STATIC RESPONSE IS
  POSITIVE

  The slope page, section 90, rows HV1 to HV5 (staked alone, ebc5b1ac2f, 2026-11-19 08:38 EST,
  before any line of this file).  For the record's 5.1 (ii): the chain of the slope page's 77.3
  divides by the floor of `LayerStaticResponse4D` (`exp(-(48 B |β|)) * haarVar s / (972 * s 1)`)
  and takes half of it as the `eps` of seat `iii-44`'s `ColdPairTail4D.exists_farSum_le`, which
  asks `0 < eps`.  The kernel held `haarVar`, `haarVar_nonneg` and `haarVar_const`
  (`ActionVarianceFloor4D`) and no statement that the Haar variance is positive anywhere.

  WHAT IT PROVES.

    HV1  `haarVar_pos_of_ne_mean`: for a continuous `s` and a point where `s` differs from its
         Haar mean, `0 < haarVar s`;
    HV2  `haarVar_eq_zero_iff`: for a continuous `s`, `haarVar s = 0` exactly when `s` is
         everywhere equal to its Haar mean;
    HV3  `haarVar_wilsonPlaq_eq`: for a carrier, the Haar variance of its plaquette function is
         the Haar integral of its square;
    HV4  `haarVar_wilsonPlaq_pos`: for a carrier, `0 < haarVar C.wilsonPlaq`;
    HV5  `staticFloor_pos`: for a carrier and all real `B`, `β`,
         `0 < exp(-(48 B |β|)) * haarVar C.wilsonPlaq / (972 * C.wilsonPlaq 1)`.

  HOW.  `(s - mean)^2` is continuous, not negative, and not zero at the point; `probHaar G` is a
  Haar measure, so it is positive on nonempty open sets (Mathlib's
  `integral_pos_of_integrable_nonneg_nonzero`).  For a carrier the Haar mean of the plaquette
  function is `0` (`OneStep4D.integral_wilsonPlaq_eq_zero`, the orthogonality of its character
  against the trivial representation) and its value at `1` is the dimension, which is positive
  (`wilsonPlaq_one_pos`).  Classical, W = 0.

  WHAT IT REFUSES.  HV4 is false for the trivial representation (its plaquette function is the
  constant `1`, of variance `0` by `haarVar_const`); the two hypotheses of a carrier (dimension at
  least two, no invariant subspace) enter through the mean.  It gives no number under `haarVar`
  other than HV3's integral.  It proves nothing about the measure of the lattice.  It takes no
  gap, no cold box and no limit as a hypothesis, and it shortens no statement of the record's 5.1.
  The four-dimensional continuum gap is not proved.
-/
import Aperanton.ActionVarianceFloor4D
import Aperanton.OneStepCarrier4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.HaarVarPositive4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ActionVarianceFloor4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **HV1. THE HAAR VARIANCE OF A CONTINUOUS FUNCTION THAT DIFFERS FROM ITS HAAR MEAN AT ONE
POINT IS POSITIVE.** -/
theorem haarVar_pos_of_ne_mean {s : G → ℝ} (hs : Continuous s) {g₀ : G}
    (hg₀ : s g₀ ≠ ∫ h : G, s h ∂(probHaar G)) : 0 < haarVar s := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ h : G, s h ∂(probHaar G) := ⟨_, rfl⟩
  have hc : Continuous fun g : G ↦ (s g - m) ^ 2 := (hs.sub continuous_const).pow 2
  have h1 : s g₀ - m ≠ 0 := by
    rw [hm]
    exact sub_ne_zero.mpr hg₀
  have hne : (fun g : G ↦ (s g - m) ^ 2) g₀ ≠ 0 := pow_ne_zero 2 h1
  have hpos : 0 < ∫ g : G, (s g - m) ^ 2 ∂(probHaar G) :=
    integral_pos_of_integrable_nonneg_nonzero hc (integrable_probHaar hc)
      (fun g ↦ sq_nonneg (s g - m)) hne
  unfold haarVar
  rw [← hm]
  exact hpos

/-- **HV2. THE HAAR VARIANCE OF A CONTINUOUS FUNCTION IS ZERO EXACTLY WHEN THE FUNCTION IS
EVERYWHERE EQUAL TO ITS HAAR MEAN.** -/
theorem haarVar_eq_zero_iff {s : G → ℝ} (hs : Continuous s) :
    haarVar s = 0 ↔ ∀ g : G, s g = ∫ h : G, s h ∂(probHaar G) := by
  constructor
  · intro h0 g
    by_contra hne
    exact absurd h0 (haarVar_pos_of_ne_mean hs hne).ne'
  · intro hall
    have hz : (fun g : G ↦ (s g - ∫ h : G, s h ∂(probHaar G)) ^ 2) = fun _ : G ↦ (0 : ℝ) :=
      funext fun g ↦ sq_eq_zero_iff.mpr (sub_eq_zero.mpr (hall g))
    unfold haarVar
    exact (congrArg (fun f : G → ℝ ↦ ∫ g : G, f g ∂(probHaar G)) hz).trans (integral_zero _ _)

/-- **HV3.** For a carrier, the Haar variance of the plaquette function is the Haar integral of
its square: the mean is `0`. -/
theorem haarVar_wilsonPlaq_eq {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    haarVar C.wilsonPlaq = ∫ g : G, C.wilsonPlaq g ^ 2 ∂(probHaar G) := by
  have h0 : ∫ h : G, C.wilsonPlaq h ∂(probHaar G) = 0 := OneStep4D.integral_wilsonPlaq_eq_zero C
  have hfun : (fun g : G ↦ (C.wilsonPlaq g - ∫ h : G, C.wilsonPlaq h ∂(probHaar G)) ^ 2) =
      fun g : G ↦ C.wilsonPlaq g ^ 2 := by
    funext g
    rw [h0, sub_zero]
  unfold haarVar
  exact congrArg (fun f : G → ℝ ↦ ∫ g : G, f g ∂(probHaar G)) hfun

/-- **HV4. THE HAAR VARIANCE OF THE PLAQUETTE FUNCTION OF A CARRIER IS POSITIVE.**  The mean is
`0` and the value at the unit is the dimension. -/
theorem haarVar_wilsonPlaq_pos {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    0 < haarVar C.wilsonPlaq := by
  have h0 : ∫ h : G, C.wilsonPlaq h ∂(probHaar G) = 0 := OneStep4D.integral_wilsonPlaq_eq_zero C
  have h1 : C.wilsonPlaq 1 ≠ ∫ h : G, C.wilsonPlaq h ∂(probHaar G) := by
    rw [h0]
    exact (wilsonPlaq_one_pos C).ne'
  exact haarVar_pos_of_ne_mean C.continuous_wilsonPlaq h1

/-- **HV5. THE FLOOR OF THE STATIC RESPONSE IS POSITIVE FOR EVERY CARRIER**, at every bound `B`
and every coupling `β`. -/
theorem staticFloor_pos {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (B β : ℝ) :
    0 < Real.exp (-(48 * B * |β|)) * haarVar C.wilsonPlaq / (972 * C.wilsonPlaq 1) := by
  have h1 : 0 < haarVar C.wilsonPlaq := haarVar_wilsonPlaq_pos C
  have h2 : 0 < C.wilsonPlaq 1 := wilsonPlaq_one_pos C
  have h3 : 0 < Real.exp (-(48 * B * |β|)) := Real.exp_pos _
  have h4 : (0 : ℝ) < 972 := by norm_num
  exact div_pos (mul_pos h3 h1) (mul_pos h4 h2)

end

end Aperanton.HaarVarPositive4D

#print axioms Aperanton.HaarVarPositive4D.haarVar_pos_of_ne_mean
#print axioms Aperanton.HaarVarPositive4D.haarVar_eq_zero_iff
#print axioms Aperanton.HaarVarPositive4D.haarVar_wilsonPlaq_eq
#print axioms Aperanton.HaarVarPositive4D.haarVar_wilsonPlaq_pos
#print axioms Aperanton.HaarVarPositive4D.staticFloor_pos
