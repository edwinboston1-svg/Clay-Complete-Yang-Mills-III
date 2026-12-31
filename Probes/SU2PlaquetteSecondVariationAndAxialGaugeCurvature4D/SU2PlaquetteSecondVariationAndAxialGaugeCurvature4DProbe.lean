/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-!
# Positive probe for `Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D`

The exported theorem families restated and applied in one statement (`SPQV1` the second
variation at `t = 0`, `SPQV2` the chordal bound and the gauge invariance, `SPQV3` the lower
bound under an axial tree and the rational thresholds, `SPQV4` the normalization of the Haar
measure of the links), and one known answer: the character of the embedded identity is `2`.
The first statement is the probe written beside the module on 2026-11-25, with the import by
the library name and the namespace of its third `open` line corrected.
-/

set_option autoImplicit false

namespace Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DProbe

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.Peristrophe
open Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4D

/-- Positive probe exercising `SPQV1` (`plaqDeficitFirstDeriv_hasDerivAt_zero`),
`SPQV2` (`qad3_sub_self_norm_le_two_chord` & `plaqDeficitCurve_gauge_invariant`),
`SPQV3` (`onePlaq_axialTree_secondDeriv_lower` & `spqv_rational_sqrt_thresholds_and_cshm_weld`),
and `SPQV4` (`flatPlaq_vs_antipodalPlaq_secondDeriv_control`). -/
theorem probe_spqv_all_four
    (U g : Fin 4 → Quat4) (hU : ∀ l : Fin 4, qnormSq4 (U l) = 1)
    (hg : ∀ k : Fin 4, qnormSq4 (g k) = 1) (ξ : Fin 4 → Fin 3 → ℝ)
    (hplaq : 1 - (plaqBaseHolonomy U).a0 ≤ (1 : ℝ) / 800000000)
    (hax0 : qchord4 (U 0) ≤ 3 * Real.sqrt (2 * ((1 : ℝ) / 800000000)))
    (hax3 : qchord4 (U 3) ≤ 3 * Real.sqrt (2 * ((1 : ℝ) / 800000000)))
    (β_std : ℝ) (hβ : 14000000000 ≤ β_std) :
    HasDerivAt (plaqDeficitFirstDeriv U ξ)
      ((plaqBaseHolonomy U).a0 * qnormSq3 (plaqCovCurl U ξ) +
        2 * qdot3 (qvec3 (plaqBaseHolonomy U)) (plaqCrossSum (plaqTransportedZ U ξ))) 0 ∧
    Real.sqrt (qnormSq3 (fun a ↦ qad3 (U 0) (ξ 1) a - ξ 1 a)) ≤
      2 * qchord4 (U 0) * Real.sqrt (qnormSq3 (ξ 1)) ∧
    plaqDeficitCurve (plaqGaugeTransformU g U) (plaqGaugeTransformXi g ξ) 1 =
      plaqDeficitCurve U ξ 1 ∧
    ((1 - (1 : ℝ) / 800000000) * qnormSq3 (plaqFlatCurl ξ) -
      44 * Real.sqrt (2 * ((1 : ℝ) / 800000000)) * ∑ l : Fin 4, qnormSq3 (ξ l) ≤
      (plaqBaseHolonomy U).a0 * qnormSq3 (plaqCovCurl U ξ) +
        2 * qdot3 (qvec3 (plaqBaseHolonomy U)) (plaqCrossSum (plaqTransportedZ U ξ))) ∧
    (spqvDeltaTotal ((1 : ℝ) / 800000000) < 1 / 36 ∧
      (1 : ℝ) / 18 < (1 - (1 : ℝ) / 800000000) * (1 / 9) -
        spqvDeltaTotal ((1 : ℝ) / 800000000) ∧
      96 * (16 * Real.exp (-(3 / 4) * β_std * ((1 : ℝ) / 800000000))) <
        1 / (80 * Real.exp 1)) ∧
    linkHaar4D SU2Group (cube4 2) Set.univ = 1 := by
  have hd2 := plaqDeficitFirstDeriv_hasDerivAt_zero U hU ξ
  have hrod := qad3_sub_self_norm_le_two_chord (U 0) (hU 0) (ξ 1)
  have hginv := plaqDeficitCurve_gauge_invariant U g hU hg ξ 1
  have hlow := onePlaq_axialTree_secondDeriv_lower U hU ξ ((1 : ℝ) / 800000000)
    (by norm_num) (by norm_num) hplaq hax0 hax3
  obtain ⟨_, hlt36, hgt18, htail⟩ := spqv_rational_sqrt_thresholds β_std hβ
  have hctrl := flatPlaq_vs_antipodalPlaq_secondDeriv_control
  exact ⟨hd2, hrod, hginv, hlow, ⟨hlt36, hgt18, htail⟩, hctrl.1⟩

/-- Known answer: the real character of the embedded unit quaternion `1` is `2`. -/
theorem probe_char_of_one :
    (su2FundRep.char (quat4ToSU2 qone4 (by unfold qnormSq4 qone4; norm_num))).re = 2 := by
  rw [quat4ToSU2_char_re]
  simp [qone4]

end Aperanton.SU2PlaquetteSecondVariationAndAxialGaugeCurvature4DProbe
