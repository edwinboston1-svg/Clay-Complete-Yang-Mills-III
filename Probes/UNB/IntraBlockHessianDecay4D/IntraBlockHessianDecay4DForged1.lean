/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D

/-!
# Control `Forged1` for `Aperanton.IntraBlockHessianDecay4D`

The probe's `K6` with one bent piece: the half-box identity for the logarithm of the small-field
integral against `linkHaar4D` is supplied with the factor `1 / 3` in front of the logarithm of
the determinant, where `concrete_nonTree_smallField_and_peierls_swapDefect_le` asks for `1 / 2`.
Lean must refuse the argument `hZ_h_bad` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.IntraBlockHessianDecay4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.PerturbativeUVDriftCone4D (lieDimOf)
open Aperanton.IntraBlockHessianDecay4D

theorem forged1_swap_defect_bound_with_a_third_of_the_log_det
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ)
    {L_c : ℕ} (hLc : 3 ≤ L_c) {a β m : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) (hm : 0 ≤ m)
    {short_h short_f long_h long_f C_rem κ : ℝ}
    (hlift : 2 * short_h = short_f)
    (hlong_h : |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)))
    (hlong_f : |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)))
    (hZ_h_bad :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
        coarseBoltzmannSmallField G
          (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
          L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxHalf4D L_c))) =
        -(lieDimOf G L : ℝ) * (1 / 3 : ℝ) *
          Real.log (β • nonTreeHessMat (boxHalf4D L_c) a + m • 1).det +
          short_h + long_h)
    (hZ_f :
      haveI : NeZero L_c := ⟨by omega⟩
      haveI : NeZero (2 * L_c) := ⟨by omega⟩
      Real.log (∫ V : Link4D (boxFull4D L_c) → G,
        coarseBoltzmannSmallField G
          (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
          L.carrier.wilsonPlaq L.repDim δ (a * β) β V ∂(linkHaar4D G (boxFull4D L_c))) =
        -(lieDimOf G L : ℝ) * (1 / 2 : ℝ) *
          Real.log (β • nonTreeHessMat (boxFull4D L_c) a + m • 1).det +
          short_f + long_f) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      (8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          784 * (lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
              (1 - nonTreeContractionFactor a) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β)) := by
  obtain ⟨C, hC, hb⟩ := concrete_nonTree_smallField_and_peierls_swapDefect_le G L hδ
  exact ⟨C, hC, fun hhalf ↦ hb hLc ha hβ hm hhalf hlift hlong_h hlong_f hZ_h_bad hZ_f⟩

end Aperanton.IntraBlockHessianDecay4DForged1
