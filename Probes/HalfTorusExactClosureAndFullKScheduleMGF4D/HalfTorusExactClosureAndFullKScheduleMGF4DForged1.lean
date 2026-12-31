/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 1: Terminal `ymExpect4D` MGF Hypothesis `≤ 2` Bent to `≤ 3` in `HTEC4`

Countermodel: at `M_mgf = 12` and `2 * exp (128 / 255) ≈ 3.304`, replacing `≤ 2` on the terminal
`ymExpect4D` increment MGF with `≤ 3` allows `2 * exp (128 / 255) * 3 + 1 ≈ 10.91` on one sign and
breaks the `4 * 2 + 1 = 9 ≤ 12` budget used in `HTEC4`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM12 : 12 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀) (hδ_band : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hriccati_bad : ∀ A_G : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
        (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
        (∀ U, V R U = 0) ∧
        (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
          ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
          ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
            ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
              (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m) r (2 * r) 0
                (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
              Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                V (2 * r) W)) ∧
        (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
              (twoLoopTorusSide M₁ K m / 2) 0
              (plaqCubeCellField F.wilsonPlaq 0) U +
              V (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) U)) ≤ 3)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  let ⟨A_G, _, hmain⟩ := spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp L
  (hmain F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hK_top hβ_top (hriccati_bad A_G)).1
