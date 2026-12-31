/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D

/-!
# Forged control 4: `CWMT4` with `8 ≤ M_mgf` instead of `12 ≤ M_mgf`

`spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only` asks `12 ≤ M_mgf` (dominating both
the `9AA` coupling ceiling `12` and `4 * M_ir + M_bad = 4 * 2 + 1 = 9`). Countermodel at
`M_mgf = 8`: the two signed Riccati MGF branches (`≤ 4 + 4 = 8`) plus the complement tail `≤ 1`
total `9 > 8 = M_mgf` (and `9AA` itself requires `12 ≤ M_mgf`).
-/
set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4DForged4

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

theorem forged4_cwmt4_ceiling_below_twelve
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_cl : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM_bad : 8 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀) (hδ_band : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_ev : ∀ᶠ m : ℕ in atTop, m ≤ K m)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hdecay : ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl)
    (hriccati : ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * (spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only L).choose *
          (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
        (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
        (∀ U, V R U = 0) ∧
        (∀ U, V (2 ^ dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m) * R) U ≤ 1 / 4) ∧
        (∀ r : ℕ, R ≤ r → r < mesoConfCutoff 18 18 M₁ m →
          ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
          ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
            ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
              (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m) r (2 * r) 0
                (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
              Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                V (2 * r) W))) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have h := (spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only L).choose_spec.2
    F hplaq (ℓ_conf := ℓ_conf) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) (δ_uv := δ_uv) (ε₀ := ε₀)
    (δ_band := δ_band) (C_cl := C_cl) hℓ hC₀
  exact (h hM_bad huv_pos huv_le1 hε₀ hδ_band (M₁ := M₁) (K := K) hK_ev
    (β_sc := β_sc) hβ_top hdecay hriccati).1

end

end Aperanton.ColdWindowMacroscopicTailElimination4DForged4
