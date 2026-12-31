/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleShellGoodEventSubGammaRiccati4D

/-!
# Forged control 4: `SSGR5b₂` with 3D mode variance `C_harm / (β_sc m * r ^ 3)` vs `r ^ 4`

`spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes` asks 4D mode variance
`C_harm / (β_sc m * r ^ 4)` on each active outer-collar shell `r < mesoConfCutoff 18 18 M₁ m`.
Replacing `r ^ 4` by wrong-dimension `r ^ 3` fails along `β_sc m ~ m` at physical radii
`r ~ 2 ^ m`, where `r ^ 4 / (β_sc m * r ^ 3) ~ 2 ^ m / m → +∞`.
-/
set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4DForged4

open Filter Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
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
open Aperanton.SingleShellGoodEventSubGammaRiccati4D

noncomputable section

theorem forged4_ssgr5b_wrong_dimension_mode_variance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf C_ann₀ M_bad_col M_mgf δ_uv ε₀ C_cl C_harm C_rem : ℝ} (M_mode : ℕ)
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hMbad : 0 ≤ M_bad_col)
    (hMmax : max 12 (8 + M_bad_col) ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hCharm : 0 < C_harm) (hCrem : 0 ≤ C_rem)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_ev : ∀ᶠ m : ℕ in atTop, m ≤ K m)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (E_col : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hE_meas : ∀ m r : ℕ, MeasurableSet (E_col m r))
    (hE_col : ∀ m r : ℕ, ∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        thinOuterCollarLinkPred (twoLoopTorusSide M₁ K m) r 0 e → U₁ e = U₂ e) →
      (U₁ ∈ E_col m r ↔ U₂ ∈ E_col m r))
    (hdecay : ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl)
    (htail_col : ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * (spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes L).choose *
          (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m)),
          E_col m (2 ^ j * R))ᶜ.indicator
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
              (plaqCubeCellField F.wilsonPlaq 0) U -
            fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F.wilsonPlaq)|))) ≤ M_bad_col)
    (hmodes_bad : ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ), 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * (spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes L).choose *
          (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ r : ℕ, R ≤ r → r < mesoConfCutoff 18 18 M₁ m →
      ∀ W ∈ E_col m r,
        ∃ (c_ref : ℝ)
          (μ_mode : Fin M_mode → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
          (∀ j : Fin M_mode, Continuous (μ_mode j)) ∧
          (∀ u_in : Subtype (ballLinkPred (twoLoopTorusSide M₁ K m) (2 * r) 0) → G,
            |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
              (plaqCubeCellField F.wilsonPlaq 0)
              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * r) 0 u_in W) - c_ref| ≤
            (∑ j : Fin M_mode,
              (μ_mode j (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * r) 0 u_in W)) ^ 2) +
              C_rem / (β_sc m * (r : ℝ) ^ 4)) ∧
          (∀ α : Fin M_mode → ℝ,
            ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
              (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_harm / (β_sc m * (r : ℝ) ^ 3)) *
              ∑ j : Fin M_mode, (α j) ^ 2))) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have h := (spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes L).choose_spec.2
    F hplaq (ℓ_conf := ℓ_conf) (C_ann₀ := C_ann₀) (M_bad_col := M_bad_col) (M_mgf := M_mgf)
    (δ_uv := δ_uv) (ε₀ := ε₀) (C_cl := C_cl) (C_harm := C_harm) (C_rem := C_rem) M_mode
    hℓ hC₀ hMbad hMmax huv_pos huv_le1 hε₀ hCharm hCrem (M₁ := M₁) (K := K) hK_ev
    (β_sc := β_sc) hβ_top E_col hE_meas hE_col hdecay htail_col
  exact (h hmodes_bad).1

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4DForged4
