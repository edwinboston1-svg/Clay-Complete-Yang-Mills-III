import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

set_option autoImplicit false

namespace Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DForged5

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

-- Forged 5 (written 2026-12-02): THE SHELL STEP of the one open hypothesis of `HTEC4` is bent
-- and handed to the module's own row, which ends at the two bounds of `hoffB`. The row asks
-- the conditional step at every shell `r` with `R ≤ r`; here it is asked only from `2 * R` on
-- (the first shell is left free). Every other clause is as the row asks it. The unbent copy
-- is `unbent_forged5_6` of the second positive text.
theorem forged_hoffB_from_a_shell_step_that_skips_the_first_shell :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d),
        F.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ r : ℕ, 2 * R ≤ r → r < torusSixteenthCutoff M₁ K m →
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
                ballCondExpect SU2Group F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W)) ∧
            (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
              ymExpect4D SU2Group F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ Real.exp (t * ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
                  (twoLoopTorusSide M₁ K m / 2) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U +
                  V (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) U)) ≤ 2)) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D SU2Group F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred SU2Group F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (1 ≤ halfTorusHoffBConst M_mgf C_ann₀ δ_uv ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, h⟩ :=
    spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp su2IsCompactConnectedSimpleLieGroup
  exact ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band {M₁} _ {K} hK_top {β_sc} hβ_top
    hriccati_bent ↦
    h F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hK_top hβ_top hriccati_bent⟩

end Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DForged5
