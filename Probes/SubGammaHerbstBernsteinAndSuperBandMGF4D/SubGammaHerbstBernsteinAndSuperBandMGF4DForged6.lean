import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

set_option autoImplicit false

namespace Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DForged6

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ExteriorBandChessboardCutoff4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ReverseMartingaleShellMGF4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

-- Forged 6 (written 2026-12-02): THE SHELL HYPOTHESIS of `SGHB4b` is bent and handed to the
-- module's own row. The row asks the conditional bound of every shell `k < R + n_cut`; here
-- it is asked only for the shells `k < R` (the shells from `R` on are left free). Every other
-- clause is as the row asks it. The unbent copy is `unbent_forged4_5_6` of the second positive
-- text.
theorem forged_mgf_from_shell_bounds_on_the_inner_shells_alone {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d)
    {ε_sf η₀ C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hε : 0 < ε_sf) (hη : 0 < η₀) (hC₀ : 0 < C_ann₀) (hM5 : 5 ≤ M_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) {β : ℝ},
      β_star ≤ β →
      swapDefect4D SU2Group F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ {R n_cut : ℕ}, 1 ≤ R →
      4 * (2 * R + n_cut + 1) ≤ twoLoopTorusSide M₁ K m →
      ∀ (c_sh θ_sh : ℕ → ℝ),
      (∀ k < R + n_cut, 0 ≤ c_sh k) →
      (∀ k < R + n_cut,
        θ_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ≤ 1 / 2) →
      (∑ k ∈ Finset.range (R + n_cut),
          2 * c_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ^ 2 ≤
        Real.log (5 / 4)) →
      (∀ k < R, ∀ (w : ℝ),
        |w| = (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k →
        ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group,
          superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
            ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
              (fun U ↦ Real.exp (w *
                (ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                  ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
            superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
              Real.exp (c_sh k * w ^ 2 / (1 - θ_sh k * |w|))) →
      ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ 2 / 2 *
        Real.exp (2 * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
        ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ (ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m)
            (R + (R + n_cut)) 0 (plaqCubeCellField F.wilsonPlaq 0) U -
              ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F.wilsonPlaq 0)) ^ 2) ≤ 3 / 5 →
      ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  obtain ⟨β_star, hβ1, h⟩ := coldPair_mgf_above_beta_star_of_subgamma (G := SU2Group) (d := d) F
    (ε_sf := ε_sf) (η₀ := η₀) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) ε₀ hε hη hC₀ hM5
  exact ⟨β_star, hβ1, fun M₁ _ K m {β} hβ_ge hcold {R n_cut} hR1 hM_big c_sh θ_sh
    hc_nn hθ_half hsum_sh hcond_bent hvar_out ↦
    h M₁ K m hβ_ge hcold hR1 hM_big c_sh θ_sh hc_nn hθ_half hsum_sh hcond_bent hvar_out⟩

end Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DForged6
