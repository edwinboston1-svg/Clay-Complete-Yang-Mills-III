/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

/-!
# Forged Control 4: Ceiling `5 ≤ M_mgf` Bent to `0 ≤ M_mgf` in `coldPair_mgf_above_beta_star`

Countermodel: at `M_mgf = 0`, `ε₀ = 1`, and large `β ≥ β_star` on `SU(2)`, `spanningCutSetGoodEvent`
is open and nonempty (`1 ∈ G_span`), so the Wilson expectation of `indicator G_span (exp(...))` is
strictly positive (`> 0 = M_mgf`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ExteriorBandChessboardCutoff4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ReverseMartingaleShellMGF4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

example {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    {ε_sf η₀ C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hε : 0 < ε_sf) (hη : 0 < η₀) (hC₀ : 0 < C_ann₀) (hM_bad : 0 ≤ M_mgf) :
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
      (∀ k < R + n_cut, ∀ (w : ℝ),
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
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  coldPair_mgf_above_beta_star_of_subgamma (G := SU2Group) (d := d) F
    (ε_sf := ε_sf) (η₀ := η₀) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) ε₀ hε hη hC₀ hM_bad
