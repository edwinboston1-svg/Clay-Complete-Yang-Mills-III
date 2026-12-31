/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

/-!
# Forged Control 2 (Weaken Reciprocal-Series Divergence on `CGBA3b`) for
# `Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D`

Countermodel (paired with unbent copy & compiled `ψ k = 2^k` countermodel in
`probe_unbent_forged2_and_geom_countermodel`): weakens
`hψ_div : Tendsto (fun n ↦ ∑ k ∈ range n, 1 / ψ k) atTop atTop` to
`hψ_nonneg_forged : ∀ n : ℕ, 0 ≤ ∑ k ∈ range n, 1 / ψ k` in
`unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold` on `SUNGroup 3`.
Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged2

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DefectCurvatureSeamCovariance4D
open Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D

theorem forged_weaken_reciprocal_divergence_in_cutSeam_unb
    {C_seam : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧
        ∀ β ∈ Set.Icc (1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ))) B,
          C_seam β ≤ c_B)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k : ℕ, 0 < ψ k) (hψ_mono : Monotone ψ)
    (hψ_nonneg_forged : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, 1 / ψ k)
    (hseam_band : ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ β : ℝ,
      1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)) ≤ β →
      lastColdOf (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup N ≤ β →
      swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N ≤ 1 / 75 →
      |∫ τ in (0 : ℝ)..1,
        (gibbsCov (probHaar (SUNGroup 3))
            (cutOpenedBoltzmann4D (N := boxHalf4D N) N
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β τ)
            (sitePlaqSum su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (midSiteHalf N))
            (cutSeamAction N su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β) -
          gibbsCov (probHaar (SUNGroup 3))
            (cutOpenedBoltzmann4D (N := boxFull4D N) N
              su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β τ)
            (sitePlaqSum su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (midSiteFull N))
            (cutSeamAction N su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β))| ≤
        (C_seam β * ψ (Nat.log 2 N)) / (β * (N : ℝ) ^ 4)) :
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  unconditional_dobrushin_and_cutSeam_duhamel_band_unboundedCold
    (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup hC_bdd hψ_pos hψ_mono hψ_nonneg_forged
    hseam_band

end Aperanton.CombGaugeBandSlopeAndAsymmetricWindingUNB4D.Forged2
