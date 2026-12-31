/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-!
# Control 4 of `KlineBlockStepToGradedKPDressedEntrance4D`

Weakens the small-field saddle budget `2 * η_sf_h + η_sf_f ≤ 11 / 720` to `≤ 1 / 40` in
`klineGradedKP_singleStep_fortyEight_cold` (exceeding `OSBC5f`'s `1 / 45` contraction bar).
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

theorem forged4
    {K_s L_half : ℕ} [NeZero L_half] (hK2 : 2 ≤ K_s) (hL : 128 * K_s ^ 2 ≤ 2 * L_half)
    {β θ : ℝ} (hβ1 : 1 ≤ β) (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β)
    (a c_bulk β_eff c_rect : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (halpha : gradedKPDobrushinAlpha (3 : ℝ) β_eff c_rect A ρ ≤ 1 / 2)
    (htail_cap : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * β ^ (3 * 3 * 16)) *
        Real.exp (-(θ * ε)) ≤ 1 / 2881)
    (w : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ)
    (hw_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w k))
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w k P| ≤ A * ρ ^ k)
    (q_h : (Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3) →
      (Link4D (boxHalf4D (3 * (2 * L_half))) → SUNGroup 3) → ℝ)
    (hqh_cont : ∀ V, Continuous (q_h V))
    (hqh_pos : ∀ V, ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3)
      (N := boxHalf4D (3 * (2 * L_half))) ε, 0 < q_h V U)
    (q_f : (Link4D (boxFull4D (2 * L_half)) → SUNGroup 3) →
      (Link4D (boxFull4D (3 * (2 * L_half))) → SUNGroup 3) → ℝ)
    (hqf_cont : ∀ V, Continuous (q_f V))
    (hqf_pos : ∀ V, ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3)
      (N := boxFull4D (3 * (2 * L_half))) ε, 0 < q_f V U)
    {η_sf_h η_sf_f : ℝ} (hη_bad : 2 * η_sf_h + η_sf_f ≤ 1 / 40)
    (hrem_h : ∀ (V : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3),
      ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3)
        (N := boxHalf4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq (SUNGroup 3) (sunFundRep 3)) β U *
          klineGlobalBlockKer4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) a U V) /
          klineDressedSaddleRef4D (SUNGroup 3) (sunFundRep 3)
            (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
            c_bulk β_eff c_rect ε K_s w q_h V U)| ≤ η_sf_h)
    (hrem_f : ∀ (V : Link4D (boxFull4D (2 * L_half)) → SUNGroup 3),
      ∀ U ∈ klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3)
        (N := boxFull4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq (SUNGroup 3) (sunFundRep 3)) β U *
          klineGlobalBlockKer4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) a U V) /
          klineDressedSaddleRef4D (SUNGroup 3) (sunFundRep 3)
            (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
            c_bulk β_eff c_rect ε K_s w q_f V U)| ≤ η_sf_f) :
    swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β
      (96 * L_half) ≤ 1 / 80 :=
  (klineGradedKP_singleStep_fortyEight_cold (sunFaithfulGaugeCarrier 3 (by decide))
    hK2 hL hβ1 hθ0 hθβ a c_bulk β_eff c_rect hε hA hρ0 hρ1 halpha htail_cap
    w hw_cont hw_bd q_h hqh_cont hqh_pos q_f hqf_cont hqf_pos hη_bad hrem_h hrem_f).2

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4DForged4
