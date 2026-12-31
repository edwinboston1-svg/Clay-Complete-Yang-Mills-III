/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

set_option autoImplicit false

-- Forged2 (open small-field matching remainder bend in curried side-after `(UNB)` row `CSKP1b.1`,
-- unbent copy `unbent_forged2` in `Probe.lean`): bends `2 * η_h + η_f ≤ 7 / 480` to `≤ 1` on
-- `SUNGroup 3`. Fails directly in row application (`mvars = 0`).
namespace Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged2

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.UnboundedCold
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

theorem forged2_sideAfter_unb_excess_match_error
    {β_hi C_rect C_sym C_kp c_KP : ℝ}
    (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect) (hCsym : 0 ≤ C_sym) (hCkp : 0 ≤ C_kp)
    (hc_KP : 0 < c_KP)
    (halpha_wc : 18 * ((3 : ℕ) : ℝ) * β_hi + 90 * ((3 : ℕ) : ℝ) * C_rect ≤ 1 / 4)
    (hstep : ∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_kp + 1) (cskpCombRho C_kp c_KP) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → SUNGroup 3) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 3) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_kp * Real.exp (-(c_KP * β * (k : ℝ)))) ∧
        2 * η_h + η_f ≤ 1 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 3,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3)
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D 3 L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → SUNGroup 3,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3)
              (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D 3 L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq (SUNGroup 3)
                (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)) :
    UnboundedCold
      (swapDefect4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl)).wilsonPlaq) :=
  ((klineCoarseSymanzikKPMatch_sideAfter_of_localCubeVarianceAndPeierls
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ_of_le le_rfl))).1
    (β_hi := β_hi) (C_rect := C_rect) (C_sym := C_sym) (C_kp := C_kp) (c_KP := c_KP)
    hβ_hi hCr hCsym hCkp hc_KP halpha_wc hstep).2.1

end Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged2
