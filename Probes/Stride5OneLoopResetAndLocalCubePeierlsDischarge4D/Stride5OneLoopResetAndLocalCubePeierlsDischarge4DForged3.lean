/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false

-- Forged3 (Dobrushin contraction hypothesis bend on side-after `(UNB)` row `SLRP1b.1`, unbent copy
-- `unbent_forged3` in `Probe.lean`): bends `18 * 2 * β_hi + 90 * 2 * C_rect ≤ 1 / 4` to `≤ 1` on
-- `SUNGroup 2`, breaching Dobrushin uniqueness (`≤ 1 / 2`). Fails in row application (`mvars = 0`).
namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged3

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CarrierSmallBallRate4D Aperanton.UnboundedCold
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem forged3_sideAfter_unb_dobrushin_breach
    {β_hi C_rect C_sym C_0 ε₀ K_anim : ℝ}
    (hβ_hi : 0 ≤ β_hi) (hCr : 0 ≤ C_rect) (hCsym : 0 ≤ C_sym) (hC0 : 0 ≤ C_0)
    (hε₀ : 0 < ε₀) (hK : 1 ≤ K_anim)
    (halpha : 18 * ((2 : ℕ) : ℝ) * β_hi + 90 * ((2 : ℕ) : ℝ) * C_rect ≤ 1)
    (hstep : ∀ (B : ℝ), 0 < B → ∃ (L_half : ℕ) (_ : NeZero L_half),
      IsAdmissibleGradedKPHalfSide (C_0 + 1) (cskpCombRho C_0 (ε₀ / 48)) L_half ∧
      ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (r_sym : (PatchLinkIdx 2 → SUNGroup 2) → ℝ)
        (w_peierls : ∀ k : ℕ, (PatchLinkIdx k → SUNGroup 2) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ 2 ≤ K_max ∧
        |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        Continuous r_sym ∧ (∀ P, |r_sym P| ≤ C_sym / β ^ 2) ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w_peierls k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P,
          |w_peierls k P| ≤ C_0 * K_anim ^ k *
            (carrierRateConst 2 * β ^ (2 * 2 * 16) * Real.exp (-(β * ε₀))) ^ ((k + 23) / 24)) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → SUNGroup 2,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 2)
              (sunFaithfulGaugeCarrier 2 le_rfl).rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D 2 L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)
                β_eff V_h +
              c_rect * symanzikRectAction4D
                (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep) V_h +
              localPatchAction4D (N := boxHalf4D (2 * L_half)) r_sym V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → SUNGroup 2,
          |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 2)
              (sunFaithfulGaugeCarrier 2 le_rfl).rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D 2 L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep)
                β_eff V_f +
              c_rect * symanzikRectAction4D
                (charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).rep) V_f +
              localPatchAction4D (N := boxFull4D (2 * L_half)) r_sym V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)),
                  w_peierls k (patchAt4D k V_f x))| ≤ η_f)) :
    UnboundedCold (swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq) :=
  ((unboundedCold_of_smallFieldCubeCumulant_sideAfter (sunFaithfulGaugeCarrier 2 le_rfl)).1
    (β_hi := β_hi) (C_rect := C_rect) (C_sym := C_sym) (C_0 := C_0) (ε₀ := ε₀)
    (K_anim := K_anim) hβ_hi hCr hCsym hC0 hε₀ hK halpha hstep).2.2.1

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged3
