/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

set_option autoImplicit false

-- Forged1 (open `hper` Duhamel interval bend in `CSKP1a`, unbent copy `unbent_forged1` in
-- `Probe.lean`): restricts `t ∈ Set.Icc (0 : ℝ) 1` to `Icc 0 (1 / 2)` on `SUNGroup 2`,
-- leaving `(1 / 2, 1]` uncontrolled. Fails in row application (`mvars = 0`).
namespace Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged1

open Set Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D

theorem forged1_duhamel_half_interval_only
    {L_c : ℕ} [NeZero L_c]
    {β c_rect c₀ ε_per B_wh B_wf : ℝ} (hβ : 0 ≤ β)
    {K_half : (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full)
    (hKh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → SUNGroup 2),
      K_half (shiftConfig v V) = K_half V)
    (hKf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → SUNGroup 2),
      K_full (shiftConfig v V) = K_full V)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → SUNGroup 2) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → SUNGroup 2) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_half V =
      (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_full V =
      (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → SUNGroup 2),
      r_h (x + v) (shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → SUNGroup 2),
      r_f (x + v) (shiftConfig v V) = r_f x V)
    (hper : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |tiltedExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β
          (symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_half) t (r_h 0) -
        tiltedExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β
          (symanzikPolymerTilt (charPlaq (SUNGroup 2) (sunFundRep 2)) c_rect K_full) t (r_f 0)| ≤
        ε_per)
    (hwh_bd : ∀ V, |R_wind_h V| ≤ B_wh)
    (hwf_bd : ∀ V, |R_wind_f V| ≤ B_wf) :
    |dressedSwapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β c_rect L_c
        K_half K_full -
      swapDefect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β L_c| ≤
      16 * (L_c : ℝ) ^ 4 * ε_per + 2 * B_wh + B_wf :=
  cskp_duhamel_singleCube_translation_cancel (SUNGroup 2) (L_c := L_c)
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
    (β := β) (c_rect := c_rect) (c₀ := c₀) (ε_per := ε_per) (B_wh := B_wh) (B_wf := B_wf)
    hβ hKh hKf hKh_inv hKf_inv
    r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hrh_cov hrf_cov hper hwh_bd hwf_bd

end Aperanton.CoarseSymanzikKPMatchAndSelfResettingUNB4D.Forged1
