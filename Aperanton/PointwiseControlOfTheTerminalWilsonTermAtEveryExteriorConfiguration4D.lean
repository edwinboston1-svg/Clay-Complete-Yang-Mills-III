/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
import Aperanton.TheConditionalWilsonCubeAndTheNonlinearResponseOnEveryOuterAnnulus4D

/-!
# Pointwise control of the terminal response of the Wilson cube

Take the positive part of the excess of a conditional mean as an exterior
test. The weighted local heat inequality then controls every configuration.
The cost uses the number of sites in the heat region. It remains valid
on arbitrarily large tori and under exponentiation of the scaled field.
-/

namespace Aperanton.PointwiseControlOfTheTerminalWilsonTermAtEveryExteriorConfiguration4D

open Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe
open Aperanton.LatticeGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep loss)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (Plane as_loss)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face_norm)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (lossAt)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
  (traceError depth)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (moved)
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.ClayCompleteJaffeWittenTarget4D (shiftSite4D_eq_add_single)

open Aperanton.TheFourLocalInteractionTermsOfTheWilsonCubeAgainstItsExterior4D
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_eq shell_bound shell_continuous raw raw_full)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D
  (dominate)
open Aperanton.TheConditionalWilsonCubeAndTheNonlinearResponseOnEveryOuterAnnulus4D
open Aperanton.AdjointHeatDecayWithEveryExteriorWeightOnTheWilsonTorus4D
open Aperanton.UniformAngularSeparationOfWilsonPlaquettesWithFreeLinks4D (Free)
open Aperanton.Psychrotes (linkMul)
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
  (card_siteInfBall_le)
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {M : ℕ} [NeZero M]
local notation "Λ" => Site4D (cube4 M)
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "I₄" => (Fin 4 → Bool)
local notation "C" => ballCondExpect G χ
local notation "μ" => (cube4 M)

theorem weighted_to_fixed {f : Ω → ℝ} (hf : Continuous f) {t a : ℝ} {R : ℕ}
    (h : ∀ H : Ω → ℝ, Continuous H → (∀ U, 0 ≤ H U) → ExteriorTo R H →
      E t μ (fun U ↦ H U * f U) ≤ a * E t μ H) (W : Ω) :
    C t M R 0 f W ≤ a := by
  let g := C t M R 0 f
  let H (U : Ω) := max (g U - a) 0
  have hc := continuous_charPlaq G su2FundRep
  have hg : Continuous g := (continuous_ballCondExpect G hc t M R 0 hf).2
  have hh : Continuous H := (hg.sub continuous_const).max continuous_const
  have he : ExteriorTo R H := by
    intro U V hv
    have hq : g U = g V := ballCondExpect_congr_exterior G χ t 0 f hv
    unfold H
    rw [hq]
  have hn : ∀ U, 0 ≤ H U := fun _ ↦ le_max_right _ _
  have hp := h H hh hn he
  rw [ymExpect4D_mul_ballCondExpect_eq G hc t 0 hh hf he] at hp
  have hz : E t μ (fun U ↦ H U * H U) = 0 := by
    refine le_antisymm ?_ (ymExpect4D_nonneg G hc t μ fun _ ↦ mul_self_nonneg _)
    have hi (U : Ω) : H U * H U = H U * g U - a * H U := by
      unfold H
      by_cases h' : 0 ≤ g U - a
      · rw [max_eq_left h']
        ring
      rw [max_eq_right (le_of_not_ge h')]
      ring
    simp_rw [hi]
    have h1 : Continuous (fun U ↦ H U * g U) := hh.mul hg
    have h2 : Continuous (fun U ↦ a * H U) := continuous_const.mul hh
    rw [ymExpect4D_sub G hc t μ h1 h2,
      ymExpect4D_const_mul,sub_nonpos]
    exact hp
  have hv := eq_zero_of_ymExpect4D_sq_eq_zero G hc t μ hh hz W
  exact sub_nonpos.mp ((le_max_left (g W - a) 0).trans_eq hv)

theorem weight_corner (ε : I₄) {H : Ω → ℝ} {b R : ℕ}
    (hh : ExteriorTo R H) (hb : b + 1 ≤ R) :
    OffLinks rad b (fun U ↦ H (undo ε U)) := by
  intro x hx i g U
  refine hh _ _ fun e he ↦ ?_
  have hq : ¬rad e.1 ≤ R := he
  have hp : pullLink (signElem ε)⁻¹ (cube4Compat M (signElem ε)⁻¹) e ≠ (x,i) := by
    intro h
    have hl := pull_dist ε e
    rw [h] at hl
    change rad e.1 ≤ rad x + 1 at hl
    omega
  let y := pullLink (signElem ε)⁻¹ (cube4Compat M (signElem ε)⁻¹) e
  have ha : linkMul (x,i) g U y = U y := ite_eq_right hp
  unfold undo actConfIso actConf
  erw [ha]
  rfl

def reach (j : ℕ) (t : ℝ) := 1 + 3 * depth j t

def clearance (j : ℕ) (t : ℝ) := reach j t + 2 * radius j + 1

def cost (M : ℕ) [NeZero M] (j : ℕ) (t : ℝ) :=
  toll (region (rad (M := M)) (reach j t)).card j / 12

theorem weighted_tail (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R)
    (H : Ω → ℝ) (hc : Continuous H) (hn : ∀ U, 0 ≤ H U) (hw : ExteriorTo R H) :
    E t μ (fun U ↦ H U * |cubeTail (depth j t + depth j t) t U|) ≤
      cost M j t * E t μ H := by
  let n := depth j t + depth j t
  let f (ε : I₄) (U : Ω) := H U * |localTail ε n t U|
  have he (ε : I₄) (_ : ε ∈ univ) : Continuous (f ε) :=
    hc.mul ((remnant_cont (start ε) n t).comp (turn_cont ε)).abs
  let b := reach j t
  have hh (ε : I₄) : E t μ (f ε) ≤
      toll (region (rad (M := M)) b).card j * E t μ H := by
    have hs : rad (start (M := M) ε) + 3 * depth j t ≤ b :=
      Nat.add_le_add_right (start_close ε) _
    have hv := weighted_remnant (start ε) (fun _ ↦ hM) (fun _ ↦ hk)
      ht (hc.comp (undo_cont ε)) (fun U ↦ hn (undo ε U)) radial hs (weight_corner ε hw hr)
    have hp := pull_mean ε t H (fun U ↦ |remnant (start ε) n t U|)
    refine le_trans (le_of_eq hp) (hv.trans_eq ?_)
    exact congrArg (_ * ·) (mean_undo ε t H)
  have ha : Continuous (fun U ↦ (192:ℝ)⁻¹ * ∑ ε, f ε U) :=
    continuous_const.mul (continuous_finsetSum _ he)
  have hd (U : Ω) : H U * |cubeTail n t U| ≤ (192:ℝ)⁻¹ * ∑ ε, f ε U := by
    rw [cubeTail,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (192:ℝ)⁻¹)]
    unfold f
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hn U)) (by positivity)
  have hχ := continuous_charPlaq G su2FundRep
  refine (ymExpect4D_mono G hχ t μ (hc.mul (cubeTail_cont n t).abs) ha hd).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_sum hχ t univ f he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _ ↦ hh ε)) (by positivity :
    0 ≤ (192:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const,card_univ,show Fintype.card I₄ = 16 by decide,nsmul_eq_mul]
  unfold cost b
  push_cast
  ring

theorem fixed_tail (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (W : Ω) :
    C t M R 0 (fun U ↦ |cubeTail (depth j t + depth j t) t U|) W ≤ cost M j t :=
  weighted_to_fixed (cubeTail_cont _ _).abs (weighted_tail hM hk ht hr) W

theorem fixed_centered (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (W : Ω) :
    |centered t R (cubeTail (depth j t + depth j t) t) W| ≤ 2 * cost M j t := by
  have hc := continuous_charPlaq G su2FundRep
  have hf := cubeTail_cont (M := M) (depth j t + depth j t) t
  have h₁ := (abs_ballCondExpect_le_ballCondExpect_abs G hc t 0 hf W).trans
    (fixed_tail hM hk ht hr W)
  have h₂ := weighted_tail hM hk ht hr (fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
  rw [ymExpect4D_one G hc t μ,mul_one] at h₂
  simp only [one_mul] at h₂
  rw [centered,two_mul]
  exact (abs_sub _ _).trans
    (add_le_add h₁ ((dominate t hf hf.abs (fun _ ↦ le_rfl)).trans h₂))

theorem fits {j R : ℕ} {t : ℝ} (hr : clearance j t ≤ R) :
    depth j t + depth j t + 2 ≤ R := by
  unfold clearance reach at hr
  omega

theorem fixed_shell (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (W : Ω) :
    |shell M t R W + centered t R (cubeHigh (depth j t + depth j t) t) W| ≤
      2 * cost M j t := by
  rw [shell_eq_response hM (by linarith) (fits hr),abs_neg]
  exact fixed_centered hM hk ht hr W

theorem fixed_annulus (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (W : Ω) :
    |annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 W +
      overShells t R (cubeHigh (depth j t + depth j t) t) W| ≤ 2 * cost M j t := by
  have hR : (0:ℝ) < R := by exact_mod_cast (show 0 < R by have := fits hr; omega)
  rw [annulus_eq_response hM (by linarith) (fits hr),abs_neg,overShells,
    annulusCondCentred,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (R:ℝ))]
  let f := cubeTail (M := M) (depth j t + depth j t) t
  change 1 / (R:ℝ) * |∑ i : Fin R, centered t (R + i.val) f W| ≤ _
  have hh (i : Fin R) : |centered t (R + i.val) f W| ≤ 2 * cost M j t :=
    fixed_centered hM hk ht (by omega) W
  refine (mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hh i)) (by positivity :
      (0:ℝ) ≤ 1 / (R:ℝ))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    one_div,inv_mul_cancel₀ hR.ne',one_mul]

theorem local_card {j R : ℕ} {t : ℝ} (hr : clearance j t ≤ R) :
    ((region (rad (M := M)) (reach j t)).card:ℝ) ≤ 81 * (R:ℝ)^4 := by
  have h : (region (rad (M := M)) (reach j t)).card ≤ (2 * reach j t + 1)^4 :=
    card_siteInfBall_le μ (reach j t) 0
  have hq : 2 * reach j t + 1 ≤ 3 * R := by unfold clearance at hr; omega
  have hp := h.trans (Nat.pow_le_pow_left hq 4)
  refine le_trans (b := ((3 * R : ℕ) : ℝ)^4) (by exact_mod_cast hp) ?_
  push_cast
  exact le_of_eq (by ring)

theorem radius_power {j R : ℕ} (hu : R ≤ 4 ^ j) :
    (R:ℝ)^16 ≤ Real.exp (24 * j) := by
  have hp : 2 ≤ Real.exp (3/4) := by
    linarith only [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3/4 by norm_num)]
  have hq : (4:ℝ) ≤ Real.exp (3/2) := by
    rw [show (3:ℝ)/2 = 3/4 + 3/4 by norm_num,Real.exp_add]
    nlinarith only [hp]
  have hr : (R:ℝ) ≤ Real.exp (3/2) ^ j :=
    (show (R:ℝ) ≤ 4^j by exact_mod_cast hu).trans (pow_le_pow_left₀ (by norm_num) hq j)
  refine (pow_le_pow_left₀ (by positivity) hr 16).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem scaled_cost {j R : ℕ} {t : ℝ} (hr : clearance j t ≤ R) (hu : R ≤ 4 ^ j) :
    (R:ℝ)^8 * (2 * cost M j t) ≤ 6765 * Real.exp (-6 * j) := by
  let c := ((region (rad (M := M)) (reach j t)).card:ℝ)
  have hz : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := fits hr; omega)
  have h₁ := one_le_pow₀ (n := 4) hz
  have hc : c ≤ 81 * (R:ℝ)^4 := local_card hr
  have ht : 6 * c + 9 ≤ 495 * (R:ℝ)^4 := by linarith only [h₁,hc]
  have hs : 1 + c ≤ 82 * (R:ℝ)^4 := by linarith only [h₁,hc]
  have hx : 0 ≤ c := Nat.cast_nonneg _
  calc
    _ ≤ (R:ℝ)^8 * (2 * (495 * (R:ℝ)^4 * (82 * (R:ℝ)^4) * Real.exp (-30 * j) / 12)) := by
      unfold cost toll
      gcongr
    _ = 6765 * ((R:ℝ)^16 * Real.exp (-30 * j)) := by ring
    _ ≤ 6765 * (Real.exp (24 * j) * Real.exp (-30 * j)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (radius_power hu)
        (Real.exp_pos _).le) (by norm_num)
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem scaled_annulus (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (hu : R ≤ 4 ^ j)
    (W : Ω) :
    (R:ℝ)^8 * |annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 W +
      overShells t R (cubeHigh (depth j t + depth j t) t) W| ≤
      6765 * Real.exp (-6 * j) :=
  (mul_le_mul_of_nonneg_left (fixed_annulus hM hk ht hr W)
    (by positivity : 0 ≤ (R:ℝ)^8)).trans (scaled_cost hr hu)

theorem exp_transfer {a b u d : ℝ} {R : ℕ} (hr : 1 ≤ R) (hu : 0 ≤ u)
    (hd : (R : ℝ) ^ 8 * |a + b| ≤ d) :
    Real.exp (u * (R:ℝ)^4 * |a|) ≤ Real.exp (u * d) * Real.exp (u * (R:ℝ)^4 * |b|) := by
  have hs : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hl : (R:ℝ)^4 ≤ (R:ℝ)^8 := pow_le_pow_right₀ hs (by decide)
  have hm := (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hd
  have ha : |a| ≤ |a+b| + |b| := by simpa only [add_sub_cancel_right] using abs_sub (a+b) b
  rw [← Real.exp_add,Real.exp_le_exp,mul_assoc,mul_assoc u,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hu
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (R:ℝ)^4)).trans ?_
  rw [mul_add]
  exact add_le_add hm le_rfl

open Aperanton.NestedBallMartingaleMGFAndShellVariance4D (ymExpect4D_indicator_mono)

theorem exponential_moment (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ} (hr : clearance j t ≤ R) (hu : R ≤ 4 ^ j)
    {s : ℝ} (hs : 0 ≤ s) {S : Set Ω} (hS : MeasurableSet S) :
    E t μ (S.indicator fun W ↦ Real.exp (s * (R:ℝ)^4 *
      |annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 W|)) ≤
    Real.exp (s * (6765 * Real.exp (-6 * j))) *
      E t μ (S.indicator fun W ↦ Real.exp (s * (R:ℝ)^4 *
        |overShells t R (cubeHigh (depth j t + depth j t) t) W|)) := by
  have hc := continuous_charPlaq G su2FundRep
  let f := cubeHigh (M := M) (depth j t + depth j t) t
  let a := Real.exp (s * (6765 * Real.exp (-6 * j)))
  let g (W : Ω) := Real.exp (s * (R:ℝ)^4 * |overShells t R f W|)
  have hf : Continuous (annulusCondCentred G χ t M R (plaqCubeCellField χ) 0) :=
    continuous_annulusCondCentred G hc t (continuous_plaqCubeCellField hc) 0
  have hg : Continuous (overShells t R f) := continuous_annulusCondCentred G hc t
    (ψ := fun _ ↦ f) (fun _ ↦ cubeHigh_cont _ _) 0
  have hh : Continuous (fun W ↦ a * g W) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hg.abs))
  have he : S.indicator (fun W ↦ a * g W) = fun W ↦ a * S.indicator g W := by
    funext W
    by_cases h : W ∈ S <;> simp [h]
  refine le_trans (ymExpect4D_indicator_mono G hc t μ hS hS (Set.Subset.refl _)
    (Real.continuous_exp.comp (continuous_const.mul hf.abs)) hh
    (fun W _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun W _ ↦ exp_transfer (by have := fits hr; omega) hs
      (scaled_annulus hM hk ht hr hu W))) ?_
  rw [he,ymExpect4D_const_mul]

end
end Aperanton.PointwiseControlOfTheTerminalWilsonTermAtEveryExteriorConfiguration4D
