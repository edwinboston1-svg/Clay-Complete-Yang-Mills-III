/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFourLocalInteractionTermsOfTheWilsonCubeAgainstItsExterior4D
import Aperanton.BallConditionalJensenAndAllOrderMoments4D
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D

/-!
# The nonlinear Wilson interaction at the exterior of a ball

The test identity at all sixteen corners determines the conditional
expectation at every boundary configuration. Use the exact ball
integrals and the same Wilson law in the centering. Estimate the
error through the annulus average and through the full squared
conditional mean at the weight R^8.
-/

namespace Aperanton.TheConditionalWilsonCubeAndTheNonlinearResponseOnEveryOuterAnnulus4D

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
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {M : ℕ} [NeZero M]
local notation "Λ" => Site4D (cube4 M)
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "I₄" => (Fin 4 → Bool)
local notation "P" => plaqCubeCellField χ 0
local notation "C" => ballCondExpect G χ
local notation "μ" => (cube4 M)

theorem projection (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) {n R : ℕ}
    (hn : n + 2 ≤ R) (W : Ω) :
    C t M R 0 P W = C t M R 0 (cubeReading n t) W := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (P : Ω → ℝ) := continuous_plaqCubeCellField hc _
  have hg := cubeReading_cont (M := M) n t
  let f := C t M R 0 P
  let g := C t M R 0 (cubeReading n t)
  let d (U : Ω) := f U - g U
  have ha : Continuous f := (continuous_ballCondExpect G hc t M R 0 hf).2
  have hb : Continuous g := (continuous_ballCondExpect G hc t M R 0 hg).2
  have hd : Continuous d := ha.sub hb
  have hh : ExteriorTo R d := by
    intro U V hv
    exact congrArg₂ (· - ·) (ballCondExpect_congr_exterior G χ t 0 P hv)
      (ballCondExpect_congr_exterior G χ t 0 (cubeReading n t) hv)
  have he := exterior_cube hM ht hd hh hn
  rw [ymExpect4D_mul_ballCondExpect_eq G hc t 0 hd hf hh,
    ymExpect4D_mul_ballCondExpect_eq G hc t 0 hd hg hh] at he
  have hz : E t μ (fun U ↦ d U * d U) = 0 := by
    have h1 : Continuous (fun U ↦ d U * f U) := hd.mul ha
    have h2 : Continuous (fun U ↦ d U * g U) := hd.mul hb
    have hx (U : Ω) : d U * d U = d U * f U - d U * g U := mul_sub _ _ _
    simp_rw [hx]
    rw [ymExpect4D_sub G hc t μ h1 h2]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (eq_zero_of_ymExpect4D_sq_eq_zero G hc t μ hd hz W)

def centered (t : ℝ) (R : ℕ) (f : Ω → ℝ) (U : Ω) := C t M R 0 f U - E t μ f

def overShells (t : ℝ) (R : ℕ) (f : Ω → ℝ) :=
  annulusCondCentred G χ t M R (fun _ ↦ f) 0

theorem centered_cont {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) (R : ℕ) :
    Continuous (centered t R f) :=
  (continuous_ballCondExpect G (continuous_charPlaq G su2FundRep) t M R 0 hf).2.sub
    continuous_const

theorem shell_center (t : ℝ) (R : ℕ) : shell M t R = centered t R P :=
  funext (shell_eq t R)

theorem shell_exterior (t : ℝ) (R : ℕ) : ExteriorTo R (shell M t R) := by
  rw [shell_center]
  intro U V he
  exact congrArg (· - E t μ P) (ballCondExpect_congr_exterior G χ t 0 P he)

theorem centered_zero {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) (R : ℕ) :
    E t μ (centered t R f) = 0 := by
  have hc := continuous_charPlaq G su2FundRep
  have hh := (continuous_ballCondExpect G hc t M R 0 hf).2
  change E t μ (fun U ↦ C t M R 0 f U - E t μ f) = 0
  rw [ymExpect4D_sub G hc t μ hh continuous_const,ymExpect4D_ballCondExpect_eq G hc t 0 hf,
    ymExpect4D_const G hc,sub_self]

theorem centered_sub {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) (R : ℕ) (U : Ω) :
    centered t R (fun W ↦ f W - g W) U = centered t R f U - centered t R g U := by
  have hc := continuous_charPlaq G su2FundRep
  simp only [centered,ballCondExpect_sub G hc t 0 hf hg,ymExpect4D_sub G hc t μ hf hg]
  ring

theorem centered_const (t : ℝ) (R : ℕ) (a : ℝ) (U : Ω) :
    centered t R (fun _ ↦ a) U = 0 := by
  have hc := continuous_charPlaq G su2FundRep
  have hh := ballCondExpect_affine G hc t (r := R) 0
    (h := fun _ ↦ 0) continuous_const a 0 U
  simp only [zero_mul,add_zero] at hh
  rw [centered,hh,ymExpect4D_const G hc,sub_self]

theorem shell_eq_response (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) {n R : ℕ}
    (hn : n + 2 ≤ R) (U : Ω) :
    shell M t R U + centered t R (cubeHigh n t) U = -centered t R (cubeTail n t) U := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (P : Ω → ℝ) := continuous_plaqCubeCellField hc _
  have hv := cubeReading_cont (M := M) n t
  have hg := cubeHigh_cont (M := M) n t
  have he := cubeTail_cont (M := M) n t
  have hp : E t μ P = E t μ (cubeReading n t) := by
    rw [← ymExpect4D_ballCondExpect_eq G hc t (r := R) 0 hf,
      ← ymExpect4D_ballCondExpect_eq G hc t (r := R) 0 hv,
      show C t M R 0 P = C t M R 0 (cubeReading n t) from funext (projection hM ht hn)]
  have ha : shell M t R U = centered t R (cubeReading n t) U := by
    rw [shell_center,centered,centered,projection hM ht hn,hp]
  let a := 1 - 3/4 * (2*t)⁻¹
  have hb : Continuous (fun W : Ω ↦ a - cubeHigh n t W) := continuous_const.sub hg
  rw [ha,show (cubeReading n t : Ω → ℝ) = (fun W ↦ a - cubeHigh n t W - cubeTail n t W)
    from funext (reading_form n t),centered_sub hb he,
    centered_sub (f := fun _ ↦ a) continuous_const hg,centered_const]
  ring

theorem annulus_eq_response (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) {n R : ℕ}
    (hn : n + 2 ≤ R) (U : Ω) :
    annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 U +
      overShells t R (cubeHigh n t) U = -overShells t R (cubeTail n t) U := by
  have hh (i : Fin R) : centered t (R+i.val) P U + centered t (R+i.val) (cubeHigh n t) U =
      -centered t (R+i.val) (cubeTail n t) U := by
    rw [← shell_center]
    exact shell_eq_response hM ht (by omega) U
  simp only [overShells,annulusCondCentred,fieldMean,← mul_add,← sum_add_distrib,
    ← mul_neg,← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun i _ ↦ hh i)

theorem centered_abs {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) (R : ℕ) :
    E t μ (fun U ↦ |centered t R f U|) ≤ 2 * E t μ (fun U ↦ |f U|) := by
  have hc := continuous_charPlaq G su2FundRep
  have hb := (continuous_ballCondExpect G hc t M R 0 hf.abs).2
  have he : Continuous (fun U ↦ C t M R 0 (fun W ↦ |f W|) U + |E t μ f|) :=
    hb.add continuous_const
  have ha (U : Ω) : |centered t R f U| ≤ C t M R 0 (fun W ↦ |f W|) U + |E t μ f| :=
    (abs_sub _ _).trans (add_le_add (abs_ballCondExpect_le_ballCondExpect_abs G hc t 0 hf U)
      le_rfl)
  refine (ymExpect4D_mono G hc t μ (centered_cont hf t R).abs he ha).trans ?_
  rw [ymExpect4D_add G hc t μ hb continuous_const,ymExpect4D_const G hc,
    ymExpect4D_ballCondExpect_eq G hc t 0 hf.abs,two_mul]
  exact add_le_add le_rfl (dominate t hf hf.abs (fun _ ↦ le_rfl))

theorem annulus_abs {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) {R : ℕ} (hr : 1 ≤ R) :
    E t μ (fun U ↦ |overShells t R f U|) ≤ 2 * E t μ (fun U ↦ |f U|) := by
  have he := ymExpect4D_abs_pow_annulusCondCentred_le G (continuous_charPlaq G su2FundRep)
    t hr (ψ := fun _ ↦ f) 0 hf 1
  simp only [pow_one] at he
  exact he.trans (centered_abs hf t R)

theorem annulus_price (hM : 2 ≤ M) {j B : ℕ} (hk : radius j ≤ M)
    (hv : M ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ}
    (hr : depth j t + depth j t + 2 ≤ R) :
    E t μ (fun U ↦ |annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 U +
      overShells t R (cubeHigh (depth j t + depth j t) t) U|) ≤ 11/2 * traceError B j := by
  simp_rw [annulus_eq_response hM (by linarith) hr,abs_neg]
  have hu := tail_estimate hM hk hv ht
  refine (annulus_abs (cubeTail_cont _ _) t (by omega : 1 ≤ R)).trans ?_
  linarith only [hu]

theorem project_pair {H f : Ω → ℝ} (hc : Continuous H) (hf : Continuous f)
    {t : ℝ} {R : ℕ} (hh : ExteriorTo R H) (h0 : E t μ H = 0) :
    E t μ (fun U ↦ H U * centered t R f U) = E t μ (fun U ↦ H U * f U) := by
  have hχ := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U ↦ H U * C t M R 0 f U) :=
    hc.mul (continuous_ballCondExpect G hχ t M R 0 hf).2
  have hb : Continuous (fun U ↦ E t μ f * H U) := continuous_const.mul hc
  have he (U : Ω) : H U * centered t R f U =
      H U * C t M R 0 f U - E t μ f * H U := by rw [centered]; ring
  simp_rw [he]
  rw [ymExpect4D_sub G hχ t μ ha hb,← ymExpect4D_mul_ballCondExpect_eq G hχ t 0 hc hf hh,
    ymExpect4D_const_mul,h0,mul_zero,sub_zero]

theorem shell_pair (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) {n R : ℕ} (hn : n + 2 ≤ R) :
    raw t (Set.univ : Set Ω) R +
      E t μ (fun U ↦ shell M t R U * cubeHigh n t U) =
      -E t μ (fun U ↦ shell M t R U * cubeTail n t U) := by
  have hc := continuous_charPlaq G su2FundRep
  have hd := shell_continuous M t R
  have hx := shell_exterior (M := M) t R
  have hz : E t μ (shell M t R) = 0 := by
    rw [shell_center]
    exact centered_zero (continuous_plaqCubeCellField hc 0) t R
  have ha : Continuous (fun U ↦ shell M t R U ^ 2) := hd.pow 2
  have hb : Continuous (fun U ↦ shell M t R U * centered t R (cubeHigh n t) U) :=
    hd.mul (centered_cont (cubeHigh_cont _ _) t R)
  have he (U : Ω) :
      shell M t R U ^ 2 + shell M t R U * centered t R (cubeHigh n t) U =
        (-1:ℝ) * (shell M t R U * centered t R (cubeTail n t) U) := by
    rw [sq,← mul_add,shell_eq_response hM ht hn,mul_neg,neg_one_mul]
  have hh := congrArg (E t μ) (funext he)
  rw [ymExpect4D_add G hc t μ ha hb,ymExpect4D_const_mul,raw_full,
    project_pair hd (cubeHigh_cont _ _) hx hz,project_pair hd (cubeTail_cont _ _) hx hz,
    neg_one_mul] at hh
  exact hh

theorem shell_price (hM : 2 ≤ M) {j B : ℕ} (hk : radius j ≤ M)
    (hv : M ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ}
    (hr : depth j t + depth j t + 2 ≤ R) :
    |raw t (Set.univ : Set Ω) R +
      E t μ (fun U ↦ shell M t R U * cubeHigh (depth j t + depth j t) t U)| ≤
        11/2 * traceError B j := by
  let n := depth j t + depth j t
  rw [shell_pair hM (by linarith) hr,abs_neg]
  have ha : Continuous (fun U ↦ shell M t R U * cubeTail n t U) :=
    (shell_continuous M t R).mul (cubeTail_cont _ _)
  have hb : Continuous (fun U : Ω ↦ 2 * |cubeTail n t U|) :=
    continuous_const.mul (cubeTail_cont _ _).abs
  refine (dominate t ha hb (fun U ↦ ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (shell_bound t R U) (abs_nonneg _)
  rw [ymExpect4D_const_mul]
  unfold n
  linarith only [tail_estimate hM hk hv ht]

theorem powers_absorbed {j R : ℕ} (hr : R ≤ 4 ^ j) :
    (R : ℝ)^8 * (11/2 * traceError (2 ^ j) j) ≤ 11 * Real.exp (j * (-3:ℝ)) := by
  let c := (2:ℝ)^j
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hp : (R : ℝ) ≤ c^2 := by
    unfold c
    rw [← pow_mul,mul_comm j,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast hr
  have he : c ≤ Real.exp j := by
    have hu : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu j
  have hx : traceError (2 ^ j) j ≤ 2 * c^8 * Real.exp (j * (-27:ℝ)) := by
    unfold traceError
    push_cast
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    change c^4 * (1 + c^4) ≤ _
    have hh := one_le_pow₀ (n := 4) hc
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ c^4)]
  calc
    _ ≤ (c^2)^8 * (11/2 * (2 * c^8 * Real.exp (j * (-27:ℝ)))) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp 8)
        (mul_le_mul_of_nonneg_left hx (by norm_num)) (by unfold traceError; positivity)
        (by positivity)
    _ = 11 * (c^24 * Real.exp (j * (-27:ℝ))) := by ring
    _ ≤ 11 * ((Real.exp j)^24 * Real.exp (j * (-27:ℝ))) := by
      gcongr
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; ring_nf

theorem outer_square (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M) (hv : M ≤ 4 ^ j)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ}
    (hr : depth j t + depth j t + 2 ≤ R) (hu : R ≤ 4 ^ j) :
    (R:ℝ)^8 * |raw t (Set.univ : Set Ω) R +
      E t μ (fun U ↦ shell M t R U * cubeHigh (depth j t + depth j t) t U)| ≤
        11 * Real.exp (j * (-3:ℝ)) := by
  have hl : M ≤ 2 ^ j * 2 ^ j := by rw [← mul_pow]; exact hv
  exact (mul_le_mul_of_nonneg_left (shell_price hM hk hl ht hr)
    (by positivity : 0 ≤ (R:ℝ)^8)).trans (powers_absorbed hu)

theorem outer_annulus (hM : 2 ≤ M) {j : ℕ} (hk : radius j ≤ M) (hv : M ≤ 4 ^ j)
    {t : ℝ} (ht : 1 / 2 ≤ t) {R : ℕ}
    (hr : depth j t + depth j t + 2 ≤ R) (hu : R ≤ 4 ^ j) :
    (R:ℝ)^8 * E t μ (fun U ↦ |annulusCondCentred G χ t M R (plaqCubeCellField χ) 0 U +
      overShells t R (cubeHigh (depth j t + depth j t) t) U|) ≤
        11 * Real.exp (j * (-3:ℝ)) := by
  have hl : M ≤ 2 ^ j * 2 ^ j := by rw [← mul_pow]; exact hv
  exact (mul_le_mul_of_nonneg_left (annulus_price hM hk hl ht hr)
    (by positivity : 0 ≤ (R:ℝ)^8)).trans (powers_absorbed hu)

end
end Aperanton.TheConditionalWilsonCubeAndTheNonlinearResponseOnEveryOuterAnnulus4D
