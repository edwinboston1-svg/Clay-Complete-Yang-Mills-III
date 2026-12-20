/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonStapleRadialResponse4D
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

/-!
# The angular compensation in the Wilson block

Allow the sharpness to change on any signed collection of coarse
links. The angular mean cancels the entire radial score when the
coarse field is integrated. With a coarse observable the surviving
derivative is a connected correlation.
-/
namespace Aperanton.AngularCompensationInTheWilsonBlock4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.SU2StapledNormalizer4D
open Aperanton.SU2CentredStapleCoercivity4D Aperanton.WilsonStapleRadialResponse4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.Peristrophe

set_option autoImplicit false
noncomputable section

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
  (U : Link4D Nf → SU2Group) (a : ℝ) (q : Link4D Nc → ℝ)

def energy (V : Link4D Nc → SU2Group) := ∑ ℓ, q ℓ * angular U ℓ (V ℓ)

def logDensity (V : Link4D Nc → SU2Group) := Real.log (stapledBlockKer SU2Group chi a U V)

def density (t : ℝ) (V : Link4D Nc → SU2Group) :=
  ∏ ℓ, stapledLinkKer SU2Group chi (a - t * q ℓ) U ℓ (V ℓ)

def cost (t : ℝ) :=
  ∑ ℓ, (peak (a * pathRadius U ℓ) - peak ((a - t * q ℓ) * pathRadius U ℓ))

private lemma hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep

omit [∀ μ, NeZero (Nc μ)] in
private lemma cont_act (b : ℝ) (ℓ : Link4D Nc) :
    Continuous fun v : SU2Group ↦ stapledLinkAct chi b U ℓ v := by
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))

private lemma cont_energy : Continuous (energy U q) := by
  unfold energy angular stapledPathDeficit
  exact continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul ((continuous_const.sub
    (continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
      hs.comp (continuous_const.mul (continuous_apply ℓ))))).sub continuous_const)

private lemma cont_log : Continuous (logDensity (Nc := Nc) U a) := by
  apply Continuous.log _ (fun V ↦ (stapledBlockKer_pos SU2Group hs a U V).ne')
  unfold stapledBlockKer
  exact continuous_finsetProd _ fun ℓ _ ↦
    ((Real.continuous_exp.comp
      (cont_act U a ℓ)).div_const _).comp (continuous_apply ℓ)

theorem density_normalized (t : ℝ) :
    ∫ V, density U a q t V ∂(linkHaar4D SU2Group Nc) = 1 := by
  unfold density linkHaar4D
  rw [integral_fintype_pi_prod (probHaar SU2Group)
    (fun (ℓ : Link4D Nc) (v : SU2Group) ↦ stapledLinkKer SU2Group chi (a - t * q ℓ) U ℓ v)
    (fun ℓ ↦ (Real.continuous_exp.comp
      (cont_act U _ ℓ)).div_const _)]
  exact Finset.prod_eq_one fun ℓ _ ↦ integral_stapledLinkKer SU2Group hs _ U ℓ

theorem tilt_identity (t : ℝ) (V : Link4D Nc → SU2Group) :
    Real.exp (logDensity U a V + t * energy U q V) =
      Real.exp (cost U a q t) * density U a q t V := by
  unfold logDensity energy density cost
  rw [Real.exp_add, Real.exp_log (stapledBlockKer_pos SU2Group hs _ _ _),
    Finset.mul_sum, Real.exp_sum, Real.exp_sum, stapledBlockKer,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hp (b : ℝ) := stapledLinkKer_pos SU2Group hs b U ℓ (V ℓ)
  apply Real.log_injOn_pos (mul_pos (hp a) (Real.exp_pos _)) (mul_pos (Real.exp_pos _) (hp _))
  rw [Real.log_mul (hp _).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp, Real.log_exp,
    log_exact, log_exact]
  ring

theorem angular_log_mgf (t : ℝ) :
    Real.log (expZ SU2Group (fun V ↦ logDensity U a V + t * energy U q V)) =
      cost U a q t := by
  unfold expZ
  simp_rw [tilt_identity]
  rw [integral_const_mul, density_normalized, mul_one, Real.log_exp]

theorem mean_eq (F : (Link4D Nc → SU2Group) → ℝ) (t : ℝ) :
    expMean SU2Group (fun V ↦ logDensity U a V + t * energy U q V) F =
      ∫ V, density U a q t V * F V ∂(linkHaar4D SU2Group Nc) := by
  unfold expMean expZ
  simp_rw [tilt_identity, mul_assoc]
  rw [integral_const_mul, integral_const_mul, density_normalized, mul_one,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- The derivative of the normalized block against a coarse test is
precisely its covariance with the signed angular energy. -/
theorem angular_covariance {F : (Link4D Nc → SU2Group) → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ V, density U a q u V * F V ∂(linkHaar4D SU2Group Nc))
      ((∫ V, density U a q t V * (F V * energy U q V) ∂(linkHaar4D SU2Group Nc)) -
        (∫ V, density U a q t V * F V ∂(linkHaar4D SU2Group Nc)) *
          ∫ V, density U a q t V * energy U q V ∂(linkHaar4D SU2Group Nc)) t := by
  have h := hasDerivAt_expMean_tilt SU2Group (cont_log U a) (cont_energy U q) hF t
  unfold expCov at h
  simp_rw [mean_eq] at h
  exact h

/-- The exact compensating mean on every selected bond. -/
theorem angular_compensation (ℓ : Link4D Nc) :
    a * (∫ V, stapledBlockKer SU2Group chi a U V * angular U ℓ (V ℓ)
        ∂(linkHaar4D SU2Group Nc)) =
      3 / 2 - residual (a * pathRadius U ℓ) := by
  classical
  let w := fun k : Link4D Nc ↦ if k = ℓ then (1 : ℝ) else 0
  let r := pathRadius U ℓ
  have he (V : Link4D Nc → SU2Group) : energy U w V = angular U ℓ (V ℓ) := by
    simp [energy, w]
  have hc (t : ℝ) : cost U a w t = peak (a * r) - peak ((a - t) * r) := by
    unfold cost
    rw [Finset.sum_eq_single ℓ]
    · simp [w,r]
    · intro k _ hk
      simp [w,hk]
    · simp
  have h := hasDerivAt_log_expZ_tilt SU2Group (cont_log U a) (cont_energy U w) 0
  simp_rw [angular_log_mgf, hc, mean_eq, he] at h
  have hh := (((peak_deriv ((a - 0) * r)).comp (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).const_sub a).mul_const r))).const_sub (peak (a * r))
  have hh' : HasDerivAt (fun t : ℝ ↦ peak (a * r) - peak ((a - t) * r))
      ((2 - 2 * su2CharRatio1 (2 * (a * r))) * r) 0 := by
    simpa [Function.comp_def] using hh
  have hi := h.unique hh'
  simp only [density, zero_mul, sub_zero] at hi
  unfold stapledBlockKer WilsonStapleRadialResponse4D.residual
  rw [hi]
  unfold r
  ring

/-- Second-order accuracy for the conditional angular mean averaged
against the full Wilson measure. The radial term enters with a minus sign. -/
theorem wilson_angular_mean [∀ μ, NeZero (Nf μ)] (hN : ∀ μ, Nf μ = 2 * Nc μ)
    (hL : ∀ μ, 2 ≤ Nc μ) (ℓ : Link4D Nc) {β : ℝ} (hβ : 0 < β) (ha : 2 ≤ a) :
    ymExpect4D SU2Group chi β Nf (fun X ↦
      |a * (∫ V, stapledBlockKer SU2Group chi a X V * angular X ℓ (V ℓ)
        ∂(linkHaar4D SU2Group Nc)) - (3 / 2 - 3 / (16 * a))|) ≤
        2 / a ^ 2 + 9437184 / β ^ 2 := by
  simp_rw [angular_compensation, sub_sub_sub_cancel_left, abs_sub_comm (3 / (16 * a))]
  exact mean_residual_bound hN hL ℓ hβ ha

/-- The response of a genuine coarse Wilson insertion to changing
the sharpness of a single bond, with all other sharpnesses fixed. -/
theorem wilson_insertion (ℓ : Link4D Nc) (b : ℝ) :
    let w := fun k : Link4D Nc ↦ if k = ℓ then (1 : ℝ) else 0
    let F := wilsonBoltzmann4D chi b (N := Nc)
    let K := stapledBlockKer SU2Group chi a U (Nc := Nc)
    HasDerivAt (fun t ↦ ∫ V, density U a w t V * F V ∂(linkHaar4D SU2Group Nc))
      ((∫ V, K V * (F V * angular U ℓ (V ℓ)) ∂(linkHaar4D SU2Group Nc)) -
        (∫ V, K V * F V ∂(linkHaar4D SU2Group Nc)) *
          ∫ V, K V * angular U ℓ (V ℓ) ∂(linkHaar4D SU2Group Nc)) 0 := by
  intro w F K
  have he (V : Link4D Nc → SU2Group) : energy U w V = angular U ℓ (V ℓ) := by
    simp [energy, w]
  have hk : density U a w 0 = K := by
    funext V
    simp [K, density, stapledBlockKer]
  simpa only [he, hk] using angular_covariance U a w
    (continuous_wilsonBoltzmann4D SU2Group hs b) 0

end
end Aperanton.AngularCompensationInTheWilsonBlock4D
