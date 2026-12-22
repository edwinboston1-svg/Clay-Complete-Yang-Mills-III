/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SourceThroughTwoWilsonBlocks4D
import Aperanton.SwapDefectSlope4D

/-!
# The signed Wilson free energy through both integrations

Transport the numerator of every microscopic insertion by the same
two kernels as its denominator. Keep both extensive masses until taking
the signed log difference. Sources on the two boxes can be independent.
-/
namespace Aperanton.SignedSourcesOfTwoWilsonBlocks4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

def pushTwo (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (s : G → ℝ)
    (a b : ℝ) (W : Cfg N → ℝ) : Cfg L → ℝ :=
  stepStapledWeight G s b (stepStapledWeight G (Nc := M) s a W)

def posterior (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (s : G → ℝ)
    (β a b : ℝ) (φ : Cfg N → ℝ) (t : ℝ) (F : Cfg N → ℝ) (Z : Cfg L) : ℝ :=
  pushTwo M s a b (fun U ↦ fine s β φ t U * F U) Z / second M s β a b φ t Z

section Boxes
variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

theorem integral_pushTwo (hs : Continuous s) (a b : ℝ) {W : Cfg N → ℝ} (hW : Continuous W) :
    (∫ Z, pushTwo M s a b W Z ∂linkHaar4D G L) = ∫ U, W U ∂linkHaar4D G N := by
  unfold pushTwo
  rw [integral_stepStapledWeight G hs b (continuous_stepStapledWeight G hs a hW),
    integral_stepStapledWeight G hs a hW]

theorem second_mul_posterior (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) (F : Cfg N → ℝ) (Z : Cfg L) :
    second M s β a b φ t Z * posterior M s β a b φ t F Z =
      pushTwo M s a b (fun U ↦ fine s β φ t U * F U) Z :=
  mul_div_cancel₀ _ (second_pos M hs β a b hφ t Z).ne'

theorem log_response (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) (Z : Cfg L) :
    HasDerivAt (fun u ↦ Real.log (second M s β a b φ u Z))
      (posterior M s β a b φ t φ Z) t := by
  have h := log_second_derivative M hs β a b hφ t Z
  simp_rw [middle_mul_score hs β a hφ t] at h
  exact h

def twiceMean (s : G → ℝ) (β a b : ℝ) (φ : Cfg N → ℝ) (t : ℝ) (F : Cfg N → ℝ) : ℝ :=
  (∫ Z, second M s β a b φ t Z * posterior M s β a b φ t F Z ∂linkHaar4D G L) /
    ∫ Z, second M s β a b φ t Z ∂linkHaar4D G L

def logMass (s : G → ℝ) (β a b : ℝ) (φ : Cfg N → ℝ) (t : ℝ) : ℝ :=
  Real.log (∫ Z, second M s β a b φ t Z ∂linkHaar4D G L)

theorem twiceMean_eq (hs : Continuous s) (β a b : ℝ) {φ F : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) (hF : Continuous F) :
    twiceMean M L s β a b φ t F =
      expMean G (fun U ↦ wilsonAction4D s β U + t * φ U) F := by
  unfold twiceMean
  simp_rw [second_mul_posterior M L hs β a b hφ t F]
  rw [integral_pushTwo M L hs a b (W := fun U ↦ fine s β φ t U * F U)
    ((fine_cont hs β hφ t).mul hF)]
  exact congrArg (fun x ↦ (∫ U, fine s β φ t U * F U ∂linkHaar4D G N) / x)
    (integral_pushTwo M L hs a b (fine_cont hs β hφ t))

theorem logMass_eq (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    logMass M L s β a b φ t =
      Real.log (expZ G (fun U ↦ wilsonAction4D s β U + t * φ U)) :=
  congrArg Real.log (integral_pushTwo M L hs a b (fine_cont hs β hφ t))

theorem mass_response (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun u ↦ logMass M L s β a b φ u) (twiceMean M L s β a b φ t φ) t := by
  simp_rw [logMass_eq M L hs β a b hφ, twiceMean_eq M L hs β a b hφ t hφ]
  exact hasDerivAt_log_expZ_tilt G (continuous_wilsonAction4D_tilt G hs β) hφ t

def twiceVar (s : G → ℝ) (β a b : ℝ) (φ : Cfg N → ℝ) (t : ℝ) : ℝ :=
  twiceMean M L s β a b φ t (fun U ↦ φ U * φ U) -
    twiceMean M L s β a b φ t φ * twiceMean M L s β a b φ t φ

theorem score_response (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun u ↦ twiceMean M L s β a b φ u φ) (twiceVar M L s β a b φ t) t := by
  unfold twiceVar
  simp_rw [twiceMean_eq M L hs β a b hφ t (F := fun U ↦ φ U * φ U) (hφ.mul hφ),
    twiceMean_eq M L hs β a b hφ _ hφ]
  exact hasDerivAt_expMean_tilt G (continuous_wilsonAction4D_tilt G hs β) hφ hφ t

theorem logMass_shift (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ}
    (hφ : Continuous φ) (t c : ℝ) :
    logMass M L s β a b (fun U ↦ φ U + c) t = logMass M L s β a b φ t + t * c := by
  rw [logMass_eq M L hs β a b (φ := fun U ↦ φ U + c) (hφ.add continuous_const),
    logMass_eq M L hs β a b hφ]
  have hz : 0 < expZ G (fun U ↦ wilsonAction4D s β U + t * φ U) :=
    expZ_pos G ((continuous_wilsonAction4D_tilt G hs β).add (continuous_const.mul hφ))
  rw [← Real.log_exp (t * c), ← Real.log_mul hz.ne' (Real.exp_pos _).ne']
  unfold expZ
  rw [← integral_mul_const]
  simp only [mul_add, ← add_assoc, Real.exp_add]

end Boxes

variable (l : ℕ) [NeZero l]

def signedMass (s : G → ℝ) (β a b : ℝ)
    (H : Cfg(boxHalf4D (4 * l)) → ℝ) (F : Cfg(boxFull4D (4 * l)) → ℝ) (t : ℝ) : ℝ :=
  2 * logMass (boxHalf4D (2 * l)) (boxHalf4D l) s β a b H t -
    logMass (boxFull4D (2 * l)) (boxFull4D l) s β a b F t

theorem signed_zero {H : Cfg(boxHalf4D (4 * l)) → ℝ} {F : Cfg(boxFull4D (4 * l)) → ℝ}
    (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    signedMass l s β a b H F 0 = swapDefect4D G s β (4 * l) := by
  rw [signedMass, logMass_eq _ _ hs β a b hH, logMass_eq _ _ hs β a b hF,
    swapDefect4D, dite_eq_left (NeZero.pos (4 * l)), max_eq_left hβ]
  simp only [zero_mul, add_zero]
  rfl

theorem signed_plaquette (hs : Continuous s) (β a b t : ℝ) (ht : 0 ≤ β + t) :
    signedMass l s β a b (Klitys.plaqSum s) (Klitys.plaqSum s) t =
      swapDefect4D G s (β + t) (4 * l) := by
  rw [signedMass, logMass_eq _ _ hs β a b (Klitys.continuous_plaqSum hs),
    logMass_eq _ _ hs β a b (Klitys.continuous_plaqSum hs),
    swapDefect4D, dite_eq_left (NeZero.pos (4 * l)), max_eq_left ht]
  simp only [expZ, wilsonPartition4D, wilsonBoltzmann4D, wilsonAction4D, Klitys.plaqSum, add_mul]

theorem signed_response {H : Cfg(boxHalf4D (4 * l)) → ℝ} {F : Cfg(boxFull4D (4 * l)) → ℝ}
    (hs : Continuous s) (β a b : ℝ) (hH : Continuous H)
    (hF : Continuous F) (t : ℝ) :
    HasDerivAt (signedMass l s β a b H F)
      (2 * twiceMean (boxHalf4D (2 * l)) (boxHalf4D l) s β a b H t H -
        twiceMean (boxFull4D (2 * l)) (boxFull4D l) s β a b F t F) t :=
  ((mass_response _ _ hs β a b hH t).const_mul 2).sub (mass_response _ _ hs β a b hF t)

theorem signed_curvature {H : Cfg(boxHalf4D (4 * l)) → ℝ} {F : Cfg(boxFull4D (4 * l)) → ℝ}
    (hs : Continuous s) (β a b : ℝ) (hH : Continuous H)
    (hF : Continuous F) (t : ℝ) :
    HasDerivAt (deriv (signedMass l s β a b H F))
      (2 * twiceVar (boxHalf4D (2 * l)) (boxHalf4D l) s β a b H t -
        twiceVar (boxFull4D (2 * l)) (boxFull4D l) s β a b F t) t := by
  rw [show deriv (signedMass l s β a b H F) = _ from
    funext fun u ↦ (signed_response l hs β a b hH hF u).deriv]
  exact ((score_response _ _ hs β a b hH t).const_mul 2).sub (score_response _ _ hs β a b hF t)

/-- Constants in the bulk ratio 1 to 2 cancel at every source, before any estimate. -/
theorem signed_shift {H : Cfg(boxHalf4D (4 * l)) → ℝ} {F : Cfg(boxFull4D (4 * l)) → ℝ}
    (hs : Continuous s) (β a b : ℝ) (hH : Continuous H)
    (hF : Continuous F) (t c : ℝ) :
    signedMass l s β a b (fun U ↦ H U + c) (fun U ↦ F U + 2 * c) t =
      signedMass l s β a b H F t := by
  unfold signedMass
  rw [logMass_shift _ _ hs β a b hH, logMass_shift _ _ hs β a b hF]
  ring

end
end Aperanton.SignedSourcesOfTwoWilsonBlocks4D
