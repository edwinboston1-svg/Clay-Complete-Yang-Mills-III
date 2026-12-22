/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D
import Aperanton.MicroscopicSourceOfTheSecondWilsonStiffness4D

/-!
# The moving microscopic score and the stiffness at any retained scale

Apply the final kernel to the entire preceding iterated weight. The
source enters before all the integrations. Its score is the ratio of
two pushforwards, one with the source inserted, at the current field.
The contact contribution is present in the Hessian derivative but
drops out of its second spatial moment.
-/
namespace Aperanton.MicroscopicStiffnessAtArbitraryWilsonDepth4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
open Aperanton.DialDerivativeOfTheHessianFormIsAThirdCumulantAtEveryRung4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

variable (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (a : ℕ → ℝ) (r : ℕ)

def running (s : G → ℝ) (S φ : Cfg(scaleBox4D r M) → ℝ) (t : ℝ) :=
  iterStapledWeight G s a M r (fun U ↦ Real.exp (S U + t * φ U))

def runningScore (s : G → ℝ) (S φ : Cfg(scaleBox4D r M) → ℝ) (t : ℝ) (V : Cfg M) :=
  iterStapledWeight G s a M r (fun U ↦ Real.exp (S U + t * φ U) * φ U) V /
    running M a r s S φ t V

theorem running_cont (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (t : ℝ) : Continuous (running M a r s S φ t) :=
  continuous_iterStapledWeight G hs a M r ((hS.add (continuous_const.mul hφ)).rexp)

theorem running_pos (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (t : ℝ) (V : Cfg M) :
    0 < running M a r s S φ t V :=
  iterStapledWeight_pos G hs a M r ((hS.add (continuous_const.mul hφ)).rexp)
    (fun _ ↦ Real.exp_pos _) V

theorem runningScore_cont (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (t : ℝ) :
    Continuous (runningScore M a r s S φ t) :=
  (continuous_iterStapledWeight G hs a M r
    (((hS.add (continuous_const.mul hφ)).rexp).mul hφ)).div
    (running_cont M a r hs hS hφ t) (fun V ↦ (running_pos M a r hs hS hφ t V).ne')

theorem running_mul_score (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (t : ℝ) (V : Cfg M) :
    running M a r s S φ t V * runningScore M a r s S φ t V =
      iterStapledWeight G s a M r (fun U ↦ Real.exp (S U + t * φ U) * φ U) V :=
  mul_div_cancel₀ _ (running_pos M a r hs hS hφ t V).ne'

theorem running_test (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) {H : Cfg M → ℝ} (hH : Continuous H) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ V, running M a r s S φ u V * H V ∂linkHaar4D G M)
      (∫ V, running M a r s S φ t V * runningScore M a r s S φ t V * H V
        ∂linkHaar4D G M) t := by
  have hW (u : ℝ) : Continuous (fun U ↦ Real.exp (S U + u * φ U)) :=
    (hS.add (continuous_const.mul hφ)).rexp
  have hd := hasDerivAt_integral_exp_tilt_mul G hS hφ (back_cont M hs a hH r) t
  simp_rw [running_mul_score M a r hs hS hφ t]
  rw [transpose_ladder M hs a hH r (W := fun U ↦ Real.exp (S U + t * φ U) * φ U)
    ((hW t).mul hφ)]
  unfold running
  simp_rw [transpose_ladder M hs a hH r (hW _)]
  simpa only [mul_assoc, mul_comm (φ _) (backTest M s a H r _)] using hd

theorem running_fibre (hs : Continuous s) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) {K F : Cfg M → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) (hF : Continuous F) (t : ℝ) :
    let κ := fun u V ↦ running M a r s S φ u V * K V
    let E := softFibreMean G s 0 (κ t)
    HasDerivAt (fun u ↦ softFibreMean G s 0 (κ u) F)
      (E (fun V ↦ F V * runningScore M a r s S φ t V) -
        E F * E (runningScore M a r s S φ t)) t := by
  intro κ E
  let I := fun u (H : Cfg M → ℝ) ↦ ∫ V, κ u V * H V ∂linkHaar4D G M
  let Z := fun u ↦ ∫ V, κ u V ∂linkHaar4D G M
  have hz : 0 < Z t :=
    ColdTiltTransferBetweenTwoWeightPairs4D.integral_pos_linkHaar G
      ((running_cont M a r hs hS hφ t).mul hK)
        fun V ↦ mul_pos (running_pos M a r hs hS hφ t V) (hp V)
  have hd : HasDerivAt Z (I t (runningScore M a r s S φ t)) t := by
    have h := running_test M a r hs hS hφ hK t
    simpa only [Z,I,κ,mul_right_comm _ (runningScore M a r s S φ t _) (K _)] using h
  have hn : HasDerivAt (fun u ↦ I u F) (I t (fun V ↦ F V * runningScore M a r s S φ t V)) t := by
    have h := running_test M a r hs hS hφ (H := fun V ↦ K V * F V) (hK.mul hF) t
    simp only [I,κ,mul_assoc] at h ⊢
    simpa only [mul_comm (runningScore M a r s S φ t _) (K _ * F _),mul_assoc] using h
  have hm (u) (H : Cfg M → ℝ) : softFibreMean G s 0 (κ u) H = I u H / Z u := by
    unfold softFibreMean ymExpect4D
    simp only [wilsonPartition4D_beta_zero, div_one, wilsonBoltzmann4D_beta_zero, one_mul]
    rfl
  unfold E
  simp_rw [hm]
  convert hn.div hd hz.ne' using 1
  field_simp

def movingResponse (s : G → ℝ) (b : ℝ) (S φ : Cfg(scaleBox4D r M) → ℝ) (t : ℝ)
    (R : OneParamRegular G s) (X Y : Link4D L → ℝ) : ℝ :=
  dialCumulantForm G s 0
    (fun V : Cfg M ↦ running M a r s S φ t V *
      stapledBlockKer G (Nc := L) s b V (fun _ ↦ 1)) (runningScore M a r s S φ t)
    (forceSum R.s₁ b X) (forceSum R.s₁ b Y)
    (forceSum R.s₂ b (fun ℓ ↦ X ℓ * Y ℓ))

theorem moving_hessian (hs : Continuous s) (b : ℝ) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (R : OneParamRegular G s)
    (X Y : Link4D L → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ hessFormW G b 0 M (running M a r s S φ u) R X Y)
      (movingResponse M a r s b S φ t R X Y) t := by
  let K := fun V : Cfg M ↦ stapledBlockKer G (Nc := L) s b V (fun _ ↦ 1)
  have hK : Continuous K := continuous_stapledBlockKer_left G hs b _
  have hp (V) : 0 < K V := stapledBlockKer_pos G hs b V _
  have hd := fun {F : Cfg M → ℝ} (hf : Continuous F) ↦
    running_fibre M a r hs hS hφ hK hp hf t
  have hX := continuous_forceSum (Nf := M) R.cont_s₁ b X
  have hY := continuous_forceSum (Nf := M) R.cont_s₁ b Y
  have hXY := continuous_forceSum (Nf := M) R.cont_s₂ b (fun ℓ ↦ X ℓ * Y ℓ)
  have h := ((hd (hX.mul hY)).sub ((hd hX).mul (hd hY))).neg.sub (hd hXY)
  simp only [sub_add_eq_sub_sub] at h
  exact h

def movingCoeff (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (b : ℝ)
    (S φ : Cfg(scaleBox4D r M) → ℝ) (R : OneParamRegular G s) (μ ν : Fin 4) (t : ℝ) :=
  stiffnessCoeff (N := L) (hessKernelW G b 0 M (running M a r s S φ t) R) μ ν

def twoForces (b : ℝ) (S φ : Cfg(scaleBox4D r M) → ℝ) (t : ℝ)
    (R : OneParamRegular G s) (e e' : Link4D L) :=
  dialCumulantForm G s 0
    (fun V : Cfg M ↦ running M a r s S φ t V *
      stapledBlockKer G (Nc := L) s b V (fun _ ↦ 1)) (runningScore M a r s S φ t)
    (forceSum R.s₁ b (linkDelta e)) (forceSum R.s₁ b (linkDelta e')) (fun _ ↦ 0)

/-- The diagonal term has zero second moment, at every amplitude and depth. -/
theorem moving_stiffness (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (hs : Continuous s) (b : ℝ) {S φ : Cfg(scaleBox4D r M) → ℝ}
    (hS : Continuous S) (hφ : Continuous φ) (R : OneParamRegular G s) (μ ν : Fin 4) (t : ℝ) :
    HasDerivAt (movingCoeff M a r L b S φ R μ ν)
      (stiffnessCoeff (N := L) (twoForces M a r b S φ t R) μ ν) t := by
  have he (z : Site4D L) :
      movingResponse M a r s b S φ t R (linkDelta ((0 : Site4D L), μ)) (linkDelta (z, μ)) *
        centredCoord (z ν) ^ 2 =
      twoForces M a r b S φ t R ((0 : Site4D L), μ) (z, μ) * centredCoord (z ν) ^ 2 := by
    by_cases hz : z = 0
    · subst z
      simp [centredCoord]
    · have h0 : forceSum (Nf := M) R.s₂ b (fun ℓ ↦
          linkDelta ((0 : Site4D L), μ) ℓ * linkDelta (z, μ) ℓ) = fun _ ↦ 0 := by
        funext V
        rw [forceSum_mul_linkDelta]
        simp [linkDelta, hz]
      unfold movingResponse twoForces
      rw [h0]
  unfold movingCoeff stiffnessCoeff dirKernel hessKernelW
  simp_rw [← he]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun z _ ↦
    (moving_hessian M a r hs b hS hφ R
      (linkDelta ((0 : Site4D L), μ)) (linkDelta (z, μ)) t).mul_const _).const_mul _

end
end Aperanton.MicroscopicStiffnessAtArbitraryWilsonDepth4D
