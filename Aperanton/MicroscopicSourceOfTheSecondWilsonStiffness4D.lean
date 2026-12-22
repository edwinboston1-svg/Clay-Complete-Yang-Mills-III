/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SourceThroughTwoWilsonBlocks4D
import Aperanton.SwapDefectSlope4D
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D

/-!
# Response of the second Wilson stiffness to a source on the original lattice

The intermediate field has the full first marginal as weight. The first
conditional score replaces a fixed local tilt at the second integration.
Its third cumulant with the two forces and its covariance with the contact
term determine the response. The extensive plaquette source gives a
derivative in the original Wilson coupling at fixed kernel sharpnesses.
-/
namespace Aperanton.MicroscopicSourceOfTheSecondWilsonStiffness4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.SourceThroughTwoWilsonBlocks4D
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


/-- The stiffness calculation uses the actual negative logarithm at the
second integration. The first Boltzmann weight already includes the source. -/
theorem effective_curvature (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ) (t : ℝ)
    (R : OneParamRegular G s) (X : Link4D L → ℝ) :
    deriv (deriv (fun v : ℝ ↦ -Real.log (second M s β a b φ t
      (oneParamField R.φ (fun ℓ ↦ (0 : ℝ) + X ℓ * v))))) 0 =
      hessFormW G b 0 M (middle M s β a φ t) R X X := by
  have hd := hasDerivAt_neg_log_ymExpect4D_weight_ray G hs b 0
    (middle_cont (M := M) hs β a hφ t) (middle_pos hs β a hφ t) R X
  have he := hasDerivAt_ray_force_mean_weight G hs b 0
    (middle_cont (M := M) hs β a hφ t) (middle_pos hs β a hφ t) R X
  have hfun := funext fun v ↦ (hd v).deriv
  simp_rw [ymExpect4D_zero_weight_mul_stapledBlockKer_eq_stepStapledWeight] at hfun
  unfold second
  rw [hfun]
  exact he.deriv

def response (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (β a b : ℝ)
    (φ : Cfg N → ℝ) (t : ℝ) (R : OneParamRegular G s) (X Y : Link4D L → ℝ) : ℝ :=
  dialCumulantForm G s 0
    (fun V : Cfg M ↦ middle M s β a φ t V *
      stapledBlockKer G (Nc := L) s b V (fun _ ↦ 1)) (score s β a φ t)
    (forceSum R.s₁ b X) (forceSum R.s₁ b Y)
    (forceSum R.s₂ b (fun ℓ ↦ X ℓ * Y ℓ))

theorem hessian_derivative (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (R : OneParamRegular G s) (X Y : Link4D L → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ hessFormW G b 0 M (middle M s β a φ u) R X Y)
      (response M β a b φ t R X Y) t := by
  let K := fun V : Cfg M ↦ stapledBlockKer G (Nc := L) s b V (fun _ ↦ 1)
  have hK : Continuous K := continuous_stapledBlockKer_left G hs b _
  have hp (V) : 0 < K V := stapledBlockKer_pos G hs b V _
  have hd := fun {F : Cfg M → ℝ} (hf : Continuous F) ↦
    fibre_derivative hs β a hφ hK hp hf t
  have hX := continuous_forceSum (Nf := M) R.cont_s₁ b X
  have hY := continuous_forceSum (Nf := M) R.cont_s₁ b Y
  have hXY := continuous_forceSum (Nf := M) R.cont_s₂ b (fun ℓ ↦ X ℓ * Y ℓ)
  have h := ((hd (hX.mul hY)).sub ((hd hX).mul (hd hY))).neg.sub (hd hXY)
  simp only [sub_add_eq_sub_sub] at h
  exact h

/-- The coefficient of the quadratic momentum term after two steps. -/
def coeff (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
    (β a b : ℝ) (φ : Cfg N → ℝ) (R : OneParamRegular G s) (μ ν : Fin 4) (t : ℝ) : ℝ :=
  stiffnessCoeff (N := L) (hessKernelW G b 0 M (middle M s β a φ t) R) μ ν

def coeffResponse (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
    (β a b : ℝ) (φ : Cfg N → ℝ) (R : OneParamRegular G s) (μ ν : Fin 4) (t : ℝ) : ℝ :=
  stiffnessCoeff (N := L) (fun e e' ↦
    response M β a b φ t R (linkDelta e) (linkDelta e')) μ ν

theorem coeff_derivative (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (R : OneParamRegular G s) (μ ν : Fin 4) (t : ℝ) :
    HasDerivAt (coeff M L β a b φ R μ ν) (coeffResponse M L β a b φ R μ ν t) t := by
  unfold coeff coeffResponse stiffnessCoeff dirKernel hessKernelW
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun z _ ↦
    (hessian_derivative M hs β a b hφ R
      (linkDelta ((0 : Site4D L), μ)) (linkDelta (z, μ)) t).mul_const _).const_mul _

/-- The finite change reads a connected response of the *original* fine source. -/
theorem coeff_change (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
    (hs : Continuous s) (β a b : ℝ) {φ : Cfg N → ℝ} (hφ : Continuous φ)
    (R : OneParamRegular G s) (μ ν : Fin 4) {u v : ℝ} (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, coeff M L β a b φ R μ ν v - coeff M L β a b φ R μ ν u =
      (v - u) * coeffResponse M L β a b φ R μ ν t := by
  have hd := coeff_derivative M L hs β a b hφ R μ ν
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ huv
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  refine ⟨t,ht,?_⟩
  rw [he]
  exact (mul_div_cancel₀ _ (sub_pos.mpr huv).ne').symm

/-- Differentiate the stiffness built from the library's first Wilson marginal
in its own bare coupling, at every coupling, with the two sharpnesses fixed. -/
theorem wilson_coupling_derivative (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (hs : Continuous s) (a b : ℝ) (R : OneParamRegular G s) (μ ν : Fin 4) (β : ℝ) :
    HasDerivAt (fun y ↦ stiffnessCoeff (N := L) (hessKernelW G b 0 (scaleBox4D 1 L)
      (iterStapledBoltzmann4D G s (fun _ ↦ a) y (scaleBox4D 1 L) 1) R) μ ν)
      (coeffResponse (N := scaleBox4D 2 L) (scaleBox4D 1 L) L 0 a b
        (Klitys.plaqSum s) R μ ν β) β := by
  have hd := coeff_derivative (N := scaleBox4D 2 L) (scaleBox4D 1 L) L hs 0 a b
    (Klitys.continuous_plaqSum hs) R μ ν β
  have he (y : ℝ) : fine (N := scaleBox4D 2 L) s 0 (Klitys.plaqSum s) y =
      wilsonBoltzmann4D s y := by
    funext U
    simp only [fine, wilsonAction4D, zero_mul, zero_add, Klitys.wilsonBoltzmann4D_eq_exp_plaqSum]
  unfold coeff middle at hd
  simp_rw [he] at hd
  exact hd

end
end Aperanton.MicroscopicSourceOfTheSecondWilsonStiffness4D
