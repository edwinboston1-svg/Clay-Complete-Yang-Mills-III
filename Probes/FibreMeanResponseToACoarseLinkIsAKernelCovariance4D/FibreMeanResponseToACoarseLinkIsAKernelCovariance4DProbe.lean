import Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

/-!
# Probe of the response of a fibre mean to a coarse link (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (the kernel switched off): at the sharpness `0` the kernel does not tie the fine
   field to the coarse one, and the fibre mean of every observable does not move along the
   curve of a coarse link. -/
example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) 0 U
            (coarseCurve L ℓ₀ V X τ)) F) 0 t := by
  have h := hasDerivAt_softFibreMean_weighted_stapled_observable L (Nf := Nf) (Nc := Nc)
    0 β hω hωpos ℓ₀ V X hF t
  exact h.congr_deriv (zero_mul _)

/- PROBE 2 (an observable that vanishes): for `|F| ≤ 0` the response is `0`. -/
example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F)
    (hF0 : ∀ U, |F U| ≤ 0) (t : ℝ) :
    a * (softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X t))
          (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U) -
        softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t)) F *
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
                (coarseCurve L ℓ₀ V X t))
            (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t)) = 0 := by
  have h := abs_softFibreMean_weighted_stapled_response_le L (Nf := Nf) (Nc := Nc) a β
    hω hωpos ℓ₀ V X hF hF0 t
  rw [mul_zero, zero_mul] at h
  exact abs_nonpos_iff.mp h
