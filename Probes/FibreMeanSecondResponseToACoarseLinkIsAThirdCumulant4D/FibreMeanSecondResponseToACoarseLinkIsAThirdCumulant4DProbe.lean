import Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

/-!
# Probe of the second response of a fibre mean to a coarse link (known answers)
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
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (the kernel switched off): at the sharpness `0` the response `0 * Cov(F, p)` is the
   constant `0` and its derivative along the curve is `0`. -/
example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) {CF : ℝ}
    (hCF : ∀ U, |F U| ≤ CF) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ (0 : ℝ) * (softFibreMean (carrierRange L) (matrixPlaq L) β
            (curveFibreWeight L (Nf := Nf) 0 ω ℓ₀ V X τ)
            (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ U) -
          softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) 0 ω ℓ₀ V X τ) F *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (curveFibreWeight L (Nf := Nf) 0 ω ℓ₀ V X τ)
              (stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) τ))) 0 t := by
  have h := hasDerivAt_softFibreMean_weighted_stapled_response L (Nf := Nf) (Nc := Nc)
    0 β hω hωpos ℓ₀ V X hF hCF t
  exact h.congr_deriv (by ring)

/- PROBE 2 (the pairing as its own observable): the fibre mean of `f1` under the weight
   `κ₀ exp(a f)` has the derivative the mean of `f2` plus `a` times the variance of `f1`, the
   second variation of the logarithm of the fibre weight divided by `a`. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β a : ℝ)
    {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀) (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 f2 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hf2 : ∀ t, Continuous (f2 t)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1) (hC2 : ∀ t U, |f2 t U| ≤ C2)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hd1 : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f1 τ U) (f2 t U) t) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (f1 τ))
      (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f2 t) +
        a * (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U))
              (fun U ↦ f1 t U * f1 t U) -
            softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t) *
              softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (f1 t))) t :=
  hasDerivAt_softFibreMean_moving_observable hs β a hκ hκpos (g := f1) (g1 := f2)
    hf hf1 hf1 hf2 hC0 hC1 hC1 hC2 hd hd1 t
