import Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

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

/- FORGED CONTROL. A false claim that must be rejected: the derivative of the fibre mean of a
   moving observable claimed to be the fibre mean of the derivative of the observable alone,
   the covariance with the derivative of the weight left out. By the module's law the
   derivative is `E[g1] + a (E[g f1] − E[g] E[f1])`; the two agree only where the covariance
   is `0` or the sharpness is `0`. The statement that holds is taken from the module's law
   first; the false claim is then compared with it. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β a : ℝ)
    {κ₀ : (Link4D N → G) → ℝ} (hκ : Continuous κ₀) (hκpos : ∀ U, 0 < κ₀ U)
    {f f1 g g1 : ℝ → (Link4D N → G) → ℝ} (hf : ∀ t, Continuous (f t))
    (hf1 : ∀ t, Continuous (f1 t)) (hg : ∀ t, Continuous (g t)) (hg1 : ∀ t, Continuous (g1 t))
    {C0 C1 Cg Cg1 : ℝ}
    (hC0 : ∀ t U, |f t U| ≤ C0) (hC1 : ∀ t U, |f1 t U| ≤ C1)
    (hCg : ∀ t U, |g t U| ≤ Cg) (hCg1 : ∀ t U, |g1 t U| ≤ Cg1)
    (hd : ∀ t U, HasDerivAt (fun τ : ℝ ↦ f τ U) (f1 t U) t)
    (hdg : ∀ t U, HasDerivAt (fun τ : ℝ ↦ g τ U) (g1 t U) t) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f τ U)) (g τ))
      (softFibreMean G s β (fun U ↦ κ₀ U * Real.exp (a * f t U)) (g1 t)) t := by
  have htrue := hasDerivAt_softFibreMean_moving_observable hs β a hκ hκpos hf hf1 hg hg1
    hC0 hC1 hCg hCg1 hd hdg t
  exact htrue
