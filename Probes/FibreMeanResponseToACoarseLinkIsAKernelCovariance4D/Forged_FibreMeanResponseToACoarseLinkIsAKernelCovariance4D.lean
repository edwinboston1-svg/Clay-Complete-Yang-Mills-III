import Aperanton.FibreMeanResponseToACoarseLinkIsAKernelCovariance4D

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

/- FORGED CONTROL. A false claim that must be rejected: the response of the fibre mean of an
   observable to a coarse link claimed to be `a` times the fibre mean of the product `F p`, the
   product of the two means left out (a correlation in the place of the covariance). By the
   module's law the derivative is `a (E[F p] − E[F] E[p])`; the two agree only where
   `E[F] E[p] = 0`. The statement that holds is taken from the module's law first; the false
   claim is then compared with it. -/
example (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) (X : rangeTangent L)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U ↦ ω U *
          stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
            (coarseCurve L ℓ₀ V X τ)) F)
      (a * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
              (coarseCurve L ℓ₀ V X t))
          (fun U ↦ F U * stapledFibrePair L (Nf := Nf) ℓ₀ V X (X.1 * 1) t U)) t := by
  have htrue := hasDerivAt_softFibreMean_weighted_stapled_observable L (Nf := Nf) (Nc := Nc)
    a β hω hωpos ℓ₀ V X hF t
  exact htrue
