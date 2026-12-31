import Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.BoxIntegrationByPartsFaceTermsAndCramerRao4D

/- FORGED CONTROL. A false claim that must be rejected: the integration by parts on a box
   claimed with no face term, the box mean of `dg − g du` equal to `0` for every observable.
   By the module's law that mean is the difference of the two face integrals of `g exp(−u)`
   divided by the normaliser; it is `0` for an observable that vanishes on the two faces, and
   for `g = x₀ − m` on the flat box it is `1` (the probe). The statement that holds is taken
   from the module's law first; the false claim is then compared with it. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ)
    {u du g dg : (Fin (D + 1) → ℝ) → ℝ} (hu : Continuous u) (hdu : Continuous du)
    (hg : Continuous g) (hdg : Continuous dg)
    (hud : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ u (Fin.cons s xs)) (du (Fin.cons x₀ xs)) x₀)
    (hgd : ∀ (x₀ : ℝ) (xs : Fin D → ℝ),
      HasDerivAt (fun s : ℝ ↦ g (Fin.cons s xs)) (dg (Fin.cons x₀ xs)) x₀) :
    boxProbExpect (D + 1) a b u (fun x ↦ dg x - g x * du x) = 0 := by
  have htrue := boxProbExpect_succ_ibp hab D hu hdu hg hdg hud hgd
  exact htrue
