import Aperanton.BoxMarginalFirstAndSecondVariation4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexityOnAverageMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D

/- FORGED CONTROL. A false claim that must be rejected: the derivative of the box mean of
   `Φ₁` claimed to be the box mean of `Φ₂`, the box variance of `Φ₁` left out. By the module's
   law the derivative is the mean of `Φ₂` minus the variance of `Φ₁`, and the two agree only
   where that variance is 0 (the probe's case, a potential that does not read the box). The
   statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {a b : ℝ} (hlt : a < b) (D : ℕ)
    {Φ Φ₁ Φ₂ : ℝ → (Fin D → ℝ) → ℝ} (hΦ : ∀ τ, Continuous (Φ τ))
    (hΦ₁ : ∀ τ, Continuous (Φ₁ τ)) (hΦ₂ : ∀ τ, Continuous (Φ₂ τ))
    {C0 C1 C2 : ℝ} (hC0 : ∀ τ x, |Φ τ x| ≤ C0) (hC1 : ∀ τ x, |Φ₁ τ x| ≤ C1)
    (hC2 : ∀ τ x, |Φ₂ τ x| ≤ C2)
    (hd : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ σ x) (Φ₁ τ x) τ)
    (hd1 : ∀ τ x, HasDerivAt (fun σ : ℝ ↦ Φ₁ σ x) (Φ₂ τ x) τ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ))
      (boxProbExpect D a b (Φ t) (Φ₂ t)) t := by
  have htrue : HasDerivAt (fun τ : ℝ ↦ boxProbExpect D a b (Φ τ) (Φ₁ τ))
      (boxProbExpect D a b (Φ t) (Φ₂ t) -
        (boxProbExpect D a b (Φ t) (fun x ↦ Φ₁ t x ^ 2) -
          boxProbExpect D a b (Φ t) (Φ₁ t) ^ 2)) t :=
    hasDerivAt_boxProbExpect_param hlt D hΦ hΦ₁ hΦ₂ hC0 hC1 hC2 hd hd1 t
  exact htrue
