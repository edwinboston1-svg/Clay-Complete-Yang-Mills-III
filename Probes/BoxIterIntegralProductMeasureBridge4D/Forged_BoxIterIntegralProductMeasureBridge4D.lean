import Aperanton.BoxIterIntegralProductMeasureBridge4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

/- FORGED CONTROL. It must fail on its claim: the box integral is claimed to be the Lebesgue
   integral over the box of TWICE the function. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b f = ∫ x in boxSet D a b, 2 * f x :=
  boxIterIntegral_eq_setIntegral hab D hf
