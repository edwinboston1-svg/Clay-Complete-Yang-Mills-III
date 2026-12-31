/-
  Known answers of the module AngularCompensationInTheWilsonBlock4D.
  KA1: at the parameter zero the product of the link kernels has the integral one.
  KA2: at the parameter zero the logarithm of the tilted integral is the cost at zero.
  KA3: the compensating mean on one coarse link.
-/
import Aperanton.AngularCompensationInTheWilsonBlock4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.SU2StapledNormalizer4D
open Aperanton.SU2CentredStapleCoercivity4D Aperanton.WilsonStapleRadialResponse4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.Peristrophe
open Aperanton.AngularCompensationInTheWilsonBlock4D

namespace Aperanton.AngularCompensationProbe

/-- KA1. -/
theorem ka1 {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → SU2Group) (a : ℝ)
    (q : Link4D Nc → ℝ) : ∫ V, density U a q 0 V ∂(linkHaar4D SU2Group Nc) = 1 :=
  density_normalized U a q 0

/-- KA2. -/
theorem ka2 {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → SU2Group) (a : ℝ)
    (q : Link4D Nc → ℝ) :
    Real.log (expZ SU2Group (fun V ↦ logDensity U a V + 0 * energy U q V)) = cost U a q 0 :=
  angular_log_mgf U a q 0

/-- KA3. -/
theorem ka3 {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → SU2Group) (a : ℝ)
    (ℓ : Link4D Nc) :
    a * (∫ V, stapledBlockKer SU2Group chi a U V * angular U ℓ (V ℓ)
        ∂(linkHaar4D SU2Group Nc)) =
      3 / 2 - WilsonStapleRadialResponse4D.residual (a * pathRadius U ℓ) :=
  angular_compensation U a ℓ

end Aperanton.AngularCompensationProbe

#print axioms Aperanton.AngularCompensationProbe.ka1
#print axioms Aperanton.AngularCompensationProbe.ka2
#print axioms Aperanton.AngularCompensationProbe.ka3
