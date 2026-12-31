/-
  A forged claim on the module AngularCompensationInTheWilsonBlock4D: the compensating mean on
  one coarse link is said to be three halves PLUS the residual; the staked proof term is
  angular_compensation.  The kernel must refuse it with one error, a type mismatch.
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
open Aperanton.AngularCompensationInTheWilsonBlock4D

namespace Aperanton.AngularCompensationForged

theorem forged {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → SU2Group) (a : ℝ)
    (ℓ : Link4D Nc) :
    a * (∫ V, stapledBlockKer SU2Group chi a U V * angular U ℓ (V ℓ)
        ∂(linkHaar4D SU2Group Nc)) =
      3 / 2 + WilsonStapleRadialResponse4D.residual (a * pathRadius U ℓ) :=
  angular_compensation U a ℓ

end Aperanton.AngularCompensationForged
