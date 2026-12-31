/-
  Known answers of the module CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D.
  KA1: the turn of the block centre on the neutral field is one.
  KA2: the weights of the charged gauge parameter sum to one.
  KA3: at zero amplitude the centred step is the transport of the plane wave.
  KA4: the coarse gauge parameter of the zero function is zero.
  KA5: at zero amplitude every transport has the weight one in the reading of the block centre.
-/
import Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.CentredBlockMapOnTheInstrumentProbe

/-- KA1. -/
theorem ka1 (M : ℕ) (x₀ : Fin (2 * M)) : cenTurn M false x₀ = 1 := by
  simp [cenTurn]

/-- KA2. -/
theorem ka2 (M : ℕ) (x₀ : Fin (2 * M)) :
    Jet2.recip (den M x₀) * ((denc M x₀ - cenM M x₀) + cenP M x₀) = 1 :=
  charged_weights M x₀

/-- KA3. -/
theorem ka3 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    (centredStep M c E2 E3 E4 μ X).c0 = (planeEnd M E2 E3 E4 μ X).c0 :=
  centredStep_c0 M c E2 E3 E4 μ X

/-- KA4. -/
theorem ka4 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M)) :
    gaugePar M c E2 E3 E4 (fun _ ↦ 0) x₀ = 0 := by
  unfold gaugePar cenGrad avgC
  simp

/-- KA5. -/
theorem ka5 (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (cenWeight M c x₀ ζ σ).c0 = 1 :=
  cenWeight_c0 M c x₀ ζ σ

end Aperanton.CentredBlockMapOnTheInstrumentProbe

#print axioms Aperanton.CentredBlockMapOnTheInstrumentProbe.ka1
#print axioms Aperanton.CentredBlockMapOnTheInstrumentProbe.ka2
#print axioms Aperanton.CentredBlockMapOnTheInstrumentProbe.ka3
#print axioms Aperanton.CentredBlockMapOnTheInstrumentProbe.ka4
#print axioms Aperanton.CentredBlockMapOnTheInstrumentProbe.ka5
