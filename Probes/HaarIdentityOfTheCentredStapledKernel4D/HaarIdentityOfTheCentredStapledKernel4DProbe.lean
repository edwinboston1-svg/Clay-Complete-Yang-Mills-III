/-
  Known answers of the module HaarIdentityOfTheCentredStapledKernel4D.
  KA1: with the map that sends every fine field to the constant coarse gauge function one, the
       Haar identity is the definition of the stapled step: the hypotheses of the identity are
       met by this map.
  KA2: the identity of SU(2) on the constant fine weight one.
  KA3: HI2 with the same constant map: against a gauge-invariant fine weight the integral of the
       stapled kernel at the coarse field transformed by a coarse gauge function k' is its
       integral at the coarse field transformed by the constant function one.
-/
import Aperanton.HaarIdentityOfTheCentredStapledKernel4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
open Aperanton.HaarIdentityOfTheCentredStapledKernel4D

namespace Aperanton.HaarIdentityProbe

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- KA1. -/
theorem ka1 (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ) {W : (Link4D Nf → G) → ℝ}
    (hW : Continuous W)
    (hWg : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) :
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D (fun _ : Site4D Nc ↦ (1 : G)) V) * W U ∂(linkHaar4D G Nf)
      = stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V :=
  integral_centred_stapledBlockKer G hNf hs hs_conj a hW hWg
    (fun _ _ ↦ (1 : G)) continuous_const (fun k U ↦ funext fun y ↦ by simp) V

/-- KA2. -/
theorem ka2 (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : SU2Group, s (h * u * h⁻¹) = s u) (a : ℝ) (V : Link4D Nc → SU2Group) :
    ∫ U, stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D (fun y ↦ blockCentre U y) V) * (1 : ℝ) ∂(linkHaar4D SU2Group Nf)
      = stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc) s a (fun _ ↦ (1 : ℝ)) V :=
  integral_centred_stapledBlockKer_su2 hNf hs hs_conj a continuous_const (fun _ _ ↦ rfl) V

omit [T2Space G] in
/-- KA3. -/
theorem ka3 (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ) {W : (Link4D Nf → G) → ℝ}
    (hWg : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → G) (k' : Site4D Nc → G) :
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D ((fun _ : Site4D Nc ↦ (1 : G)) * k') V) * W U ∂(linkHaar4D G Nf)
      = ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D (fun _ : Site4D Nc ↦ (1 : G)) V) * W U ∂(linkHaar4D G Nf) :=
  (integral_centred_shift G hNf hs hs_conj a hWg (fun _ _ ↦ (1 : G))
    (fun k U ↦ funext fun y ↦ by simp) V k').symm

end Aperanton.HaarIdentityProbe

#print axioms Aperanton.HaarIdentityProbe.ka1
#print axioms Aperanton.HaarIdentityProbe.ka2
#print axioms Aperanton.HaarIdentityProbe.ka3
