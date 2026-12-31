/-
  A forged claim against the module HaarIdentityOfTheCentredStapledKernel4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the integral of the centred
  kernel of SU(2) against a gauge-invariant weight is twice the stapled step of that weight.
  The compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the
  claim.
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

theorem forged_centred_su2 {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : SU2Group → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : SU2Group, s (h * u * h⁻¹) = s u) (a : ℝ)
    {W : (Link4D Nf → SU2Group) → ℝ} (hW : Continuous W)
    (hWg : ∀ (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group),
      W (gaugeTransform4D g U) = W U)
    (V : Link4D Nc → SU2Group) :
    ∫ U, stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) s a U
        (gaugeTransform4D (fun y ↦ blockCentre U y) V) * W U ∂(linkHaar4D SU2Group Nf)
      = 2 * stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc) s a W V :=
  integral_centred_stapledBlockKer_su2 hNf hs hs_conj a hW hWg V
