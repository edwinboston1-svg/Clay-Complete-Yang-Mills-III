import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

/- PROBE. Known answers of the kernel's second-order term for a unitary carrier.
   (1) At the unit factor the character does not move: the bound of the first function is 0.
   (2) At the unit turn the second difference of the character at the commutators is 0.
   (3) The commutator with the unit is the unit: its distance from the unit is 0.
   (4) On SU(2) with its fundamental representation a commutator is within twice the product
       of the two distances. The instance is taken here.
   (5) On SU(2) the second difference of the integrated slice along any coarse field has the
       kernel term in the Frobenius distances. The instance is taken here. -/

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) (h : G) :
    |charPlaq G R (h * 1) - charPlaq G R h| ≤ 0 := by
  have hb := abs_charPlaq_mul_sub_le_frobNorm R h 1
  have hz : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ 1 - 1) = 0 := by
    rw [R.ρ_one, sub_self, frobNorm_zero, mul_zero]
  rw [hz] at hb
  exact hb

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (h g : G) :
    |charPlaq G R (h * (1 * g * 1⁻¹ * g⁻¹)) + charPlaq G R (h * (1⁻¹ * g * 1 * g⁻¹)) -
      2 * charPlaq G R h| ≤ 0 := by
  have hb := abs_charPlaq_pair_le_frobNorm R h 1 g
  have hz : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      (4 * frobNorm (R.ρ 1 - 1) ^ 2 * frobNorm (R.ρ g - 1)) = 0 := by
    rw [R.ρ_one, sub_self, frobNorm_zero]
    ring
  rw [hz] at hb
  exact hb

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    frobNorm (R.ρ (1 * g * 1⁻¹ * g⁻¹) - 1) ≤ 0 := by
  have hb := frobNorm_rho_commutator_sub_one_le R 1 g
  have hz : 2 * frobNorm (R.ρ 1 - 1) * frobNorm (R.ρ g - 1) = 0 := by
    rw [R.ρ_one, sub_self, frobNorm_zero]
    ring
  rw [hz] at hb
  exact hb

example (w g : SU2Group) :
    frobNorm (su2FundRep.ρ (w * g * w⁻¹ * g⁻¹) - 1) ≤
      2 * frobNorm (su2FundRep.ρ w - 1) * frobNorm (su2FundRep.ρ g - 1) :=
  frobNorm_rho_commutator_sub_one_le su2FundRep w g

example {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → SU2Group) :=
  stapled_integratedSlice_secondDifference_le_wilson_add_carrierTerm SU2Group su2FundRep hNf
    ha β σ₀ W V
