/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LatticeGaugeModel4D

/-!
# Positive exponential sums for the polynomial Wilson partition

At a fixed cutoff the index records one Taylor degree for each plaquette.
All plaquettes use the same field in the Haar integral defining each
coefficient. The logarithmic coupling reads the sum of the degrees.
-/

namespace Aperanton.WilsonExpansion

open MeasureTheory Aperanton.LatticeGaugeModel4D

set_option autoImplicit false
noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}

/-- The full interacting partition at every cutoff is a finite sum with
nonnegative coefficients and nonnegative exponents in log coupling. -/
theorem partition (hβ : 0 < β) (K : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    ∃ (I : Type) (_inst : Fintype I) (c d : I → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ d i) ∧
      ∀ t : ℝ, polyPartition4D G R (β * Real.exp t) K N =
        ∑ i, c i * Real.exp (d i * t) := by
  classical
  let I := Plaquette4D N → Fin (K + 1)
  let a (U : Link4D N → G) (p : Plaquette4D N) (k : Fin (K + 1)) :=
    (β * shiftedChar G R (plaquetteHolonomy4D U p)) ^ k.val / (k.val.factorial : ℝ)
  let b (i : I) (U : Link4D N → G) := ∏ p, a U p (i p)
  let D (i : I) := ∑ p, ((i p).val : ℝ)
  have hb (i : I) : Continuous (b i) := by
    refine continuous_finsetProd Finset.univ fun p _ ↦ ?_
    have hp := (continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p)
    exact ((continuous_const.mul (continuous_const.add hp)).pow (i p).val).div_const _
  refine ⟨I, inferInstance, fun i ↦ ∫ U, b i U ∂linkHaar4D G N, D, ?_, ?_, ?_⟩
  · intro i
    refine integral_nonneg fun U ↦ Finset.prod_nonneg fun p _ ↦ ?_
    have hs := (shiftedChar_bounds G R (plaquetteHolonomy4D U p)).1
    exact div_nonneg (pow_nonneg (mul_nonneg hβ.le (zero_le_one.trans hs)) _)
      (Nat.cast_nonneg _)
  · exact fun i ↦ Finset.sum_nonneg fun p _ ↦ Nat.cast_nonneg _
  intro t
  have hw (U : Link4D N → G) (p : Plaquette4D N) :
      wPoly G R (β * Real.exp t) K (plaquetteHolonomy4D U p) =
        ∑ k : Fin (K + 1), a U p k * Real.exp ((k.val : ℝ) * t) := by
    unfold wPoly
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold a
    rw [Real.exp_nat_mul, mul_right_comm β (Real.exp t), mul_pow]
    ring
  have hexp (U : Link4D N → G) :
      polyBoltzmann4D G R (β * Real.exp t) K U =
        ∑ i : I, b i U * Real.exp (D i * t) := by
    unfold polyBoltzmann4D
    simp_rw [hw U]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul]
  have hi (i : I) : Integrable (fun U ↦ b i U * Real.exp (D i * t)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G ((hb i).mul continuous_const)
  unfold polyPartition4D
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _

end
end Aperanton.WilsonExpansion
