import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/- PROBE. Known answers of the pair bracket and of the calculus of unitary words.
   (1) At the unit a matrix plus its inverse is twice the unit: the bound is 0.
   (2) A WORD OF TWO LINKS WITH PAIRED TURNS: with the right factors `w₁`, `w₂` on one side and
       their inverses on the other, the second difference of the word is at most the square of
       the sum of the two distances. The product rule and the elementary block give it.
   (3) Along the pair that moves nothing the bracket of a link kernel is at most 0.
   (4) Along the identity moves and the unit coarse factors the second difference of the
       integrated slice is at most the fibre mean of zero terms. The instance is taken. -/

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) :
    frobNorm (R.ρ (1 : G) + R.ρ (1 : G)⁻¹ - (1 + 1)) ≤ 0 := by
  have hb := frobNorm_rho_add_inv_sub_two_le R (1 : G)
  have hz : frobNorm (R.ρ (1 : G) - 1) ^ 2 = 0 := by
    rw [R.ρ_one, sub_self, frobNorm_zero]
    ring
  rw [hz] at hb
  exact hb

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (u₁ u₂ w₁ w₂ : G) :
    frobNorm (R.ρ ((u₁ * w₁) * (u₂ * w₂)) + R.ρ ((u₁ * w₁⁻¹) * (u₂ * w₂⁻¹)) -
        (R.ρ (u₁ * u₂) + R.ρ (u₁ * u₂))) ≤
      (frobNorm (R.ρ w₁ - 1) + frobNorm (R.ρ w₂ - 1)) ^ 2 := by
  have h := frobNorm_rho_mul_pair_le R (u₁ * w₁) u₁ (u₁ * w₁⁻¹) (u₂ * w₂) u₂ (u₂ * w₂⁻¹)
  have d1 := frobNorm_rho_mul_right_pair_le R u₁ w₁
  have d2 := frobNorm_rho_mul_right_pair_le R u₂ w₂
  have e1 := frobNorm_rho_mul_right_sub R u₁ w₁
  have e2 := frobNorm_rho_mul_right_sub R u₂ w₂
  have e1' := frobNorm_rho_mul_right_sub R u₁ w₁⁻¹
  have e2' := frobNorm_rho_mul_right_sub R u₂ w₂⁻¹
  rw [frobNorm_rho_inv_sub_one] at e1' e2'
  rw [e1, e2, e1', e2'] at h
  nlinarith [h, d1, d2, frobNorm_nonneg (R.ρ w₁ - 1), frobNorm_nonneg (R.ρ w₂ - 1)]

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) :
    2 * Real.log (stapledLinkKer G s a U ℓ v) - Real.log (stapledLinkKer G s a U ℓ (v * 1)) -
        Real.log (stapledLinkKer G s a U ℓ (v * 1)) ≤ 2 * (0 : ℝ) + (0 : ℝ) ^ 2 :=
  stapledLinkKer_pairBracket_le G hs a U U U ℓ 1 1 (ε₁ := 0) (ε₂ := 0) (le_refl _)
    (fun v ↦ by simp) (fun v ↦ by simp) v

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) :=
  stapled_integratedSlice_secondDifference_le_of_pairOfMoves G (Nc := Nc) (Nf := Nf) hs a β
    continuous_id continuous_id (MeasurePreserving.id _) (MeasurePreserving.id _) V 1 1
    (ε₁ := fun _ _ ↦ (0 : ℝ)) (ε₂ := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const)
    (fun _ ↦ continuous_const) (fun _ _ ↦ le_refl _) (fun ℓ U v ↦ by simp)
    (fun ℓ U v ↦ by simp)
