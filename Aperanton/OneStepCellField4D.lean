/-
  Aperanton/OneStepCellField4D.lean -- THE SMEARED PLAQUETTE CELL FIELD IS A COMBINATION OF THE
  PLAQUETTE FUNCTIONS: ITS COEFFICIENTS, ITS WINDOW, ITS COEFFICIENT AT THE LATTICE TIME `2`.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb); part of prediction S5.

  `cellKappa c s₁`: the coefficient of the plaquette `(y, pq)` is
     `(c(y) + c(y'))/(12 s₁)`, `y' = y` for a plaquette with a time side and `y - e₀` for a
     plaquette of space.
  `sum_upper`: the sum over the sites of the upper corner is a sum over the plaquettes.
  `smeared_plaqCell_eq_Fobs`: `∑_σ c(σ) plaqCellField s σ U = Fobs s 0 (cellKappa c (s 1)) U`.
  `cellKappa_win`: if `c` vanishes off the lattice times `2 … n - 3`, the coefficients vanish
     off the window.
  `cellKappa_ne_zero`: the coefficient of a plaquette of space at a site of lattice time `2`
     where `c` is not `0`.

  What is NOT in this module.  The symbols of a rung and the reflected form.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepReflection4D
import Aperanton.ClaySpecSmearedField4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.Peristrophe Aperanton.ClaySpecCellReflection4D

noncomputable section

section CellField

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The coefficient of a plaquette in the smeared cell field. -/
def cellKappa (c : Site4D N → ℝ) (s₁ : ℝ) (Q : Plaquette4D N) : ℝ :=
  (c Q.1 + c (if Q.2.1.1 = 0 then Q.1 else unshiftSite4D Q.1 0)) / (12 * s₁)

/-- The sum over the sites of the upper corner is a sum over the plaquettes. -/
lemma sum_upper (c : Site4D N → ℝ) (h : Plaquette4D N → ℝ)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ∑ σ : Site4D N, c σ * h (if pq.1.1 = 0 then σ else shiftSite4D σ 0, pq) =
      ∑ y : Site4D N, c (if pq.1.1 = 0 then y else unshiftSite4D y 0) * h (y, pq) := by
  by_cases hc : pq.1.1 = 0
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    have e : Site4D N ≃ Site4D N :=
      ⟨fun σ ↦ shiftSite4D σ 0, fun y ↦ unshiftSite4D y 0, fun σ ↦ unshift_shift σ 0,
        fun y ↦ shiftSite4D_unshiftSite4D y 0⟩
    have he : ∀ σ : Site4D N, (⟨fun σ ↦ shiftSite4D σ 0, fun y ↦ unshiftSite4D y 0,
        fun σ ↦ unshift_shift σ 0, fun y ↦ shiftSite4D_unshiftSite4D y 0⟩ :
        Site4D N ≃ Site4D N) σ = shiftSite4D σ 0 := fun σ ↦ rfl
    rw [← Equiv.sum_comp (⟨fun σ ↦ shiftSite4D σ 0, fun y ↦ unshiftSite4D y 0,
      fun σ ↦ unshift_shift σ 0, fun y ↦ shiftSite4D_unshiftSite4D y 0⟩ : Site4D N ≃ Site4D N)
      (fun y ↦ c (unshiftSite4D y 0) * h (y, pq))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    show c σ * h (shiftSite4D σ 0, pq) =
      c (unshiftSite4D (shiftSite4D σ 0) 0) * h (shiftSite4D σ 0, pq)
    rw [unshift_shift]

variable {G : Type*} [Group G]

/-- **THE SMEARED CELL FIELD IS A COMBINATION OF THE PLAQUETTE FUNCTIONS.** -/
theorem smeared_plaqCell_eq_Fobs (s : G → ℝ) (c : Site4D N → ℝ) (U : Link4D N → G) :
    ∑ σ : Site4D N, c σ * plaqCellField s σ U = Fobs s 0 (cellKappa c (s 1)) U := by
  have L1 : ∑ σ : Site4D N, c σ * plaqCellField s σ U =
      ∑ σ : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (c σ * s (plaquetteHolonomy4D U (σ, pq)) +
          c σ * s (plaquetteHolonomy4D U (if pq.1.1 = 0 then σ else shiftSite4D σ 0, pq))) /
            (12 * s 1) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    unfold plaqCellField plaqSiteField plaqUpperField
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have L2 : Fobs s 0 (cellKappa c (s 1)) U =
      ∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (c y * s (plaquetteHolonomy4D U (y, pq)) +
          c (if pq.1.1 = 0 then y else unshiftSite4D y 0) *
            s (plaquetteHolonomy4D U (y, pq))) / (12 * s 1) := by
    unfold Fobs
    rw [zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
    unfold cellKappa
    ring
  rw [L1, L2, Finset.sum_comm]
  rw [Finset.sum_comm (f := fun (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) ↦
    (c y * s (plaquetteHolonomy4D U (y, pq)) +
      c (if pq.1.1 = 0 then y else unshiftSite4D y 0) *
        s (plaquetteHolonomy4D U (y, pq))) / (12 * s 1))]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_upper c (fun Q ↦ s (plaquetteHolonomy4D U Q)) pq]

/-- **THE WINDOW.**  If `c` vanishes off the lattice times `2 … n - 3`, the coefficients of the
smeared cell field vanish off the window. -/
theorem cellKappa_win {n : ℕ} (hN0 : N 0 = 2 * n) {c : Site4D N → ℝ} (s₁ : ℝ)
    (hc : ∀ σ : Site4D N, c σ ≠ 0 → 2 ≤ (σ 0).val ∧ (σ 0).val + 3 ≤ n) (Q : Plaquette4D N)
    (hQ : cellKappa c s₁ Q ≠ 0) : Win n Q := by
  have hsum : c Q.1 + c (if Q.2.1.1 = 0 then Q.1 else unshiftSite4D Q.1 0) ≠ 0 := by
    intro h0
    apply hQ
    unfold cellKappa
    rw [h0, zero_div]
  unfold Win
  by_cases htl : Q.2.1.1 = 0
  · simp only [htl, ↓reduceIte] at hsum ⊢
    have hne : c Q.1 ≠ 0 := by
      intro h0
      apply hsum
      rw [h0, add_zero]
    exact hc Q.1 hne
  · simp only [htl, ↓reduceIte] at hsum ⊢
    by_cases h1 : c Q.1 ≠ 0
    · have := hc Q.1 h1
      omega
    · have h1' : c Q.1 = 0 := not_not.mp h1
      have hne : c (unshiftSite4D Q.1 0) ≠ 0 := by
        intro h0
        apply hsum
        rw [h1', h0, add_zero]
      have hb := hc (unshiftSite4D Q.1 0) hne
      rw [unshift_apply_same] at hb
      have e : Q.1 0 - 1 + 1 = Q.1 0 := sub_add_cancel _ _
      have hv := val_add_one_of_lt (a := Q.1 0 - 1) (by omega) (by omega)
      rw [e] at hv
      omega

/-- **THE COEFFICIENT AT THE LATTICE TIME `2`.** -/
theorem cellKappa_ne_zero {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 2 ≤ n) {c : Site4D N → ℝ}
    {s₁ : ℝ} (hs₁ : s₁ ≠ 0)
    (hc : ∀ σ : Site4D N, c σ ≠ 0 → 2 ≤ (σ 0).val ∧ (σ 0).val + 3 ≤ n) {σ : Site4D N}
    (hσ : (σ 0).val = 2) (hcσ : c σ ≠ 0) {i j : Fin 4} (hi : (0 : Fin 4) < i) (hij : i < j) :
    cellKappa c s₁ ((σ, ⟨(i, j), hij⟩) : Plaquette4D N) ≠ 0 := by
  have hi0 : i ≠ 0 := hi.ne'
  have hlow : c (unshiftSite4D σ 0) = 0 := by
    by_contra hne
    have hb := hc (unshiftSite4D σ 0) hne
    rw [unshift_apply_same] at hb
    have e : σ 0 - 1 + 1 = σ 0 := sub_add_cancel _ _
    rcases val_succ_cases (by omega : 2 ≤ N 0) (σ 0 - 1) with ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [e] at hv
      omega
    · rw [e] at hv
      omega
  show (c σ + c (if i = 0 then σ else unshiftSite4D σ 0)) / (12 * s₁) ≠ 0
  simp only [hi0, ↓reduceIte]
  rw [hlow, add_zero]
  exact div_ne_zero hcσ (mul_ne_zero (by norm_num) hs₁)

end CellField

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.smeared_plaqCell_eq_Fobs
#print axioms Aperanton.OneStep4D.cellKappa_win
#print axioms Aperanton.OneStep4D.cellKappa_ne_zero
