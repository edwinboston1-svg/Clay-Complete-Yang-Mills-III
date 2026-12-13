import Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D

set_option autoImplicit false

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D

/- KNOWN ANSWERS. -/

/-- The centred coordinate on the circle of five layers: `3` is read as `-2`. -/
theorem probe_centredCoord_five : centredCoord (3 : ZMod 5) = -2 := by
  unfold centredCoord
  have h : (3 : ZMod 5).valMinAbs = -2 := by decide
  rw [h]
  norm_num

/-- The second moment of the centred coordinate on the circle of four layers is `6`
    (`0, 1, 2, -1`), the value of `n (n² + 2) / 12` at `n = 4`. -/
theorem probe_circleSecondMoment_four : ∑ t : ZMod 4, centredCoord t ^ 2 = 6 := by
  have h : ∑ t : ZMod 4, (t.valMinAbs) ^ 2 = 6 := by decide
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  simpa [centredCoord] using h'

/-- THE OTHER SIDE, at an instance: on the torus of side three the mass kernel is not
    gauge-null, and its form on the constant profile is the number of the sites. -/
theorem probe_massKernel_side_three :
    (¬ ∀ (φ : Site4D (fun _ ↦ 3) → ℝ) (e' : Link4D (fun _ ↦ 3)),
        ∑ e : Link4D (fun _ ↦ 3), massKernel e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0) ∧
      dirForm (massKernel (N := fun _ ↦ 3)) 0 (fun _ ↦ (1 : ℝ)) =
        (Fintype.card (Site4D (fun _ ↦ 3)) : ℝ) :=
  ⟨not_gaugeNull_massKernel 0 (by norm_num), dirForm_massKernel_const_one 0⟩

/-- The zero kernel has the two laws and its form is zero: the bound of the constant profile
    reads `0 ≤ 0` there. -/
theorem probe_zero_kernel (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (μ : Fin 4) :
    |dirForm (fun _ _ : Link4D N ↦ (0 : ℝ)) μ (fun _ ↦ (1 : ℝ))| *
        ∑ t : ZMod (N μ), centredCoord t ^ 2 ≤
      (Fintype.card (Site4D N) : ℝ) * ((N μ : ℝ) *
        ∑ z : Site4D N, |dirKernel (fun _ _ : Link4D N ↦ (0 : ℝ)) μ z| *
          centredCoord (z μ) ^ 2) :=
  abs_dirForm_const_one_mul_circleSecondMoment_le _ (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp) μ

#print axioms kernel_eq_dirKernel_sub
#print axioms dirForm_eq_total_mul_sq_sub_half_increments
#print axioms layerMarginal_add_one
#print axioms layerMarginal_eq_zero_layer
#print axioms sum_dirKernel_mul_layer_fun
#print axioms sum_dirKernel_eq_side_mul_layerMarginal
#print axioms total_mul_circleSecondMoment_eq
#print axioms abs_total_mul_circleSecondMoment_le
#print axioms dirForm_const_one
#print axioms abs_dirForm_const_one_mul_circleSecondMoment_le
#print axioms abs_dirForm_le_of_lipschitz
#print axioms massKernel_translation
#print axioms dirForm_massKernel_const_one
#print axioms not_gaugeNull_massKernel
#print axioms probe_centredCoord_five
#print axioms probe_circleSecondMoment_four
#print axioms probe_massKernel_side_three
#print axioms probe_zero_kernel
