/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawOfTheFifteenForTheWavesOfABoxAndTheCrossingNumberOfLight4D
import Aperanton.ClosedLinkFieldsOfABoxAndTheLatticeOfItsFluxes4D

/-!
# The total of light on a box at small charge, and its crossing number

Namespace `Aperanton.TotalOfLight4D`.

Light is the gauge field with values in the circle. Its total on a box is the integral over all
link fields of `exp (- β ∑ (1 - Re U_p))`, the sum over the squares `p` of the box; `β` is one
over the square of the charge.

## What it proves

1. `det_rooted_eq_prod`: on a box whose waves are as many as its places, the determinant of the
   Laplacian with a root is the product of the levels of the waves, the constant wave left out.
   `card_wavesFit`: a box, each of its fifteen doubles and the box doubled in every direction have
   as many waves as places.
2. `tendsto_lightTotal`: THE TOTAL OF LIGHT AT SMALL CHARGE. For a box of `v` places, of whatever
   sides and however it is closed, `(√(2 π β)) ^ (3 v - 3)` times the total of light goes, as `β`
   grows, to `√v / T`, where `T` is the determinant of the Laplacian of the places with a root. The
   fluxes change the total and not the limit.
3. `crossing_number_of_light_at_small_charge`: THE CROSSING NUMBER OF LIGHT AT SMALL CHARGE. For
   every box, of whatever sides: with the wave of light taken whole (the degree of the cut-off to
   infinity) the crossing number of the box (`crossingNumber`, root 2459) is a number `c β`, and
   `c β` goes to `2 ^ (11/2)` as `β` grows. There is no size, no shape and no charge in the limit.

## The constants at the values their hypotheses force

The powers of `β` cancel: `15 · 3 (2 v - 1) = 14 · 3 (v - 1) + 3 (16 v - 1)`. The powers of the size
do not: `(2 v) ^ (15/2)` against `v ^ 7 (16 v) ^ (1/2)`, the quotient `2 ^ (11/2) = 45.25…`.

## The controls

For the constant weight every total is `1` and the crossing number is `1`. A box that is cold has
crossing numbers that go to `1` along its doublings (`crossing_number_goes_to_one` of the module on
the crossing number of a cold box); here the limit at small charge is `2 ^ (11/2)` on every box.

## The field it works towards

The statement on light of Section 10.6 of the preprint: the form of the total of light, and the
crossing number `2 ^ (11/2)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D Aperanton.WavesOfTheFifteen4D
open Aperanton.TorusIntegralOfAnIntegerMatrix4D Aperanton.FluxLatticeOfABox4D

namespace Aperanton.TotalOfLight4D

noncomputable section

/-! ## The waves along a walk -/

section Waves

variable {N : Fin 4 → ℕ}

lemma wave_add (q : Wave N) (w w' : Fin 4 → ℤ) :
    wave N q (w + w') = wave N q w * wave N q w' := by
  unfold wave
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Complex.exp_add, Pi.add_apply]
  congr 1
  push_cast
  ring

lemma wave_at_zero (q : Wave N) : wave N q 0 = 1 := by
  simp [wave]

lemma wave_const (w : Fin 4 → ℤ) : wave N 0 w = 1 := by
  simp [wave]

lemma norm_wave (q : Wave N) (w : Fin 4 → ℤ) : ‖wave N q w‖ = 1 := by
  unfold wave
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h : (Real.pi * Complex.I * (((q i).val : ℂ) * (w i : ℂ) / (N i : ℂ)) : ℂ) =
      ((Real.pi * (((q i).val : ℝ) * (w i : ℝ) / (N i : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_wave_mul (q : Wave N) (w : Fin 4 → ℤ) : star (wave N q w) * wave N q w = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_wave]
  norm_num

/-- The factor of a wave along one step in the direction `μ`. -/
def stepOf (q : Wave N) (μ : Fin 4) : ℂ := wave N q (Pi.single μ 1)

lemma stepOf_eq (q : Wave N) (μ : Fin 4) :
    stepOf q μ = Complex.exp (Real.pi * Complex.I * (((q μ).val : ℂ) / (N μ : ℂ))) := by
  unfold stepOf wave
  rw [Finset.prod_eq_single μ]
  · rw [Pi.single_eq_same, Int.cast_one, mul_one]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, Int.cast_zero, mul_zero, zero_div, mul_zero, Complex.exp_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

variable [∀ i, NeZero (2 * N i)]

lemma side_ne_zero (μ : Fin 4) : N μ ≠ 0 := fun h ↦ NeZero.ne (2 * N μ) (by simp [h])

/-- Two different waves differ along one step. -/
lemma exists_stepOf_ne {q q' : Wave N} (h : q ≠ q') : ∃ μ, stepOf q μ ≠ stepOf q' μ := by
  by_contra hcon
  push Not at hcon
  refine h (funext fun μ ↦ ?_)
  have h1 := hcon μ
  rw [stepOf_eq, stepOf_eq, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have hN : (N μ : ℂ) ≠ 0 := by exact_mod_cast side_ne_zero μ
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have h2 : ((q μ).val : ℂ) = ((q' μ).val : ℂ) + 2 * (N μ : ℂ) * (n : ℂ) := by
    refine mul_left_cancel₀ hpi ?_
    calc (Real.pi : ℂ) * Complex.I * ((q μ).val : ℂ)
        = (N μ : ℂ) * (Real.pi * Complex.I * (((q μ).val : ℂ) / (N μ : ℂ))) := by
          linear_combination (-(Real.pi * Complex.I)) * mul_div_cancel₀ ((q μ).val : ℂ) hN
      _ = (N μ : ℂ) * (Real.pi * Complex.I * (((q' μ).val : ℂ) / (N μ : ℂ)) +
          n * (2 * Real.pi * Complex.I)) := by rw [hn]
      _ = _ := by
          linear_combination (Real.pi * Complex.I) * mul_div_cancel₀ ((q' μ).val : ℂ) hN
  have h4 : ((q μ).val : ℤ) = ((q' μ).val : ℤ) + 2 * (N μ : ℤ) * n := by exact_mod_cast h2
  have h5 := congrArg (Int.cast : ℤ → ZMod (2 * N μ)) h4
  have h6 : (2 * (N μ : ZMod (2 * N μ)) : ZMod (2 * N μ)) = 0 := by
    have h7 := ZMod.natCast_self (2 * N μ)
    push_cast at h7
    exact h7
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h5
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h6, zero_mul, add_zero] at h5
  exact h5

lemma normSq_exp_sub_one (φ : ℝ) :
    Complex.normSq (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) - 1) = 4 * Real.sin φ ^ 2 := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, Real.cos_two_mul,
    Real.sin_two_mul]
  have hc : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ; linarith
  linear_combination (4 * Real.cos φ ^ 2 - 4) * hc

omit [∀ i, NeZero (2 * N i)] in
/-- The level of a wave is the square of what one step changes, summed over the directions. -/
lemma sum_stepOf (q : Wave N) :
    ∑ μ, star (stepOf q μ - 1) * (stepOf q μ - 1) = ((level N q : ℝ) : ℂ) := by
  unfold level
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h1 : stepOf q μ =
      Complex.exp (((2 * (Real.pi * ((q μ).val : ℝ) / (2 * (N μ : ℝ))) : ℝ) : ℂ) * Complex.I) := by
    rw [stepOf_eq]
    congr 1
    have h2 : 2 * (Real.pi * ((q μ).val : ℝ) / (2 * (N μ : ℝ))) =
        Real.pi * (((q μ).val : ℝ) / (N μ : ℝ)) := by ring
    rw [h2]
    push_cast
    ring
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, h1, normSq_exp_sub_one]

end Waves

/-! ## The levels of a box as the product over its waves -/

section Levels

variable {V : Type*} [Fintype V] [DecidableEq V] {mv : Fin 4 → V → V} (W : Walk mv)
  {N : Fin 4 → ℕ} [∀ i, NeZero (2 * N i)]

/-- **THE LEVELS OF A BOX.** Let `Q` be a set of waves that come back to themselves along every walk
that comes home, the constant wave among them, as many as the box has places. The determinant of
the Laplacian of the places with a root is the product of the levels of the waves of `Q`, the
constant wave left out. -/
theorem det_rooted_eq_prod (Q : Finset (Wave N)) (hQ : ∀ q ∈ Q, ∀ l ∈ W.home, wave N q l = 1)
    (h0 : (0 : Wave N) ∈ Q) (hcard : Q.card = Fintype.card V) :
    (rooted mv (W.place 0)).det = ∏ q ∈ Q.erase 0, level N q := by
  classical
  have : Nonempty V := ⟨W.place 0⟩
  have hvr : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let F : Matrix V Q ℂ := fun x q ↦ wave N q.1 (W.back x)
  have hstep : ∀ (q : Q) x μ, F (mv μ x) q = F x q * stepOf q.1 μ := by
    intro q x μ
    have h1 : wave N q.1 (W.back x + Pi.single μ 1) =
        wave N q.1 (W.back (mv μ x) + (W.wind x μ : Fin 4 → ℤ)) := by rw [W.back_add]
    rw [wave_add, wave_add, hQ q.1 q.2 _ (W.wind x μ).2, mul_one] at h1
    exact h1.symm
  have horth : ∀ q q' : Q, ∑ x, star (F x q) * F x q' =
      if q = q' then (Fintype.card V : ℂ) else 0 := by
    intro q q'
    by_cases h : q = q'
    · subst h
      have h1 : ∀ x, star (F x q) * F x q = 1 := fun x ↦ star_wave_mul q.1 (W.back x)
      rw [ite_eq_left (rfl : q = q), Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right h]
      obtain ⟨μ, hμ⟩ := exists_stepOf_ne (fun h1 : q.1 = q'.1 ↦ h (Subtype.ext h1))
      have h2 : ∑ x, star (F (mv μ x) q) * F (mv μ x) q' = ∑ x, star (F x q) * F x q' :=
        W.sum_mv μ (fun x ↦ star (F x q) * F x q')
      have h3 : ∀ x, star (F (mv μ x) q) * F (mv μ x) q' =
          (star (stepOf q.1 μ) * stepOf q'.1 μ) * (star (F x q) * F x q') := fun x ↦ by
        rw [hstep, hstep, star_mul']; ring
      rw [Finset.sum_congr rfl fun x _ ↦ h3 x, ← Finset.mul_sum] at h2
      have h4 : star (stepOf q.1 μ) * stepOf q'.1 μ ≠ 1 := by
        intro h5
        apply hμ
        have h6 : star (stepOf q.1 μ) * stepOf q.1 μ = 1 := star_wave_mul _ _
        exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h6) (h6.trans h5.symm)
      have h8 : (star (stepOf q.1 μ) * stepOf q'.1 μ - 1) * ∑ x, star (F x q) * F x q' = 0 := by
        rw [sub_mul, h2, one_mul, sub_self]
      exact (mul_eq_zero.mp h8).resolve_left (sub_ne_zero.mpr h4)
  let G : Matrix (V × Fin 4) V ℂ := (grad mv).map Complex.ofReal
  let O : Matrix Unit V ℂ := (ones V).map Complex.ofReal
  have hG : ∀ x μ q, (G * F) (x, μ) q = (stepOf q.1 μ - 1) * F x q := by
    intro x μ q
    rw [Matrix.mul_apply]
    have h1 : ∀ y, G (x, μ) y * F y q = (if y = mv μ x then F y q else 0) -
        (if y = x then F y q else 0) := fun y ↦ by
      have h2 : G (x, μ) y = (if y = mv μ x then 1 else 0) - (if y = x then 1 else 0) := by
        have h3 : G (x, μ) y = ((dif mv μ x y : ℝ) : ℂ) := rfl
        rw [h3, dif_apply, Complex.ofReal_sub, apply_ite Complex.ofReal, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero]
      rw [h2, sub_mul, ite_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), hstep]
    ring
  have hsum : ∀ q : Q, ∑ x, F x q = if q.1 = 0 then (Fintype.card V : ℂ) else 0 := by
    intro q
    have h1 := horth ⟨0, h0⟩ q
    have h2 : ∀ x, star (F x ⟨0, h0⟩) * F x q = F x q := fun x ↦ by
      have h3 : F x ⟨0, h0⟩ = 1 := wave_const (W.back x)
      rw [h3, star_one, one_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ h2 x] at h1
    rw [h1]
    by_cases h4 : q.1 = 0
    · have h5 : (⟨0, h0⟩ : Q) = q := Subtype.ext h4.symm
      rw [ite_eq_left h4, ite_eq_left h5]
    · have h5 : ¬(⟨0, h0⟩ : Q) = q := fun h ↦ h4 (congrArg Subtype.val h).symm
      rw [ite_eq_right h4, ite_eq_right h5]
  have hO : ∀ u q, (O * F) u q = if q.1 = 0 then (Fintype.card V : ℂ) else 0 := by
    intro u q
    rw [← hsum q, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((1 : ℝ) : ℂ) * F x q = F x q
    rw [Complex.ofReal_one, one_mul]
  let D : Q → ℂ := fun q ↦ ((level N q.1 : ℝ) : ℂ) + if q.1 = 0 then (Fintype.card V : ℂ) else 0
  let M : Matrix V V ℂ := (lap mv + (ones V)ᵀ * ones V).map Complex.ofReal
  have hM : M = Gᴴ * G + Oᴴ * O := by
    ext x y
    simp only [M, G, O, lap, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  have hform : Fᴴ * M * F = (Fintype.card V : ℂ) • Matrix.diagonal D := by
    have h1 : Fᴴ * M * F = (G * F)ᴴ * (G * F) + (O * F)ᴴ * (O * F) := by
      rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h1]
    ext q q'
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : ∀ μ, ∑ x, (G * F)ᴴ q (x, μ) * (G * F) (x, μ) q' =
        (star (stepOf q.1 μ - 1) * (stepOf q'.1 μ - 1)) * ∑ x, star (F x q) * F x q' := by
      intro μ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.conjTranspose_apply, hG, hG, star_mul']
      ring
    rw [Finset.sum_congr rfl fun μ _ ↦ h2 μ, ← Finset.sum_mul, horth]
    have h3 : ∑ u, (O * F)ᴴ q u * (O * F) u q' =
        star (if q.1 = 0 then (Fintype.card V : ℂ) else 0) *
          (if q'.1 = 0 then (Fintype.card V : ℂ) else 0) := by
      rw [Fintype.sum_unique, Matrix.conjTranspose_apply, hO, hO]
    rw [h3]
    by_cases h : q = q'
    · subst h
      rw [ite_eq_left (rfl : q = q), ite_eq_left (rfl : q = q), sum_stepOf]
      simp only [D, smul_eq_mul]
      by_cases h4 : q.1 = 0
      · rw [ite_eq_left h4, star_natCast]; ring
      · rw [ite_eq_right h4, star_zero]; ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_add, smul_zero]
      by_cases h4 : q.1 = 0
      · have h5 : q'.1 ≠ 0 := fun h6 ↦ h (Subtype.ext (h4.trans h6.symm))
        rw [ite_eq_right h5, mul_zero]
      · rw [ite_eq_right h4, star_zero, zero_mul]
  let Fi : Matrix Q V ℂ := (Fintype.card V : ℂ)⁻¹ • Fᴴ
  have hFi : Fi * F = 1 := by
    have h1 : Fi * F = (Fintype.card V : ℂ)⁻¹ • (Fᴴ * F) := Matrix.smul_mul _ _ _
    rw [h1]
    ext q q'
    have h2 : ∑ x, Fᴴ q x * F x q' = if q = q' then (Fintype.card V : ℂ) else 0 := horth q q'
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, h2, smul_eq_mul]
    by_cases h : q = q'
    · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ hv]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hcQ : Fintype.card Q = Fintype.card V := by rw [Fintype.card_coe, hcard]
  have hFi' : F * Fi = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcQ)).mp hFi
  have hdet : M.det = ∏ q : Q, D q := by
    have h1 : (Fi * (M * F)).det = ((M * F) * Fi).det := Matrix.det_comm' hFi hFi'
    have h2 : Fi * (M * F) = Matrix.diagonal D := by
      have h3 : Fi * (M * F) = (Fintype.card V : ℂ)⁻¹ • (Fᴴ * M * F) := by
        simp only [Fi, Matrix.smul_mul, Matrix.mul_assoc]
      rw [h3, hform, smul_smul, inv_mul_cancel₀ hv, one_smul]
    rw [h2, Matrix.det_diagonal, Matrix.mul_assoc, hFi', Matrix.mul_one] at h1
    exact h1.symm
  have hprod : ∏ q : Q, D q =
      (((Fintype.card V : ℝ) * ∏ q ∈ Q.erase 0, level N q : ℝ) : ℂ) := by
    let D' : Wave N → ℂ := fun q ↦
      ((level N q : ℝ) : ℂ) + if q = 0 then (Fintype.card V : ℂ) else 0
    have h1 : ∏ q : Q, D q = ∏ q ∈ Q, D' q := Finset.prod_coe_sort Q D'
    rw [h1, ← Finset.mul_prod_erase Q D' h0]
    have h2 : D' 0 = (Fintype.card V : ℂ) := by
      have h3 : level N (0 : Wave N) = 0 := by simp [level]
      simp only [D', h3, Complex.ofReal_zero, zero_add, ite_true]
    have h4 : ∏ q ∈ Q.erase 0, D' q = ∏ q ∈ Q.erase 0, ((level N q : ℝ) : ℂ) := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp only [D', (Finset.mem_erase.mp hq).1, ite_false, add_zero]
    rw [h2, h4, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_natCast]
  have hreal : (lap mv + (ones V)ᵀ * ones V).det =
      (Fintype.card V : ℝ) * ∏ q ∈ Q.erase 0, level N q := by
    have h1 : (((lap mv + (ones V)ᵀ * ones V).det : ℝ) : ℂ) = M.det :=
      Complex.ofRealHom.map_det (lap mv + (ones V)ᵀ * ones V)
    rw [hdet, hprod] at h1
    exact Complex.ofReal_injective h1
  rw [Walk.det_lap_add_ones (W.place 0)] at hreal
  exact mul_left_cancel₀ hvr hreal

end Levels

/-! ## A box, its doubles and the box doubled in every direction -/

section Boxes

/-- The walks that come home in the double `f` of the box with the sides `N`; for `f = 0` in the box
itself. -/
def homeOf (N : Fin 4 → ℕ) (f : Fin 4 → ZMod 2) : Submodule ℤ (Fin 4 → ℤ) where
  carrier := {l | ∃ q : Fin 4 → ℤ, (∀ μ, l μ = N μ * q μ) ∧
    ∑ μ, f μ * ((q μ : ℤ) : ZMod 2) = 0}
  zero_mem' := ⟨0, fun μ ↦ by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨q, hq, h0⟩ ⟨q', hq', h0'⟩
    refine ⟨q + q', fun μ ↦ by rw [Pi.add_apply, hq, hq', Pi.add_apply, mul_add], ?_⟩
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, h0, h0', add_zero]
  smul_mem' := by
    rintro c a ⟨q, hq, h0⟩
    refine ⟨c • q, fun μ ↦ ?_, ?_⟩
    · change c * a μ = (N μ : ℤ) * (c * q μ)
      rw [hq μ]; ring
    · have h1 : ∀ μ, f μ * (((c • q) μ : ℤ) : ZMod 2) =
          (c : ZMod 2) * (f μ * ((q μ : ℤ) : ZMod 2)) := fun μ ↦ by
        change f μ * ((c * q μ : ℤ) : ZMod 2) = _
        rw [Int.cast_mul]; ring
      rw [Finset.sum_congr rfl fun μ _ ↦ h1 μ, ← Finset.mul_sum, h0, mul_zero]

/-- The walks of a double of a box. -/
def crossedWalk (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {f : Fin 4 → ZMod 2} (hf : f ≠ 0) :
    Walk (crossed N f) where
  place := reachCrossed N f
  onto := reachCrossed_surjective N f hf
  step := fun μ w ↦ reachCrossed_step N f μ w
  home := homeOf N f
  same := fun w w' ↦ (reachCrossed_eq_iff N f w w').trans Iff.rfl

/-- The walks of a straight box. -/
def straightWalk (M : Fin 4 → ℕ) : Walk (fun μ (x : Site4D M) ↦ shiftSite4D x μ) where
  place := fun w μ ↦ ((w μ : ℤ) : ZMod (M μ))
  onto := fun x ↦ by
    have hx : ∀ μ, ∃ c : ℤ, ((c : ℤ) : ZMod (M μ)) = x μ := fun μ ↦ ZMod.intCast_surjective (x μ)
    choose c hc using hx
    exact ⟨c, funext hc⟩
  step := fun μ w ↦ by
    funext κ
    simp only [shiftSite4D]
    by_cases hκ : κ = μ
    · subst hκ; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hκ]
      change ((w κ + (Pi.single μ 1 : Fin 4 → ℤ) κ : ℤ) : ZMod (M κ)) = ((w κ : ℤ) : ZMod (M κ))
      rw [Pi.single_eq_of_ne hκ, add_zero]
  home := homeOf M 0
  same := fun w w' ↦ by
    constructor
    · intro h
      have h3 : ∀ μ, ∃ c : ℤ, w μ - w' μ = M μ * c := fun μ ↦ by
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h μ)
        exact ⟨-c, by linarith⟩
      choose q hq using h3
      exact ⟨q, hq, by simp⟩
    · rintro ⟨q, hq, _⟩
      funext μ
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h1 : w μ - w' μ = M μ * q μ := hq μ
      exact ⟨-q μ, by linarith⟩

variable {N : Fin 4 → ℕ} [∀ i, NeZero (2 * N i)]

/-- A wave that fits into the double `f` comes back to itself along every walk that comes home. -/
lemma wave_of_home {f : Fin 4 → ZMod 2} (q : Wave N) (h : fits f (sign N q)) (l : Fin 4 → ℤ)
    (hl : l ∈ homeOf N f) : wave N q l = 1 := by
  obtain ⟨m, hm, h0⟩ := hl
  have h1 : l = fun i ↦ (0 : Fin 4 → ℤ) i + N i * m i := funext fun i ↦ by
    rw [hm i, Pi.zero_apply, zero_add]
  have h2 : ch f (par m) = 1 := (ch_eq_one_iff f (par m)).mpr h0
  rw [h1, wave_round, h (par m) h2, Complex.ofReal_one, one_mul, wave_at_zero]

/-- Every wave comes back to itself along the walks round the doubled sides. -/
lemma wave_of_home_double (q : Wave N) (l : Fin 4 → ℤ)
    (hl : l ∈ homeOf (fun μ ↦ 2 * N μ) 0) : wave N q l = 1 := by
  obtain ⟨m, hm, _⟩ := hl
  have h1 : l = fun i ↦ (0 : Fin 4 → ℤ) i + N i * (2 * m i) := funext fun i ↦ by
    rw [hm i, Pi.zero_apply, zero_add]; push_cast; ring
  have h2 : par (fun i ↦ 2 * m i) = 0 := by
    funext i
    have h3 : (2 : ZMod 2) = 0 := by decide
    simp only [par, Int.cast_mul, Int.cast_ofNat, h3, zero_mul, Pi.zero_apply]
  rw [h1, wave_round N q 0 (fun i ↦ 2 * m i), h2, ch_zero_right, Complex.ofReal_one, one_mul,
    wave_at_zero]

/-- Modulo `2 M` there are `M` numbers of each parity. -/
lemma card_parity (M : ℕ) [NeZero (2 * M)] (c : ZMod 2) :
    (Finset.univ.filter fun a : ZMod (2 * M) ↦ ((a.val : ℕ) : ZMod 2) = c).card = M := by
  let φ : ZMod (2 * M) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 M) (ZMod 2)
  have hφ : ∀ a : ZMod (2 * M), ((a.val : ℕ) : ZMod 2) = φ a := fun a ↦ ZMod.natCast_val a
  let s : ZMod 2 → Finset (ZMod (2 * M)) := fun c ↦ Finset.univ.filter fun a ↦ φ a = c
  have h1 : ∀ c, (s c).card = (s (c + 1)).card := fun c ↦
    Finset.card_equiv (Equiv.addRight (1 : ZMod (2 * M))) fun a ↦ by
      simp [s, map_add, map_one]
  have h2 : ∑ c, (s c).card = 2 * M := by
    have h3 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, ZMod.card] at h3
    exact h3.symm
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h4 : ∑ c, (s c).card = (s 0).card + (s 1).card := by
    rw [huniv, Finset.sum_pair (by decide)]
  have h5 := h1 0
  rw [zero_add] at h5
  have h6 : (Finset.univ.filter fun a : ZMod (2 * M) ↦ ((a.val : ℕ) : ZMod 2) = c) = s c :=
    Finset.filter_congr fun a _ ↦ by rw [hφ]
  rw [h6]
  rcases zmod2_cases c with h | h <;> rw [h] <;> omega

/-- There are as many waves of each pattern as the box has places. -/
lemma card_sign (f : Fin 4 → ZMod 2) :
    (Finset.univ.filter fun q : Wave N ↦ sign N q = f).card = ∏ i, N i := by
  have h : (Finset.univ.filter fun q : Wave N ↦ sign N q = f) =
      Fintype.piFinset fun i ↦ Finset.univ.filter fun a : ZMod (2 * N i) ↦
        ((a.val : ℕ) : ZMod 2) = f i := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact funext_iff
  rw [h, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ card_parity (N i) (f i)

open Classical in
/-- The waves that fit into the double `f`, the constant wave among them. -/
def wavesFit (N : Fin 4 → ℕ) [∀ i, NeZero (2 * N i)] (f : Fin 4 → ZMod 2) : Finset (Wave N) :=
  Finset.univ.filter fun q ↦ fits f (sign N q)

lemma mem_wavesFit {f : Fin 4 → ZMod 2} {q : Wave N} :
    q ∈ wavesFit N f ↔ fits f (sign N q) := by
  classical
  unfold wavesFit
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ q, h⟩⟩

lemma zero_mem_wavesFit (f : Fin 4 → ZMod 2) : (0 : Wave N) ∈ wavesFit N f := by
  rw [mem_wavesFit, sign_zero]
  intro m _
  rw [ch_symm, ch_zero_right]

lemma erase_wavesFit (f : Fin 4 → ZMod 2) :
    (wavesFit N f).erase 0 = wavesOf N f := by
  classical
  ext q
  rw [Finset.mem_erase, mem_wavesFit]
  unfold wavesOf
  rw [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h ↦ ⟨⟨h.1, Finset.mem_univ q⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- **AS MANY WAVES AS PLACES:** the box itself has as many waves as places, and each of its doubles
twice as many. -/
theorem card_wavesFit (f : Fin 4 → ZMod 2) :
    (wavesFit N f).card = if f = 0 then ∏ i, N i else 2 * ∏ i, N i := by
  classical
  by_cases hf : f = 0
  · rw [ite_eq_left hf, ← card_sign (N := N) 0]
    congr 1
    ext q
    rw [mem_wavesFit, hf, fits_zero_iff, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ q, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right hf]
    have h1 : wavesFit N f = (Finset.univ.filter fun q : Wave N ↦ sign N q = 0) ∪
        (Finset.univ.filter fun q : Wave N ↦ sign N q = f) := by
      ext q
      rw [mem_wavesFit, fits_iff hf, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    rw [h1, Finset.card_union_of_disjoint, card_sign, card_sign, two_mul]
    rw [Finset.disjoint_left]
    intro q h2 h3
    exact hf ((Finset.mem_filter.mp h3).2.symm.trans (Finset.mem_filter.mp h2).2)

end Boxes

/-! ## The total of light at small charge -/

section Total

variable {V : Type*} [Fintype V]

/-- **THE TOTAL OF LIGHT** on places with four moves, at the setting `β`: the integral over all link
fields with values in the circle of `exp (- β ∑ (1 - Re U_p))`. -/
def lightTotal (mv : Fin 4 → V → V) (β : ℝ) : ℝ :=
  ∫ U : V × Fin 4 → Circle, Real.exp (-(β * ∑ p : V × Plane,
    (1 - ((FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2 : Circle) : ℂ).re)))
      ∂(Measure.pi fun _ ↦ probHaar Circle)

omit [Fintype V] in
lemma continuous_re_hol (mv : Fin 4 → V → V) (x : V) (μ ν : Fin 4) :
    Continuous fun U : V × Fin 4 → Circle ↦
      ((FifteenDoubles4D.hol mv U x μ ν : Circle) : ℂ).re := by
  refine continuous_re_circle.comp ?_
  have h : ∀ e : V × Fin 4, Continuous fun U : V × Fin 4 → Circle ↦ U e := fun e ↦
    continuous_apply e
  exact (((h (x, μ)).mul (h (mv μ x, ν))).mul (h (mv ν x, μ)).inv).mul (h (x, ν)).inv

lemma continuous_lightWeight (mv : Fin 4 → V → V) (β : ℝ) :
    Continuous fun U : V × Fin 4 → Circle ↦ Real.exp (-(β * ∑ p : V × Plane,
      (1 - ((FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2 : Circle) : ℂ).re))) :=
  Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    continuous_const.sub (continuous_re_hol mv p.1 p.2.1.1 p.2.1.2))).neg)

lemma lightTotal_pos (mv : Fin 4 → V → V) (β : ℝ) : 0 < lightTotal mv β :=
  integral_exp_pos ((continuous_lightWeight mv β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

variable [DecidableEq V]

/-- The product round a square is the homomorphism of tori of the curl. -/
lemma torusHom_curlMat (mv : Fin 4 → V → V) (U : V × Fin 4 → Circle) (p : V × Plane) :
    torusHom (curlMat mv) U p = FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2 := by
  have h1 : ∀ (a : V × Fin 4), ∏ e, U e ^ (if e = a then (1 : ℤ) else 0) = U a := fun a ↦ by
    rw [Finset.prod_eq_single a]
    · rw [ite_eq_left rfl, zpow_one]
    · intro e _ he
      rw [ite_eq_right he, zpow_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  unfold torusHom curlMat FifteenDoubles4D.hol
  simp only [_root_.zpow_sub, _root_.zpow_add, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h1]

/-- **THE TOTAL OF LIGHT AT SMALL CHARGE.** For a box of `v` places, of whatever sides and however
it is closed, `(√(2 π) r) ^ (3 v - 3)` times the total of light at the setting `r²` goes to `√v / T`
as `r` grows; `T` is the determinant of the Laplacian of the places with a root. -/
theorem tendsto_lightTotal {mv : Fin 4 → V → V} (W : Walk mv) {T : ℝ} (hT0 : 0 < T)
    (hT : (rooted mv (W.place 0)).det = T) :
    Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ (3 * Fintype.card V - 3) *
      lightTotal mv (r ^ 2)) atTop (𝓝 (Real.sqrt (Fintype.card V) / T)) := by
  obtain ⟨m, B, P, S, hD, hS, hB, hm, hdet⟩ := W.flux_lattice
  obtain ⟨hg0, hlim⟩ := tendsto_torus_integral hD hS hB
  have h1 : 1 / Real.sqrt (gram B).det = Real.sqrt (Fintype.card V) / T := by
    rw [hT] at hdet
    have h2 : Real.sqrt (gram B).det * Real.sqrt (Fintype.card V) = T := by
      rw [← Real.sqrt_mul hg0.le, hdet, Real.sqrt_sq hT0.le]
    have h3 : Real.sqrt (gram B).det ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
    rw [div_eq_div_iff h3 hT0.ne', one_mul, mul_comm, h2]
  rw [h1, Fintype.card_fin] at hlim
  have h4 : 3 * Fintype.card V - 3 = m := by omega
  rw [h4]
  refine hlim.congr fun r ↦ ?_
  congr 1
  unfold lightTotal
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  simp only [torusHom_curlMat]

end Total

/-! ## The wave of light, whole -/

section Whole

/-- The circle as a representation of itself. -/
def lightRep : ContUnitaryRep Circle 1 where
  ρ := fun z ↦ Matrix.diagonal fun _ ↦ (z : ℂ)
  ρ_one := by simp
  ρ_mul := fun z w ↦ by simp
  ρ_unitary := fun z ↦ by
    change (Matrix.diagonal fun _ : Fin 1 ↦ (z : ℂ)) *
      (Matrix.diagonal fun _ : Fin 1 ↦ (z : ℂ))ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  ρ_cont := fun i j ↦ by
    have h : ∀ z : Circle, (Matrix.diagonal fun _ : Fin 1 ↦ (z : ℂ)) i j = (z : ℂ) := fun z ↦ by
      rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]
    simp_rw [h]
    exact continuous_subtype_val

lemma charPlaq_lightRep (z : Circle) : charPlaq Circle lightRep z = (z : ℂ).re := by
  simp [charPlaq, ContUnitaryRep.char, lightRep, Matrix.trace]

variable {V : Type*} [Fintype V]

/-- **THE WAVE OF LIGHT, WHOLE.** As the degree of the cut-off grows the total of a box with the
wave of light goes to `exp (18 β v)` times the total of light. -/
theorem tendsto_total_light (mv : Fin 4 → V → V) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun K : ℕ ↦ total Circle lightRep β K mv) atTop
      (𝓝 (Real.exp (18 * β * Fintype.card V) * lightTotal mv β)) := by
  have hcard : (Fintype.card (V × Plane) : ℝ) = 6 * Fintype.card V := by
    have h1 : Fintype.card Plane = 6 := by decide
    rw [Fintype.card_prod, h1]; push_cast; ring
  unfold total lightTotal
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ (Real.exp (β * (2 * ((1 : ℕ) : ℝ) + 1))) ^ Fintype.card (V × Plane)) ?_
    (integrable_const _) ?_ ?_
  · exact fun K ↦ (continuous_boxWeight Circle lightRep β K mv).aestronglyMeasurable
  · intro K
    refine Eventually.of_forall fun U ↦ ?_
    have h0 : ∀ p : V × Plane,
        0 ≤ wPoly Circle lightRep β K (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2) :=
      fun p ↦ zero_le_one.trans (wPoly_bounds Circle lightRep hβ K _).1
    unfold boxWeight
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ ↦ h0 p), ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun p _ ↦ h0 p) fun p _ ↦
      (wPoly_bounds Circle lightRep hβ K _).2
  · refine Eventually.of_forall fun U ↦ ?_
    have h1 : Tendsto (fun K : ℕ ↦ boxWeight Circle lightRep β K mv U) atTop
        (𝓝 (∏ p : V × Plane, Real.exp (β * shiftedChar Circle lightRep
          (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2)))) := by
      unfold boxWeight
      exact tendsto_finsetProd _ fun p _ ↦ tendsto_wPoly Circle lightRep β _
    have h2 : ∏ p : V × Plane, Real.exp (β * shiftedChar Circle lightRep
        (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2)) = Real.exp (18 * β * Fintype.card V) *
          Real.exp (-(β * ∑ p : V × Plane,
            (1 - ((FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2 : Circle) : ℂ).re))) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      have h3 : ∀ p : V × Plane,
          β * shiftedChar Circle lightRep (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2) =
          3 * β - β * (1 - ((FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2 : Circle) : ℂ).re) := by
        intro p
        unfold shiftedChar
        rw [charPlaq_lightRep]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun p _ ↦ h3 p, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      ring
    rw [h2] at h1
    exact h1

end Whole

/-! ## The crossing number of light -/

section Crossing

variable (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)]

/-- The crossing number of a box in the wave of light, taken whole, at the setting `β`. -/
def lightNumber (β : ℝ) : ℝ :=
  (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), lightTotal (crossed N f) β) /
    (lightTotal (fun μ (x : Site4D N) ↦ shiftSite4D x μ) β ^ 14 *
      lightTotal (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) β)

omit [∀ μ, NeZero (2 * N μ)] in
lemma card_crossed : (Fintype.card (Site4D N × ZMod 2) : ℝ) = 2 * Fintype.card (Site4D N) := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

omit [∀ μ, NeZero (2 * N μ)] in
lemma card_site : Fintype.card (Site4D N) = ∏ i, N i := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)

omit [∀ μ, NeZero (N μ)] in
lemma card_double :
    Fintype.card (Site4D fun μ ↦ 2 * N μ) = 16 * ∏ i, N i := by
  have h : (2 : ℕ) ^ 4 = 16 := by norm_num
  rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ ↦ ZMod.card (2 * N i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h]

/-- A constant for each total drops out of a crossing number when the constants balance. -/
lemma ratio_of_scaled {ι : Type*} (s : Finset ι) (hs : s.card = 15) (z : ι → ℝ) {p q w a b : ℝ}
    (h : p ^ 15 = q ^ 14 * w) (h0 : q ^ 14 * w ≠ 0) :
    (∏ f ∈ s, p * z f) / ((q * a) ^ 14 * (w * b)) = (∏ f ∈ s, z f) / (a ^ 14 * b) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, hs, h, mul_pow q a 14,
    mul_mul_mul_comm (q ^ 14)]
  exact mul_div_mul_left _ _ h0

/-- With the degree of the cut-off to infinity the crossing number of a box in the wave of light is
`lightNumber`: the constants of the wave drop out, `15 · 36 = 14 · 18 + 288`. -/
theorem tendsto_crossingNumber_light {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun K : ℕ ↦ crossingNumber Circle lightRep β K N) atTop (𝓝 (lightNumber N β)) := by
  set v : ℝ := (Fintype.card (Site4D N) : ℝ) with hv
  have h1 : Tendsto (fun K : ℕ ↦ ∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      crossedTotal Circle lightRep β K N f) atTop
      (𝓝 (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        (Real.exp (36 * β * v) * lightTotal (crossed N f) β))) := by
    refine tendsto_finsetProd _ fun f _ ↦ ?_
    have h2 := tendsto_total_light (crossed N f) hβ
    rw [card_crossed N, show 18 * β * (2 * (Fintype.card (Site4D N) : ℝ)) = 36 * β * v by
      rw [hv]; ring] at h2
    exact h2
  have h3 : Tendsto (fun K : ℕ ↦ polyPartition4D Circle lightRep β K N) atTop
      (𝓝 (Real.exp (18 * β * v) * lightTotal (fun μ (x : Site4D N) ↦ shiftSite4D x μ) β)) :=
    tendsto_total_light (fun μ (x : Site4D N) ↦ shiftSite4D x μ) hβ
  have h4 : Tendsto (fun K : ℕ ↦ polyPartition4D Circle lightRep β K (fun μ ↦ 2 * N μ)) atTop
      (𝓝 (Real.exp (288 * β * v) *
        lightTotal (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) β)) := by
    have h5 := tendsto_total_light (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) hβ
    have h6 : 18 * β * (Fintype.card (Site4D fun μ ↦ 2 * N μ) : ℝ) = 288 * β * v := by
      rw [card_double, hv, card_site]; push_cast; ring
    rw [h6] at h5
    exact h5
  have hne : (Real.exp (18 * β * v) *
      lightTotal (fun μ (x : Site4D N) ↦ shiftSite4D x μ) β) ^ 14 * (Real.exp (288 * β * v) *
        lightTotal (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) β) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Real.exp_pos _).ne' (lightTotal_pos _ _).ne'))
      (mul_ne_zero (Real.exp_pos _).ne' (lightTotal_pos _ _).ne')
  have h7 := h1.div ((h3.pow 14).mul h4) hne
  have h8 : (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        (Real.exp (36 * β * v) * lightTotal (crossed N f) β)) /
      ((Real.exp (18 * β * v) *
        lightTotal (fun μ (x : Site4D N) ↦ shiftSite4D x μ) β) ^ 14 * (Real.exp (288 * β * v) *
          lightTotal (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) β)) =
      lightNumber N β := by
    unfold lightNumber
    have h9 : (Finset.univ.erase (0 : Fin 4 → ZMod 2)).card = 15 := fifteen
    have h10 : Real.exp (36 * β * v) ^ 15 =
        Real.exp (18 * β * v) ^ 14 * Real.exp (288 * β * v) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, h9, h10,
      mul_pow (Real.exp (18 * β * v)) _ 14]
    have h11 : Real.exp (18 * β * v) ^ 14 * Real.exp (288 * β * v) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (Real.exp_pos _).ne'
    rw [mul_mul_mul_comm (Real.exp (18 * β * v) ^ 14)]
    exact mul_div_mul_left _ _ h11
  rw [h8] at h7
  exact h7

/-- **THE CROSSING NUMBER OF LIGHT AT SMALL CHARGE,** in the settings `r²`. -/
theorem tendsto_lightNumber_sq :
    Tendsto (fun r : ℝ ↦ lightNumber N (r ^ 2)) atTop (𝓝 (2 ^ ((11 : ℝ) / 2))) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card (Site4D N) := ⟨_, rfl⟩
  have hprodN : n = ∏ i, N i := hn.trans (card_site N)
  have hn1 : 1 ≤ n := by rw [hn]; exact Fintype.card_pos
  have hv0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  -- the constants of the boxes
  have hlev : ∀ s : Finset (Wave N), (∀ q ∈ s, q ≠ 0) → 0 < ∏ q ∈ s, level N q :=
    fun s hs ↦ Finset.prod_pos fun q hq ↦ level_pos N (hs q hq)
  have hTf : ∀ f : Fin 4 → ZMod 2, 0 < ∏ q ∈ wavesOf N f, level N q := fun f ↦
    hlev _ fun q hq ↦ ne_zero_of_mem_wavesOf N hq
  have hT2 : 0 < ∏ q ∈ Finset.univ.erase (0 : Wave N), level N q :=
    hlev _ fun q hq ↦ (Finset.mem_erase.mp hq).1
  -- the three kinds of boxes
  have hA : ∀ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
      Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ (6 * n - 3) *
        lightTotal (crossed N f) (r ^ 2)) atTop
        (𝓝 (Real.sqrt (2 * n) / ∏ q ∈ wavesOf N f, level N q)) := by
    intro f hf
    have hf0 : f ≠ 0 := (Finset.mem_erase.mp hf).1
    have hcv : Fintype.card (Site4D N × ZMod 2) = 2 * n := by
      rw [Fintype.card_prod, ZMod.card, hn, mul_comm]
    have h1 := det_rooted_eq_prod (crossedWalk N hf0) (wavesFit N f)
      (fun q hq l hl ↦ wave_of_home q (mem_wavesFit.mp hq) l hl) (zero_mem_wavesFit f)
      (by rw [card_wavesFit, ite_eq_right hf0, Fintype.card_prod, ZMod.card, card_site, mul_comm])
    rw [erase_wavesFit] at h1
    have h2 := tendsto_lightTotal (crossedWalk N hf0) (hTf f) h1
    rw [hcv] at h2
    have h3 : 3 * (2 * n) - 3 = 6 * n - 3 := by omega
    rw [h3] at h2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hB : Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ (3 * n - 3) *
      lightTotal (fun μ (x : Site4D N) ↦ shiftSite4D x μ) (r ^ 2)) atTop
      (𝓝 (Real.sqrt n / ∏ q ∈ wavesOf N 0, level N q)) := by
    have h1 := det_rooted_eq_prod (straightWalk N) (wavesFit N 0)
      (fun q hq l hl ↦ wave_of_home q (mem_wavesFit.mp hq) l hl) (zero_mem_wavesFit 0)
      (by rw [card_wavesFit, ite_eq_left (rfl : (0 : Fin 4 → ZMod 2) = 0), card_site])
    rw [erase_wavesFit] at h1
    have h2 := tendsto_lightTotal (straightWalk N) (hTf 0) h1
    rw [← hn] at h2
    exact h2
  have hC : Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi) * r) ^ (48 * n - 3) *
      lightTotal (fun μ (x : Site4D fun μ ↦ 2 * N μ) ↦ shiftSite4D x μ) (r ^ 2)) atTop
      (𝓝 (Real.sqrt (16 * n) / ∏ q ∈ Finset.univ.erase (0 : Wave N), level N q)) := by
    have hcv : Fintype.card (Site4D fun μ ↦ 2 * N μ) = 16 * n := by rw [card_double, hprodN]
    have h1 := det_rooted_eq_prod (straightWalk fun μ ↦ 2 * N μ) (Finset.univ : Finset (Wave N))
      (fun q _ l hl ↦ wave_of_home_double q l hl) (Finset.mem_univ _) Finset.card_univ
    have h2 := tendsto_lightTotal (straightWalk fun μ ↦ 2 * N μ) hT2 h1
    rw [hcv] at h2
    have h3 : 3 * (16 * n) - 3 = 48 * n - 3 := by omega
    rw [h3] at h2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hden : (Real.sqrt n / ∏ q ∈ wavesOf N 0, level N q) ^ 14 *
      (Real.sqrt (16 * n) / ∏ q ∈ Finset.univ.erase (0 : Wave N), level N q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero (Real.sqrt_pos.mpr hv0).ne' (hTf 0).ne'))
      (div_ne_zero (Real.sqrt_pos.mpr (mul_pos (by norm_num) hv0)).ne' hT2.ne')
  have hlim := (tendsto_finsetProd _ hA).div ((hB.pow 14).mul hC) hden
  have hval : (∏ f ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2),
        (Real.sqrt (2 * n) / ∏ q ∈ wavesOf N f, level N q)) /
      ((Real.sqrt n / ∏ q ∈ wavesOf N 0, level N q) ^ 14 *
        (Real.sqrt (16 * n) / ∏ q ∈ Finset.univ.erase (0 : Wave N), level N q)) =
      2 ^ ((11 : ℝ) / 2) := by
    have h1 := crossing_number_of_light (N := N) (V := (n : ℝ)) (c := 1) hv0 one_ne_zero
    simp only [mul_one, Finset.prod_inv_distrib, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h1
    exact h1
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hρ : Real.sqrt (2 * Real.pi) * r ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr Real.two_pi_pos) hr).ne'
  have h9 : (Finset.univ.erase (0 : Fin 4 → ZMod 2)).card = 15 := fifteen
  have hexp : (6 * n - 3) * 15 = (3 * n - 3) * 14 + (48 * n - 3) := by omega
  have h10 : ((Real.sqrt (2 * Real.pi) * r) ^ (6 * n - 3)) ^ 15 =
      ((Real.sqrt (2 * Real.pi) * r) ^ (3 * n - 3)) ^ 14 *
        (Real.sqrt (2 * Real.pi) * r) ^ (48 * n - 3) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, hexp]
  unfold lightNumber
  exact ratio_of_scaled _ h9 _ h10
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hρ)) (pow_ne_zero _ hρ))

/-- **THE CROSSING NUMBER OF LIGHT AT SMALL CHARGE.** For every box, of whatever sides: with the
wave of light taken whole the crossing number of the box is a number `c β`, and `c β` goes to
`2 ^ (11/2)` as `β` grows. -/
theorem crossing_number_of_light_at_small_charge :
    ∃ c : ℝ → ℝ, (∀ β : ℝ, 0 ≤ β →
        Tendsto (fun K : ℕ ↦ crossingNumber Circle lightRep β K N) atTop (𝓝 (c β))) ∧
      Tendsto c atTop (𝓝 (2 ^ ((11 : ℝ) / 2))) := by
  refine ⟨lightNumber N, fun β hβ ↦ tendsto_crossingNumber_light N hβ, ?_⟩
  refine ((tendsto_lightNumber_sq N).comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  simp only [Function.comp_apply, Real.sq_sqrt hβ]

end Crossing

end

end Aperanton.TotalOfLight4D
