/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

/-!
# First differences and the error of phase doubling

The three values are at the identity, a point in the closed
polydisk and its coordinatewise square. The product law retains
the second difference. All estimates use one common radius.
-/
namespace Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D

set_option autoImplicit false
noncomputable section

structure Control (ρ C : ℝ) (a x y : ℂ) : Prop where
  nonneg : 0 ≤ C
  base : ‖a‖ ≤ C
  point : ‖x‖ ≤ C
  squared : ‖y‖ ≤ C
  first : ‖x - a‖ ≤ C * ρ
  double : ‖y - a‖ ≤ 2 * C * ρ
  error : ‖y - 2 * x + a‖ ≤ C * ρ ^ 2

variable {ρ C D : ℝ} {a b x y u v : ℂ}

theorem constant_control (a : ℂ) (h : 0 ≤ ρ) : Control ρ ‖a‖ a a a := by
  refine ⟨norm_nonneg _, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · rw [sub_self, norm_zero]; positivity
  · rw [sub_self, norm_zero]; positivity
  · rw [show a - 2 * a + a = 0 by ring, norm_zero]; positivity

theorem coordinate_control (hx : ‖x‖ ≤ 1) (hr : ‖x - 1‖ ≤ ρ) :
    Control ρ 1 1 x (x ^ 2) := by
  refine ⟨zero_le_one, norm_one.le, hx, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx,
    by simpa using hr, ?_, ?_⟩
  · rw [show x ^ 2 - 1 = (x + 1) * (x - 1) by ring, norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
      hr (norm_nonneg _) (by norm_num)
  · rw [show x ^ 2 - 2 * x + 1 = (x - 1) ^ 2 by ring, norm_pow, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2

theorem Control.add (f : Control ρ C a x y) (g : Control ρ D b u v) :
    Control ρ (C+D) (a+b) (x+u) (y+v) := by
  refine ⟨add_nonneg f.nonneg g.nonneg,
    (norm_add_le _ _).trans (add_le_add f.base g.base),
    (norm_add_le _ _).trans (add_le_add f.point g.point),
    (norm_add_le _ _).trans (add_le_add f.squared g.squared), ?_, ?_, ?_⟩
  · rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add f.first g.first)
  · rw [add_sub_add_comm, mul_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add f.double g.double)
  · rw [show y+v-2*(x+u)+(a+b) = (y-2*x+a)+(v-2*u+b) by ring, add_mul]
    exact (norm_add_le _ _).trans (add_le_add f.error g.error)

theorem Control.neg (f : Control ρ C a x y) : Control ρ C (-a) (-x) (-y) := by
  refine ⟨f.nonneg, by simpa using f.base, by simpa using f.point, by simpa using f.squared,
    ?_, ?_, ?_⟩
  · rw [show -x - -a = -(x-a) by ring, norm_neg]; exact f.first
  · rw [show -y - -a = -(y-a) by ring, norm_neg]; exact f.double
  · rw [show -y - 2 * -x + -a = -(y-2*x+a) by ring, norm_neg]; exact f.error

theorem Control.conjugate (f : Control ρ C a x y) :
    Control ρ C (star a) (star x) (star y) := by
  refine ⟨f.nonneg, by simpa using f.base, by simpa using f.point, by simpa using f.squared,
    ?_, ?_, ?_⟩
  · rw [← star_sub, norm_star]; exact f.first
  · rw [← star_sub, norm_star]; exact f.double
  · rw [show star y - 2 * star x + star a = star (y - 2*x + a) by
      simp [mul_comm], norm_star]
    exact f.error

theorem Control.mul (f : Control ρ C a x y) (g : Control ρ D b u v) (hρ : 0 ≤ ρ) :
    Control ρ (8 * C * D) (a*b) (x*u) (y*v) := by
  have hC := f.nonneg
  have hD := g.nonneg
  have h : C * D ≤ 8 * C * D := by nlinarith
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul f.base g.base (norm_nonneg _) hC).trans h
  · rw [norm_mul]
    exact (mul_le_mul f.point g.point (norm_nonneg _) hC).trans h
  · rw [norm_mul]
    exact (mul_le_mul f.squared g.squared (norm_nonneg _) hC).trans h
  · rw [show x*u-a*b = (x-a)*u + a*(u-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul f.first g.point (norm_nonneg _) (by positivity))
      (mul_le_mul f.base g.first (norm_nonneg _) hC)).trans ?_
    nlinarith only [show 0 ≤ C * D * ρ by positivity]
  · rw [show y*v-a*b = (y-a)*v + a*(v-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul f.double g.squared (norm_nonneg _) (by positivity))
      (mul_le_mul f.base g.double (norm_nonneg _) hC)).trans ?_
    nlinarith only [show 0 ≤ C * D * ρ by positivity]
  · rw [show y*v-2*(x*u)+a*b =
        ((y-2*x+a)*b + a*(v-2*u+b)) + ((y-a)*(v-b) - 2*((x-a)*(u-b))) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_)
    simp only [norm_mul, Complex.norm_ofNat]
    refine (add_le_add (add_le_add
      (mul_le_mul f.error g.base (norm_nonneg _) (by positivity))
      (mul_le_mul f.base g.error (norm_nonneg _) hC))
      (add_le_add (mul_le_mul f.double g.double (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul f.first g.first (norm_nonneg _) (by positivity)) (by norm_num)))).trans_eq ?_
    ring

end
end Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D
