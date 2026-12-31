import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Finite algebra for the two-link change of variables and the noisy
   Wilson interfaces. The probability estimates are in the paper. -/

set_option autoImplicit false
namespace Aperanton.ProjectedInterface4D
open Finset

theorem paired_dot (c u : ℝ) (hp : -1 ≤ c)
    (hu : 0 < u) (hv : u ≤ 1) :
    let t := u^2 * (1+c) - 1
    (-1) ≤ t ∧ t ≤ c ∧ u^2 * (1-c^2) ≤ 1-t^2 := by
  dsimp
  have ha : 0 ≤ 1+c := by linarith
  have hb : u^2 ≤ 1 := by nlinarith
  have hc := mul_le_mul_of_nonneg_right hb ha
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg u) ha], by linarith, ?_⟩
  have hd := mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hb)) (sq_nonneg (1+c))
  nlinarith

theorem reverse_circle {u b d s r a : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hd : 0 < d) (hs : 0 < s)
    (ha : a ≤ r * d / (b*s)) :
    b / (u^3*d) * a ≤ r / (u^3*s) := by
  apply le_trans (mul_le_mul_of_nonneg_left ha (by positivity))
  apply le_of_eq
  field_simp

theorem face_floor {p k c : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    (push : c * (1-p) ≤ k * p) :
    c / (k+c) ≤ p := by
  apply (div_le_iff₀ (by positivity : 0 < k+c)).2
  nlinarith

theorem weighted_prefix {R : ℕ} (m T w : ℕ → ℝ) (A : ℝ)
    (h0 : T 0 = w 0 * m 0)
    (step : ∀ i < R, T (i+1) = T i + w (i+1) * (m (i+1) - m i))
    (hw : ∀ i < R, 0 < w (i+1) ∧ w (i+1) ≤ w i)
    (bound : ∀ i ≤ R, |T i| ≤ A) :
    |w R * m R| ≤ 2 * A := by
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (bound 0 (Nat.zero_le _))
  have aux : ∀ i ≤ R, |T i - w i * m i| ≤ A := by
    intro i
    induction i with
    | zero => intro _; rw [h0, sub_self, abs_zero]; exact hA
    | succ i ih =>
      intro hi
      have hlt : i < R := hi
      have hi' := Nat.le_of_lt hlt
      obtain ⟨hp,hle⟩ := hw i hlt
      have hwi := lt_of_lt_of_le hp hle
      have eq : w i * (T (i+1) - w (i+1) * m (i+1)) =
          w (i+1) * (T i - w i * m i) + (w i - w (i+1)) * T i := by
        rw [step i hlt]
        ring
      apply le_of_mul_le_mul_left _ hwi
      rw [← abs_of_pos hwi, ← abs_mul, eq]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_pos hwi]
      linarith [mul_le_mul_of_nonneg_left (ih hi') hp.le,
        mul_le_mul_of_nonneg_left (bound i hi') (sub_nonneg.mpr hle)]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (aux R le_rfl), abs_le.mp (bound R le_rfl)]

theorem signed_increment (p r a l k w lam : ℝ) :
    (1-r) * (lam * w * (k - (a-l)*p)) + r * (lam * w * (k + (a-l)*(1-p))) =
    lam * w * k + lam * (w*(a-l)) * (r-p) := by
  ring

theorem envelope {A b T : ℝ} (u : ℕ → ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hs : b ≤ 1/2) (h0 : u 0 ≤ T)
    (step : ∀ i < N, u (i+1) ≤ A + b * u i) :
    u N ≤ 2*A + b^N*T := by
  have aux : ∀ i ≤ N, u i ≤ 2*A + b^i*T := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero]; linarith
    | succ i ih =>
      intro hi
      have hlt : i < N := hi
      rw [pow_succ]
      linarith [step i hlt, mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hlt)) hb,
        mul_le_mul_of_nonneg_right hs hA]
  exact aux N le_rfl

/-- At base radius b the interface has 28h³+12h² links,
    h = 2b-1. The two forest pieces have 4h³ and h⁴-(h-1)⁴ links. -/
theorem separator_balance (h : ℤ) :
    28*h^3 + 12*h^2 =
      (4*h^3 + (h^4 - (h-1)^4)) + (20*h^3 + 18*h^2 - 4*h + 1) := by
  ring

/-- Exact remaining link count summed over radii R+1 through 2R.
    Four readings per copy per round are charged on these links. -/
theorem layer_count (R : ℕ) :
    (∑ j ∈ range R, (let h := 2*((R : ℤ)+(j : ℤ)+1)-1;
                      20*h^3 + 18*h^2 - 4*h + 1)) =
    600*(R : ℤ)^4 + 168*(R : ℤ)^3 - 72*(R : ℤ)^2 - 5*(R : ℤ) := by
  let F : ℤ → ℤ := fun x ↦ 40*x^4 + 24*x^3 - 24*x^2 - 5*x
  have key (j : ℕ) :
      (let h := 2*((R : ℤ)+(j : ℤ)+1)-1;
       20*h^3 + 18*h^2 - 4*h + 1) =
      F ((R : ℤ) + ((j+1 : ℕ) : ℤ)) - F ((R : ℤ)+(j : ℤ)) := by
    dsimp [F]
    ring
  simp_rw [key]
  rw [sum_range_sub (fun j : ℕ ↦ F ((R : ℤ)+(j : ℤ)))]
  dsimp [F]
  ring

end Aperanton.ProjectedInterface4D

#print axioms Aperanton.ProjectedInterface4D.paired_dot
#print axioms Aperanton.ProjectedInterface4D.reverse_circle
#print axioms Aperanton.ProjectedInterface4D.face_floor
#print axioms Aperanton.ProjectedInterface4D.weighted_prefix
#print axioms Aperanton.ProjectedInterface4D.signed_increment
#print axioms Aperanton.ProjectedInterface4D.envelope

#print axioms Aperanton.ProjectedInterface4D.separator_balance
#print axioms Aperanton.ProjectedInterface4D.layer_count
