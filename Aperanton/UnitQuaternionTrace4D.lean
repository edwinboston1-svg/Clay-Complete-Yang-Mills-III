import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unit quaternions and the real fundamental trace

The convention is the ordinary fundamental SU(2) trace, twice the scalar
coordinate. The group and the contraction identities are proved in coordinates.
-/

set_option autoImplicit false

namespace WilsonStrip

/-- The sphere of unit quaternions, with scalar coordinate `a`. -/
structure Link where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  unit : a^2 + b^2 + c^2 + d^2 = 1

namespace Link

theorem ext {x y : Link} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  congr

instance : One Link := ⟨⟨1, 0, 0, 0, by norm_num⟩⟩
instance : Inv Link := ⟨fun x => ⟨x.a, -x.b, -x.c, -x.d, by simpa using x.unit⟩⟩

instance : Mul Link where
  mul x y :=
    ⟨x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
     x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
     x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
     x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a, by
        calc
          _ = (x.a^2 + x.b^2 + x.c^2 + x.d^2) * (y.a^2 + y.b^2 + y.c^2 + y.d^2) := by ring
          _ = 1 := by rw [x.unit, y.unit, one_mul]⟩

theorem mul_a (x y : Link) : (x*y).a = x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d := rfl
theorem mul_b (x y : Link) : (x*y).b = x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c := rfl
theorem mul_c (x y : Link) : (x*y).c = x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b := rfl
theorem mul_d (x y : Link) : (x*y).d = x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a := rfl
theorem one_def : (1 : Link) = ⟨1,0,0,0,by norm_num⟩ := rfl
theorem inv_def (x : Link) : x⁻¹ = ⟨x.a,-x.b,-x.c,-x.d,by simpa using x.unit⟩ := rfl

instance : Group Link where
  mul_assoc x y z := by
    apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring
  one_mul x := by
    apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_def] <;> ring
  mul_one x := by
    apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_def] <;> ring
  inv_mul_cancel x := by
    apply ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_def, one_def]
    · convert x.unit using 1
      ring
    all_goals ring

def tr (x : Link) : ℝ := 2 * x.a

def i : Link := ⟨0, 1, 0, 0, by norm_num⟩
def j : Link := ⟨0, 0, 1, 0, by norm_num⟩
def k : Link := ⟨0, 0, 0, 1, by norm_num⟩

@[simp] theorem tr_one : tr 1 = 2 := by change 2 * (1 : ℝ) = 2; ring
@[simp] theorem tr_inv (x : Link) : tr x⁻¹ = tr x := rfl

theorem tr_swap (x y : Link) : tr (x*y) = tr (y*x) := by
  simp only [tr, mul_a]
  ring

theorem tr_conjugate (x y : Link) : tr (x*y*x⁻¹) = tr y := by
  rw [tr_swap, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The degree-two trace relation, derived from the unit equation. -/
theorem trace_sandwich (x r : Link) :
    tr (x * x * r) = tr x * tr (x * r) - tr r := by
  calc
    _ = tr x * tr (x * r) - tr r * (x.a^2 + x.b^2 + x.c^2 + x.d^2) := by
      simp only [tr, mul_a, mul_b, mul_c, mul_d]
      ring
    _ = _ := by rw [x.unit, mul_one]

/-- A four-term quadrature for the product of two matrix traces. -/
theorem four_translates (x r : Link) :
    tr x * tr (x*r) + tr (i*x) * tr (i*x*r) +
    tr (j*x) * tr (j*x*r) + tr (k*x) * tr (k*x*r) = 2 * tr r := by
  calc
    _ = 2 * tr r * (x.a^2 + x.b^2 + x.c^2 + x.d^2) := by
      simp only [tr, i, j, k, mul_a, mul_b, mul_c, mul_d]
      ring
    _ = _ := by rw [x.unit, mul_one]

/-- Left translations suffice, even when both words have a common fixed tail. -/
theorem translated_pair (x p q : Link) :
    tr (x*p) * tr (x*q) + tr (i*x*p) * tr (i*x*q) +
    tr (j*x*p) * tr (j*x*q) + tr (k*x*p) * tr (k*x*q) = 2 * tr (p⁻¹*q) := by
  simpa only [mul_assoc, mul_inv_cancel_left] using four_translates (x*p) (p⁻¹*q)

theorem translated_sandwich (x p q : Link) :
    tr (x*p*x*q) + tr (i*x*p*(i*x)*q) + tr (j*x*p*(j*x)*q) + tr (k*x*p*(k*x)*q)
      = -2 * tr (p⁻¹*q) := by
  have h (v : Link) : tr (v*p*v*q) = tr (v*p) * tr (v*q) - tr (p⁻¹*q) := by
    simpa only [mul_assoc, mul_inv_cancel_left] using trace_sandwich (v*p) (p⁻¹*q)
  rw [h, h, h, h]
  linarith only [translated_pair x p q]

end Link
end WilsonStrip
