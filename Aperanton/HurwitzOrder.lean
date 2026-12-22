/-
  Aperanton/HurwitzOrder.lean

  THE HURWITZ ORDER, ITS SPHERES, AND THE SUM OF THE SIXTH HECKE POLYNOMIAL OVER A SPHERE OF `ℤ⁴`:
  module E of the thirty-fourth stake (Langlands page, section 75, staked at `60328daa43` before any line
  of this file).

  WHAT THIS FILE PROVES.
    HO0  `hurwitzOrder : Subring ℍ[ℚ]`, the quaternions `y + e (1 + i + j + k)/2`, `y ∈ ℤ⁴`, `e ∈ ℤ`.
    HO1  `hurwitzSphere n : Finset ℍ[ℚ]` with
         `mem_hurwitzSphere : α ∈ hurwitzSphere n ↔ α ∈ hurwitzOrder ∧ normSq α = n`;
         `card_hurwitzSphere_one : (hurwitzSphere 1).card = 24`.
    HO2  `sum_heckeSeq_hurwitzSphere`: the sum over `hurwitzSphere n` of `heckeSeq (2 re α) n 6` is the sum
         over the sphere `|x|² = 2n` of `ℤ⁴` of `heckeSeq (x₀ + x₁) n 6`.
    HO3  `sum_heckeSeq_sphere`: for every `N`, the sum over the sphere `|x|² = N` of
         `heckeSeq (x₀ + x₁) (N/2) 6` is `-sixCoeff N / 2`.
    HO4  `hurwitzTheta8Sum24_eq`: the sum of HO2 is the integer `hurwitzTheta8Sum24 n` of
         `JacquetLanglandsEight`.

  The road of HO2: `x ↦ ((x₀+x₁) + (x₁-x₀) i + (x₂+x₃) j + (x₃-x₂) k)/2` is a bijection from the points of
  `ℤ⁴` of even square norm to the order, halving the square norm.  The road of HO3: the sphere is stable
  under the change of sign of a coordinate and the exchange of two; the sum of a function over it is the
  sum of its mean over forty-eight of these maps; and the mean of the summand is zero as a polynomial.
  Textbook mathematics (Hurwitz 1896): W = 0.
-/
module

public import Mathlib
public import Aperanton.ThetaLattice
public import Aperanton.JacquetLanglandsEight

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.HurwitzOrder

open Finset Quaternion
open Aperanton.HeckeSatake Aperanton.ThetaLattice

noncomputable section

/-! ### HO0: the order -/

/-- The quaternion `y + e (1 + i + j + k)/2`. -/
def hw (y0 y1 y2 y3 e : ℤ) : ℍ[ℚ] :=
  QuaternionAlgebra.mk ((y0 : ℚ) + (e : ℚ) / 2) ((y1 : ℚ) + (e : ℚ) / 2)
    ((y2 : ℚ) + (e : ℚ) / 2) ((y3 : ℚ) + (e : ℚ) / 2)

theorem hw_re (y0 y1 y2 y3 e : ℤ) : (hw y0 y1 y2 y3 e).re = (y0 : ℚ) + (e : ℚ) / 2 := rfl
theorem hw_imI (y0 y1 y2 y3 e : ℤ) : (hw y0 y1 y2 y3 e).imI = (y1 : ℚ) + (e : ℚ) / 2 := rfl
theorem hw_imJ (y0 y1 y2 y3 e : ℤ) : (hw y0 y1 y2 y3 e).imJ = (y2 : ℚ) + (e : ℚ) / 2 := rfl
theorem hw_imK (y0 y1 y2 y3 e : ℤ) : (hw y0 y1 y2 y3 e).imK = (y3 : ℚ) + (e : ℚ) / 2 := rfl

/-- **HO0.** The Hurwitz order of the rational quaternions. -/
def hurwitzOrder : Subring ℍ[ℚ] where
  carrier := {α | ∃ y0 y1 y2 y3 e : ℤ, α = hw y0 y1 y2 y3 e}
  mul_mem' := by
    rintro _ _ ⟨a0, a1, a2, a3, e, rfl⟩ ⟨b0, b1, b2, b3, f, rfl⟩
    refine ⟨a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 - f * (a1 + a2 + a3) - e * (b1 + b2 + b3) - e * f,
      a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 - f * a3 - e * b2,
      a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 - f * a1 - e * b3,
      a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 - f * a2 - e * b1,
      f * (a0 + a1 + a2 + a3) + e * (b0 + b1 + b2 + b3) + e * f, ?_⟩
    ext
    · simp only [Quaternion.re_mul, hw_re, hw_imI, hw_imJ, hw_imK]
      push_cast
      ring
    · simp only [Quaternion.imI_mul, hw_re, hw_imI, hw_imJ, hw_imK]
      push_cast
      ring
    · simp only [Quaternion.imJ_mul, hw_re, hw_imI, hw_imJ, hw_imK]
      push_cast
      ring
    · simp only [Quaternion.imK_mul, hw_re, hw_imI, hw_imJ, hw_imK]
      push_cast
      ring
  one_mem' := ⟨1, 0, 0, 0, 0, by ext <;> simp [hw_re, hw_imI, hw_imJ, hw_imK]⟩
  add_mem' := by
    rintro _ _ ⟨a0, a1, a2, a3, e, rfl⟩ ⟨b0, b1, b2, b3, f, rfl⟩
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, e + f, ?_⟩
    ext
    · simp only [Quaternion.re_add, hw_re]
      push_cast
      ring
    · simp only [Quaternion.imI_add, hw_imI]
      push_cast
      ring
    · simp only [Quaternion.imJ_add, hw_imJ]
      push_cast
      ring
    · simp only [Quaternion.imK_add, hw_imK]
      push_cast
      ring
  zero_mem' := ⟨0, 0, 0, 0, 0, by ext <;> simp [hw_re, hw_imI, hw_imJ, hw_imK]⟩
  neg_mem' := by
    rintro _ ⟨a0, a1, a2, a3, e, rfl⟩
    refine ⟨-a0, -a1, -a2, -a3, -e, ?_⟩
    ext
    · simp only [Quaternion.re_neg, hw_re]
      push_cast
      ring
    · simp only [Quaternion.imI_neg, hw_imI]
      push_cast
      ring
    · simp only [Quaternion.imJ_neg, hw_imJ]
      push_cast
      ring
    · simp only [Quaternion.imK_neg, hw_imK]
      push_cast
      ring

theorem mem_hurwitzOrder {α : ℍ[ℚ]} :
    α ∈ hurwitzOrder ↔ ∃ y0 y1 y2 y3 e : ℤ, α = hw y0 y1 y2 y3 e := Iff.rfl

/-! ### The bijection with the points of `ℤ⁴` of even square norm -/

/-- The Hurwitz quaternion of a point of `ℤ⁴`:
`((x₀ + x₁) + (x₁ - x₀) i + (x₂ + x₃) j + (x₃ - x₂) k) / 2`. -/
def ofZ4 (x : Z4) : ℍ[ℚ] :=
  QuaternionAlgebra.mk (((x.1 + x.2.1 : ℤ) : ℚ) / 2) (((x.2.1 - x.1 : ℤ) : ℚ) / 2)
    (((x.2.2.1 + x.2.2.2 : ℤ) : ℚ) / 2) (((x.2.2.2 - x.2.2.1 : ℤ) : ℚ) / 2)

theorem ofZ4_re (x : Z4) : (ofZ4 x).re = ((x.1 + x.2.1 : ℤ) : ℚ) / 2 := rfl
theorem ofZ4_imI (x : Z4) : (ofZ4 x).imI = ((x.2.1 - x.1 : ℤ) : ℚ) / 2 := rfl
theorem ofZ4_imJ (x : Z4) : (ofZ4 x).imJ = ((x.2.2.1 + x.2.2.2 : ℤ) : ℚ) / 2 := rfl
theorem ofZ4_imK (x : Z4) : (ofZ4 x).imK = ((x.2.2.2 - x.2.2.1 : ℤ) : ℚ) / 2 := rfl

theorem ofZ4_injective : Function.Injective ofZ4 := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ h
  have h0 : ((x0 + x1 : ℤ) : ℚ) / 2 = ((y0 + y1 : ℤ) : ℚ) / 2 :=
    congrArg (fun q : ℍ[ℚ] ↦ q.re) h
  have h1 : ((x1 - x0 : ℤ) : ℚ) / 2 = ((y1 - y0 : ℤ) : ℚ) / 2 :=
    congrArg (fun q : ℍ[ℚ] ↦ q.imI) h
  have h2 : ((x2 + x3 : ℤ) : ℚ) / 2 = ((y2 + y3 : ℤ) : ℚ) / 2 :=
    congrArg (fun q : ℍ[ℚ] ↦ q.imJ) h
  have h3 : ((x3 - x2 : ℤ) : ℚ) / 2 = ((y3 - y2 : ℤ) : ℚ) / 2 :=
    congrArg (fun q : ℍ[ℚ] ↦ q.imK) h
  have e0 : x0 + x1 = y0 + y1 := by
    have h' : ((x0 + x1 : ℤ) : ℚ) = ((y0 + y1 : ℤ) : ℚ) := by linarith
    exact_mod_cast h'
  have e1 : x1 - x0 = y1 - y0 := by
    have h' : ((x1 - x0 : ℤ) : ℚ) = ((y1 - y0 : ℤ) : ℚ) := by linarith
    exact_mod_cast h'
  have e2 : x2 + x3 = y2 + y3 := by
    have h' : ((x2 + x3 : ℤ) : ℚ) = ((y2 + y3 : ℤ) : ℚ) := by linarith
    exact_mod_cast h'
  have e3 : x3 - x2 = y3 - y2 := by
    have h' : ((x3 - x2 : ℤ) : ℚ) = ((y3 - y2 : ℤ) : ℚ) := by linarith
    exact_mod_cast h'
  have hx0 : x0 = y0 := by omega
  have hx1 : x1 = y1 := by omega
  have hx2 : x2 = y2 := by omega
  have hx3 : x3 = y3 := by omega
  rw [hx0, hx1, hx2, hx3]

theorem two_mul_ofZ4_re (x : Z4) : 2 * (ofZ4 x).re = ((x.1 + x.2.1 : ℤ) : ℚ) := by
  rw [ofZ4_re]
  ring

theorem normSq_ofZ4 (x : Z4) : Quaternion.normSq (ofZ4 x) = (normSq4 x : ℚ) / 2 := by
  rw [Quaternion.normSq_def']
  show (((x.1 + x.2.1 : ℤ) : ℚ) / 2) ^ 2 + (((x.2.1 - x.1 : ℤ) : ℚ) / 2) ^ 2
      + (((x.2.2.1 + x.2.2.2 : ℤ) : ℚ) / 2) ^ 2 + (((x.2.2.2 - x.2.2.1 : ℤ) : ℚ) / 2) ^ 2
      = (normSq4 x : ℚ) / 2
  unfold normSq4
  push_cast
  ring

/-- If the square norm of a point of `ℤ⁴` is even, `x₂ + x₃ - x₀ - x₁` is even. -/
theorem exists_half_of_even {x0 x1 x2 x3 n : ℤ} (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 2 * n) :
    ∃ k : ℤ, x2 + x3 - x0 - x1 = 2 * k := by
  have hev : Even (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := ⟨n, by linarith⟩
  have h2 : Even (x2 + x3 - x0 - x1) := by
    simp only [Int.even_add, Int.even_sub, Int.even_pow' two_ne_zero] at hev ⊢
    tauto
  obtain ⟨k, hk⟩ := h2
  exact ⟨k, by omega⟩

theorem ofZ4_mem_hurwitzOrder {x : Z4} {n : ℕ} (hx : x ∈ sphere4 (2 * n)) :
    ofZ4 x ∈ hurwitzOrder := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  have h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = ((2 * n : ℕ) : ℤ) := mem_sphere4.mp hx
  have h' : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 2 * (n : ℤ) := by
    rw [h]
    push_cast
    ring
  obtain ⟨k, hk⟩ := exists_half_of_even h'
  have hkq : (x2 : ℚ) + x3 - x0 - x1 = 2 * k := by exact_mod_cast hk
  refine ⟨0, -x0, k, k - x2, x0 + x1, ?_⟩
  ext
  · show ((x0 + x1 : ℤ) : ℚ) / 2 = ((0 : ℤ) : ℚ) + ((x0 + x1 : ℤ) : ℚ) / 2
    push_cast
    ring
  · show ((x1 - x0 : ℤ) : ℚ) / 2 = ((-x0 : ℤ) : ℚ) + ((x0 + x1 : ℤ) : ℚ) / 2
    push_cast
    ring
  · show ((x2 + x3 : ℤ) : ℚ) / 2 = ((k : ℤ) : ℚ) + ((x0 + x1 : ℤ) : ℚ) / 2
    push_cast
    linarith
  · show ((x3 - x2 : ℤ) : ℚ) / 2 = ((k - x2 : ℤ) : ℚ) + ((x0 + x1 : ℤ) : ℚ) / 2
    push_cast
    linarith

/-! ### HO1: the spheres of the order -/

/-- The equality of two rational quaternions is decidable; used for the image of a finite set only. -/
local instance decEqQuat : DecidableEq ℍ[ℚ] := Classical.decEq _

/-- **HO1.** The elements of the Hurwitz order of norm `n`. -/
def hurwitzSphere (n : ℕ) : Finset ℍ[ℚ] := (sphere4 (2 * n)).image ofZ4

/-- **HO1.** The sphere of the order is the set of its elements of norm `n`. -/
theorem mem_hurwitzSphere {n : ℕ} {α : ℍ[ℚ]} :
    α ∈ hurwitzSphere n ↔ α ∈ hurwitzOrder ∧ Quaternion.normSq α = (n : ℚ) := by
  unfold hurwitzSphere
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ofZ4_mem_hurwitzOrder hx, ?_⟩
    rw [normSq_ofZ4, mem_sphere4.mp hx]
    push_cast
    ring
  · rintro ⟨⟨y0, y1, y2, y3, e, rfl⟩, hn⟩
    rw [Quaternion.normSq_def'] at hn
    have hn' : ((y0 : ℚ) + (e : ℚ) / 2) ^ 2 + ((y1 : ℚ) + (e : ℚ) / 2) ^ 2
        + ((y2 : ℚ) + (e : ℚ) / 2) ^ 2 + ((y3 : ℚ) + (e : ℚ) / 2) ^ 2 = (n : ℚ) := hn
    refine ⟨(y0 - y1, y0 + y1 + e, y2 - y3, y2 + y3 + e), ?_, ?_⟩
    · rw [mem_sphere4]
      have hq : (((y0 - y1) ^ 2 + (y0 + y1 + e) ^ 2 + (y2 - y3) ^ 2 + (y2 + y3 + e) ^ 2 : ℤ) : ℚ)
          = (((2 * n : ℕ) : ℤ) : ℚ) := by
        push_cast
        linear_combination 2 * hn'
      exact Int.cast_injective hq
    · ext
      · show (((y0 - y1) + (y0 + y1 + e) : ℤ) : ℚ) / 2 = (y0 : ℚ) + (e : ℚ) / 2
        push_cast
        ring
      · show (((y0 + y1 + e) - (y0 - y1) : ℤ) : ℚ) / 2 = (y1 : ℚ) + (e : ℚ) / 2
        push_cast
        ring
      · show (((y2 - y3) + (y2 + y3 + e) : ℤ) : ℚ) / 2 = (y2 : ℚ) + (e : ℚ) / 2
        push_cast
        ring
      · show (((y2 + y3 + e) - (y2 - y3) : ℤ) : ℚ) / 2 = (y3 : ℚ) + (e : ℚ) / 2
        push_cast
        ring

theorem sum_hurwitzSphere (n : ℕ) (F : ℍ[ℚ] → ℚ) :
    ∑ α ∈ hurwitzSphere n, F α = ∑ x ∈ sphere4 (2 * n), F (ofZ4 x) := by
  unfold hurwitzSphere
  exact Finset.sum_image (fun x _ y _ h ↦ ofZ4_injective h)

theorem card_sphere4_two : (sphere4 2).card = 24 := by decide +kernel

/-- **HO1.** The order has twenty-four elements of norm `1`. -/
theorem card_hurwitzSphere_one : (hurwitzSphere 1).card = 24 := by
  unfold hurwitzSphere
  rw [Finset.card_image_of_injective _ ofZ4_injective]
  exact card_sphere4_two

/-- **HO2.** The sum over the sphere of the order is a sum over a sphere of `ℤ⁴`. -/
theorem sum_heckeSeq_hurwitzSphere (n : ℕ) :
    ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (n : ℚ) 6 =
      ∑ x ∈ sphere4 (2 * n), heckeSeq ((x.1 + x.2.1 : ℤ) : ℚ) (n : ℚ) 6 := by
  rw [sum_hurwitzSphere]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [two_mul_ofZ4_re]

/-! ### The symmetries of a sphere of `ℤ⁴` -/

theorem sum_sphere4_comp (N : ℕ) (σ : Z4 → Z4) (hσ : Function.Involutive σ)
    (hn : ∀ x, normSq4 (σ x) = normSq4 x) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F (σ x) = ∑ x ∈ sphere4 N, F x := by
  refine Finset.sum_equiv hσ.toPerm (fun x ↦ ?_) (fun x _ ↦ rfl)
  rw [mem_sphere4, mem_sphere4]
  show normSq4 x = (N : ℤ) ↔ normSq4 (σ x) = (N : ℤ)
  rw [hn]

/-- The change of sign of the first coordinate. -/
def neg0 (x : Z4) : Z4 := (-x.1, x.2.1, x.2.2.1, x.2.2.2)
/-- The exchange of the coordinates 0 and 1. -/
def sw01 (x : Z4) : Z4 := (x.2.1, x.1, x.2.2.1, x.2.2.2)
/-- The exchange of the coordinates 1 and 2. -/
def sw12 (x : Z4) : Z4 := (x.1, x.2.2.1, x.2.1, x.2.2.2)
/-- The exchange of the coordinates 0 and 2. -/
def sw02 (x : Z4) : Z4 := (x.2.2.1, x.2.1, x.1, x.2.2.2)
/-- The exchange of the coordinates 2 and 3. -/
def sw23 (x : Z4) : Z4 := (x.1, x.2.1, x.2.2.2, x.2.2.1)
/-- The exchange of the coordinates 1 and 3. -/
def sw13 (x : Z4) : Z4 := (x.1, x.2.2.2, x.2.2.1, x.2.1)
/-- The exchange of the coordinates 0 and 3. -/
def sw03 (x : Z4) : Z4 := (x.2.2.2, x.2.1, x.2.2.1, x.1)

theorem neg0_involutive : Function.Involutive neg0 := fun ⟨a, b, c, d⟩ ↦ by simp [neg0]
theorem sw01_involutive : Function.Involutive sw01 := fun ⟨_, _, _, _⟩ ↦ rfl
theorem sw12_involutive : Function.Involutive sw12 := fun ⟨_, _, _, _⟩ ↦ rfl
theorem sw02_involutive : Function.Involutive sw02 := fun ⟨_, _, _, _⟩ ↦ rfl
theorem sw23_involutive : Function.Involutive sw23 := fun ⟨_, _, _, _⟩ ↦ rfl
theorem sw13_involutive : Function.Involutive sw13 := fun ⟨_, _, _, _⟩ ↦ rfl
theorem sw03_involutive : Function.Involutive sw03 := fun ⟨_, _, _, _⟩ ↦ rfl

theorem normSq4_neg0 (x : Z4) : normSq4 (neg0 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, neg0]
  ring
theorem normSq4_sw01 (x : Z4) : normSq4 (sw01 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw01]
  ring
theorem normSq4_sw12 (x : Z4) : normSq4 (sw12 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw12]
  ring
theorem normSq4_sw02 (x : Z4) : normSq4 (sw02 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw02]
  ring
theorem normSq4_sw23 (x : Z4) : normSq4 (sw23 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw23]
  ring
theorem normSq4_sw13 (x : Z4) : normSq4 (sw13 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw13]
  ring
theorem normSq4_sw03 (x : Z4) : normSq4 (sw03 x) = normSq4 x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [normSq4, sw03]
  ring

/-- The mean over the change of sign of the first coordinate. -/
def avgNeg (F : Z4 → ℚ) (x : Z4) : ℚ := (F x + F (neg0 x)) / 2
/-- The mean over the permutations of the coordinates 0, 1. -/
def avg01 (F : Z4 → ℚ) (x : Z4) : ℚ := (F x + F (sw01 x)) / 2
/-- The mean over three representatives of the permutations of 0, 1, 2 modulo those of 0, 1. -/
def avg012 (F : Z4 → ℚ) (x : Z4) : ℚ := (F x + F (sw12 x) + F (sw02 x)) / 3
/-- The mean over four representatives of all permutations modulo those of 0, 1, 2. -/
def avg0123 (F : Z4 → ℚ) (x : Z4) : ℚ := (F x + F (sw23 x) + F (sw13 x) + F (sw03 x)) / 4

theorem sum_avgNeg (N : ℕ) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F x = ∑ x ∈ sphere4 N, avgNeg F x := by
  have h := sum_sphere4_comp N neg0 neg0_involutive normSq4_neg0 F
  unfold avgNeg
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem sum_avg01 (N : ℕ) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F x = ∑ x ∈ sphere4 N, avg01 F x := by
  have h := sum_sphere4_comp N sw01 sw01_involutive normSq4_sw01 F
  unfold avg01
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem sum_avg012 (N : ℕ) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F x = ∑ x ∈ sphere4 N, avg012 F x := by
  have h1 := sum_sphere4_comp N sw12 sw12_involutive normSq4_sw12 F
  have h2 := sum_sphere4_comp N sw02 sw02_involutive normSq4_sw02 F
  unfold avg012
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  ring

theorem sum_avg0123 (N : ℕ) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F x = ∑ x ∈ sphere4 N, avg0123 F x := by
  have h1 := sum_sphere4_comp N sw23 sw23_involutive normSq4_sw23 F
  have h2 := sum_sphere4_comp N sw13 sw13_involutive normSq4_sw13 F
  have h3 := sum_sphere4_comp N sw03 sw03_involutive normSq4_sw03 F
  unfold avg0123
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h1, h2, h3]
  ring

/-- The sum of a function over a sphere of `ℤ⁴` is the sum of its mean over forty-eight symmetries. -/
theorem sum_sym (N : ℕ) (F : Z4 → ℚ) :
    ∑ x ∈ sphere4 N, F x = ∑ x ∈ sphere4 N, avg0123 (avg012 (avg01 (avgNeg F))) x := by
  rw [sum_avgNeg N F, sum_avg01 N (avgNeg F), sum_avg012 N (avg01 (avgNeg F)),
    sum_avg0123 N (avg012 (avg01 (avgNeg F)))]

/-! ### HO3: the sum of the sixth Hecke polynomial over a sphere -/

theorem heckeSeq_six {R : Type*} [CommRing R] (t M : R) :
    heckeSeq t M 6 = t ^ 6 - 5 * M * t ^ 4 + 6 * M ^ 2 * t ^ 2 - M ^ 3 := by
  simp only [heckeSeq]
  ring

theorem heckeSeq_six_cast (t M : ℤ) : ((heckeSeq t M 6 : ℤ) : ℚ) = heckeSeq (t : ℚ) (M : ℚ) 6 := by
  rw [heckeSeq_six, heckeSeq_six]
  push_cast
  ring

/-- The summand of HO3 with the half of the sextic. -/
def qSix (x : Z4) : ℚ :=
  heckeSeq ((x.1 + x.2.1 : ℤ) : ℚ) ((normSq4 x : ℚ) / 2) 6 + (sixPoly x : ℚ) / 2

theorem symm_qSix_eq_zero (a b c d : ℤ) :
    avg0123 (avg012 (avg01 (avgNeg qSix))) (a, b, c, d) = 0 := by
  simp only [avg0123, avg012, avg01, avgNeg, qSix, neg0, sw01, sw12, sw02, sw23, sw13, sw03,
    normSq4, sixPoly, heckeSeq_six]
  push_cast
  ring

theorem sum_qSix (N : ℕ) : ∑ x ∈ sphere4 N, qSix x = 0 := by
  rw [sum_sym N qSix]
  exact Finset.sum_eq_zero fun x _ ↦ by
    obtain ⟨a, b, c, d⟩ := x
    exact symm_qSix_eq_zero a b c d

/-- **HO3.** The sum of `heckeSeq (x₀ + x₁) (N/2) 6` over the sphere `|x|² = N` is `-c(N)/2`. -/
theorem sum_heckeSeq_sphere (N : ℕ) :
    ∑ x ∈ sphere4 N, heckeSeq ((x.1 + x.2.1 : ℤ) : ℚ) ((N : ℚ) / 2) 6 = -(sixCoeff N : ℚ) / 2 := by
  have h0 := sum_qSix N
  have h1 : ∑ x ∈ sphere4 N, qSix x =
      ∑ x ∈ sphere4 N, heckeSeq ((x.1 + x.2.1 : ℤ) : ℚ) ((N : ℚ) / 2) 6
        + (sixCoeff N : ℚ) / 2 := by
    unfold sixCoeff
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    unfold qSix
    rw [mem_sphere4.mp hx, Int.cast_natCast]
  linarith

theorem sixCoeff_zero : sixCoeff 0 = 0 := by decide +kernel
theorem sixCoeff_two : sixCoeff 2 = -48 := by decide +kernel
theorem sixCoeff_four : sixCoeff 4 = 384 := by decide +kernel

/-! ### HO4: the sum of `JacquetLanglandsEight` -/

/-- The doubled coordinates of the Hurwitz quaternion of a point of `ℤ⁴`. -/
def dbl (x : Z4) : Z4 := (x.1 + x.2.1, x.2.1 - x.1, x.2.2.1 + x.2.2.2, x.2.2.2 - x.2.2.1)

theorem dbl_injective : Function.Injective dbl := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ h
  simp only [dbl, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hx0 : x0 = y0 := by omega
  have hx1 : x1 = y1 := by omega
  have hx2 : x2 = y2 := by omega
  have hx3 : x3 = y3 := by omega
  rw [hx0, hx1, hx2, hx3]

open Aperanton.JacquetLanglandsEight in
theorem quatFilter_eq_image (n : ℕ) :
    (quatBox n).filter (fun a ↦ isHurwitzDoubled a &&
      decide (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2.1 ^ 2 + a.2.2.2 ^ 2 = 4 * (n : ℤ))) =
      (sphere4 (2 * n)).image dbl := by
  ext ⟨a0, a1, a2, a3⟩
  simp only [Finset.mem_filter, Finset.mem_image, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hpar, hnorm⟩
    simp only [isHurwitzDoubled, Bool.and_eq_true, beq_iff_eq] at hpar
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hpar
    obtain ⟨p, hp⟩ : ∃ p : ℤ, a0 - a1 = 2 * p := ⟨(a0 - a1) / 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ, a2 - a3 = 2 * r := ⟨(a2 - a3) / 2, by omega⟩
    have ha1 : a1 = a0 - 2 * p := by omega
    have ha3 : a3 = a2 - 2 * r := by omega
    subst ha1 ha3
    refine ⟨(p, a0 - p, r, a2 - r), ?_, ?_⟩
    · rw [mem_sphere4]
      have h2 : 2 * (p ^ 2 + (a0 - p) ^ 2 + r ^ 2 + (a2 - r) ^ 2) = 2 * ((2 * n : ℕ) : ℤ) := by
        push_cast
        linear_combination hnorm
      show p ^ 2 + (a0 - p) ^ 2 + r ^ 2 + (a2 - r) ^ 2 = ((2 * n : ℕ) : ℤ)
      linarith
    · simp only [dbl, Prod.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨⟨x0, x1, x2, x3⟩, hx, hd⟩
    simp only [dbl, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
    have h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = ((2 * n : ℕ) : ℤ) := mem_sphere4.mp hx
    have h' : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 2 * (n : ℤ) := by
      rw [h]
      push_cast
      ring
    obtain ⟨k, hk⟩ := exists_half_of_even h'
    have hnorm : (x0 + x1) ^ 2 + (x1 - x0) ^ 2 + (x2 + x3) ^ 2 + (x3 - x2) ^ 2 = 4 * (n : ℤ) := by
      linear_combination 2 * h'
    refine ⟨mem_quatBox_of_norm hnorm, ?_, hnorm⟩
    simp only [isHurwitzDoubled, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by omega, by omega⟩, by omega⟩

open Aperanton.JacquetLanglandsEight in
/-- **HO4.** The sum of HO2 is the integer `hurwitzTheta8Sum24 n`. -/
theorem hurwitzTheta8Sum24_eq (n : ℕ) :
    (hurwitzTheta8Sum24 n : ℚ) = ∑ α ∈ hurwitzSphere n, heckeSeq (2 * α.re) (n : ℚ) 6 := by
  rw [sum_heckeSeq_hurwitzSphere]
  unfold hurwitzTheta8Sum24
  rw [quatFilter_eq_image, Finset.sum_image (fun x _ y _ h ↦ dbl_injective h), Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [heckeSeq_six_cast, Int.cast_natCast]
  rfl

end

end Aperanton.HurwitzOrder
