/-
  Aperanton/TwistComposition.lean

  COMPOSITION OF TWIST POINTS, MULTIPLICATIVITY OF DEGREE, AND THE RANK-TWO QUADRATIC EQUATION (NODES C-b AND C-c).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md
  (section 29.2, staked at 30749df5b4 strictly before repository code).  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES.
    CB1  `eval₂_C_ne_zero_of_uDeg_pos` and `substHom`: for a twist point `φ` of `twist a₂ b₂ f₁` over `K(x)` with
         `0 < uDeg a₂ b₂ f₁ φ`, its `u`-coordinate `u₁ = X₁ / f₁` is transcendental over `K` (`Q(u₁) ≠ 0` for every
         nonzero `Q ∈ K[X]`), its `v`-coordinate `w₁ = Y₁ / f₁²` is nonzero, and substitution `X ↦ u₁` induces an
         injective field endomorphism `substHom u₁ : RatFunc K →+* RatFunc K`.
    CB2  `compRight`: for `2 ≠ 0`, `4a₃³ + 27b₃² ≠ 0`, `f₁ ≠ 0`, `f₂ = X³ + a₂ X + b₂`, and `0 < uDeg a₂ b₂ f₁ φ`,
         right-composition with `φ` is an additive group homomorphism
           `compRight φ : (twist a₃ b₃ f₂).Point →+ (twist a₃ b₃ f₁).Point`.
    CB3  `uDeg_compRight`: for every `ψ : (twist a₃ b₃ f₂).Point`,
           `uDeg a₃ b₃ f₁ (compRight h2 hd₃ hf₁ hφ ψ) = uDeg a₃ b₃ f₂ ψ * uDeg a₂ b₂ f₁ φ`.
    CC1  `quadratic_eq_of_norm`: in any ring `R` equipped with `N : R → ℤ` satisfying the parallelogram law,
         `N 1 = 1`, `N (x * y) = N x * N y`, and `(N x = 0 ↔ x = 0)`, every `α : R` satisfies
           `α ^ 2 - (N (α + 1) - N α - 1) • α + N α • 1 = 0`.
    CC2  `comm_disc_smul_eq` and `linIndep_one_pi`: for any `π, α : R` with `π * α = α * π` and
         `(T π) ^ 2 < 4 * N π`, `1` and `π` are `ℤ`-linearly independent and `(4 * N π - (T π) ^ 2) • α` is an
         explicit `ℤ`-linear combination of `1` and `π`:
           `(4 * N π - (T π) ^ 2) • α = (2 * B π α - T π * T α) • π + (2 * T α * N π - T π * B π α) • 1`.

  Textbook mathematics (Hasse 1936, Deuring 1941, Silverman III.6 / V.1), W = 0: the claim is the build.
-/

module

public import Mathlib
public import Aperanton.EvaluationValuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.TwistComposition

open Polynomial Aperanton.TwistDegree Aperanton.ReductionOfPoints Aperanton.EvaluationValuation

noncomputable section

/-! ### Part A (CC1 & CC2): The quadratic equation and rank-two discriminant span in an endomorphism ring -/

section NormRing

variable {R : Type*} [Ring R]

/-- Polarized trace `T_N(α) = N(α + 1) - N(α) - 1`. -/
def normTrace (N : R → ℤ) (α : R) : ℤ := N (α + 1) - N α - 1

/-- Polarized bilinear pairing `B_N(x, y) = N(x + y) - N(x) - N(y)`. -/
def normForm (N : R → ℤ) (x y : R) : ℤ := N (x + y) - N x - N y

theorem norm_zero_of_par {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) :
    N 0 = 0 := by
  have h := hpar 0 0
  simp only [add_zero, sub_zero] at h
  omega

theorem norm_neg_of_par {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) (x : R) :
    N (-x) = N x := by
  have h := hpar 0 x
  rw [zero_add, zero_sub, norm_zero_of_par hpar] at h
  omega

theorem norm_zsmul_of_par {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (n : ℤ) (x : R) : N (n • x) = n ^ 2 * N x := by
  have h := quadratic_combo N hpar 0 x n
  simp only [zero_add, norm_zero_of_par hpar, sub_zero, sub_self, mul_zero] at h
  exact h

theorem normForm_comm (N : R → ℤ) (x y : R) : normForm N x y = normForm N y x := by
  unfold normForm; rw [add_comm]; omega

theorem normForm_add_left {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (x y z : R) : normForm N (x + y) z = normForm N x z + normForm N y z := by
  have h1 := hpar (x + z) y
  have h2 := hpar x y
  have h3 := hpar (x - y) z
  have e1 : x + z + y = x + y + z := by abel
  have e2 : x + z - y = x - y + z := by abel
  have e3 : x - y - z = x - (y + z) := by abel
  have e4 : x + (y + z) = x + y + z := by abel
  have h4 := hpar x (y + z)
  rw [e1, e2] at h1
  rw [e3] at h3
  rw [e4] at h4
  unfold normForm
  omega

theorem normForm_zsmul_left {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (n : ℤ) (x z : R) : normForm N (n • x) z = n * normForm N x z := by
  have h := quadratic_combo N hpar z x n
  rw [add_comm z (n • x), add_comm z x] at h
  unfold normForm
  rw [norm_zsmul_of_par hpar n x]
  linear_combination h

theorem normTrace_add {N : R → ℤ} (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1) (x y : R) : normTrace N (x + y) = normTrace N x + normTrace N y := by
  have h := normForm_add_left hpar x y 1
  unfold normForm normTrace at *
  linarith

/-- **CC1 (`quadratic_eq_of_norm`).** Every element `α` of a ring with a positive-definite multiplicative quadratic
norm satisfies `α² - T(α)α + N(α) = 0`. -/
theorem quadratic_eq_of_norm {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y)
    (hzero : ∀ x, N x = 0 ↔ x = 0)
    (α : R) :
    α ^ 2 - normTrace N α • α + N α • (1 : R) = 0 := by
  set t := normTrace N α
  set d := N α
  have hsq : N (α ^ 2) = d ^ 2 := by rw [sq, hmul, sq]
  have h_p1 : N (α + 1) = d + t + 1 := by unfold t normTrace d; ring
  have h_m1 : N (α - 1) = d - t + 1 := by
    have hp := hpar α 1
    rw [h1, h_p1] at hp; linarith
  have h_sq_p1 : N ((α ^ 2 + 1) + (2 : ℤ) • α) = (d + t + 1) ^ 2 := by
    have e : (α ^ 2 + 1) + (2 : ℤ) • α = (α + 1) ^ 2 := by
      rw [sq, sq, two_zsmul]
      noncomm_ring
    rw [e, sq, hmul, h_p1]; ring
  have h_sq_m1 : N ((α ^ 2 + 1) - (2 : ℤ) • α) = (d - t + 1) ^ 2 := by
    have e : (α ^ 2 + 1) - (2 : ℤ) • α = (α - 1) ^ 2 := by
      rw [sq, sq, two_zsmul]
      noncomm_ring
    rw [e, sq, hmul, h_m1]; ring
  have h_B_sq_1 : normForm N (α ^ 2) 1 = t ^ 2 - 2 * d := by
    have hp := hpar (α ^ 2 + 1) ((2 : ℤ) • α)
    rw [h_sq_p1, h_sq_m1, norm_zsmul_of_par hpar 2 α] at hp
    have hN_sq1 : N (α ^ 2 + 1) = (d + 1) ^ 2 + t ^ 2 - 4 * d := by linarith
    unfold normForm
    rw [hN_sq1, hsq, h1]; ring
  have h_B_sq_α : normForm N (α ^ 2) α = t * d := by
    have e : α ^ 2 + α = (α + 1) * α := by rw [sq, add_mul, one_mul]
    unfold normForm
    rw [e, hmul, h_p1, hsq]; ring
  let wX : R := α ^ 2 + d • (1 : R)
  have hNX : N wX = d * t ^ 2 := by
    have hq := quadratic_combo N hpar (α ^ 2) 1 d
    dsimp [wX]
    have hb : N (α ^ 2 + 1) - N (α ^ 2) - N 1 = normForm N (α ^ 2) 1 := rfl
    rw [hq, hb, hsq, h1, h_B_sq_1]; ring
  have hBXα : normForm N wX α = 2 * d * t := by
    dsimp [wX]
    rw [normForm_add_left hpar, h_B_sq_α, normForm_zsmul_left hpar d 1 α, normForm_comm N 1 α]
    have hb : normForm N α 1 = t := by unfold normForm t normTrace; rw [h1]
    rw [hb]; ring
  have hfin : N (wX + (-t) • α) = 0 := by
    have hq := quadratic_combo N hpar wX α (-t)
    have hb : N (wX + α) - N wX - N α = normForm N wX α := rfl
    rw [hq, hb, hNX, hBXα]; dsimp [d]; ring
  have heq : wX + (-t) • α = α ^ 2 - t • α + d • (1 : R) := by
    dsimp [wX]; rw [neg_zsmul]; abel
  rw [← heq]
  exact (hzero _).mp hfin

/-- **CC2a (`linIndep_one_pi`).** When `(T π)² < 4 N π` and `N x = 0 ↔ x = 0` (`N x ≥ 0`), `1` and `π` are
`ℤ`-linearly independent in `R`. -/
theorem linIndep_one_pi {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    (_hnn : ∀ x, 0 ≤ N x)
    (_hzero : ∀ x, N x = 0 ↔ x = 0)
    {π : R} (hdisc : (normTrace N π) ^ 2 < 4 * N π)
    {c d : ℤ} (hcd : c • (1 : R) + d • π = 0) : c = 0 ∧ d = 0 := by
  have hN0 : N (c • (1 : R) + d • π) = 0 := by rw [hcd, norm_zero_of_par hpar]
  have hq := quadratic_combo N hpar (c • (1 : R)) π d
  have hNc : N (c • (1 : R)) = c ^ 2 := by rw [norm_zsmul_of_par hpar c 1, h1, mul_one]
  have hBc : N (c • (1 : R) + π) - N (c • (1 : R)) - N π = c * normTrace N π := by
    change normForm N (c • (1 : R)) π = c * normTrace N π
    rw [normForm_zsmul_left hpar c 1 π, normForm_comm N 1 π]
    unfold normForm normTrace; rw [h1]
  rw [hq, hBc, hNc] at hN0
  have h4 : (2 * c + d * normTrace N π) ^ 2 + (4 * N π - (normTrace N π) ^ 2) * d ^ 2 = 0 := by
    linarith
  have hd0 : d = 0 := by
    by_contra hd_ne
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd_ne
    have hpos : 0 < (4 * N π - (normTrace N π) ^ 2) * d ^ 2 := mul_pos (by omega) hd2
    have hsq_nn : 0 ≤ (2 * c + d * normTrace N π) ^ 2 := sq_nonneg _
    linarith
  subst hd0
  have hc2 : (2 * c) ^ 2 = 0 := by linarith
  have hc0 : 2 * c = 0 := sq_eq_zero_iff.mp hc2
  exact ⟨by omega, rfl⟩

/-- **CC2b (`comm_disc_smul_eq`).** If `π` and `α` commute in `(R, N)`, then `(4 N π - (T π)²) • α` is an explicit
`ℤ`-linear combination of `1` and `π`. -/
theorem comm_disc_smul_eq {N : R → ℤ}
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y)
    (hzero : ∀ x, N x = 0 ↔ x = 0)
    {π α : R} (hcomm : π * α = α * π) :
    (4 * N π - (normTrace N π) ^ 2) • α =
      (2 * normForm N π α - normTrace N π * normTrace N α) • π +
        (2 * normTrace N α * N π - normTrace N π * normForm N π α) • (1 : R) := by
  set tπ := normTrace N π
  set tα := normTrace N α
  set dπ := N π
  set dα := N α
  set B := normForm N π α
  have eq_pi := quadratic_eq_of_norm hpar h1 hmul hzero π
  have eq_al := quadratic_eq_of_norm hpar h1 hmul hzero α
  have eq_sum := quadratic_eq_of_norm hpar h1 hmul hzero (π + α)
  have hsq_pi : π ^ 2 = tπ • π - dπ • (1 : R) := by
    calc π ^ 2 = (π ^ 2 - tπ • π + dπ • (1 : R)) + tπ • π - dπ • (1 : R) := by abel
      _ = tπ • π - dπ • (1 : R) := by rw [eq_pi, zero_add]
  have hsq_al : α ^ 2 = tα • α - dα • (1 : R) := by
    calc α ^ 2 = (α ^ 2 - tα • α + dα • (1 : R)) + tα • α - dα • (1 : R) := by abel
      _ = tα • α - dα • (1 : R) := by rw [eq_al, zero_add]
  have hexp_sum : (π + α) ^ 2 = π ^ 2 + (2 : ℤ) • (π * α) + α ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hcomm, two_zsmul]
    abel
  have hT_sum : normTrace N (π + α) = tπ + tα := normTrace_add hpar h1 π α
  have hN_sum : N (π + α) = dπ + dα + B := by dsimp [dπ, dα, B]; unfold normForm; ring
  have h2pa : (2 : ℤ) • (π * α) = tα • π + tπ • α - B • (1 : R) := by
    rw [hexp_sum, hsq_pi, hsq_al, hT_sum, hN_sum] at eq_sum
    calc (2 : ℤ) • (π * α)
        = (2 : ℤ) • (π * α) - 0 := (sub_zero _).symm
      _ = (2 : ℤ) • (π * α) -
          (tπ • π - dπ • (1 : R) + (2 : ℤ) • (π * α) +
            (tα • α - dα • (1 : R)) -
            (tπ + tα) • (π + α) +
            (dπ + dα + B) • (1 : R)) := by rw [eq_sum]
      _ = tα • π + tπ • α - B • (1 : R) := by
          simp only [add_zsmul, zsmul_add]; abel
  -- Multiply `h2pa` on the left by `2 • π` in two ways:
  have hL : (2 : ℤ) • (π * ((2 : ℤ) • (π * α))) =
      (2 * tπ * tα) • π + (2 * tπ ^ 2 - 4 * dπ) • α - (2 * tπ * B) • (1 : R) := by
    have e1 : (2 : ℤ) • (π * ((2 : ℤ) • (π * α))) = (4 : ℤ) • (π ^ 2 * α) := by
      rw [mul_smul_comm, ← mul_zsmul, sq, mul_assoc]; norm_num
    rw [e1, hsq_pi, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    have e2 : (4 : ℤ) • (tπ • (π * α) - dπ • α) =
        (2 * tπ) • ((2 : ℤ) • (π * α)) - (4 * dπ) • α := by
      rw [smul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
      congr 2; ring
    rw [e2, h2pa, smul_sub, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, sub_zsmul]
    rw [show 2 * tπ * tπ = 2 * tπ ^ 2 by ring]
    abel
  have hR : (2 : ℤ) • (π * ((2 : ℤ) • (π * α))) =
      (3 * tπ * tα - 2 * B) • π + (tπ ^ 2) • α - (2 * tα * dπ + tπ * B) • (1 : R) := by
    calc (2 : ℤ) • (π * ((2 : ℤ) • (π * α)))
        = (2 : ℤ) • (π * (tα • π + tπ • α - B • (1 : R))) := by rw [h2pa]
      _ = (2 * tα) • π ^ 2 + tπ • ((2 : ℤ) • (π * α)) - (2 * B) • π := by
          simp only [mul_sub, mul_add, mul_smul_comm, mul_one, ← sq]
          rw [smul_sub, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
          congr 2; congr 1; rw [mul_comm]
      _ = (2 * tα) • (tπ • π - dπ • (1 : R)) + tπ • (tα • π + tπ • α - B • (1 : R)) - (2 * B) • π := by
          rw [hsq_pi, h2pa]
      _ = ((2 * tα * tπ) • π + (tπ * tα) • π - (2 * B) • π) + (tπ * tπ) • α -
            ((2 * tα * dπ) • (1 : R) + (tπ * B) • (1 : R)) := by
          simp only [smul_sub, smul_add, ← mul_zsmul]
          abel
      _ = (3 * tπ * tα - 2 * B) • π + (tπ ^ 2) • α - (2 * tα * dπ + tπ * B) • (1 : R) := by
          have hc1 : (2 * tα * tπ) • π + (tπ * tα) • π = (3 * tπ * tα) • π := by
            rw [← add_zsmul, show 2 * tα * tπ + tπ * tα = 3 * tπ * tα by ring]
          rw [hc1, sub_smul, add_smul, show tπ * tπ = tπ ^ 2 by ring]
  have hdiff : ((2 * tπ * tα) • π + (2 * tπ ^ 2 - 4 * dπ) • α - (2 * tπ * B) • (1 : R)) -
      ((3 * tπ * tα - 2 * B) • π + (tπ ^ 2) • α - (2 * tα * dπ + tπ * B) • (1 : R)) = 0 :=
    sub_eq_zero.mpr (hL.symm.trans hR)
  calc (4 * dπ - tπ ^ 2) • α
      = (4 * dπ - tπ ^ 2) • α + 0 := (add_zero _).symm
    _ = (4 * dπ - tπ ^ 2) • α +
          (((2 * tπ * tα) • π + (2 * tπ ^ 2 - 4 * dπ) • α - (2 * tπ * B) • (1 : R)) -
            ((3 * tπ * tα - 2 * B) • π + (tπ ^ 2) • α - (2 * tα * dπ + tπ * B) • (1 : R))) := by rw [hdiff]
    _ = ((2 * tπ * tα) • π - (3 * tπ * tα - 2 * B) • π) +
          (((4 * dπ - tπ ^ 2) • α + (2 * tπ ^ 2 - 4 * dπ) • α) - (tπ ^ 2) • α) +
          ((2 * tα * dπ + tπ * B) • (1 : R) - (2 * tπ * B) • (1 : R)) := by abel
    _ = (2 * B - tπ * tα) • π + (2 * tα * dπ - tπ * B) • (1 : R) := by
          have hp1 : (2 * tπ * tα) • π - (3 * tπ * tα - 2 * B) • π = (2 * B - tπ * tα) • π := by
            rw [← sub_smul, show 2 * tπ * tα - (3 * tπ * tα - 2 * B) = 2 * B - tπ * tα by ring]
          have hp2 : ((4 * dπ - tπ ^ 2) • α + (2 * tπ ^ 2 - 4 * dπ) • α) - (tπ ^ 2) • α = 0 := by
            rw [← add_smul, ← sub_smul,
              show 4 * dπ - tπ ^ 2 + (2 * tπ ^ 2 - 4 * dπ) - tπ ^ 2 = (0 : ℤ) by ring, zero_smul]
          have hp3 : (2 * tα * dπ + tπ * B) • (1 : R) - (2 * tπ * B) • (1 : R) =
              (2 * tα * dπ - tπ * B) • (1 : R) := by
            rw [← sub_smul, show 2 * tα * dπ + tπ * B - 2 * tπ * B = 2 * tα * dπ - tπ * B by ring]
          rw [hp1, hp2, hp3, add_zero]

end NormRing

/-! ### Part B (CB1 to CB3): Substitution in `K(x)`, composition of twist points, and `uDeg (ψ ∘ φ) = uDeg ψ · uDeg φ` -/

section Composition

variable {K : Type*} [Field K]

/-- Homogenization of `P ∈ K[X]` at degree `d`: `∑_{i=0}^d C(P_i) A^i B^{d-i}`. -/
def homPoly (P : K[X]) (d : ℕ) (A B : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * A ^ i * B ^ (d - i)

theorem homPoly_eval_div (P : K[X]) {d : ℕ} (hd : P.natDegree ≤ d) (A B : K[X]) (hB : B ≠ 0) :
    P.eval₂ RatFunc.C (emb A / emb B) =
      emb (homPoly P d A B) / emb B ^ d := by
  have hB' : emb B ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hB
  rw [Polynomial.eval₂_eq_sum_range' RatFunc.C (Nat.lt_succ_of_le hd) (emb A / emb B)]
  unfold homPoly
  rw [map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : emb B ^ d = emb B ^ i * emb B ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
  simp only [map_mul, map_pow]
  rw [← RatFunc.algebraMap_C, div_pow, hpow]
  field_simp [hB']
  change emb (C (P.coeff i)) * emb A ^ i = emb A ^ i * emb (C (P.coeff i))
  ring

/-- Any rational function `u : RatFunc K` with `0 < max(u.num.natDegree, u.denom.natDegree)` is transcendental over `K`. -/
theorem eval₂_C_ne_zero_of_pos_deg {u : RatFunc K}
    (hdeg : 0 < max u.num.natDegree u.denom.natDegree) {Q : K[X]} (hQ : Q ≠ 0) :
    Q.eval₂ RatFunc.C u ≠ 0 := by
  have hu_ne : u ≠ 0 := by
    rintro rfl
    simp [RatFunc.num_zero, RatFunc.denom_zero] at hdeg
  induction hQn : Q.natDegree generalizing Q with
  | zero =>
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hQn
    rw [← hc] at hQ ⊢
    have hc0 : c ≠ 0 := fun h0 ↦ hQ (by rw [h0, map_zero])
    rw [eval₂_C]
    exact (map_ne_zero_iff _ RatFunc.C_injective).mpr hc0
  | succ m ih =>
    by_cases h0 : Q.coeff 0 = 0
    · have hdvd : X ∣ Q := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨Q', rfl⟩ := hdvd
      have hQ'0 : Q' ≠ 0 := right_ne_zero_of_mul hQ
      have hdeg' : Q'.natDegree = m := by
        rw [Polynomial.natDegree_X_mul hQ'0] at hQn; omega
      rw [eval₂_mul, eval₂_X]
      exact mul_ne_zero hu_ne (ih hQ'0 hdeg')
    · intro heval
      set P₁ := u.num
      set R₁ := u.denom
      have hR₁ : R₁ ≠ 0 := u.denom_ne_zero
      have hcop : IsCoprime P₁ R₁ := u.isCoprime_num_denom
      have hu_eq : emb P₁ / emb R₁ = u := RatFunc.num_div_denom u
      rw [← hu_eq, homPoly_eval_div Q (le_of_eq hQn) P₁ R₁ hR₁] at heval
      have hR₁_emb : emb R₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hR₁
      have hhom0 : homPoly Q (m + 1) P₁ R₁ = 0 :=
        emb_injective (by rw [map_zero]; exact (div_eq_zero_iff.mp heval).resolve_right (pow_ne_zero _ hR₁_emb))
      -- Modulo `R₁`, only `i = m + 1` survives:
      have hdvd_R : R₁ ∣ C (Q.coeff (m + 1)) * P₁ ^ (m + 1) := by
        have hsplit : homPoly Q (m + 1) P₁ R₁ =
            (∑ i ∈ Finset.range (m + 1), C (Q.coeff i) * P₁ ^ i * R₁ ^ (m + 1 - i)) +
              C (Q.coeff (m + 1)) * P₁ ^ (m + 1) := by
          unfold homPoly
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum_dvd : R₁ ∣ ∑ i ∈ Finset.range (m + 1), C (Q.coeff i) * P₁ ^ i * R₁ ^ (m + 1 - i) := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          have hpos : 0 < m + 1 - i := by have := Finset.mem_range.mp hi; omega
          exact dvd_mul_of_dvd_right (dvd_pow_self R₁ hpos.ne') _
        rw [hsplit] at hhom0
        have heq_neg : C (Q.coeff (m + 1)) * P₁ ^ (m + 1) =
            -(∑ i ∈ Finset.range (m + 1), C (Q.coeff i) * P₁ ^ i * R₁ ^ (m + 1 - i)) :=
          eq_neg_of_add_eq_zero_right hhom0
        rw [heq_neg]
        exact dvd_neg.mpr hsum_dvd
      have hlead_ne : Q.coeff (m + 1) ≠ 0 := by rw [← hQn, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQ
      have hdvd_R' : R₁ ∣ P₁ ^ (m + 1) := by
        obtain ⟨W, hW⟩ := hdvd_R
        refine ⟨C (Q.coeff (m + 1))⁻¹ * W, ?_⟩
        calc P₁ ^ (m + 1) = C (Q.coeff (m + 1))⁻¹ * (C (Q.coeff (m + 1)) * P₁ ^ (m + 1)) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlead_ne, C_1, one_mul]
          _ = R₁ * (C (Q.coeff (m + 1))⁻¹ * W) := by rw [hW]; ring
      have huR : IsUnit R₁ := (hcop.symm.pow_right).isUnit_of_dvd' (dvd_refl R₁) hdvd_R'
      have hdegR0 : R₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huR
      -- Modulo `P₁`, only `i = 0` survives:
      have hdvd_P : P₁ ∣ C (Q.coeff 0) * R₁ ^ (m + 1) := by
        have hsplit0 : homPoly Q (m + 1) P₁ R₁ =
            C (Q.coeff 0) * R₁ ^ (m + 1) +
              ∑ i ∈ Finset.range (m + 1), C (Q.coeff (i + 1)) * P₁ ^ (i + 1) * R₁ ^ (m - i) := by
          unfold homPoly
          rw [Finset.sum_range_succ']
          simp only [pow_zero, mul_one, Nat.sub_zero, add_comm, Nat.succ_sub_succ_eq_sub]
        have hsum_dvd : P₁ ∣ ∑ i ∈ Finset.range (m + 1), C (Q.coeff (i + 1)) * P₁ ^ (i + 1) * R₁ ^ (m - i) := by
          refine Finset.dvd_sum fun i _ ↦ ?_
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self P₁ (Nat.succ_ne_zero i)) _) _
        rw [hsplit0] at hhom0
        have heq_neg : C (Q.coeff 0) * R₁ ^ (m + 1) =
            -(∑ i ∈ Finset.range (m + 1), C (Q.coeff (i + 1)) * P₁ ^ (i + 1) * R₁ ^ (m - i)) :=
          eq_neg_of_add_eq_zero_left hhom0
        rw [heq_neg]
        exact dvd_neg.mpr hsum_dvd
      have hdvd_P' : P₁ ∣ R₁ ^ (m + 1) := by
        obtain ⟨W, hW⟩ := hdvd_P
        refine ⟨C (Q.coeff 0)⁻¹ * W, ?_⟩
        calc R₁ ^ (m + 1) = C (Q.coeff 0)⁻¹ * (C (Q.coeff 0) * R₁ ^ (m + 1)) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
          _ = P₁ * (C (Q.coeff 0)⁻¹ * W) := by rw [hW]; ring
      have huP : IsUnit P₁ := (hcop.pow_right).isUnit_of_dvd' (dvd_refl P₁) hdvd_P'
      have hdegP0 : P₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huP
      rw [hdegP0, hdegR0] at hdeg
      exact lt_irrefl 0 hdeg

/-- **CB1 (`substHom`).** Substitution `X ↦ u` as a field endomorphism `RatFunc K →+* RatFunc K` when `u` has positive degree. -/
def substHom (u : RatFunc K) (hdeg : 0 < max u.num.natDegree u.denom.natDegree) :
    RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom RatFunc.C u) fun _ hs ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (eval₂_C_ne_zero_of_pos_deg hdeg (mem_nonZeroDivisors_iff_ne_zero.mp hs))

theorem substHom_emb (u : RatFunc K) (hdeg : 0 < max u.num.natDegree u.denom.natDegree) (P : K[X]) :
    substHom u hdeg (emb P) = P.eval₂ RatFunc.C u :=
  RatFunc.liftRingHom_algebraMap _ _ P

theorem substHom_C (u : RatFunc K) (hdeg : 0 < max u.num.natDegree u.denom.natDegree) (c : K) :
    substHom u hdeg (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C]
  change substHom u hdeg (emb (C c)) = RatFunc.C c
  rw [substHom_emb, eval₂_C]

/-- Degree and coprimality of `homPoly P₂ d₂ P₁ Q₁` and `homPoly Q₂ d₂ P₁ Q₁`. -/
theorem homPoly_coprime_and_maxDeg {P₁ Q₁ P₂ Q₂ : K[X]}
    (hcop₁ : IsCoprime P₁ Q₁) (hcop₂ : IsCoprime P₂ Q₂)
    (hQ₁ : Q₁ ≠ 0)
    (hd₁ : 0 < max P₁.natDegree Q₁.natDegree) :
    let d₂ := max P₂.natDegree Q₂.natDegree
    IsCoprime (homPoly P₂ d₂ P₁ Q₁) (homPoly Q₂ d₂ P₁ Q₁) ∧
      max (homPoly P₂ d₂ P₁ Q₁).natDegree (homPoly Q₂ d₂ P₁ Q₁).natDegree =
        d₂ * max P₁.natDegree Q₁.natDegree := by
  intro d₂
  set d₁ := max P₁.natDegree Q₁.natDegree
  have hP₁_le : P₁.natDegree ≤ d₁ := le_max_left _ _
  have hQ₁_le : Q₁.natDegree ≤ d₁ := le_max_right _ _
  have hP₂_le : P₂.natDegree ≤ d₂ := le_max_left _ _
  have hQ₂_le : Q₂.natDegree ≤ d₂ := le_max_right _ _
  have hdeg_le : ∀ R : K[X], R.natDegree ≤ d₂ → (homPoly R d₂ P₁ Q₁).natDegree ≤ d₂ * d₁ := by
    intro R _
    unfold homPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi_le : i ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    calc (C (R.coeff i) * (P₁ ^ i * Q₁ ^ (d₂ - i))).natDegree
        ≤ (P₁ ^ i * Q₁ ^ (d₂ - i)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (P₁ ^ i).natDegree + (Q₁ ^ (d₂ - i)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ i * P₁.natDegree + (d₂ - i) * Q₁.natDegree :=
          add_le_add (Polynomial.natDegree_pow_le) (Polynomial.natDegree_pow_le)
      _ ≤ i * d₁ + (d₂ - i) * d₁ :=
          add_le_add (Nat.mul_le_mul_left i hP₁_le) (Nat.mul_le_mul_left (d₂ - i) hQ₁_le)
      _ = d₂ * d₁ := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]
  -- First prove `IsCoprime`:
  have hcop_out : IsCoprime (homPoly P₂ d₂ P₁ Q₁) (homPoly Q₂ d₂ P₁ Q₁) := by
    classical
    by_contra hnc
    have hnot_zero : ¬ (homPoly P₂ d₂ P₁ Q₁ = 0 ∧ homPoly Q₂ d₂ P₁ Q₁ = 0) := by
      rintro ⟨hzP, hzQ⟩
      have hu_deg : 0 < max (emb P₁ / emb Q₁).num.natDegree (emb P₁ / emb Q₁).denom.natDegree := by
        obtain ⟨c, hc0, hnum, hden⟩ : ∃ c : K, c ≠ 0 ∧ (emb P₁ / emb Q₁).num = C c * P₁ ∧
            (emb P₁ / emb Q₁).denom = C c * Q₁ := by
          have h0 : emb Q₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hQ₁
          have heq : emb (emb P₁ / emb Q₁).num / emb (emb P₁ / emb Q₁).denom = emb P₁ / emb Q₁ :=
            RatFunc.num_div_denom _
          have hcross : (emb P₁ / emb Q₁).num * Q₁ = P₁ * (emb P₁ / emb Q₁).denom := by
            apply emb_injective; simp only [map_mul]
            exact (div_eq_div_iff ((map_ne_zero_iff _ emb_injective).mpr (RatFunc.denom_ne_zero _)) h0).mp heq
          have hdvd1 : Q₁ ∣ (emb P₁ / emb Q₁).denom :=
            hcop₁.symm.dvd_of_dvd_mul_left (Dvd.intro_left (emb P₁ / emb Q₁).num hcross)
          have hdvd2 : (emb P₁ / emb Q₁).denom ∣ Q₁ :=
            (RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left (Dvd.intro_left P₁ hcross.symm)
          obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd1 hdvd2
          obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
          refine ⟨c, hc_unit.ne_zero, ?_, ?_⟩
          · have hden_eq : (emb P₁ / emb Q₁).denom = C c * Q₁ := by rw [← hu, ← hc_eq, mul_comm]
            rw [hden_eq] at hcross
            exact mul_right_cancel₀ hQ₁ (by linear_combination hcross)
          · rw [← hu, ← hc_eq, mul_comm]
        rw [hnum, hden, Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_C_mul hc0]
        exact hd₁
      rcases ne_or_eq P₂ 0 with hP₂0 | rfl
      · have hev := eval₂_C_ne_zero_of_pos_deg hu_deg hP₂0
        rw [homPoly_eval_div P₂ hP₂_le P₁ Q₁ hQ₁, hzP, map_zero, zero_div] at hev
        exact hev rfl
      · have hQ₂0 : Q₂ ≠ 0 := fun h0 ↦ not_isCoprime_zero_zero (h0 ▸ hcop₂)
        have hev := eval₂_C_ne_zero_of_pos_deg hu_deg hQ₂0
        rw [homPoly_eval_div Q₂ hQ₂_le P₁ Q₁ hQ₁, hzQ, map_zero, zero_div] at hev
        exact hev rfl
    set G := EuclideanDomain.gcd (homPoly P₂ d₂ P₁ Q₁) (homPoly Q₂ d₂ P₁ Q₁)
    have hG_dvd_P : G ∣ homPoly P₂ d₂ P₁ Q₁ := EuclideanDomain.gcd_dvd_left _ _
    have hG_dvd_Q : G ∣ homPoly Q₂ d₂ P₁ Q₁ := EuclideanDomain.gcd_dvd_right _ _
    have hG_nu : ¬ IsUnit G := fun hu ↦ hnc (isCoprime_of_dvd _ _ hnot_zero fun z hzu _ hP hQ ↦
      hzu (isUnit_of_dvd_unit (show z ∣ G from EuclideanDomain.dvd_gcd hP hQ) hu))
    have hG_ne0 : G ≠ 0 := fun h0 ↦ hnot_zero ⟨eq_zero_of_zero_dvd (h0 ▸ hG_dvd_P), eq_zero_of_zero_dvd (h0 ▸ hG_dvd_Q)⟩
    obtain ⟨π, hπ, hπG⟩ := WfDvdMonoid.exists_irreducible_factor hG_nu hG_ne0
    have hπP : π ∣ homPoly P₂ d₂ P₁ Q₁ := hπG.trans hG_dvd_P
    have hπQ : π ∣ homPoly Q₂ d₂ P₁ Q₁ := hπG.trans hG_dvd_Q
    by_cases hπQ₁ : π ∣ Q₁
    · -- Modulo `π`, only the `i = d₂` term survives in both `homPoly P₂` and `homPoly Q₂`:
      have htop : ∀ R : K[X], π ∣ homPoly R d₂ P₁ Q₁ → π ∣ C (R.coeff d₂) * P₁ ^ d₂ := by
        intro R hπR
        have hsplit : homPoly R d₂ P₁ Q₁ =
            (∑ i ∈ Finset.range d₂, C (R.coeff i) * P₁ ^ i * Q₁ ^ (d₂ - i)) + C (R.coeff d₂) * P₁ ^ d₂ := by
          unfold homPoly
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hlow : π ∣ ∑ i ∈ Finset.range d₂, C (R.coeff i) * P₁ ^ i * Q₁ ^ (d₂ - i) := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          have hpos : 0 < d₂ - i := by have := Finset.mem_range.mp hi; omega
          exact dvd_mul_of_dvd_right (hπQ₁.trans (dvd_pow_self Q₁ hpos.ne')) _
        rw [hsplit] at hπR
        exact (dvd_add_right hlow).mp hπR
      have hcoeff_ne : P₂.coeff d₂ ≠ 0 ∨ Q₂.coeff d₂ ≠ 0 := by
        rcases Nat.eq_zero_or_pos d₂ with hd₂0 | hd₂_pos
        · by_contra hboth; push Not at hboth
          have hP₂_0 : P₂ = 0 := Polynomial.ext fun n ↦ by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simpa [hd₂0] using hboth.1
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hQ₂_0 : Q₂ = 0 := Polynomial.ext fun n ↦ by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simpa [hd₂0] using hboth.2
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact not_isCoprime_zero_zero (hP₂_0 ▸ hQ₂_0 ▸ hcop₂)
        · rcases max_choice P₂.natDegree Q₂.natDegree with h1 | h2
          · left
            have hd_eq : d₂ = P₂.natDegree := h1
            rw [hd_eq, coeff_natDegree]
            exact leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [hd_eq, h0, natDegree_zero] at hd₂_pos; omega
          · right
            have hd_eq : d₂ = Q₂.natDegree := h2
            rw [hd_eq, coeff_natDegree]
            exact leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [hd_eq, h0, natDegree_zero] at hd₂_pos; omega
      have hπP₁_pow : π ∣ P₁ ^ d₂ := by
        rcases hcoeff_ne with hcP | hcQ
        · obtain ⟨W, hW⟩ := htop P₂ hπP
          refine ⟨C (P₂.coeff d₂)⁻¹ * W, ?_⟩
          calc P₁ ^ d₂ = C (P₂.coeff d₂)⁻¹ * (C (P₂.coeff d₂) * P₁ ^ d₂) := by
                rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcP, C_1, one_mul]
            _ = π * (C (P₂.coeff d₂)⁻¹ * W) := by rw [hW]; ring
        · obtain ⟨W, hW⟩ := htop Q₂ hπQ
          refine ⟨C (Q₂.coeff d₂)⁻¹ * W, ?_⟩
          calc P₁ ^ d₂ = C (Q₂.coeff d₂)⁻¹ * (C (Q₂.coeff d₂) * P₁ ^ d₂) := by
                rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcQ, C_1, one_mul]
            _ = π * (C (Q₂.coeff d₂)⁻¹ * W) := by rw [hW]; ring
      have hπP₁ : π ∣ P₁ := hπ.prime.dvd_of_dvd_pow hπP₁_pow
      exact hπ.not_isUnit (hcop₁.isUnit_of_dvd' hπP₁ hπQ₁)
    · -- `¬ (π ∣ Q₁)`: in the residue ring `K[X] ⧸ Ideal.span {π}`, `Q₁` is invertible!
      let I := Ideal.span ({π} : Set K[X])
      let qmap : K[X] →+* (K[X] ⧸ I) := Ideal.Quotient.mk I
      have hcop_πQ₁ : IsCoprime π Q₁ := hπ.coprime_iff_not_dvd.mpr hπQ₁
      obtain ⟨u, v, huv⟩ := hcop_πQ₁
      have hvQ : qmap v * qmap Q₁ = 1 := by
        have h1 := congrArg qmap huv
        have hπ0 : qmap π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp only [map_add, map_mul, hπ0, mul_zero, zero_add, map_one] at h1
        exact h1
      have hhom_mod : ∀ R : K[X], R.natDegree ≤ d₂ →
          qmap (homPoly R d₂ P₁ Q₁) = qmap Q₁ ^ d₂ * R.eval₂ (qmap.comp C) (qmap P₁ * qmap v) := by
        intro R hR
        unfold homPoly
        rw [Polynomial.eval₂_eq_sum_range' (qmap.comp C) (Nat.lt_succ_of_le hR) (qmap P₁ * qmap v), map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : qmap Q₁ ^ d₂ = qmap Q₁ ^ i * qmap Q₁ ^ (d₂ - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        have hvQi : (qmap v * qmap Q₁) ^ i = 1 := by rw [hvQ, one_pow]
        simp only [map_mul, map_pow, RingHom.comp_apply]
        rw [hpow, mul_pow]
        calc qmap (C (R.coeff i)) * qmap P₁ ^ i * qmap Q₁ ^ (d₂ - i)
            = qmap (C (R.coeff i)) * qmap P₁ ^ i * qmap Q₁ ^ (d₂ - i) * 1 := (mul_one _).symm
          _ = qmap (C (R.coeff i)) * qmap P₁ ^ i * qmap Q₁ ^ (d₂ - i) * (qmap v * qmap Q₁) ^ i := by rw [hvQi]
          _ = qmap Q₁ ^ i * qmap Q₁ ^ (d₂ - i) *
                (qmap (C (R.coeff i)) * (qmap P₁ ^ i * qmap v ^ i)) := by ring
      have hP0 : qmap (homPoly P₂ d₂ P₁ Q₁) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hπP)
      have hQ0 : qmap (homPoly Q₂ d₂ P₁ Q₁) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hπQ)
      have hevP : P₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v) = 0 := by
        have h := (hhom_mod P₂ hP₂_le).symm.trans hP0
        have hinv : qmap v ^ d₂ * qmap Q₁ ^ d₂ = 1 := by rw [← mul_pow, hvQ, one_pow]
        calc P₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v)
            = (qmap v ^ d₂ * qmap Q₁ ^ d₂) * P₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v) := by rw [hinv, one_mul]
          _ = qmap v ^ d₂ * (qmap Q₁ ^ d₂ * P₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v)) := by ring
          _ = 0 := by rw [h, mul_zero]
      have hevQ : Q₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v) = 0 := by
        have h := (hhom_mod Q₂ hQ₂_le).symm.trans hQ0
        have hinv : qmap v ^ d₂ * qmap Q₁ ^ d₂ = 1 := by rw [← mul_pow, hvQ, one_pow]
        calc Q₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v)
            = (qmap v ^ d₂ * qmap Q₁ ^ d₂) * Q₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v) := by rw [hinv, one_mul]
          _ = qmap v ^ d₂ * (qmap Q₁ ^ d₂ * Q₂.eval₂ (qmap.comp C) (qmap P₁ * qmap v)) := by ring
          _ = 0 := by rw [h, mul_zero]
      obtain ⟨A₂, B₂, hbez⟩ := hcop₂
      have h1 := congrArg (Polynomial.eval₂ (qmap.comp C) (qmap P₁ * qmap v)) hbez
      simp only [eval₂_add, eval₂_mul, hevP, hevQ, mul_zero, add_zero, eval₂_one] at h1
      have h1_0 : (0 : K[X] ⧸ I) = 1 := h1
      have h1_mem : (1 : K[X]) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h1_0.symm
      exact hπ.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1_mem))
  refine ⟨hcop_out, le_antisymm (max_le (hdeg_le P₂ hP₂_le) (hdeg_le Q₂ hQ₂_le)) ?_⟩
  rcases Nat.eq_zero_or_pos d₂ with hd₂0 | hd₂_pos
  · rw [hd₂0, zero_mul]; exact Nat.zero_le _
  · -- Top coefficient at `d₂ * d₁`:
    have hcoeff_top : ∀ R : K[X], (homPoly R d₂ P₁ Q₁).coeff (d₂ * d₁) =
        ∑ i ∈ Finset.range (d₂ + 1), R.coeff i * P₁.coeff d₁ ^ i * Q₁.coeff d₁ ^ (d₂ - i) := by
      intro R
      unfold homPoly
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, coeff_C_mul]
      have hd_eq : d₂ * d₁ = i * d₁ + (d₂ - i) * d₁ := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]
      rw [hd_eq, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i hP₁_le))
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d₂ - i) hQ₁_le)),
        Polynomial.coeff_pow_of_natDegree_le hP₁_le, Polynomial.coeff_pow_of_natDegree_le hQ₁_le, mul_assoc]
    by_contra hlt
    push Not at hlt
    have hcP0 : (homPoly P₂ d₂ P₁ Q₁).coeff (d₂ * d₁) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt hlt)
    have hcQ0 : (homPoly Q₂ d₂ P₁ Q₁).coeff (d₂ * d₁) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((le_max_right _ _).trans_lt hlt)
    rw [hcoeff_top P₂] at hcP0
    rw [hcoeff_top Q₂] at hcQ0
    by_cases hβ : Q₁.coeff d₁ = 0
    · have hα : P₁.coeff d₁ ≠ 0 := by
        rcases max_choice P₁.natDegree Q₁.natDegree with h1 | h2
        · have hd₁_eq : d₁ = P₁.natDegree := h1
          rw [hd₁_eq, coeff_natDegree]
          exact leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0, natDegree_zero] at hd₁_eq; omega
        · have hd₁_eq : d₁ = Q₁.natDegree := h2
          rw [hd₁_eq, coeff_natDegree] at hβ
          exact absurd (leadingCoeff_eq_zero.mp hβ) hQ₁
      have hterm : ∀ R : K[X],
          (∑ i ∈ Finset.range (d₂ + 1), R.coeff i * P₁.coeff d₁ ^ i * Q₁.coeff d₁ ^ (d₂ - i)) =
            R.coeff d₂ * P₁.coeff d₁ ^ d₂ := by
        intro R
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hz : (∑ i ∈ Finset.range d₂, R.coeff i * P₁.coeff d₁ ^ i * Q₁.coeff d₁ ^ (d₂ - i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hpos : 0 < d₂ - i := by have := Finset.mem_range.mp hi; omega
          rw [hβ, zero_pow hpos.ne', mul_zero]
        rw [hz, zero_add]
      rw [hterm P₂] at hcP0
      rw [hterm Q₂] at hcQ0
      have hP₂c : P₂.coeff d₂ = 0 := (mul_eq_zero.mp hcP0).resolve_right (pow_ne_zero d₂ hα)
      have hQ₂c : Q₂.coeff d₂ = 0 := (mul_eq_zero.mp hcQ0).resolve_right (pow_ne_zero d₂ hα)
      rcases max_choice P₂.natDegree Q₂.natDegree with h1 | h2
      · have hd₂_eq : d₂ = P₂.natDegree := h1
        rw [hd₂_eq, coeff_natDegree] at hP₂c
        have h0 := leadingCoeff_eq_zero.mp hP₂c
        rw [h0, natDegree_zero] at hd₂_eq; omega
      · have hd₂_eq : d₂ = Q₂.natDegree := h2
        rw [hd₂_eq, coeff_natDegree] at hQ₂c
        have h0 := leadingCoeff_eq_zero.mp hQ₂c
        rw [h0, natDegree_zero] at hd₂_eq; omega
    · -- `Q₁.coeff d₁ ≠ 0`: divide by `Q₁.coeff d₁ ^ d₂` to get a common root `P₁.coeff d₁ / Q₁.coeff d₁`!
      set x₀ : K := P₁.coeff d₁ / Q₁.coeff d₁
      have heval_eq : ∀ R : K[X], R.natDegree ≤ d₂ →
          (∑ i ∈ Finset.range (d₂ + 1), R.coeff i * P₁.coeff d₁ ^ i * Q₁.coeff d₁ ^ (d₂ - i)) =
            Q₁.coeff d₁ ^ d₂ * R.eval x₀ := by
        intro R hR
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : Q₁.coeff d₁ ^ d₂ = Q₁.coeff d₁ ^ i * Q₁.coeff d₁ ^ (d₂ - i) := by
          rw [← pow_add, Nat.add_sub_of_le hi_le]
        dsimp [x₀]
        rw [div_pow, hpow]
        field_simp [hβ]
      rw [heval_eq P₂ hP₂_le] at hcP0
      rw [heval_eq Q₂ hQ₂_le] at hcQ0
      have hevP : P₂.eval x₀ = 0 := (mul_eq_zero.mp hcP0).resolve_left (pow_ne_zero d₂ hβ)
      have hevQ : Q₂.eval x₀ = 0 := (mul_eq_zero.mp hcQ0).resolve_left (pow_ne_zero d₂ hβ)
      obtain ⟨A₂, B₂, hbez⟩ := hcop₂
      have h1 := congrArg (Polynomial.eval x₀) hbez
      simp only [eval_add, eval_mul, hevP, hevQ, mul_zero, add_zero, eval_one] at h1
      exact zero_ne_one h1

theorem topGood {A B : RatFunc K} (h2 : (2 : K) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Good (⊤ : ValuationSubring (RatFunc K)) ⟨A, Subring.mem_top A⟩ ⟨B, Subring.mem_top B⟩ := by
  have h2R : (2 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat RatFunc.C 2]
    exact (map_ne_zero_iff _ RatFunc.C_injective).mpr h2
  exact
    { h2 := IsUnit.of_mul_eq_one ⟨(2 : RatFunc K)⁻¹, Subring.mem_top _⟩ (Subtype.ext (mul_inv_cancel₀ h2R))
      hΔ := IsUnit.of_mul_eq_one ⟨(4 * A ^ 3 + 27 * B ^ 2)⁻¹, Subring.mem_top _⟩ (Subtype.ext (mul_inv_cancel₀ hΔ)) }

instance instTopLocalHom (σ : RatFunc K →+* RatFunc K) :
    IsLocalHom (σ.comp (⊤ : ValuationSubring (RatFunc K)).subtype) :=
  ⟨fun x hx ↦ by
    have hx0 : (x : RatFunc K) ≠ 0 := fun h0 ↦ by
      have : (σ.comp (⊤ : ValuationSubring (RatFunc K)).subtype) x = 0 := by
        change σ (x : RatFunc K) = 0; rw [h0, map_zero]
      exact hx.ne_zero this
    exact IsUnit.of_mul_eq_one ⟨(x : RatFunc K)⁻¹, Subring.mem_top _⟩ (Subtype.ext (mul_inv_cancel₀ hx0))⟩

/-- Field endomorphism on `WeierstrassCurve.Affine.Point` via `ReductionOfPoints.redHom` on `⊤`. -/
def mapCurveHom [DecidableEq (RatFunc K)] {A B : RatFunc K} (h2 : (2 : K) ≠ 0)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (σ : RatFunc K →+* RatFunc K) :
    (short A B).Point →+ (short (σ A) (σ B)).Point :=
  redHom (σ.comp (⊤ : ValuationSubring (RatFunc K)).subtype) (topGood h2 hΔ)

theorem mapCurveHom_some [DecidableEq (RatFunc K)] {A B : RatFunc K} (h2 : (2 : K) ≠ 0)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (σ : RatFunc K →+* RatFunc K)
    {X Y : RatFunc K} (h : (short A B).Nonsingular X Y) :
    ∃ h' : (short (σ A) (σ B)).Nonsingular (σ X) (σ Y),
      mapCurveHom h2 hΔ σ (.some X Y h) = .some (σ X) (σ Y) h' := by
  unfold mapCurveHom
  exact red_some_coords (σ.comp (⊤ : ValuationSubring (RatFunc K)).subtype) (topGood h2 hΔ)
    h ⟨X, Subring.mem_top X⟩ ⟨Y, Subring.mem_top Y⟩ rfl rfl

/-- Extract `(X₁, Y₁, h₁)` from `0 < uDeg a₂ b₂ f₁ φ`. -/
theorem exists_some_of_uDeg_pos {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    ∃ X₁ Y₁ h₁, φ = .some X₁ Y₁ h₁ := by
  cases φ with
  | zero => exfalso; rw [show (WeierstrassCurve.Affine.Point.zero : (twist a₂ b₂ f₁).Point) = 0 from rfl, uDeg_zero] at hφ; omega
  | some X₁ Y₁ h₁ => exact ⟨X₁, Y₁, h₁, rfl⟩

theorem monic_cubic_poly (a₂ b₂ : K) : (X ^ 3 + C a₂ * X + C b₂ : K[X]).Monic := by
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  calc (C a₂ * X + C b₂).degree
      ≤ max (C a₂ * X).degree (C b₂).degree := Polynomial.degree_add_le _ _
    _ ≤ max 1 0 := max_le (by
        calc (C a₂ * X).degree ≤ (C a₂).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
          _ = 1 := zero_add 1
          _ ≤ max 1 0 := le_max_left 1 0) (Polynomial.degree_C_le.trans (le_max_right 1 0))
    _ < 3 := by decide

noncomputable def compX1 {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) : RatFunc K :=
  Classical.choose (exists_some_of_uDeg_pos hφ)

noncomputable def compY1 {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) : RatFunc K :=
  Classical.choose (Classical.choose_spec (exists_some_of_uDeg_pos hφ))

theorem compH1 {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    (twist a₂ b₂ f₁).Nonsingular (compX1 hφ) (compY1 hφ) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_some_of_uDeg_pos hφ)))

theorem compPhiEq {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    φ = .some (compX1 hφ) (compY1 hφ) (compH1 hφ) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_some_of_uDeg_pos hφ)))

theorem compU1Deg {a₂ b₂ : K} {f₁ : K[X]} {φ : (twist a₂ b₂ f₁).Point}
    (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    0 < max (compX1 hφ / emb f₁).num.natDegree (compX1 hφ / emb f₁).denom.natDegree := by
  have heq := compPhiEq hφ
  rw [heq] at hφ
  exact hφ

theorem compSigmaF2 {a₂ b₂ : K} {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    substHom (compX1 hφ / emb f₁) (compU1Deg hφ) (emb (X ^ 3 + C a₂ * X + C b₂)) =
      emb f₁ * (compY1 hφ / emb f₁ ^ 2) ^ 2 := by
  have hf₁_emb : emb f₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf₁
  have heq₁ : (compY1 hφ) ^ 2 =
      (compX1 hφ) ^ 3 + emb (C a₂) * emb f₁ ^ 2 * compX1 hφ + emb (C b₂) * emb f₁ ^ 3 :=
    (equation_short (emb (C a₂) * emb f₁ ^ 2) (emb (C b₂) * emb f₁ ^ 3)
      (compX1 hφ) (compY1 hφ)).mp (And.left (compH1 hφ))
  rw [substHom_emb]
  simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, ← RatFunc.algebraMap_C]
  change (compX1 hφ / emb f₁) ^ 3 + emb (C a₂) * (compX1 hφ / emb f₁) + emb (C b₂) =
    emb f₁ * (compY1 hφ / emb f₁ ^ 2) ^ 2
  field_simp [hf₁_emb]
  linear_combination -heq₁

theorem compW1Ne {a₂ b₂ : K} {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    compY1 hφ / emb f₁ ^ 2 ≠ 0 := fun hw0 ↦ by
  have hf₂_ne : (X ^ 3 + C a₂ * X + C b₂ : K[X]) ≠ 0 := (monic_cubic_poly a₂ b₂).ne_zero
  have h0 : (X ^ 3 + C a₂ * X + C b₂ : K[X]).eval₂ RatFunc.C (compX1 hφ / emb f₁) = 0 := by
    rw [← substHom_emb (compX1 hφ / emb f₁) (compU1Deg hφ) _, compSigmaF2 hf₁ hφ,
      hw0, sq, mul_zero, mul_zero]
  exact eval₂_C_ne_zero_of_pos_deg (compU1Deg hφ) hf₂_ne h0

theorem compDiscR (a₂ b₂ : K) {a₃ b₃ : K} (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0) :
    4 * (emb (C a₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 2) ^ 3 +
      27 * (emb (C b₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 3) ^ 2 ≠ 0 := by
  have hf₂_emb : emb (X ^ 3 + C a₂ * X + C b₂ : K[X]) ≠ 0 :=
    (map_ne_zero_iff _ emb_injective).mpr (monic_cubic_poly a₂ b₂).ne_zero
  have e : 4 * (emb (C a₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 2) ^ 3 +
      27 * (emb (C b₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 3) ^ 2 =
      emb (C (4 * a₃ ^ 3 + 27 * b₃ ^ 2)) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 6 := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  rw [e]
  exact mul_ne_zero ((map_ne_zero_iff _ emb_injective).mpr (Polynomial.C_ne_zero.mpr hd₃))
    (pow_ne_zero 6 hf₂_emb)

theorem compDiscF1 {a₃ b₃ : K} (h2 : (2 : K) ≠ 0) (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0)
    {f₁ : K[X]} (hf₁ : f₁ ≠ 0) :
    (short (emb (C a₃) * emb f₁ ^ 2) (emb (C b₃) * emb f₁ ^ 3)).Δ ≠ 0 := by
  have hf₁_emb : emb f₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf₁
  apply short_Δ_ne_zero
  · rw [← map_ofNat RatFunc.C 2]; exact (map_ne_zero_iff _ RatFunc.C_injective).mpr h2
  · have e : 4 * (emb (C a₃) * emb f₁ ^ 2) ^ 3 + 27 * (emb (C b₃) * emb f₁ ^ 3) ^ 2 =
        emb (C (4 * a₃ ^ 3 + 27 * b₃ ^ 2)) * emb f₁ ^ 6 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [e]
    exact mul_ne_zero ((map_ne_zero_iff _ emb_injective).mpr (Polynomial.C_ne_zero.mpr hd₃))
      (pow_ne_zero 6 hf₁_emb)

theorem compAEq {a₂ b₂ : K} (a₃ : K) {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    substHom (compX1 hφ / emb f₁) (compU1Deg hφ) (emb (C a₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 2) =
      (emb (C a₃) * emb f₁ ^ 2) * (compY1 hφ / emb f₁ ^ 2) ^ 4 := by
  rw [map_mul, map_pow, show emb (C a₃) = RatFunc.C a₃ from RatFunc.algebraMap_C a₃,
    substHom_C, compSigmaF2 hf₁ hφ]
  ring

theorem compBEq {a₂ b₂ : K} (b₃ : K) {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    substHom (compX1 hφ / emb f₁) (compU1Deg hφ) (emb (C b₃) * emb (X ^ 3 + C a₂ * X + C b₂) ^ 3) =
      (emb (C b₃) * emb f₁ ^ 3) * (compY1 hφ / emb f₁ ^ 2) ^ 6 := by
  rw [map_mul, map_pow, show emb (C b₃) = RatFunc.C b₃ from RatFunc.algebraMap_C b₃,
    substHom_C, compSigmaF2 hf₁ hφ]
  ring

/-- **CB2 (`compRight`).** Right-composition `ψ ↦ ψ ∘ φ` as an additive group homomorphism from
`(twist a₃ b₃ (X³ + C a₂ * X + C b₂)).Point` to `(twist a₃ b₃ f₁).Point`, whenever `0 < uDeg a₂ b₂ f₁ φ`. -/
def compRight [DecidableEq (RatFunc K)] {a₂ b₂ a₃ b₃ : K} (h2 : (2 : K) ≠ 0)
    (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0) {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ) :
    (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point →+ (twist a₃ b₃ f₁).Point :=
  (scaleHom (compDiscF1 h2 hd₃ hf₁) (compAEq a₃ hf₁ hφ) (compBEq b₃ hf₁ hφ)
    (mul_inv_cancel₀ (compW1Ne hf₁ hφ))).comp
    (mapCurveHom h2 (compDiscR a₂ b₂ hd₃) (substHom (compX1 hφ / emb f₁) (compU1Deg hφ)))

/-- Helper: `max(num.natDegree, denom.natDegree)` of `emb A / emb B` when `IsCoprime A B` and `B ≠ 0`. -/
theorem max_num_denom_natDegree_of_isCoprime {A B : K[X]} (hcop : IsCoprime A B) (hB : B ≠ 0) :
    max (emb A / emb B).num.natDegree (emb A / emb B).denom.natDegree = max A.natDegree B.natDegree := by
  have h0 : emb B ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hB
  have heq : emb (emb A / emb B).num / emb (emb A / emb B).denom = emb A / emb B :=
    RatFunc.num_div_denom _
  have hcross : (emb A / emb B).num * B = A * (emb A / emb B).denom := by
    apply emb_injective; simp only [map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff _ emb_injective).mpr (RatFunc.denom_ne_zero _)) h0).mp heq
  have hdvd1 : B ∣ (emb A / emb B).denom :=
    hcop.symm.dvd_of_dvd_mul_left (Dvd.intro_left (emb A / emb B).num hcross)
  have hdvd2 : (emb A / emb B).denom ∣ B :=
    (RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left (Dvd.intro_left A hcross.symm)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd1 hdvd2
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  have hden_eq : (emb A / emb B).denom = C c * B := by rw [← hu, ← hc_eq, mul_comm]
  have hnum_eq : (emb A / emb B).num = C c * A := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ hB (by linear_combination hcross)
  rw [hnum_eq, hden_eq, Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_C_mul hc0]

/-- **CB3 (`uDeg_compRight`).** Degree is multiplicative under right-composition:
`uDeg a₃ b₃ f₁ (compRight φ ψ) = uDeg a₃ b₃ f₂ ψ * uDeg a₂ b₂ f₁ φ`. -/
theorem uDeg_compRight [DecidableEq (RatFunc K)] {a₂ b₂ a₃ b₃ : K} (h2 : (2 : K) ≠ 0)
    (hd₃ : 4 * a₃ ^ 3 + 27 * b₃ ^ 2 ≠ 0) {f₁ : K[X]} (hf₁ : f₁ ≠ 0)
    {φ : (twist a₂ b₂ f₁).Point} (hφ : 0 < uDeg a₂ b₂ f₁ φ)
    (ψ : (twist a₃ b₃ (X ^ 3 + C a₂ * X + C b₂)).Point) :
    uDeg a₃ b₃ f₁ (compRight h2 hd₃ hf₁ hφ ψ) =
      uDeg a₃ b₃ (X ^ 3 + C a₂ * X + C b₂) ψ * uDeg a₂ b₂ f₁ φ := by
  let f₂ : K[X] := X ^ 3 + C a₂ * X + C b₂
  cases ψ with
  | zero =>
    have e0 : (WeierstrassCurve.Affine.Point.zero : (twist a₃ b₃ f₂).Point) = 0 := rfl
    rw [e0, map_zero, uDeg_zero, uDeg_zero, zero_mul]
  | some X₂ Y₂ h₂ =>
    let X₁ : RatFunc K := compX1 hφ
    let Y₁ : RatFunc K := compY1 hφ
    have hφ_eq : φ = .some X₁ Y₁ (compH1 hφ) := compPhiEq hφ
    let u₁ : RatFunc K := X₁ / emb f₁
    let w₁ : RatFunc K := Y₁ / emb f₁ ^ 2
    let hu₁_deg := compU1Deg hφ
    let σ := substHom u₁ hu₁_deg
    have hf₁_emb : emb f₁ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr hf₁
    have hf₂_emb : emb f₂ ≠ 0 := (map_ne_zero_iff _ emb_injective).mpr (monic_cubic_poly a₂ b₂).ne_zero
    have hσ_f₂ : σ (emb f₂) = emb f₁ * w₁ ^ 2 := compSigmaF2 hf₁ hφ
    have hw₁_ne : w₁ ≠ 0 := compW1Ne hf₁ hφ
    have habs : ∃ Y₃ h₃, compRight h2 hd₃ hf₁ hφ (.some X₂ Y₂ h₂) = .some (σ X₂ * w₁⁻¹ ^ 2) Y₃ h₃ := by
      change ∃ Y₃ h₃, scaleHom (compDiscF1 h2 hd₃ hf₁) (compAEq a₃ hf₁ hφ) (compBEq b₃ hf₁ hφ)
        (mul_inv_cancel₀ (compW1Ne hf₁ hφ))
        (mapCurveHom h2 (compDiscR a₂ b₂ hd₃) σ (.some X₂ Y₂ h₂)) = .some (σ X₂ * w₁⁻¹ ^ 2) Y₃ h₃
      obtain ⟨hm', hm_eq⟩ := mapCurveHom_some h2 (compDiscR a₂ b₂ hd₃) σ h₂
      rw [hm_eq, scaleHom_some]
      exact ⟨_, _, rfl⟩
    obtain ⟨Y₃, h₃, hcomp_eq⟩ := habs
    rw [hcomp_eq]
    change max ((σ X₂ * w₁⁻¹ ^ 2) / emb f₁).num.natDegree ((σ X₂ * w₁⁻¹ ^ 2) / emb f₁).denom.natDegree =
      max (X₂ / emb f₂).num.natDegree (X₂ / emb f₂).denom.natDegree * uDeg a₂ b₂ f₁ φ
    -- Relate `(σ X₂ * w₁⁻¹ ^ 2) / emb f₁` to `σ (X₂ / emb f₂)`:
    let u₂ : RatFunc K := X₂ / emb f₂
    have hu_out : (σ X₂ * w₁⁻¹ ^ 2) / emb f₁ = σ u₂ := by
      have hX₂ : X₂ = u₂ * emb f₂ := by dsimp [u₂]; exact (div_mul_cancel₀ X₂ hf₂_emb).symm
      rw [hX₂, map_mul, hσ_f₂]
      field_simp [hf₁_emb, hw₁_ne]
    -- Express `σ u₂` via `homPoly`:
    set P₁ := u₁.num
    set Q₁ := u₁.denom
    set P₂ := u₂.num
    set Q₂ := u₂.denom
    set d₂ := max P₂.natDegree Q₂.natDegree
    have hQ₁ : Q₁ ≠ 0 := u₁.denom_ne_zero
    have hQ₂ : Q₂ ≠ 0 := u₂.denom_ne_zero
    have hu₁_div : emb P₁ / emb Q₁ = u₁ := RatFunc.num_div_denom u₁
    have hu₂_div : emb P₂ / emb Q₂ = u₂ := RatFunc.num_div_denom u₂
    have hσ_u₂ : σ u₂ = emb (homPoly P₂ d₂ P₁ Q₁) / emb (homPoly Q₂ d₂ P₁ Q₁) := by
      have hP₂_le : P₂.natDegree ≤ d₂ := le_max_left _ _
      have hQ₂_le : Q₂.natDegree ≤ d₂ := le_max_right _ _
      rw [← hu₂_div, map_div₀, substHom_emb, substHom_emb, ← hu₁_div,
        homPoly_eval_div P₂ hP₂_le P₁ Q₁ hQ₁,
        homPoly_eval_div Q₂ hQ₂_le P₁ Q₁ hQ₁]
      have hQ₁_emb : emb Q₁ ^ d₂ ≠ 0 := pow_ne_zero d₂ ((map_ne_zero_iff _ emb_injective).mpr hQ₁)
      exact div_div_div_cancel_right₀ hQ₁_emb _ _
    obtain ⟨hcop_hom, hdeg_hom⟩ := homPoly_coprime_and_maxDeg u₁.isCoprime_num_denom
      u₂.isCoprime_num_denom hQ₁ hu₁_deg
    have hhomQ_ne : homPoly Q₂ d₂ P₁ Q₁ ≠ 0 := by
      intro hz
      have hQ₂_le : Q₂.natDegree ≤ d₂ := le_max_right _ _
      have hev := eval₂_C_ne_zero_of_pos_deg hu₁_deg hQ₂
      rw [← hu₁_div, homPoly_eval_div Q₂ hQ₂_le P₁ Q₁ hQ₁, hz, map_zero, zero_div] at hev
      exact hev rfl
    have hmax_out : max ((σ X₂ * w₁⁻¹ ^ 2) / emb f₁).num.natDegree
        ((σ X₂ * w₁⁻¹ ^ 2) / emb f₁).denom.natDegree =
        d₂ * max P₁.natDegree Q₁.natDegree := by
      rw [hu_out, hσ_u₂, max_num_denom_natDegree_of_isCoprime hcop_hom hhomQ_ne]
      exact hdeg_hom
    -- Match `uDeg a₂ b₂ f₁ φ` with `max P₁.natDegree Q₁.natDegree`:
    rw [hφ_eq]
    exact hmax_out

end Composition

end

end Aperanton.TwistComposition

#print axioms Aperanton.TwistComposition.quadratic_eq_of_norm
#print axioms Aperanton.TwistComposition.linIndep_one_pi
#print axioms Aperanton.TwistComposition.comm_disc_smul_eq
#print axioms Aperanton.TwistComposition.eval₂_C_ne_zero_of_pos_deg
#print axioms Aperanton.TwistComposition.substHom
#print axioms Aperanton.TwistComposition.homPoly_coprime_and_maxDeg
#print axioms Aperanton.TwistComposition.compRight
#print axioms Aperanton.TwistComposition.uDeg_compRight
