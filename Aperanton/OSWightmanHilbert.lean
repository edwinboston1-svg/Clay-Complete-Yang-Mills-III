/-
  Aperanton/OSWightmanHilbert.lean — ΑΝΑΣΥΣΤΑΣΙΣ (`anasystasis` / `ansy_`), Pillar I:
    Zero-Sorry Lean 4 Mechanization of Infinite-Dimensional Osterwalder–Schrader
    Hilbert-Space Reconstruction, Dyadic Iterated Cauchy–Schwarz Contraction Semigroups,
    Prefactor-Eliminating Continuum Mass-Gap Transfer, Vacuum Uniqueness,
    Right-Half-Plane / Forward-Tube Holomorphic Wightman Continuation, and
    Källén–Lehmann / Canonical Free-Field Exclusion.

  Serves: `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`,
          `STDLIB/scripts/anasystasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Osterwalder–Schrader Hilbert Space, Mass-Gap Semigroup, and Wightman Continuation

Mechanizes Pillar I of `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`.
-/

open Filter Set Topology ComplexConjugate
open scoped RealInnerProductSpace

namespace Aperanton

noncomputable section

/-! ## Section 1. Reflection-Positive Quotient and Completed OS Hilbert Space -/

/-- Reflection-positive Euclidean data on a real vector space `E` with unit vacuum `u0`
    and Euclidean `x_0`-shift action `shift t` (`t ≥ 0`). -/
structure OSData (E : Type*) [AddCommGroup E] [Module ℝ E] where
  S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  S_symm : ∀ x y : E, S x y = S y x
  S_nonneg : ∀ x : E, 0 ≤ S x x
  u0 : E
  S_u0 : S u0 u0 = 1
  shift : ℝ → (E →ₗ[ℝ] E)
  shift_zero : ∀ x : E, shift 0 x = x
  shift_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ x : E, shift (s + t) x = shift s (shift t x)
  shift_u0 : ∀ {t : ℝ}, 0 ≤ t → shift t u0 = u0
  shift_symm : ∀ {t : ℝ}, 0 ≤ t → ∀ x y : E, S (shift t x) y = S x (shift t y)
  shift_bdd : ∀ x : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 ≤ t → S (shift t x) (shift t x) ≤ M

section OSHilbertSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Osterwalder–Schrader Cauchy–Schwarz inequality `(S x y)^2 ≤ S x x * S y y`. -/
theorem os_cauchy_schwarz (D : OSData E) (x y : E) :
    (D.S x y) ^ 2 ≤ D.S x x * D.S y y := by
  have hquad : ∀ r : ℝ, 0 ≤ D.S x x + 2 * r * D.S x y + r ^ 2 * D.S y y := by
    intro r
    have h := D.S_nonneg (x + r • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    have hsym := D.S_symm y x
    rw [hsym] at h
    have hring : (D.S x) x + r * (D.S x) y + r * ((D.S x) y + r * (D.S y) y) =
        D.S x x + 2 * r * D.S x y + r ^ 2 * D.S y y := by ring
    linarith
  rcases eq_or_lt_of_le (D.S_nonneg y) with hy0 | hypos
  · have hxy0 : D.S x y = 0 := by
      by_contra hne
      have hq := hquad (-(D.S x x + 1) / (2 * D.S x y))
      rw [← hy0, mul_zero, add_zero] at hq
      have h2ne : 2 * D.S x y ≠ 0 := mul_ne_zero two_ne_zero hne
      have hmul : 2 * (-(D.S x x + 1) / (2 * D.S x y)) * D.S x y = -(D.S x x + 1) := by
        field_simp [h2ne]
      linarith
    rw [hxy0, ← hy0]
    norm_num
  · have hq := hquad (-(D.S x y / D.S y y))
    have hmul : 0 ≤ D.S y y * (D.S x x + 2 * (-(D.S x y / D.S y y)) * D.S x y +
        (-(D.S x y / D.S y y)) ^ 2 * D.S y y) := mul_nonneg hypos.le hq
    have hid : D.S y y * (D.S x x + 2 * (-(D.S x y / D.S y y)) * D.S x y +
        (-(D.S x y / D.S y y)) ^ 2 * D.S y y) = D.S x x * D.S y y - (D.S x y) ^ 2 := by
      field_simp [hypos.ne']
      ring
    linarith

lemma os_null_left (D : OSData E) {x : E} (hx : D.S x x = 0) (y : E) : D.S x y = 0 := by
  have hcs := os_cauchy_schwarz D x y
  rw [hx, zero_mul] at hcs
  nlinarith [sq_nonneg (D.S x y)]

lemma os_null_right (D : OSData E) (x : E) {y : E} (hy : D.S y y = 0) : D.S x y = 0 := by
  rw [D.S_symm x y]
  exact os_null_left D hy x

/-- The reflection-positivity null space `𝒩 = {x ∈ E | S x x = 0}`. -/
def osNullSubmodule (D : OSData E) : Submodule ℝ E where
  carrier := {x : E | D.S x x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change D.S (x + y) (x + y) = 0
    have hxy : D.S x y = 0 := os_null_left D hx y
    have hyx : D.S y x = 0 := os_null_left D hy x
    simp only [map_add, LinearMap.add_apply]
    change D.S x x + D.S y x + (D.S x y + D.S y y) = 0
    change D.S x x = 0 at hx
    change D.S y y = 0 at hy
    linarith
  smul_mem' := by
    intro c x hx
    change D.S (c • x) (c • x) = 0
    change D.S x x = 0 at hx
    simp [hx]

/-- Pre-Hilbert quotient `E ⧸ osNullSubmodule D`. -/
abbrev OSQuot (D : OSData E) := E ⧸ osNullSubmodule D

/-- Bilinear inner-product form descended to `OSQuot D`. -/
def osQuotBilin (D : OSData E) : OSQuot D →ₗ[ℝ] OSQuot D →ₗ[ℝ] ℝ :=
  Submodule.liftQ (osNullSubmodule D)
    { toFun := fun x ↦ Submodule.liftQ (osNullSubmodule D) (D.S x) (by
        intro y hy
        exact os_null_right D x hy)
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change D.S (x₁ + x₂) y = D.S x₁ y + D.S x₂ y
        simp
      map_smul' := fun r x ↦ by
        ext y
        change D.S (r • x) y = r * D.S x y
        simp }
    (by
      intro x hx
      ext y
      exact os_null_left D hx y)

@[simp]
theorem osQuotBilin_mk (D : OSData E) (x y : E) :
    osQuotBilin D (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = D.S x y := rfl

/-- `PreInnerProductSpace.Core` structure on `OSQuot D`. -/
@[instance_reducible]
def osQuotPreCore (D : OSData E) : PreInnerProductSpace.Core ℝ (OSQuot D) where
  inner q₁ q₂ := osQuotBilin D q₁ q₂
  conj_inner_symm q₁ q₂ := by
    refine Submodule.Quotient.induction_on _ q₁ fun x ↦
      Submodule.Quotient.induction_on _ q₂ fun y ↦ ?_
    change conj (D.S y x) = D.S x y
    simpa using D.S_symm y x
  re_inner_nonneg q := by
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change 0 ≤ RCLike.re (D.S x x)
    simpa using D.S_nonneg x
  add_left q₁ q₂ q₃ := by
    change osQuotBilin D (q₁ + q₂) q₃ = osQuotBilin D q₁ q₃ + osQuotBilin D q₂ q₃
    simp
  smul_left q₁ q₂ r := by
    change osQuotBilin D (r • q₁) q₂ = conj r * osQuotBilin D q₁ q₂
    simp

instance instSeminormedAddCommGroupOSQuot (D : OSData E) : SeminormedAddCommGroup (OSQuot D) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (OSQuot D) _ _ _ (osQuotPreCore D)

instance instInnerProductSpaceOSQuot (D : OSData E) : InnerProductSpace ℝ (OSQuot D) :=
  @InnerProductSpace.ofCore ℝ (OSQuot D) _ _ _ (osQuotPreCore D)

@[simp]
theorem osQuot_inner_mk (D : OSData E) (x y : E) :
    ⟪(Submodule.Quotient.mk x : OSQuot D), (Submodule.Quotient.mk y : OSQuot D)⟫ = D.S x y := rfl

theorem osQuot_norm_sq_mk (D : OSData E) (x : E) :
    ‖(Submodule.Quotient.mk x : OSQuot D)‖ ^ 2 = D.S x x := by
  rw [← real_inner_self_eq_norm_sq (Submodule.Quotient.mk x : OSQuot D)]
  rfl

theorem osQuot_norm_eq_zero_iff (D : OSData E) (q : OSQuot D) : ‖q‖ = 0 ↔ q = 0 := by
  refine Quotient.inductionOn' q fun x ↦ ?_
  change ‖(Submodule.Quotient.mk x : OSQuot D)‖ = 0 ↔
    (Submodule.Quotient.mk x : OSQuot D) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    have hsq : D.S x x = 0 := by
      rw [← osQuot_norm_sq_mk D x, h]
      norm_num
    exact hsq
  · intro hx
    change D.S x x = 0 at hx
    have hsq := osQuot_norm_sq_mk D x
    rw [hx] at hsq
    nlinarith [norm_nonneg (Submodule.Quotient.mk x : OSQuot D)]

/-- The completed Osterwalder–Schrader Hilbert space `ℋ = Completion (E ⧸ 𝒩)`. -/
abbrev OSHilbert (D : OSData E) := UniformSpace.Completion (OSQuot D)

/-- Canonical linear map embedding `E → OSHilbert D`. -/
def osEmbed (D : OSData E) : E →ₗ[ℝ] OSHilbert D :=
  (UniformSpace.Completion.toComplL (α := OSQuot D) (S := ℝ)).toLinearMap.comp
    (Submodule.mkQ (osNullSubmodule D))

@[simp]
theorem osEmbed_inner (D : OSData E) (x y : E) :
    ⟪osEmbed D x, osEmbed D y⟫ = D.S x y := by
  change ⟪((Submodule.Quotient.mk x : OSQuot D) : OSHilbert D),
    ((Submodule.Quotient.mk y : OSQuot D) : OSHilbert D)⟫ = D.S x y
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem osEmbed_norm_sq (D : OSData E) (x : E) :
    ‖osEmbed D x‖ ^ 2 = D.S x x := by
  rw [← real_inner_self_eq_norm_sq (osEmbed D x), osEmbed_inner]

/-- `OSQuot D` injects into `OSHilbert D` because `osNullSubmodule D` kills null vectors. -/
theorem osQuot_coe_injective (D : OSData E) :
    Function.Injective ((↑) : OSQuot D → OSHilbert D) := by
  intro q₁ q₂ h
  have hsub : (((q₁ - q₂ : OSQuot D) : OSHilbert D)) = 0 := by
    rw [UniformSpace.Completion.coe_sub, h, sub_self]
  have hnorm : ‖(q₁ - q₂ : OSQuot D)‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, hsub, norm_zero]
  exact sub_eq_zero.mp ((osQuot_norm_eq_zero_iff D (q₁ - q₂)).mp hnorm)

/-- The unit vacuum vector `Ω ∈ OSHilbert D`. -/
def osVacuum (D : OSData E) : OSHilbert D := osEmbed D D.u0

@[simp]
theorem osVacuum_norm (D : OSData E) : ‖osVacuum D‖ = 1 := by
  have hsq : ‖osVacuum D‖ ^ 2 = 1 := by
    rw [osVacuum, osEmbed_norm_sq, D.S_u0]
  have hnn : 0 ≤ ‖osVacuum D‖ := norm_nonneg _
  nlinarith

@[simp]
theorem osVacuum_inner_self (D : OSData E) : ⟪osVacuum D, osVacuum D⟫ = 1 := by
  rw [osVacuum, osEmbed_inner, D.S_u0]

/-! ## Section 2. Dyadic Iterated Cauchy–Schwarz Contraction & Continuous Semigroup -/

/-- Elementary dyadic root elimination: if `A^(2^r) ≤ B^(2^r) * C` for all `r : ℕ` with `B > 0`,
    then `A ≤ B` (eliminating any `r`-independent prefactor `C ≥ 0`). -/
theorem le_of_pow_two_pow_le_mul {A B C : ℝ} (_hA : 0 ≤ A) (hB : 0 < B) (_hC : 0 ≤ C)
    (h : ∀ r : ℕ, A ^ (2 ^ r) ≤ B ^ (2 ^ r) * C) : A ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  set δ : ℝ := A / B - 1
  have hδ : 0 < δ := by
    change 0 < A / B - 1
    rw [sub_pos, one_lt_div hB]
    exact hlt
  have h1δ : 1 + δ = A / B := add_sub_cancel 1 (A / B)
  obtain ⟨r, hr⟩ := exists_nat_gt (C / δ)
  have hr_le_pow : (r : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := Nat.cast_le.mpr r.lt_two_pow_self.le
  have hbern : 1 + ((2 ^ r : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (2 ^ r) :=
    one_add_mul_le_pow (by linarith) (2 ^ r)
  rw [h1δ, div_pow] at hbern
  have hBpow : 0 < B ^ (2 ^ r) := pow_pos hB (2 ^ r)
  have hdiv : A ^ (2 ^ r) / B ^ (2 ^ r) ≤ C := (div_le_iff₀ hBpow).mpr (by linarith [h r])
  have h1 : (r : ℝ) * δ ≤ C := by
    have hm : (r : ℝ) * δ ≤ ((2 ^ r : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hr_le_pow hδ.le
    linarith
  have h2 : C < (r : ℝ) * δ := (div_lt_iff₀ hδ).mp hr
  linarith

theorem os_shift_self_eq (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    D.S (D.shift t x) (D.shift t x) = D.S x (D.shift (2 * t) x) := by
  rw [D.shift_symm ht, ← D.shift_add ht ht x]
  have h2t : t + t = 2 * t := by ring
  rw [h2t]

/-- Dyadic iterated Cauchy–Schwarz bound:
    `S(τ_t x, τ_t x)^(2^r) ≤ S(x, x)^(2^r - 1) * S(τ_{2^r t} x, τ_{2^r t} x)`. -/
theorem os_dyadic_iterated_bound (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ∀ r : ℕ, (D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r) ≤
      (D.S x x) ^ (2 ^ r - 1) *
        D.S (D.shift ((2 ^ r : ℝ) * t) x) (D.shift ((2 ^ r : ℝ) * t) x) := by
  intro r
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have htr : 0 ≤ (2 ^ r : ℝ) * t := mul_nonneg (by positivity) ht
    have hstep1 : (D.S (D.shift ((2 ^ r : ℝ) * t) x) (D.shift ((2 ^ r : ℝ) * t) x)) ^ 2 ≤
        D.S x x * D.S (D.shift ((2 ^ (r + 1) : ℝ) * t) x) (D.shift ((2 ^ (r + 1) : ℝ) * t) x) := by
      rw [os_shift_self_eq D htr x]
      have hmul : 2 * ((2 ^ r : ℝ) * t) = (2 ^ (r + 1) : ℝ) * t := by
        rw [pow_succ']
        ring
      rw [hmul]
      exact os_cauchy_schwarz D x (D.shift ((2 ^ (r + 1) : ℝ) * t) x)
    have hnn_lhs : 0 ≤ (D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r) :=
      pow_nonneg (D.S_nonneg _) _
    have hsq : ((D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r)) ^ 2 ≤
        ((D.S x x) ^ (2 ^ r - 1) *
          D.S (D.shift ((2 ^ r : ℝ) * t) x) (D.shift ((2 ^ r : ℝ) * t) x)) ^ 2 :=
      pow_le_pow_left₀ hnn_lhs ih 2
    have hpow_lhs : ((D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r)) ^ 2 =
        (D.S (D.shift t x) (D.shift t x)) ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, pow_succ]
    have hexp_eq : (2 ^ r - 1) + (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    calc
      (D.S (D.shift t x) (D.shift t x)) ^ (2 ^ (r + 1))
          = ((D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r)) ^ 2 := hpow_lhs.symm
      _ ≤ ((D.S x x) ^ (2 ^ r - 1)) ^ 2 *
            (D.S (D.shift ((2 ^ r : ℝ) * t) x) (D.shift ((2 ^ r : ℝ) * t) x)) ^ 2 := by
          linarith [mul_pow ((D.S x x) ^ (2 ^ r - 1))
            (D.S (D.shift ((2 ^ r : ℝ) * t) x) (D.shift ((2 ^ r : ℝ) * t) x)) 2]
      _ ≤ ((D.S x x) ^ (2 ^ r - 1)) ^ 2 *
            (D.S x x * D.S (D.shift ((2 ^ (r + 1) : ℝ) * t) x)
              (D.shift ((2 ^ (r + 1) : ℝ) * t) x)) := by
          exact mul_le_mul_of_nonneg_left hstep1 (sq_nonneg _)
      _ = (D.S x x) ^ ((2 ^ r - 1) + (2 ^ r - 1) + 1) *
            D.S (D.shift ((2 ^ (r + 1) : ℝ) * t) x) (D.shift ((2 ^ (r + 1) : ℝ) * t) x) := by
          rw [sq, ← pow_add, ← mul_assoc, ← pow_succ]
      _ = (D.S x x) ^ (2 ^ (r + 1) - 1) *
            D.S (D.shift ((2 ^ (r + 1) : ℝ) * t) x) (D.shift ((2 ^ (r + 1) : ℝ) * t) x) := by
          rw [hexp_eq]

/-- Passing `r → ∞` in `os_dyadic_iterated_bound` proves `S(τ_t x, τ_t x) ≤ S(x, x)`. -/
theorem os_shift_contraction (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    D.S (D.shift t x) (D.shift t x) ≤ D.S x x := by
  obtain ⟨M, hM0, hMbdd⟩ := D.shift_bdd x
  rcases eq_or_lt_of_le (D.S_nonneg x) with hx0 | hxpos
  · have hd1 := os_dyadic_iterated_bound D ht x 1
    simp only [pow_one, Nat.reduceSub, ← hx0, zero_mul] at hd1
    have h0 : D.S (D.shift t x) (D.shift t x) = 0 := by
      nlinarith [D.S_nonneg (D.shift t x)]
    linarith
  · refine le_of_pow_two_pow_le_mul (D.S_nonneg _) hxpos (div_nonneg hM0 hxpos.le) fun r ↦ ?_
    have hd := os_dyadic_iterated_bound D ht x r
    have htr : 0 ≤ (2 ^ r : ℝ) * t := mul_nonneg (by positivity) ht
    have hM := hMbdd htr
    have hle1 : (D.S (D.shift t x) (D.shift t x)) ^ (2 ^ r) ≤ (D.S x x) ^ (2 ^ r - 1) * M :=
      le_trans hd (mul_le_mul_of_nonneg_left hM (pow_nonneg hxpos.le _))
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow : (D.S x x) ^ (2 ^ r) * (M / D.S x x) = (D.S x x) ^ (2 ^ r - 1) * M := by
      have hsplit : (D.S x x) ^ (2 ^ r) = (D.S x x) ^ (2 ^ r - 1) * D.S x x := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
      rw [hsplit]
      field_simp [hxpos.ne']
    linarith

/-- Quotient-level contraction map induced by `D.shift t` (`t ≥ 0`). -/
def osShiftQuotCLM (D : OSData E) (t : ℝ) (ht : 0 ≤ t) : OSQuot D →L[ℝ] OSQuot D :=
  LinearMap.mkContinuous
    (Submodule.mapQ (osNullSubmodule D) (osNullSubmodule D) (D.shift t) (by
      intro x hx
      change D.S (D.shift t x) (D.shift t x) = 0
      change D.S x x = 0 at hx
      have hc := os_shift_contraction D ht x
      linarith [D.S_nonneg (D.shift t x)]))
    1
    (fun q ↦ by
      refine Quotient.inductionOn' q fun x ↦ ?_
      rw [one_mul]
      change ‖(Submodule.Quotient.mk (D.shift t x) : OSQuot D)‖ ≤
        ‖(Submodule.Quotient.mk x : OSQuot D)‖
      have hsq : ‖(Submodule.Quotient.mk (D.shift t x) : OSQuot D)‖ ^ 2 ≤
          ‖(Submodule.Quotient.mk x : OSQuot D)‖ ^ 2 := by
        rw [osQuot_norm_sq_mk, osQuot_norm_sq_mk]
        exact os_shift_contraction D ht x
      nlinarith [norm_nonneg (Submodule.Quotient.mk (D.shift t x) : OSQuot D),
        norm_nonneg (Submodule.Quotient.mk x : OSQuot D)])

/-- The continuous symmetric contraction semigroup `T_t : OSHilbert D →L[ℝ] OSHilbert D`
    (extended as identity for `t < 0`). -/
def osSemigroup (D : OSData E) (t : ℝ) : OSHilbert D →L[ℝ] OSHilbert D :=
  if ht : 0 ≤ t then (osShiftQuotCLM D t ht).completion
  else ContinuousLinearMap.id ℝ (OSHilbert D)

theorem osSemigroup_embed (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    osSemigroup D t (osEmbed D x) = osEmbed D (D.shift t x) := by
  simp only [osSemigroup, dite_eq_left_of_eq_true (eq_true ht), osEmbed, Function.comp_apply,
    LinearMap.coe_comp, ContinuousLinearMap.coe_coe, UniformSpace.Completion.coe_toComplL,
    ContinuousLinearMap.completion_apply_coe]
  rfl

@[simp]
theorem osSemigroup_zero (D : OSData E) :
    osSemigroup D 0 = ContinuousLinearMap.id ℝ (OSHilbert D) := by
  ext ψ
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osSemigroup D 0 (osEmbed D x) = osEmbed D x
    rw [osSemigroup_embed D le_rfl x, D.shift_zero]

theorem osSemigroup_add (D : OSData E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    osSemigroup D (s + t) = (osSemigroup D s).comp (osSemigroup D t) := by
  ext ψ
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osSemigroup D (s + t) (osEmbed D x) =
      osSemigroup D s (osSemigroup D t (osEmbed D x))
    rw [osSemigroup_embed D (add_nonneg hs ht) x, osSemigroup_embed D ht x,
      osSemigroup_embed D hs (D.shift t x), D.shift_add hs ht x]

theorem osSemigroup_symm (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (φ ψ : OSHilbert D) :
    ⟪osSemigroup D t φ, ψ⟫ = ⟪φ, osSemigroup D t ψ⟫ := by
  induction φ, ψ using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (UniformSpace.Completion.Continuous.inner (by fun_prop) continuous_snd)
      (UniformSpace.Completion.Continuous.inner continuous_fst (by fun_prop))
  | ih q₁ q₂ =>
    refine Quotient.inductionOn₂' q₁ q₂ fun x y ↦ ?_
    change ⟪osSemigroup D t (osEmbed D x), osEmbed D y⟫ =
      ⟪osEmbed D x, osSemigroup D t (osEmbed D y)⟫
    rw [osSemigroup_embed D ht x, osSemigroup_embed D ht y, osEmbed_inner, osEmbed_inner,
      D.shift_symm ht x y]

theorem osSemigroup_norm_le (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert D) :
    ‖osSemigroup D t ψ‖ ≤ ‖ψ‖ := by
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change ‖osSemigroup D t (osEmbed D x)‖ ≤ ‖osEmbed D x‖
    rw [osSemigroup_embed D ht x]
    have hsq : ‖osEmbed D (D.shift t x)‖ ^ 2 ≤ ‖osEmbed D x‖ ^ 2 := by
      rw [osEmbed_norm_sq, osEmbed_norm_sq]
      exact os_shift_contraction D ht x
    nlinarith [norm_nonneg (osEmbed D (D.shift t x)), norm_nonneg (osEmbed D x)]

theorem osSemigroup_vacuum (D : OSData E) {t : ℝ} (ht : 0 ≤ t) :
    osSemigroup D t (osVacuum D) = osVacuum D := by
  rw [osVacuum, osSemigroup_embed D ht D.u0, D.shift_u0 ht]

/-! ## Section 3. Prefactor-Free Hilbert Mass-Gap Transfer & Vacuum Uniqueness -/

/-- Orthogonal projection onto `Ω^⊥` inside `OSHilbert D`. -/
def osPerp (D : OSData E) (ψ : OSHilbert D) : OSHilbert D :=
  ψ - ⟪osVacuum D, ψ⟫ • osVacuum D

lemma osPerp_embed (D : OSData E) (x : E) :
    osPerp D (osEmbed D x) = osEmbed D (x - (D.S x D.u0) • D.u0) := by
  simp only [osPerp, osVacuum, osEmbed_inner, D.S_symm D.u0 x, map_sub, map_smul]

/-- **Theorem OS-GAP (`os_semigroup_mass_gap`):**
    If connected two-point functions on `E` obey exponential clustering
    `|S(x, τ_t x) - S(x, u0)^2| ≤ K x * exp(-Δ * t)` for all `t ≥ 0` with `Δ > 0`
    and ANY `x`-dependent prefactor `K x ≥ 0`, then dyadic iteration completely eliminates `K x`
    and extends to every `ψ ∈ OSHilbert D` orthogonal to `osVacuum D`:
    `‖osSemigroup D t ψ‖ ≤ exp(-Δ * t) * ‖ψ‖` and `⟪ψ, osSemigroup D t ψ⟫ ≤ exp(-Δ * t) * ‖ψ‖^2`. -/
theorem os_semigroup_mass_gap (D : OSData E) {Δ : ℝ} (_hΔ : 0 < Δ) (K : E → ℝ)
    (hcluster : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K x * Real.exp (-Δ * t)) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2 := by
  intro t ht
  have hperp_all : ∀ ψ : OSHilbert D,
      ‖osSemigroup D t (osPerp D ψ)‖ ≤ Real.exp (-Δ * t) * ‖osPerp D ψ‖ := by
    intro ψ
    have hcont_perp : Continuous (osPerp D) := by
      unfold osPerp
      have h1 : Continuous (fun ψ : OSHilbert D ↦ ⟪osVacuum D, ψ⟫) :=
        UniformSpace.Completion.Continuous.inner continuous_const continuous_id
      have h2 : Continuous (fun ψ : OSHilbert D ↦ ⟪osVacuum D, ψ⟫ • osVacuum D) :=
        Continuous.smul h1 continuous_const
      exact continuous_id.sub h2
    induction ψ using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le ((osSemigroup D t).continuous.comp hcont_perp).norm
        (continuous_const.mul hcont_perp.norm)
    | ih q =>
      refine Quotient.inductionOn' q fun x ↦ ?_
      change ‖osSemigroup D t (osPerp D (osEmbed D x))‖ ≤
        Real.exp (-Δ * t) * ‖osPerp D (osEmbed D x)‖
      rw [osPerp_embed D x, osSemigroup_embed D ht]
      set y : E := x - (D.S x D.u0) • D.u0
      have hy_orth : D.S y D.u0 = 0 := by
        simp only [y, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, D.S_u0, mul_one, sub_self]
      set A : ℝ := D.S (D.shift t y) (D.shift t y)
      set B : ℝ := D.S y y * Real.exp (-2 * Δ * t)
      have hAB : A ≤ B := by
        rcases eq_or_lt_of_le (D.S_nonneg y) with hy0 | hypos
        · have hc := os_shift_contraction D ht y
          have hA0 : A = 0 := by linarith [D.S_nonneg (D.shift t y)]
          have hB0 : 0 ≤ B := by simp only [B, ← hy0, zero_mul, le_refl]
          linarith
        · have hBpos : 0 < B := mul_pos hypos (Real.exp_pos _)
          set C : ℝ := max 0 (K y / D.S y y)
          have hC_nn : 0 ≤ C := le_max_left 0 (K y / D.S y y)
          refine le_of_pow_two_pow_le_mul (C := C) (D.S_nonneg _) hBpos hC_nn fun r ↦ ?_
          have hd := os_dyadic_iterated_bound D ht y r
          have htr : 0 ≤ (2 ^ r : ℝ) * t := mul_nonneg (by positivity) ht
          have heq_s := os_shift_self_eq D htr y
          have h2rt : 0 ≤ 2 * ((2 ^ r : ℝ) * t) := by positivity
          have hcl := (abs_le.mp (hcluster y h2rt)).2
          rw [hy_orth] at hcl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hcl
          have hexp_pow : Real.exp (-Δ * (2 * ((2 ^ r : ℝ) * t))) =
              (Real.exp (-2 * Δ * t)) ^ (2 ^ r) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          rw [hexp_pow] at hcl
          have hK_le : K y ≤ D.S y y * C := by
            have hle : K y / D.S y y ≤ C := le_max_right _ _
            linarith [(div_le_iff₀ hypos).mp hle]
          have hcl' : D.S (D.shift ((2 ^ r : ℝ) * t) y) (D.shift ((2 ^ r : ℝ) * t) y) ≤
              (D.S y y * C) * (Real.exp (-2 * Δ * t)) ^ (2 ^ r) := by
            rw [heq_s]
            exact le_trans hcl (mul_le_mul_of_nonneg_right hK_le (by positivity))
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have hsplit : (D.S y y) ^ (2 ^ r - 1) * (D.S y y * C) =
              (D.S y y) ^ (2 ^ r) * C := by
            have hp : (D.S y y) ^ (2 ^ r - 1) * D.S y y = (D.S y y) ^ (2 ^ r) := by
              rw [← pow_succ, Nat.sub_add_cancel h1]
            calc (D.S y y) ^ (2 ^ r - 1) * (D.S y y * C)
                = ((D.S y y) ^ (2 ^ r - 1) * D.S y y) * C := by ring
              _ = (D.S y y) ^ (2 ^ r) * C := by rw [hp]
          calc A ^ (2 ^ r)
              ≤ (D.S y y) ^ (2 ^ r - 1) *
                  ((D.S y y * C) * (Real.exp (-2 * Δ * t)) ^ (2 ^ r)) :=
                le_trans hd (mul_le_mul_of_nonneg_left hcl' (pow_nonneg hypos.le _))
            _ = ((D.S y y) ^ (2 ^ r - 1) * (D.S y y * C)) *
                  (Real.exp (-2 * Δ * t)) ^ (2 ^ r) := by ring
            _ = (D.S y y) ^ (2 ^ r) * C * (Real.exp (-2 * Δ * t)) ^ (2 ^ r) := by rw [hsplit]
            _ = B ^ (2 ^ r) * C := by
                simp only [B, mul_pow]
                ring
      have hsq : ‖osEmbed D (D.shift t y)‖ ^ 2 ≤ (Real.exp (-Δ * t) * ‖osEmbed D y‖) ^ 2 := by
        rw [osEmbed_norm_sq, mul_pow, osEmbed_norm_sq]
        have hexp2 : (Real.exp (-Δ * t)) ^ 2 = Real.exp (-2 * Δ * t) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        rw [hexp2, mul_comm (Real.exp (-2 * Δ * t))]
        exact hAB
      have hrhs_nn : 0 ≤ Real.exp (-Δ * t) * ‖osEmbed D y‖ := by positivity
      nlinarith [norm_nonneg (osEmbed D (D.shift t y))]
  intro ψ hψ
  have hperp_eq : osPerp D ψ = ψ := by
    simp [osPerp, hψ]
  have hnorm : ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ := by
    simpa [hperp_eq] using hperp_all ψ
  refine ⟨hnorm, ?_⟩
  calc ⟪ψ, osSemigroup D t ψ⟫
      ≤ ‖ψ‖ * ‖osSemigroup D t ψ‖ := real_inner_le_norm ψ (osSemigroup D t ψ)
    _ ≤ ‖ψ‖ * (Real.exp (-Δ * t) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg ψ)
    _ = Real.exp (-Δ * t) * ‖ψ‖ ^ 2 := by ring

/-- **1D Vacuum Uniqueness (`os_vacuum_unique`):**
    Under exponential clustering with `Δ > 0`, a vector `ψ ∈ OSHilbert D` is invariant under
    `osSemigroup D t` for all `t > 0` if and only if `ψ = ⟪osVacuum D, ψ⟫ • osVacuum D`. -/
theorem os_vacuum_unique (D : OSData E) {Δ : ℝ} (hΔ : 0 < Δ) (K : E → ℝ)
    (hcluster : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K x * Real.exp (-Δ * t))
    (ψ : OSHilbert D) :
    (∀ {t : ℝ}, 0 < t → osSemigroup D t ψ = ψ) ↔ ψ = ⟪osVacuum D, ψ⟫ • osVacuum D := by
  constructor
  · intro hinv
    set w : OSHilbert D := osPerp D ψ
    have hw_orth : ⟪osVacuum D, w⟫ = 0 := by
      simp only [w, osPerp, inner_sub_right, inner_smul_right, osVacuum_inner_self, mul_one,
        sub_self]
    have hw_inv : osSemigroup D 1 w = w := by
      simp only [w, osPerp, map_sub, map_smul, hinv zero_lt_one,
        osSemigroup_vacuum D zero_le_one]
    have hgap := (os_semigroup_mass_gap D hΔ K hcluster zero_le_one w hw_orth).1
    rw [hw_inv] at hgap
    have hexp_lt : Real.exp (-Δ * 1) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have hw0 : ‖w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
      have hlt : Real.exp (-Δ * 1) * ‖w‖ < 1 * ‖w‖ := mul_lt_mul_of_pos_right hexp_lt hpos
      linarith
    have hweq : w = 0 := norm_eq_zero.mp hw0
    exact sub_eq_zero.mp hweq
  · intro hψ t ht
    rw [hψ, map_smul, osSemigroup_vacuum D ht.le]

end OSHilbertSpace

/-! ## Section 4. Right-Half-Plane / Forward-Tube Holomorphic Wightman Continuation -/

/-- Complex Laplace–Wightman 2-point continuation `W(z) = ∑' n, c_n exp(-z E_n)` on `{Re z ≥ 0}`. -/
def wightmanTwoPoint (c E : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (c n : ℂ) * Complex.exp (-z * (E n : ℂ))

lemma wightman_term_norm_le {c E : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hE : ∀ n, 0 ≤ E n)
    (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(c n : ℂ) * Complex.exp (-z * (E n : ℂ))‖ ≤ c n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc n), Complex.norm_exp]
  have hre : (-z * (E n : ℂ)).re = -z.re * E n := by simp
  rw [hre]
  have hexp : Real.exp (-z.re * E n) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hE n]
  exact mul_le_of_le_one_right (hc n) hexp

lemma wightman_energies_nonneg {E : ℕ → ℝ} {Δ : ℝ} (hE0 : E 0 = 0) (hΔ : 0 < Δ)
    (hgap : ∀ n, 1 ≤ n → Δ ≤ E n) : ∀ n, 0 ≤ E n := by
  intro n
  cases n with
  | zero => simp [hE0]
  | succ k => linarith [hgap (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]

/-- **Holomorphic Forward-Tube Continuation (`wightman_differentiableOn_open_rhp`):**
    `wightmanTwoPoint c E` is `DifferentiableOn ℂ` on `{z : ℂ | 0 < z.re}`. -/
theorem wightman_differentiableOn_open_rhp {c E : ℕ → ℝ} {Δ : ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    (hE0 : E 0 = 0) (hΔ : 0 < Δ) (hE_gap : ∀ n, 1 ≤ n → Δ ≤ E n) :
    DifferentiableOn ℂ (wightmanTwoPoint c E) {z : ℂ | 0 < z.re} := by
  have hE_nn := wightman_energies_nonneg hE0 hΔ hE_gap
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine Complex.differentiableOn_tsum_of_summable_norm hc_sum ?_ hU ?_
  · intro n
    exact (Differentiable.const_mul (by fun_prop) (c n : ℂ)).differentiableOn
  · intro n w hw
    exact wightman_term_norm_le hc_nonneg hE_nn n (le_of_lt hw)

/-- Boundary continuity of `wightmanTwoPoint c E` up to the Minkowski axis `{z : ℂ | 0 ≤ z.re}`. -/
theorem wightman_continuousOn_closed_rhp {c E : ℕ → ℝ} {Δ : ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    (hE0 : E 0 = 0) (hΔ : 0 < Δ) (hE_gap : ∀ n, 1 ≤ n → Δ ≤ E n) :
    ContinuousOn (wightmanTwoPoint c E) {z : ℂ | 0 ≤ z.re} := by
  have hE_nn := wightman_energies_nonneg hE0 hΔ hE_gap
  refine continuousOn_tsum (fun n ↦ (by fun_prop)) hc_sum ?_
  intro n w hw
  exact wightman_term_norm_le hc_nonneg hE_nn n hw

/-- **Minkowski Wightman / Bochner Positivity (`wightman_minkowski_pos_def`):**
    On `z = i (s_p - s_q)`, the Hermitian quadratic form of `W` is real and `≥ 0`. -/
theorem wightman_minkowski_pos_def {c E : ℕ → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ) :
    0 ≤ (∑ p : Fin m, ∑ q : Fin m,
        conj (ξ p) * ξ q * wightmanTwoPoint c E (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re ∧
      (∑ p : Fin m, ∑ q : Fin m,
        conj (ξ p) * ξ q * wightmanTwoPoint c E (Complex.I * ((s p : ℂ) - (s q : ℂ)))).im = 0 := by
  have hsum_pq : ∀ p q : Fin m,
      Summable (fun n : ℕ ↦ (c n : ℂ) *
        Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ))) := by
    intro p q
    refine Summable.of_norm_bounded hc_sum fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg n), Complex.norm_exp]
    have hre : (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  set V : ℕ → ℂ := fun n ↦
    ∑ q : Fin m, ξ q * Complex.exp (Complex.I * (s q : ℂ) * (E n : ℂ))
  have hV_norm : ∀ n : ℕ, Complex.normSq (V n) ≤
      (∑ q : Fin m, ‖ξ q‖) ^ 2 := by
    intro n
    rw [Complex.normSq_eq_norm_sq]
    have hle : ‖V n‖ ≤ ∑ q : Fin m, ‖ξ q‖ := by
      calc ‖V n‖
          ≤ ∑ q : Fin m, ‖ξ q * Complex.exp (Complex.I * (s q : ℂ) * (E n : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ q : Fin m, ‖ξ q‖ := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [norm_mul, Complex.norm_exp]
            have hre : (Complex.I * (s q : ℂ) * (E n : ℂ)).re = 0 := by simp
            rw [hre, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hreal_sum : Summable (fun n : ℕ ↦ c n * Complex.normSq (V n)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc_nonneg n) (Complex.normSq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left (hV_norm n) (hc_nonneg n))
      (hc_sum.mul_right _)
  have hswap : (∑ p : Fin m, ∑ q : Fin m,
        conj (ξ p) * ξ q * wightmanTwoPoint c E (Complex.I * ((s p : ℂ) - (s q : ℂ)))) =
      (((∑' n : ℕ, c n * Complex.normSq (V n)) : ℝ) : ℂ) := by
    have h1 : (∑ p : Fin m, ∑ q : Fin m,
          conj (ξ p) * ξ q * wightmanTwoPoint c E (Complex.I * ((s p : ℂ) - (s q : ℂ)))) =
        ∑' n : ℕ, ∑ p : Fin m, ∑ q : Fin m,
          conj (ξ p) * ξ q * ((c n : ℂ) *
            Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ))) := by
      trans (∑ p : Fin m, ∑' n : ℕ, ∑ q : Fin m,
          conj (ξ p) * ξ q * ((c n : ℂ) *
            Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ))))
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hrew : (∑ q : Fin m, conj (ξ p) * ξ q *
              wightmanTwoPoint c E (Complex.I * ((s p : ℂ) - (s q : ℂ)))) =
            ∑ q : Fin m, ∑' n : ℕ, conj (ξ p) * ξ q * ((c n : ℂ) *
              Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ))) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [wightmanTwoPoint, ← Summable.tsum_mul_left _ (hsum_pq p q)]
        rw [hrew, ← Summable.tsum_finsetSum (fun q _ ↦ (hsum_pq p q).mul_left (conj (ξ p) * ξ q))]
      · rw [← Summable.tsum_finsetSum (fun p _ ↦
          summable_sum fun q _ ↦ (hsum_pq p q).mul_left (conj (ξ p) * ξ q))]
    rw [h1, Complex.ofReal_tsum]
    congr 1 with n
    have hterm : ∑ p : Fin m, ∑ q : Fin m,
          conj (ξ p) * ξ q * ((c n : ℂ) *
            Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ))) =
        (c n : ℂ) * (conj (V n) * V n) := by
      have hprod : conj (V n) * V n =
          ∑ p : Fin m, ∑ q : Fin m,
            (conj (ξ p) * conj (Complex.exp (Complex.I * (s p : ℂ) * (E n : ℂ)))) *
              (ξ q * Complex.exp (Complex.I * (s q : ℂ) * (E n : ℂ))) := by
        simp only [V, map_sum, map_mul]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hconj_exp : conj (Complex.exp (Complex.I * (s p : ℂ) * (E n : ℂ))) =
          Complex.exp (-Complex.I * (s p : ℂ) * (E n : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp
      rw [hconj_exp]
      have hexp_split : Complex.exp (-(Complex.I * ((s p : ℂ) - (s q : ℂ))) * (E n : ℂ)) =
          Complex.exp (-Complex.I * (s p : ℂ) * (E n : ℂ)) *
            Complex.exp (Complex.I * (s q : ℂ) * (E n : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hexp_split]
      ring
    rw [hterm, mul_comm (conj (V n)) (V n), Complex.mul_conj, Complex.ofReal_mul]
  rw [hswap, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨tsum_nonneg fun n ↦ mul_nonneg (hc_nonneg n) (Complex.normSq_nonneg _), rfl⟩

/-- **Forward-Tube Exponential Clustering (`wightman_tube_gap_decay`):**
    On `{z : ℂ | 0 ≤ z.re}`, `‖W(z) - c_0‖ ≤ (∑' k, c_{k+1}) * exp(-Δ * z.re)`. -/
theorem wightman_tube_gap_decay {c E : ℕ → ℝ} {Δ : ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    (hE0 : E 0 = 0) (hΔ : 0 < Δ) (hE_gap : ∀ n, 1 ≤ n → Δ ≤ E n)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖wightmanTwoPoint c E z - (c 0 : ℂ)‖ ≤
      (∑' k : ℕ, c (k + 1)) * Real.exp (-Δ * z.re) := by
  have hE_nn := wightman_energies_nonneg hE0 hΔ hE_gap
  have hsum_z : Summable (fun n : ℕ ↦ (c n : ℂ) * Complex.exp (-z * (E n : ℂ))) :=
    Summable.of_norm_bounded hc_sum fun n ↦ wightman_term_norm_le hc_nonneg hE_nn n hz
  have hsplit : wightmanTwoPoint c E z - (c 0 : ℂ) =
      ∑' k : ℕ, (c (k + 1) : ℂ) * Complex.exp (-z * (E (k + 1) : ℂ)) := by
    rw [wightmanTwoPoint, hsum_z.tsum_eq_zero_add]
    simp [hE0]
  rw [hsplit]
  have hshift_sum : Summable (fun k : ℕ ↦ c (k + 1)) :=
    (summable_nat_add_iff 1).mpr hc_sum
  have hnorm_sum : Summable (fun k : ℕ ↦
      ‖(c (k + 1) : ℂ) * Complex.exp (-z * (E (k + 1) : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ wightman_term_norm_le hc_nonneg hE_nn (k + 1) hz) hshift_sum
  calc ‖∑' k : ℕ, (c (k + 1) : ℂ) * Complex.exp (-z * (E (k + 1) : ℂ))‖
      ≤ ∑' k : ℕ, ‖(c (k + 1) : ℂ) * Complex.exp (-z * (E (k + 1) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, c (k + 1) * Real.exp (-Δ * z.re) := by
        refine hnorm_sum.tsum_le_tsum (fun k ↦ ?_) (hshift_sum.mul_right _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nonneg (k + 1)), Complex.norm_exp]
        have hre : (-z * (E (k + 1) : ℂ)).re = -z.re * E (k + 1) := by simp
        rw [hre]
        have hEk : Δ ≤ E (k + 1) := hE_gap (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        have hexp : Real.exp (-z.re * E (k + 1)) ≤ Real.exp (-Δ * z.re) := by
          rw [Real.exp_le_exp]
          nlinarith
        exact mul_le_mul_of_nonneg_left hexp (hc_nonneg (k + 1))
    _ = (∑' k : ℕ, c (k + 1)) * Real.exp (-Δ * z.re) := hshift_sum.tsum_mul_right _

/-! ## Section 5. Källén–Lehmann Finite-Mass Refutation & Canonical Free-Field Exclusion -/

lemma pow_div_factorial_le_exp {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    y ^ m / (m.factorial : ℝ) ≤ Real.exp y := by
  calc y ^ m / (m.factorial : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ) := by
        refine Finset.single_le_sum (f := fun j : ℕ ↦ y ^ j / (j.factorial : ℝ))
          (fun j _ ↦ by positivity) ?_
        exact Finset.mem_range.mpr (Nat.lt_succ_self m)
    _ ≤ Real.exp y := Real.sum_le_exp_of_nonneg hy (m + 1)

lemma exists_pos_Ioo_of_tendsto_nhdsWithin_Ioi {F : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (ht : Tendsto F (𝓝[>] 0) (𝓝 c0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → c0 / 2 < F r ∧ F r < 2 * c0 := by
  have hmem : Set.Ioo (c0 / 2) (2 * c0) ∈ 𝓝 c0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hpre : F ⁻¹' Set.Ioo (c0 / 2) (2 * c0) ∈ 𝓝[>] (0 : ℝ) := ht hmem
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ, hδ, hsub⟩ := hpre
  refine ⟨δ, hδ, fun r hr0 hrδ ↦ hsub ⟨?_, hr0⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
  exact hrδ

lemma exp_neg_mem_Ioo {δ r0 y : ℝ} (hδ : 0 < δ) (hr0 : 0 < r0)
    (hy : |Real.log (min r0 δ)| + 1 ≤ y) :
    0 < Real.exp (-y) ∧ Real.exp (-y) < r0 ∧ Real.exp (-y) < δ ∧
      Real.log (1 / Real.exp (-y)) = y := by
  set m : ℝ := min r0 δ
  have hm : 0 < m := lt_min hr0 hδ
  have hneg : -y < Real.log m := by
    have habs : -Real.log m ≤ |Real.log m| := neg_le_abs _
    linarith
  have hexp_lt : Real.exp (-y) < m := by
    calc Real.exp (-y)
        < Real.exp (Real.log m) := Real.exp_lt_exp.mpr hneg
      _ = m := Real.exp_log hm
  have hlog : Real.log (1 / Real.exp (-y)) = y := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  exact ⟨Real.exp_pos _, lt_of_lt_of_le hexp_lt (min_le_left _ _),
    lt_of_lt_of_le hexp_lt (min_le_right _ _), hlog⟩

/-- **Källén–Lehmann Finite-Spectral-Mass Refutation (`kallen_lehmann_infinite_mass`):**
    Any Euclidean correlator `G(r)` obeying `r^8 (log(1/r))^2 G(r) → c_0 > 0` as `r → 0^+`
    refutes every finite-total-spectral-mass bound `G(r) ≤ M_tot / (4 π^2 r^2)`. -/
theorem kallen_lehmann_infinite_mass {G : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (hasymp : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * G r) (𝓝[>] 0) (𝓝 c0)) :
    ¬ ∃ (M_tot r0 : ℝ), 0 < r0 ∧ 0 ≤ M_tot ∧
      ∀ r : ℝ, 0 < r → r < r0 → G r ≤ M_tot / (4 * Real.pi ^ 2 * r ^ 2) := by
  rintro ⟨M_tot, r0, hr0, hM_nn, hbound⟩
  obtain ⟨δ, hδ, hIoo⟩ := exists_pos_Ioo_of_tendsto_nhdsWithin_Ioi hc0 hasymp
  set y : ℝ := max 1 (max (|Real.log (min r0 δ)| + 1) (M_tot / (c0 * Real.pi ^ 2) + 1))
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hy_log : |Real.log (min r0 δ)| + 1 ≤ y :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hy_M : M_tot / (c0 * Real.pi ^ 2) + 1 ≤ y :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hr_pos, hr_r0, hr_δ, hlog_r⟩ := exp_neg_mem_Ioo hδ hr0 hy_log
  set r : ℝ := Real.exp (-y)
  have hlow : c0 / 2 < r ^ 8 * y ^ 2 * G r := by
    have h := (hIoo r hr_pos hr_δ).1
    simpa [r, hlog_r] using h
  have hG := hbound r hr_pos hr_r0
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hmulG : r ^ 8 * y ^ 2 * G r ≤ (M_tot / (4 * Real.pi ^ 2)) * (r ^ 6 * y ^ 2) := by
    have hr8 : 0 ≤ r ^ 8 * y ^ 2 := by positivity
    calc r ^ 8 * y ^ 2 * G r
        ≤ r ^ 8 * y ^ 2 * (M_tot / (4 * Real.pi ^ 2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hG hr8
      _ = (M_tot / (4 * Real.pi ^ 2)) * (r ^ 6 * y ^ 2) := by
          field_simp [hr_pos.ne', hpi_pos.ne']
  have hexp6 : 36 * y ^ 3 ≤ Real.exp (6 * y) := by
    have hpf := pow_div_factorial_le_exp (by positivity : 0 ≤ 6 * y) 3
    norm_num [Nat.factorial] at hpf
    linarith
  have hr6_inv : r ^ 6 = (Real.exp (6 * y))⁻¹ := by
    simp only [r, ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [← Real.exp_neg]
    congr 1
    ring
  have hr6_le : r ^ 6 * y ^ 2 ≤ 1 / (36 * y) := by
    rw [hr6_inv, inv_mul_eq_div]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h : y ^ 2 * (36 * y) = 36 * y ^ 3 := by ring
    linarith
  have hupper : (M_tot / (4 * Real.pi ^ 2)) * (r ^ 6 * y ^ 2) ≤
      M_tot / (144 * Real.pi ^ 2 * y) := by
    calc (M_tot / (4 * Real.pi ^ 2)) * (r ^ 6 * y ^ 2)
        ≤ (M_tot / (4 * Real.pi ^ 2)) * (1 / (36 * y)) :=
          mul_le_mul_of_nonneg_left hr6_le (by positivity)
      _ = M_tot / (144 * Real.pi ^ 2 * y) := by ring
  have hM_lt : M_tot < c0 * Real.pi ^ 2 * y := by
    have hpos_den : 0 < c0 * Real.pi ^ 2 := mul_pos hc0 hpi_pos
    have hlt_div : M_tot / (c0 * Real.pi ^ 2) < y := by linarith
    linarith [(div_lt_iff₀ hpos_den).mp hlt_div]
  have hfinal : M_tot / (144 * Real.pi ^ 2 * y) < c0 / 2 := by
    have hden_pos : 0 < 144 * Real.pi ^ 2 * y := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h : (c0 / 2) * (144 * Real.pi ^ 2 * y) = 72 * (c0 * Real.pi ^ 2 * y) := by ring
    rw [h]
    have hcp : 0 < c0 * Real.pi ^ 2 * y := by positivity
    linarith
  linarith

/-- **Canonical Free-Field Wick Exclusion (`free_wick_log_exclusion`):**
    Any correlator `G(r)` obeying asymptotic-freedom scaling `r^8 (log(1/r))^2 G(r) → c_0 > 0`
    refutes EVERY canonical free-field Wick power-log law `G(r) = C r^{-D_0} (log(1/r))^{P_0}`
    (`D_0 ∈ ℤ`, `P_0 ∈ ℕ`, `P_0 ≥ 0`). -/
theorem free_wick_log_exclusion {G : ℝ → ℝ} {c0 : ℝ} (hc0 : 0 < c0)
    (hasymp : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * G r) (𝓝[>] 0) (𝓝 c0)) :
    ¬ ∃ (C r0 : ℝ) (D0 : ℤ) (P0 : ℕ), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 → G r = C * r ^ (-D0) * (Real.log (1 / r)) ^ P0 := by
  rintro ⟨C, r0, D0, P0, hr0, hfree⟩
  obtain ⟨δ, hδ, hIoo⟩ := exists_pos_Ioo_of_tendsto_nhdsWithin_Ioi hc0 hasymp
  have heval : ∀ y : ℝ, 1 ≤ y → |Real.log (min r0 δ)| + 1 ≤ y →
      c0 / 2 < C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) ∧
        C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) < 2 * c0 := by
    intro y _hy1 hy_log
    obtain ⟨hr_pos, hr_r0, hr_δ, hlog_r⟩ := exp_neg_mem_Ioo hδ hr0 hy_log
    set r : ℝ := Real.exp (-y)
    have hbounds := hIoo r hr_pos hr_δ
    have hG := hfree r hr_pos hr_r0
    have hid : r ^ 8 * (Real.log (1 / r)) ^ 2 * G r =
        C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) := by
      rw [hG, hlog_r]
      have hr8 : r ^ 8 = Real.exp (-8 * y) := by
        simp only [r, ← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 1
        ring
      have hrD : r ^ (-D0) = Real.exp ((D0 : ℝ) * y) := by
        have hzpow : ∀ m : ℤ, (Real.exp (-y)) ^ m = Real.exp ((m : ℝ) * (-y)) := by
          intro m
          cases m with
          | ofNat k =>
            simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, Real.exp_nat_mul]
          | negSucc k =>
            simp only [zpow_negSucc, Int.cast_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
            congr 1
            push_cast
            ring
        calc r ^ (-D0)
            = Real.exp (((-D0 : ℤ) : ℝ) * (-y)) := hzpow (-D0)
          _ = Real.exp ((D0 : ℝ) * y) := by
              congr 1
              push_cast
              ring
      rw [hr8, hrD]
      have hexp : Real.exp (-8 * y) * Real.exp ((D0 : ℝ) * y) =
          Real.exp (((D0 - 8 : ℤ) : ℝ) * y) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc Real.exp (-8 * y) * y ^ 2 * (C * Real.exp ((D0 : ℝ) * y) * y ^ P0)
          = C * (Real.exp (-8 * y) * Real.exp ((D0 : ℝ) * y)) * (y ^ P0 * y ^ 2) := by ring
        _ = C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) := by
            rw [hexp, ← pow_add]
    rwa [hid] at hbounds
  rcases le_or_gt C 0 with hC_le | hC_pos
  · set y : ℝ := max 1 (|Real.log (min r0 δ)| + 1)
    have hb := (heval y (le_max_left _ _) (le_max_right _ _)).1
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hnonpos : C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hC_le (Real.exp_pos _).le) (by positivity)
    linarith
  · rcases le_or_gt (8 : ℤ) D0 with hD_ge | hD_lt
    · set y : ℝ := max 1 (max (|Real.log (min r0 δ)| + 1) (2 * c0 / C + 1))
      have hy1 : 1 ≤ y := le_max_left _ _
      have hy_log : |Real.log (min r0 δ)| + 1 ≤ y :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hy_C : 2 * c0 / C + 1 ≤ y :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hb := (heval y hy1 hy_log).2
      have hexp1 : 1 ≤ Real.exp (((D0 - 8 : ℤ) : ℝ) * y) := by
        rw [Real.one_le_exp_iff]
        have hd0 : (0 : ℝ) ≤ ((D0 - 8 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) ≤ D0 - 8)
        exact mul_nonneg hd0 (by linarith)
      have hpow_ge : y ≤ y ^ (P0 + 2) := by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ (P0 + 2) := pow_le_pow_right₀ hy1 (by omega)
      have hprod_ge : C * y ≤ C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) := by
        calc C * y
            = C * 1 * y := by ring
          _ ≤ C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) := by
              have h1 : C * 1 ≤ C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) :=
                mul_le_mul_of_nonneg_left hexp1 hC_pos.le
              exact mul_le_mul h1 hpow_ge (by linarith) (by positivity)
      have hgt : 2 * c0 < C * y := by
        have hlt_div : 2 * c0 / C < y := by linarith
        linarith [(div_lt_iff₀ hC_pos).mp hlt_div]
      linarith
    · set F : ℝ := ((P0 + 3).factorial : ℝ)
      set y : ℝ := max 1 (max (|Real.log (min r0 δ)| + 1) (2 * C * F / c0 + 1))
      have hy1 : 1 ≤ y := le_max_left _ _
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
      have hy_log : |Real.log (min r0 δ)| + 1 ≤ y :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hy_F : 2 * C * F / c0 + 1 ≤ y :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hb := (heval y hy1 hy_log).1
      have hexp_le : Real.exp (((D0 - 8 : ℤ) : ℝ) * y) ≤ Real.exp (-y) := by
        rw [Real.exp_le_exp]
        have hd_le : ((D0 - 8 : ℤ) : ℝ) ≤ -1 := by
          have : D0 - 8 ≤ -1 := by omega
          exact_mod_cast this
        nlinarith
      have hpf := pow_div_factorial_le_exp hy_pos.le (P0 + 3)
      have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hy_pow_le : Real.exp (-y) * y ^ (P0 + 2) ≤ F / y := by
        rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos y) hy_pos]
        have hpf' : y ^ (P0 + 3) ≤ Real.exp y * F := (div_le_iff₀ hF_pos).mp hpf
        have hp : y ^ (P0 + 2) * y = y ^ (P0 + 3) := by rw [← pow_succ]
        linarith
      have hprod_le : C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2) ≤ C * (F / y) := by
        calc C * Real.exp (((D0 - 8 : ℤ) : ℝ) * y) * y ^ (P0 + 2)
            ≤ C * Real.exp (-y) * y ^ (P0 + 2) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le hC_pos.le) (by positivity)
          _ = C * (Real.exp (-y) * y ^ (P0 + 2)) := by ring
          _ ≤ C * (F / y) := mul_le_mul_of_nonneg_left hy_pow_le hC_pos.le
      have hlt_c0 : C * (F / y) < c0 / 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ hy_pos]
        have hdiv : 2 * C * F / c0 < y := by linarith
        have hmul : 2 * C * F < c0 * y := by
          have := (div_lt_iff₀ hc0).mp hdiv
          linarith
        linarith
      linarith

#print axioms os_cauchy_schwarz
#print axioms os_dyadic_iterated_bound
#print axioms os_shift_contraction
#print axioms os_semigroup_mass_gap
#print axioms os_vacuum_unique
#print axioms wightman_differentiableOn_open_rhp
#print axioms wightman_continuousOn_closed_rhp
#print axioms wightman_minkowski_pos_def
#print axioms wightman_tube_gap_decay
#print axioms kallen_lehmann_infinite_mass
#print axioms free_wick_log_exclusion

end

end Aperanton
