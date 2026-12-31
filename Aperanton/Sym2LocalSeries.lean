/-
  Aperanton/Sym2LocalSeries.lean

  SHIMURA'S LOCAL SYMMETRIC-SQUARE GENERATING SERIES IDENTITIES IN `PowerSeries R` FOR EVERY
  COMMUTATIVE RING `R`:
    `(1 - α² X)(1 - αβ X)(1 - β² X) ∑_{k≥0} U_k(α+β, αβ)² X^k = 1 + αβ X`
  AND
    `(1 - α² X)(1 - αβ X)(1 - β² X) ∑_{k≥0} U_{2k}(α+β, αβ) X^k = 1 - α² β² X²`.

  Textbook mathematics (Shimura 1975), W = 0: the claim is the build.
-/
module

public import Aperanton.DeltaLaw
public import Mathlib.RingTheory.PowerSeries.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.Sym2LocalSeries

open Aperanton.HeckeSatake PowerSeries

/-- Four-term linear recurrence satisfied by `U_k(t, p)²` over ANY commutative ring `R`, WITHOUT
    requiring `X² - t X + p` to split into roots `α, β`. -/
theorem heckeSeq_sq_recurrence {R : Type*} [CommRing R] (t p : R) (k : ℕ) :
    heckeSeq t p (k + 3) ^ 2 -
      (t ^ 2 - p) * heckeSeq t p (k + 2) ^ 2 +
      p * (t ^ 2 - p) * heckeSeq t p (k + 1) ^ 2 -
      p ^ 3 * heckeSeq t p k ^ 2 = 0 := by
  have h2 : heckeSeq t p (k + 2) = t * heckeSeq t p (k + 1) - p * heckeSeq t p k := rfl
  have h3 : heckeSeq t p (k + 3) = t * heckeSeq t p (k + 2) - p * heckeSeq t p (k + 1) := rfl
  rw [h3, h2]
  ring

/-- Three-term linear recurrence satisfied by the even-index subsequence `U_{2k}(t, p)`. -/
theorem heckeSeq_even_recurrence {R : Type*} [CommRing R] (t p : R) (k : ℕ) :
    heckeSeq t p (2 * k + 4) -
      (t ^ 2 - 2 * p) * heckeSeq t p (2 * k + 2) +
      p ^ 2 * heckeSeq t p (2 * k) = 0 := by
  have h4 : heckeSeq t p (2 * k + 4) = t * heckeSeq t p (2 * k + 3) - p * heckeSeq t p (2 * k + 2) := rfl
  have h3 : heckeSeq t p (2 * k + 3) = t * heckeSeq t p (2 * k + 2) - p * heckeSeq t p (2 * k + 1) := rfl
  have h2 : heckeSeq t p (2 * k + 2) = t * heckeSeq t p (2 * k + 1) - p * heckeSeq t p (2 * k) := rfl
  linear_combination h4 + t * h3 + p * h2

/-- Degree-3 local `Sym²` denominator `1 - (t² - p) X + p(t² - p) X² - p³ X³` in `PowerSeries R`. -/
noncomputable def sym2Denom {R : Type*} [CommRing R] (t p : R) : PowerSeries R :=
  1 - C (t ^ 2 - p) * X + C (p * (t ^ 2 - p)) * X ^ 2 - C (p ^ 3) * X ^ 3

/-- Exact factorization of `sym2Denom (α + β) (α * β)` into `(1 - α² X)(1 - αβ X)(1 - β² X)`. -/
theorem sym2Denom_factorization {R : Type*} [CommRing R] (α β : R) :
    (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) =
      sym2Denom (α + β) (α * β) := by
  unfold sym2Denom
  simp only [map_sub, map_add, map_mul, map_pow]
  ring

private lemma coeff_X_mul_mk {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    coeff (m + 1) (X * mk f) = f m := by
  rw [mul_comm, coeff_succ_mul_X, coeff_mk]

private lemma coeff_X2_mul_mk {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    coeff (m + 2) (X ^ 2 * mk f) = f m := by
  have h2 : (X : PowerSeries R) ^ 2 * mk f = X * (X * mk f) := by ring
  rw [h2, mul_comm X, coeff_succ_mul_X, coeff_X_mul_mk]

private lemma coeff_X3_mul_mk {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    coeff (m + 3) (X ^ 3 * mk f) = f m := by
  have h3 : (X : PowerSeries R) ^ 3 * mk f = X * (X ^ 2 * mk f) := by ring
  rw [h3, mul_comm X, coeff_succ_mul_X, coeff_X2_mul_mk]

/-- **Universal Rationality of `∑_{k≥0} U_k(t, p)² X^k` (`sym2_square_powerSeries_general`):** -/
theorem sym2_square_powerSeries_general {R : Type*} [CommRing R] (t p : R) :
    sym2Denom t p * mk (fun k ↦ heckeSeq t p k ^ 2) = 1 + C p * X := by
  unfold sym2Denom
  set S : PowerSeries R := mk (fun k ↦ heckeSeq t p k ^ 2)
  have hexp :
      (1 - C (t ^ 2 - p) * X + C (p * (t ^ 2 - p)) * X ^ 2 - C (p ^ 3) * X ^ 3) * S =
      S - C (t ^ 2 - p) * (X * S) + C (p * (t ^ 2 - p)) * (X ^ 2 * S) -
        C (p ^ 3) * (X ^ 3 * S) := by ring
  rw [hexp]
  ext m
  rw [map_sub, map_add, map_sub, map_add (coeff m) 1, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  match m with
  | 0 =>
    simp [S, heckeSeq, sq]
  | 1 =>
    rw [coeff_mk, coeff_X_mul_mk]
    have h2 : coeff 1 (X ^ 2 * S) = 0 := by
      have : (X : PowerSeries R) ^ 2 * S = X * (X * S) := by ring
      rw [this, mul_comm X, coeff_succ_mul_X]
      simp
    have h3 : coeff 1 (X ^ 3 * S) = 0 := by
      have : (X : PowerSeries R) ^ 3 * S = X * (X ^ 2 * S) := by ring
      rw [this, mul_comm X, coeff_succ_mul_X]
      simp [sq]
    rw [h2, h3]
    simp [heckeSeq]
  | 2 =>
    rw [coeff_mk, coeff_X_mul_mk, coeff_X2_mul_mk]
    have h3 : coeff 2 (X ^ 3 * S) = 0 := by
      have : (X : PowerSeries R) ^ 3 * S = X * (X * (X * S)) := by ring
      rw [this, mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X]
      simp
    rw [h3]
    have hrhs : coeff 2 (1 : PowerSeries R) + p * coeff 2 (X : PowerSeries R) = 0 := by
      rw [coeff_one, coeff_X]
      simp
    rw [hrhs]
    dsimp [heckeSeq]
    ring
  | k + 3 =>
    rw [coeff_mk, coeff_X_mul_mk, coeff_X2_mul_mk, coeff_X3_mul_mk]
    have hrhs : coeff (k + 3) (1 : PowerSeries R) + p * coeff (k + 3) (X : PowerSeries R) = 0 := by
      rw [coeff_one, coeff_X]
      simp
    rw [hrhs]
    exact heckeSeq_sq_recurrence t p k

/-- **Shimura's Local `Sym²` Rationality Identity (`shimura_sym2_square_powerSeries`):** -/
theorem shimura_sym2_square_powerSeries {R : Type*} [CommRing R] (α β : R) :
    (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) *
      mk (fun k ↦ heckeSeq (α + β) (α * β) k ^ 2) =
      1 + C (α * β) * X := by
  rw [sym2Denom_factorization, sym2_square_powerSeries_general]

/-- **Even-Index `Sym²` Identity (`shimura_sym2_even_powerSeries`):** -/
theorem shimura_sym2_even_powerSeries {R : Type*} [CommRing R] (α β : R) :
    (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) *
      mk (fun k ↦ heckeSeq (α + β) (α * β) (2 * k)) =
      1 - C (α ^ 2 * β ^ 2) * X ^ 2 := by
  set t : R := α + β
  set p : R := α * β
  set E : PowerSeries R := mk (fun k ↦ heckeSeq t p (2 * k))
  have hdeg2 : (1 - C (t ^ 2 - 2 * p) * X + C (p ^ 2) * X ^ 2) * E = 1 + C p * X := by
    have hexp : (1 - C (t ^ 2 - 2 * p) * X + C (p ^ 2) * X ^ 2) * E =
        E - C (t ^ 2 - 2 * p) * (X * E) + C (p ^ 2) * (X ^ 2 * E) := by ring
    rw [hexp]
    ext m
    rw [map_add, map_sub, map_add (coeff m) 1, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    match m with
    | 0 => simp [E, heckeSeq]
    | 1 =>
      rw [coeff_mk, coeff_X_mul_mk]
      have h2 : coeff 1 (X ^ 2 * E) = 0 := by
        have : (X : PowerSeries R) ^ 2 * E = X * (X * E) := by ring
        rw [this, mul_comm X, coeff_succ_mul_X]; simp
      rw [h2]; simp [heckeSeq]; ring
    | k + 2 =>
      rw [coeff_mk, coeff_X_mul_mk, coeff_X2_mul_mk]
      have hrhs : coeff (k + 2) (1 : PowerSeries R) + p * coeff (k + 2) (X : PowerSeries R) = 0 := by
        rw [coeff_one, coeff_X]; simp
      rw [hrhs]
      have hrec := heckeSeq_even_recurrence t p k
      have heq4 : 2 * (k + 2) = 2 * k + 4 := by omega
      have heq2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [heq4, heq2]
      exact hrec
  have hfac : (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) =
      (1 - C p * X) * (1 - C (t ^ 2 - 2 * p) * X + C (p ^ 2) * X ^ 2) := by
    dsimp [t, p]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  calc (1 - C (α ^ 2) * X) * (1 - C (α * β) * X) * (1 - C (β ^ 2) * X) * E
      = (1 - C p * X) * ((1 - C (t ^ 2 - 2 * p) * X + C (p ^ 2) * X ^ 2) * E) := by
        rw [hfac, mul_assoc]
    _ = (1 - C p * X) * (1 + C p * X) := by rw [hdeg2]
    _ = 1 - C (α ^ 2 * β ^ 2) * X ^ 2 := by
        dsimp [p]
        simp only [map_mul, map_pow]
        ring

end Aperanton.Sym2LocalSeries
