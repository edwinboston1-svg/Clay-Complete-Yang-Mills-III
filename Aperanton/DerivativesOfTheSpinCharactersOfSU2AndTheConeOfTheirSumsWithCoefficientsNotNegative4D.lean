/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D

/-!
# The derivatives of the characters of the spins of SU(2), and the cone of their sums with
coefficients that are not negative

Namespace `Aperanton.ConeOfTheSpinCharacters4D`.

The character of the spin `m / 2` of SU(2) is the polynomial `sP m` (the Chebyshev polynomial
`S_m`) of the character `x` of the defining representation: `sP 0 = 1`, `sP 1 = X`,
`sP (m + 2) = X · sP (m + 1) − sP m`.

* `dS m`: the sum of `(k + 1) · sP k` over `k = m − 1, m − 3, …`, by the recursion
  `dS (m + 2) = (m + 2) · sP (m + 1) + dS m`.
* `derivative_sP`: THE DERIVATIVE, `(sP m)' = dS m`.
* `X_mul_dS_succ`: `X · dS (m + 1) = (m + 1) · sP (m + 1) + 2 · dS m`, so
  `X · (sP m)' = m · sP m + 2 · (the sum of (k + 1) · sP k over k = m − 2, m − 4, …)`.
* `SNN P`: `P` is a finite sum of the `sP m` with coefficients that are not negative. The cone
  holds `0`, `1`, `X`, the constants that are not negative, and is closed under sums, multiples
  that are not negative, the derivative and the product with `X`.
* `SNN.decomp`: THE PARTS OF A MEMBER. For `P` in the cone there are numbers `s₀ ≥ 0`, `σ ≥ 0`
  and a member `Q` of the cone with: `P − s₀` in the cone, `P' = σ X + Q`, and
  `X P' − (P − s₀) − σ` in the cone. (`s₀` is the coefficient of `sP 0` in `P` and `σ` the
  coefficient of `sP 1` in `P'`.)
* `eval_sP`: the value of `sP m` at the character of `g` is `spinChar m g`.
-/

set_option autoImplicit false

open Polynomial

namespace Aperanton.ConeOfTheSpinCharacters4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The polynomials of the spins -/

/-- The polynomial of the spin `m / 2`: the Chebyshev polynomial `S_m`. -/
def sP (m : ℕ) : ℝ[X] := Polynomial.Chebyshev.S ℝ (m : ℤ)

theorem sP_zero : sP 0 = 1 := by
  unfold sP
  simp [Polynomial.Chebyshev.S_zero]

theorem sP_one : sP 1 = X := by
  unfold sP
  simp [Polynomial.Chebyshev.S_one]

theorem sP_add_two (m : ℕ) : sP (m + 2) = X * sP (m + 1) - sP m := by
  unfold sP
  have h := Polynomial.Chebyshev.S_add_two ℝ (m : ℤ)
  have e1 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
  have e2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, h]

theorem X_mul_sP_succ (m : ℕ) : X * sP (m + 1) = sP (m + 2) + sP m := by
  rw [sP_add_two]
  ring

theorem eval_sP (m : ℕ) (g : SU2Group) : (sP m).eval (χ g) = spinChar m g := rfl

/-! ## Section 2. The derivative -/

/-- The sum of `(k + 1) · sP k` over `k = m − 1, m − 3, …`. -/
def dS : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | (m + 2) => C ((m : ℝ) + 2) * sP (m + 1) + dS m

theorem dS_zero : dS 0 = 0 := rfl

theorem dS_one : dS 1 = 1 := rfl

theorem dS_add_two (m : ℕ) : dS (m + 2) = C ((m : ℝ) + 2) * sP (m + 1) + dS m := rfl

/-- `X · dS (m + 1) = (m + 1) · sP (m + 1) + 2 · dS m`. -/
theorem X_mul_dS_succ : ∀ m : ℕ,
    X * dS (m + 1) = C ((m : ℝ) + 1) * sP (m + 1) + 2 * dS m
  | 0 => by
    rw [dS_one, dS_zero, sP_one]
    simp
  | 1 => by
    have e2 : dS 2 = C ((0 : ℕ) + 2 : ℝ) * sP 1 + dS 0 := dS_add_two 0
    have s2 : sP 2 = X * sP 1 - sP 0 := sP_add_two 0
    rw [e2, s2, dS_one, dS_zero, sP_one, sP_zero]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, map_add, map_ofNat, map_one]
    ring
  | (m + 2) => by
    have ih := X_mul_dS_succ m
    have e3 : dS (m + 2 + 1) = C (((m + 1 : ℕ) : ℝ) + 2) * sP (m + 1 + 1) + dS (m + 1) :=
      dS_add_two (m + 1)
    have e2 : dS (m + 2) = C ((m : ℝ) + 2) * sP (m + 1) + dS m := dS_add_two m
    have x2 : X * sP (m + 1 + 1) = sP (m + 2 + 1) + sP (m + 1) := X_mul_sP_succ (m + 1)
    have hx : X * (C (((m + 1 : ℕ) : ℝ) + 2) * sP (m + 1 + 1) + dS (m + 1)) =
        C (((m + 1 : ℕ) : ℝ) + 2) * (X * sP (m + 1 + 1)) + X * dS (m + 1) := by ring
    rw [e3, hx, x2, ih, e2]
    push_cast
    simp only [map_add, map_ofNat, map_one, map_natCast]
    ring

/-- **The derivative of the polynomial of a spin.** -/
theorem derivative_sP : ∀ m : ℕ, derivative (sP m) = dS m
  | 0 => by
    rw [sP_zero, dS_zero]
    simp
  | 1 => by
    rw [sP_one, dS_one]
    simp
  | (m + 2) => by
    have h1 := derivative_sP (m + 1)
    have h0 := derivative_sP m
    have hb := X_mul_dS_succ m
    rw [sP_add_two, derivative_sub, derivative_mul, derivative_X, one_mul, h1, h0, hb,
      dS_add_two]
    simp only [map_add, map_ofNat, map_one, map_natCast]
    ring

/-! ## Section 3. The cone -/

/-- `P` is a finite sum of the polynomials of the spins with coefficients that are not
negative. -/
inductive SNN : ℝ[X] → Prop
  | zero : SNN 0
  | add (P : ℝ[X]) (c : ℝ) (m : ℕ) : 0 ≤ c → SNN P → SNN (P + C c * sP m)

theorem SNN.single {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : SNN (C c * sP m) := by
  have h := SNN.add 0 c m hc SNN.zero
  rwa [zero_add] at h

theorem SNN.add' {P Q : ℝ[X]} (hP : SNN P) (hQ : SNN Q) : SNN (P + Q) := by
  induction hQ with
  | zero => rwa [add_zero]
  | add Q c m hc _ ih =>
    rw [← add_assoc]
    exact SNN.add _ c m hc ih

theorem SNN.smul {P : ℝ[X]} (hP : SNN P) {a : ℝ} (ha : 0 ≤ a) : SNN (C a * P) := by
  induction hP with
  | zero =>
    rw [mul_zero]
    exact SNN.zero
  | add P c m hc _ ih =>
    have e : C a * (P + C c * sP m) = C a * P + C (a * c) * sP m := by
      rw [map_mul]
      ring
    rw [e]
    exact SNN.add _ _ m (mul_nonneg ha hc) ih

theorem SNN.sP_mem (m : ℕ) : SNN (sP m) := by
  have h := SNN.single zero_le_one m
  rwa [map_one, one_mul] at h

theorem SNN.one_mem : SNN (1 : ℝ[X]) := by
  have h := SNN.sP_mem 0
  rwa [sP_zero] at h

theorem SNN.X_mem : SNN (X : ℝ[X]) := by
  have h := SNN.sP_mem 1
  rwa [sP_one] at h

theorem SNN.const_mem {c : ℝ} (hc : 0 ≤ c) : SNN (C c) := by
  have h := SNN.single hc 0
  rwa [sP_zero, mul_one] at h

theorem snn_dS : ∀ m : ℕ, SNN (dS m)
  | 0 => SNN.zero
  | 1 => SNN.one_mem
  | (m + 2) => (SNN.single (by positivity) (m + 1)).add' (snn_dS m)

theorem SNN.deriv_mem {P : ℝ[X]} (hP : SNN P) : SNN (derivative P) := by
  induction hP with
  | zero =>
    rw [map_zero]
    exact SNN.zero
  | add P c m hc _ ih =>
    rw [derivative_add, derivative_C_mul, derivative_sP]
    exact ih.add' ((snn_dS m).smul hc)

theorem SNN.X_mul_mem {P : ℝ[X]} (hP : SNN P) : SNN (Polynomial.X * P) := by
  induction hP with
  | zero =>
    rw [mul_zero]
    exact SNN.zero
  | add P c m hc _ ih =>
    have e : Polynomial.X * (P + C c * sP m) =
        Polynomial.X * P + C c * (Polynomial.X * sP m) := by ring
    rw [e]
    refine ih.add' (SNN.smul ?_ hc)
    cases m with
    | zero =>
      rw [sP_zero, mul_one]
      exact SNN.X_mem
    | succ k =>
      rw [X_mul_sP_succ]
      exact (SNN.sP_mem _).add' (SNN.sP_mem _)

/-! ## Section 4. The parts of a member of the cone -/

/-- For an odd index, `dS` less one is in the cone. -/
theorem snn_dS_odd_sub_one : ∀ j : ℕ, SNN (dS (2 * j + 1) - 1)
  | 0 => by
    have e : dS (2 * 0 + 1) - 1 = 0 := by
      rw [show 2 * 0 + 1 = 1 from rfl, dS_one, sub_self]
    rw [e]
    exact SNN.zero
  | (j + 1) => by
    have ih := snn_dS_odd_sub_one j
    have e : dS (2 * (j + 1) + 1) - 1 =
        (dS (2 * j + 1) - 1) + C (((2 * j + 1 : ℕ) : ℝ) + 2) * sP (2 * j + 1 + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from by ring, dS_add_two]
      ring
    rw [e]
    exact SNN.add _ _ _ (by positivity) ih

/-- For an even index from two, `dS` less `2 X` is in the cone. -/
theorem snn_dS_even_sub_two_X : ∀ j : ℕ, SNN (dS (2 * j + 2) - C 2 * Polynomial.X)
  | 0 => by
    have e : dS (2 * 0 + 2) - C 2 * Polynomial.X = 0 := by
      rw [show 2 * 0 + 2 = 0 + 2 from rfl, dS_add_two, dS_zero, sP_one]
      simp
    rw [e]
    exact SNN.zero
  | (j + 1) => by
    have ih := snn_dS_even_sub_two_X j
    have e : dS (2 * (j + 1) + 2) - C 2 * Polynomial.X =
        (dS (2 * j + 2) - C 2 * Polynomial.X) +
          C (((2 * j + 2 : ℕ) : ℝ) + 2) * sP (2 * j + 2 + 1) := by
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 from by ring, dS_add_two]
      ring
    rw [e]
    exact SNN.add _ _ _ (by positivity) ih

/-- The parts of one polynomial of a spin with a coefficient that is not negative. -/
theorem decomp_single {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∃ s₀ σ : ℝ, ∃ Q : ℝ[X], 0 ≤ s₀ ∧ 0 ≤ σ ∧ SNN Q ∧ SNN (C c * sP m - C s₀) ∧
      derivative (C c * sP m) = C σ * Polynomial.X + Q ∧
      SNN (Polynomial.X * derivative (C c * sP m) - (C c * sP m - C s₀) - C σ) := by
  rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
  · -- even
    cases j with
    | zero =>
      subst hj
      refine ⟨c, 0, 0, hc, le_rfl, SNN.zero, ?_, ?_, ?_⟩
      · rw [show 2 * 0 = 0 from rfl, sP_zero, mul_one, sub_self]
        exact SNN.zero
      · rw [show 2 * 0 = 0 from rfl, sP_zero, mul_one]
        simp
      · have e : Polynomial.X * derivative (C c * sP (2 * 0)) - (C c * sP (2 * 0) - C c) -
            C 0 = 0 := by
          rw [show 2 * 0 = 0 from rfl, sP_zero, mul_one]
          simp
        rw [e]
        exact SNN.zero
    | succ k =>
      have hm : m = 2 * k + 1 + 1 := by omega
      subst hm
      have hd : derivative (C c * sP (2 * k + 1 + 1)) = C c * dS (2 * k + 2) := by
        rw [derivative_C_mul, derivative_sP]
      have hb : Polynomial.X * dS (2 * k + 1 + 1) =
          C (((2 * k + 1 : ℕ) : ℝ) + 1) * sP (2 * k + 1 + 1) + 2 * dS (2 * k + 1) :=
        X_mul_dS_succ (2 * k + 1)
      refine ⟨0, 2 * c, C c * (dS (2 * k + 2) - C 2 * Polynomial.X), le_rfl, by positivity,
        (snn_dS_even_sub_two_X k).smul hc, ?_, ?_, ?_⟩
      · rw [map_zero, sub_zero]
        exact SNN.single hc _
      · rw [hd, map_mul]
        ring
      · have e : Polynomial.X * derivative (C c * sP (2 * k + 1 + 1)) -
            (C c * sP (2 * k + 1 + 1) - C 0) - C (2 * c) =
            C (c * ((2 * k + 1 : ℕ) : ℝ)) * sP (2 * k + 1 + 1) +
              C (2 * c) * (dS (2 * k + 1) - 1) := by
          rw [hd]
          have hx : Polynomial.X * (C c * dS (2 * k + 2)) =
              C c * (Polynomial.X * dS (2 * k + 1 + 1)) := by ring
          rw [hx, hb]
          simp only [map_zero, map_mul, map_add, map_ofNat, map_one, map_natCast]
          ring
        rw [e]
        exact (SNN.single (mul_nonneg hc (by positivity)) _).add'
          ((snn_dS_odd_sub_one k).smul (by positivity))
  · -- odd
    subst hj
    have hd : derivative (C c * sP (2 * j + 1)) = C c * dS (2 * j + 1) := by
      rw [derivative_C_mul, derivative_sP]
    have hb : Polynomial.X * dS (2 * j + 1) =
        C (((2 * j : ℕ) : ℝ) + 1) * sP (2 * j + 1) + 2 * dS (2 * j) := X_mul_dS_succ (2 * j)
    refine ⟨0, 0, C c * dS (2 * j + 1), le_rfl, le_rfl, (snn_dS _).smul hc, ?_, ?_, ?_⟩
    · rw [map_zero, sub_zero]
      exact SNN.single hc _
    · rw [hd, map_zero, zero_mul, zero_add]
    · have e : Polynomial.X * derivative (C c * sP (2 * j + 1)) -
          (C c * sP (2 * j + 1) - C 0) - C 0 =
          C (c * ((2 * j : ℕ) : ℝ)) * sP (2 * j + 1) + C (2 * c) * dS (2 * j) := by
        rw [hd]
        have hx : Polynomial.X * (C c * dS (2 * j + 1)) =
            C c * (Polynomial.X * dS (2 * j + 1)) := by ring
        rw [hx, hb]
        simp only [map_zero, map_mul, map_add, map_ofNat, map_one, map_natCast]
        ring
      rw [e]
      exact (SNN.single (mul_nonneg hc (by positivity)) _).add'
        ((snn_dS _).smul (by positivity))

/-- **The parts of a member of the cone.** -/
theorem SNN.decomp {P : ℝ[X]} (hP : SNN P) :
    ∃ s₀ σ : ℝ, ∃ Q : ℝ[X], 0 ≤ s₀ ∧ 0 ≤ σ ∧ SNN Q ∧ SNN (P - C s₀) ∧
      derivative P = C σ * Polynomial.X + Q ∧
      SNN (Polynomial.X * derivative P - (P - C s₀) - C σ) := by
  induction hP with
  | zero =>
    refine ⟨0, 0, 0, le_rfl, le_rfl, SNN.zero, ?_, ?_, ?_⟩
    · rw [map_zero, sub_zero]
      exact SNN.zero
    · simp
    · have e : Polynomial.X * derivative (0 : ℝ[X]) - ((0 : ℝ[X]) - C 0) - C 0 = 0 := by simp
      rw [e]
      exact SNN.zero
  | add P c m hc _ ih =>
    obtain ⟨s₀, σ, Q, hs, hσ, hQ, h1, h2, h3⟩ := ih
    obtain ⟨s₀', σ', Q', hs', hσ', hQ', h1', h2', h3'⟩ := decomp_single hc m
    refine ⟨s₀ + s₀', σ + σ', Q + Q', add_nonneg hs hs', add_nonneg hσ hσ', hQ.add' hQ',
      ?_, ?_, ?_⟩
    · have e : P + C c * sP m - C (s₀ + s₀') = (P - C s₀) + (C c * sP m - C s₀') := by
        rw [map_add]
        ring
      rw [e]
      exact h1.add' h1'
    · rw [derivative_add, h2, h2', map_add]
      ring
    · have e : Polynomial.X * derivative (P + C c * sP m) - (P + C c * sP m - C (s₀ + s₀')) -
          C (σ + σ') =
          (Polynomial.X * derivative P - (P - C s₀) - C σ) +
            (Polynomial.X * derivative (C c * sP m) - (C c * sP m - C s₀') - C σ') := by
        rw [derivative_add, map_add, map_add]
        ring
      rw [e]
      exact h3.add' h3'

end

end Aperanton.ConeOfTheSpinCharacters4D
