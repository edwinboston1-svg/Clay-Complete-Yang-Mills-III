/-
  Aperanton/DeltaLaw.lean

  THE LAW OF `Δ` AS A LEAN PROPOSITION, WITH ITS OBJECTS; `τ` IS AN INTEGER; THE LAW, THE TRACE FORMULA AND DEURING'S
  COUNT AT THE PRIMES 5 AND 7.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 14.4, items Z1 to Z7, staked at 148cc0e770 before this file existed.  Seat iii-6f, 2026-11-16.
  The head statement of 13.1 is `LawAt p` (the page's `DeltaLaw p`) at every prime `p ≥ 5`.  THIS FILE DOES NOT PROVE IT: it proves it at
  `p = 5` and `p = 7`, by evaluation in the kernel.  The trace formula and Deuring's count at every prime are open.

  WHAT THIS FILE PROVES.
    Z1  `tauZ : ℕ → ℤ` by the convolution formula; `twelve_dvd` (the division by 12 is exact); `tauZ_cast`:
        `(tauZ n : ℂ) = tau n` at every `n`.
    Z2  `frobTrace p a b = p - #{(x, y) : y² = x³ + a x + b}`; `frobTrace_eq_charsum`: it is `-∑ x, χ (x³ + a x + b)`
        at an odd prime; `galoisSum p k`.
    Z3  `LawAt p : galoisSum p 10 = -(p - 1) * (1 + tauZ p)` (the page's `DeltaLaw p`).
    Z4  `lawAt_five`, `lawAt_seven`.
    Z5  `hurwitzH : ℕ → ℚ`, by reduced forms with their weights.
    Z6  `TraceFormulaTwelve p`; `traceFormulaTwelve_five`, `traceFormulaTwelve_seven`.
    Z7  `DeuringCount p t`; `deuringCount_five`, `deuringCount_seven`; `hasse_five`, `hasse_seven`.

  The formula of Z1 is `Δ = (E₄³ - E₆²) / 1728` read on coefficients:
  `(1 + 240 A)³ - (1 - 504 B)² = 144 (5 A + 7 B) + 1728 (100 A² + 8000 A³ - 147 B²)`, `A`, `B` the series of `σ₃`, `σ₅`.
  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.DiscriminantEigen

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.DeltaLaw

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen

/-! ### Z1: `τ` is an integer -/

/-- The divisor sum `σ_j`, as an integer sequence. -/
def sig (j n : ℕ) : ℤ := (ArithmeticFunction.sigma j n : ℤ)

/-- The convolution of two integer sequences. -/
def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f x.1 * g x.2

/-- **Z1.** The integer `τ(n)`. -/
def tauZ (n : ℕ) : ℤ :=
  (5 * sig 3 n + 7 * sig 5 n) / 12 + 100 * conv (sig 3) (sig 3) n
    + 8000 * conv (sig 3) (conv (sig 3) (sig 3)) n - 147 * conv (sig 5) (sig 5) n

theorem twelve_dvd_term (d : ℤ) : (12 : ℤ) ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  have h : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * d ^ 3 + 7 * d ^ 5) 12).mp (by
    push_cast
    exact h (d : ZMod 12))
  exact_mod_cast h2

/-- The division by 12 in `tauZ` is exact. -/
theorem twelve_dvd (n : ℕ) : (12 : ℤ) ∣ 5 * sig 3 n + 7 * sig 5 n := by
  unfold sig
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_term d

/-- The generating series of `σ_j`, over `ℤ`. -/
noncomputable def sigPS (j : ℕ) : PowerSeries ℤ := PowerSeries.mk (sig j)

/-- `E₄` over `ℤ`. -/
noncomputable def E4Z : PowerSeries ℤ := 1 + 240 * sigPS 3

/-- `E₆` over `ℤ`. -/
noncomputable def E6Z : PowerSeries ℤ := 1 - 504 * sigPS 5

/-- The generating series of `tauZ`. -/
noncomputable def tauPS : PowerSeries ℤ := PowerSeries.mk tauZ

/-- The series of the exact quotients `(5 σ₃ + 7 σ₅) / 12`. -/
noncomputable def divPS : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * sig 3 n + 7 * sig 5 n) / 12

theorem coeff_ofNat_mul (m : ℕ) [m.AtLeastTwo] (φ : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((ofNat(m) : PowerSeries ℤ) * φ)
      = (ofNat(m) : ℤ) * PowerSeries.coeff n φ := by
  rw [← map_ofNat (PowerSeries.C (R := ℤ)) m, PowerSeries.coeff_C_mul]

/-- `Δ = (E₄³ - E₆²) / 1728`, over `ℤ`, with no division. -/
theorem key_identity : E4Z * E4Z * E4Z - E6Z * E6Z = 1728 * tauPS := by
  have hC : (144 : PowerSeries ℤ) * (5 * sigPS 3 + 7 * sigPS 5) = 1728 * divPS := by
    ext n
    unfold divPS sigPS
    rw [coeff_ofNat_mul, coeff_ofNat_mul, map_add, coeff_ofNat_mul, coeff_ofNat_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    obtain ⟨c, hc⟩ := twelve_dvd n
    rw [hc, Int.mul_ediv_cancel_left c (by norm_num)]
    ring
  have hT : tauPS = divPS + 100 * (sigPS 3 * sigPS 3)
      + 8000 * (sigPS 3 * (sigPS 3 * sigPS 3)) - 147 * (sigPS 5 * sigPS 5) := by
    ext n
    rw [map_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, tauPS, divPS, sigPS, tauZ, conv]
  rw [hT]
  unfold E4Z E6Z
  linear_combination hC

theorem qExpansion_E4 : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4Z := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, PowerSeries.coeff_map]
  unfold E4Z sigPS
  rw [map_add, PowerSeries.coeff_one, coeff_ofNat_mul, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sig]
  · rw [ifNeg hn.ne', ifNeg hn.ne']
    unfold sig
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem qExpansion_E6 : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) E6Z := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩, PowerSeries.coeff_map]
  unfold E6Z sigPS
  rw [map_sub, PowerSeries.coeff_one, coeff_ofNat_mul, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sig]
  · rw [ifNeg hn.ne', ifNeg hn.ne']
    unfold sig
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

/-- **Z1.** `τ(n)` is the integer `tauZ n`. -/
theorem tauZ_cast (n : ℕ) : (tauZ n : ℂ) = tau n := by
  have h := coeffSeq_smul (1728 : ℂ) deltaMF n
  rw [← e4e6_eq] at h
  have h2 : coeffSeq e4e6 n = ((1728 * tauZ n : ℤ) : ℂ) := by
    unfold coeffSeq
    rw [e4e6_qExpansion, qExpansion_E4, qExpansion_E6, ← map_mul, ← map_mul, ← map_mul, ← map_sub,
      PowerSeries.coeff_map, key_identity, coeff_ofNat_mul]
    unfold tauPS
    rw [PowerSeries.coeff_mk]
    rfl
  rw [h2] at h
  have h3 : (1728 : ℂ) * (tauZ n : ℂ) = 1728 * tau n := by
    push_cast at h
    exact h
  exact mul_left_cancel₀ (by norm_num) h3

/-! ### Z2: the Galois side -/

/-- The number of affine points of `y² = x³ + a x + b` over `ℤ/p`. -/
def affinePoints (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  (Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b).card

/-- **Z2.** The trace of Frobenius of `y² = x³ + a x + b`: `p + 1` less the number of its points. -/
def frobTrace (p : ℕ) [NeZero p] (a b : ZMod p) : ℤ := (p : ℤ) - affinePoints p a b

/-- **Z2.** The sum over the curves `y² = x³ + a x + b` of the `k`-th Hecke sequence of the trace of Frobenius. -/
def galoisSum (p : ℕ) [NeZero p] (k : ℕ) : ℤ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
    heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) k

/-- **Z2.** At an odd prime the trace of Frobenius is the character sum. -/
theorem frobTrace_eq_charsum (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ZMod p) :
    frobTrace p a b = -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b) := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hcount : (affinePoints p a b : ℤ)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x + b) + 1) := by
    unfold affinePoints
    rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hp2 (x ^ 3 + a * x + b), Set.toFinset_ofPred, Finset.card_filter]
  unfold frobTrace
  rw [hcount, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
  simp

/-! ### Z3, Z4: the head statement, and the law at two primes -/

/-- **Z3.** The law of `Δ` at the prime `p` (the head statement of the page's 13.1). -/
def LawAt (p : ℕ) [NeZero p] : Prop := galoisSum p 10 = -((p : ℤ) - 1) * (1 + tauZ p)

instance (p : ℕ) [NeZero p] : Decidable (LawAt p) :=
  inferInstanceAs (Decidable (galoisSum p 10 = -((p : ℤ) - 1) * (1 + tauZ p)))

/-- **Z4.** The law of `Δ` at the prime 5. -/
theorem lawAt_five : LawAt 5 := by decide +kernel

/-- **Z4.** The law of `Δ` at the prime 7. -/
theorem lawAt_seven : LawAt 7 := by decide +kernel

/-! ### Z5: Hurwitz class numbers -/

/-- **Z5.** The Hurwitz class number `H(N)`: the reduced positive definite forms `[a, b, c]` of discriminant `-N`
(`-a < b ≤ a ≤ c`, and `0 ≤ b` if `a = c`), with the weight `1/2` for `[a, 0, a]` and `1/3` for `[a, a, a]`. -/
def hurwitzH (N : ℕ) : ℚ :=
  ∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ b ∈ Finset.Icc (-a + 1) a,
    if 4 * a ∣ b ^ 2 + N ∧ a ≤ (b ^ 2 + N) / (4 * a) ∧ (a = (b ^ 2 + N) / (4 * a) → 0 ≤ b) then
      (if b = 0 ∧ a = (b ^ 2 + N) / (4 * a) then 1 / 2
        else if b = a ∧ a = (b ^ 2 + N) / (4 * a) then 1 / 3 else 1)
    else 0

/-! ### Z6: the trace formula at weight 12, as a proposition, and at two primes -/

/-- **Z6.** The Eichler–Selberg trace formula at weight 12 and level one, at the prime `p` (step R2 of the page). -/
def TraceFormulaTwelve (p : ℕ) : Prop :=
  (tauZ p : ℚ) = -1 - (1 / 2) *
    ∑ t ∈ (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ => t ^ 2 < 4 * (p : ℤ)),
      (heckeSeq t (p : ℤ) 10 : ℚ) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))

instance (p : ℕ) : Decidable (TraceFormulaTwelve p) :=
  inferInstanceAs (Decidable ((tauZ p : ℚ) = -1 - (1 / 2) *
    ∑ t ∈ (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ => t ^ 2 < 4 * (p : ℤ)),
      (heckeSeq t (p : ℤ) 10 : ℚ) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))))

theorem traceFormulaTwelve_five : TraceFormulaTwelve 5 := by decide +kernel

theorem traceFormulaTwelve_seven : TraceFormulaTwelve 7 := by decide +kernel

/-! ### Z7: Deuring's count, as a proposition, and at two primes -/

/-- The number of the pairs `(a, b)` with `4a³ + 27b² ≠ 0` whose curve has the trace `t`. -/
def pairsWithTrace (p : ℕ) [NeZero p] (t : ℤ) : ℕ :=
  (Finset.univ.filter fun ab : ZMod p × ZMod p =>
    4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ frobTrace p ab.1 ab.2 = t).card

/-- **Z7.** Deuring's count at the prime `p` and the trace `t` (step R3 of the page). -/
def DeuringCount (p : ℕ) [NeZero p] (t : ℤ) : Prop :=
  (pairsWithTrace p t : ℚ) = (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))

instance (p : ℕ) [NeZero p] (t : ℤ) : Decidable (DeuringCount p t) :=
  inferInstanceAs (Decidable ((pairsWithTrace p t : ℚ)
    = (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))))

theorem deuringCount_five : ∀ t ∈ Finset.Icc (-4 : ℤ) 4, DeuringCount 5 t := by decide +kernel

theorem deuringCount_seven : ∀ t ∈ Finset.Icc (-5 : ℤ) 5, DeuringCount 7 t := by decide +kernel

/-- The Hasse bound at the prime 5: every curve has `t² < 4p`. -/
theorem hasse_five : ∀ ab : ZMod 5 × ZMod 5, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 →
    (frobTrace 5 ab.1 ab.2) ^ 2 < 20 := by decide +kernel

/-- The Hasse bound at the prime 7. -/
theorem hasse_seven : ∀ ab : ZMod 7 × ZMod 7, 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 →
    (frobTrace 7 ab.1 ab.2) ^ 2 < 28 := by decide +kernel

end Aperanton.DeltaLaw

#print axioms Aperanton.DeltaLaw.twelve_dvd
#print axioms Aperanton.DeltaLaw.key_identity
#print axioms Aperanton.DeltaLaw.tauZ_cast
#print axioms Aperanton.DeltaLaw.frobTrace_eq_charsum
#print axioms Aperanton.DeltaLaw.lawAt_five
#print axioms Aperanton.DeltaLaw.lawAt_seven
#print axioms Aperanton.DeltaLaw.traceFormulaTwelve_five
#print axioms Aperanton.DeltaLaw.traceFormulaTwelve_seven
#print axioms Aperanton.DeltaLaw.deuringCount_five
#print axioms Aperanton.DeltaLaw.deuringCount_seven
#print axioms Aperanton.DeltaLaw.hasse_five
#print axioms Aperanton.DeltaLaw.hasse_seven
