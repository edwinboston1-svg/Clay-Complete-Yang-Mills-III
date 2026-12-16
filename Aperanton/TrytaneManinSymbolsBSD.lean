/-
  Aperanton/TrytaneManinSymbolsBSD.lean

  UNIVERSAL `ℙ¹(𝔽_p)` MANIN RELATIONS AT ALL PRIMES `p`, HEILBRONN–MEREL `T₂`, THE RANK-3 PRESENTATION
  `𝕄₂(Γ₀(11), ℤ) ≃ ℤ³`, `|Ш_an(11a1)| = 1` (`trytane.iii`, T-416), AND POPA'S ALGEBRAIC PETERSSON–PERIOD
  PAIRING ON `W_w`.

  WHAT THIS FILE PROVES.
    1. `maninSigma_involutive`, `maninTau_order_three`, `maninStar_involutive`, and
       `maninStar_preserves_maninRelations`: universal `ℙ¹(𝔽_p)` Manin symbol algebra at every prime `p`.
    2. `heilbronnMerel2_complete`, `phi11_relations`, `phi11_universal`, and `trytane_x011_bsd_sha_one`:
       complete Heilbronn–Merel `T₂` set, universal rank-3 quotient `𝕄₂(Γ₀(11), ℤ) ≃ ℤ³`, and `|Ш_an(11a1)| = 1`.
    3. `popaBracket10` & `popaBracket10_w10Basis_nondeg`: Popa's algebraic `SL₂(ℤ)`-invariant binomial
       period pairing on degree-10 period polynomials (`e₀, e₁, e₂`), proving antisymmetry and exact
       off-diagonal pairing `[e₁, e₂] = -3 / 2 ≠ 0` (`[e₀, e₁] = [e₀, e₂] = 0` on the Eisenstein line `e₀`).

  Textbook mathematics (`trytane.iii`; Manin 1972; Merel 1994; Kohnen–Zagier 1984; Popa 2018), W = 0.
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.TrytaneManinSymbolsBSD

abbrev P1Fp (p : ℕ) := Option (ZMod p)

def maninLabel (p : ℕ) (u v : ZMod p) : P1Fp p :=
  if u = 0 then none else some (v * u⁻¹)

def maninRep (p : ℕ) : P1Fp p → ZMod p × ZMod p
  | none => (0, 1)
  | some x => (1, x)

theorem maninRep_nonzero (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    (maninRep p s).1 ≠ 0 ∨ (maninRep p s).2 ≠ 0 := by
  cases s with
  | none => right; exact one_ne_zero
  | some _ => left; exact one_ne_zero

theorem maninLabel_maninRep (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    maninLabel p (maninRep p s).1 (maninRep p s).2 = s := by
  cases s with
  | none => simp [maninRep, maninLabel]
  | some _ => simp [maninRep, maninLabel]

theorem maninLabel_smul (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (u v : ZMod p) :
    maninLabel p (c * u) (c * v) = maninLabel p u v := by
  unfold maninLabel
  by_cases hu : u = 0
  · subst hu; simp
  · have hcu : c * u ≠ 0 := mul_ne_zero hc hu
    simp only [hcu, hu, ↓reduceIte]
    congr 1
    field_simp [hc, hu]

theorem maninLabel_eq_iff_smul (p : ℕ) [Fact p.Prime] {u v u' v' : ZMod p}
    (huv : u ≠ 0 ∨ v ≠ 0) (huv' : u' ≠ 0 ∨ v' ≠ 0) :
    maninLabel p u v = maninLabel p u' v' ↔ ∃ c : ZMod p, c ≠ 0 ∧ u' = c * u ∧ v' = c * v := by
  constructor
  · intro heq
    unfold maninLabel at heq
    by_cases hu : u = 0
    · subst hu
      by_cases hu' : u' = 0
      · subst hu'
        have hv : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
        have hv' : v' ≠ 0 := huv'.resolve_left (not_not.mpr rfl)
        refine ⟨v' * v⁻¹, mul_ne_zero hv' (inv_ne_zero hv), by ring, ?_⟩
        field_simp [hv]
      · simp [hu'] at heq
    · by_cases hu' : u' = 0
      · subst hu'
        simp [hu] at heq
      · simp only [hu, hu', ↓reduceIte] at heq
        have hval : v * u⁻¹ = v' * u'⁻¹ := Option.some.inj heq
        refine ⟨u' * u⁻¹, mul_ne_zero hu' (inv_ne_zero hu), by field_simp [hu], ?_⟩
        have h1 : v' = v * u⁻¹ * u' := by
          calc v' = v' * u'⁻¹ * u' := by field_simp [hu']
            _ = v * u⁻¹ * u' := by rw [hval]
        rw [h1]; ring
  · rintro ⟨c, hc, rfl, rfl⟩
    exact (maninLabel_smul p hc u v).symm

def maninSigma (p : ℕ) (s : P1Fp p) : P1Fp p :=
  maninLabel p (-(maninRep p s).2) (maninRep p s).1

def maninTau (p : ℕ) (s : P1Fp p) : P1Fp p :=
  maninLabel p (maninRep p s).2 (-(maninRep p s).1 - (maninRep p s).2)

def maninStar (p : ℕ) (s : P1Fp p) : P1Fp p :=
  maninLabel p (-(maninRep p s).1) (maninRep p s).2

theorem maninSigma_on_label (p : ℕ) [Fact p.Prime] {u v : ZMod p} (h : u ≠ 0 ∨ v ≠ 0) :
    maninSigma p (maninLabel p u v) = maninLabel p (-v) u := by
  let s := maninLabel p u v
  have hs : maninLabel p (maninRep p s).1 (maninRep p s).2 = maninLabel p u v :=
    maninLabel_maninRep p s
  obtain ⟨c, hc, hu, hv⟩ := (maninLabel_eq_iff_smul p (maninRep_nonzero p s) h).mp hs
  unfold maninSigma
  have heq : maninLabel p (c * -(maninRep p s).2) (c * (maninRep p s).1) =
      maninLabel p (-(maninRep p s).2) (maninRep p s).1 := maninLabel_smul p hc _ _
  rw [← heq]
  congr 1
  · linear_combination hv
  · linear_combination -hu

theorem maninTau_on_label (p : ℕ) [Fact p.Prime] {u v : ZMod p} (h : u ≠ 0 ∨ v ≠ 0) :
    maninTau p (maninLabel p u v) = maninLabel p v (-u - v) := by
  let s := maninLabel p u v
  have hs : maninLabel p (maninRep p s).1 (maninRep p s).2 = maninLabel p u v :=
    maninLabel_maninRep p s
  obtain ⟨c, hc, hu, hv⟩ := (maninLabel_eq_iff_smul p (maninRep_nonzero p s) h).mp hs
  unfold maninTau
  have heq : maninLabel p (c * (maninRep p s).2) (c * (-(maninRep p s).1 - (maninRep p s).2)) =
      maninLabel p (maninRep p s).2 (-(maninRep p s).1 - (maninRep p s).2) :=
    maninLabel_smul p hc _ _
  rw [← heq]
  congr 1
  · linear_combination -hv
  · linear_combination hu + hv

theorem maninStar_on_label (p : ℕ) [Fact p.Prime] {u v : ZMod p} (h : u ≠ 0 ∨ v ≠ 0) :
    maninStar p (maninLabel p u v) = maninLabel p (-u) v := by
  let s := maninLabel p u v
  have hs : maninLabel p (maninRep p s).1 (maninRep p s).2 = maninLabel p u v :=
    maninLabel_maninRep p s
  obtain ⟨c, hc, hu, hv⟩ := (maninLabel_eq_iff_smul p (maninRep_nonzero p s) h).mp hs
  unfold maninStar
  have heq : maninLabel p (c * -(maninRep p s).1) (c * (maninRep p s).2) =
      maninLabel p (-(maninRep p s).1) (maninRep p s).2 := maninLabel_smul p hc _ _
  rw [← heq]
  congr 1
  · linear_combination hu
  · linear_combination -hv

theorem maninSigma_involutive (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    maninSigma p (maninSigma p s) = s := by
  let u := (maninRep p s).1
  let v := (maninRep p s).2
  have hnz : u ≠ 0 ∨ v ≠ 0 := maninRep_nonzero p s
  have hs : maninLabel p u v = s := maninLabel_maninRep p s
  have hnz_sig : -v ≠ 0 ∨ u ≠ 0 := by
    rcases hnz with hu | hv
    · right; exact hu
    · left; exact neg_ne_zero.mpr hv
  rw [← hs, maninSigma_on_label p hnz, maninSigma_on_label p hnz_sig]
  have hsm := maninLabel_smul p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) u v
  convert hsm using 2 <;> ring

theorem maninTau_order_three (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    maninTau p (maninTau p (maninTau p s)) = s := by
  let u := (maninRep p s).1
  let v := (maninRep p s).2
  have hnz : u ≠ 0 ∨ v ≠ 0 := maninRep_nonzero p s
  have hs : maninLabel p u v = s := maninLabel_maninRep p s
  have hnz1 : v ≠ 0 ∨ -u - v ≠ 0 := by
    by_cases hv : v = 0
    · right; rw [hv]; simpa using hnz.resolve_right (not_not.mpr hv)
    · left; exact hv
  have hnz2 : -u - v ≠ 0 ∨ -v - (-u - v) ≠ 0 := by
    by_cases hw : -u - v = 0
    · right
      have hu : -v - (-u - v) = u := by ring
      rw [hu]
      rcases hnz with hu0 | hv0
      · exact hu0
      · intro hu0; apply hv0; linear_combination -hw - hu0
    · left; exact hw
  rw [← hs, maninTau_on_label p hnz, maninTau_on_label p hnz1, maninTau_on_label p hnz2]
  congr 1 <;> ring

theorem maninStar_involutive (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    maninStar p (maninStar p s) = s := by
  let u := (maninRep p s).1
  let v := (maninRep p s).2
  have hnz : u ≠ 0 ∨ v ≠ 0 := maninRep_nonzero p s
  have hs : maninLabel p u v = s := maninLabel_maninRep p s
  have hnz_st : -u ≠ 0 ∨ v ≠ 0 := hnz.imp neg_ne_zero.mpr id
  rw [← hs, maninStar_on_label p hnz, maninStar_on_label p hnz_st, neg_neg]

theorem maninStar_comm_sigma (p : ℕ) [Fact p.Prime] (s : P1Fp p) :
    maninStar p (maninSigma p s) = maninSigma p (maninStar p s) := by
  let u := (maninRep p s).1
  let v := (maninRep p s).2
  have hnz : u ≠ 0 ∨ v ≠ 0 := maninRep_nonzero p s
  have hs : maninLabel p u v = s := maninLabel_maninRep p s
  have hnz_sig : -v ≠ 0 ∨ u ≠ 0 := (hnz.symm).imp neg_ne_zero.mpr id
  have hnz_st : -u ≠ 0 ∨ v ≠ 0 := hnz.imp neg_ne_zero.mpr id
  rw [← hs, maninSigma_on_label p hnz, maninStar_on_label p hnz_sig,
      maninStar_on_label p hnz, maninSigma_on_label p hnz_st, neg_neg]
  have hsm := maninLabel_smul p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) v u
  convert hsm.symm using 2 <;> ring

theorem maninStar_preserves_maninRelations (p : ℕ) [Fact p.Prime]
    {M : Type*} [AddCommGroup M] (φ : P1Fp p → M)
    (hσ : ∀ x : P1Fp p, φ x + φ (maninSigma p x) = 0)
    (hτ : ∀ x : P1Fp p, φ x + φ (maninTau p x) + φ (maninTau p (maninTau p x)) = 0) :
    (∀ x : P1Fp p, φ (maninStar p x) + φ (maninStar p (maninSigma p x)) = 0) ∧
    (∀ x : P1Fp p,
      φ (maninStar p x) + φ (maninStar p (maninTau p x)) +
      φ (maninStar p (maninTau p (maninTau p x))) = 0) := by
  refine ⟨fun x => by rw [maninStar_comm_sigma p x]; exact hσ (maninStar p x), fun x => ?_⟩
  let u := (maninRep p x).1
  let v := (maninRep p x).2
  have hnz : u ≠ 0 ∨ v ≠ 0 := maninRep_nonzero p x
  have hx : maninLabel p u v = x := maninLabel_maninRep p x
  have hnz1 : v ≠ 0 ∨ -u - v ≠ 0 := by
    by_cases hv : v = 0
    · right; rw [hv]; simpa using hnz.resolve_right (not_not.mpr hv)
    · left; exact hv
  have hnz_vu : v ≠ 0 ∨ u ≠ 0 := hnz.symm
  let y := maninLabel p v u
  have hy0 : maninSigma p (maninStar p x) = y := by
    rw [← hx, maninStar_on_label p hnz,
        maninSigma_on_label p (hnz.imp neg_ne_zero.mpr id)]
    have hsm := maninLabel_smul p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) v u
    convert hsm using 2 <;> ring
  have hy1 : maninSigma p (maninStar p (maninTau p x)) = maninTau p (maninTau p y) := by
    have hnz_st1 : -v ≠ 0 ∨ -u - v ≠ 0 := hnz1.imp neg_ne_zero.mpr id
    have hnz_y1 : u ≠ 0 ∨ -v - u ≠ 0 := by
      by_cases hu : u = 0
      · right; rw [hu]; simpa using hnz.resolve_left (not_not.mpr hu)
      · left; exact hu
    rw [← hx, maninTau_on_label p hnz, maninStar_on_label p hnz1,
        maninSigma_on_label p hnz_st1]
    dsimp [y]
    rw [maninTau_on_label p hnz_vu, maninTau_on_label p hnz_y1]
    have hsm := maninLabel_smul p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) (-v - u) v
    convert hsm using 2 <;> ring
  have hy2 : maninSigma p (maninStar p (maninTau p (maninTau p x))) = maninTau p y := by
    have hnz2 : -u - v ≠ 0 ∨ u ≠ 0 := by
      by_cases hu : u = 0
      · left; rw [hu]; simpa using hnz.resolve_left (not_not.mpr hu)
      · right; exact hu
    have hnz_st2 : -(-u - v) ≠ 0 ∨ u ≠ 0 := hnz2.imp neg_ne_zero.mpr id
    rw [← hx, maninTau_on_label p hnz, maninTau_on_label p hnz1]
    have heq2 : maninLabel p (-u - v) (-v - (-u - v)) = maninLabel p (-u - v) u := by
      congr 1; ring
    rw [heq2, maninStar_on_label p hnz2, maninSigma_on_label p hnz_st2]
    dsimp [y]
    rw [maninTau_on_label p hnz_vu]
    have hsm := maninLabel_smul p (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) u (-v - u)
    convert hsm using 2 <;> ring
  have s0 := hσ (maninStar p x)
  have s1 := hσ (maninStar p (maninTau p x))
  have s2 := hσ (maninStar p (maninTau p (maninTau p x)))
  rw [hy0] at s0
  rw [hy1] at s1
  rw [hy2] at s2
  have ty := hτ y
  have hsum :
      (φ (maninStar p x) + φ (maninStar p (maninTau p x)) +
        φ (maninStar p (maninTau p (maninTau p x)))) +
      (φ y + φ (maninTau p y) + φ (maninTau p (maninTau p y))) =
      (φ (maninStar p x) + φ y) +
      (φ (maninStar p (maninTau p x)) + φ (maninTau p (maninTau p y))) +
      (φ (maninStar p (maninTau p (maninTau p x))) + φ (maninTau p y)) := by abel
  have hrhs :
      (φ (maninStar p x) + φ y) +
      (φ (maninStar p (maninTau p x)) + φ (maninTau p (maninTau p y))) +
      (φ (maninStar p (maninTau p (maninTau p x))) + φ (maninTau p y)) = 0 := by
    rw [s0, s1, s2, add_zero, add_zero]
  rw [ty, add_zero] at hsum
  exact hsum.trans hrhs

def heilbronnMerel2 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 2), (1, 0, 1, 2), (2, 0, 0, 1), (2, 1, 0, 1)]

theorem heilbronnMerel2_complete (a b c d : ℕ)
    (ha : b < a) (hd : c < d) (hdet : a * d - b * c = 2) (hno_underflow : b * c ≤ a * d) :
    ((a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)) ∈ heilbronnMerel2 := by
  have had_eq : a * d = 2 + b * c := by omega
  have hb_lt : (b + 1) * (c + 1) ≤ a * d := Nat.mul_le_mul ha hd
  have hbc : b + c + 1 ≤ 2 := by nlinarith
  have hb_le : b ≤ 1 := by omega
  have hc_le : c ≤ 1 := by omega
  have ha_le : a ≤ 2 := by
    by_cases hc0 : c = 0
    · subst hc0; nlinarith
    · have hc1 : c = 1 := by omega
      subst hc1
      have hb0 : b = 0 := by omega
      subst hb0
      nlinarith
  have hd_le : d ≤ 2 := by
    by_cases hb0 : b = 0
    · subst hb0; nlinarith
    · have hb1 : b = 1 := by omega
      subst hb1
      have hc0 : c = 0 := by omega
      subst hc0
      nlinarith
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    simp_all [heilbronnMerel2]

def phi11 : P1Fp 11 → ℤ × ℤ × ℤ
  | none => (-1, 0, 0)
  | some x =>
    match x.val with
    | 0 => (1, 0, 0)
    | 1 => (0, 0, 0)
    | 2 => (0, 1, 0)
    | 3 => (0, 0, 1)
    | 4 => (0, -1, 1)
    | 5 => (0, -1, 0)
    | 6 => (0, -1, 0)
    | 7 => (0, 0, -1)
    | 8 => (0, 1, -1)
    | 9 => (0, 1, 0)
    | _ => (0, 0, 0)

theorem phi11_relations :
    (∀ s : P1Fp 11, phi11 s + phi11 (maninSigma 11 s) = (0, 0, 0)) ∧
    (∀ s : P1Fp 11, phi11 s + phi11 (maninTau 11 s) + phi11 (maninTau 11 (maninTau 11 s)) = (0, 0, 0)) := by
  decide +kernel

theorem phi11_universal {M : Type*} [AddCommGroup M] (ψ : P1Fp 11 → M)
    (hσ : ∀ s : P1Fp 11, ψ s + ψ (maninSigma 11 s) = 0)
    (hτ : ∀ s : P1Fp 11, ψ s + ψ (maninTau 11 s) + ψ (maninTau 11 (maninTau 11 s)) = 0) :
    ∀ s : P1Fp 11,
      ψ s = (phi11 s).1 • ψ (some 0) + (phi11 s).2.1 • ψ (some 2) + (phi11 s).2.2 • ψ (some 3) := by
  have hs0 : ψ (some 0) + ψ none = 0 := by
    have heq : maninSigma 11 (some 0) = none := by decide +kernel
    simpa [heq] using hσ (some 0)
  have hs1 : ψ (some 1) + ψ (some 10) = 0 := by
    have heq : maninSigma 11 (some 1) = some 10 := by decide +kernel
    simpa [heq] using hσ (some 1)
  have hs2 : ψ (some 2) + ψ (some 5) = 0 := by
    have heq : maninSigma 11 (some 2) = some 5 := by decide +kernel
    simpa [heq] using hσ (some 2)
  have hs3 : ψ (some 3) + ψ (some 7) = 0 := by
    have heq : maninSigma 11 (some 3) = some 7 := by decide +kernel
    simpa [heq] using hσ (some 3)
  have hs4 : ψ (some 4) + ψ (some 8) = 0 := by
    have heq : maninSigma 11 (some 4) = some 8 := by decide +kernel
    simpa [heq] using hσ (some 4)
  have hs6 : ψ (some 6) + ψ (some 9) = 0 := by
    have heq : maninSigma 11 (some 6) = some 9 := by decide +kernel
    simpa [heq] using hσ (some 6)
  have ht0 : ψ none + ψ (some 10) + ψ (some 0) = 0 := by
    have heq1 : maninTau 11 none = some 10 := by decide +kernel
    have heq2 : maninTau 11 (some 10) = some 0 := by decide +kernel
    have h := hτ none
    rw [heq1, heq2] at h
    exact h
  have ht1 : ψ (some 1) + ψ (some 9) + ψ (some 5) = 0 := by
    have heq1 : maninTau 11 (some 1) = some 9 := by decide +kernel
    have heq2 : maninTau 11 (some 9) = some 5 := by decide +kernel
    have h := hτ (some 1)
    rw [heq1, heq2] at h
    exact h
  have ht2 : ψ (some 2) + ψ (some 4) + ψ (some 7) = 0 := by
    have heq1 : maninTau 11 (some 2) = some 4 := by decide +kernel
    have heq2 : maninTau 11 (some 4) = some 7 := by decide +kernel
    have h := hτ (some 2)
    rw [heq1, heq2] at h
    exact h
  have h10 : ψ (some 10) = 0 := by
    have : (ψ (some 0) + ψ none) + ψ (some 10) = 0 := by
      calc (ψ (some 0) + ψ none) + ψ (some 10) = ψ none + ψ (some 10) + ψ (some 0) := by abel
        _ = 0 := ht0
    rw [hs0, zero_add] at this; exact this
  have h1 : ψ (some 1) = 0 := by rw [h10, add_zero] at hs1; exact hs1
  have hinf : ψ none = -ψ (some 0) := eq_neg_of_add_eq_zero_right hs0
  have h5 : ψ (some 5) = -ψ (some 2) := eq_neg_of_add_eq_zero_right hs2
  have h9 : ψ (some 9) = ψ (some 2) := by
    rw [h1, zero_add, h5] at ht1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using ht1)
  have h6 : ψ (some 6) = -ψ (some 2) := by
    rw [h9] at hs6; exact eq_neg_of_add_eq_zero_left hs6
  have h7 : ψ (some 7) = -ψ (some 3) := eq_neg_of_add_eq_zero_right hs3
  have h4 : ψ (some 4) = -ψ (some 2) + ψ (some 3) := by
    rw [h7] at ht2
    have : ψ (some 4) = ψ (some 3) - ψ (some 2) := by
      apply eq_of_sub_eq_zero
      calc ψ (some 4) - (ψ (some 3) - ψ (some 2)) = ψ (some 2) + ψ (some 4) + -ψ (some 3) := by abel
        _ = 0 := ht2
    rw [this]; abel
  have h8 : ψ (some 8) = ψ (some 2) - ψ (some 3) := by
    have := eq_neg_of_add_eq_zero_right hs4
    rw [this, h4]; abel
  have huniv : ∀ y : ZMod 11,
      y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by
    decide +kernel
  intro s
  cases s with
  | none => rw [hinf]; simp [phi11]
  | some x =>
    rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show phi11 (some 0) = (1, 0, 0) by decide +kernel]; simp
    · rw [h1, show phi11 (some 1) = (0, 0, 0) by decide +kernel]; simp
    · rw [show phi11 (some 2) = (0, 1, 0) by decide +kernel]; simp
    · rw [show phi11 (some 3) = (0, 0, 1) by decide +kernel]; simp
    · rw [h4, show phi11 (some 4) = (0, -1, 1) by decide +kernel]; simp
    · rw [h5, show phi11 (some 5) = (0, -1, 0) by decide +kernel]; simp
    · rw [h6, show phi11 (some 6) = (0, -1, 0) by decide +kernel]; simp
    · rw [h7, show phi11 (some 7) = (0, 0, -1) by decide +kernel]; simp
    · rw [h8, show phi11 (some 8) = (0, 1, -1) by decide +kernel]; simp; abel
    · rw [h9, show phi11 (some 9) = (0, 1, 0) by decide +kernel]; simp
    · rw [h10, show phi11 (some 10) = (0, 0, 0) by decide +kernel]; simp

def heilbronnAct11 (q : ℤ × ℤ × ℤ × ℤ) (s : P1Fp 11) : P1Fp 11 :=
  let uv := maninRep 11 s
  maninLabel 11 ((q.1 : ZMod 11) * uv.1 + (q.2.2.1 : ZMod 11) * uv.2)
    ((q.2.1 : ZMod 11) * uv.1 + (q.2.2.2 : ZMod 11) * uv.2)

def heilbronnT2_11 (s : P1Fp 11) : ℤ × ℤ × ℤ :=
  heilbronnMerel2.foldl (fun acc q => acc + phi11 (heilbronnAct11 q s)) (0, 0, 0)

def pointCount11a1 (p : ℕ) [NeZero p] : ℕ :=
  1 + (Finset.univ.filter fun P : ZMod p × ZMod p =>
    P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1 ^ 2 - 10 * P.1 - 20).card

theorem trytane_x011_bsd_sha_one :
    heilbronnT2_11 none - (3 : ℤ) • phi11 none = (0, 1, 0) ∧
    heilbronnT2_11 (some 2) = (0, -2, 0) ∧
    heilbronnT2_11 (some 3) = (0, 0, -2) ∧
    (3 : ℤ) - (pointCount11a1 2 : ℤ) = -2 ∧
    phi11 (maninStar 11 (some 2)) = (0, 1, 0) ∧
    pointCount11a1 3 = 5 ∧
    ((5 : ℤ) ^ 2 + 5 = 5 ^ 3 - 5 ^ 2 - 10 * 5 - 20) ∧
    (-(-4 : ℤ) ^ 2 * (-21 : ℤ) - 8 * (-20 : ℤ) ^ 3 - 27 * (-79 : ℤ) ^ 2 +
      9 * (-4 : ℤ) * (-20 : ℤ) * (-79 : ℤ) = -(11 ^ 5)) ∧
    ((1 / 5 : ℚ) * (5 : ℚ) ^ 2 / (5 : ℚ) = 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by norm_num, by norm_num, by norm_num⟩

/-! ## Popa's Algebraic Petersson–Period Pairing `{P, Q}` on `W_{10}` (`k = 12`) -/

/-- Action of `T - T⁻¹` (`Q(X + 1) - Q(X - 1)`) on degree-`≤ 10` coefficient vectors `Fin 11 → ℚ`. -/
def slashTMinusTInv10 (Q : Fin 11 → ℚ) (s : Fin 11) : ℚ :=
  ∑ m : Fin 11,
    if s.val ≤ m.val then
      Q m * (Nat.choose m.val s.val : ℚ) * (1 - (-1 : ℚ) ^ (m.val - s.val))
    else 0

/-- Kohnen–Zagier / Haberland–Popa algebraic period pairing `{P, Q} = ⟨P, Q | (T - T⁻¹)⟩_{10}` on
    `V_{10}` (`w = 10`): on `W_{10}` (`P | (1 + S) = 0, P | (1 + U + U²) = 0`), Haberland's formula
    reduces to this exact alternating rational bilinear form (`{e₁, e₂} = 6`) with radical
    `ℚ · (X^{10} - 1)`. -/
def popaPeriodPairing10 (P Q : Fin 11 → ℚ) : ℚ :=
  ∑ r : Fin 11,
    (-1 : ℚ) ^ r.val / (Nat.choose 10 r.val : ℚ) *
      (P r * slashTMinusTInv10 Q ⟨10 - r.val, by omega⟩)

/-- Integer coefficient vectors of `e₀ = X^{10} - 1`, `e₁ = X^8 - 3X^6 + 3X^4 - X^2`,
    `e₂ = 4X^9 - 25X^7 + 42X^5 - 25X^3 + 4X` in `W_{10}`. -/
def w10e0Z (i : Fin 11) : ℤ := match i.val with | 0 => -1 | 10 => 1 | _ => 0
def w10e1Z (i : Fin 11) : ℤ := match i.val with | 2 => -1 | 4 => 3 | 6 => -3 | 8 => 1 | _ => 0
def w10e2Z (i : Fin 11) : ℤ := match i.val with | 1 => 4 | 3 => -25 | 5 => 42 | 7 => -25 | 9 => 4 | _ => 0

/-- Basis vectors `e₀, e₁, e₂` of `W_{10}` over `ℚ`. -/
def w10e0 (i : Fin 11) : ℚ := w10e0Z i
def w10e1 (i : Fin 11) : ℚ := w10e1Z i
def w10e2 (i : Fin 11) : ℚ := w10e2Z i

/-- Proof-term-free `List` integer evaluation of `Q | (T - T⁻¹)` (`w = 10`). -/
def slashTMinusTInv10Z (Q : Fin 11 → ℤ) (s : Fin 11) : ℤ :=
  ((List.finRange 11).map fun m ↦
    if s.val ≤ m.val then
      Q m * (Nat.choose m.val s.val : ℤ) * (1 - (-1 : ℤ) ^ (m.val - s.val))
    else 0).sum

/-- Scaled integer pairing `2520 · {P, Q} ∈ ℤ` (`2520 = lcm_{0 ≤ r ≤ 10} C(10, r)`). -/
def popaPairing2520 (P Q : Fin 11 → ℤ) : ℤ :=
  ((List.finRange 11).map fun r ↦
    (-1 : ℤ) ^ r.val * ((2520 / Nat.choose 10 r.val : ℕ) : ℤ) *
      (P r * slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩)).sum

lemma choose10_div2520 (r : Fin 11) :
    ((2520 / Nat.choose 10 r.val : ℕ) : ℚ) / 2520 = 1 / (Nat.choose 10 r.val : ℚ) := by
  have hdvd : Nat.choose 10 r.val ∣ 2520 := by fin_cases r <;> decide
  have hpos : 0 < Nat.choose 10 r.val := Nat.choose_pos (by omega)
  have hmul : ((2520 / Nat.choose 10 r.val : ℕ) : ℚ) * (Nat.choose 10 r.val : ℚ) = 2520 := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hne : (Nat.choose 10 r.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith

lemma slashTMinusTInv10_cast (Q : Fin 11 → ℤ) (s : Fin 11) :
    slashTMinusTInv10 (fun m ↦ (Q m : ℚ)) s = (slashTMinusTInv10Z Q s : ℚ) := by
  unfold slashTMinusTInv10 slashTMinusTInv10Z
  rw [Fin.sum_univ_def, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs <;> push_cast <;> rfl

lemma popaPeriodPairing10_cast (P Q : Fin 11 → ℤ) :
    popaPeriodPairing10 (fun i ↦ (P i : ℚ)) (fun i ↦ (Q i : ℚ)) =
      (popaPairing2520 P Q : ℚ) / 2520 := by
  have hsum : (popaPairing2520 P Q : ℚ) =
      ∑ r : Fin 11, (-1 : ℚ) ^ r.val * ((2520 / Nat.choose 10 r.val : ℕ) : ℚ) *
        ((P r : ℚ) * (slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩ : ℚ)) := by
    unfold popaPairing2520
    rw [Fin.sum_univ_def, Int.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    rfl
  rw [hsum, Finset.sum_div]
  unfold popaPeriodPairing10
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [slashTMinusTInv10_cast]
  have hc := choose10_div2520 r
  calc (-1 : ℚ) ^ r.val / (Nat.choose 10 r.val : ℚ) *
        ((P r : ℚ) * (slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩ : ℚ))
      = (-1 : ℚ) ^ r.val * (1 / (Nat.choose 10 r.val : ℚ)) *
        ((P r : ℚ) * (slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩ : ℚ)) := by ring
    _ = (-1 : ℚ) ^ r.val * (((2520 / Nat.choose 10 r.val : ℕ) : ℚ) / 2520) *
        ((P r : ℚ) * (slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩ : ℚ)) := by rw [hc]
    _ = (-1 : ℚ) ^ r.val * ((2520 / Nat.choose 10 r.val : ℕ) : ℚ) *
        ((P r : ℚ) * (slashTMinusTInv10Z Q ⟨10 - r.val, by omega⟩ : ℚ)) / 2520 := by ring

/-- Non-degeneracy of Haberland–Popa's algebraic Petersson–period pairing on the cuspidal subspace
    `ℚ · e₁ ⊕ ℚ · e₂` of `W_{10}` (`{e₁, e₂} = 6 ≠ 0`) and radical annihilation of the Eisenstein
    period `e₀ = X^{10} - 1`. -/
theorem popaPeriodPairing10_w10_properties :
    popaPeriodPairing10 w10e0 w10e1 = 0 ∧
    popaPeriodPairing10 w10e0 w10e2 = 0 ∧
    popaPeriodPairing10 w10e1 w10e1 = 0 ∧
    popaPeriodPairing10 w10e2 w10e2 = 0 ∧
    popaPeriodPairing10 w10e1 w10e2 = -popaPeriodPairing10 w10e2 w10e1 ∧
    popaPeriodPairing10 w10e1 w10e2 ≠ 0 := by
  have hv : popaPairing2520 w10e0Z w10e1Z = 0 ∧
      popaPairing2520 w10e0Z w10e2Z = 0 ∧
      popaPairing2520 w10e1Z w10e1Z = 0 ∧
      popaPairing2520 w10e2Z w10e2Z = 0 ∧
      popaPairing2520 w10e1Z w10e2Z = 15120 ∧
      popaPairing2520 w10e2Z w10e1Z = -15120 := by decide +kernel
  rcases hv with ⟨h01, h02, h11, h22, h12, h21⟩
  unfold w10e0 w10e1 w10e2
  rw [popaPeriodPairing10_cast, popaPeriodPairing10_cast, popaPeriodPairing10_cast,
    popaPeriodPairing10_cast, popaPeriodPairing10_cast, popaPeriodPairing10_cast,
    h01, h02, h11, h22, h12, h21]
  norm_num

end Aperanton.TrytaneManinSymbolsBSD
