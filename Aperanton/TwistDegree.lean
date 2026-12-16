/-
  Aperanton/TwistDegree.lean

  THE DEGREE OF A MAP BETWEEN TWO ELLIPTIC CURVES IS A QUADRATIC FORM: THE EXACT PARALLELOGRAM LAW ON THE POINTS
  OF A TWIST OVER `k(x)`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 16.4, item Q, staked at f9c2e140a5 before this file existed.  Seat iii-6f, 2026-11-16.

  THE OBJECT.  For `a, b` in a field `k` and a nonzero `f ∈ k[x]`, the curve `twist a b f : Y² = X³ + a f² X + b f³`
  over `k(x)`.  Its points are the solutions `(u, v) = (X / f, Y / f²)` of `f · v² = u³ + a u + b`, with the point at
  infinity: when `f = x³ + a₀ x + b₀` they are the maps `(x, y) ↦ (u(x), y · v(x))` from `y² = x³ + a₀ x + b₀` to
  `y² = x³ + a x + b` that commute with `-1`.  `uDeg P` is the degree of the rational function `u`.

  WHAT THIS FILE PROVES.
    Q   `parallelogram`: `uDeg (P + Q) + uDeg (P - Q) = 2 * uDeg P + 2 * uDeg Q`, exactly, for every pair of points,
        when `-16 (4a³ + 27b²) ≠ 0` and `f ≠ 0`.
    Q'  `quadratic_combo`: a function `q` on an abelian group with the parallelogram law satisfies
        `q (x + n • y) = q x + n * (q (x + y) - q x - q y) + n² * q y` for every integer `n`.

  HOW.  Mathlib (M. Stoll, 2026) holds the map `(x₁x₂ : x₁ + x₂ : 1) ↦ (x₊x₋ : x₊ + x₋ : 1)` on any Weierstrass curve
  over a field (`sym2x_add_sub_eq_addSubMap_sym2x`).  On the twist it is the map of `y² = x³ + a x + b` itself in the
  coordinate `u`, three quadrics with coefficients in `k`; they have no common zero (`cert_s`, `cert_t`, `cert_u`), so
  on a triple of polynomials without common factor they double the largest degree and keep the triple without common
  factor.  The triple of two rational functions in lowest terms has no common factor and its largest degree is the
  sum of the two degrees (Gauss).

  WHAT IT DOES NOT PROVE.  That a map of positive degree exists between two given curves (the wall (W-T) of the page's
  16.3).  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.TwistDegree

open Polynomial

/-! ### A. The three quadrics of `y² = x³ + a x + b`, and the certificate that they have no common zero -/

section Ring

variable {R : Type*} [CommRing R]

/-- A quadratic form in three variables, by its six coefficients. -/
def quad (c0 c1 c2 c3 c4 c5 s t u : R) : R :=
  c0 * s ^ 2 + c1 * s * t + c2 * s * u + c3 * t ^ 2 + c4 * t * u + c5 * u ^ 2

/-- The discriminant of `y² = x³ + a x + b`. -/
def asDisc (a b : R) : R := -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- `x₊ · x₋` up to the common factor, in `(s : t : u) = (x₁x₂ : x₁ + x₂ : 1)`. -/
def asF0 (a b s t u : R) : R := quad 1 0 (-2 * a) 0 (-4 * b) (a ^ 2) s t u

/-- `x₊ + x₋` up to the common factor. -/
def asF1 (a b s t u : R) : R := quad 0 2 0 0 (2 * a) (4 * b) s t u

/-- The common factor `(x₁ - x₂)²`. -/
def asF2 (s t u : R) : R := quad 0 0 (-4) 1 0 0 s t u

theorem cert_s (a b s t u : R) :
    quad (asDisc a b) (8 * a ^ 2 * b) (32 * a * b ^ 2) (-12 * a ^ 4 - 96 * a * b ^ 2)
          (-24 * a ^ 3 * b - 192 * b ^ 3) 0 s t u * asF0 a b s t u
      + quad (-4 * a ^ 2 * b) (-64 * a * b ^ 2 - 10 * a ^ 4) (-8 * a ^ 3 * b)
          (-24 * a ^ 3 * b - 192 * b ^ 3) (6 * a ^ 5 + 48 * a ^ 2 * b ^ 2) 0 s t u * asF1 a b s t u
      + quad (32 * a ^ 4 + 224 * a * b ^ 2) (48 * a ^ 3 * b + 384 * b ^ 3)
          (-16 * a ^ 5 - 128 * a ^ 2 * b ^ 2) 0 0 0 s t u * asF2 s t u
      = asDisc a b * s ^ 4 := by
  simp only [quad, asF0, asF1, asF2, asDisc]; ring

theorem cert_t (a b s t u : R) :
    quad 0 (384 * b) 0 (64 * a ^ 2) (128 * a * b) 0 s t u * asF0 a b s t u
      + quad (-192 * b) (-32 * a ^ 2) 0 (128 * a * b) (-32 * a ^ 3) 0 s t u * asF1 a b s t u
      + quad 0 (-256 * a * b) (-192 * b ^ 2) (asDisc a b) 0 0 s t u * asF2 s t u
      = asDisc a b * t ^ 4 := by
  simp only [quad, asF0, asF1, asF2, asDisc]; ring

theorem cert_u (a b s t u : R) :
    quad 0 0 0 (-12) 0 (-64 * a) s t u * asF0 a b s t u
      + quad 0 6 0 0 (-10 * a) (-108 * b) s t u * asF1 a b s t u
      + quad 0 0 (-16 * a) 0 (-48 * b) (32 * a ^ 2) s t u * asF2 s t u
      = asDisc a b * u ^ 4 := by
  simp only [quad, asF0, asF1, asF2, asDisc]; ring

/-- On the twist by `f` the three quadrics are those of the curve itself, in the coordinate `u = X / f`. -/
theorem asF0_scale (a b f c s t u : R) :
    asF0 (a * f ^ 2) (b * f ^ 3) (c * (f ^ 2 * s)) (c * (f * t)) (c * u)
      = c ^ 2 * f ^ 2 * (f ^ 2 * asF0 a b s t u) := by
  simp only [asF0, quad]; ring

theorem asF1_scale (a b f c s t u : R) :
    asF1 (a * f ^ 2) (b * f ^ 3) (c * (f ^ 2 * s)) (c * (f * t)) (c * u)
      = c ^ 2 * f ^ 2 * (f * asF1 a b s t u) := by
  simp only [asF1, quad]; ring

theorem asF2_scale (f c s t u : R) :
    asF2 (c * (f ^ 2 * s)) (c * (f * t)) (c * u) = c ^ 2 * f ^ 2 * asF2 s t u := by
  simp only [asF2, quad]; ring

end Ring

/-! ### B. Triples of polynomials without common factor -/

section Poly

variable {k : Type*} [Field k]

/-- The largest degree of the three entries. -/
def maxDeg3 (v : Fin 3 → k[X]) : ℕ := Finset.univ.sup fun i => (v i).natDegree

theorem natDegree_le_maxDeg3 (v : Fin 3 → k[X]) (i : Fin 3) : (v i).natDegree ≤ maxDeg3 v :=
  Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ i)

theorem exists_natDegree_eq_maxDeg3 (v : Fin 3 → k[X]) : ∃ i, (v i).natDegree = maxDeg3 v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i : Fin 3 => (v i).natDegree
  exact ⟨i, hi.symm⟩

/-- The three entries have no common factor. -/
def IsPrim3 (v : Fin 3 → k[X]) : Prop := ∀ d : k[X], (∀ i, d ∣ v i) → IsUnit d

/-- Two triples without common factor that are proportional over `k(x)` have the same largest degree. -/
theorem maxDeg3_eq_of_proportional {v w : Fin 3 → k[X]} (hv : IsPrim3 v) (hw : IsPrim3 w)
    (μ : RatFunc k) (hμ : μ ≠ 0)
    (h : ∀ i, algebraMap k[X] (RatFunc k) (w i) = μ * algebraMap k[X] (RatFunc k) (v i)) :
    maxDeg3 w = maxDeg3 v := by
  have hd : μ.denom ≠ 0 := μ.denom_ne_zero
  have hn : μ.num ≠ 0 := RatFunc.num_ne_zero hμ
  have hdF : algebraMap k[X] (RatFunc k) μ.denom ≠ 0 := RatFunc.algebraMap_ne_zero hd
  have e : algebraMap k[X] (RatFunc k) μ.denom * μ = algebraMap k[X] (RatFunc k) μ.num := by
    have h1 := RatFunc.num_div_denom μ
    calc algebraMap k[X] (RatFunc k) μ.denom * μ
        = algebraMap k[X] (RatFunc k) μ.denom
            * (algebraMap k[X] (RatFunc k) μ.num / algebraMap k[X] (RatFunc k) μ.denom) := by rw [h1]
      _ = algebraMap k[X] (RatFunc k) μ.num := by field_simp
  have key : ∀ i, μ.denom * w i = μ.num * v i := by
    intro i
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_mul, h i, ← mul_assoc, e]
  have hcop : IsCoprime μ.num μ.denom := RatFunc.isCoprime_num_denom μ
  have hdu : IsUnit μ.denom :=
    hv μ.denom fun i => hcop.symm.dvd_of_dvd_mul_left (Dvd.intro (w i) (key i))
  have hnu : IsUnit μ.num :=
    hw μ.num fun i => hcop.dvd_of_dvd_mul_left (Dvd.intro (v i) (key i).symm)
  obtain ⟨r, hr, hrd⟩ := Polynomial.isUnit_iff.mp hdu
  obtain ⟨s, hs, hsn⟩ := Polynomial.isUnit_iff.mp hnu
  have hdeg : ∀ i, (w i).natDegree = (v i).natDegree := by
    intro i
    have := congrArg natDegree (key i)
    rwa [← hrd, ← hsn, natDegree_C_mul hr.ne_zero, natDegree_C_mul hs.ne_zero] at this
  unfold maxDeg3
  exact Finset.sup_congr rfl fun i _ => hdeg i

/-- The symmetric square of two points of the projective line: `(n₁n₂ : n₁d₂ + d₁n₂ : d₁d₂)`. -/
noncomputable def sym2 (p q : Fin 2 → k[X]) : Fin 3 → k[X] :=
  ![p 0 * q 0, p 0 * q 1 + p 1 * q 0, p 1 * q 1]

/-- The degree of a point `(n : d)` of the projective line over `k(x)`. -/
def hDeg (p : Fin 2 → k[X]) : ℕ := max (p 0).natDegree (p 1).natDegree

/-- Gauss: the symmetric square of two points in lowest terms has no common factor. -/
theorem isPrim3_sym2 {p q : Fin 2 → k[X]} (hp : IsCoprime (p 0) (p 1)) (hq : IsCoprime (q 0) (q 1)) :
    IsPrim3 (sym2 p q) := by
  intro d hd
  have h0 : d ∣ p 0 * q 0 := hd 0
  have h1 : d ∣ p 0 * q 1 + p 1 * q 0 := hd 1
  have h2 : d ∣ p 1 * q 1 := hd 2
  obtain ⟨x1, y1, e1⟩ := hp
  obtain ⟨x2, y2, e2⟩ := hq
  have hprod : (x1 * p 0 + y1 * p 1) * (x2 * q 0 + y2 * q 1) = 1 := by rw [e1, e2, one_mul]
  have eA : 1 - (x1 * y2 - y1 * x2) * (p 0 * q 1)
      = x1 * x2 * (p 0 * q 0) + y1 * x2 * (p 0 * q 1 + p 1 * q 0) + y1 * y2 * (p 1 * q 1) := by
    rw [← hprod]; ring
  have eB : (p 0 * q 1) ^ 2 = p 0 * q 1 * (p 0 * q 1 + p 1 * q 0) - p 0 * q 0 * (p 1 * q 1) := by ring
  have one_eq : (1 : k[X]) = (1 - (x1 * y2 - y1 * x2) * (p 0 * q 1)) * (1 + (x1 * y2 - y1 * x2) * (p 0 * q 1))
      + (x1 * y2 - y1 * x2) ^ 2 * (p 0 * q 1) ^ 2 := by ring
  have dA : d ∣ 1 - (x1 * y2 - y1 * x2) * (p 0 * q 1) := by
    rw [eA]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)) (dvd_mul_of_dvd_right h2 _)
  have dB : d ∣ (p 0 * q 1) ^ 2 := by
    rw [eB]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left h0 _)
  apply isUnit_of_dvd_one
  rw [one_eq]
  exact dvd_add (dvd_mul_of_dvd_left dA _) (dvd_mul_of_dvd_right dB _)

/-- A point in lowest terms has a nonzero entry of the largest degree. -/
theorem exists_top_entry {r : Fin 2 → k[X]} (hr : IsCoprime (r 0) (r 1)) :
    (r 0 ≠ 0 ∧ (r 0).natDegree = hDeg r) ∨ (r 1 ≠ 0 ∧ (r 1).natDegree = hDeg r) := by
  by_cases h0 : r 0 = 0
  · right
    have h1 : r 1 ≠ 0 := by
      intro h1
      rw [h0, h1] at hr
      exact not_isUnit_zero (isCoprime_zero_left.mp hr)
    refine ⟨h1, ?_⟩
    simp [hDeg, h0]
  · rcases le_total (r 1).natDegree (r 0).natDegree with h | h
    · left; exact ⟨h0, (max_eq_left h).symm⟩
    · by_cases h1 : r 1 = 0
      · left; refine ⟨h0, ?_⟩; simp [hDeg, h1]
      · right; exact ⟨h1, (max_eq_right h).symm⟩

/-- Gauss: the largest degree of the symmetric square is the sum of the two degrees. -/
theorem maxDeg3_sym2 {p q : Fin 2 → k[X]} (hp : IsCoprime (p 0) (p 1)) (hq : IsCoprime (q 0) (q 1)) :
    maxDeg3 (sym2 p q) = hDeg p + hDeg q := by
  have a0 : (p 0).natDegree ≤ hDeg p := le_max_left _ _
  have a1 : (p 1).natDegree ≤ hDeg p := le_max_right _ _
  have b0 : (q 0).natDegree ≤ hDeg q := le_max_left _ _
  have b1 : (q 1).natDegree ≤ hDeg q := le_max_right _ _
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact natDegree_mul_le.trans (add_le_add a0 b0)
    · exact natDegree_add_le_of_degree_le (natDegree_mul_le.trans (add_le_add a0 b1))
        (natDegree_mul_le.trans (add_le_add a1 b0))
    · exact natDegree_mul_le.trans (add_le_add a1 b1)
  · have e0 : (sym2 p q 0) = p 0 * q 0 := rfl
    have e1 : (sym2 p q 1) = p 0 * q 1 + p 1 * q 0 := rfl
    have e2 : (sym2 p q 2) = p 1 * q 1 := rfl
    have l0 := natDegree_le_maxDeg3 (sym2 p q) 0
    have l1 := natDegree_le_maxDeg3 (sym2 p q) 1
    have l2 := natDegree_le_maxDeg3 (sym2 p q) 2
    rw [e0] at l0
    rw [e1] at l1
    rw [e2] at l2
    -- the mixed case, in both orders
    have mixed : ∀ (n1 d1 n2 d2 : k[X]), n1 ≠ 0 → d2 ≠ 0 →
        d1.natDegree ≤ n1.natDegree → n2.natDegree ≤ d2.natDegree →
        ¬(d1 ≠ 0 ∧ d1.natDegree = n1.natDegree) → ¬(n2 ≠ 0 ∧ n2.natDegree = d2.natDegree) →
        (n1 * d2 + d1 * n2).natDegree = n1.natDegree + d2.natDegree := by
      intro n1 d1 n2 d2 hn1 hd2 hd1 hn2 hA hB
      by_cases hz : d1 * n2 = 0
      · rw [hz, add_zero, natDegree_mul hn1 hd2]
      · have hd1' : d1 ≠ 0 := left_ne_zero_of_mul hz
        have hn2' : n2 ≠ 0 := right_ne_zero_of_mul hz
        have s1 : d1.natDegree < n1.natDegree := lt_of_le_of_ne hd1 fun h => hA ⟨hd1', h⟩
        have s2 : n2.natDegree < d2.natDegree := lt_of_le_of_ne hn2 fun h => hB ⟨hn2', h⟩
        rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul hn1 hd2]
        rw [natDegree_mul hd1' hn2', natDegree_mul hn1 hd2]
        omega
    rcases exists_top_entry hp with ⟨hp0, ep⟩ | ⟨hp1, ep⟩ <;>
      rcases exists_top_entry hq with ⟨hq0, eq⟩ | ⟨hq1, eq⟩
    · rw [← ep, ← eq, ← natDegree_mul hp0 hq0]; exact l0
    · by_cases hA : p 1 ≠ 0 ∧ (p 1).natDegree = (p 0).natDegree
      · rw [← ep, ← eq, ← hA.2, ← natDegree_mul hA.1 hq1]; exact l2
      · by_cases hB : q 0 ≠ 0 ∧ (q 0).natDegree = (q 1).natDegree
        · rw [← ep, ← eq, ← hB.2, ← natDegree_mul hp0 hB.1]; exact l0
        · have := mixed (p 0) (p 1) (q 0) (q 1) hp0 hq1 (by rw [ep]; exact a1) (by rw [eq]; exact b0) hA hB
          rw [← ep, ← eq, ← this]; exact l1
    · by_cases hA : p 0 ≠ 0 ∧ (p 0).natDegree = (p 1).natDegree
      · rw [← ep, ← eq, ← hA.2, ← natDegree_mul hA.1 hq0]; exact l0
      · by_cases hB : q 1 ≠ 0 ∧ (q 1).natDegree = (q 0).natDegree
        · rw [← ep, ← eq, ← hB.2, ← natDegree_mul hp1 hB.1]; exact l2
        · have := mixed (p 1) (p 0) (q 1) (q 0) hp1 hq0 (by rw [ep]; exact a0) (by rw [eq]; exact b1) hA hB
          rw [← ep, ← eq, ← this]
          have e' : p 1 * q 0 + p 0 * q 1 = p 0 * q 1 + p 1 * q 0 := by ring
          rw [e']; exact l1
    · rw [← ep, ← eq, ← natDegree_mul hp1 hq1]; exact l2

/-- A quadratic form with coefficients in `k` at most doubles the degree. -/
theorem natDegree_quad_le {H : ℕ} (c0 c1 c2 c3 c4 c5 : k) {s t u : k[X]}
    (hs : s.natDegree ≤ H) (ht : t.natDegree ≤ H) (hu : u.natDegree ≤ H) :
    (quad (C c0) (C c1) (C c2) (C c3) (C c4) (C c5) s t u).natDegree ≤ 2 * H := by
  have h2 : ∀ (c : k) (p q : k[X]), p.natDegree ≤ H → q.natDegree ≤ H →
      (C c * p * q).natDegree ≤ 2 * H := by
    intro c p q hp hq
    rw [mul_assoc]
    calc (C c * (p * q)).natDegree ≤ (p * q).natDegree := natDegree_C_mul_le _ _
      _ ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ 2 * H := by omega
  have h2' : ∀ (c : k) (p : k[X]), p.natDegree ≤ H → (C c * p ^ 2).natDegree ≤ 2 * H := by
    intro c p hp
    have := h2 c p p hp hp
    rwa [mul_assoc, ← pow_two] at this
  unfold quad
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h2' c0 s hs) (h2 c1 s t hs ht))
    (h2 c2 s u hs hu)) (h2' c3 t ht)) (h2 c4 t u ht hu)) (h2' c5 u hu)

/-- The top coefficient of a quadratic form is the form at the top coefficients. -/
theorem coeff_quad {H : ℕ} (c0 c1 c2 c3 c4 c5 : k) {s t u : k[X]}
    (hs : s.natDegree ≤ H) (ht : t.natDegree ≤ H) (hu : u.natDegree ≤ H) :
    (quad (C c0) (C c1) (C c2) (C c3) (C c4) (C c5) s t u).coeff (2 * H)
      = quad c0 c1 c2 c3 c4 c5 (s.coeff H) (t.coeff H) (u.coeff H) := by
  have hsq : ∀ (c : k) (p : k[X]), p.natDegree ≤ H → (C c * p ^ 2).coeff (2 * H) = c * p.coeff H ^ 2 := by
    intro c p hp
    rw [coeff_C_mul, coeff_pow_of_natDegree_le hp]
  have hmul : ∀ (c : k) (p q : k[X]), p.natDegree ≤ H → q.natDegree ≤ H →
      (C c * p * q).coeff (2 * H) = c * p.coeff H * q.coeff H := by
    intro c p q hp hq
    have e : C c * p * q = C c * (p * q) := mul_assoc _ _ _
    rw [e, coeff_C_mul, two_mul, coeff_mul_add_eq_of_natDegree_le hp hq]
    exact (mul_assoc _ _ _).symm
  simp only [quad, coeff_add, hsq _ _ hs, hsq _ _ ht, hsq _ _ hu, hmul _ _ _ hs ht, hmul _ _ _ hs hu,
    hmul _ _ _ ht hu]

theorem asF0_C (a b : k) (s t u : k[X]) :
    asF0 (C a) (C b) s t u = quad (C 1) (C 0) (C (-2 * a)) (C 0) (C (-4 * b)) (C (a ^ 2)) s t u := by
  simp only [asF0, map_one, map_zero, map_mul, map_neg, map_pow, map_ofNat]

theorem asF1_C (a b : k) (s t u : k[X]) :
    asF1 (C a) (C b) s t u = quad (C 0) (C 2) (C 0) (C 0) (C (2 * a)) (C (4 * b)) s t u := by
  simp only [asF1, map_zero, map_mul, map_ofNat]

theorem asF2_C (s t u : k[X]) :
    asF2 s t u = quad (C 0) (C 0) (C (-4)) (C 1) (C 0) (C 0) s t u := by
  simp only [asF2, map_one, map_zero, map_neg, map_ofNat]

/-- The add-and-subtract map of `y² = x³ + a x + b` on a triple of polynomials. -/
noncomputable def pF (a b : k) (v : Fin 3 → k[X]) : Fin 3 → k[X] :=
  ![asF0 (C a) (C b) (v 0) (v 1) (v 2), asF1 (C a) (C b) (v 0) (v 1) (v 2), asF2 (v 0) (v 1) (v 2)]

theorem asDisc_C (a b : k) : asDisc (C a) (C b) = (C (asDisc a b) : k[X]) := by
  simp only [asDisc, map_mul, map_add, map_neg, map_pow, map_ofNat]

/-- The map keeps a triple without common factor without common factor. -/
theorem isPrim3_pF {a b : k} (hΔ : asDisc a b ≠ 0) {v : Fin 3 → k[X]} (hv : IsPrim3 v) :
    IsPrim3 (pF a b v) := by
  intro d hd
  have h0 : d ∣ asF0 (C a) (C b) (v 0) (v 1) (v 2) := hd 0
  have h1 : d ∣ asF1 (C a) (C b) (v 0) (v 1) (v 2) := hd 1
  have h2 : d ∣ asF2 (v 0) (v 1) (v 2) := hd 2
  have hcomb : ∀ g0 g1 g2 : k[X], d ∣ g0 * asF0 (C a) (C b) (v 0) (v 1) (v 2)
      + g1 * asF1 (C a) (C b) (v 0) (v 1) (v 2) + g2 * asF2 (v 0) (v 1) (v 2) := fun g0 g1 g2 =>
    dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)) (dvd_mul_of_dvd_right h2 _)
  have hstrip : ∀ w : k[X], d ∣ asDisc (C a) (C b) * w → d ∣ w := by
    intro w hw
    have e : w = C (asDisc a b)⁻¹ * (asDisc (C a) (C b) * w) := by
      rw [asDisc_C, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hΔ, C_1, one_mul]
    rw [e]; exact dvd_mul_of_dvd_right hw _
  have hpow : ∀ i, d ∣ v i ^ 4 := by
    intro i
    fin_cases i
    · change d ∣ v 0 ^ 4
      apply hstrip
      rw [← cert_s (C a) (C b) (v 0) (v 1) (v 2)]
      exact hcomb _ _ _
    · change d ∣ v 1 ^ 4
      apply hstrip
      rw [← cert_t (C a) (C b) (v 0) (v 1) (v 2)]
      exact hcomb _ _ _
    · change d ∣ v 2 ^ 4
      apply hstrip
      rw [← cert_u (C a) (C b) (v 0) (v 1) (v 2)]
      exact hcomb _ _ _
  by_contra hu
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hz : ∀ i, v i = 0 := fun i =>
      (pow_eq_zero_iff (by norm_num)).mp (eq_zero_of_zero_dvd (hpow i))
    exact not_isUnit_zero (hv 0 fun i => by simp [hz i])
  obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  exact hπ.not_isUnit (hv π fun i => hπ.prime.dvd_of_dvd_pow (hπd.trans (hpow i)))

/-- The map doubles the largest degree. -/
theorem maxDeg3_pF {a b : k} (hΔ : asDisc a b ≠ 0) (v : Fin 3 → k[X]) :
    maxDeg3 (pF a b v) = 2 * maxDeg3 v := by
  have h0 := natDegree_le_maxDeg3 v 0
  have h1 := natDegree_le_maxDeg3 v 1
  have h2 := natDegree_le_maxDeg3 v 2
  have p0 : pF a b v 0 = asF0 (C a) (C b) (v 0) (v 1) (v 2) := rfl
  have p1 : pF a b v 1 = asF1 (C a) (C b) (v 0) (v 1) (v 2) := rfl
  have p2 : pF a b v 2 = asF2 (v 0) (v 1) (v 2) := rfl
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j
    · change (pF a b v 0).natDegree ≤ _
      rw [p0, asF0_C]; exact natDegree_quad_le _ _ _ _ _ _ h0 h1 h2
    · change (pF a b v 1).natDegree ≤ _
      rw [p1, asF1_C]; exact natDegree_quad_le _ _ _ _ _ _ h0 h1 h2
    · change (pF a b v 2).natDegree ≤ _
      rw [p2, asF2_C]; exact natDegree_quad_le _ _ _ _ _ _ h0 h1 h2
  · rcases Nat.eq_zero_or_pos (maxDeg3 v) with hH | hH
    · rw [hH]; exact Nat.zero_le _
    · -- the top coefficients of the three entries
      have c0 : (pF a b v 0).coeff (2 * maxDeg3 v)
          = asF0 a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) := by
        rw [p0, asF0_C]; exact coeff_quad _ _ _ _ _ _ h0 h1 h2
      have c1 : (pF a b v 1).coeff (2 * maxDeg3 v)
          = asF1 a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) := by
        rw [p1, asF1_C]; exact coeff_quad _ _ _ _ _ _ h0 h1 h2
      have c2 : (pF a b v 2).coeff (2 * maxDeg3 v)
          = asF2 ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) := by
        rw [p2, asF2_C]; exact coeff_quad _ _ _ _ _ _ h0 h1 h2
      by_contra hlt
      have hall : ∀ j, (pF a b v j).coeff (2 * maxDeg3 v) = 0 := by
        intro j
        by_contra hne
        exact hlt ((le_natDegree_of_ne_zero hne).trans (natDegree_le_maxDeg3 _ j))
      have z0 : asF0 a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) = 0 := by
        rw [← c0]; exact hall 0
      have z1 : asF1 a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) = 0 := by
        rw [← c1]; exact hall 1
      have z2 : asF2 ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)) = 0 := by
        rw [← c2]; exact hall 2
      have kill : ∀ i, (v i).coeff (maxDeg3 v) = 0 := by
        intro i
        have hz : asDisc a b * (v i).coeff (maxDeg3 v) ^ 4 = 0 := by
          fin_cases i
          · change asDisc a b * (v 0).coeff (maxDeg3 v) ^ 4 = 0
            rw [← cert_s a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)),
              z0, z1, z2]; ring
          · change asDisc a b * (v 1).coeff (maxDeg3 v) ^ 4 = 0
            rw [← cert_t a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)),
              z0, z1, z2]; ring
          · change asDisc a b * (v 2).coeff (maxDeg3 v) ^ 4 = 0
            rw [← cert_u a b ((v 0).coeff (maxDeg3 v)) ((v 1).coeff (maxDeg3 v)) ((v 2).coeff (maxDeg3 v)),
              z0, z1, z2]; ring
        rcases mul_eq_zero.mp hz with h | h
        · exact absurd h hΔ
        · exact (pow_eq_zero_iff (by norm_num)).mp h
      obtain ⟨i, hi⟩ := exists_natDegree_eq_maxDeg3 v
      have hvi : v i ≠ 0 := by
        intro h
        rw [h, natDegree_zero] at hi
        omega
      have := kill i
      rw [← hi, coeff_natDegree] at this
      exact leadingCoeff_ne_zero.mpr hvi this

end Poly

/-! ### C. The twist over `k(x)` and the degree of its points -/

section Curve

variable {k : Type*} [Field k]

/-- The twist of `y² = x³ + a x + b` by `f`: the curve `Y² = X³ + a f² X + b f³` over `k(x)`. -/
noncomputable def twist (a b : k) (f : k[X]) : WeierstrassCurve.Affine (RatFunc k) :=
  ⟨0, 0, 0, algebraMap k[X] (RatFunc k) (C a) * algebraMap k[X] (RatFunc k) f ^ 2,
    algebraMap k[X] (RatFunc k) (C b) * algebraMap k[X] (RatFunc k) f ^ 3⟩

variable (a b : k) (f : k[X])

/-- `(num : denom)` of `u = X / f`; `(1 : 0)` at the point at infinity. -/
noncomputable def uRep : (twist a b f).Point → Fin 2 → k[X]
  | .zero => ![1, 0]
  | .some x _ _ =>
    ![(x / algebraMap k[X] (RatFunc k) f).num, (x / algebraMap k[X] (RatFunc k) f).denom]

/-- The degree of a point: the degree of the rational function `u = X / f`. -/
noncomputable def uDeg (P : (twist a b f).Point) : ℕ := hDeg (uRep a b f P)

theorem isCoprime_uRep (P : (twist a b f).Point) : IsCoprime (uRep a b f P 0) (uRep a b f P 1) := by
  cases P with
  | zero =>
    change IsCoprime (1 : k[X]) 0
    exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom _

theorem uDeg_zero : uDeg a b f 0 = 0 := by
  change hDeg (![1, 0] : Fin 2 → k[X]) = 0
  simp [hDeg]

/-- The pair `(X : 1)` of Mathlib is `(f · n : d)` up to a nonzero factor. -/
theorem xRep_eq (hf : f ≠ 0) (P : (twist a b f).Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧
      P.xRep 0 = c * (algebraMap k[X] (RatFunc k) f * algebraMap k[X] (RatFunc k) (uRep a b f P 0)) ∧
      P.xRep 1 = c * algebraMap k[X] (RatFunc k) (uRep a b f P 1) := by
  have hf' : algebraMap k[X] (RatFunc k) f ≠ 0 := RatFunc.algebraMap_ne_zero hf
  cases P with
  | zero =>
    refine ⟨(algebraMap k[X] (RatFunc k) f)⁻¹, inv_ne_zero hf', ?_, ?_⟩
    · change (1 : RatFunc k) = _
      simp [uRep, hf']
    · change (0 : RatFunc k) = _
      simp [uRep]
  | some x y h =>
    have hd : algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have e := RatFunc.num_div_denom (x / algebraMap k[X] (RatFunc k) f)
    refine ⟨(algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom)⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · change x = _
      have hx : x = algebraMap k[X] (RatFunc k) f
          * (algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).num
            / algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom) := by
        rw [e]; field_simp
      calc x = algebraMap k[X] (RatFunc k) f
          * (algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).num
            / algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom) := hx
        _ = _ := by
          change _ = (algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom)⁻¹
            * (algebraMap k[X] (RatFunc k) f
              * algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).num)
          field_simp
    · change (1 : RatFunc k) = _
      change (1 : RatFunc k) = (algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom)⁻¹
        * algebraMap k[X] (RatFunc k) (x / algebraMap k[X] (RatFunc k) f).denom
      field_simp

/-- Mathlib's symmetric square of two points, in the coordinate `u`. -/
theorem sym2x_eq_scaled (hf : f ≠ 0) (P Q : (twist a b f).Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧
      P.sym2x Q 0 = c * (algebraMap k[X] (RatFunc k) f ^ 2
        * algebraMap k[X] (RatFunc k) (sym2 (uRep a b f P) (uRep a b f Q) 0)) ∧
      P.sym2x Q 1 = c * (algebraMap k[X] (RatFunc k) f
        * algebraMap k[X] (RatFunc k) (sym2 (uRep a b f P) (uRep a b f Q) 1)) ∧
      P.sym2x Q 2 = c * algebraMap k[X] (RatFunc k) (sym2 (uRep a b f P) (uRep a b f Q) 2) := by
  obtain ⟨cP, hcP, eP0, eP1⟩ := xRep_eq a b f hf P
  obtain ⟨cQ, hcQ, eQ0, eQ1⟩ := xRep_eq a b f hf Q
  have hs := WeierstrassCurve.Affine.Point.sym2x_eq (P := P) (Q := Q)
  have s0 : P.sym2x Q 0 = P.xRep 0 * Q.xRep 0 := congrFun hs 0
  have s1 : P.sym2x Q 1 = P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0 := congrFun hs 1
  have s2 : P.sym2x Q 2 = P.xRep 1 * Q.xRep 1 := congrFun hs 2
  have t0 : sym2 (uRep a b f P) (uRep a b f Q) 0 = uRep a b f P 0 * uRep a b f Q 0 := rfl
  have t1 : sym2 (uRep a b f P) (uRep a b f Q) 1
      = uRep a b f P 0 * uRep a b f Q 1 + uRep a b f P 1 * uRep a b f Q 0 := rfl
  have t2 : sym2 (uRep a b f P) (uRep a b f Q) 2 = uRep a b f P 1 * uRep a b f Q 1 := rfl
  refine ⟨cP * cQ, mul_ne_zero hcP hcQ, ?_, ?_, ?_⟩
  · rw [s0, t0, eP0, eQ0, map_mul]; ring
  · rw [s1, t1, eP0, eQ0, eP1, eQ1, map_add, map_mul, map_mul]; ring
  · rw [s2, t2, eP1, eQ1, map_mul]; ring

/-- Mathlib's add-and-subtract map of the twist, written with the three quadrics. -/
theorem eval_addSubMap_twist (x : Fin 3 → RatFunc k) :
    MvPolynomial.eval x (WeierstrassCurve.addSubMap (twist a b f) 0)
        = asF0 (algebraMap k[X] (RatFunc k) (C a) * algebraMap k[X] (RatFunc k) f ^ 2)
            (algebraMap k[X] (RatFunc k) (C b) * algebraMap k[X] (RatFunc k) f ^ 3) (x 0) (x 1) (x 2) ∧
      MvPolynomial.eval x (WeierstrassCurve.addSubMap (twist a b f) 1)
        = asF1 (algebraMap k[X] (RatFunc k) (C a) * algebraMap k[X] (RatFunc k) f ^ 2)
            (algebraMap k[X] (RatFunc k) (C b) * algebraMap k[X] (RatFunc k) f ^ 3) (x 0) (x 1) (x 2) ∧
      MvPolynomial.eval x (WeierstrassCurve.addSubMap (twist a b f) 2) = asF2 (x 0) (x 1) (x 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [WeierstrassCurve.addSubMap, twist, asF0, quad, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  · simp [WeierstrassCurve.addSubMap, twist, asF1, quad, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  · simp [WeierstrassCurve.addSubMap, asF2, quad]
    ring

theorem map_asF0 (s t u : k[X]) :
    asF0 (algebraMap k[X] (RatFunc k) (C a)) (algebraMap k[X] (RatFunc k) (C b))
        (algebraMap k[X] (RatFunc k) s) (algebraMap k[X] (RatFunc k) t) (algebraMap k[X] (RatFunc k) u)
      = algebraMap k[X] (RatFunc k) (asF0 (C a) (C b) s t u) := by
  simp only [asF0, quad, map_add, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]

theorem map_asF1 (s t u : k[X]) :
    asF1 (algebraMap k[X] (RatFunc k) (C a)) (algebraMap k[X] (RatFunc k) (C b))
        (algebraMap k[X] (RatFunc k) s) (algebraMap k[X] (RatFunc k) t) (algebraMap k[X] (RatFunc k) u)
      = algebraMap k[X] (RatFunc k) (asF1 (C a) (C b) s t u) := by
  simp only [asF1, quad, map_add, map_mul, map_pow, map_zero, map_ofNat]

theorem map_asF2 (s t u : k[X]) :
    asF2 (algebraMap k[X] (RatFunc k) s) (algebraMap k[X] (RatFunc k) t) (algebraMap k[X] (RatFunc k) u)
      = algebraMap k[X] (RatFunc k) (asF2 s t u) := by
  simp only [asF2, quad, map_add, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]

/-- **Q.** The degree of the points of the twist satisfies the parallelogram law, exactly. -/
theorem parallelogram [DecidableEq (RatFunc k)] (hΔ : asDisc a b ≠ 0) (hf : f ≠ 0)
    (P Q : (twist a b f).Point) :
    uDeg a b f (P + Q) + uDeg a b f (P - Q) = 2 * uDeg a b f P + 2 * uDeg a b f Q := by
  have hf' : algebraMap k[X] (RatFunc k) f ≠ 0 := RatFunc.algebraMap_ne_zero hf
  have hσp : IsPrim3 (sym2 (uRep a b f P) (uRep a b f Q)) :=
    isPrim3_sym2 (isCoprime_uRep a b f P) (isCoprime_uRep a b f Q)
  have hσ'p : IsPrim3 (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q))) :=
    isPrim3_sym2 (isCoprime_uRep a b f (P + Q)) (isCoprime_uRep a b f (P - Q))
  have hdegσ : maxDeg3 (sym2 (uRep a b f P) (uRep a b f Q)) = uDeg a b f P + uDeg a b f Q :=
    maxDeg3_sym2 (isCoprime_uRep a b f P) (isCoprime_uRep a b f Q)
  have hdegσ' : maxDeg3 (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q)))
      = uDeg a b f (P + Q) + uDeg a b f (P - Q) :=
    maxDeg3_sym2 (isCoprime_uRep a b f (P + Q)) (isCoprime_uRep a b f (P - Q))
  obtain ⟨t, ht0, ht⟩ := WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  obtain ⟨c, hc0, hc_0, hc_1, hc_2⟩ := sym2x_eq_scaled a b f hf P Q
  obtain ⟨c', hc'0, hc'_0, hc'_1, hc'_2⟩ := sym2x_eq_scaled a b f hf (P + Q) (P - Q)
  obtain ⟨ev0, ev1, ev2⟩ := eval_addSubMap_twist a b f (P.sym2x Q)
  have hj0 : t * (P + Q).sym2x (P - Q) 0
      = MvPolynomial.eval (P.sym2x Q) (WeierstrassCurve.addSubMap (twist a b f) 0) := congrFun ht 0
  have hj1 : t * (P + Q).sym2x (P - Q) 1
      = MvPolynomial.eval (P.sym2x Q) (WeierstrassCurve.addSubMap (twist a b f) 1) := congrFun ht 1
  have hj2 : t * (P + Q).sym2x (P - Q) 2
      = MvPolynomial.eval (P.sym2x Q) (WeierstrassCurve.addSubMap (twist a b f) 2) := congrFun ht 2
  rw [ev0, hc_0, hc_1, hc_2, asF0_scale, map_asF0, hc'_0] at hj0
  rw [ev1, hc_0, hc_1, hc_2, asF1_scale, map_asF1, hc'_1] at hj1
  rw [ev2, hc_0, hc_1, hc_2, asF2_scale, map_asF2, hc'_2] at hj2
  have htc : t * c' ≠ 0 := mul_ne_zero ht0 hc'0
  have hprop : ∀ j, algebraMap k[X] (RatFunc k) (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q)) j)
      = c ^ 2 * algebraMap k[X] (RatFunc k) f ^ 2 / (t * c')
        * algebraMap k[X] (RatFunc k) (pF a b (sym2 (uRep a b f P) (uRep a b f Q)) j) := by
    intro j
    rw [div_mul_eq_mul_div, eq_div_iff htc]
    fin_cases j
    · apply mul_left_cancel₀ (pow_ne_zero 2 hf')
      change algebraMap k[X] (RatFunc k) f ^ 2
          * (algebraMap k[X] (RatFunc k) (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q)) 0) * (t * c'))
        = algebraMap k[X] (RatFunc k) f ^ 2 * (c ^ 2 * algebraMap k[X] (RatFunc k) f ^ 2
        * algebraMap k[X] (RatFunc k) (asF0 (C a) (C b) (sym2 (uRep a b f P) (uRep a b f Q) 0)
          (sym2 (uRep a b f P) (uRep a b f Q) 1) (sym2 (uRep a b f P) (uRep a b f Q) 2)))
      linear_combination hj0
    · apply mul_left_cancel₀ hf'
      change algebraMap k[X] (RatFunc k) f
          * (algebraMap k[X] (RatFunc k) (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q)) 1) * (t * c'))
        = algebraMap k[X] (RatFunc k) f * (c ^ 2 * algebraMap k[X] (RatFunc k) f ^ 2
        * algebraMap k[X] (RatFunc k) (asF1 (C a) (C b) (sym2 (uRep a b f P) (uRep a b f Q) 0)
          (sym2 (uRep a b f P) (uRep a b f Q) 1) (sym2 (uRep a b f P) (uRep a b f Q) 2)))
      linear_combination hj1
    · change algebraMap k[X] (RatFunc k) (sym2 (uRep a b f (P + Q)) (uRep a b f (P - Q)) 2) * (t * c')
        = c ^ 2 * algebraMap k[X] (RatFunc k) f ^ 2
        * algebraMap k[X] (RatFunc k) (asF2 (sym2 (uRep a b f P) (uRep a b f Q) 0)
          (sym2 (uRep a b f P) (uRep a b f Q) 1) (sym2 (uRep a b f P) (uRep a b f Q) 2))
      linear_combination hj2
  have hμ : c ^ 2 * algebraMap k[X] (RatFunc k) f ^ 2 / (t * c') ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 hf')) htc
  have hmax := maxDeg3_eq_of_proportional (isPrim3_pF hΔ hσp) hσ'p _ hμ hprop
  rw [← hdegσ', hmax, maxDeg3_pF hΔ, hdegσ]
  ring

end Curve

/-! ### D. A function with the parallelogram law is a quadratic form -/

section Quadratic

variable {G : Type*} [AddCommGroup G]

/-- **Q'.** The value on `x + n • y`, for a function with the parallelogram law. -/
theorem quadratic_combo (q : G → ℤ) (hpar : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y : G) (n : ℤ) :
    q (x + n • y) = q x + n * (q (x + y) - q x - q y) + n ^ 2 * q y := by
  have hq0 : q 0 = 0 := by
    have := hpar 0 0
    simp only [add_zero, sub_zero] at this
    linarith
  have hneg : ∀ z, q (-z) = q z := by
    intro z
    have := hpar 0 z
    simp only [zero_add, zero_sub, hq0] at this
    linarith
  -- natural multiples, for every `y`
  have hnat : ∀ (y : G) (m : ℕ),
      q (x + (m : ℤ) • y) = q x + m * (q (x + y) - q x - q y) + (m : ℤ) ^ 2 * q y
        ∧ q (x + ((m : ℤ) + 1) • y)
          = q x + ((m : ℤ) + 1) * (q (x + y) - q x - q y) + ((m : ℤ) + 1) ^ 2 * q y := by
    intro y m
    induction m with
    | zero =>
      constructor
      · simp
      · simp only [Nat.cast_zero, zero_add, one_smul]; ring
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨by push_cast; exact ih1, ?_⟩
      have hstep := hpar (x + ((m : ℤ) + 1) • y) y
      have e1 : x + ((m : ℤ) + 1) • y + y = x + (((m + 1 : ℕ) : ℤ) + 1) • y := by
        push_cast; rw [add_smul ((m : ℤ) + 1) 1 y, one_smul, add_assoc]
      have e2 : x + ((m : ℤ) + 1) • y - y = x + (m : ℤ) • y := by
        rw [add_smul, one_smul]; abel
      rw [e1, e2, ih0, ih1] at hstep
      push_cast at hstep ⊢
      linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (hnat y m).1
  · have h1 := (hnat (-y) m).1
    have e : x + (m : ℤ) • (-y) = x + (-(m : ℤ)) • y := by rw [smul_neg, neg_smul]
    have hxy : q (x + -y) = 2 * q x + 2 * q y - q (x + y) := by
      have := hpar x y
      rw [sub_eq_add_neg] at this
      linarith
    rw [e, hneg y, hxy] at h1
    rw [h1]; ring

end Quadratic

end Aperanton.TwistDegree

#print axioms Aperanton.TwistDegree.cert_s
#print axioms Aperanton.TwistDegree.isPrim3_sym2
#print axioms Aperanton.TwistDegree.maxDeg3_sym2
#print axioms Aperanton.TwistDegree.isPrim3_pF
#print axioms Aperanton.TwistDegree.maxDeg3_pF
#print axioms Aperanton.TwistDegree.parallelogram
#print axioms Aperanton.TwistDegree.quadratic_combo
