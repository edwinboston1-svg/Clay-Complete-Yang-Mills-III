/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D

/-!
# Traces around the plaquettes of an even torus against the integrals at its sites

Namespace `Aperanton.TracesAroundPlaquettesAndTheirSites4D`.

## What it binds

A compact group `G`, a four-dimensional torus whose four sides are even, and ONE FINITE-DIMENSIONAL
UNITARY REPRESENTATION `R p` FOR EACH PLAQUETTE `p`, with the trace `(R p).char`. The parity of a
site is the sum of its coordinates mod two. Every link has one even and one odd end. A field `u` on
the links is read as one group element for each half link at the even sites, or at the odd ones.

A plaquette has four corners, two at even and two at odd sites. At a corner with the two half links
`l, l'` stands `(u l)⁻¹ * u l'`: `corner₁ k p u` and `corner₂ k p u` are the two corners of `p` at
the sites `p.1`, `p.1 + a + b` for `k = 0` and at the other two sites for `k = 1`.
`siteTraces hN R k u` is the product over the plaquettes of the two traces at the corners of the
parity `k`, and `siteIntegral hN R k` is its Haar integral: `k = 0` for the even sites, `k = 1` for
the odd sites. Two half links of different sites never meet in it.

## What it proves

1. `prod_char_four`, `sum_entries_conj`: a product of traces of products of four elements is a sum
   over indices of a product of two factors, one with the first and the third elements, one with the
   second and the fourth; and the sum over the indices of the squares of such a factor is again a
   product of traces.
2. `norm_integral_four_sq_le`: for four families of continuous functions `a, c` on a compact space
   `Y` and `b, e` on a compact space `Z`,
   `‖∬ ∏ p, tr R p (a b c e)‖ ^ 2` is at most the double integral over `Y × Y` of
   `∏ p, tr R p (a a'⁻¹) * tr R p (c c'⁻¹)` times the same with `b, e` over `Z × Z`.
3. `norm_integral_prod_char_sq_le`: FOR EVERY FAMILY OF REPRESENTATIONS ON THE PLAQUETTES OF AN EVEN
   TORUS the square of `‖∫ ∏ p, tr R p (U p)‖` is at most `siteIntegral 0 * siteIntegral 1`, and
   both are real and not negative (`siteIntegral_im`, `siteIntegral_re_nonneg`).
4. `norm_sum_integral_prod_char_sq_le`: the same for a sum over any finite set of families of labels
   with coefficients that are not negative. The set may be a class of surfaces, such as those with a
   given parity of windings or of a given degree.
5. `sq_integral_prod_spinChar_le`, `sq_sum_integral_prod_spinChar_le`: the same for the characters
   of every spin of SU(2), as real numbers.

## The proof

A Haar link is `h * h'⁻¹` with two independent Haar elements, one for each end (`integral_glue`).
Around a plaquette the trace is then a trace of four corner elements, which are even, odd, even, odd
in turn (`char_glue`). For fixed indices the integrand is a function of the even half links times a
function of the odd ones, and the inequality of Cauchy and Schwarz for the sum over the indices
separates them. The sum of the squares of the even factor is an integral over two copies of the even
half links, and `u * u'⁻¹` makes one copy of it (`char_corner₁`).

## The use

Together with the halving of the sides of a box down to the torus `2 ^ 4`, item 5 bounds each class
sum of the expansion of Wilson's weight in the characters of every spin by integrals over the eight
half links at single sites.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open scoped Matrix ComplexConjugate
open Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D

namespace Aperanton.TracesAroundPlaquettesAndTheirSites4D

noncomputable section

/-! ## Part 1. Traces of products of four elements -/

section Traces

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A trace does not change under conjugation. -/
lemma char_conj {n : ℕ} (S : ContUnitaryRep G n) (h g : G) :
    S.char (h * g * h⁻¹) = S.char g := by
  unfold ContUnitaryRep.char
  rw [S.ρ_mul, S.ρ_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← S.ρ_mul, inv_mul_cancel,
    S.ρ_one, Matrix.one_mul]

/-- The trace of a product of four elements as a sum over four indices. -/
lemma char_four {n : ℕ} (S : ContUnitaryRep G n) (a b c e : G) :
    S.char (a * b * c * e) = ∑ i : (Fin n × Fin n) × (Fin n × Fin n),
      (S.ρ a i.1.1 i.1.2 * S.ρ c i.2.1 i.2.2) * (S.ρ b i.1.2 i.2.1 * S.ρ e i.2.2 i.1.1) := by
  have h : S.ρ (a * b * c * e) = S.ρ a * (S.ρ b * (S.ρ c * S.ρ e)) := by
    rw [S.ρ_mul, S.ρ_mul, S.ρ_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  unfold ContUnitaryRep.char Matrix.trace Matrix.diag
  rw [h]
  simp only [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The sum over the entries of a matrix times the conjugate entries of another one. -/
lemma sum_entry_conj {n : ℕ} (S : ContUnitaryRep G n) (a a' : G) :
    ∑ i : Fin n × Fin n, S.ρ a i.1 i.2 * conj (S.ρ a' i.1 i.2) = S.char (a * a'⁻¹) := by
  unfold ContUnitaryRep.char Matrix.trace Matrix.diag
  rw [S.ρ_mul, S.ρ_inv]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    starRingEnd_apply]

variable {P : Type*} [Fintype P] [DecidableEq P] {d : P → ℕ}

/-- Two pairs of indices for each `p`. -/
abbrev Idx (d : P → ℕ) : Type _ := ∀ p, (Fin (d p) × Fin (d p)) × (Fin (d p) × Fin (d p))

/-- The product over `p` of an entry of `a p` at the first pair of indices and an entry of `b p` at
the second. -/
def entries (R : ∀ p, ContUnitaryRep G (d p)) (a b : P → G) (i : Idx d) : ℂ :=
  ∏ p, ((R p).ρ (a p) (i p).1.1 (i p).1.2 * (R p).ρ (b p) (i p).2.1 (i p).2.2)

/-- The four indices of each `p` moved by one place around the plaquette. -/
def rot (d : P → ℕ) : Idx d ≃ Idx d := Equiv.piCongrRight fun _ ↦
  { toFun := fun i ↦ ((i.1.2, i.2.1), (i.2.2, i.1.1))
    invFun := fun i ↦ ((i.2.2, i.1.1), (i.1.2, i.2.1))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

variable (R : ∀ p, ContUnitaryRep G (d p))

/-- **A product of traces of four elements, split into the first and third and the second and
fourth elements.** -/
lemma prod_char_four (a b c e : P → G) :
    ∏ p, (R p).char (a p * b p * c p * e p) =
      ∑ i : Idx d, entries R a c i * entries R b e (rot d i) := by
  simp_rw [char_four]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold entries
  rw [← Finset.prod_mul_distrib]
  rfl

/-- **The sum over the indices of a factor times the conjugate of another copy.** -/
lemma sum_entries_conj (a b a' b' : P → G) :
    ∑ i : Idx d, entries R a b i * conj (entries R a' b' i) =
      ∏ p, ((R p).char (a p * (a' p)⁻¹) * (R p).char (b p * (b' p)⁻¹)) := by
  have h : ∀ p, (R p).char (a p * (a' p)⁻¹) * (R p).char (b p * (b' p)⁻¹) =
      ∑ k : (Fin (d p) × Fin (d p)) × (Fin (d p) × Fin (d p)),
        ((R p).ρ (a p) k.1.1 k.1.2 * (R p).ρ (b p) k.2.1 k.2.2) *
          conj ((R p).ρ (a' p) k.1.1 k.1.2 * (R p).ρ (b' p) k.2.1 k.2.2) := by
    intro p
    rw [← sum_entry_conj, ← sum_entry_conj, Finset.sum_mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [map_mul]
    ring
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold entries
  rw [map_prod, ← Finset.prod_mul_distrib]

end Traces

/-! ## Part 2. Cauchy and Schwarz between two families of corners -/

/-- A continuous function on a compact space is integrable for a finite measure. -/
lemma integrable_of_cont {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] {ν : Measure Y} [IsFiniteMeasure ν] {F : Y → E}
    (hF : Continuous F) : Integrable F ν :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

section Integrals

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Type*} [Fintype P] [DecidableEq P] {d : P → ℕ} (R : ∀ p, ContUnitaryRep G (d p))
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]

omit [DecidableEq P] in
lemma continuous_entries {a c : P → Y → G} (ha : ∀ p, Continuous (a p))
    (hc : ∀ p, Continuous (c p)) (i : Idx d) :
    Continuous fun y ↦ entries R (fun p ↦ a p y) (fun p ↦ c p y) i := by
  unfold entries
  exact continuous_finsetProd _ fun p _ ↦
    (((R p).ρ_cont _ _).comp (ha p)).mul (((R p).ρ_cont _ _).comp (hc p))

/-- The two traces of two copies, multiplied over `p`. -/
def twoCopies (a c : P → Y → G) (q : Y × Y) : ℂ :=
  ∏ p, ((R p).char (a p q.1 * (a p q.2)⁻¹) * (R p).char (c p q.1 * (c p q.2)⁻¹))

/-- **The sum of the squares of the integrals of the entries is an integral over two copies.** -/
theorem sum_sq_integral_entries {a c : P → Y → G} (ha : ∀ p, Continuous (a p))
    (hc : ∀ p, Continuous (c p)) :
    ((∑ i : Idx d, ‖∫ y, entries R (fun p ↦ a p y) (fun p ↦ c p y) i ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ q : Y × Y, twoCopies R a c q ∂(μ.prod μ) := by
  have hone : ∀ i : Idx d,
      ((‖∫ y, entries R (fun p ↦ a p y) (fun p ↦ c p y) i ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ q : Y × Y, entries R (fun p ↦ a p q.1) (fun p ↦ c p q.1) i *
        conj (entries R (fun p ↦ a p q.2) (fun p ↦ c p q.2) i) ∂(μ.prod μ) := by
    intro i
    rw [integral_prod_mul (fun y ↦ entries R (fun p ↦ a p y) (fun p ↦ c p y) i)
      (fun y ↦ conj (entries R (fun p ↦ a p y) (fun p ↦ c p y) i)), integral_conj,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  simp_rw [hone]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    exact sum_entries_conj R (fun p ↦ a p q.1) (fun p ↦ c p q.1) (fun p ↦ a p q.2)
      (fun p ↦ c p q.2)
  · intro i _
    exact integrable_of_cont (((continuous_entries R ha hc i).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((continuous_entries R ha hc i).comp continuous_snd)))

omit [DecidableEq P] in
/-- **The integral of a product of traces of four elements.** The first and the third are functions
on `Y`, the second and the fourth functions on `Z`. -/
theorem norm_integral_four_sq_le {a c : P → Y → G} {b e : P → Z → G}
    (ha : ∀ p, Continuous (a p)) (hc : ∀ p, Continuous (c p)) (hb : ∀ p, Continuous (b p))
    (he : ∀ p, Continuous (e p)) :
    ‖∫ q : Y × Z, ∏ p, (R p).char (a p q.1 * b p q.2 * c p q.1 * e p q.2) ∂(μ.prod ν)‖ ^ 2 ≤
      (∫ q : Y × Y, twoCopies R a c q ∂(μ.prod μ)).re *
        (∫ q : Z × Z, twoCopies R b e q ∂(ν.prod ν)).re := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Idx d → ℂ,
      ∀ i, A i = ∫ y, entries R (fun p ↦ a p y) (fun p ↦ c p y) i ∂μ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Idx d → ℂ,
      ∀ i, B i = ∫ z, entries R (fun p ↦ b p z) (fun p ↦ e p z) i ∂ν := ⟨_, fun _ ↦ rfl⟩
  have hsA := sum_sq_integral_entries R μ ha hc
  have hsB := sum_sq_integral_entries R ν hb he
  simp_rw [← hA] at hsA
  simp_rw [← hB] at hsB
  have hint : ∫ q : Y × Z, ∏ p, (R p).char (a p q.1 * b p q.2 * c p q.1 * e p q.2) ∂(μ.prod ν) =
      ∑ i, A i * B (rot d i) := by
    have h1 : ∀ q : Y × Z, ∏ p, (R p).char (a p q.1 * b p q.2 * c p q.1 * e p q.2) =
        ∑ i : Idx d, entries R (fun p ↦ a p q.1) (fun p ↦ c p q.1) i *
          entries R (fun p ↦ b p q.2) (fun p ↦ e p q.2) (rot d i) := fun q ↦
      prod_char_four R (fun p ↦ a p q.1) (fun p ↦ b p q.2) (fun p ↦ c p q.1) (fun p ↦ e p q.2)
    simp_rw [h1]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA, hB]
      exact integral_prod_mul (fun y ↦ entries R (fun p ↦ a p y) (fun p ↦ c p y) i)
        (fun z ↦ entries R (fun p ↦ b p z) (fun p ↦ e p z) (rot d i))
    · intro i _
      exact integrable_of_cont (((continuous_entries R ha hc i).comp continuous_fst).mul
        ((continuous_entries R hb he (rot d i)).comp continuous_snd))
  have hcs : ‖∑ i, A i * B (rot d i)‖ ≤ ∑ i, ‖A i‖ * ‖B (rot d i)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
  rw [hint, ← hsA, ← hsB, Complex.ofReal_re, Complex.ofReal_re]
  calc ‖∑ i, A i * B (rot d i)‖ ^ 2 ≤ (∑ i, ‖A i‖ * ‖B (rot d i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ ≤ (∑ i, ‖A i‖ ^ 2) * ∑ i, ‖B (rot d i)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ‖A i‖ ^ 2) * ∑ i, ‖B i‖ ^ 2 := by
        rw [Equiv.sum_comp (rot d) fun i ↦ ‖B i‖ ^ 2]

end Integrals

/-! ## Part 3. The parity of a site, and the corners of a plaquette -/

section Corners

variable {N : Fin 4 → ℕ}

/-- The parity of a site of a torus with even sides: the sum of its coordinates mod two. -/
def parity (hN : ∀ μ, 2 ∣ N μ) (x : Site4D N) : ZMod 2 :=
  ∑ μ, ZMod.castHom (hN μ) (ZMod 2) (x μ)

/-- A step along an axis changes the parity. -/
lemma parity_shift (hN : ∀ μ, 2 ∣ N μ) (x : Site4D N) (μ : Fin 4) :
    parity hN (shiftSite4D x μ) = parity hN x + 1 := by
  have h : ∀ ν, ZMod.castHom (hN ν) (ZMod 2) (shiftSite4D x μ ν) =
      ZMod.castHom (hN ν) (ZMod 2) (x ν) + if ν = μ then 1 else 0 := by
    intro ν
    unfold shiftSite4D
    by_cases hν : ν = μ
    · subst hν
      rw [Function.update_self, map_add, map_one, ite_eq_left rfl]
    · rw [Function.update_of_ne hν, ite_eq_right hν, add_zero]
  unfold parity
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ μ)]

/-- The two classes mod two. -/
lemma two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  revert k
  decide

/-- The first link of a plaquette. -/
def edge₁ (p : Plaquette4D N) : Link4D N := (p.1, p.2.1.1)

/-- The second link of a plaquette. -/
def edge₂ (p : Plaquette4D N) : Link4D N := (shiftSite4D p.1 p.2.1.1, p.2.1.2)

/-- The third link of a plaquette. -/
def edge₃ (p : Plaquette4D N) : Link4D N := (shiftSite4D p.1 p.2.1.2, p.2.1.1)

/-- The fourth link of a plaquette. -/
def edge₄ (p : Plaquette4D N) : Link4D N := (p.1, p.2.1.2)

variable {G : Type*} [Group G]

lemma holonomy_edges (U : Link4D N → G) (p : Plaquette4D N) : plaquetteHolonomy4D U p =
    U (edge₁ p) * U (edge₂ p) * (U (edge₃ p))⁻¹ * (U (edge₄ p))⁻¹ := rfl

/-- The first corner of the class `k`: at `p.1` for `k = 0`, at `p.1 + a` for `k = 1`. -/
def corner₁ (k : ZMod 2) (p : Plaquette4D N) (u : Link4D N → G) : G :=
  if k = 0 then (u (edge₄ p))⁻¹ * u (edge₁ p) else (u (edge₁ p))⁻¹ * u (edge₂ p)

/-- The second corner of the class `k`: at `p.1 + a + b` for `k = 0`, at `p.1 + b` for `k = 1`. -/
def corner₂ (k : ZMod 2) (p : Plaquette4D N) (u : Link4D N → G) : G :=
  if k = 0 then (u (edge₂ p))⁻¹ * u (edge₃ p) else (u (edge₃ p))⁻¹ * u (edge₄ p)

lemma corner₁_zero (p : Plaquette4D N) (u : Link4D N → G) :
    corner₁ 0 p u = (u (edge₄ p))⁻¹ * u (edge₁ p) := ite_eq_left rfl

lemma corner₁_one (p : Plaquette4D N) (u : Link4D N → G) :
    corner₁ 1 p u = (u (edge₁ p))⁻¹ * u (edge₂ p) := ite_eq_right (by decide)

lemma corner₂_zero (p : Plaquette4D N) (u : Link4D N → G) :
    corner₂ 0 p u = (u (edge₂ p))⁻¹ * u (edge₃ p) := ite_eq_left rfl

lemma corner₂_one (p : Plaquette4D N) (u : Link4D N → G) :
    corner₂ 1 p u = (u (edge₃ p))⁻¹ * u (edge₄ p) := ite_eq_right (by decide)

/-- A link from its half `u` at the even end and its half `v` at the odd end. -/
def glue (hN : ∀ μ, 2 ∣ N μ) (u v : Link4D N → G) : Link4D N → G := fun e ↦
  if parity hN e.1 = 0 then u e * (v e)⁻¹ else v e * (u e)⁻¹

lemma glue_even (hN : ∀ μ, 2 ∣ N μ) (u v : Link4D N → G) {e : Link4D N}
    (he : parity hN e.1 = 0) : glue hN u v e = u e * (v e)⁻¹ := ite_eq_left he

lemma glue_odd (hN : ∀ μ, 2 ∣ N μ) (u v : Link4D N → G) {e : Link4D N}
    (he : parity hN e.1 = 1) : glue hN u v e = v e * (u e)⁻¹ :=
  ite_eq_right (by rw [he]; decide)

/-- The odd corner between the two even corners of a plaquette. -/
def oddFirst (hN : ∀ μ, 2 ∣ N μ) (p : Plaquette4D N) (v : Link4D N → G) : G :=
  if parity hN p.1 = 0 then corner₁ 1 p v else corner₂ 0 p v

/-- The odd corner after the second even corner of a plaquette. -/
def oddSecond (hN : ∀ μ, 2 ∣ N μ) (p : Plaquette4D N) (v : Link4D N → G) : G :=
  if parity hN p.1 = 0 then corner₂ 1 p v else corner₁ 0 p v

variable [TopologicalSpace G]

/-- **The trace around a plaquette as a trace of its four corners**, which are even, odd, even, odd
in turn. -/
lemma char_glue (hN : ∀ μ, 2 ∣ N μ) {n : ℕ} (S : ContUnitaryRep G n) (u v : Link4D N → G)
    (p : Plaquette4D N) :
    S.char (plaquetteHolonomy4D (glue hN u v) p) =
      S.char (corner₁ (parity hN p.1) p u * oddFirst hN p v * corner₂ (parity hN p.1) p u *
        oddSecond hN p v) := by
  have h₂ : parity hN (edge₂ p).1 = parity hN p.1 + 1 := parity_shift hN p.1 p.2.1.1
  have h₃ : parity hN (edge₃ p).1 = parity hN p.1 + 1 := parity_shift hN p.1 p.2.1.2
  rcases two_cases (parity hN p.1) with h | h
  · have k₁ : oddFirst hN p v = corner₁ 1 p v := ite_eq_left h
    have k₂ : oddSecond hN p v = corner₂ 1 p v := ite_eq_left h
    rw [h, zero_add] at h₂ h₃
    rw [k₁, k₂, h, corner₁_zero, corner₁_one, corner₂_zero, corner₂_one, holonomy_edges,
      glue_even hN u v (e := edge₁ p) h, glue_odd hN u v (e := edge₂ p) h₂,
      glue_odd hN u v (e := edge₃ p) h₃, glue_even hN u v (e := edge₄ p) h]
    refine (char_conj S (u (edge₄ p))⁻¹ _).symm.trans ?_
    congr 1
    group
  · have h' : parity hN p.1 ≠ 0 := by rw [h]; decide
    have k₁ : oddFirst hN p v = corner₂ 0 p v := ite_eq_right h'
    have k₂ : oddSecond hN p v = corner₁ 0 p v := ite_eq_right h'
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, h2] at h₂ h₃
    rw [k₁, k₂, h, corner₁_zero, corner₁_one, corner₂_zero, corner₂_one, holonomy_edges,
      glue_odd hN u v (e := edge₁ p) h, glue_even hN u v (e := edge₂ p) h₂,
      glue_even hN u v (e := edge₃ p) h₃, glue_odd hN u v (e := edge₄ p) h]
    refine (char_conj S (v (edge₁ p))⁻¹ _).symm.trans ?_
    congr 1
    group

/-- Two copies of a corner make a corner of the quotient of the two fields. -/
lemma char_corner₁ {n : ℕ} (S : ContUnitaryRep G n) (k : ZMod 2) (p : Plaquette4D N)
    (u u' : Link4D N → G) : S.char (corner₁ k p u * (corner₁ k p u')⁻¹) =
      S.char (corner₁ k p fun e ↦ u e * (u' e)⁻¹) := by
  rcases two_cases k with rfl | rfl
  · rw [corner₁_zero, corner₁_zero, corner₁_zero]
    refine Eq.trans ?_ (char_conj S (u' (edge₄ p))⁻¹ _)
    congr 1
    group
  · rw [corner₁_one, corner₁_one, corner₁_one]
    refine Eq.trans ?_ (char_conj S (u' (edge₁ p))⁻¹ _)
    congr 1
    group

/-- Two copies of a corner make a corner of the quotient of the two fields. -/
lemma char_corner₂ {n : ℕ} (S : ContUnitaryRep G n) (k : ZMod 2) (p : Plaquette4D N)
    (u u' : Link4D N → G) : S.char (corner₂ k p u * (corner₂ k p u')⁻¹) =
      S.char (corner₂ k p fun e ↦ u e * (u' e)⁻¹) := by
  rcases two_cases k with rfl | rfl
  · rw [corner₂_zero, corner₂_zero, corner₂_zero]
    refine Eq.trans ?_ (char_conj S (u' (edge₂ p))⁻¹ _)
    congr 1
    group
  · rw [corner₂_one, corner₂_one, corner₂_one]
    refine Eq.trans ?_ (char_conj S (u' (edge₃ p))⁻¹ _)
    congr 1
    group

variable [IsTopologicalGroup G]

lemma continuous_quotient (e f : Link4D N) :
    Continuous fun u : Link4D N → G ↦ (u e)⁻¹ * u f :=
  (continuous_apply e).inv.mul (continuous_apply f)

lemma continuous_corner₁ (k : ZMod 2) (p : Plaquette4D N) :
    Continuous (corner₁ k p : (Link4D N → G) → G) := by
  rcases two_cases k with rfl | rfl
  · rw [show (corner₁ 0 p : (Link4D N → G) → G) = fun u ↦ (u (edge₄ p))⁻¹ * u (edge₁ p) from
      funext fun u ↦ corner₁_zero p u]
    exact continuous_quotient (edge₄ p) (edge₁ p)
  · rw [show (corner₁ 1 p : (Link4D N → G) → G) = fun u ↦ (u (edge₁ p))⁻¹ * u (edge₂ p) from
      funext fun u ↦ corner₁_one p u]
    exact continuous_quotient (edge₁ p) (edge₂ p)

lemma continuous_corner₂ (k : ZMod 2) (p : Plaquette4D N) :
    Continuous (corner₂ k p : (Link4D N → G) → G) := by
  rcases two_cases k with rfl | rfl
  · rw [show (corner₂ 0 p : (Link4D N → G) → G) = fun u ↦ (u (edge₂ p))⁻¹ * u (edge₃ p) from
      funext fun u ↦ corner₂_zero p u]
    exact continuous_quotient (edge₂ p) (edge₃ p)
  · rw [show (corner₂ 1 p : (Link4D N → G) → G) = fun u ↦ (u (edge₃ p))⁻¹ * u (edge₄ p) from
      funext fun u ↦ corner₂_one p u]
    exact continuous_quotient (edge₃ p) (edge₄ p)

lemma continuous_oddFirst (hN : ∀ μ, 2 ∣ N μ) (p : Plaquette4D N) :
    Continuous (oddFirst hN p : (Link4D N → G) → G) := by
  by_cases h : parity hN p.1 = 0
  · have k₁ : (oddFirst hN p : (Link4D N → G) → G) = corner₁ 1 p := funext fun v ↦ ite_eq_left h
    rw [k₁]
    exact continuous_corner₁ 1 p
  · have k₁ : (oddFirst hN p : (Link4D N → G) → G) = corner₂ 0 p := funext fun v ↦ ite_eq_right h
    rw [k₁]
    exact continuous_corner₂ 0 p

lemma continuous_oddSecond (hN : ∀ μ, 2 ∣ N μ) (p : Plaquette4D N) :
    Continuous (oddSecond hN p : (Link4D N → G) → G) := by
  by_cases h : parity hN p.1 = 0
  · have k₁ : (oddSecond hN p : (Link4D N → G) → G) = corner₂ 1 p := funext fun v ↦ ite_eq_left h
    rw [k₁]
    exact continuous_corner₂ 1 p
  · have k₁ : (oddSecond hN p : (Link4D N → G) → G) = corner₁ 0 p := funext fun v ↦ ite_eq_right h
    rw [k₁]
    exact continuous_corner₁ 0 p

end Corners

/-! ## Part 4. The bound by the even and the odd sites -/

section Sites

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- If for every first field a map of the second field keeps the Haar measure of the links, the
double integral is a single one. -/
lemma integral_pair {T : (Link4D N → G) → (Link4D N → G) → Link4D N → G}
    (hT : Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦ T q.1 q.2)
    (hm : ∀ u, MeasurePreserving (T u) (linkHaar4D G N) (linkHaar4D G N))
    {F : (Link4D N → G) → ℂ} (hF : Continuous F) :
    ∫ q : (Link4D N → G) × (Link4D N → G), F (T q.1 q.2)
      ∂((linkHaar4D G N).prod (linkHaar4D G N)) = ∫ U, F U ∂(linkHaar4D G N) := by
  have hc : Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦ F (T q.1 q.2) := hF.comp hT
  rw [integral_prod _ (integrable_of_cont hc)]
  have h : ∀ u, ∫ v, F (T u v) ∂(linkHaar4D G N) = ∫ U, F U ∂(linkHaar4D G N) := by
    intro u
    have h1 := integral_map (μ := linkHaar4D G N) (φ := T u) (hm u).measurable.aemeasurable
      (f := F) hF.aestronglyMeasurable
    rw [(hm u).map_eq] at h1
    exact h1.symm
  change ∫ u, ∫ v, F (T u v) ∂(linkHaar4D G N) ∂(linkHaar4D G N) = _
  simp_rw [h]
  rw [integral_const, probReal_univ, one_smul]

/-- `v ↦ u * v⁻¹` keeps the Haar measure of the links. -/
lemma measurePreserving_quotient (u : Link4D N → G) :
    MeasurePreserving (fun (v : Link4D N → G) (e : Link4D N) ↦ u e * (v e)⁻¹)
      (linkHaar4D G N) (linkHaar4D G N) := by
  have hf : ∀ e : Link4D N,
      MeasurePreserving (fun g : G ↦ u e * g⁻¹) (probHaar G) (probHaar G) := fun e ↦
    (measurePreserving_mul_left (probHaar G) (u e)).comp
      (Measure.measurePreserving_inv (probHaar G))
  exact measurePreserving_pi (fun _ : Link4D N ↦ probHaar G) (fun _ : Link4D N ↦ probHaar G) hf

/-- For a given half `u` of the links the other half makes a Haar link field. -/
lemma measurePreserving_glue (hN : ∀ μ, 2 ∣ N μ) (u : Link4D N → G) :
    MeasurePreserving (glue hN u) (linkHaar4D G N) (linkHaar4D G N) := by
  have hf : ∀ e : Link4D N, MeasurePreserving
      (fun g : G ↦ if parity hN e.1 = 0 then u e * g⁻¹ else g * (u e)⁻¹)
      (probHaar G) (probHaar G) := by
    intro e
    by_cases h : parity hN e.1 = 0
    · simp only [h, ↓reduceIte]
      exact (measurePreserving_mul_left (probHaar G) (u e)).comp
        (Measure.measurePreserving_inv (probHaar G))
    · simp only [h, ↓reduceIte]
      exact measurePreserving_mul_right (probHaar G) (u e)⁻¹
  exact measurePreserving_pi (fun _ : Link4D N ↦ probHaar G) (fun _ : Link4D N ↦ probHaar G) hf

lemma continuous_glue (hN : ∀ μ, 2 ∣ N μ) :
    Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦ glue hN q.1 q.2 := by
  refine continuous_pi fun e ↦ ?_
  have h₁ : Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦ q.1 e :=
    (continuous_apply e).comp continuous_fst
  have h₂ : Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦ q.2 e :=
    (continuous_apply e).comp continuous_snd
  by_cases h : parity hN e.1 = 0
  · have k : (fun q : (Link4D N → G) × (Link4D N → G) ↦ glue hN q.1 q.2 e) =
        fun q ↦ q.1 e * (q.2 e)⁻¹ := funext fun q ↦ ite_eq_left h
    rw [k]
    exact h₁.mul h₂.inv
  · have k : (fun q : (Link4D N → G) × (Link4D N → G) ↦ glue hN q.1 q.2 e) =
        fun q ↦ q.2 e * (q.1 e)⁻¹ := funext fun q ↦ ite_eq_right h
    rw [k]
    exact h₂.mul h₁.inv

lemma continuous_quotient_pair :
    Continuous fun q : (Link4D N → G) × (Link4D N → G) ↦
      fun e : Link4D N ↦ q.1 e * (q.2 e)⁻¹ :=
  continuous_pi fun e ↦ ((continuous_apply e).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd).inv

variable {d : Plaquette4D N → ℕ}

/-- The product over the plaquettes of the two traces at the corners of the class `k`: the even
sites for `k = 0`, the odd sites for `k = 1`. -/
def siteTraces (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2)
    (u : Link4D N → G) : ℂ :=
  ∏ p, ((R p).char (corner₁ (parity hN p.1 + k) p u) *
    (R p).char (corner₂ (parity hN p.1 + k) p u))

/-- The Haar integral of `siteTraces`. -/
def siteIntegral (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2) : ℂ :=
  ∫ u, siteTraces hN R k u ∂(linkHaar4D G N)

lemma continuous_siteTraces (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2) :
    Continuous (siteTraces hN R k) := by
  rw [show siteTraces hN R k = fun u ↦ ∏ p, ((R p).char (corner₁ (parity hN p.1 + k) p u) *
    (R p).char (corner₂ (parity hN p.1 + k) p u)) from rfl]
  exact continuous_finsetProd _ fun p _ ↦
    ((R p).continuous_char.comp (continuous_corner₁ _ p)).mul
      ((R p).continuous_char.comp (continuous_corner₂ _ p))

/-- Two copies of the half links at the sites of one class make one copy. -/
lemma integral_twoCopies_corners (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p))
    (k : ZMod 2) :
    ∫ q, twoCopies R (fun p ↦ corner₁ (parity hN p.1 + k) p)
        (fun p ↦ corner₂ (parity hN p.1 + k) p) q
      ∂((linkHaar4D G N).prod (linkHaar4D G N)) = siteIntegral hN R k := by
  unfold siteIntegral
  rw [← integral_pair (T := fun u u' e ↦ u e * (u' e)⁻¹) continuous_quotient_pair
    measurePreserving_quotient (continuous_siteTraces hN R k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  change twoCopies R _ _ q = siteTraces hN R k _
  unfold twoCopies siteTraces
  exact Finset.prod_congr rfl fun p _ ↦ congrArg₂ (· * ·)
    (char_corner₁ (R p) _ p q.1 q.2) (char_corner₂ (R p) _ p q.1 q.2)

/-- The integral at the sites of one class is real and not negative: it is a sum of squares. -/
lemma siteIntegral_eq_ofReal (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2) :
    ∃ r : ℝ, 0 ≤ r ∧ siteIntegral hN R k = (r : ℂ) := by
  refine ⟨∑ i : Idx d, ‖∫ u, entries R (fun p ↦ corner₁ (parity hN p.1 + k) p u)
    (fun p ↦ corner₂ (parity hN p.1 + k) p u) i ∂(linkHaar4D G N)‖ ^ 2,
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _, ?_⟩
  rw [← integral_twoCopies_corners hN R k]
  exact (sum_sq_integral_entries R (linkHaar4D G N)
    (a := fun p ↦ corner₁ (parity hN p.1 + k) p) (c := fun p ↦ corner₂ (parity hN p.1 + k) p)
    (fun p ↦ continuous_corner₁ (parity hN p.1 + k) p)
    (fun p ↦ continuous_corner₂ (parity hN p.1 + k) p)).symm

theorem siteIntegral_im (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) (k : ZMod 2) :
    (siteIntegral hN R k).im = 0 := by
  obtain ⟨r, _, hr⟩ := siteIntegral_eq_ofReal hN R k
  rw [hr, Complex.ofReal_im]

theorem siteIntegral_re_nonneg (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p))
    (k : ZMod 2) : 0 ≤ (siteIntegral hN R k).re := by
  obtain ⟨r, h0, hr⟩ := siteIntegral_eq_ofReal hN R k
  rw [hr, Complex.ofReal_re]
  exact h0

/-- **The integral of a product of traces around the plaquettes of an even torus is bounded by the
integrals at its even and at its odd sites.** -/
theorem norm_integral_prod_char_sq_le (hN : ∀ μ, 2 ∣ N μ) (R : ∀ p, ContUnitaryRep G (d p)) :
    ‖∫ U, ∏ p, (R p).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖ ^ 2 ≤
      (siteIntegral hN R 0).re * (siteIntegral hN R 1).re := by
  have hF : Continuous fun U : Link4D N → G ↦ ∏ p, (R p).char (plaquetteHolonomy4D U p) :=
    continuous_finsetProd _ fun p _ ↦
      (R p).continuous_char.comp (continuous_plaquetteHolonomy4D G p)
  rw [← integral_pair (T := glue hN) (continuous_glue hN) (measurePreserving_glue hN) hF]
  simp_rw [char_glue hN]
  have h := norm_integral_four_sq_le R (linkHaar4D G N) (linkHaar4D G N)
    (a := fun p ↦ corner₁ (parity hN p.1) p) (c := fun p ↦ corner₂ (parity hN p.1) p)
    (b := fun p ↦ oddFirst hN p) (e := fun p ↦ oddSecond hN p)
    (fun p ↦ continuous_corner₁ _ p) (fun p ↦ continuous_corner₂ _ p)
    (fun p ↦ continuous_oddFirst hN p) (fun p ↦ continuous_oddSecond hN p)
  have he : ∫ q, twoCopies R (fun p ↦ corner₁ (parity hN p.1) p)
      (fun p ↦ corner₂ (parity hN p.1) p) q ∂((linkHaar4D G N).prod (linkHaar4D G N)) =
      siteIntegral hN R 0 := by
    rw [← integral_twoCopies_corners hN R 0]
    simp_rw [add_zero]
  have ho : ∫ q, twoCopies R (fun p ↦ oddFirst hN p) (fun p ↦ oddSecond hN p) q
      ∂((linkHaar4D G N).prod (linkHaar4D G N)) = siteIntegral hN R 1 := by
    rw [← integral_twoCopies_corners hN R 1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    unfold twoCopies
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    beta_reduce
    rcases two_cases (parity hN p.1) with h | h
    · have k₁ : ∀ v : Link4D N → G, oddFirst hN p v = corner₁ 1 p v := fun v ↦ ite_eq_left h
      have k₂ : ∀ v : Link4D N → G, oddSecond hN p v = corner₂ 1 p v := fun v ↦ ite_eq_left h
      rw [k₁, k₁, k₂, k₂, h, zero_add]
    · have h' : parity hN p.1 ≠ 0 := by rw [h]; decide
      have k₁ : ∀ v : Link4D N → G, oddFirst hN p v = corner₂ 0 p v := fun v ↦ ite_eq_right h'
      have k₂ : ∀ v : Link4D N → G, oddSecond hN p v = corner₁ 0 p v := fun v ↦ ite_eq_right h'
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [k₁, k₁, k₂, k₂, h, h2]
      exact mul_comm _ _
  rw [he, ho] at h
  exact h

/-- **The same for a sum over a finite set of families of labels** with coefficients that are not
negative. -/
theorem norm_sum_integral_prod_char_sq_le (hN : ∀ μ, 2 ∣ N μ) {M : Type*} {D : M → ℕ}
    (S : ∀ m, ContUnitaryRep G (D m)) (C : Finset (Plaquette4D N → M))
    {c : (Plaquette4D N → M) → ℝ} (hc : ∀ m ∈ C, 0 ≤ c m) :
    ‖∑ m ∈ C, (c m : ℂ) *
        ∫ U, ∏ p, (S (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖ ^ 2 ≤
      (∑ m ∈ C, c m * (siteIntegral hN (fun p ↦ S (m p)) 0).re) *
        ∑ m ∈ C, c m * (siteIntegral hN (fun p ↦ S (m p)) 1).re := by
  have h1 : ‖∑ m ∈ C, (c m : ℂ) *
        ∫ U, ∏ p, (S (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖ ≤
      ∑ m ∈ C, c m *
        ‖∫ U, ∏ p, (S (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc m hm)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul C
    (fun m hm ↦ mul_nonneg (hc m hm) (siteIntegral_re_nonneg hN _ 0))
    (fun m hm ↦ mul_nonneg (hc m hm) (siteIntegral_re_nonneg hN _ 1)) fun m hm ↦ ?_
  have h2 := norm_integral_prod_char_sq_le hN fun p ↦ S (m p)
  calc (c m * ‖∫ U, ∏ p, (S (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖) ^ 2
      = c m ^ 2 *
        ‖∫ U, ∏ p, (S (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)‖ ^ 2 :=
        mul_pow _ _ _
    _ ≤ c m ^ 2 * ((siteIntegral hN (fun p ↦ S (m p)) 0).re *
        (siteIntegral hN (fun p ↦ S (m p)) 1).re) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = c m * (siteIntegral hN (fun p ↦ S (m p)) 0).re *
        (c m * (siteIntegral hN (fun p ↦ S (m p)) 1).re) := by ring

end Sites

/-! ## Part 5. The characters of every spin of SU(2) -/

section Spins

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The integral at the sites of the class `k` of the characters of the spins `m p / 2`. -/
def spinSiteIntegral (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) (k : ZMod 2) : ℝ :=
  ∫ u : Link4D N → SU2Group, ∏ p, (spinChar (m p) (corner₁ (parity hN p.1 + k) p u) *
    spinChar (m p) (corner₂ (parity hN p.1 + k) p u)) ∂(linkHaar4D SU2Group N)

lemma siteIntegral_spinRep (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) (k : ZMod 2) :
    siteIntegral hN (fun p ↦ spinRep (m p)) k = (spinSiteIntegral hN m k : ℂ) := by
  unfold siteIntegral spinSiteIntegral siteTraces
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change ∏ p, _ = ((∏ p, _ : ℝ) : ℂ)
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [spinRep_char, spinRep_char, Complex.ofReal_mul]

lemma integral_prod_spinRep (m : Plaquette4D N → ℕ) :
    ∫ U, ∏ p, (spinRep (m p)).char (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) =
      ((∫ U, ∏ p, spinChar (m p) (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change ∏ p, _ = ((∏ p, _ : ℝ) : ℂ)
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ spinRep_char (m p) _

theorem spinSiteIntegral_nonneg (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) (k : ZMod 2) :
    0 ≤ spinSiteIntegral hN m k := by
  have h := siteIntegral_re_nonneg hN (fun p ↦ spinRep (m p)) k
  rw [siteIntegral_spinRep, Complex.ofReal_re] at h
  exact h

/-- **The characters of every spin of SU(2) on the plaquettes of an even torus**: the square of the
integral of their product is at most the integral at the even sites times the one at the odd
sites. -/
theorem sq_integral_prod_spinChar_le (hN : ∀ μ, 2 ∣ N μ) (m : Plaquette4D N → ℕ) :
    (∫ U, ∏ p, spinChar (m p) (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N)) ^ 2 ≤
      spinSiteIntegral hN m 0 * spinSiteIntegral hN m 1 := by
  have h := norm_integral_prod_char_sq_le hN fun p ↦ spinRep (m p)
  rw [integral_prod_spinRep, siteIntegral_spinRep, siteIntegral_spinRep, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

/-- **A sum over a finite set of assignments of spins** with coefficients that are not negative. -/
theorem sq_sum_integral_prod_spinChar_le (hN : ∀ μ, 2 ∣ N μ) (C : Finset (Plaquette4D N → ℕ))
    {c : (Plaquette4D N → ℕ) → ℝ} (hc : ∀ m ∈ C, 0 ≤ c m) :
    (∑ m ∈ C, c m *
        ∫ U, ∏ p, spinChar (m p) (plaquetteHolonomy4D U p) ∂(linkHaar4D SU2Group N)) ^ 2 ≤
      (∑ m ∈ C, c m * spinSiteIntegral hN m 0) * ∑ m ∈ C, c m * spinSiteIntegral hN m 1 := by
  have h := norm_sum_integral_prod_char_sq_le hN spinRep C hc
  simp_rw [integral_prod_spinRep, siteIntegral_spinRep, Complex.ofReal_re, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum] at h
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

end Spins

end

end Aperanton.TracesAroundPlaquettesAndTheirSites4D
