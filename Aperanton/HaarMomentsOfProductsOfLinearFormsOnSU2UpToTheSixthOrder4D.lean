/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MomentsOfTheCharacterOfSU2AreBallotNumbersAndTheLevelsOfATilt4D

/-!
# The Haar moments of products of linear forms on SU(2) up to the sixth order

Namespace `Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D`.

An element `τ` of SU(2) has the first row `(τ₀₀, τ₀₁)`, a point of the unit sphere of `ℂ²`.
For a pair `p = (c, e)` of complex numbers, `lin p τ = 2 Re (τ₀₀ c + τ₀₁ e)` is a real linear
form of that point; for `X` in SU(2) the character of `τ X` is `lin (col X) τ`, with
`col X` the first column of `X`. With `nrm p = |c|² + |e|²` and
`gr p q = Re (c c'* + e e'*)`:

* `integral_lin_pow`: THE MOMENTS OF ONE FORM. The Haar integral of `lin p ^ (2 m)` is
  `nrm p ^ m` times the ballot number `ballot (2 m) 0` of root 1999: a pair is a real multiple
  of the first column of an element of SU(2), and the Haar measure does not see a translation.
* `integral_lin_two`, `integral_lin_four`, `integral_lin_six`: THE MOMENTS OF PRODUCTS. The
  Haar integral of a product of two, four, six forms is `1`, `2/3`, `1/3` times the sum, over
  the pairings of the forms (1, 3, 15 of them), of the products of `gr` over the pairs.
* `integral_lin_one`, `integral_lin_three`, `integral_lin_five`: the integral of a product of
  an odd number of forms is zero.
* `charPlaq_mul_eq_lin`, `nrm_col`, `gr_col`: FOR CHARACTERS. The character of `τ X` is the
  form of the first column of `X`, a first column has the norm one, and `gr` of two first
  columns is `χ (Y⁻¹ X) / 2`. Hence `integral_charPlaq_mul_two`, `integral_charPlaq_mul_four`,
  `integral_charPlaq_mul_six`: the Haar integral over `τ` of the product of the characters of
  `τ X_k` for two, four, six elements `X_k` of SU(2); for two it is `χ (X₁⁻¹ X₀) / 2`.

The proof of the orders four and six is the polarization of the moments of one form: for real
numbers `n! y₁ ⋯ y_n` is the alternating sum over the non-empty subsets of the `n`-th powers of
the sums of the members, and the sum of the forms of a subset is the form of the sum of its
pairs. The lists of the subsets are written out (`polList4`, `polList6`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SU2HotWitness (charPlaq_eq)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The linear forms of the first row -/

/-- The real linear form of the first row of an element of SU(2) at a pair of complex
numbers. -/
def lin (p : ℂ × ℂ) (τ : SU2Group) : ℝ := 2 * (τ.1.1 0 0 * p.1 + τ.1.1 0 1 * p.2).re

/-- The square of the norm of a pair. -/
def nrm (p : ℂ × ℂ) : ℝ := Complex.normSq p.1 + Complex.normSq p.2

/-- The real inner product of two pairs. -/
def gr (p q : ℂ × ℂ) : ℝ := (p.1 * (starRingEnd ℂ) q.1 + p.2 * (starRingEnd ℂ) q.2).re

/-- The first column of an element of SU(2). -/
def col (X : SU2Group) : ℂ × ℂ := (X.1.1 0 0, X.1.1 1 0)

theorem lin_add (p q : ℂ × ℂ) (τ : SU2Group) : lin (p + q) τ = lin p τ + lin q τ := by
  unfold lin
  have e : τ.1.1 0 0 * (p + q).1 + τ.1.1 0 1 * (p + q).2 =
      (τ.1.1 0 0 * p.1 + τ.1.1 0 1 * p.2) + (τ.1.1 0 0 * q.1 + τ.1.1 0 1 * q.2) := by
    rw [Prod.fst_add, Prod.snd_add]
    ring
  rw [e, Complex.add_re]
  ring

theorem lin_zero (τ : SU2Group) : lin 0 τ = 0 := by
  unfold lin
  simp

theorem lin_real_mul (r : ℝ) (p : ℂ × ℂ) (τ : SU2Group) :
    lin ((r : ℂ) * p.1, (r : ℂ) * p.2) τ = r * lin p τ := by
  unfold lin
  have e : τ.1.1 0 0 * ((r : ℂ) * p.1) + τ.1.1 0 1 * ((r : ℂ) * p.2) =
      (r : ℂ) * (τ.1.1 0 0 * p.1 + τ.1.1 0 1 * p.2) := by ring
  rw [e, Complex.re_ofReal_mul]
  ring

theorem continuous_lin (p : ℂ × ℂ) : Continuous (lin p) := by
  have h0 : Continuous fun τ : SU2Group ↦ τ.1.1 0 0 := su2FundRep.ρ_cont 0 0
  have h1 : Continuous fun τ : SU2Group ↦ τ.1.1 0 1 := su2FundRep.ρ_cont 0 1
  exact continuous_const.mul
    (Complex.continuous_re.comp ((h0.mul continuous_const).add (h1.mul continuous_const)))

theorem nrm_nonneg (p : ℂ × ℂ) : 0 ≤ nrm p :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem nrm_add (p q : ℂ × ℂ) : nrm (p + q) = nrm p + nrm q + 2 * gr p q := by
  unfold nrm gr
  rw [Prod.fst_add, Prod.snd_add, Complex.normSq_add, Complex.normSq_add, Complex.add_re]
  ring

theorem gr_add_left (p q r : ℂ × ℂ) : gr (p + q) r = gr p r + gr q r := by
  unfold gr
  rw [Prod.fst_add, Prod.snd_add, ← Complex.add_re]
  congr 1
  ring

theorem gr_comm (p q : ℂ × ℂ) : gr p q = gr q p := by
  unfold gr
  have e : q.1 * (starRingEnd ℂ) p.1 + q.2 * (starRingEnd ℂ) p.2 =
      (starRingEnd ℂ) (p.1 * (starRingEnd ℂ) q.1 + p.2 * (starRingEnd ℂ) q.2) := by
    simp only [map_add, map_mul, Complex.conj_conj]
    ring
  rw [e, Complex.conj_re]

theorem charPlaq_mul_eq_lin (τ X : SU2Group) : χ (τ * X) = lin (col X) τ := by
  rw [charPlaq_eq]
  unfold lin col
  have h : ((τ * X).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      τ.1.1 0 0 * X.1.1 0 0 + τ.1.1 0 1 * X.1.1 1 0 := by
    change ((τ.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * X.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]

theorem nrm_col (X : SU2Group) : nrm (col X) = 1 :=
  su2_col0_normSq_sum X

theorem gr_col (X Y : SU2Group) : gr (col X) (col Y) = χ (Y⁻¹ * X) / 2 := by
  rw [charPlaq_eq]
  unfold gr col
  have h : ((Y⁻¹ * X).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (starRingEnd ℂ) (Y.1.1 0 0) * X.1.1 0 0 + (starRingEnd ℂ) (Y.1.1 1 0) * X.1.1 1 0 := by
    change ((star (Y.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) * X.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
    rfl
  rw [h]
  have e : (starRingEnd ℂ) (Y.1.1 0 0) * X.1.1 0 0 + (starRingEnd ℂ) (Y.1.1 1 0) * X.1.1 1 0 =
      X.1.1 0 0 * (starRingEnd ℂ) (Y.1.1 0 0) + X.1.1 1 0 * (starRingEnd ℂ) (Y.1.1 1 0) := by
    ring
  rw [e]
  ring

/-! ## Section 2. The moments of one form -/

theorem ballot_two : ballot (2 * 1) 0 = 1 := by decide

theorem ballot_four : ballot (2 * 2) 0 = 2 := by decide

theorem ballot_six : ballot (2 * 3) 0 = 5 := by decide

theorem integral_charPlaq_pow (n : ℕ) : ∫ τ, χ τ ^ n ∂μH = (ballot n 0 : ℝ) := by
  have h := integral_charPlaq_pow_mul_spinChar n 0
  simp only [spinChar_zero, mul_one] at h
  exact h

theorem integral_charPlaq_mul_right_pow (U : SU2Group) (n : ℕ) :
    ∫ τ, χ (τ * U) ^ n ∂μH = (ballot n 0 : ℝ) := by
  have hmap := probHaar_mul_right (G := SU2Group) U
  have h1 : ∫ τ, χ (τ * U) ^ n ∂μH =
      ∫ τ, χ τ ^ n ∂(Measure.map (fun g : SU2Group ↦ g * U) μH) := by
    rw [integral_map (measurable_mul_const U).aemeasurable]
    exact ((continuous_charPlaq SU2Group su2FundRep).pow n).aestronglyMeasurable
  rw [h1, hmap, integral_charPlaq_pow]

/-- **The moments of one form.** The Haar integral of `lin p ^ (2 m)` is `nrm p ^ m` times
the ballot number `ballot (2 m) 0`. -/
theorem integral_lin_pow (p : ℂ × ℂ) (m : ℕ) :
    ∫ τ, lin p τ ^ (2 * m) ∂μH = nrm p ^ m * (ballot (2 * m) 0 : ℝ) := by
  rcases (nrm_nonneg p).eq_or_lt with h0 | hpos
  · have hc : p.1 = 0 := by
      have h1 : Complex.normSq p.1 = 0 := by
        have := Complex.normSq_nonneg p.1
        have := Complex.normSq_nonneg p.2
        unfold nrm at h0
        linarith
      exact Complex.normSq_eq_zero.mp h1
    have he : p.2 = 0 := by
      have h1 : Complex.normSq p.2 = 0 := by
        have := Complex.normSq_nonneg p.1
        have := Complex.normSq_nonneg p.2
        unfold nrm at h0
        linarith
      exact Complex.normSq_eq_zero.mp h1
    have hp : p = 0 := Prod.ext hc he
    rw [← h0, hp]
    simp only [lin_zero]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [ballot_zero_zero]
    · have h2 : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
      have h3 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      simp [h2, h3]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (nrm p) := ⟨_, rfl⟩
    have hrpos : 0 < r := by
      rw [hr]
      exact Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = nrm p := by
      rw [hr]
      exact Real.sq_sqrt hpos.le
    have hU : Complex.normSq (((r⁻¹ : ℝ) : ℂ) * p.1) + Complex.normSq (((r⁻¹ : ℝ) : ℂ) * p.2) =
        1 := by
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add]
      have h4 : Complex.normSq p.1 + Complex.normSq p.2 = r ^ 2 := hr2.symm
      rw [h4]
      field_simp
    have hlin : ∀ τ : SU2Group, lin p τ =
        r * χ (τ * su2OfPair (((r⁻¹ : ℝ) : ℂ) * p.1) (((r⁻¹ : ℝ) : ℂ) * p.2) hU) := by
      intro τ
      rw [charPlaq_mul_eq_lin]
      have hcol : col (su2OfPair (((r⁻¹ : ℝ) : ℂ) * p.1) (((r⁻¹ : ℝ) : ℂ) * p.2) hU) =
          (((r⁻¹ : ℝ) : ℂ) * p.1, ((r⁻¹ : ℝ) : ℂ) * p.2) := rfl
      rw [hcol, lin_real_mul, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
    simp_rw [hlin, mul_pow]
    rw [integral_const_mul, integral_charPlaq_mul_right_pow, pow_mul, hr2]

/-! ## Section 3. The polarization -/

theorem continuous_polSum (L : List (ℝ × (ℂ × ℂ))) (n : ℕ) :
    Continuous fun τ : SU2Group ↦ (L.map fun x ↦ x.1 * lin x.2 τ ^ n).sum := by
  induction L with
  | nil => exact continuous_const
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul ((continuous_lin x.2).pow n)).add ih

private lemma cInt {f : SU2Group → ℝ} (hf : Continuous f) : Integrable f μH :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Haar integral of a signed sum of even powers of forms. -/
theorem integral_polSum (L : List (ℝ × (ℂ × ℂ))) (m : ℕ) :
    ∫ τ, (L.map fun x ↦ x.1 * lin x.2 τ ^ (2 * m)).sum ∂μH =
      (L.map fun x ↦ x.1 * (nrm x.2 ^ m * (ballot (2 * m) 0 : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have c1 : Continuous fun τ : SU2Group ↦ x.1 * lin x.2 τ ^ (2 * m) :=
      continuous_const.mul ((continuous_lin x.2).pow _)
    rw [integral_add (cInt c1) (cInt (continuous_polSum L _)), integral_const_mul,
      integral_lin_pow, ih]

/-- **The Haar moment of the order two.** -/
theorem integral_lin_two (p0 p1 : ℂ × ℂ) : ∫ τ, lin p0 τ * lin p1 τ ∂μH = gr p0 p1 := by
  have h1 := integral_polSum [(1, p0 + p1), (-1, p0), (-1, p1)] 1
  have e1 : (fun τ : SU2Group ↦ ([((1 : ℝ), p0 + p1), (-1, p0), (-1, p1)].map
      fun x ↦ x.1 * lin x.2 τ ^ (2 * 1)).sum) = fun τ ↦ 2 * (lin p0 τ * lin p1 τ) := by
    funext τ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lin_add]
    ring
  rw [e1, integral_const_mul, ballot_two] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nrm_add] at h1
  norm_num at h1
  linarith

/-- The polarization list of the order four: for every non-empty set of the four pairs, its sign and
the sum of its members. -/
def polList4 (p0 p1 p2 p3 : ℂ × ℂ) : List (ℝ × (ℂ × ℂ)) :=
  [(-1, p0), (-1, p1), (1, p0 + p1), (-1, p2), (1, p0 + p2), (1, p1 + p2), (-1, p0 + p1 + p2),
  (-1, p3), (1, p0 + p3), (1, p1 + p3), (-1, p0 + p1 + p3), (1, p2 + p3), (-1, p0 + p2 + p3),
  (-1, p1 + p2 + p3), (1, p0 + p1 + p2 + p3)]

theorem polList4_pointwise (p0 p1 p2 p3 : ℂ × ℂ) (τ : SU2Group) :
    ((polList4 p0 p1 p2 p3).map fun x ↦ x.1 * lin x.2 τ ^ 4).sum =
      24 * (lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ) := by
  simp only [polList4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lin_add]
  ring

theorem polList4_norms (p0 p1 p2 p3 : ℂ × ℂ) :
    ((polList4 p0 p1 p2 p3).map fun x ↦ x.1 * (nrm x.2 ^ 2 * 2)).sum =
      24 * (2 / 3) *
        (gr p0 p1 * gr p2 p3 + gr p0 p2 * gr p1 p3 + gr p0 p3 * gr p1 p2) := by
  simp only [polList4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nrm_add,
    gr_add_left]
  ring

/-- **The Haar moment of the order four.** -/
theorem integral_lin_four (p0 p1 p2 p3 : ℂ × ℂ) :
    ∫ τ, lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ ∂μH =
      2 / 3 *
        (gr p0 p1 * gr p2 p3 + gr p0 p2 * gr p1 p3 + gr p0 p3 * gr p1 p2) := by
  have h1 := integral_polSum (polList4 p0 p1 p2 p3) 2
  have e1 : (fun τ : SU2Group ↦ ((polList4 p0 p1 p2 p3).map
      fun x ↦ x.1 * lin x.2 τ ^ (2 * 2)).sum) =
      fun τ ↦ 24 * (lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ) := by
    funext τ
    exact polList4_pointwise p0 p1 p2 p3 τ
  have e2 : ((polList4 p0 p1 p2 p3).map
      fun x ↦ x.1 * (nrm x.2 ^ 2 * (ballot (2 * 2) 0 : ℝ))).sum =
      ((polList4 p0 p1 p2 p3).map fun x ↦ x.1 * (nrm x.2 ^ 2 * 2)).sum := by
    rw [ballot_four]
    norm_num
  rw [e1, e2, polList4_norms, integral_const_mul] at h1
  linarith

/-- The polarization list of the order six: for every non-empty set of the six pairs, its sign and
the sum of its members. -/
def polList6 (p0 p1 p2 p3 p4 p5 : ℂ × ℂ) : List (ℝ × (ℂ × ℂ)) :=
  [(-1, p0), (-1, p1), (1, p0 + p1), (-1, p2), (1, p0 + p2), (1, p1 + p2), (-1, p0 + p1 + p2),
  (-1, p3), (1, p0 + p3), (1, p1 + p3), (-1, p0 + p1 + p3), (1, p2 + p3), (-1, p0 + p2 + p3),
  (-1, p1 + p2 + p3), (1, p0 + p1 + p2 + p3), (-1, p4), (1, p0 + p4), (1, p1 + p4),
  (-1, p0 + p1 + p4), (1, p2 + p4), (-1, p0 + p2 + p4), (-1, p1 + p2 + p4), (1, p0 + p1 + p2 + p4),
  (1, p3 + p4), (-1, p0 + p3 + p4), (-1, p1 + p3 + p4), (1, p0 + p1 + p3 + p4), (-1, p2 + p3 + p4),
  (1, p0 + p2 + p3 + p4), (1, p1 + p2 + p3 + p4), (-1, p0 + p1 + p2 + p3 + p4), (-1, p5),
  (1, p0 + p5), (1, p1 + p5), (-1, p0 + p1 + p5), (1, p2 + p5), (-1, p0 + p2 + p5),
  (-1, p1 + p2 + p5), (1, p0 + p1 + p2 + p5), (1, p3 + p5), (-1, p0 + p3 + p5), (-1, p1 + p3 + p5),
  (1, p0 + p1 + p3 + p5), (-1, p2 + p3 + p5), (1, p0 + p2 + p3 + p5), (1, p1 + p2 + p3 + p5),
  (-1, p0 + p1 + p2 + p3 + p5), (1, p4 + p5), (-1, p0 + p4 + p5), (-1, p1 + p4 + p5),
  (1, p0 + p1 + p4 + p5), (-1, p2 + p4 + p5), (1, p0 + p2 + p4 + p5), (1, p1 + p2 + p4 + p5),
  (-1, p0 + p1 + p2 + p4 + p5), (-1, p3 + p4 + p5), (1, p0 + p3 + p4 + p5), (1, p1 + p3 + p4 + p5),
  (-1, p0 + p1 + p3 + p4 + p5), (1, p2 + p3 + p4 + p5), (-1, p0 + p2 + p3 + p4 + p5),
  (-1, p1 + p2 + p3 + p4 + p5), (1, p0 + p1 + p2 + p3 + p4 + p5)]

theorem polList6_pointwise (p0 p1 p2 p3 p4 p5 : ℂ × ℂ) (τ : SU2Group) :
    ((polList6 p0 p1 p2 p3 p4 p5).map fun x ↦ x.1 * lin x.2 τ ^ 6).sum =
      720 * (lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ * lin p4 τ * lin p5 τ) := by
  simp only [polList6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lin_add]
  ring

theorem polList6_norms (p0 p1 p2 p3 p4 p5 : ℂ × ℂ) :
    ((polList6 p0 p1 p2 p3 p4 p5).map fun x ↦ x.1 * (nrm x.2 ^ 3 * 5)).sum =
      720 * (1 / 3) *
        (gr p0 p1 * gr p2 p3 * gr p4 p5 + gr p0 p1 * gr p2 p4 * gr p3 p5 +
        gr p0 p1 * gr p2 p5 * gr p3 p4 + gr p0 p2 * gr p1 p3 * gr p4 p5 +
        gr p0 p2 * gr p1 p4 * gr p3 p5 + gr p0 p2 * gr p1 p5 * gr p3 p4 +
        gr p0 p3 * gr p1 p2 * gr p4 p5 + gr p0 p3 * gr p1 p4 * gr p2 p5 +
        gr p0 p3 * gr p1 p5 * gr p2 p4 + gr p0 p4 * gr p1 p2 * gr p3 p5 +
        gr p0 p4 * gr p1 p3 * gr p2 p5 + gr p0 p4 * gr p1 p5 * gr p2 p3 +
        gr p0 p5 * gr p1 p2 * gr p3 p4 + gr p0 p5 * gr p1 p3 * gr p2 p4 +
        gr p0 p5 * gr p1 p4 * gr p2 p3) := by
  simp only [polList6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nrm_add,
    gr_add_left]
  ring

/-- **The Haar moment of the order six.** -/
theorem integral_lin_six (p0 p1 p2 p3 p4 p5 : ℂ × ℂ) :
    ∫ τ, lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ * lin p4 τ * lin p5 τ ∂μH =
      1 / 3 *
        (gr p0 p1 * gr p2 p3 * gr p4 p5 + gr p0 p1 * gr p2 p4 * gr p3 p5 +
        gr p0 p1 * gr p2 p5 * gr p3 p4 + gr p0 p2 * gr p1 p3 * gr p4 p5 +
        gr p0 p2 * gr p1 p4 * gr p3 p5 + gr p0 p2 * gr p1 p5 * gr p3 p4 +
        gr p0 p3 * gr p1 p2 * gr p4 p5 + gr p0 p3 * gr p1 p4 * gr p2 p5 +
        gr p0 p3 * gr p1 p5 * gr p2 p4 + gr p0 p4 * gr p1 p2 * gr p3 p5 +
        gr p0 p4 * gr p1 p3 * gr p2 p5 + gr p0 p4 * gr p1 p5 * gr p2 p3 +
        gr p0 p5 * gr p1 p2 * gr p3 p4 + gr p0 p5 * gr p1 p3 * gr p2 p4 +
        gr p0 p5 * gr p1 p4 * gr p2 p3) := by
  have h1 := integral_polSum (polList6 p0 p1 p2 p3 p4 p5) 3
  have e1 : (fun τ : SU2Group ↦ ((polList6 p0 p1 p2 p3 p4 p5).map
      fun x ↦ x.1 * lin x.2 τ ^ (2 * 3)).sum) =
      fun τ ↦ 720 * (lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ * lin p4 τ * lin p5 τ) := by
    funext τ
    exact polList6_pointwise p0 p1 p2 p3 p4 p5 τ
  have e2 : ((polList6 p0 p1 p2 p3 p4 p5).map
      fun x ↦ x.1 * (nrm x.2 ^ 3 * (ballot (2 * 3) 0 : ℝ))).sum =
      ((polList6 p0 p1 p2 p3 p4 p5).map fun x ↦ x.1 * (nrm x.2 ^ 3 * 5)).sum := by
    rw [ballot_six]
    norm_num
  rw [e1, e2, polList6_norms, integral_const_mul] at h1
  linarith

/-! ## Section 4. The products of an odd number of forms -/

/-- The element `-1` of SU(2). -/
def negOne : SU2Group := su2OfPair (-1) 0 (by simp)

theorem lin_mul_negOne (p : ℂ × ℂ) (τ : SU2Group) : lin p (τ * negOne) = -lin p τ := by
  unfold lin
  have h0 : ((τ * negOne).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -τ.1.1 0 0 := by
    change ((τ.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * negOne.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [negOne, su2OfPair_val]
  have h1 : ((τ * negOne).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -τ.1.1 0 1 := by
    change ((τ.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * negOne.1.1) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [negOne, su2OfPair_val]
  rw [h0, h1]
  have e : -τ.1.1 0 0 * p.1 + -τ.1.1 0 1 * p.2 = -(τ.1.1 0 0 * p.1 + τ.1.1 0 1 * p.2) := by ring
  rw [e, Complex.neg_re]
  ring

/-- A continuous function that changes its sign under the translation by `-1` has the Haar
integral zero. -/
theorem integral_eq_zero_of_odd {f : SU2Group → ℝ} (hf : Continuous f)
    (hodd : ∀ τ, f (τ * negOne) = -f τ) : ∫ τ, f τ ∂μH = 0 := by
  have hmap := probHaar_mul_right (G := SU2Group) negOne
  have h1 : ∫ τ, f (τ * negOne) ∂μH = ∫ τ, f τ ∂μH := by
    have h2 : ∫ τ, f (τ * negOne) ∂μH =
        ∫ τ, f τ ∂(Measure.map (fun g : SU2Group ↦ g * negOne) μH) := by
      rw [integral_map (measurable_mul_const negOne).aemeasurable]
      exact hf.aestronglyMeasurable
    rw [h2, hmap]
  simp_rw [hodd] at h1
  rw [integral_neg] at h1
  linarith

theorem integral_lin_one (p0 : ℂ × ℂ) : ∫ τ, lin p0 τ ∂μH = 0 :=
  integral_eq_zero_of_odd (continuous_lin p0) fun τ ↦ lin_mul_negOne p0 τ

theorem integral_lin_three (p0 p1 p2 : ℂ × ℂ) :
    ∫ τ, lin p0 τ * lin p1 τ * lin p2 τ ∂μH = 0 :=
  integral_eq_zero_of_odd
    (((continuous_lin p0).mul (continuous_lin p1)).mul (continuous_lin p2)) fun τ ↦ by
      rw [lin_mul_negOne, lin_mul_negOne, lin_mul_negOne]
      ring

theorem integral_lin_five (p0 p1 p2 p3 p4 : ℂ × ℂ) :
    ∫ τ, lin p0 τ * lin p1 τ * lin p2 τ * lin p3 τ * lin p4 τ ∂μH = 0 :=
  integral_eq_zero_of_odd
    (((((continuous_lin p0).mul (continuous_lin p1)).mul (continuous_lin p2)).mul
      (continuous_lin p3)).mul (continuous_lin p4)) fun τ ↦ by
      rw [lin_mul_negOne, lin_mul_negOne, lin_mul_negOne, lin_mul_negOne, lin_mul_negOne]
      ring

/-! ## Section 5. Products of characters -/

theorem integral_charPlaq_mul_two (X0 X1 : SU2Group) :
    ∫ τ, χ (τ * X0) * χ (τ * X1) ∂μH = χ (X1⁻¹ * X0) / 2 := by
  have h : (fun τ : SU2Group ↦ χ (τ * X0) * χ (τ * X1)) =
      fun τ ↦ lin (col X0) τ * lin (col X1) τ := by
    funext τ
    simp only [charPlaq_mul_eq_lin]
  rw [h, integral_lin_two, gr_col]

theorem integral_charPlaq_mul_four (X0 X1 X2 X3 : SU2Group) :
    ∫ τ, χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3) ∂μH =
      2 / 3 *
        (gr (col X0) (col X1) * gr (col X2) (col X3) + gr (col X0) (col X2) * gr (col X1) (col X3) +
        gr (col X0) (col X3) * gr (col X1) (col X2)) := by
  have h : (fun τ : SU2Group ↦
      χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3)) =
      fun τ ↦
        lin (col X0) τ * lin (col X1) τ * lin (col X2) τ * lin (col X3) τ := by
    funext τ
    simp only [charPlaq_mul_eq_lin]
  rw [h]
  exact integral_lin_four (col X0) (col X1) (col X2) (col X3)

theorem integral_charPlaq_mul_six (X0 X1 X2 X3 X4 X5 : SU2Group) :
    ∫ τ, χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3) * χ (τ * X4) * χ (τ * X5) ∂μH =
      1 / 3 *
        (gr (col X0) (col X1) * gr (col X2) (col X3) * gr (col X4) (col X5) +
        gr (col X0) (col X1) * gr (col X2) (col X4) * gr (col X3) (col X5) +
        gr (col X0) (col X1) * gr (col X2) (col X5) * gr (col X3) (col X4) +
        gr (col X0) (col X2) * gr (col X1) (col X3) * gr (col X4) (col X5) +
        gr (col X0) (col X2) * gr (col X1) (col X4) * gr (col X3) (col X5) +
        gr (col X0) (col X2) * gr (col X1) (col X5) * gr (col X3) (col X4) +
        gr (col X0) (col X3) * gr (col X1) (col X2) * gr (col X4) (col X5) +
        gr (col X0) (col X3) * gr (col X1) (col X4) * gr (col X2) (col X5) +
        gr (col X0) (col X3) * gr (col X1) (col X5) * gr (col X2) (col X4) +
        gr (col X0) (col X4) * gr (col X1) (col X2) * gr (col X3) (col X5) +
        gr (col X0) (col X4) * gr (col X1) (col X3) * gr (col X2) (col X5) +
        gr (col X0) (col X4) * gr (col X1) (col X5) * gr (col X2) (col X3) +
        gr (col X0) (col X5) * gr (col X1) (col X2) * gr (col X3) (col X4) +
        gr (col X0) (col X5) * gr (col X1) (col X3) * gr (col X2) (col X4) +
        gr (col X0) (col X5) * gr (col X1) (col X4) * gr (col X2) (col X3)) := by
  have h : (fun τ : SU2Group ↦
      χ (τ * X0) * χ (τ * X1) * χ (τ * X2) * χ (τ * X3) * χ (τ * X4) * χ (τ * X5)) =
      fun τ ↦
        lin (col X0) τ * lin (col X1) τ * lin (col X2) τ * lin (col X3) τ * lin (col X4) τ *
        lin (col X5) τ := by
    funext τ
    simp only [charPlaq_mul_eq_lin]
  rw [h]
  exact integral_lin_six (col X0) (col X1) (col X2) (col X3) (col X4) (col X5)

end

end Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
