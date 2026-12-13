/-
  Aperanton/WeierstrassLocalEulerFactorsBSD.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Micro-Open-Problem BSD-1:
    Andrew Wiles CMI Standard — Curve-Bound Local Hasse–Weil Frobenius Traces `weierstrassAp E p`,
    Computable Mod-`p` Smooth-Locus & Affine Point Finsets Across ALL Primes `p` (Including `p = 2, 3`
    and Bad Primes `p ∣ E.Δ`), Universal Silverman Bad-Reduction Trichotomy (`+1` Split Multiplicative,
    `-1` Non-Split Multiplicative, `0` Cuspidal Additive), Local Euler Polynomials `localEulerPoly E p`,
    Prime-Power Telescoping & Formal Power-Series Reciprocal, Multiplicative Dirichlet Coefficients
    `weierstrassAn E : ℕ → ℤ`, Unconditional Convergence on `2 < s.re` (`|a_n(E)| ≤ n ≤ n^2`) &
    Hasse-Bound Convergence on `3 / 2 < s.re`, and Kernel-Verified (`decide +kernel`) Good & Bad Prime
    Benchmarks on `curve389a1`, `curve11a1`, `curve37a1`, and `curve27a1`.

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`).
  Law 51 Scope: Binds local Frobenius traces, local Euler factors at both good and bad primes, and
  global Dirichlet `L`-series coefficients directly to `E : WeierstrassCurve ℤ`, proving unconditional
  convergence on `2 < s.re` and conditional convergence on `3 / 2 < s.re` under Hasse's bound. General
  analytic continuation of `L(E, s)` to `s = 1` (modularity) is not claimed as proved from scratch here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecBSD
public import Aperanton.WeierstrassRationalReduction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.WeierstrassLocalEulerFactorsBSD

open Polynomial Complex LSeries
open scoped LSeries.notation
open WeierstrassCurve WeierstrassCurve.Affine
open Aperanton.ClayMillenniumSpecBSD Aperanton.WeierstrassRationalReduction

/-! ## Section 1. Computable Mod-`p` Affine & Smooth-Locus Point Finsets Across All Primes `p` -/

/-- Decidable affine Weierstrass equation predicate over `ZMod p` for `E : WeierstrassCurve ℤ`:
    `y^2 + a₁ x y + a₃ y = x^3 + a₂ x^2 + a₄ x + a₆` in `ZMod p`. -/
def weierstrassEqModP (E : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : Prop :=
  xy.2 ^ 2 + (E.a₁ : ZMod p) * xy.1 * xy.2 + (E.a₃ : ZMod p) * xy.2 =
    xy.1 ^ 3 + (E.a₂ : ZMod p) * xy.1 ^ 2 + (E.a₄ : ZMod p) * xy.1 + (E.a₆ : ZMod p)

instance instDecidableWeierstrassEqModP (E : WeierstrassCurve ℤ) (p : ℕ)
    (xy : ZMod p × ZMod p) : Decidable (weierstrassEqModP E p xy) := by
  unfold weierstrassEqModP
  infer_instance

/-- Decidable non-vanishing partial-derivative predicate over `ZMod p` for `E : WeierstrassCurve ℤ`:
    `2 y + a₁ x + a₃ ≠ 0` or `3 x^2 + 2 a₂ x + a₄ - a₁ y ≠ 0` in `ZMod p`. -/
def weierstrassNonsingDerivModP (E : WeierstrassCurve ℤ) (p : ℕ) (xy : ZMod p × ZMod p) : Prop :=
  2 * xy.2 + (E.a₁ : ZMod p) * xy.1 + (E.a₃ : ZMod p) ≠ 0 ∨
    3 * xy.1 ^ 2 + 2 * (E.a₂ : ZMod p) * xy.1 + (E.a₄ : ZMod p) - (E.a₁ : ZMod p) * xy.2 ≠ 0

instance instDecidableWeierstrassNonsingDerivModP (E : WeierstrassCurve ℤ) (p : ℕ)
    (xy : ZMod p × ZMod p) : Decidable (weierstrassNonsingDerivModP E p xy) := by
  unfold weierstrassNonsingDerivModP
  infer_instance

/-- Exact equivalence between `weierstrassEqModP E p xy` and `(E.baseChange (ZMod p)).toAffine.Equation`. -/
theorem weierstrassEqModP_iff_equation (E : WeierstrassCurve ℤ) (p : ℕ)
    (xy : ZMod p × ZMod p) :
    weierstrassEqModP E p xy ↔ (E.baseChange (ZMod p)).toAffine.Equation xy.1 xy.2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [weierstrassEqModP, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, eq_intCast]

/-- Exact equivalence between `weierstrassEqModP ∧ weierstrassNonsingDerivModP` and
    `(E.baseChange (ZMod p)).toAffine.Nonsingular` across ALL `p` (including `p = 2, 3` and `p ∣ E.Δ`). -/
theorem weierstrassNonsingModP_iff_nonsingular (E : WeierstrassCurve ℤ) (p : ℕ)
    (xy : ZMod p × ZMod p) :
    (weierstrassEqModP E p xy ∧ weierstrassNonsingDerivModP E p xy) ↔
      (E.baseChange (ZMod p)).toAffine.Nonsingular xy.1 xy.2 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', ← weierstrassEqModP_iff_equation]
  apply and_congr_right'
  simp only [weierstrassNonsingDerivModP, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, eq_intCast]
  have hneg :
      (E.a₁ : ZMod p) * xy.2 - (3 * xy.1 ^ 2 + 2 * (E.a₂ : ZMod p) * xy.1 + (E.a₄ : ZMod p)) =
        -(3 * xy.1 ^ 2 + 2 * (E.a₂ : ZMod p) * xy.1 + (E.a₄ : ZMod p) -
          (E.a₁ : ZMod p) * xy.2) := by ring
  rw [hneg, neg_ne_zero, or_comm]

/-- Computable `Finset` of smooth affine `𝔽_p`-points `(x, y) ∈ ZMod p × ZMod p` of `E`. -/
def nonsingularAffinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy ↦ weierstrassEqModP E p xy ∧ weierstrassNonsingDerivModP E p xy)

/-- Computable `Finset` of ALL affine `𝔽_p`-solutions `(x, y) ∈ ZMod p × ZMod p` of `E`
    (both smooth and singular). -/
def affinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy ↦ weierstrassEqModP E p xy)

/-- Computable `Finset` of singular affine `𝔽_p`-solutions `(x, y) ∈ ZMod p × ZMod p` of `E`. -/
def singularAffinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy ↦ weierstrassEqModP E p xy ∧ ¬ weierstrassNonsingDerivModP E p xy)

/-- Number of smooth affine `𝔽_p`-points of `E`. -/
def nonsingularAffineCard (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ :=
  (nonsingularAffinePointsModP E p).card

/-- Number of smooth projective `𝔽_p`-points `#E_ns(𝔽_p) = nonsingularAffineCard E p + 1`
    (counting the smooth point at infinity `O`). -/
def smoothPointCardModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ :=
  nonsingularAffineCard E p + 1

/-- Number of all affine `𝔽_p`-solutions of `E`. -/
def affineCardModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ :=
  (affinePointsModP E p).card

@[simp]
theorem mem_nonsingularAffinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p]
    (xy : ZMod p × ZMod p) :
    xy ∈ nonsingularAffinePointsModP E p ↔
      (E.baseChange (ZMod p)).toAffine.Nonsingular xy.1 xy.2 := by
  simp only [nonsingularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and,
    weierstrassNonsingModP_iff_nonsingular]

@[simp]
theorem mem_affinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p]
    (xy : ZMod p × ZMod p) :
    xy ∈ affinePointsModP E p ↔ (E.baseChange (ZMod p)).toAffine.Equation xy.1 xy.2 := by
  simp only [affinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and,
    weierstrassEqModP_iff_equation]

@[simp]
theorem mem_singularAffinePointsModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p]
    (xy : ZMod p × ZMod p) :
    xy ∈ singularAffinePointsModP E p ↔
      ((E.baseChange (ZMod p)).toAffine.Equation xy.1 xy.2 ∧
        ¬ (E.baseChange (ZMod p)).toAffine.Nonsingular xy.1 xy.2) := by
  simp only [singularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and,
    ← weierstrassNonsingModP_iff_nonsingular, weierstrassEqModP_iff_equation]
  tauto

/-- Exact partition of `affinePointsModP E p` into smooth and singular affine `𝔽_p`-points. -/
theorem affineCardModP_eq_nonsingular_add_singular (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    affineCardModP E p = nonsingularAffineCard E p + (singularAffinePointsModP E p).card := by
  unfold affineCardModP nonsingularAffineCard
  have hns : nonsingularAffinePointsModP E p =
      (affinePointsModP E p).filter (fun xy ↦ weierstrassNonsingDerivModP E p xy) := by
    ext xy
    simp [nonsingularAffinePointsModP, affinePointsModP]
  have hsg : singularAffinePointsModP E p =
      (affinePointsModP E p).filter (fun xy ↦ ¬ weierstrassNonsingDerivModP E p xy) := by
    ext xy
    simp [singularAffinePointsModP, affinePointsModP]
  rw [hns, hsg]
  exact (Finset.card_filter_add_card_filter_not
    (s := affinePointsModP E p) (fun xy ↦ weierstrassNonsingDerivModP E p xy)).symm

/-- Explicit computable bijection between `(E.baseChange (ZMod p)).toAffine.Point` and
    `Option { xy // xy ∈ nonsingularAffinePointsModP E p }`, valid at BOTH good AND bad primes. -/
def pointModPEquivOptionNonsingular (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    (E.baseChange (ZMod p)).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p // xy ∈ nonsingularAffinePointsModP E p } where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), (mem_nonsingularAffinePointsModP E p (x, y)).mpr h⟩
  invFun o := match o with
    | none => .zero
    | some ⟨(x, y), hmem⟩ => .some x y ((mem_nonsingularAffinePointsModP E p (x, y)).mp hmem)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, _⟩) <;> rfl

/-- Computable `Fintype` instance on `(E.baseChange (ZMod p)).toAffine.Point` for every `[NeZero p]`. -/
instance instFintypePointModP (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    Fintype ((E.baseChange (ZMod p)).toAffine.Point) :=
  Fintype.ofEquiv _ (pointModPEquivOptionNonsingular E p).symm

/-- **Universal Smooth-Locus Cardinality Identity (`nonsingularAffineCard_add_one_eq_fintype_card`):**
    For EVERY `p` (`[NeZero p]`, good or bad, including `p = 2, 3`),
    `nonsingularAffineCard E p + 1 = Fintype.card ((E.baseChange (ZMod p)).toAffine.Point)`. -/
theorem nonsingularAffineCard_add_one_eq_fintype_card (E : WeierstrassCurve ℤ) (p : ℕ)
    [NeZero p] :
    nonsingularAffineCard E p + 1 = Fintype.card ((E.baseChange (ZMod p)).toAffine.Point) := by
  rw [Fintype.card_congr (pointModPEquivOptionNonsingular E p), Fintype.card_option,
    Fintype.card_coe]
  rfl

/-- `Nat.card` version of `nonsingularAffineCard_add_one_eq_fintype_card`. -/
theorem nonsingularAffineCard_add_one_eq_natCard (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    nonsingularAffineCard E p + 1 = Nat.card ((E.baseChange (ZMod p)).toAffine.Point) := by
  rw [Nat.card_eq_fintype_card, nonsingularAffineCard_add_one_eq_fintype_card]

/-- **Good-Prime Smoothness Theorem (`nonsingularAffinePointsModP_eq_affinePointsModP_of_good`):**
    Whenever `(E.Δ : ZMod p) ≠ 0`, EVERY affine `𝔽_p`-solution of `E` is nonsingular. -/
theorem nonsingularAffinePointsModP_eq_affinePointsModP_of_good
    (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hgood : (E.Δ : ZMod p) ≠ 0) :
    nonsingularAffinePointsModP E p = affinePointsModP E p := by
  have hΔ : (E.baseChange (ZMod p)).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact hgood
  ext xy
  rw [mem_nonsingularAffinePointsModP, mem_affinePointsModP]
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm

/-- At any good prime `(E.Δ : ZMod p) ≠ 0`, `nonsingularAffineCard E p = affineCardModP E p`. -/
theorem nonsingularAffineCard_eq_affineCardModP_of_good
    (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hgood : (E.Δ : ZMod p) ≠ 0) :
    nonsingularAffineCard E p = affineCardModP E p := by
  unfold nonsingularAffineCard affineCardModP
  rw [nonsingularAffinePointsModP_eq_affinePointsModP_of_good E p hgood]

/-- At any good prime `(E.Δ : ZMod p) ≠ 0`, `singularAffinePointsModP E p = ∅`. -/
theorem singularAffinePointsModP_eq_empty_of_good
    (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hgood : (E.Δ : ZMod p) ≠ 0) :
    singularAffinePointsModP E p = ∅ := by
  have hΔ : (E.baseChange (ZMod p)).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact hgood
  ext xy
  simp only [mem_singularAffinePointsModP, Finset.notMem_empty, iff_false, not_and]
  intro heq
  exact not_not.mpr ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq)

/-! ## Section 2. Local Frobenius Trace `weierstrassAp`, Silverman's Bad-Prime Trichotomy, & Bounds -/

/-- **Curve-Bound Local Frobenius Trace (`weierstrassAp`):**
    Computable local trace `a_p(E)` for any `E : WeierstrassCurve ℤ` and `p : ℕ`:
    - When `p > 0` and `(E.Δ : ZMod p) ≠ 0` (good reduction):
      `a_p(E) = p + 1 - #E_ns(𝔽_p) = p - nonsingularAffineCard E p`;
    - When `p > 0` and `(E.Δ : ZMod p) = 0` (bad reduction):
      `a_p(E) = p - #E_ns(𝔽_p) = p - (nonsingularAffineCard E p + 1)`
      (yielding `+1` for split multiplicative `𝔽_p^×` of size `p - 1`, `-1` for non-split
      multiplicative norm-1 torus of size `p + 1`, and `0` for cuspidal additive `𝔽_p^+` of size `p`).
    By `weierstrassAp_eq_sub_affineCardModP` below, for EVERY prime `p` (both good and bad!),
    `weierstrassAp E p = (p : ℤ) - (affineCardModP E p : ℤ)` uniformly without case split! -/
def weierstrassAp (E : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  if hp : 0 < p then
    letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
    if (E.Δ : ZMod p) = 0 then
      (p : ℤ) - (smoothPointCardModP E p : ℤ)
    else
      (p : ℤ) + 1 - (smoothPointCardModP E p : ℤ)
  else 0

theorem weierstrassAp_of_good (E : WeierstrassCurve ℤ) (p : ℕ) [hp : NeZero p]
    (hgood : (E.Δ : ZMod p) ≠ 0) :
    weierstrassAp E p = (p : ℤ) - (nonsingularAffineCard E p : ℤ) := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp.out
  simp only [weierstrassAp, smoothPointCardModP, hpos, ↓reduceDIte, hgood, ↓reduceIte]
  push_cast
  ring

theorem weierstrassAp_of_bad (E : WeierstrassCurve ℤ) (p : ℕ) [hp : NeZero p]
    (hbad : (E.Δ : ZMod p) = 0) :
    weierstrassAp E p = (p : ℤ) - (smoothPointCardModP E p : ℤ) := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp.out
  simp only [weierstrassAp, hpos, ↓reduceDIte, hbad, ↓reduceIte]

/-- Over ANY integral domain `F` (in every characteristic, including `2` and `3`), a Weierstrass
    curve `W : WeierstrassCurve F` has AT MOST ONE singular affine point `(x, y) ∈ F × F`. -/
theorem singular_affine_point_unique {F : Type*} [CommRing F] [IsDomain F]
    (W : WeierstrassCurve F) {x₀ y₀ x₁ y₁ : F}
    (hs₀ : W.toAffine.Equation x₀ y₀ ∧ ¬ W.toAffine.Nonsingular x₀ y₀)
    (hs₁ : W.toAffine.Equation x₁ y₁ ∧ ¬ W.toAffine.Nonsingular x₁ y₁) :
    x₁ = x₀ ∧ y₁ = y₀ := by
  have hd₀ : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = 0 ∧
      2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 := by
    have hns := (WeierstrassCurve.Affine.nonsingular_iff' x₀ y₀).not.mp hs₀.2
    push Not at hns
    exact hns hs₀.1
  have hd₁ : W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) = 0 ∧
      2 * y₁ + W.a₁ * x₁ + W.a₃ = 0 := by
    have hns := (WeierstrassCurve.Affine.nonsingular_iff' x₁ y₁).not.mp hs₁.2
    push Not at hns
    exact hns hs₁.1
  have he₀ := (WeierstrassCurve.Affine.equation_iff' x₀ y₀).mp hs₀.1
  have he₁ := (WeierstrassCurve.Affine.equation_iff' x₁ y₁).mp hs₁.1
  have hdx3 : (x₁ - x₀) ^ 3 = 0 := by
    linear_combination
      2 * (he₁ - he₀) - (y₁ - y₀) * (hd₁.2 + hd₀.2) - (x₁ - x₀) * (hd₁.1 + hd₀.1)
  have hx : x₁ = x₀ := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hdx3)
  subst hx
  have hdy2 : (y₁ - y₀) ^ 2 = 0 := by
    linear_combination (he₁ - he₀) - (y₁ - y₀) * hd₀.2
  exact ⟨rfl, sub_eq_zero.mp (sq_eq_zero_iff.mp hdy2)⟩

private lemma zmod2_exists_singular_of_disc_zero :
    ∀ t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
      (WeierstrassCurve.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).Δ = 0 →
      ∃ xy : ZMod 2 × ZMod 2,
        xy.2 ^ 2 + t.1 * xy.1 * xy.2 + t.2.2.1 * xy.2 =
          xy.1 ^ 3 + t.2.1 * xy.1 ^ 2 + t.2.2.2.1 * xy.1 + t.2.2.2.2 ∧
        2 * xy.2 + t.1 * xy.1 + t.2.2.1 = 0 ∧
        3 * xy.1 ^ 2 + 2 * t.2.1 * xy.1 + t.2.2.2.1 - t.1 * xy.2 = 0 := by
  decide +kernel

private lemma zmod3_exists_singular_of_disc_zero :
    ∀ t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3,
      (WeierstrassCurve.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).Δ = 0 →
      ∃ xy : ZMod 3 × ZMod 3,
        xy.2 ^ 2 + t.1 * xy.1 * xy.2 + t.2.2.1 * xy.2 =
          xy.1 ^ 3 + t.2.1 * xy.1 ^ 2 + t.2.2.2.1 * xy.1 + t.2.2.2.2 ∧
        2 * xy.2 + t.1 * xy.1 + t.2.2.1 = 0 ∧
        3 * xy.1 ^ 2 + 2 * t.2.1 * xy.1 + t.2.2.2.1 - t.1 * xy.2 = 0 := by
  decide +kernel

/-- Over `ZMod p` for ANY prime `p` (`p = 2`, `p = 3`, or `p ≥ 5`), vanishing of `(E.Δ : ZMod p) = 0`
    implies the existence of an `𝔽_p`-rational singular affine point `(x₀, y₀) ∈ ZMod p × ZMod p`. -/
theorem exists_singular_affine_modP_of_bad (E : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) :
    ∃ xy : ZMod p × ZMod p, xy ∈ singularAffinePointsModP E p := by
  have hp2_le : 2 ≤ p := hp.out.two_le
  by_cases hp5 : 5 ≤ p
  · have h2 := two_ne_zero_zmod_of_ge_five hp5
    have h3 := three_ne_zero_zmod_of_ge_five hp5
    let A : ZMod p := (shortA E : ZMod p)
    let B : ZMod p := (shortB E : ZMod p)
    have hdisc_short : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
      have hid := congrArg (Int.cast : ℤ → ZMod p) (short_disc_eq E)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at hid
      dsimp only [A, B]
      rw [hid, hbad, mul_zero]
    let X₀ : ZMod p := if A = 0 then 0 else -(3 * B) / (2 * A)
    let Y₀ : ZMod p := 0
    have hshort_sing :
        (ReductionOfPoints.short A B).Equation X₀ Y₀ ∧
          ¬ (ReductionOfPoints.short A B).Nonsingular X₀ Y₀ := by
      by_cases hA : A = 0
      · have hB0 : B = 0 := by
          rw [hA] at hdisc_short
          have h27 : (27 : ZMod p) ≠ 0 := by
            rw [show (27 : ZMod p) = 3 ^ 3 by norm_num]
            exact pow_ne_zero 3 h3
          have hB2 : B ^ 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination hdisc_short)).resolve_left h27
          exact sq_eq_zero_iff.mp hB2
        have hX0 : X₀ = 0 := by simp [X₀, hA]
        rw [hX0, ReductionOfPoints.equation_short, WeierstrassCurve.Affine.nonsingular_iff',
          ReductionOfPoints.equation_short]
        simp [Y₀, hA, hB0, ReductionOfPoints.short]
      · have hX0 : X₀ = -(3 * B) / (2 * A) := by simp [X₀, hA]
        have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
        have heq_s : (ReductionOfPoints.short A B).Equation X₀ Y₀ := by
          rw [ReductionOfPoints.equation_short, hX0]
          dsimp only [Y₀]
          have h8A : (2 * A) ^ 3 ≠ 0 := pow_ne_zero 3 h2A
          have hzero : (-(3 * B) / (2 * A)) ^ 3 + A * (-(3 * B) / (2 * A)) + B = 0 := by
            apply mul_right_cancel₀ h8A
            field_simp [h2A]
            linear_combination -B * hdisc_short
          rw [hzero]
          ring
        refine ⟨heq_s, ?_⟩
        rw [WeierstrassCurve.Affine.nonsingular_iff']
        rintro ⟨_, hpx | hpy⟩
        · apply hpx
          simp only [ReductionOfPoints.short, hX0, Y₀, zero_mul, mul_zero, add_zero, zero_sub,
            neg_eq_zero]
          have h4A : (2 * A) ^ 2 ≠ 0 := pow_ne_zero 2 h2A
          apply mul_right_cancel₀ h4A
          field_simp [h2A]
          linear_combination hdisc_short
        · apply hpy
          simp [ReductionOfPoints.short, Y₀]
    let x₀ : ZMod p := fromShortX E X₀
    let y₀ : ZMod p := fromShortY E X₀ Y₀
    have hxX : toShortX E x₀ = X₀ := toShortX_fromShortX E h2 h3 X₀
    have hyY : toShortY E x₀ y₀ = Y₀ := toShortY_fromShortY E h2 h3 X₀ Y₀
    refine ⟨(x₀, y₀), ?_⟩
    rw [mem_singularAffinePointsModP]
    refine ⟨?_, ?_⟩
    · rw [← toShort_equation_iff E h2 h3 x₀ y₀, hxX, hyY]
      exact hshort_sing.1
    · rw [← toShort_nonsingular_iff E h2 h3 x₀ y₀, hxX, hyY]
      exact hshort_sing.2
  · interval_cases p
    · have hΔ2 :
          (WeierstrassCurve.mk (E.a₁ : ZMod 2) (E.a₂ : ZMod 2) (E.a₃ : ZMod 2)
            (E.a₄ : ZMod 2) (E.a₆ : ZMod 2)).Δ = 0 := by
        have hm : (E.baseChange (ZMod 2)).Δ = (E.Δ : ZMod 2) := by
          simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
        simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using hm.trans hbad
      obtain ⟨xy, heq, hpy, hpx⟩ := zmod2_exists_singular_of_disc_zero
        ((E.a₁ : ZMod 2), (E.a₂ : ZMod 2), (E.a₃ : ZMod 2), (E.a₄ : ZMod 2), (E.a₆ : ZMod 2)) hΔ2
      refine ⟨xy, ?_⟩
      simp only [singularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and,
        weierstrassEqModP, weierstrassNonsingDerivModP, not_or, not_ne_iff]
      exact ⟨heq, hpy, hpx⟩
    · have hΔ3 :
          (WeierstrassCurve.mk (E.a₁ : ZMod 3) (E.a₂ : ZMod 3) (E.a₃ : ZMod 3)
            (E.a₄ : ZMod 3) (E.a₆ : ZMod 3)).Δ = 0 := by
        have hm : (E.baseChange (ZMod 3)).Δ = (E.Δ : ZMod 3) := by
          simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
        simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map] using hm.trans hbad
      obtain ⟨xy, heq, hpy, hpx⟩ := zmod3_exists_singular_of_disc_zero
        ((E.a₁ : ZMod 3), (E.a₂ : ZMod 3), (E.a₃ : ZMod 3), (E.a₄ : ZMod 3), (E.a₆ : ZMod 3)) hΔ3
      refine ⟨xy, ?_⟩
      simp only [singularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and,
        weierstrassEqModP, weierstrassNonsingDerivModP, not_or, not_ne_iff]
      exact ⟨heq, hpy, hpx⟩
    · exfalso
      exact (by decide : ¬ Nat.Prime 4) hp.out

/-- At every bad prime `(E.Δ : ZMod p) = 0`, `singularAffinePointsModP E p` has cardinality `1`. -/
theorem card_singularAffinePointsModP_of_bad (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) :
    (singularAffinePointsModP E p).card = 1 := by
  obtain ⟨xy₀, hxy₀⟩ := exists_singular_affine_modP_of_bad E p hbad
  rw [Finset.card_eq_one]
  refine ⟨xy₀, ?_⟩
  ext xy
  simp only [Finset.mem_singleton]
  constructor
  · intro hxy
    have hs₀ := (mem_singularAffinePointsModP E p xy₀).mp hxy₀
    have hs₁ := (mem_singularAffinePointsModP E p xy).mp hxy
    obtain ⟨hx, hy⟩ := singular_affine_point_unique (E.baseChange (ZMod p)) hs₀ hs₁
    exact Prod.ext hx hy
  · rintro rfl
    exact hxy₀

/-- **Wiles Universal Projective-Count Identity (`weierstrassAp_eq_sub_affineCardModP`):**
    For EVERY `E : WeierstrassCurve ℤ` and EVERY prime `p` (`[Fact p.Prime]` — BOTH good AND bad!),
    `weierstrassAp E p = (p : ℤ) - (affineCardModP E p : ℤ)` without any case split on `p ∣ E.Δ`! -/
theorem weierstrassAp_eq_sub_affineCardModP (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    weierstrassAp E p = (p : ℤ) - (affineCardModP E p : ℤ) := by
  by_cases hbad : (E.Δ : ZMod p) = 0
  · rw [weierstrassAp_of_bad E p hbad, affineCardModP_eq_nonsingular_add_singular E p,
      card_singularAffinePointsModP_of_bad E p hbad]
    rfl
  · rw [weierstrassAp_of_good E p hbad, nonsingularAffineCard_eq_affineCardModP_of_good E p hbad]

/-- Tangent-cone monic quadratic `Q(t) = t^2 + a₁ t - (a₂ + 3 x₀)` at a singular point `(x₀, y₀)`
    of `E mod p`. -/
def tangentQuadModP (E : WeierstrassCurve ℤ) (p : ℕ) (x₀ t : ZMod p) : ZMod p :=
  t ^ 2 + (E.a₁ : ZMod p) * t - ((E.a₂ : ZMod p) + 3 * x₀)

/-- Over any field `F` with `[Fintype F] [DecidableEq F]`, a monic quadratic `t^2 + b t + c = 0`
    has at most `2` roots in `F`. -/
theorem card_monic_quad_roots_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b c : F) :
    ((Finset.univ : Finset F).filter (fun t ↦ t ^ 2 + b * t + c = 0)).card ≤ 2 := by
  set S := (Finset.univ : Finset F).filter (fun t ↦ t ^ 2 + b * t + c = 0)
  by_contra hgt
  push Not at hgt
  have h1 : 1 < S.card := by omega
  obtain ⟨t₁, t₂, ht₁, ht₂, hne12⟩ := Finset.one_lt_card_iff.mp h1
  have hsub : S ⊆ {t₁, t₂} := by
    intro t ht
    have hr1 : t₁ ^ 2 + b * t₁ + c = 0 := (Finset.mem_filter.mp ht₁).2
    have hr2 : t₂ ^ 2 + b * t₂ + c = 0 := (Finset.mem_filter.mp ht₂).2
    have hrt : t ^ 2 + b * t + c = 0 := (Finset.mem_filter.mp ht).2
    have h12 : (t₂ - t₁) * (t₂ + t₁ + b) = 0 := by linear_combination hr2 - hr1
    have hsum : t₂ + t₁ + b = 0 := (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne12.symm)
    have hprod : (t - t₁) * (t - t₂) = 0 := by
      linear_combination (hrt - hr1) - (t - t₁) * hsum
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hle : S.card ≤ ({t₁, t₂} : Finset F).card := Finset.card_le_card hsub
  have hle2 : ({t₁, t₂} : Finset F).card ≤ 2 := Finset.card_insert_le t₁ {t₂}
  omega

/-- **Silverman's Chord-Slope Bijection at a Singular Point (`nonsingularAffineEquivTangentComplement`):**
    For any prime `p` and singular point `(x₀, y₀) ∈ singularAffinePointsModP E p`, the chord slope
    `t = (y - y₀) / (x - x₀)` defines a bijection between `nonsingularAffinePointsModP E p` and
    `{ t : ZMod p // tangentQuadModP E p x₀ t ≠ 0 }`. -/
noncomputable def nonsingularAffineEquivTangentComplement
    (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {x₀ y₀ : ZMod p}
    (hsing : (x₀, y₀) ∈ singularAffinePointsModP E p) :
    { xy : ZMod p × ZMod p // xy ∈ nonsingularAffinePointsModP E p } ≃
      { t : ZMod p // tangentQuadModP E p x₀ t ≠ 0 } := by
  have hs₀ := (mem_singularAffinePointsModP E p (x₀, y₀)).mp hsing
  have he₀ := (WeierstrassCurve.Affine.equation_iff' x₀ y₀).mp hs₀.1
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast] at he₀
  have hd₀ : (E.a₁ : ZMod p) * y₀ - (3 * x₀ ^ 2 + 2 * (E.a₂ : ZMod p) * x₀ + (E.a₄ : ZMod p)) = 0 ∧
      2 * y₀ + (E.a₁ : ZMod p) * x₀ + (E.a₃ : ZMod p) = 0 := by
    have hns := (WeierstrassCurve.Affine.nonsingular_iff' x₀ y₀).not.mp hs₀.2
    push Not at hns
    have hpair := hns hs₀.1
    simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, eq_intCast] using hpair
  have hdx_ne : ∀ {x y : ZMod p}, (x, y) ∈ nonsingularAffinePointsModP E p → x - x₀ ≠ 0 := by
    intro x y hmem hdx0
    have hx_eq : x = x₀ := sub_eq_zero.mp hdx0
    have hns := (mem_nonsingularAffinePointsModP E p (x, y)).mp hmem
    have he₁ := (WeierstrassCurve.Affine.equation_iff' x y).mp hns.1
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast,
      hx_eq] at he₁
    have hdy2 : (y - y₀) ^ 2 = 0 := by
      linear_combination (he₁ - he₀) - (y - y₀) * hd₀.2
    have hy_eq : y = y₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdy2)
    rw [hx_eq, hy_eq] at hns
    exact hs₀.2 hns
  have hslope_eq : ∀ {x y : ZMod p} (hmem : (x, y) ∈ nonsingularAffinePointsModP E p),
      tangentQuadModP E p x₀ ((y - y₀) / (x - x₀)) = x - x₀ := by
    intro x y hmem
    have hdx := hdx_ne hmem
    have hns := (mem_nonsingularAffinePointsModP E p (x, y)).mp hmem
    have he₁ := (WeierstrassCurve.Affine.equation_iff' x y).mp hns.1
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast] at he₁
    set t := (y - y₀) / (x - x₀)
    have hyt : y = y₀ + t * (x - x₀) := by
      have hm : t * (x - x₀) = y - y₀ := div_mul_cancel₀ (y - y₀) hdx
      linear_combination -hm
    have hpoly : (x - x₀) ^ 2 * (tangentQuadModP E p x₀ t - (x - x₀)) = 0 := by
      unfold tangentQuadModP
      rw [hyt] at he₁
      linear_combination (he₁ - he₀) - t * (x - x₀) * hd₀.2 - (x - x₀) * hd₀.1
    have hdx2 : (x - x₀) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hdx2)
  have hparam_mem : ∀ (t : ZMod p), tangentQuadModP E p x₀ t ≠ 0 →
      (x₀ + tangentQuadModP E p x₀ t, y₀ + t * tangentQuadModP E p x₀ t) ∈
        nonsingularAffinePointsModP E p := by
    intro t hq
    set dx := tangentQuadModP E p x₀ t
    have heq_p : (E.baseChange (ZMod p)).toAffine.Equation (x₀ + dx) (y₀ + t * dx) := by
      rw [WeierstrassCurve.Affine.equation_iff']
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      have hq_def : dx = t ^ 2 + (E.a₁ : ZMod p) * t - ((E.a₂ : ZMod p) + 3 * x₀) := rfl
      linear_combination he₀ + t * dx * hd₀.2 + dx * hd₀.1 - dx ^ 2 * hq_def
    rw [mem_nonsingularAffinePointsModP]
    by_contra hnot_ns
    have huniq := singular_affine_point_unique (E.baseChange (ZMod p)) hs₀ ⟨heq_p, hnot_ns⟩
    have hdx0 : dx = 0 := by linear_combination huniq.1
    exact hq hdx0
  refine
    { toFun := fun ⟨⟨x, y⟩, hmem⟩ ↦
        ⟨(y - y₀) / (x - x₀), by rw [hslope_eq hmem]; exact hdx_ne hmem⟩
      invFun := fun ⟨t, hq⟩ ↦
        ⟨(x₀ + tangentQuadModP E p x₀ t, y₀ + t * tangentQuadModP E p x₀ t), hparam_mem t hq⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨x, y⟩, hmem⟩
    have hdx := hdx_ne hmem
    have hsq := hslope_eq hmem
    ext <;> dsimp only
    · rw [hsq]; ring
    · rw [hsq, div_mul_cancel₀ _ hdx]; ring
  · rintro ⟨t, hq⟩
    ext
    dsimp only
    have h1 : x₀ + tangentQuadModP E p x₀ t - x₀ = tangentQuadModP E p x₀ t := by ring
    have h2 : y₀ + t * tangentQuadModP E p x₀ t - y₀ = t * tangentQuadModP E p x₀ t := by ring
    rw [h1, h2, mul_div_cancel_right₀ t hq]

/-- Exact formula `nonsingularAffineCard E p + #roots(tangentQuad) = p` at any singular point `(x₀, y₀)`. -/
theorem nonsingularAffineCard_add_tangentRoots_eq_prime
    (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {x₀ y₀ : ZMod p}
    (hsing : (x₀, y₀) ∈ singularAffinePointsModP E p) :
    nonsingularAffineCard E p +
      ((Finset.univ : Finset (ZMod p)).filter (fun t ↦ tangentQuadModP E p x₀ t = 0)).card = p := by
  have hcard : nonsingularAffineCard E p =
      ((Finset.univ : Finset (ZMod p)).filter (fun t ↦ tangentQuadModP E p x₀ t ≠ 0)).card := by
    unfold nonsingularAffineCard
    rw [← Fintype.card_coe (nonsingularAffinePointsModP E p),
      Fintype.card_congr (nonsingularAffineEquivTangentComplement E p hsing),
      Fintype.card_subtype]
  rw [hcard]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p))) (fun t ↦ tangentQuadModP E p x₀ t = 0)
  have hne : (Finset.univ : Finset (ZMod p)).filter (fun t ↦ ¬ tangentQuadModP E p x₀ t = 0) =
      (Finset.univ : Finset (ZMod p)).filter (fun t ↦ tangentQuadModP E p x₀ t ≠ 0) := rfl
  rw [← hne, add_comm, hpart, Finset.card_univ, ZMod.card]

/-- **Universal Silverman Bad-Prime Trichotomy (`weierstrassAp_bad_trichotomy`):**
    At EVERY bad prime `(E.Δ : ZMod p) = 0` of ANY `E : WeierstrassCurve ℤ`:
    1. Split multiplicative (`2` tangent slopes in `𝔽_p`): `smoothPointCardModP E p = p - 1` and `weierstrassAp E p = 1`;
    2. Non-split multiplicative (`0` tangent slopes in `𝔽_p`): `smoothPointCardModP E p = p + 1` and `weierstrassAp E p = -1`;
    3. Cuspidal additive (`1` double tangent slope in `𝔽_p`): `smoothPointCardModP E p = p` and `weierstrassAp E p = 0`. -/
theorem weierstrassAp_bad_trichotomy (E : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) :
    (smoothPointCardModP E p = p - 1 ∧ weierstrassAp E p = 1) ∨
    (smoothPointCardModP E p = p + 1 ∧ weierstrassAp E p = -1) ∨
    (smoothPointCardModP E p = p ∧ weierstrassAp E p = 0) := by
  obtain ⟨⟨x₀, y₀⟩, hsing⟩ := exists_singular_affine_modP_of_bad E p hbad
  have hsum := nonsingularAffineCard_add_tangentRoots_eq_prime E p hsing
  set R := (Finset.univ : Finset (ZMod p)).filter (fun t ↦ tangentQuadModP E p x₀ t = 0)
  have hR_le : R.card ≤ 2 := by
    have heq_R : R = (Finset.univ : Finset (ZMod p)).filter
        (fun t ↦ t ^ 2 + (E.a₁ : ZMod p) * t + (-((E.a₂ : ZMod p) + 3 * x₀)) = 0) := by
      ext t
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, tangentQuadModP, sub_eq_add_neg]
    rw [heq_R]
    exact card_monic_quad_roots_le_two _ _
  have hp2 : 2 ≤ p := hp.out.two_le
  have hap := weierstrassAp_of_bad E p hbad
  unfold smoothPointCardModP at hap ⊢
  interval_cases hrc : R.card
  · right; left
    have hns : nonsingularAffineCard E p = p := by omega
    rw [hns] at hap ⊢
    refine ⟨rfl, ?_⟩
    rw [hap]; push_cast; ring
  · right; right
    have hns : nonsingularAffineCard E p = p - 1 := by omega
    have hsp : nonsingularAffineCard E p + 1 = p := by omega
    rw [hsp] at hap ⊢
    exact ⟨rfl, by rw [hap]; ring⟩
  · left
    have hns : nonsingularAffineCard E p = p - 2 := by omega
    have hsp : nonsingularAffineCard E p + 1 = p - 1 := by omega
    rw [hsp] at hap ⊢
    refine ⟨rfl, ?_⟩
    rw [hap]
    omega

/-- At every bad prime `(E.Δ : ZMod p) = 0`, `weierstrassAp E p ∈ ({1, -1, 0} : Set ℤ)`. -/
theorem weierstrassAp_bad_mem (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) :
    weierstrassAp E p ∈ ({1, -1, 0} : Set ℤ) := by
  rcases weierstrassAp_bad_trichotomy E p hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

/-- Explicit split-multiplicative certificate: exhibiting a singular point `(x₀, y₀)` and two distinct
    roots `t₁ ≠ t₂` of `tangentQuadModP E p x₀` proves `smoothPointCardModP E p = p - 1` and
    `weierstrassAp E p = 1` in `O(1)` operations. -/
theorem weierstrassAp_of_split_node_cert (E : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) {x₀ y₀ t₁ t₂ : ZMod p}
    (hsing : weierstrassEqModP E p (x₀, y₀) ∧ ¬ weierstrassNonsingDerivModP E p (x₀, y₀))
    (ht₁ : tangentQuadModP E p x₀ t₁ = 0) (ht₂ : tangentQuadModP E p x₀ t₂ = 0)
    (hne : t₁ ≠ t₂) :
    nonsingularAffineCard E p = p - 2 ∧
    smoothPointCardModP E p = p - 1 ∧
    affineCardModP E p = p - 1 ∧
    weierstrassAp E p = 1 := by
  have hmem : (x₀, y₀) ∈ singularAffinePointsModP E p := by
    simp only [singularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsing
  have hsum := nonsingularAffineCard_add_tangentRoots_eq_prime E p hmem
  set R := (Finset.univ : Finset (ZMod p)).filter (fun t ↦ tangentQuadModP E p x₀ t = 0)
  have hR_le : R.card ≤ 2 := by
    have heq_R : R = (Finset.univ : Finset (ZMod p)).filter
        (fun t ↦ t ^ 2 + (E.a₁ : ZMod p) * t + (-((E.a₂ : ZMod p) + 3 * x₀)) = 0) := by
      ext t
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, tangentQuadModP, sub_eq_add_neg]
    rw [heq_R]
    exact card_monic_quad_roots_le_two _ _
  have h2_le : 2 ≤ R.card := by
    have hsub : ({t₁, t₂} : Finset (ZMod p)) ⊆ R := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases ht with rfl | rfl <;> assumption
    have hcardpair : ({t₁, t₂} : Finset (ZMod p)).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]
  have hR_eq : R.card = 2 := le_antisymm hR_le h2_le
  have hp2 : 2 ≤ p := hp.out.two_le
  have hns : nonsingularAffineCard E p = p - 2 := by omega
  have hsp : smoothPointCardModP E p = p - 1 := by unfold smoothPointCardModP; omega
  have haff : affineCardModP E p = p - 1 := by
    rw [affineCardModP_eq_nonsingular_add_singular E p, card_singularAffinePointsModP_of_bad E p hbad]
    omega
  have hap : weierstrassAp E p = 1 := by
    rw [weierstrassAp_eq_sub_affineCardModP E p, haff]
    omega
  exact ⟨hns, hsp, haff, hap⟩

/-- Explicit non-split-multiplicative certificate: exhibiting a singular point `(x₀, y₀)` with
    no roots of `tangentQuadModP E p x₀` in `ZMod p` proves `smoothPointCardModP E p = p + 1` and
    `weierstrassAp E p = -1`. -/
theorem weierstrassAp_of_nonsplit_node_cert (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hbad : (E.Δ : ZMod p) = 0) {x₀ y₀ : ZMod p}
    (hsing : weierstrassEqModP E p (x₀, y₀) ∧ ¬ weierstrassNonsingDerivModP E p (x₀, y₀))
    (hno_root : ∀ t : ZMod p, tangentQuadModP E p x₀ t ≠ 0) :
    nonsingularAffineCard E p = p ∧
    smoothPointCardModP E p = p + 1 ∧
    affineCardModP E p = p + 1 ∧
    weierstrassAp E p = -1 := by
  have hmem : (x₀, y₀) ∈ singularAffinePointsModP E p := by
    simp only [singularAffinePointsModP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsing
  have hsum := nonsingularAffineCard_add_tangentRoots_eq_prime E p hmem
  have hR0 : ((Finset.univ : Finset (ZMod p)).filter
      (fun t ↦ tangentQuadModP E p x₀ t = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    exact hno_root t
  rw [hR0, add_zero] at hsum
  have hsp : smoothPointCardModP E p = p + 1 := by unfold smoothPointCardModP; rw [hsum]
  have haff : affineCardModP E p = p + 1 := by
    rw [affineCardModP_eq_nonsingular_add_singular E p,
      card_singularAffinePointsModP_of_bad E p hbad, hsum]
  have hap : weierstrassAp E p = -1 := by
    rw [weierstrassAp_eq_sub_affineCardModP E p, haff]
    push_cast; ring
  exact ⟨hsum, hsp, haff, hap⟩

/-- Universal affine point-count upper bound `affineCardModP E p ≤ 2 * p` for every prime `p`. -/
theorem affineCardModP_le_two_mul_prime (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    affineCardModP E p ≤ 2 * p := by
  let fiber (x : ZMod p) : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter (fun y ↦ weierstrassEqModP E p (x, y))
  have hbi : affinePointsModP E p =
      (Finset.univ : Finset (ZMod p)).biUnion
        (fun x ↦ (fiber x).image (fun y ↦ (x, y))) := by
    ext ⟨x, y⟩
    simp [affinePointsModP, fiber]
  have hfiber_le : ∀ x : ZMod p, ((fiber x).image (fun y ↦ (x, y))).card ≤ 2 := fun x ↦ by
    refine (Finset.card_image_le).trans ?_
    have hf_eq : fiber x = (Finset.univ : Finset (ZMod p)).filter
        (fun y ↦ y ^ 2 + ((E.a₁ : ZMod p) * x + (E.a₃ : ZMod p)) * y +
          (-(x ^ 3 + (E.a₂ : ZMod p) * x ^ 2 + (E.a₄ : ZMod p) * x + (E.a₆ : ZMod p))) = 0) := by
      ext y
      constructor
      · intro hy
        have hy' : weierstrassEqModP E p (x, y) := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        unfold weierstrassEqModP at hy'
        linear_combination hy'
      · intro hy
        have hy' := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        unfold weierstrassEqModP
        linear_combination hy'
    rw [hf_eq]
    exact card_monic_quad_roots_le_two _ _
  unfold affineCardModP
  rw [hbi]
  calc ((Finset.univ : Finset (ZMod p)).biUnion
        (fun x ↦ (fiber x).image (fun y ↦ (x, y)))).card
      ≤ ∑ x ∈ (Finset.univ : Finset (ZMod p)), ((fiber x).image (fun y ↦ (x, y))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (ZMod p)), 2 :=
        Finset.sum_le_sum (fun x _ ↦ hfiber_le x)
    _ = 2 * p := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]

/-- **Universal Trace Bound (`weierstrassAp_abs_le_prime` & `weierstrassAp_abs_le_prime_add_one`):**
    For EVERY `E : WeierstrassCurve ℤ` and EVERY prime `p`, `|weierstrassAp E p| ≤ p`
    (and a fortiori `|weierstrassAp E p| ≤ p + 1`). -/
theorem weierstrassAp_abs_le_prime (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    |weierstrassAp E p| ≤ (p : ℤ) := by
  rw [weierstrassAp_eq_sub_affineCardModP E p, abs_le]
  have hle : (affineCardModP E p : ℤ) ≤ 2 * (p : ℤ) := by
    exact_mod_cast affineCardModP_le_two_mul_prime E p
  have hnn : (0 : ℤ) ≤ (affineCardModP E p : ℤ) := Nat.cast_nonneg _
  omega

theorem weierstrassAp_abs_le_prime_add_one (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    |weierstrassAp E p| ≤ (p : ℤ) + 1 :=
  (weierstrassAp_abs_le_prime E p).trans (by omega)

/-! ## Section 3. Local Euler Polynomials `localEulerPoly`, Prime-Power Telescoping, & `weierstrassAn` -/

/-- **Curve-Bound Local Euler Polynomial (`localEulerPoly`):**
    - Bad reduction `(E.Δ : ZMod p) = 0`: `1 - a_p(E) X` (`1 - X` split, `1 + X` non-split, `1` additive);
    - Good reduction `(E.Δ : ZMod p) ≠ 0`: `1 - a_p(E) X + p X^2`. -/
noncomputable def localEulerPoly (E : WeierstrassCurve ℤ) (p : ℕ) : Polynomial ℤ :=
  if (E.Δ : ZMod p) = 0 then
    1 - C (weierstrassAp E p) * X
  else
    1 - C (weierstrassAp E p) * X + C (p : ℤ) * X ^ 2

/-- Unified quadratic form of `localEulerPoly E p` with character `if (p : ℤ) ∣ E.Δ then 0 else p`. -/
theorem localEulerPoly_eq_unified (E : WeierstrassCurve ℤ) (p : ℕ) :
    localEulerPoly E p =
      1 - C (weierstrassAp E p) * X +
        C (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) * X ^ 2 := by
  unfold localEulerPoly
  by_cases hdvd : (p : ℤ) ∣ E.Δ
  · have hz : (E.Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd E.Δ p).mpr hdvd
    simp [hz, hdvd]
  · have hz : (E.Δ : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd E.Δ p).not.mpr hdvd
    simp [hz, hdvd]

theorem localEulerPoly_of_good (E : WeierstrassCurve ℤ) (p : ℕ)
    (hgood : ¬ ((p : ℤ) ∣ E.Δ)) :
    localEulerPoly E p = 1 - C (weierstrassAp E p) * X + C (p : ℤ) * X ^ 2 := by
  simp [localEulerPoly_eq_unified, hgood]

theorem localEulerPoly_of_bad (E : WeierstrassCurve ℤ) (p : ℕ)
    (hbad : (p : ℤ) ∣ E.Δ) :
    localEulerPoly E p = 1 - C (weierstrassAp E p) * X := by
  simp [localEulerPoly_eq_unified, hbad]

/-- Computable prime-power Euler recurrence `a_{p^k}(E)` for `k : ℕ`. -/
def weierstrassPrimePow (E : WeierstrassCurve ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => weierstrassAp E p
  | k + 2 =>
    weierstrassAp E p * weierstrassPrimePow E p (k + 1) -
      (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) * weierstrassPrimePow E p k

@[simp]
theorem weierstrassPrimePow_zero (E : WeierstrassCurve ℤ) (p : ℕ) :
    weierstrassPrimePow E p 0 = 1 := rfl

@[simp]
theorem weierstrassPrimePow_one (E : WeierstrassCurve ℤ) (p : ℕ) :
    weierstrassPrimePow E p 1 = weierstrassAp E p := rfl

theorem weierstrassPrimePow_succ_succ (E : WeierstrassCurve ℤ) (p k : ℕ) :
    weierstrassPrimePow E p (k + 2) =
      weierstrassAp E p * weierstrassPrimePow E p (k + 1) -
        (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) * weierstrassPrimePow E p k := rfl

/-- At a bad prime `(p : ℤ) ∣ E.Δ`, `weierstrassPrimePow E p k = (weierstrassAp E p) ^ k` for all `k`. -/
theorem weierstrassPrimePow_of_bad (E : WeierstrassCurve ℤ) (p : ℕ)
    (hbad : (p : ℤ) ∣ E.Δ) (k : ℕ) :
    weierstrassPrimePow E p k = (weierstrassAp E p) ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp
    · simp
    · simp only [weierstrassPrimePow_succ_succ, hbad, ↓reduceIte, zero_mul, sub_zero]
      rw [ih (m + 1) (by omega), ← pow_succ']

/-- **Multiplicative Dirichlet Coefficients (`weierstrassAn`):**
    `a_0(E) = 0`, `a_1(E) = 1`, `a_{p^k}(E) = weierstrassPrimePow E p k`, extended multiplicatively
    across the prime-power factorization `Nat.factorization`. -/
noncomputable def weierstrassAn (E : WeierstrassCurve ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else n.factorization.prod (fun p k ↦ weierstrassPrimePow E p k)

@[simp]
theorem weierstrassAn_zero (E : WeierstrassCurve ℤ) :
    weierstrassAn E 0 = 0 := rfl

@[simp]
theorem weierstrassAn_one (E : WeierstrassCurve ℤ) :
    weierstrassAn E 1 = 1 := by
  simp [weierstrassAn]

/-- Exact prime-power evaluation `weierstrassAn E (p ^ k) = weierstrassPrimePow E p k` for prime `p`. -/
theorem weierstrassAn_prime_pow (E : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weierstrassAn E (p ^ k) = weierstrassPrimePow E p k := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold weierstrassAn
  simp only [hne, ↓reduceIte, hp.factorization_pow]
  rw [Finsupp.prod_single_index]
  rfl

/-- `weierstrassAn E p = weierstrassAp E p` for every prime `p`. -/
theorem weierstrassAn_prime (E : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) :
    weierstrassAn E p = weierstrassAp E p := by
  simpa using weierstrassAn_prime_pow E hp 1

/-- Weight-2 Hecke / Euler prime-power recurrence on `weierstrassAn E (p ^ (k + 2))`. -/
theorem weierstrassAn_prime_pow_succ_succ (E : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    weierstrassAn E (p ^ (k + 2)) =
      weierstrassAp E p * weierstrassAn E (p ^ (k + 1)) -
        (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) * weierstrassAn E (p ^ k) := by
  rw [weierstrassAn_prime_pow E hp (k + 2), weierstrassAn_prime_pow E hp (k + 1),
    weierstrassAn_prime_pow E hp k, weierstrassPrimePow_succ_succ]

/-- **Coprime Multiplicativity (`weierstrassAn_mul_coprime`):**
    `Nat.Coprime m n → weierstrassAn E (m * n) = weierstrassAn E m * weierstrassAn E n`. -/
theorem weierstrassAn_mul_coprime (E : WeierstrassCurve ℤ) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    weierstrassAn E (m * n) = weierstrassAn E m * weierstrassAn E n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      unfold weierstrassAn
      simp only [hmn, hm, hn, ↓reduceIte]
      rw [Nat.factorization_mul_of_coprime hcop,
        Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

/-- **Exact Polynomial Telescoping Identity (`localEulerPoly_mul_partialSum_eq`):**
    For ALL `p, K : ℕ`, `(1 - a_p X + ε_p p X^2) * (∑_{k=0}^K a_{p^k} X^k)` telescopes cleanly to
    `1 - a_{p^{K+1}} X^{K+1} + ε_p p a_{p^K} X^{K+2}`! -/
theorem localEulerPoly_mul_partialSum_eq (E : WeierstrassCurve ℤ) (p K : ℕ) :
    localEulerPoly E p *
        (∑ k ∈ Finset.range (K + 1), C (weierstrassPrimePow E p k) * X ^ k) =
      1 - C (weierstrassPrimePow E p (K + 1)) * X ^ (K + 1) +
        C (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) *
          C (weierstrassPrimePow E p K) * X ^ (K + 2) := by
  rw [localEulerPoly_eq_unified]
  set a : ℤ := weierstrassAp E p
  set b : ℤ := if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)
  induction K with
  | zero =>
    rw [Finset.sum_range_one, zero_add, zero_add, weierstrassPrimePow_zero,
      weierstrassPrimePow_one, C_1]
    dsimp only [a]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec : weierstrassPrimePow E p (K + 2) =
        a * weierstrassPrimePow E p (K + 1) - b * weierstrassPrimePow E p K := rfl
    have hC : C (weierstrassPrimePow E p (K + 2)) =
        C a * C (weierstrassPrimePow E p (K + 1)) - C b * C (weierstrassPrimePow E p K) := by
      rw [hrec, C_sub, C_mul, C_mul]
    rw [hC]
    ring

/-- Prime-indexed `weierstrassAn E (p ^ k)` version of `localEulerPoly_mul_partialSum_eq`. -/
theorem localEulerPoly_mul_weierstrassAn_partialSum (E : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (K : ℕ) :
    localEulerPoly E p *
        (∑ k ∈ Finset.range (K + 1), C (weierstrassAn E (p ^ k)) * X ^ k) =
      1 - C (weierstrassAn E (p ^ (K + 1))) * X ^ (K + 1) +
        C (if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)) *
          C (weierstrassAn E (p ^ K)) * X ^ (K + 2) := by
  have hsum_eq : (∑ k ∈ Finset.range (K + 1), C (weierstrassAn E (p ^ k)) * X ^ k) =
      ∑ k ∈ Finset.range (K + 1), C (weierstrassPrimePow E p k) * X ^ k :=
    Finset.sum_congr rfl (fun k _ ↦ by rw [weierstrassAn_prime_pow E hp k])
  rw [hsum_eq, weierstrassAn_prime_pow E hp (K + 1), weierstrassAn_prime_pow E hp K]
  exact localEulerPoly_mul_partialSum_eq E p K

/-- **Exact Formal Power-Series Reciprocal (`localEulerPoly_mul_powerSeries_eq_one`):**
    In `PowerSeries ℤ`, `(localEulerPoly E p : PowerSeries ℤ) * PowerSeries.mk (weierstrassPrimePow E p) = 1`. -/
theorem localEulerPoly_mul_powerSeries_eq_one (E : WeierstrassCurve ℤ) (p : ℕ) :
    ((localEulerPoly E p : Polynomial ℤ) : PowerSeries ℤ) *
        PowerSeries.mk (weierstrassPrimePow E p) = 1 := by
  rw [localEulerPoly_eq_unified]
  set a : ℤ := weierstrassAp E p
  set b : ℤ := if (p : ℤ) ∣ E.Δ then (0 : ℤ) else (p : ℤ)
  set φ : PowerSeries ℤ := PowerSeries.mk (weierstrassPrimePow E p)
  have hcoe : ((1 - C a * X + C b * X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X +
        PowerSeries.C b * (PowerSeries.X * PowerSeries.X) := by
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C,
      Polynomial.coe_X, sq]
  rw [hcoe]
  ext n
  have hexp : (1 - PowerSeries.C a * PowerSeries.X +
        PowerSeries.C b * (PowerSeries.X * PowerSeries.X)) * φ =
      φ - PowerSeries.C a * (PowerSeries.X * φ) +
        PowerSeries.C b * (PowerSeries.X * (PowerSeries.X * φ)) := by ring
  rw [hexp, map_add, map_sub]
  rcases n with _ | _ | k
  · simp [φ, PowerSeries.coeff_one]
  · simp [φ, a, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  · have hk2 : k + 2 ≠ 0 := by omega
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, φ,
      PowerSeries.coeff_one, hk2, ↓reduceIte]
    have hrec : weierstrassPrimePow E p (k + 2) =
        a * weierstrassPrimePow E p (k + 1) - b * weierstrassPrimePow E p k := rfl
    rw [hrec]
    ring

/-! ## Section 4. Growth Bounds (`|a_n(E)| ≤ n ≤ n^2`) & Complex `LSeriesSummable` (`2 < s.re` & Hasse `3 / 2 < s.re`) -/

/-- Exact homogeneous geometric-sum solution `∑_{j=0}^k α^j β^{k-j}` to the two-term linear
    recurrence `c_0 = 1`, `c_1 = α + β`, `c_{k+2} = (α + β) c_{k+1} - (α β) c_k` in any `CommRing`. -/
theorem homogeneous_sum_eq_primePow {R : Type*} [CommRing R] (E : WeierstrassCurve ℤ)
    (p : ℕ) (hgood : ¬ ((p : ℤ) ∣ E.Δ)) (α β : R)
    (hsum : α + β = (weierstrassAp E p : R)) (hprod : α * β = (p : R)) (k : ℕ) :
    (weierstrassPrimePow E p k : R) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · simp
    · simp [Finset.sum_range_succ, ← hsum, add_comm]
    · simp only [weierstrassPrimePow_succ_succ, hgood, ↓reduceIte]
      push_cast
      rw [ih (m + 1) (by omega), ih m (by omega), ← hsum, ← hprod]
      have hα : α * (∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j)) =
          (∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j)) - β ^ (m + 2) := by
        rw [Finset.sum_range_succ' _ (m + 2), pow_zero, one_mul, Nat.sub_zero, add_sub_cancel_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
        rw [hsub, pow_succ']
        ring
      have hβ : β * (∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j)) =
          β ^ (m + 2) + (α * β) * (∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)) := by
        rw [Finset.sum_range_succ' _ (m + 1), pow_zero, one_mul, Nat.sub_zero, mul_add,
          Finset.mul_sum]
        have htail : (∑ j ∈ Finset.range (m + 1), β * (α ^ (j + 1) * β ^ (m + 1 - (j + 1)))) =
            (α * β) * (∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj ↦ ?_)
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, pow_succ']
          ring
        rw [htail, ← pow_succ']
        ring
      linear_combination hα + hβ

/-- **Hasse Prime-Power Bound (`weierstrassPrimePow_abs_le_of_sq_le_four_prime`):**
    Whenever `p` is prime and `(weierstrassAp E p) ^ 2 ≤ 4 * (p : ℤ)`,
    `|(weierstrassPrimePow E p k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k` for all `k : ℕ`. -/
theorem weierstrassPrimePow_abs_le_of_sq_le_four_prime (E : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (h_sq : (weierstrassAp E p) ^ 2 ≤ 4 * (p : ℤ)) (k : ℕ) :
    |(weierstrassPrimePow E p k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hbad : (p : ℤ) ∣ E.Δ
  · rw [weierstrassPrimePow_of_bad E p hbad k]
    have hbadZ : (E.Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd E.Δ p).mpr hbad
    have ha1 : |weierstrassAp E p| ≤ 1 := by
      rcases weierstrassAp_bad_trichotomy E p hbadZ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        rw [h] <;> norm_num
    have haR : |(weierstrassAp E p : ℝ)| ≤ 1 := by exact_mod_cast ha1
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_lt.le)
    push_cast
    rw [abs_pow]
    calc |(weierstrassAp E p : ℝ)| ^ k
        ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) haR k
      _ = 1 * 1 ^ k := by ring
      _ ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k :=
          mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (pow_le_pow_left₀ zero_le_one hsqrt1 k) (by positivity) (by positivity)
  · have hsqR : (weierstrassAp E p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
      have hcast : ((weierstrassAp E p ^ 2 : ℤ) : ℝ) ≤ ((4 * (p : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr h_sq
      simpa using hcast
    set a : ℝ := (weierstrassAp E p : ℝ)
    set d : ℝ := 4 * (p : ℝ) - a ^ 2
    have hd_nn : 0 ≤ d := by dsimp [d, a]; linarith
    let α : ℂ := ⟨a / 2, Real.sqrt d / 2⟩
    let β : ℂ := ⟨a / 2, -(Real.sqrt d / 2)⟩
    have hsum : α + β = (weierstrassAp E p : ℂ) := by
      apply Complex.ext <;> simp [α, β, a]
    have hsq_d : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd_nn
    have hprod : α * β = (p : ℂ) := by
      apply Complex.ext
      · simp only [α, β, Complex.mul_re, Complex.natCast_re]
        have hre : (a / 2) * (a / 2) - (Real.sqrt d / 2) * -(Real.sqrt d / 2) =
            (a ^ 2 + (Real.sqrt d) ^ 2) / 4 := by ring
        rw [hre, hsq_d]
        dsimp [d]
        ring
      · simp only [α, β, Complex.mul_im, Complex.natCast_im]
        ring
    have hnorm_α : ‖α‖ = Real.sqrt p := by
      have hsq_norm : ‖α‖ ^ 2 = (Real.sqrt p) ^ 2 := by
        rw [Complex.sq_norm, Real.sq_sqrt (Nat.cast_nonneg p)]
        simp only [Complex.normSq_mk, α]
        have hre : (a / 2) * (a / 2) + (Real.sqrt d / 2) * (Real.sqrt d / 2) =
            (a ^ 2 + (Real.sqrt d) ^ 2) / 4 := by ring
        rw [hre, hsq_d]
        dsimp [d]
        ring
      exact (sq_eq_sq₀ (norm_nonneg α) (Real.sqrt_nonneg p)).mp hsq_norm
    have hnorm_β : ‖β‖ = Real.sqrt p := by
      have hsq_norm : ‖β‖ ^ 2 = (Real.sqrt p) ^ 2 := by
        rw [Complex.sq_norm, Real.sq_sqrt (Nat.cast_nonneg p)]
        simp only [Complex.normSq_mk, β]
        have hre : (a / 2) * (a / 2) + -(Real.sqrt d / 2) * -(Real.sqrt d / 2) =
            (a ^ 2 + (Real.sqrt d) ^ 2) / 4 := by ring
        rw [hre, hsq_d]
        dsimp [d]
        ring
      exact (sq_eq_sq₀ (norm_nonneg β) (Real.sqrt_nonneg p)).mp hsq_norm
    have hhom := homogeneous_sum_eq_primePow E p hbad α β hsum hprod k
    have hnorm_eq : |(weierstrassPrimePow E p k : ℝ)| = ‖(weierstrassPrimePow E p k : ℂ)‖ := by
      rw [Complex.norm_intCast]
    rw [hnorm_eq, hhom]
    calc ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (k + 1), (Real.sqrt p) ^ k := by
          refine Finset.sum_congr rfl (fun j hj ↦ ?_)
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add,
            Nat.add_sub_of_le hj_le]
      _ = (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma sq_succ_le_three_pow {k : ℕ} (hk : 2 ≤ k) : (k + 1) ^ 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 2) ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc (m + 2) ^ 2 ≤ 3 * (m + 1) ^ 2 := hstep
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by rw [pow_succ']

private lemma sq_succ_le_two_pow {k : ℕ} (hk : 6 ≤ k) : (k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
    calc (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- **Unconditional Prime-Power Bound (`weierstrassPrimePow_abs_le_pow`):**
    For EVERY `E : WeierstrassCurve ℤ`, prime `p`, and `k : ℕ`,
    `|weierstrassPrimePow E p k| ≤ (p : ℤ) ^ k`. -/
theorem weierstrassPrimePow_abs_le_pow (E : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    |weierstrassPrimePow E p k| ≤ (p : ℤ) ^ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha_le : |weierstrassAp E p| ≤ (p : ℤ) := weierstrassAp_abs_le_prime E p
  by_cases hbad : (p : ℤ) ∣ E.Δ
  · rw [weierstrassPrimePow_of_bad E p hbad k, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha_le k
  · by_cases h_sq : (weierstrassAp E p) ^ 2 ≤ 4 * (p : ℤ)
    · rcases k with _ | _ | m
      · simp
      · simpa using ha_le
      · set K := m + 2
        have hK2 : 2 ≤ K := by omega
        have hbd := weierstrassPrimePow_abs_le_of_sq_le_four_prime E hp h_sq K
        by_cases hp3 : 3 ≤ p
        · have h3pow : (K + 1) ^ 2 ≤ p ^ K :=
            (sq_succ_le_three_pow hK2).trans (Nat.pow_le_pow_left hp3 K)
          have hsqR : ((K + 1 : ℝ) * (Real.sqrt p) ^ K) ^ 2 ≤ ((p : ℝ) ^ K) ^ 2 := by
            have h1 : ((K + 1 : ℝ) * (Real.sqrt p) ^ K) ^ 2 =
                (((K + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ K := by
              rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
              push_cast; rfl
            rw [h1, sq ((p : ℝ) ^ K)]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3pow) (by positivity)
          have hleR : |(weierstrassPrimePow E p K : ℝ)| ≤ (p : ℝ) ^ K :=
            hbd.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hsqR)
          exact_mod_cast hleR
        · have hp2_le : 2 ≤ p := hp.two_le
          have hp_eq2 : p = 2 := by omega
          subst hp_eq2
          by_cases hK6 : 6 ≤ K
          · have h2pow : (K + 1) ^ 2 ≤ 2 ^ K := sq_succ_le_two_pow hK6
            have hsqR : ((K + 1 : ℝ) * (Real.sqrt (2 : ℕ)) ^ K) ^ 2 ≤ (((2 : ℕ) : ℝ) ^ K) ^ 2 := by
              have h1 : ((K + 1 : ℝ) * (Real.sqrt (2 : ℕ)) ^ K) ^ 2 =
                  (((K + 1) ^ 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ K := by
                rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul,
                  Real.sq_sqrt (Nat.cast_nonneg 2)]
                push_cast; rfl
              rw [h1, sq (((2 : ℕ) : ℝ) ^ K)]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2pow) (by positivity)
            have hleR : |(weierstrassPrimePow E 2 K : ℝ)| ≤ ((2 : ℕ) : ℝ) ^ K :=
              hbd.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hsqR)
            exact_mod_cast hleR
          · have ha_lu : -2 ≤ weierstrassAp E 2 ∧ weierstrassAp E 2 ≤ 2 := abs_le.mp ha_le
            obtain ⟨ha_lo, ha_hi⟩ := ha_lu
            have hK_lt : K < 6 := by omega
            interval_cases K <;>
              simp only [weierstrassPrimePow, hbad, ↓reduceIte] <;>
              (set a2 := weierstrassAp E 2; interval_cases a2 <;> norm_num)
    · push Not at h_sq
      have hgt : 4 * (p : ℝ) < (weierstrassAp E p : ℝ) ^ 2 := by
        have hcast : ((4 * (p : ℤ) : ℤ) : ℝ) < ((weierstrassAp E p ^ 2 : ℤ) : ℝ) :=
          Int.cast_lt.mpr h_sq
        simpa using hcast
      have haR_le0 : |(weierstrassAp E p : ℝ)| ≤ (p : ℝ) := by
        have hcast : ((|weierstrassAp E p| : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) :=
          Int.cast_le.mpr ha_le
        simpa using hcast
      set a : ℝ := (weierstrassAp E p : ℝ)
      set D : ℝ := a ^ 2 - 4 * (p : ℝ)
      have hD_nn : 0 ≤ D := by dsimp [D, a]; linarith
      let α : ℝ := (a + Real.sqrt D) / 2
      let β : ℝ := (a - Real.sqrt D) / 2
      have hsum : α + β = a := by dsimp [α, β]; ring
      have hprod : α * β = (p : ℝ) := by
        dsimp [α, β]
        have h1 : ((a + Real.sqrt D) / 2) * ((a - Real.sqrt D) / 2) =
            (a ^ 2 - (Real.sqrt D) ^ 2) / 4 := by ring
        rw [h1, Real.sq_sqrt hD_nn]
        dsimp [D]; ring
      have habs_prod : |α| * |β| = α * β := by
        rw [← abs_mul, abs_of_nonneg (by rw [hprod]; exact Nat.cast_nonneg p)]
      have habs_sum_sq : (|α| + |β|) ^ 2 = |a| ^ 2 := by
        calc (|α| + |β|) ^ 2 = |α| ^ 2 + 2 * (|α| * |β|) + |β| ^ 2 := by ring
          _ = α ^ 2 + 2 * (α * β) + β ^ 2 := by rw [sq_abs, sq_abs, habs_prod]
          _ = (α + β) ^ 2 := by ring
          _ = |a| ^ 2 := by rw [hsum, sq_abs]
      have habs_sum : |α| + |β| = |a| :=
        (sq_eq_sq₀ (by positivity) (abs_nonneg a)).mp habs_sum_sq
      have haR_le : |a| ≤ (p : ℝ) := haR_le0
      have hhom := homogeneous_sum_eq_primePow (R := ℝ) E p hbad α β hsum hprod k
      have hleR : |(weierstrassPrimePow E p k : ℝ)| ≤ (p : ℝ) ^ k := by
        rw [hhom]
        calc |∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)|
            ≤ ∑ j ∈ Finset.range (k + 1), |α ^ j * β ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range (k + 1), |α| ^ j * |β| ^ (k - j) := by
              refine Finset.sum_congr rfl (fun j _ ↦ ?_)
              rw [abs_mul, abs_pow, abs_pow]
          _ ≤ ∑ j ∈ Finset.range (k + 1), |α| ^ j * |β| ^ (k - j) * (k.choose j : ℝ) := by
              refine Finset.sum_le_sum (fun j hj ↦ ?_)
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hc_pos : (1 : ℝ) ≤ (k.choose j : ℝ) := by
                exact_mod_cast Nat.choose_pos hj_le
              exact le_mul_of_one_le_right (by positivity) hc_pos
          _ = (|α| + |β|) ^ k := (add_pow |α| |β| k).symm
          _ = |a| ^ k := by rw [habs_sum]
          _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg a) haR_le k
      exact_mod_cast hleR

/-- **Unconditional Linear Growth Bound (`weierstrassAn_abs_le_self`):**
    For EVERY `E : WeierstrassCurve ℤ` and EVERY `n : ℕ`, `|weierstrassAn E n| ≤ n`! -/
theorem weierstrassAn_abs_le_self (E : WeierstrassCurve ℤ) (n : ℕ) :
    |weierstrassAn E n| ≤ (n : ℤ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _hk =>
    rw [weierstrassAn_prime_pow E hp k, Nat.cast_pow]
    exact weierstrassPrimePow_abs_le_pow E hp k
  | zero => simp
  | one => simp
  | coprime a b _ha _hb hcop iha ihb =>
    rw [weierstrassAn_mul_coprime E hcop, abs_mul, Nat.cast_mul]
    exact mul_le_mul iha ihb (abs_nonneg _) (Nat.cast_nonneg a)

/-- Polynomial growth bound `|(weierstrassAn E n : ℝ)| ≤ (n : ℝ) ^ 2` for every `n : ℕ`. -/
theorem weierstrassAn_real_abs_le_sq (E : WeierstrassCurve ℤ) (n : ℕ) :
    |(weierstrassAn E n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have h1 : |(weierstrassAn E n : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast weierstrassAn_abs_le_self E n
  refine h1.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith

/-- Curve-bound Dirichlet `L`-series `L(E, s) = LSeries (fun n ↦ (weierstrassAn E n : ℂ)) s` on
    its half-plane of convergence. -/
noncomputable def weierstrassLSeries (E : WeierstrassCurve ℤ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (weierstrassAn E n : ℂ)) s

theorem weierstrassLSeries_eq_tsum (E : WeierstrassCurve ℤ) (s : ℂ) :
    weierstrassLSeries E s = ∑' n : ℕ, (weierstrassAn E n : ℂ) / (n : ℂ) ^ s :=
  LSeries_def₀ (by simp) s

/-- **Unconditional Complex `LSeriesSummable` & `Summable` on `2 < s.re`
    (`weierstrassLSeriesSummable_of_two_lt_re`):**
    Proved for EVERY `E : WeierstrassCurve ℤ` without assuming Hasse's theorem! -/
theorem weierstrassLSeriesSummable_of_two_lt_re (E : WeierstrassCurve ℤ) {s : ℂ}
    (hs : (2 : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ (weierstrassAn E n : ℂ)) s ∧
    Summable (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) := by
  have hL : LSeriesSummable (fun n ↦ (weierstrassAn E n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn ↦ ?_⟩
    have h1 : ‖(weierstrassAn E n : ℂ)‖ ≤ (n : ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast weierstrassAn_abs_le_self E n
    have hrpow : (1 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1) = (n : ℝ) := by
      rw [one_mul, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
    rwa [hrpow]
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  have hS : Summable (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) := by
    have heq : (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) =
        LSeries.term (fun n ↦ (weierstrassAn E n : ℂ)) s := by
      ext n
      exact (LSeries.term_of_ne_zero' hs_ne (fun m ↦ (weierstrassAn E m : ℂ)) n).symm
    rwa [heq]
  exact ⟨hL, hS⟩

/-- Corollary on `3 < s.re`. -/
theorem weierstrassLSeriesSummable_of_three_lt_re (E : WeierstrassCurve ℤ) {s : ℂ}
    (hs : (3 : ℝ) < s.re) :
    LSeriesSummable (fun n ↦ (weierstrassAn E n : ℂ)) s ∧
    Summable (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) :=
  weierstrassLSeriesSummable_of_two_lt_re E (by linarith)

private lemma prime_pow_le_card_divisorsAntidiagonal {p : ℕ} (hp : p.Prime) (k : ℕ) :
    k + 1 ≤ ((p ^ k).divisorsAntidiagonal).card := by
  let f : ℕ → ℕ × ℕ := fun j ↦ (p ^ j, p ^ (k - j))
  have hmaps : Set.MapsTo f (Finset.range (k + 1)) ((p ^ k).divisorsAntidiagonal) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal]
    exact ⟨by dsimp [f]; rw [← pow_add, Nat.add_sub_of_le hj_le], pow_ne_zero k hp.ne_zero⟩
  have hinj : Set.InjOn f (Finset.range (k + 1)) := by
    intro i _ j _ hij
    exact Nat.pow_right_injective hp.one_lt (congrArg Prod.fst hij)
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn f hmaps hinj

private lemma mul_card_divisorsAntidiagonal_le_of_coprime {a b : ℕ}
    (hcop : Nat.Coprime a b) :
    a.divisorsAntidiagonal.card * b.divisorsAntidiagonal.card ≤
      (a * b).divisorsAntidiagonal.card := by
  let S := a.divisorsAntidiagonal ×ˢ b.divisorsAntidiagonal
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun uv ↦ (uv.1.1 * uv.2.1, uv.1.2 * uv.2.2)
  have hmaps : Set.MapsTo g S ((a * b).divisorsAntidiagonal) := by
    rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ huv
    rw [Finset.mem_coe] at huv ⊢
    obtain ⟨huv1, huv2⟩ := Finset.mem_product.mp huv
    obtain ⟨hu, ha0⟩ := Nat.mem_divisorsAntidiagonal.mp huv1
    obtain ⟨hv, hb0⟩ := Nat.mem_divisorsAntidiagonal.mp huv2
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by dsimp [g]; linear_combination b * hu + u₁ * u₂ * hv, mul_ne_zero ha0 hb0⟩
  have hinj : Set.InjOn g S := by
    rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ huv ⟨⟨u₁', u₂'⟩, ⟨v₁', v₂'⟩⟩ huv' hge
    rw [Finset.mem_coe] at huv huv'
    obtain ⟨huv1, huv2⟩ := Finset.mem_product.mp huv
    obtain ⟨huv1', huv2'⟩ := Finset.mem_product.mp huv'
    obtain ⟨hu, ha0⟩ := Nat.mem_divisorsAntidiagonal.mp huv1
    obtain ⟨hv, hb0⟩ := Nat.mem_divisorsAntidiagonal.mp huv2
    obtain ⟨hu', _ha0'⟩ := Nat.mem_divisorsAntidiagonal.mp huv1'
    obtain ⟨hv', _hb0'⟩ := Nat.mem_divisorsAntidiagonal.mp huv2'
    have hg1 : u₁ * v₁ = u₁' * v₁' := congrArg Prod.fst hge
    have hg2 : u₂ * v₂ = u₂' * v₂' := congrArg Prod.snd hge
    have hcop_v1_u2 : Nat.Coprime v₁ u₂ :=
      (hcop.symm.coprime_dvd_left ⟨v₂, hv.symm⟩).coprime_dvd_right ⟨u₁, by linarith⟩
    have hcop_v1'_u2' : Nat.Coprime v₁' u₂' :=
      (hcop.symm.coprime_dvd_left ⟨v₂', hv'.symm⟩).coprime_dvd_right ⟨u₁', by linarith⟩
    have hgcd1 : Nat.gcd (u₁ * v₁) a = u₁ := by
      rw [← hu, Nat.gcd_mul_left, hcop_v1_u2.gcd_eq_one, mul_one]
    have hgcd1' : Nat.gcd (u₁' * v₁') a = u₁' := by
      rw [← hu', Nat.gcd_mul_left, hcop_v1'_u2'.gcd_eq_one, mul_one]
    have hu1_eq : u₁ = u₁' := by rw [← hgcd1, hg1, hgcd1']
    subst hu1_eq
    have hu1_pos : 0 < u₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hu.symm ▸ ha0))
    have hv1_eq : v₁ = v₁' := Nat.mul_left_cancel hu1_pos hg1
    subst hv1_eq
    have hu2_eq : u₂ = u₂' := Nat.mul_left_cancel hu1_pos (hu.trans hu'.symm)
    subst hu2_eq
    have hv1_pos : 0 < v₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hv.symm ▸ hb0))
    have hv2_eq : v₂ = v₂' := Nat.mul_left_cancel hv1_pos (hv.trans hv'.symm)
    subst hv2_eq
    rfl
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rwa [Finset.card_product] at hcard

/-- **Deligne / Hasse–Weil Ramanujan Divisor Bound & Convergence on `3 / 2 < s.re`
    (`weierstrassLSeriesSummable_of_hasse`):**
    Under Hasse's bound `∀ p, p.Prime → |(weierstrassAp E p : ℝ)| ≤ 2 * Real.sqrt p`,
    `|(weierstrassAn E n : ℝ)| ≤ d(n) * √n` for all `n ≥ 1`, and `weierstrassLSeries E s` converges
    absolutely for ALL `3 / 2 < s.re`! -/
theorem weierstrassLSeriesSummable_of_hasse (E : WeierstrassCurve ℤ)
    (h_hasse : ∀ p : ℕ, p.Prime → |(weierstrassAp E p : ℝ)| ≤ 2 * Real.sqrt p) :
    (∀ n : ℕ, n ≠ 0 →
      |(weierstrassAn E n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * Real.sqrt n) ∧
    (∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      LSeriesSummable (fun n ↦ (weierstrassAn E n : ℂ)) s ∧
      Summable (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s)) := by
  have hsq_all : ∀ p : ℕ, p.Prime → (weierstrassAp E p) ^ 2 ≤ 4 * (p : ℤ) := fun p hp ↦ by
    have hh := h_hasse p hp
    have hsqR : (weierstrassAp E p : ℝ) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at hsqR
    have hsqR' : (weierstrassAp E p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by linarith
    exact_mod_cast hsqR'
  have hdiv_bd : ∀ n : ℕ, n ≠ 0 →
      |(weierstrassAn E n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * Real.sqrt n := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp _hk =>
      intro _hne
      rw [weierstrassAn_prime_pow E hp k]
      have hpk := weierstrassPrimePow_abs_le_of_sq_le_four_prime E hp (hsq_all p hp) k
      have hk_le : (k + 1 : ℝ) ≤ (((p ^ k).divisorsAntidiagonal).card : ℝ) := by
        exact_mod_cast prime_pow_le_card_divisorsAntidiagonal hp k
      have hsqrt_pow : (Real.sqrt p) ^ k = Real.sqrt ((p ^ k : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p),
          Real.sq_sqrt (by positivity)]
      rw [← hsqrt_pow]
      exact hpk.trans (mul_le_mul_of_nonneg_right hk_le (by positivity))
    | zero => intro h0; exact (h0 rfl).elim
    | one =>
      intro _
      have hd1 : (1 : ℕ).divisorsAntidiagonal.card = 1 := by decide
      rw [hd1]
      simp
    | coprime a b ha1 hb1 hcop iha ihb =>
      intro _hne
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [weierstrassAn_mul_coprime E hcop, Int.cast_mul, abs_mul]
      have hprod_le : (a.divisorsAntidiagonal.card : ℝ) * (b.divisorsAntidiagonal.card : ℝ) ≤
          ((a * b).divisorsAntidiagonal.card : ℝ) := by
        exact_mod_cast mul_card_divisorsAntidiagonal_le_of_coprime hcop
      calc |(weierstrassAn E a : ℝ)| * |(weierstrassAn E b : ℝ)|
          ≤ ((a.divisorsAntidiagonal.card : ℝ) * Real.sqrt a) *
              ((b.divisorsAntidiagonal.card : ℝ) * Real.sqrt b) :=
            mul_le_mul (iha ha0) (ihb hb0) (abs_nonneg _) (by positivity)
        _ = ((a.divisorsAntidiagonal.card : ℝ) * (b.divisorsAntidiagonal.card : ℝ)) *
              Real.sqrt ((a * b : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
            ring
        _ ≤ ((a * b).divisorsAntidiagonal.card : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)
  refine ⟨hdiv_bd, fun s hs ↦ ?_⟩
  let g : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((Real.sqrt n : ℝ) : ℂ)
  have hg_sum : LSeriesSummable g s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [g, hn, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      one_mul]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  have hconv_sum : LSeriesSummable (g ⍟ g) s := hg_sum.convolution hg_sum
  have hconv_val : ∀ n : ℕ, n ≠ 0 →
      ‖(g ⍟ g) n‖ = (n.divisorsAntidiagonal.card : ℝ) * Real.sqrt n := fun n hn ↦ by
    rw [LSeries.convolution_def]
    dsimp only
    have hsum_eq : (∑ ab ∈ n.divisorsAntidiagonal, g ab.1 * g ab.2) =
        (((n.divisorsAntidiagonal.card : ℝ) * Real.sqrt n : ℝ) : ℂ) := by
      have hterm : ∀ ab ∈ n.divisorsAntidiagonal,
          g ab.1 * g ab.2 = ((Real.sqrt n : ℝ) : ℂ) := fun ab hab ↦ by
        obtain ⟨hab1, hab2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hab
        have hmul : ab.1 * ab.2 = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        simp only [g, hab1, hab2, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg ab.1), ← Nat.cast_mul, hmul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hL : LSeriesSummable (fun n ↦ (weierstrassAn E n : ℂ)) s := by
    rw [LSeriesSummable, ← summable_norm_iff] at hconv_sum ⊢
    refine hconv_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    apply LSeries.norm_term_le
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hconv_val n hn, Complex.norm_intCast]
      exact hdiv_bd n hn
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  have hS : Summable (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) := by
    have heq : (fun n : ℕ ↦ (weierstrassAn E n : ℂ) / (n : ℂ) ^ s) =
        LSeries.term (fun n ↦ (weierstrassAn E n : ℂ)) s := by
      ext n
      exact (LSeries.term_of_ne_zero' hs_ne (fun m ↦ (weierstrassAn E m : ℂ)) n).symm
    rwa [heq]
  exact ⟨hL, hS⟩

/-- Explicit singular nodal curve `nodalSplitCurve : y^2 = x^3 + x^2` (`Δ = 0`), unconditionally
    witnessing non-vacuity of the hypothesis `∀ p, p.Prime → |(weierstrassAp E p : ℝ)| ≤ 2 * √p`. -/
def nodalSplitCurve : WeierstrassCurve ℤ := ⟨0, 1, 0, 0, 0⟩

theorem nodalSplitCurve_satisfies_hasse :
    nodalSplitCurve.Δ = 0 ∧
    ∀ p : ℕ, p.Prime → |(weierstrassAp nodalSplitCurve p : ℝ)| ≤ 2 * Real.sqrt p := by
  have hΔ : nodalSplitCurve.Δ = 0 := by
    simp [nodalSplitCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  refine ⟨hΔ, fun p hp ↦ ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hbadZ : (nodalSplitCurve.Δ : ZMod p) = 0 := by rw [hΔ, Int.cast_zero]
  have ha1 : |weierstrassAp nodalSplitCurve p| ≤ 1 := by
    rcases weierstrassAp_bad_trichotomy nodalSplitCurve p hbadZ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rw [h] <;> norm_num
  have haR : |(weierstrassAp nodalSplitCurve p : ℝ)| ≤ 1 := by exact_mod_cast ha1
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_lt.le)
  linarith

/-! ## Section 5. Kernel-Verified (`decide +kernel`) Good & Bad Prime Benchmarks & Controls -/

/-- LMFDB `37a1`: `y^2 + y = x^3 - x`, minimal elliptic curve of prime conductor `37`, rank `1`,
    with NON-SPLIT multiplicative reduction at `p = 37` (`a_37 = -1`). -/
def curve37a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

/-- LMFDB `27a1`: `y^2 + y = x^3 - 7`, CM elliptic curve of conductor `27` (`Δ = -19683 = -3^9`),
    with CUSPIDAL ADDITIVE reduction at `p = 3` (`a_3 = 0`). -/
def curve27a1 : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, -7⟩

theorem curve37a1_Δ : curve37a1.Δ = 37 := by
  simp only [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem curve27a1_Δ : curve27a1.Δ = -19683 := by
  simp only [curve27a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- **Kernel-Verified Good-Prime Traces on `curve389a1` (`curve389a1_good_primes_kernel`):**
    Exact mod-`p` smooth affine counts and Frobenius traces `a_2 = -2`, `a_3 = -2`, `a_5 = -3`,
    `a_7 = -5`, `a_11 = -4` on `curve389a1` (`y^2 + y = x^3 + x^2 - 2x`, `Δ = 389`). -/
theorem curve389a1_good_primes_kernel :
    nonsingularAffineCard curve389a1 2 = 4 ∧
    nonsingularAffineCard curve389a1 3 = 5 ∧
    nonsingularAffineCard curve389a1 5 = 8 ∧
    nonsingularAffineCard curve389a1 7 = 12 ∧
    nonsingularAffineCard curve389a1 11 = 15 ∧
    weierstrassAp curve389a1 2 = -2 ∧
    weierstrassAp curve389a1 3 = -2 ∧
    weierstrassAp curve389a1 5 = -3 ∧
    weierstrassAp curve389a1 7 = -5 ∧
    weierstrassAp curve389a1 11 = -4 := by
  decide +kernel

/-- Kernel-verified split-node witness `(299, 194)` with distinct slopes `148, 241` on `curve389a1` mod `389`. -/
theorem curve389a1_mod389_split_node_witness :
    (curve389a1.Δ : ZMod 389) = 0 ∧
    (weierstrassEqModP curve389a1 389 (299, 194) ∧
      ¬ weierstrassNonsingDerivModP curve389a1 389 (299, 194)) ∧
    tangentQuadModP curve389a1 389 299 148 = 0 ∧
    tangentQuadModP curve389a1 389 299 241 = 0 ∧
    (148 : ZMod 389) ≠ 241 := by
  decide +kernel

/-- **Bad-Prime `p = 389` Theorem & Incomplete-Product Refutation on `curve389a1`
    (`curve389a1_bad_prime_389_and_foil_refutation`):**
    At `p = 389`, `curve389a1` has split multiplicative reduction (`#E_ns(𝔽_389) = 388`,
    `weierstrassAp curve389a1 389 = 1`, degree-1 `localEulerPoly curve389a1 389 = 1 - X`),
    explicitly refuting BOTH:
    1. Incomplete Euler product dropping `p = 389` (`localEulerPoly ≠ 1`, `a_389 = 1 ≠ 0`);
    2. Naive degree-2 good-prime factor `1 - a_389 X + 389 X^2` at `p = 389`! -/
theorem curve389a1_bad_prime_389_and_foil_refutation :
    nonsingularAffineCard curve389a1 389 = 387 ∧
    smoothPointCardModP curve389a1 389 = 388 ∧
    weierstrassAp curve389a1 389 = 1 ∧
    weierstrassAn curve389a1 389 = 1 ∧
    weierstrassAn curve389a1 (389 ^ 2) = 1 ∧
    localEulerPoly curve389a1 389 = 1 - X ∧
    localEulerPoly curve389a1 389 ≠ 1 ∧
    localEulerPoly curve389a1 389 ≠
      1 - C (weierstrassAp curve389a1 389) * X + C (389 : ℤ) * X ^ 2 := by
  have hp389 : Nat.Prime 389 := by norm_num
  let _ : Fact (Nat.Prime 389) := ⟨hp389⟩
  obtain ⟨hbadZ, hsing, ht1, ht2, hne⟩ := curve389a1_mod389_split_node_witness
  obtain ⟨hns, hsp, _haff, hap⟩ :=
    weierstrassAp_of_split_node_cert curve389a1 389 hbadZ hsing ht1 ht2 hne
  have hdvd389 : (389 : ℤ) ∣ curve389a1.Δ := by rw [curve389a1_Δ]
  have han1 : weierstrassAn curve389a1 389 = 1 := by
    rw [weierstrassAn_prime curve389a1 hp389, hap]
  have han2 : weierstrassAn curve389a1 (389 ^ 2) = 1 := by
    rw [weierstrassAn_prime_pow curve389a1 hp389 2, weierstrassPrimePow_of_bad _ _ hdvd389, hap,
      one_pow]
  have hpoly : localEulerPoly curve389a1 389 = 1 - X := by
    rw [localEulerPoly_of_bad curve389a1 389 hdvd389, hap, C_1, one_mul]
  have hne_one : localEulerPoly curve389a1 389 ≠ 1 := by
    rw [hpoly]
    intro heq
    have hc1 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) heq
    simp at hc1
  have hne_deg2 : localEulerPoly curve389a1 389 ≠
      1 - C (weierstrassAp curve389a1 389) * X + C (389 : ℤ) * X ^ 2 := by
    rw [hpoly, hap, C_1, one_mul]
    intro heq
    have hc2 := congrArg (fun P : Polynomial ℤ ↦ P.coeff 2) heq
    simp at hc2
  exact ⟨hns, hsp, hap, han1, han2, hpoly, hne_one, hne_deg2⟩

/-- **Kernel-Verified Good & Bad Primes on `curve11a1` (`curve11a1_good_and_bad_primes_kernel`):**
    Exact `decide +kernel` evaluation on `curve11a1` (`y^2 + y = x^3 - x^2 - 10x - 20`, `Δ = -11^5`):
    `a_2 = -2`, `a_3 = -1`, `a_5 = 1`, `a_7 = -2`, AND bad prime `a_11 = 1` (split multiplicative,
    `nonsingularAffineCard = 9 ≠ 10 = affineCardModP`, unique node `(5, 5)`). -/
theorem curve11a1_good_and_bad_primes_kernel :
    weierstrassAp curve11a1 2 = -2 ∧
    weierstrassAp curve11a1 3 = -1 ∧
    weierstrassAp curve11a1 5 = 1 ∧
    weierstrassAp curve11a1 7 = -2 ∧
    weierstrassAp curve11a1 11 = 1 ∧
    nonsingularAffineCard curve11a1 11 = 9 ∧
    smoothPointCardModP curve11a1 11 = 10 ∧
    affineCardModP curve11a1 11 = 10 := by
  decide +kernel

/-- Local Euler polynomial & modular `q`-expansion match on `curve11a1` (`a_4 = 2`, `a_6 = 2`,
    `a_11 = 1`, `a_22 = -2`, `a_121 = 1`, `localEulerPoly curve11a1 11 = 1 - X`). -/
theorem curve11a1_euler_poly_and_an_benchmarks :
    localEulerPoly curve11a1 11 = 1 - X ∧
    weierstrassAn curve11a1 2 = -2 ∧
    weierstrassAn curve11a1 3 = -1 ∧
    weierstrassAn curve11a1 4 = 2 ∧
    weierstrassAn curve11a1 5 = 1 ∧
    weierstrassAn curve11a1 6 = 2 ∧
    weierstrassAn curve11a1 11 = 1 ∧
    weierstrassAn curve11a1 22 = -2 ∧
    weierstrassAn curve11a1 121 = 1 := by
  have hk := curve11a1_good_and_bad_primes_kernel
  have hdvd11 : (11 : ℤ) ∣ curve11a1.Δ := by rw [curve11a1_Δ]; decide
  have hpoly11 : localEulerPoly curve11a1 11 = 1 - X := by
    rw [localEulerPoly_of_bad curve11a1 11 hdvd11, hk.2.2.2.2.1, C_1, one_mul]
  have ha2 : weierstrassAn curve11a1 2 = -2 :=
    (weierstrassAn_prime curve11a1 Nat.prime_two).trans hk.1
  have ha3 : weierstrassAn curve11a1 3 = -1 :=
    (weierstrassAn_prime curve11a1 Nat.prime_three).trans hk.2.1
  have ha4 : weierstrassAn curve11a1 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, weierstrassAn_prime_pow curve11a1 Nat.prime_two 2]
    have hndvd2 : ¬ ((2 : ℤ) ∣ curve11a1.Δ) := by rw [curve11a1_Δ]; decide
    simp [weierstrassPrimePow, hndvd2, hk.1]
  have ha5 : weierstrassAn curve11a1 5 = 1 :=
    (weierstrassAn_prime curve11a1 Nat.prime_five).trans hk.2.2.1
  have ha6 : weierstrassAn curve11a1 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, weierstrassAn_mul_coprime curve11a1 (by decide), ha2, ha3]
    norm_num
  have ha11 : weierstrassAn curve11a1 11 = 1 :=
    (weierstrassAn_prime curve11a1 (by decide)).trans hk.2.2.2.2.1
  have ha22 : weierstrassAn curve11a1 22 = -2 := by
    rw [show (22 : ℕ) = 2 * 11 by rfl, weierstrassAn_mul_coprime curve11a1 (by decide), ha2, ha11]
    norm_num
  have ha121 : weierstrassAn curve11a1 121 = 1 := by
    rw [show (121 : ℕ) = 11 ^ 2 by rfl, weierstrassAn_prime_pow curve11a1 (by decide) 2,
      weierstrassPrimePow_of_bad _ _ hdvd11, hk.2.2.2.2.1, one_pow]
  exact ⟨hpoly11, ha2, ha3, ha4, ha5, ha6, ha11, ha22, ha121⟩

/-- Kernel-verified non-split node witness `(5, 18)` with no `𝔽_37` tangent slopes on `curve37a1`. -/
theorem curve37a1_mod37_nonsplit_node_witness :
    (curve37a1.Δ : ZMod 37) = 0 ∧
    (weierstrassEqModP curve37a1 37 (5, 18) ∧
      ¬ weierstrassNonsingDerivModP curve37a1 37 (5, 18)) ∧
    (∀ t : ZMod 37, tangentQuadModP curve37a1 37 5 t ≠ 0) := by
  decide +kernel

/-- Kernel-verified cuspidal additive evaluation on `curve27a1` at `p = 3`. -/
theorem curve27a1_mod3_cusp_kernel :
    smoothPointCardModP curve27a1 3 = 3 ∧ weierstrassAp curve27a1 3 = 0 := by
  decide +kernel

/-- **Non-Split Multiplicative & Cuspidal Additive Bad-Prime Benchmarks
    (`nonsplit_37a1_and_additive_27a1_bad_prime_benchmarks`):**
    1. `curve37a1` at bad prime `p = 37`: `#E_ns(𝔽_37) = 38 = 37 + 1`, `weierstrassAp curve37a1 37 = -1`,
       and `localEulerPoly curve37a1 37 = 1 + X` (non-split multiplicative);
    2. `curve27a1` at bad prime `p = 3`: `#E_ns(𝔽_3) = 3`, `weierstrassAp curve27a1 3 = 0`,
       and `localEulerPoly curve27a1 3 = 1` (cuspidal additive). -/
theorem nonsplit_37a1_and_additive_27a1_bad_prime_benchmarks :
    smoothPointCardModP curve37a1 37 = 38 ∧
    weierstrassAp curve37a1 37 = -1 ∧
    localEulerPoly curve37a1 37 = 1 + X ∧
    smoothPointCardModP curve27a1 3 = 3 ∧
    weierstrassAp curve27a1 3 = 0 ∧
    localEulerPoly curve27a1 3 = 1 := by
  have hp37 : Nat.Prime 37 := by norm_num
  let _ : Fact (Nat.Prime 37) := ⟨hp37⟩
  obtain ⟨hbad37, hsing37, hnoroot37⟩ := curve37a1_mod37_nonsplit_node_witness
  obtain ⟨_hns37, hsp37, _haff37, hap37⟩ :=
    weierstrassAp_of_nonsplit_node_cert curve37a1 37 hbad37 hsing37 hnoroot37
  have hdvd37 : (37 : ℤ) ∣ curve37a1.Δ := by rw [curve37a1_Δ]
  have hpoly37 : localEulerPoly curve37a1 37 = 1 + X := by
    rw [localEulerPoly_of_bad curve37a1 37 hdvd37, hap37]
    simp
  have hk27 := curve27a1_mod3_cusp_kernel
  have hdvd3 : (3 : ℤ) ∣ curve27a1.Δ := by rw [curve27a1_Δ]; decide
  have hpoly27 : localEulerPoly curve27a1 3 = 1 := by
    rw [localEulerPoly_of_bad curve27a1 3 hdvd3, hk27.2, C_0, zero_mul, sub_zero]
  exact ⟨hsp37, hap37, hpoly37, hk27.1, hk27.2, hpoly27⟩

end Aperanton.WeierstrassLocalEulerFactorsBSD

#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassEqModP_iff_equation
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassNonsingModP_iff_nonsingular
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.mem_nonsingularAffinePointsModP
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.mem_affinePointsModP
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.mem_singularAffinePointsModP
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.affineCardModP_eq_nonsingular_add_singular
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsingularAffineCard_add_one_eq_fintype_card
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsingularAffineCard_add_one_eq_natCard
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsingularAffinePointsModP_eq_affinePointsModP_of_good
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsingularAffineCard_eq_affineCardModP_of_good
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.singularAffinePointsModP_eq_empty_of_good
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_of_good
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_of_bad
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.singular_affine_point_unique
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.exists_singular_affine_modP_of_bad
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.card_singularAffinePointsModP_of_bad
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_eq_sub_affineCardModP
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.card_monic_quad_roots_le_two
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsingularAffineCard_add_tangentRoots_eq_prime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_bad_trichotomy
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_bad_mem
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_of_split_node_cert
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_of_nonsplit_node_cert
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.affineCardModP_le_two_mul_prime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_abs_le_prime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAp_abs_le_prime_add_one
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_eq_unified
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_of_good
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_of_bad
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_zero
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_one
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_succ_succ
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_of_bad
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_zero
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_one
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_prime_pow
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_prime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_prime_pow_succ_succ
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_mul_coprime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_mul_partialSum_eq
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_mul_weierstrassAn_partialSum
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.localEulerPoly_mul_powerSeries_eq_one
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.homogeneous_sum_eq_primePow
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_abs_le_of_sq_le_four_prime
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassPrimePow_abs_le_pow
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_abs_le_self
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassAn_real_abs_le_sq
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassLSeries_eq_tsum
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassLSeriesSummable_of_two_lt_re
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassLSeriesSummable_of_three_lt_re
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.weierstrassLSeriesSummable_of_hasse
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nodalSplitCurve_satisfies_hasse
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve37a1_Δ
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve27a1_Δ
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve389a1_good_primes_kernel
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve389a1_mod389_split_node_witness
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve389a1_bad_prime_389_and_foil_refutation
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve11a1_good_and_bad_primes_kernel
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve11a1_euler_poly_and_an_benchmarks
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve37a1_mod37_nonsplit_node_witness
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.curve27a1_mod3_cusp_kernel
#print axioms Aperanton.WeierstrassLocalEulerFactorsBSD.nonsplit_37a1_and_additive_27a1_bad_prime_benchmarks
