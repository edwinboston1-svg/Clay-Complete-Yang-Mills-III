/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PowersOfOneCharacterAgainstAProductAtASiteOfSU2ByTheNumberOfFusedFactors4D

/-!
# A character of SU(2) against polynomials of characters at a site, by the derivatives of the
polynomials

Namespace `Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite`.

`χ` is the character of the defining representation of SU(2) and the integrals are over `τ`
under the Haar measure. At one site a bond is the factor `χ (τ Y)` (an open bond) or
`χ (τ W τ⁻¹ W⁻¹)` (a closed bond); the other factors are single characters `χ (τ A f)`, `f` in a
finite set `S`, and polynomials `P g` of the characters `χ (τ Z g)`, `g` in a finite set `R`.

* `prodS S A τ`, `polyProd R Z P τ`: the two products.
* `FirstRule b c₀ T ψ`: a rule for a factor `b` against single characters,
  `(card S + c₀) ∫ b ∏_S = T ∫ ∏_S + 2 ∑_f ∫ ψ (A f) ∏_{S less f}`, for every finite family.
  `firstRule_open` (`c₀ = 3`, `T = 0`, `ψ U = χ (U⁻¹ Y)`) and `firstRule_closed` (`c₀ = 4`,
  `T = 2 χ(W)²`, `ψ U τ = χ (τ (W U W⁻¹))`) are the open and the closed bond of the module of
  the first factor at every number of factors.
* `PolyRuleAt b c₀ T ψ R Z P`: THE RULE WITH POLYNOMIALS, for every finite family of single
  characters:

      (card S + c₀) ∫ b ∏_S ∏_R P + ∑_{g ∈ R} ∫ b ∏_S (X P_g')(x_g) ∏_{R less g} P
        = T ∫ ∏_S ∏_R P + 2 ∑_{f ∈ S} ∫ ψ (A f) ∏_{S less f} ∏_R P
          + 2 ∑_{g ∈ R} ∫ ψ (Z g) ∏_S P_g'(x_g) ∏_{R less g} P,

  with `x_g = χ (τ Z g)` and `P_g'` the derivative of `P g`.
* `polyRule`: a rule for single characters gives the rule with polynomials.
* `polyRule_open`, `polyRule_closed`: THE STATEMENTS for the open and the closed bond.

The proof: by induction on the set `R`; for one more polynomial the rule is additive in it, and
for a monomial `a X^n` it is the rule of the smaller set with `n` more single characters.
-/

set_option autoImplicit false

open MeasureTheory Polynomial

universe u

namespace Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D
open Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D
open Aperanton.PowersOfOneCharacterAtASiteOfSU2

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The two products and the functions of the rule -/

/-- The product over a set of indices of the characters `χ (τ A f)`. -/
def prodS {ι : Type*} (S : Finset ι) (A : ι → SU2Group) (τ : SU2Group) : ℝ :=
  ∏ f ∈ S, χ (τ * A f)

/-- The product over a set of indices of polynomials of the characters `χ (τ Z g)`. -/
def polyProd {κ : Type*} (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) : ℝ :=
  ∏ g ∈ R, (P g).eval (χ (τ * Z g))

theorem continuous_prodS {ι : Type*} (S : Finset ι) (A : ι → SU2Group) :
    Continuous (prodS S A) :=
  continuous_prod_chi S A

theorem continuous_eval_chi (p : ℝ[X]) (U : SU2Group) :
    Continuous fun τ : SU2Group ↦ p.eval (χ (τ * U)) :=
  p.continuous.comp (continuous_chi_mul U)

theorem continuous_polyProd {κ : Type*} (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    Continuous (polyProd R Z P) :=
  continuous_finsetProd R fun g _ ↦ continuous_eval_chi (P g) (Z g)

/-- The factor `b` against the two products. -/
def restI {ι κ : Type*} (b : SU2Group → ℝ) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) : ℝ :=
  b τ * (prodS S A τ * polyProd R Z P τ)

/-- The factor `b` against the two products, with `X P_g'` in the place of the polynomial of
`g`. -/
def restId {ι κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (S : Finset ι) (A : ι → SU2Group)
    (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (g : κ) (τ : SU2Group) : ℝ :=
  b τ * (prodS S A τ *
    ((X * derivative (P g)).eval (χ (τ * Z g)) * polyProd (R.erase g) Z P τ))

/-- The two products. -/
def rest0 {ι κ : Type*} (S : Finset ι) (A : ι → SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) : ℝ :=
  prodS S A τ * polyProd R Z P τ

/-- The factor of a single character taken out, against the two products. -/
def restF {ι κ : Type*} [DecidableEq ι] (ψ : SU2Group → SU2Group → ℝ) (S : Finset ι)
    (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (f : ι)
    (τ : SU2Group) : ℝ :=
  ψ (A f) τ * (prodS (S.erase f) A τ * polyProd R Z P τ)

/-- The factor of a member `U`, against the two products. -/
def restG {ι κ : Type*} (ψ : SU2Group → SU2Group → ℝ) (U : SU2Group) (S : Finset ι)
    (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) : ℝ :=
  ψ U τ * (prodS S A τ * polyProd R Z P τ)

/-- The factor of the member of `g`, against the two products with `P_g'` in the place of the
polynomial of `g`. -/
def restGd {ι κ : Type*} [DecidableEq κ] (ψ : SU2Group → SU2Group → ℝ) (S : Finset ι)
    (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (g : κ)
    (τ : SU2Group) : ℝ :=
  ψ (Z g) τ * (prodS S A τ *
    ((derivative (P g)).eval (χ (τ * Z g)) * polyProd (R.erase g) Z P τ))

theorem continuous_restI {ι κ : Type*} {b : SU2Group → ℝ} (hb : Continuous b) (S : Finset ι)
    (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    Continuous (restI b S A R Z P) :=
  hb.mul ((continuous_prodS S A).mul (continuous_polyProd R Z P))

theorem continuous_restId {ι κ : Type*} [DecidableEq κ] {b : SU2Group → ℝ} (hb : Continuous b)
    (S : Finset ι) (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X])
    (g : κ) : Continuous (restId b S A R Z P g) :=
  hb.mul ((continuous_prodS S A).mul
    ((continuous_eval_chi _ (Z g)).mul (continuous_polyProd (R.erase g) Z P)))

theorem continuous_rest0 {ι κ : Type*} (S : Finset ι) (A : ι → SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) : Continuous (rest0 S A R Z P) :=
  (continuous_prodS S A).mul (continuous_polyProd R Z P)

theorem continuous_restF {ι κ : Type*} [DecidableEq ι] {ψ : SU2Group → SU2Group → ℝ}
    (hψ : ∀ U, Continuous (ψ U)) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (f : ι) : Continuous (restF ψ S A R Z P f) :=
  (hψ (A f)).mul ((continuous_prodS (S.erase f) A).mul (continuous_polyProd R Z P))

theorem continuous_restG {ι κ : Type*} {ψ : SU2Group → SU2Group → ℝ}
    (hψ : ∀ U, Continuous (ψ U)) (U : SU2Group) (S : Finset ι) (A : ι → SU2Group)
    (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) : Continuous (restG ψ U S A R Z P) :=
  (hψ U).mul ((continuous_prodS S A).mul (continuous_polyProd R Z P))

theorem continuous_restGd {ι κ : Type*} [DecidableEq κ] {ψ : SU2Group → SU2Group → ℝ}
    (hψ : ∀ U, Continuous (ψ U)) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (g : κ) : Continuous (restGd ψ S A R Z P g) :=
  (hψ (Z g)).mul ((continuous_prodS S A).mul
    ((continuous_eval_chi _ (Z g)).mul (continuous_polyProd (R.erase g) Z P)))

/-! ## Section 2. The rule for single characters and the rule with polynomials -/

/-- A rule for the factor `b` against a product of single characters. -/
def FirstRule (b : SU2Group → ℝ) (c₀ T : ℝ) (ψ : SU2Group → SU2Group → ℝ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (S : Finset ι) (A : ι → SU2Group),
    ((S.card : ℝ) + c₀) * ∫ τ, b τ * prodS S A τ ∂μH =
      T * ∫ τ, prodS S A τ ∂μH +
        2 * ∑ f ∈ S, ∫ τ, ψ (A f) τ * prodS (S.erase f) A τ ∂μH

/-- The rule for the factor `b` against single characters and polynomials of characters. -/
def PolyRuleAt {κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (c₀ T : ℝ)
    (ψ : SU2Group → SU2Group → ℝ) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (S : Finset ι) (A : ι → SU2Group),
    ((S.card : ℝ) + c₀) * ∫ τ, restI b S A R Z P τ ∂μH +
        ∑ g ∈ R, ∫ τ, restId b S A R Z P g τ ∂μH =
      T * ∫ τ, rest0 S A R Z P τ ∂μH + 2 * ∑ f ∈ S, ∫ τ, restF ψ S A R Z P f τ ∂μH +
        2 * ∑ g ∈ R, ∫ τ, restGd ψ S A R Z P g τ ∂μH

/-! ## Section 3. The integral of a polynomial of one character against a function -/

theorem integral_eval_add (p q : ℝ[X]) (U : SU2Group) {G : SU2Group → ℝ} (hG : Continuous G) :
    ∫ τ, (p + q).eval (χ (τ * U)) * G τ ∂μH =
      ∫ τ, p.eval (χ (τ * U)) * G τ ∂μH + ∫ τ, q.eval (χ (τ * U)) * G τ ∂μH := by
  have hp : Integrable (fun τ : SU2Group ↦ p.eval (χ (τ * U)) * G τ) μH :=
    integrable_of_continuous_su2 ((continuous_eval_chi p U).mul hG)
  have hq : Integrable (fun τ : SU2Group ↦ q.eval (χ (τ * U)) * G τ) μH :=
    integrable_of_continuous_su2 ((continuous_eval_chi q U).mul hG)
  have h := integral_add hp hq
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (p + q).eval (χ (τ * U)) * G τ =
    p.eval (χ (τ * U)) * G τ + q.eval (χ (τ * U)) * G τ
  rw [eval_add]
  ring

theorem integral_eval_monomial (n : ℕ) (a : ℝ) (U : SU2Group) (G : SU2Group → ℝ) :
    ∫ τ, (Polynomial.monomial n a).eval (χ (τ * U)) * G τ ∂μH =
      a * ∫ τ, χ (τ * U) ^ n * G τ ∂μH := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (Polynomial.monomial n a).eval (χ (τ * U)) * G τ = a * (χ (τ * U) ^ n * G τ)
  rw [eval_monomial]
  ring

theorem eval_X_mul_derivative_monomial (n : ℕ) (a x : ℝ) :
    (X * derivative (Polynomial.monomial n a)).eval x = (n : ℝ) * (a * x ^ n) := by
  rw [derivative_monomial, eval_mul, eval_X, eval_monomial]
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

theorem integral_eval_X_mul_derivative_monomial (n : ℕ) (a : ℝ) (U : SU2Group)
    (G : SU2Group → ℝ) :
    ∫ τ, (X * derivative (Polynomial.monomial n a)).eval (χ (τ * U)) * G τ ∂μH =
      (n : ℝ) * (a * ∫ τ, χ (τ * U) ^ n * G τ ∂μH) := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change (X * derivative (Polynomial.monomial n a)).eval (χ (τ * U)) * G τ =
    (n : ℝ) * (a * (χ (τ * U) ^ n * G τ))
  rw [eval_X_mul_derivative_monomial]
  ring

theorem integral_eval_derivative_monomial (n : ℕ) (a : ℝ) (U : SU2Group) (G : SU2Group → ℝ) :
    ∫ τ, (derivative (Polynomial.monomial n a)).eval (χ (τ * U)) * G τ ∂μH =
      a * ((n : ℝ) * ∫ τ, χ (τ * U) ^ (n - 1) * G τ ∂μH) := by
  rw [derivative_monomial, integral_eval_monomial]
  ring

/-! ## Section 4. One more polynomial -/

theorem restI_copy {ι κ : Type*} (b : SU2Group → ℝ) (n : ℕ) (U : SU2Group) (S : Finset ι)
    (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    restI b (copySet n S) (copyFun n U A) R Z P τ = χ (τ * U) ^ n * restI b S A R Z P τ := by
  unfold restI prodS
  rw [prod_copySet]
  ring

theorem restId_copy {ι κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (n : ℕ) (U : SU2Group)
    (S : Finset ι) (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X])
    (g : κ) (τ : SU2Group) :
    restId b (copySet n S) (copyFun n U A) R Z P g τ =
      χ (τ * U) ^ n * restId b S A R Z P g τ := by
  unfold restId prodS
  rw [prod_copySet]
  ring

theorem rest0_copy {ι κ : Type*} (n : ℕ) (U : SU2Group) (S : Finset ι) (A : ι → SU2Group)
    (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    rest0 (copySet n S) (copyFun n U A) R Z P τ = χ (τ * U) ^ n * rest0 S A R Z P τ := by
  unfold rest0 prodS
  rw [prod_copySet]
  ring

theorem restGd_copy {ι κ : Type*} [DecidableEq κ] (ψ : SU2Group → SU2Group → ℝ) (n : ℕ)
    (U : SU2Group) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group)
    (P : κ → ℝ[X]) (g : κ) (τ : SU2Group) :
    restGd ψ (copySet n S) (copyFun n U A) R Z P g τ =
      χ (τ * U) ^ n * restGd ψ S A R Z P g τ := by
  unfold restGd prodS
  rw [prod_copySet]
  ring

theorem restF_copy_inr {ι κ : Type*} [DecidableEq ι] (ψ : SU2Group → SU2Group → ℝ) (n : ℕ)
    (U : SU2Group) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group)
    (P : κ → ℝ[X]) (f : ι) (τ : SU2Group) :
    restF ψ (copySet n S) (copyFun n U A) R Z P (Sum.inr f) τ =
      χ (τ * U) ^ n * restF ψ S A R Z P f τ := by
  unfold restF prodS
  rw [copySet_erase_inr, prod_copySet]
  unfold copyFun
  simp only [Sum.elim_inr]
  ring

theorem restF_copy_inl {ι κ : Type*} [DecidableEq ι] (ψ : SU2Group → SU2Group → ℝ) (n : ℕ)
    (U : SU2Group) (S : Finset ι) (A : ι → SU2Group) (R : Finset κ) (Z : κ → SU2Group)
    (P : κ → ℝ[X]) (a : Fin n) (τ : SU2Group) :
    restF ψ (copySet n S) (copyFun n U A) R Z P (Sum.inl a) τ =
      χ (τ * U) ^ (n - 1) * restG ψ U S A R Z P τ := by
  unfold restF restG prodS
  rw [prod_copySet_erase_inl]
  unfold copyFun
  simp only [Sum.elim_inl]
  ring

/-- **One more polynomial.** From the rule of a set `R`: the rule with one more polynomial `p`
of the character `χ (τ U)`. -/
theorem polyRule_step {κ : Type*} [DecidableEq κ] {b : SU2Group → ℝ} {c₀ T : ℝ}
    {ψ : SU2Group → SU2Group → ℝ} (hb : Continuous b) (hψ : ∀ U, Continuous (ψ U))
    (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) (ih : PolyRuleAt.{u} b c₀ T ψ R Z P)
    (U : SU2Group) (p : ℝ[X]) :
    ∀ (ι : Type u) [DecidableEq ι] (S : Finset ι) (A : ι → SU2Group),
      ((S.card : ℝ) + c₀) * ∫ τ, p.eval (χ (τ * U)) * restI b S A R Z P τ ∂μH +
          ∫ τ, (X * derivative p).eval (χ (τ * U)) * restI b S A R Z P τ ∂μH +
          ∑ g ∈ R, ∫ τ, p.eval (χ (τ * U)) * restId b S A R Z P g τ ∂μH =
        T * ∫ τ, p.eval (χ (τ * U)) * rest0 S A R Z P τ ∂μH +
          2 * ∑ f ∈ S, ∫ τ, p.eval (χ (τ * U)) * restF ψ S A R Z P f τ ∂μH +
          2 * ∫ τ, (derivative p).eval (χ (τ * U)) * restG ψ U S A R Z P τ ∂μH +
          2 * ∑ g ∈ R, ∫ τ, p.eval (χ (τ * U)) * restGd ψ S A R Z P g τ ∂μH := by
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · intro ι _ S A
    have hp' := hp ι S A
    have hq' := hq ι S A
    have e1 : X * derivative (p + q) = X * derivative p + X * derivative q := by
      rw [derivative_add, mul_add]
    rw [e1, derivative_add]
    simp only [integral_eval_add _ _ U (continuous_restI hb S A R Z P),
      integral_eval_add _ _ U (continuous_restId hb S A R Z P _),
      integral_eval_add _ _ U (continuous_rest0 S A R Z P),
      integral_eval_add _ _ U (continuous_restF hψ S A R Z P _),
      integral_eval_add _ _ U (continuous_restG hψ U S A R Z P),
      integral_eval_add _ _ U (continuous_restGd hψ S A R Z P _), Finset.sum_add_distrib]
    linarith
  · intro ι _ S A
    have h := ih (Fin n ⊕ ι) (copySet n S) (copyFun n U A)
    simp only [restI_copy, restId_copy, rest0_copy, restGd_copy] at h
    rw [card_copySet] at h
    have hsum : ∑ y ∈ copySet n S, ∫ τ, restF ψ (copySet n S) (copyFun n U A) R Z P y τ ∂μH =
        (n : ℝ) * ∫ τ, χ (τ * U) ^ (n - 1) * restG ψ U S A R Z P τ ∂μH +
          ∑ f ∈ S, ∫ τ, χ (τ * U) ^ n * restF ψ S A R Z P f τ ∂μH := by
      have hu : copySet n S = (Finset.univ : Finset (Fin n)).disjSum S := rfl
      rw [hu, Finset.sum_disjSum, ← hu]
      simp only [restF_copy_inl, restF_copy_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at h
    simp only [integral_eval_monomial, integral_eval_X_mul_derivative_monomial,
      integral_eval_derivative_monomial, ← Finset.mul_sum]
    push_cast at h
    linear_combination a * h

/-! ## Section 5. The rule with polynomials from the rule for single characters -/

theorem restI_insert {ι κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (S : Finset ι)
    (A : ι → SU2Group) {R : Finset κ} {g : κ} (hg : g ∉ R) (Z : κ → SU2Group) (P : κ → ℝ[X])
    (τ : SU2Group) :
    restI b S A (insert g R) Z P τ = (P g).eval (χ (τ * Z g)) * restI b S A R Z P τ := by
  unfold restI polyProd
  rw [Finset.prod_insert hg]
  ring

theorem rest0_insert {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (A : ι → SU2Group)
    {R : Finset κ} {g : κ} (hg : g ∉ R) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    rest0 S A (insert g R) Z P τ = (P g).eval (χ (τ * Z g)) * rest0 S A R Z P τ := by
  unfold rest0 polyProd
  rw [Finset.prod_insert hg]
  ring

theorem restF_insert {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (ψ : SU2Group → SU2Group → ℝ) (S : Finset ι) (A : ι → SU2Group) {R : Finset κ} {g : κ}
    (hg : g ∉ R) (Z : κ → SU2Group) (P : κ → ℝ[X]) (f : ι) (τ : SU2Group) :
    restF ψ S A (insert g R) Z P f τ = (P g).eval (χ (τ * Z g)) * restF ψ S A R Z P f τ := by
  unfold restF polyProd
  rw [Finset.prod_insert hg]
  ring

theorem restId_insert_self {ι κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (S : Finset ι)
    (A : ι → SU2Group) {R : Finset κ} {g : κ} (hg : g ∉ R) (Z : κ → SU2Group) (P : κ → ℝ[X])
    (τ : SU2Group) :
    restId b S A (insert g R) Z P g τ =
      (X * derivative (P g)).eval (χ (τ * Z g)) * restI b S A R Z P τ := by
  unfold restId restI
  rw [Finset.erase_insert hg]
  ring

theorem restGd_insert_self {ι κ : Type*} [DecidableEq κ] (ψ : SU2Group → SU2Group → ℝ)
    (S : Finset ι) (A : ι → SU2Group) {R : Finset κ} {g : κ} (hg : g ∉ R) (Z : κ → SU2Group)
    (P : κ → ℝ[X]) (τ : SU2Group) :
    restGd ψ S A (insert g R) Z P g τ =
      (derivative (P g)).eval (χ (τ * Z g)) * restG ψ (Z g) S A R Z P τ := by
  unfold restGd restG
  rw [Finset.erase_insert hg]
  ring

theorem polyProd_erase_insert {κ : Type*} [DecidableEq κ] {R : Finset κ} {g g' : κ}
    (hg : g ∉ R) (hg' : g' ∈ R) (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    polyProd ((insert g R).erase g') Z P τ =
      (P g).eval (χ (τ * Z g)) * polyProd (R.erase g') Z P τ := by
  have hne : g ≠ g' := fun h ↦ hg (h ▸ hg')
  unfold polyProd
  rw [Finset.erase_insert_of_ne hne,
    Finset.prod_insert fun h ↦ hg (Finset.mem_of_mem_erase h)]

theorem restId_insert_of_mem {ι κ : Type*} [DecidableEq κ] (b : SU2Group → ℝ) (S : Finset ι)
    (A : ι → SU2Group) {R : Finset κ} {g g' : κ} (hg : g ∉ R) (hg' : g' ∈ R)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    restId b S A (insert g R) Z P g' τ =
      (P g).eval (χ (τ * Z g)) * restId b S A R Z P g' τ := by
  unfold restId
  rw [polyProd_erase_insert hg hg']
  ring

theorem restGd_insert_of_mem {ι κ : Type*} [DecidableEq κ] (ψ : SU2Group → SU2Group → ℝ)
    (S : Finset ι) (A : ι → SU2Group) {R : Finset κ} {g g' : κ} (hg : g ∉ R) (hg' : g' ∈ R)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) (τ : SU2Group) :
    restGd ψ S A (insert g R) Z P g' τ =
      (P g).eval (χ (τ * Z g)) * restGd ψ S A R Z P g' τ := by
  unfold restGd
  rw [polyProd_erase_insert hg hg']
  ring

/-- **A rule for single characters gives the rule with polynomials.** -/
theorem polyRule {κ : Type*} [DecidableEq κ] {b : SU2Group → ℝ} {c₀ T : ℝ}
    {ψ : SU2Group → SU2Group → ℝ} (hb : Continuous b) (hψ : ∀ U, Continuous (ψ U))
    (h : FirstRule.{u} b c₀ T ψ) (R : Finset κ) (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    PolyRuleAt.{u} b c₀ T ψ R Z P := by
  induction R using Finset.induction_on with
  | empty =>
    intro ι _ S A
    have h0 := h ι S A
    have e1 : (fun τ : SU2Group ↦ restI b S A (∅ : Finset κ) Z P τ) =
        fun τ ↦ b τ * prodS S A τ := by
      funext τ
      unfold restI polyProd
      rw [Finset.prod_empty, mul_one]
    have e2 : (fun τ : SU2Group ↦ rest0 S A (∅ : Finset κ) Z P τ) = fun τ ↦ prodS S A τ := by
      funext τ
      unfold rest0 polyProd
      rw [Finset.prod_empty, mul_one]
    have e3 : ∀ f : ι, (fun τ : SU2Group ↦ restF ψ S A (∅ : Finset κ) Z P f τ) =
        fun τ ↦ ψ (A f) τ * prodS (S.erase f) A τ := by
      intro f
      funext τ
      unfold restF polyProd
      rw [Finset.prod_empty, mul_one]
    simp only [e1, e2, e3, Finset.sum_empty, add_zero, mul_zero]
    exact h0
  | insert g R hg ih =>
    intro ι _ S A
    have hc := polyRule_step hb hψ R Z P ih (Z g) (P g) ι S A
    have eI : ∫ τ, restI b S A (insert g R) Z P τ ∂μH =
        ∫ τ, (P g).eval (χ (τ * Z g)) * restI b S A R Z P τ ∂μH :=
      integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ restI_insert b S A hg Z P τ)
    have e0 : ∫ τ, rest0 S A (insert g R) Z P τ ∂μH =
        ∫ τ, (P g).eval (χ (τ * Z g)) * rest0 S A R Z P τ ∂μH :=
      integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ rest0_insert S A hg Z P τ)
    have eF : ∀ f : ι, ∫ τ, restF ψ S A (insert g R) Z P f τ ∂μH =
        ∫ τ, (P g).eval (χ (τ * Z g)) * restF ψ S A R Z P f τ ∂μH := fun f ↦
      integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ restF_insert ψ S A hg Z P f τ)
    have eIg : ∫ τ, restId b S A (insert g R) Z P g τ ∂μH =
        ∫ τ, (X * derivative (P g)).eval (χ (τ * Z g)) * restI b S A R Z P τ ∂μH :=
      integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ restId_insert_self b S A hg Z P τ)
    have eGg : ∫ τ, restGd ψ S A (insert g R) Z P g τ ∂μH =
        ∫ τ, (derivative (P g)).eval (χ (τ * Z g)) * restG ψ (Z g) S A R Z P τ ∂μH :=
      integral_congr_ae
        (Filter.Eventually.of_forall fun τ ↦ restGd_insert_self ψ S A hg Z P τ)
    have eIs : ∑ g' ∈ R, ∫ τ, restId b S A (insert g R) Z P g' τ ∂μH =
        ∑ g' ∈ R, ∫ τ, (P g).eval (χ (τ * Z g)) * restId b S A R Z P g' τ ∂μH :=
      Finset.sum_congr rfl fun g' hg' ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun τ ↦ restId_insert_of_mem b S A hg hg' Z P τ)
    have eGs : ∑ g' ∈ R, ∫ τ, restGd ψ S A (insert g R) Z P g' τ ∂μH =
        ∑ g' ∈ R, ∫ τ, (P g).eval (χ (τ * Z g)) * restGd ψ S A R Z P g' τ ∂μH :=
      Finset.sum_congr rfl fun g' hg' ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun τ ↦ restGd_insert_of_mem ψ S A hg hg' Z P τ)
    rw [Finset.sum_insert hg, Finset.sum_insert hg, eI, e0, eIg, eGg, eIs, eGs]
    simp only [eF]
    linarith

/-! ## Section 6. The open bond and the closed bond -/

theorem firstRule_open (Y : SU2Group) :
    FirstRule.{u} (fun τ ↦ χ (τ * Y)) 3 0 (fun U _ ↦ χ (U⁻¹ * Y)) := by
  intro ι _ S A
  have h := integral_chi_first_all Y S A
  have hpos : ((S.card : ℝ) + 3) ≠ 0 := by positivity
  have e : ∀ f : ι, ∫ τ, χ ((A f)⁻¹ * Y) * prodS (S.erase f) A τ ∂μH =
      χ ((A f)⁻¹ * Y) * ∫ τ, prodS (S.erase f) A τ ∂μH := fun f ↦ integral_const_mul _ _
  simp only [e]
  unfold prodS
  rw [h, zero_mul, zero_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  field_simp
  ring

theorem firstRule_closed (W : SU2Group) :
    FirstRule.{u} (fun τ ↦ χ (τ * W * τ⁻¹ * W⁻¹)) 4 (2 * χ W ^ 2)
      (fun U τ ↦ χ (τ * (W * U * W⁻¹))) := by
  intro ι _ S A
  have h := integral_chi_closed_all W S A
  have hpos : ((S.card : ℝ) + 4) ≠ 0 := by positivity
  have e : ((S.card : ℝ) + 4) * (4 / ((S.card : ℝ) + 4)) = 4 := by field_simp
  unfold prodS
  rw [h, ← mul_assoc, e, ← Finset.mul_sum]
  ring

/-- **The open bond against single characters and polynomials of characters.** -/
theorem polyRule_open {κ : Type*} [DecidableEq κ] (Y : SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    PolyRuleAt.{u} (fun τ ↦ χ (τ * Y)) 3 0 (fun U _ ↦ χ (U⁻¹ * Y)) R Z P :=
  polyRule (continuous_chi_mul Y) (fun _ ↦ continuous_const) (firstRule_open Y) R Z P

theorem continuous_chi_closed (W : SU2Group) :
    Continuous fun τ : SU2Group ↦ χ (τ * W * τ⁻¹ * W⁻¹) :=
  (continuous_charPlaq SU2Group su2FundRep).comp
    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)

/-- **The closed bond against single characters and polynomials of characters.** -/
theorem polyRule_closed {κ : Type*} [DecidableEq κ] (W : SU2Group) (R : Finset κ)
    (Z : κ → SU2Group) (P : κ → ℝ[X]) :
    PolyRuleAt.{u} (fun τ ↦ χ (τ * W * τ⁻¹ * W⁻¹)) 4 (2 * χ W ^ 2)
      (fun U τ ↦ χ (τ * (W * U * W⁻¹))) R Z P :=
  polyRule (continuous_chi_closed W) (fun U ↦ continuous_chi_mul (W * U * W⁻¹))
    (firstRule_closed W) R Z P

end

end Aperanton.CharacterAgainstPolynomialsOfCharactersAtASite
