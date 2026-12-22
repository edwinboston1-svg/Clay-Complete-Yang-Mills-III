/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HaarIntegralOfAProductOfCharactersOnSU2WithAnOpenOrAClosedBondByItsFirstFactor4D

/-!
# The Haar integral of a product of characters on SU(2) by its first factor, at every number of
factors

Namespace `Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D`.

With `χ` the character of the defining representation of SU(2) and the integrals over `τ` under
the Haar measure, for EVERY finite set `S` of indices and elements `Y`, `W`, `X f` of SU(2):

* `integral_chi_first_all`: `∫ χ (τ Y) ∏_{f ∈ S} χ (τ X f)` is `4 / (card S + 3)` times the sum
  over `f ∈ S` of `χ ((X f)⁻¹ Y) / 2 · ∫ ∏_{j ≠ f} χ (τ X j)`;
* `integral_chi_closed_all`: the closed bond `χ (τ W τ⁻¹ W⁻¹)` with `4 / (card S + 4)`, in the
  form of the module of the first factor (which holds both for at most five and four indices,
  from the moments of order six).

The proof uses no moment. For a unit `q` of SU(2) with the first column `(u, v)`, `u` of real
part zero, `cos θ + sin θ q` is an element `rotU θ` of SU(2), and
`χ (τ rotU θ X) = cos θ χ (τ X) + sin θ χ (τ q X)` (`chi_mul_rotU`). The Haar measure does not see
the translation by `rotU θ`, so the integral of a product of such factors, a polynomial in
`cos θ` and `sin θ`, is constant in `θ`; its derivative at zero is
`∑_i ∫ χ (τ q X i) ∏_{j ≠ i} χ (τ X j) = 0` (`sum_integral_unit_eq_zero`). At the family with
`q Y` in the place of `Y`, with `χ (τ q q Y) = - χ (τ Y)`:
`∫ χ (τ Y) ∏ χ (τ X f) = ∑_f ∫ χ (τ q X f) χ (τ q Y) ∏_{j ≠ f} χ (τ X j)`
(`integral_chi_first_step`). The sum over the three units other than the identity of
`χ (τ q Y) χ (τ q X)` is `2 χ (X⁻¹ Y) - χ (τ Y) χ (τ X)` (`sum_three_units`), which gives
`(card S + 3) ∫ = 2 ∑_f χ ((X f)⁻¹ Y) ∫ ∏_{j ≠ f}`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
open Aperanton.SiteIntegralOfCharactersOfSU2ByTheFirstFactor4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ## Section 1. The first column of a product, and the rotations -/

/-- The first column of the product of an element given by its first column and an element. -/
theorem col_su2OfPair_mul (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
    (X : SU2Group) :
    col (su2OfPair a b h * X) =
      (a * X.1.1 0 0 - star b * X.1.1 1 0, b * X.1.1 0 0 + star a * X.1.1 1 0) := by
  have e00 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := rfl
  have e01 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star b := rfl
  have e10 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b := rfl
  have e11 : ((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star a := rfl
  unfold col
  refine Prod.ext ?_ ?_
  · change (((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) * X.1.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, e00, e01]
    ring
  · change (((su2OfPair a b h).1.1 : Matrix (Fin 2) (Fin 2) ℂ) * X.1.1) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, e10, e11]

/-- The first column `(cos θ + sin θ u, sin θ v)` has the norm one, for a unit `(u, v)` with `u`
of real part zero. -/
theorem normSq_rot {u v : ℂ} (hu : u.re = 0) (hq : Complex.normSq u + Complex.normSq v = 1)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    Complex.normSq ((c : ℂ) + (s : ℂ) * u) + Complex.normSq ((s : ℂ) * v) = 1 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hq ⊢
  linear_combination (s ^ 2) * hq + hcs + (2 * c * s) * hu

/-- The element `cos θ + sin θ q` of SU(2), for the unit `q` with the first column `(u, v)`. -/
def rotU (u v : ℂ) (hu : u.re = 0) (hq : Complex.normSq u + Complex.normSq v = 1) (θ : ℝ) :
    SU2Group :=
  su2OfPair ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * u) ((Real.sin θ : ℂ) * v)
    (normSq_rot hu hq (Real.cos_sq_add_sin_sq θ))

/-- **The character after a rotation.** -/
theorem chi_mul_rotU (u v : ℂ) (hu : u.re = 0) (hq : Complex.normSq u + Complex.normSq v = 1)
    (τ X : SU2Group) (θ : ℝ) :
    χ (τ * (rotU u v hu hq θ * X)) =
      Real.cos θ * χ (τ * X) + Real.sin θ * χ (τ * (su2OfPair u v hq * X)) := by
  have hcol : col (rotU u v hu hq θ * X) =
      ((Real.cos θ : ℂ) * (col X).1, (Real.cos θ : ℂ) * (col X).2) +
        ((Real.sin θ : ℂ) * (col (su2OfPair u v hq * X)).1,
          (Real.sin θ : ℂ) * (col (su2OfPair u v hq * X)).2) := by
    unfold rotU
    rw [col_su2OfPair_mul, col_su2OfPair_mul]
    unfold col
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [Prod.snd_add, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
  rw [charPlaq_mul_eq_lin, charPlaq_mul_eq_lin, charPlaq_mul_eq_lin, hcol, lin_add,
    lin_real_mul, lin_real_mul]

theorem lin_neg_pair (p : ℂ × ℂ) (τ : SU2Group) : lin (-p.1, -p.2) τ = -lin p τ := by
  have h := lin_real_mul (-1) p τ
  have e : ((((-1 : ℝ) : ℂ)) * p.1, (((-1 : ℝ) : ℂ)) * p.2) = (-p.1, -p.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e] at h
  rw [h]
  ring

/-- **The square of a unit is minus one.** -/
theorem chi_unit_sq (u v : ℂ) (hu : u.re = 0) (hq : Complex.normSq u + Complex.normSq v = 1)
    (τ Y : SU2Group) :
    χ (τ * (su2OfPair u v hq * (su2OfPair u v hq * Y))) = -χ (τ * Y) := by
  have hstar : star u = -u := by
    apply Complex.ext
    · simp [hu]
    · simp
  have hn : u * star u + v * star v = 1 := by
    have h1 : u * star u = (Complex.normSq u : ℂ) := Complex.mul_conj u
    have h2 : v * star v = (Complex.normSq v : ℂ) := Complex.mul_conj v
    rw [h1, h2]
    exact_mod_cast hq
  have h1 := col_su2OfPair_mul u v hq Y
  have e0 : ((su2OfPair u v hq * Y).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      u * Y.1.1 0 0 - star v * Y.1.1 1 0 := congrArg Prod.fst h1
  have e1 : ((su2OfPair u v hq * Y).1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      v * Y.1.1 0 0 + star u * Y.1.1 1 0 := congrArg Prod.snd h1
  have hcol : col (su2OfPair u v hq * (su2OfPair u v hq * Y)) =
      (-(col Y).1, -(col Y).2) := by
    rw [col_su2OfPair_mul, e0, e1]
    refine Prod.ext ?_ ?_
    · change u * (u * Y.1.1 0 0 - star v * Y.1.1 1 0) -
        star v * (v * Y.1.1 0 0 + star u * Y.1.1 1 0) = -(Y.1.1 0 0)
      linear_combination (Y.1.1 0 0 * u - star v * Y.1.1 1 0) * hstar + (-(Y.1.1 0 0)) * hn
    · change v * (u * Y.1.1 0 0 - star v * Y.1.1 1 0) +
        star u * (v * Y.1.1 0 0 + star u * Y.1.1 1 0) = -(Y.1.1 1 0)
      linear_combination (v * Y.1.1 0 0 + star u * Y.1.1 1 0) * hstar + (-(Y.1.1 1 0)) * hn
  rw [charPlaq_mul_eq_lin, charPlaq_mul_eq_lin, hcol, lin_neg_pair]

/-! ## Section 2. The invariance under a rotation, and the derivative at zero -/

/-- The Haar integral does not see a translation on the right. -/
theorem integral_mul_right_su2 {f : SU2Group → ℝ} (hf : Continuous f) (R : SU2Group) :
    ∫ τ, f (τ * R) ∂μH = ∫ τ, f τ ∂μH := by
  have hmap := probHaar_mul_right (G := SU2Group) R
  have h2 : ∫ τ, f (τ * R) ∂μH =
      ∫ τ, f τ ∂(Measure.map (fun g : SU2Group ↦ g * R) μH) := by
    rw [integral_map (measurable_mul_const R).aemeasurable]
    exact hf.aestronglyMeasurable
  rw [h2, hmap]

/-- The derivative at zero of `sin ^ a * cos ^ b`: one for `a = 1`, zero for every other `a`. -/
theorem hasDerivAt_sin_pow_mul_cos_pow (a b : ℕ) :
    HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ a * Real.cos θ ^ b) (if a = 1 then 1 else 0) 0 := by
  have hs : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ a)
      ((a : ℝ) * Real.sin 0 ^ (a - 1) * Real.cos 0) 0 := (Real.hasDerivAt_sin 0).fun_pow a
  have hc : HasDerivAt (fun θ : ℝ ↦ Real.cos θ ^ b)
      ((b : ℝ) * Real.cos 0 ^ (b - 1) * -Real.sin 0) 0 := (Real.hasDerivAt_cos 0).fun_pow b
  have h : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ a * Real.cos θ ^ b)
      ((a : ℝ) * Real.sin 0 ^ (a - 1) * Real.cos 0 * Real.cos 0 ^ b +
        Real.sin 0 ^ a * ((b : ℝ) * Real.cos 0 ^ (b - 1) * -Real.sin 0)) 0 := hs.mul hc
  have e : (a : ℝ) * Real.sin 0 ^ (a - 1) * Real.cos 0 * Real.cos 0 ^ b +
      Real.sin 0 ^ a * ((b : ℝ) * Real.cos 0 ^ (b - 1) * -Real.sin 0) =
      if a = 1 then 1 else 0 := by
    rw [Real.sin_zero, Real.cos_zero]
    rcases a with _ | _ | a
    · simp
    · simp
    · simp
  rw [e] at h
  exact h

/-- **The identity of the first order.** For a family `R θ` of elements of SU(2) and an
element `Q` with `χ (τ R θ X) = cos θ χ (τ X) + sin θ χ (τ Q X)`: the sum over the factors of a
product, of the integral of the product with `Q X i` in the place of `X i`, is zero. -/
theorem sum_integral_unit_eq_zero {R : ℝ → SU2Group} {Q : SU2Group}
    (hR : ∀ (τ X : SU2Group) (θ : ℝ),
      χ (τ * (R θ * X)) = Real.cos θ * χ (τ * X) + Real.sin θ * χ (τ * (Q * X)))
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (X : ι → SU2Group) :
    ∑ i ∈ S, ∫ τ, χ (τ * (Q * X i)) * ∏ j ∈ S.erase i, χ (τ * X j) ∂μH = 0 := by
  obtain ⟨IT, hIT⟩ : ∃ IT : Finset ι → ℝ, ∀ T, IT T =
      ∫ τ, (∏ i ∈ T, χ (τ * (Q * X i))) * ∏ i ∈ S \ T, χ (τ * X i) ∂μH := ⟨_, fun _ ↦ rfl⟩
  have cT : ∀ T : Finset ι, Continuous fun τ : SU2Group ↦
      (∏ i ∈ T, χ (τ * (Q * X i))) * ∏ i ∈ S \ T, χ (τ * X i) := fun T ↦
    (continuous_prod_chi T fun i ↦ Q * X i).mul (continuous_prod_chi (S \ T) X)
  have hexp : ∀ θ : ℝ, ∫ τ, ∏ i ∈ S, χ (τ * X i) ∂μH =
      ∑ T ∈ S.powerset, Real.sin θ ^ T.card * Real.cos θ ^ (S \ T).card * IT T := by
    intro θ
    have h1 : ∫ τ, ∏ i ∈ S, χ (τ * R θ * X i) ∂μH = ∫ τ, ∏ i ∈ S, χ (τ * X i) ∂μH :=
      integral_mul_right_su2 (continuous_prod_chi S X) (R θ)
    have h2 : (fun τ : SU2Group ↦ ∏ i ∈ S, χ (τ * R θ * X i)) = fun τ ↦
        ∑ T ∈ S.powerset, Real.sin θ ^ T.card * Real.cos θ ^ (S \ T).card *
          ((∏ i ∈ T, χ (τ * (Q * X i))) * ∏ i ∈ S \ T, χ (τ * X i)) := by
      funext τ
      have e : ∀ i ∈ S, χ (τ * R θ * X i) =
          Real.sin θ * χ (τ * (Q * X i)) + Real.cos θ * χ (τ * X i) := by
        intro i _
        rw [mul_assoc, hR, add_comm]
      rw [Finset.prod_congr rfl e, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const]
      ring
    have hint : ∀ T ∈ S.powerset, Integrable (fun τ : SU2Group ↦
        Real.sin θ ^ T.card * Real.cos θ ^ (S \ T).card *
          ((∏ i ∈ T, χ (τ * (Q * X i))) * ∏ i ∈ S \ T, χ (τ * X i))) μH := fun T _ ↦
      integrable_of_continuous_su2 (continuous_const.mul (cT T))
    rw [← h1, h2, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_const_mul, hIT]
  have hd : HasDerivAt (fun θ : ℝ ↦ ∑ T ∈ S.powerset,
      Real.sin θ ^ T.card * Real.cos θ ^ (S \ T).card * IT T)
      (∑ T ∈ S.powerset, (if T.card = 1 then 1 else 0) * IT T) 0 :=
    HasDerivAt.fun_sum fun T _ ↦
      (hasDerivAt_sin_pow_mul_cos_pow T.card (S \ T).card).mul_const (IT T)
  have hconst : (fun θ : ℝ ↦ ∑ T ∈ S.powerset,
      Real.sin θ ^ T.card * Real.cos θ ^ (S \ T).card * IT T) =
      fun _ ↦ ∫ τ, ∏ i ∈ S, χ (τ * X i) ∂μH := funext fun θ ↦ (hexp θ).symm
  rw [hconst] at hd
  have h0 : ∑ T ∈ S.powerset, (if T.card = 1 then (1 : ℝ) else 0) * IT T = 0 :=
    hd.unique (hasDerivAt_const (0 : ℝ) _)
  have e1 : ∑ T ∈ S.powerset, (if T.card = 1 then (1 : ℝ) else 0) * IT T =
      ∑ T ∈ S.powersetCard 1, IT T := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  have e2 : ∑ T ∈ S.powersetCard 1, IT T = ∑ i ∈ S, IT {i} := by
    rw [Finset.powersetCard_one]
    exact Finset.sum_map S ⟨_, Finset.singleton_injective⟩ IT
  have hfin : ∀ i ∈ S, IT {i} =
      ∫ τ, χ (τ * (Q * X i)) * ∏ j ∈ S.erase i, χ (τ * X j) ∂μH := by
    intro i _
    rw [hIT, Finset.sdiff_singleton_eq_erase]
    simp only [Finset.prod_singleton]
  rw [← Finset.sum_congr rfl hfin, ← e2, ← e1]
  exact h0

/-- **The step with one unit.** For `R`, `Q` as above with `χ (τ Q Q Y) = - χ (τ Y)`. -/
theorem integral_chi_first_step {R : ℝ → SU2Group} {Q : SU2Group}
    (hR : ∀ (τ X : SU2Group) (θ : ℝ),
      χ (τ * (R θ * X)) = Real.cos θ * χ (τ * X) + Real.sin θ * χ (τ * (Q * X)))
    (hQ : ∀ τ Y : SU2Group, χ (τ * (Q * (Q * Y))) = -χ (τ * Y))
    {ι : Type*} [DecidableEq ι] (Y : SU2Group) (S : Finset ι) (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ f ∈ S, ∫ τ, χ (τ * (Q * X f)) *
        (χ (τ * (Q * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH := by
  have h := sum_integral_unit_eq_zero hR (optSet S) (optFun (Q * Y) X)
  simp only [sum_optSet, prod_optSet_erase_none, optSet_erase_some, prod_optSet, optFun_none,
    optFun_some, hQ, neg_mul, integral_neg] at h
  linarith

/-- The step with a unit given by its first column. -/
theorem integral_chi_first_pair {Q : SU2Group} (u v : ℂ) (hu : u.re = 0)
    (hq : Complex.normSq u + Complex.normSq v = 1) (hQ : Q = su2OfPair u v hq)
    {ι : Type*} [DecidableEq ι] (Y : SU2Group) (S : Finset ι) (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ f ∈ S, ∫ τ, χ (τ * (Q * X f)) *
        (χ (τ * (Q * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH := by
  subst hQ
  exact integral_chi_first_step (R := rotU u v hu hq)
    (fun τ X θ ↦ chi_mul_rotU u v hu hq τ X θ) (fun τ Y ↦ chi_unit_sq u v hu hq τ Y) Y S X

/-! ## Section 3. The three units -/

theorem normSq_pair_I_zero : Complex.normSq Complex.I + Complex.normSq 0 = 1 := by simp

theorem normSq_pair_zero_one : Complex.normSq (0 : ℂ) + Complex.normSq 1 = 1 := by simp

theorem normSq_pair_zero_I : Complex.normSq (0 : ℂ) + Complex.normSq Complex.I = 1 := by simp

theorem qUnit_one_eq : qUnit 1 = su2OfPair Complex.I 0 normSq_pair_I_zero := rfl

theorem qUnit_two_eq : qUnit 2 = su2OfPair 0 1 normSq_pair_zero_one := rfl

theorem qUnit_three_eq : qUnit 3 = su2OfPair 0 Complex.I normSq_pair_zero_I := rfl

theorem chi_mul_qUnit_zero (τ Y : SU2Group) : χ (τ * (qUnit 0 * Y)) = χ (τ * Y) := by
  have h : col (qUnit 0 * Y) = col Y := by
    have e : qUnit 0 = su2OfPair 1 0 (by simp) := rfl
    rw [e, col_su2OfPair_mul]
    unfold col
    simp
  rw [charPlaq_mul_eq_lin, charPlaq_mul_eq_lin, h]

/-- **The sum over the three units other than the identity.** -/
theorem sum_three_units (τ Y X : SU2Group) :
    χ (τ * (qUnit 1 * Y)) * χ (τ * (qUnit 1 * X)) +
        χ (τ * (qUnit 2 * Y)) * χ (τ * (qUnit 2 * X)) +
        χ (τ * (qUnit 3 * Y)) * χ (τ * (qUnit 3 * X)) =
      2 * χ (X⁻¹ * Y) - χ (τ * Y) * χ (τ * X) := by
  have h := sum_qUnit (Y * τ) (X * τ)
  rw [Fin.sum_univ_four] at h
  have e : ∀ (a : Fin 4) (Z : SU2Group), χ (Z * τ * qUnit a) = χ (τ * (qUnit a * Z)) := by
    intro a Z
    rw [chi_mul_comm, ← mul_assoc, chi_mul_comm]
  have e2 : χ ((X * τ)⁻¹ * (Y * τ)) = χ (X⁻¹ * Y) := by
    have e3 : (X * τ)⁻¹ * (Y * τ) = τ⁻¹ * (X⁻¹ * Y * τ) := by group
    rw [e3, chi_mul_comm]
    congr 1
    group
  simp only [e] at h
  rw [chi_mul_qUnit_zero, chi_mul_qUnit_zero, e2] at h
  linarith

/-! ## Section 4. The first factor at every number of factors -/

/-- **The open bond at every number of factors.** -/
theorem integral_chi_first_all {ι : Type*} [DecidableEq ι] (Y : SU2Group) (S : Finset ι)
    (X : ι → SU2Group) :
    ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      4 / ((S.card : ℝ) + 3) * ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 *
        ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
  have h1 : ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ f ∈ S, ∫ τ, χ (τ * (qUnit 1 * X f)) *
        (χ (τ * (qUnit 1 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH :=
    integral_chi_first_pair Complex.I 0 Complex.I_re normSq_pair_I_zero qUnit_one_eq Y S X
  have h2 : ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ f ∈ S, ∫ τ, χ (τ * (qUnit 2 * X f)) *
        (χ (τ * (qUnit 2 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH :=
    integral_chi_first_pair 0 1 Complex.zero_re normSq_pair_zero_one qUnit_two_eq Y S X
  have h3 : ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      ∑ f ∈ S, ∫ τ, χ (τ * (qUnit 3 * X f)) *
        (χ (τ * (qUnit 3 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH :=
    integral_chi_first_pair 0 Complex.I Complex.zero_re normSq_pair_zero_I qUnit_three_eq Y S X
  -- the three steps for one factor, summed
  have hf : ∀ f ∈ S,
      ∫ τ, χ (τ * (qUnit 1 * X f)) *
          (χ (τ * (qUnit 1 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH +
        ∫ τ, χ (τ * (qUnit 2 * X f)) *
          (χ (τ * (qUnit 2 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH +
        ∫ τ, χ (τ * (qUnit 3 * X f)) *
          (χ (τ * (qUnit 3 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH =
      2 * χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH -
        ∫ τ, χ (τ * Y) * ∏ j ∈ S, χ (τ * X j) ∂μH := by
    intro f hfS
    have cE : Continuous fun τ : SU2Group ↦ ∏ j ∈ S.erase f, χ (τ * X j) :=
      continuous_prod_chi (S.erase f) X
    have c1 : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦ χ (τ * (qUnit a * X f)) *
        (χ (τ * (qUnit a * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) := fun a ↦
      (continuous_chi_mul _).mul ((continuous_chi_mul _).mul cE)
    have cA : Continuous fun τ : SU2Group ↦
        2 * χ ((X f)⁻¹ * Y) * ∏ j ∈ S.erase f, χ (τ * X j) := continuous_const.mul cE
    have cB : Continuous fun τ : SU2Group ↦ χ (τ * Y) * ∏ j ∈ S, χ (τ * X j) :=
      (continuous_chi_mul Y).mul (continuous_prod_chi S X)
    have i12 : Integrable (fun τ : SU2Group ↦
        χ (τ * (qUnit 1 * X f)) * (χ (τ * (qUnit 1 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) +
          χ (τ * (qUnit 2 * X f)) *
            (χ (τ * (qUnit 2 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j))) μH :=
      integrable_of_continuous_su2 ((c1 1).add (c1 2))
    rw [← integral_add (integrable_of_continuous_su2 (c1 1))
      (integrable_of_continuous_su2 (c1 2)),
      ← integral_add i12 (integrable_of_continuous_su2 (c1 3)),
      ← integral_const_mul,
      ← integral_sub (integrable_of_continuous_su2 cA) (integrable_of_continuous_su2 cB)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hp : χ (τ * X f) * ∏ j ∈ S.erase f, χ (τ * X j) = ∏ j ∈ S, χ (τ * X j) :=
      Finset.mul_prod_erase S (fun j ↦ χ (τ * X j)) hfS
    change χ (τ * (qUnit 1 * X f)) * (χ (τ * (qUnit 1 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) +
        χ (τ * (qUnit 2 * X f)) * (χ (τ * (qUnit 2 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) +
        χ (τ * (qUnit 3 * X f)) * (χ (τ * (qUnit 3 * Y)) * ∏ j ∈ S.erase f, χ (τ * X j)) =
      2 * χ ((X f)⁻¹ * Y) * ∏ j ∈ S.erase f, χ (τ * X j) -
        χ (τ * Y) * ∏ j ∈ S, χ (τ * X j)
    rw [← hp]
    linear_combination (∏ j ∈ S.erase f, χ (τ * X j)) * sum_three_units τ Y (X f)
  have key : ((S.card : ℝ) + 3) * ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      2 * ∑ f ∈ S, χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
    have h123 := Finset.sum_congr rfl hf
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h123
    have e : ∑ f ∈ S, 2 * χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
        2 * ∑ f ∈ S, χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      ring
    rw [e] at h123
    linarith
  have hT : ∑ f ∈ S, χ ((X f)⁻¹ * Y) / 2 * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
      (∑ f ∈ S, χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    ring
  have hpos : (0 : ℝ) < (S.card : ℝ) + 3 := by positivity
  have hL : ∫ τ, χ (τ * Y) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      2 * (∑ f ∈ S, χ ((X f)⁻¹ * Y) * ∫ τ, ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) /
        ((S.card : ℝ) + 3) := by
    rw [eq_div_iff hpos.ne']
    linarith
  rw [hT, hL]
  ring

/-! ## Section 5. The closed bond at every number of factors -/

/-- The open bond with the first factor at a unit and one more factor. -/
theorem integral_chi_first_unit_all {ι : Type*} [DecidableEq ι] (W : SU2Group)
    (S : Finset ι) (X : ι → SU2Group) (a : Fin 4) :
    ∫ τ, χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH =
      4 / ((S.card : ℝ) + 4) * (χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 *
          ∫ τ, ∏ f ∈ S, χ (τ * X f) ∂μH +
        ∑ f ∈ S, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) := by
  have h := integral_chi_first_all (qUnit a * W) (optSet S) (optFun (W * qUnit a) X)
  simp only [prod_optSet, sum_optSet, card_optSet, prod_optSet_erase_none, optSet_erase_some,
    optFun_none, optFun_some] at h
  have e : ((S.card + 1 : ℕ) : ℝ) + 3 = (S.card : ℝ) + 4 := by
    push_cast
    ring
  rw [e] at h
  exact h

/-- **The closed bond at every number of factors.** -/
theorem integral_chi_closed_all {ι : Type*} [DecidableEq ι] (W : SU2Group) (S : Finset ι)
    (X : ι → SU2Group) :
    ∫ τ, χ (τ * W * τ⁻¹ * W⁻¹) * ∏ f ∈ S, χ (τ * X f) ∂μH =
      4 / ((S.card : ℝ) + 4) * (χ W ^ 2 / 2 * ∫ τ, ∏ f ∈ S, χ (τ * X f) ∂μH +
        ∑ f ∈ S, 1 / 2 * ∫ τ, χ (τ * (W * X f * W⁻¹)) *
          ∏ j ∈ S.erase f, χ (τ * X j) ∂μH) := by
  have cP : Continuous fun τ : SU2Group ↦ ∏ f ∈ S, χ (τ * X f) := continuous_prod_chi S X
  have cT : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦
      χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) :=
    fun a ↦ (continuous_chi_mul _).mul ((continuous_chi_mul _).mul cP)
  -- the integrand as a sum over the units
  have hI : (fun τ : SU2Group ↦ χ (τ * W * τ⁻¹ * W⁻¹) * ∏ f ∈ S, χ (τ * X f)) =
      fun τ ↦ 1 / 2 * ∑ a : Fin 4,
        χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) := by
    funext τ
    rw [chi_commutator_eq τ W, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsum : ∫ τ, ∑ a : Fin 4,
      χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH =
      ∑ a : Fin 4, ∫ τ,
        χ (τ * (qUnit a * W)) * (χ (τ * (W * qUnit a)) * ∏ f ∈ S, χ (τ * X f)) ∂μH :=
    integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (cT a)
  -- the closing term
  have hclose : ∑ a : Fin 4, χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 = χ W ^ 2 := by
    have c2 : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦
        χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) :=
      fun a ↦ (continuous_chi_mul _).mul (continuous_chi_mul _)
    have h2 : ∀ a : Fin 4, χ ((W * qUnit a)⁻¹ * (qUnit a * W)) / 2 =
        ∫ τ, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH := fun a ↦
      (integral_charPlaq_mul_two (qUnit a * W) (W * qUnit a)).symm
    have h3 : ∫ τ, ∑ a : Fin 4, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH =
        ∑ a : Fin 4, ∫ τ, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) ∂μH :=
      integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (c2 a)
    have h4 : (fun τ : SU2Group ↦ ∑ a : Fin 4,
        χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a))) =
        fun τ ↦ 2 * χ (τ * W * τ⁻¹ * W⁻¹) := by
      funext τ
      rw [chi_commutator_eq τ W]
      have e : ∑ a : Fin 4, χ (τ * (qUnit a * W)) * χ (τ * (W * qUnit a)) =
          ∑ a : Fin 4, χ (τ * (W * qUnit a)) * χ (τ * (qUnit a * W)) :=
        Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [e]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← h3, h4, integral_const_mul,
      integral_commutator]
    ring
  -- the continuing terms
  have hcont : ∀ f : ι, ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
      ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
      ∫ τ, χ (τ * (W * X f * W⁻¹)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH := by
    intro f
    have cE : Continuous fun τ : SU2Group ↦ ∏ j ∈ S.erase f, χ (τ * X j) :=
      continuous_prod_chi (S.erase f) X
    have c3 : ∀ a : Fin 4, Continuous fun τ : SU2Group ↦ χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) :=
      fun a ↦ continuous_const.mul ((continuous_chi_mul _).mul cE)
    have h2 : ∀ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        ∫ τ, χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j) ∂μH =
        ∫ τ, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH := fun a ↦
      (integral_const_mul _ _).symm
    have h3 : ∫ τ, ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH =
        ∑ a : Fin 4, ∫ τ, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) ∂μH :=
      integral_finsetSum _ fun a _ ↦ integrable_of_continuous_su2 (c3 a)
    have h4 : (fun τ : SU2Group ↦ ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
        (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j))) =
        fun τ ↦ χ (τ * (W * X f * W⁻¹)) * ∏ j ∈ S.erase f, χ (τ * X j) := by
      funext τ
      have h5 := sum_qUnit_glue τ W (X f)
      have h6 : ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) / 2 *
          (χ (τ * (W * qUnit a)) * ∏ j ∈ S.erase f, χ (τ * X j)) =
          (1 / 2 * ∑ a : Fin 4, χ ((X f)⁻¹ * (qUnit a * W)) * χ (τ * (W * qUnit a))) *
            ∏ j ∈ S.erase f, χ (τ * X j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [h6, h5]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← h3, h4]
  rw [hI, integral_const_mul, hsum,
    Finset.sum_congr rfl fun a _ ↦ integral_chi_first_unit_all W S X a, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, hclose, Finset.sum_comm,
    Finset.sum_congr rfl fun f _ ↦ hcont f, ← Finset.mul_sum]
  ring

end

end Aperanton.SiteIntegralOfCharactersOfSU2AtEveryNumberOfFactors4D
