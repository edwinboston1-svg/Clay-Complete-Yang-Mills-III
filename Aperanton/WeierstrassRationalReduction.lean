/-
  Aperanton/WeierstrassRationalReduction.lean

  GENERAL WEIERSTRASS RATIONAL POINT REDUCTION MODULO GOOD PRIMES `p >= 5`, PRIME-TO-`p` TORSION
  INJECTIVITY, TWO-PRIME COPRIME TORSION TRIVIALITY, AND CONCRETE MORDELL-WEIL WITNESSES ON
  `389a1` (`y^2 + y = x^3 + x^2 - 2x`, `#E(Q)_tors = 1`, `rank E(Q) >= 2`) AND `11a1`
  (`y^2 + y = x^3 - x^2 - 10x - 20`, EXACT ORDER-5 TORSION AT `(5, 5)`).

  WHAT THIS FILE PROVES:
  1. `toShortPointEquiv`: for any `E : WeierstrassCurve ℤ` and any field `K` with `(2 : K) ≠ 0`
     and `(3 : K) ≠ 0`, completion of the square and cube `(X, Y) = (36x + 3b₂, 108(2y + a₁x + a₃))`
     defines an explicit group isomorphism `(E.baseChange K).toAffine.Point ≃+ (short (shortA E) (shortB E)).Point`,
     where `shortA E = -27 * E.c₄`, `shortB E = -54 * E.c₆`, and
     `4 * (shortA E)^3 + 27 * (shortB E)^2 = -(2^8 * 3^12) * E.Δ` (`-16 * (...) = 6^12 * E.Δ`).
  2. `ratValuationSubringAt p`, `ratModPHom p` (with `IsLocalHom`), and `weierstrassRatRedHom`:
     good-reduction `AddMonoidHom` `(E.baseChange ℚ).toAffine.Point →+ (E.baseChange (ZMod p)).toAffine.Point`
     for every prime `p ≥ 5` with `¬ ((p : ℤ) ∣ E.Δ)`, explicit coordinate reduction on `p`-integral
     and integral points, prime-to-`p` torsion injectivity (`eq_zero_of_torsion_prime_to_p_of_red_eq_zero`),
     and the two-prime coprime point-count torsion killer (`torsion_trivial_of_coprime_good_reductions`).
  3. Concrete rank-2 elliptic curve `curve389a1` (`y² + y = x³ + x² - 2x`, `Δ = 389`):
     unconditional `minimalModel389a1 : GlobalMinimalWeierstrassModel`, point counts `#E(𝔽₅) = 9` and
     `#E(𝔽₇) = 13`, unconditional torsion triviality `curve389a1_rat_torsion_trivial`, mod-23/mod-31
     2-descent coset bridge, and unconditional `ℤ`-linear independence of `P1_389 = (0, 0)` and
     `P2_389 = (-1, 1)` in `E389a1(ℚ)`.
  4. Concrete contrast curve `curve11a1` (`y² + y = x³ - x² - 10x - 20`, `Δ = -161051`):
     rational point `P_tors11 = (5, 5)` of exact order `5` in `E11a1(ℚ)`.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ReductionOfPoints
public import Aperanton.BSD389a1RankTwoCert
public import Aperanton.ClayMillenniumSpecBSD

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.WeierstrassRationalReduction

open WeierstrassCurve WeierstrassCurve.Affine
open Aperanton.ReductionOfPoints Aperanton.BSD389a1RankTwoCert Aperanton.ClayMillenniumSpecBSD

/-! ## 1. General-to-Short Weierstrass Group Isomorphism (`char K ∤ 6`) -/

/-- Short Weierstrass `A`-coefficient `-27 * c₄` associated to `E : WeierstrassCurve ℤ`
    under `(X, Y) = (36x + 3b₂, 108(2y + a₁x + a₃))`. -/
def shortA (E : WeierstrassCurve ℤ) : ℤ := -27 * E.c₄

/-- Short Weierstrass `B`-coefficient `-54 * c₆` associated to `E : WeierstrassCurve ℤ`
    under `(X, Y) = (36x + 3b₂, 108(2y + a₁x + a₃))`. -/
def shortB (E : WeierstrassCurve ℤ) : ℤ := -54 * E.c₆

/-- Exact polynomial identity `4 * (shortA E)^3 + 27 * (shortB E)^2 = -(2^8 * 3^12) * E.Δ`. -/
theorem short_disc_eq (E : WeierstrassCurve ℤ) :
    4 * (shortA E) ^ 3 + 27 * (shortB E) ^ 2 = -(2 ^ 8 * 3 ^ 12) * E.Δ := by
  simp only [shortA, shortB, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Multiplying by `-16` gives the full short-curve discriminant identity
    `-16 * (4 * (shortA E)^3 + 27 * (shortB E)^2) = 6^12 * E.Δ`. -/
theorem neg_sixteen_mul_short_disc_eq (E : WeierstrassCurve ℤ) :
    -16 * (4 * (shortA E) ^ 3 + 27 * (shortB E) ^ 2) = 6 ^ 12 * E.Δ := by
  rw [short_disc_eq]
  ring

/-- Over any field `K`, the discriminant of `short (shortA E : K) (shortB E : K)` is `6^12 * E.Δ`. -/
theorem short_curve_Δ_eq (E : WeierstrassCurve ℤ) {K : Type*} [Field K] :
    (short (shortA E : K) (shortB E : K)).Δ = (6 : K) ^ 12 * (E.Δ : K) := by
  rw [short_Δ]
  have h := congrArg (Int.cast : ℤ → K) (neg_sixteen_mul_short_disc_eq E)
  simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_pow] using h

/-- Forward `X`-coordinate `36 * x + 3 * b₂` completing the cube. -/
def toShortX (E : WeierstrassCurve ℤ) {K : Type*} [Field K] (x : K) : K :=
  36 * x + 3 * (E.b₂ : K)

/-- Forward `Y`-coordinate `108 * (2 * y + a₁ * x + a₃)` completing the square. -/
def toShortY (E : WeierstrassCurve ℤ) {K : Type*} [Field K] (x y : K) : K :=
  108 * (2 * y + (E.a₁ : K) * x + (E.a₃ : K))

/-- Inverse `x`-coordinate `(X - 3 * b₂) / 36`. -/
noncomputable def fromShortX (E : WeierstrassCurve ℤ) {K : Type*} [Field K] (X : K) : K :=
  (X - 3 * (E.b₂ : K)) / 36

/-- Inverse `y`-coordinate `(Y / 108 - a₁ * fromShortX E X - a₃) / 2`. -/
noncomputable def fromShortY (E : WeierstrassCurve ℤ) {K : Type*} [Field K] (X Y : K) : K :=
  (Y / 108 - (E.a₁ : K) * fromShortX E X - (E.a₃ : K)) / 2

section ShortIsoHelpers

variable {K : Type*} [Field K]

lemma six_ne_zero_of_two_three (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (6 : K) ≠ 0 := by
  have h : (6 : K) = 2 * 3 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h3

lemma thirtysix_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (36 : K) ≠ 0 := by
  have h : (36 : K) = 6 ^ 2 := by norm_num
  rw [h]
  exact pow_ne_zero 2 (six_ne_zero_of_two_three h2 h3)

lemma onezeroeight_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (108 : K) ≠ 0 := by
  have h : (108 : K) = 3 * 36 := by norm_num
  rw [h]
  exact mul_ne_zero h3 (thirtysix_ne_zero h2 h3)

lemma twoonesix_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (216 : K) ≠ 0 := by
  have h : (216 : K) = 2 * 108 := by norm_num
  rw [h]
  exact mul_ne_zero h2 (onezeroeight_ne_zero h2 h3)

lemma twelvesixty_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (1296 : K) ≠ 0 := by
  have h : (1296 : K) = 36 ^ 2 := by norm_num
  rw [h]
  exact pow_ne_zero 2 (thirtysix_ne_zero h2 h3)

lemma fortysixthousand_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (46656 : K) ≠ 0 := by
  have h : (46656 : K) = 6 ^ 6 := by norm_num
  rw [h]
  exact pow_ne_zero 6 (six_ne_zero_of_two_three h2 h3)

theorem fromShortX_toShortX (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x : K) : fromShortX E (toShortX E x) = x := by
  have h36 := thirtysix_ne_zero h2 h3
  unfold fromShortX toShortX
  field_simp [h36]
  ring

theorem fromShortY_toShortY (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x y : K) : fromShortY E (toShortX E x) (toShortY E x y) = y := by
  have h108 := onezeroeight_ne_zero h2 h3
  unfold fromShortY
  rw [fromShortX_toShortX E h2 h3 x]
  unfold toShortY
  field_simp [h2, h108]
  ring

theorem toShortX_fromShortX (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (X : K) : toShortX E (fromShortX E X) = X := by
  have h36 := thirtysix_ne_zero h2 h3
  unfold toShortX fromShortX
  field_simp [h36]
  ring

theorem toShortY_fromShortY (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (X Y : K) : toShortY E (fromShortX E X) (fromShortY E X Y) = Y := by
  have h108 := onezeroeight_ne_zero h2 h3
  unfold toShortY fromShortY
  field_simp [h2, h108]
  ring

/-- Polynomial identity relating the short equation at `(toShortX E x, toShortY E x y)` to the
    general Weierstrass equation of `E.baseChange K` at `(x, y)` with factor `46656 = 6^6`. -/
theorem toShort_poly_relation (E : WeierstrassCurve ℤ) (x y : K) :
    (toShortY E x y) ^ 2 -
      ((toShortX E x) ^ 3 + (shortA E : K) * (toShortX E x) + (shortB E : K)) =
    46656 * ((y ^ 2 + (E.a₁ : K) * x * y + (E.a₃ : K) * y) -
      (x ^ 3 + (E.a₂ : K) * x ^ 2 + (E.a₄ : K) * x + (E.a₆ : K))) := by
  simp only [toShortX, toShortY, shortA, shortB, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow]
  ring

theorem toShort_equation_iff (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x y : K) :
    (short (shortA E : K) (shortB E : K)).Equation (toShortX E x) (toShortY E x y) ↔
      (E.baseChange K).toAffine.Equation x y := by
  rw [equation_short, ← sub_eq_zero, toShort_poly_relation,
    mul_eq_zero, sub_eq_zero, WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
  exact or_iff_right (fortysixthousand_ne_zero h2 h3)

theorem toShort_nonsingular_iff (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x y : K) :
    (short (shortA E : K) (shortB E : K)).Nonsingular (toShortX E x) (toShortY E x y) ↔
      (E.baseChange K).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.nonsingular_iff',
    toShort_equation_iff E h2 h3 x y]
  apply and_congr_right'
  simp only [short, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, eq_intCast, zero_mul, mul_zero, add_zero, zero_sub]
  have hy_rel : 2 * toShortY E x y = 216 * (2 * y + (E.a₁ : K) * x + (E.a₃ : K)) := by
    unfold toShortY; ring
  have hx_rel : -(3 * (toShortX E x) ^ 2 + (shortA E : K)) =
      1296 * ((E.a₁ : K) * y - (3 * x ^ 2 + 2 * (E.a₂ : K) * x + (E.a₄ : K))) -
        648 * (E.a₁ : K) * (2 * y + (E.a₁ : K) * x + (E.a₃ : K)) := by
    simp only [toShortX, shortA, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow]
    ring
  have h216 := twoonesix_ne_zero h2 h3
  have h1296 := twelvesixty_ne_zero h2 h3
  rw [hy_rel, hx_rel]
  constructor
  · rintro (hx | hy)
    · by_cases hwy : 2 * y + (E.a₁ : K) * x + (E.a₃ : K) = 0
      · left
        intro hwx
        apply hx
        rw [hwx, hwy]
        ring
      · exact Or.inr hwy
    · exact Or.inr (right_ne_zero_of_mul hy)
  · rintro (hwx | hwy)
    · by_cases hy0 : 2 * y + (E.a₁ : K) * x + (E.a₃ : K) = 0
      · left
        rw [hy0, mul_zero, sub_zero]
        exact mul_ne_zero h1296 hwx
      · exact Or.inr (mul_ne_zero h216 hy0)
    · exact Or.inr (mul_ne_zero h216 hwy)

theorem fromShort_nonsingular (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {X Y : K} (H : (short (shortA E : K) (shortB E : K)).Nonsingular X Y) :
    (E.baseChange K).toAffine.Nonsingular (fromShortX E X) (fromShortY E X Y) := by
  rw [← toShort_nonsingular_iff E h2 h3, toShortX_fromShortX E h2 h3, toShortY_fromShortY E h2 h3]
  exact H

lemma toShort_opp_iff (E : WeierstrassCurve ℤ) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (x₁ x₂ y₁ y₂ : K) :
    (toShortX E x₁ = toShortX E x₂ ∧
      toShortY E x₁ y₁ = (short (shortA E : K) (shortB E : K)).negY (toShortX E x₂) (toShortY E x₂ y₂)) ↔
    (x₁ = x₂ ∧ y₁ = (E.baseChange K).toAffine.negY x₂ y₂) := by
  have h36 := thirtysix_ne_zero h2 h3
  have h216 := twoonesix_ne_zero h2 h3
  rw [negY_short]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₃, eq_intCast]
  constructor
  · rintro ⟨hx, hy⟩
    have hx' : x₁ = x₂ := by
      apply mul_left_cancel₀ h36
      unfold toShortX at hx
      linear_combination hx
    subst hx'
    refine ⟨rfl, ?_⟩
    have hy' : 216 * (y₁ - (-y₂ - (E.a₁ : K) * x₁ - (E.a₃ : K))) = 0 := by
      unfold toShortY at hy
      linear_combination hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left h216)
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    unfold toShortY
    ring

lemma toShort_slope_eq (E : WeierstrassCurve ℤ) [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x₁ y₁ x₂ y₂ : K}
    (h₁ : (E.baseChange K).toAffine.Equation x₁ y₁)
    (h₂ : (E.baseChange K).toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (E.baseChange K).toAffine.negY x₂ y₂)) :
    (short (shortA E : K) (shortB E : K)).slope
        (toShortX E x₁) (toShortX E x₂) (toShortY E x₁ y₁) (toShortY E x₂ y₂) =
      6 * (E.baseChange K).toAffine.slope x₁ x₂ y₁ y₂ + 3 * (E.a₁ : K) := by
  have h36 := thirtysix_ne_zero h2 h3
  have h216 := twoonesix_ne_zero h2 h3
  have hXY : ¬ (toShortX E x₁ = toShortX E x₂ ∧
      toShortY E x₁ y₁ = (short (shortA E : K) (shortB E : K)).negY (toShortX E x₂) (toShortY E x₂ y₂)) :=
    fun h ↦ hxy ((toShort_opp_iff E h2 h3 x₁ x₂ y₁ y₂).mp h)
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (E.baseChange K).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy_eq
    have hY : toShortY E x₁ y₁ ≠
        (short (shortA E : K) (shortB E : K)).negY (toShortX E x₁) (toShortY E x₁ y₁) :=
      fun h ↦ hXY ⟨rfl, h⟩
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
      negY_short]
    simp only [short, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, eq_intCast, zero_mul, mul_zero, add_zero, sub_zero]
    have hden : y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)) ≠ 0 := sub_ne_zero.mpr hy
    have h216den : 216 * (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K))) ≠ 0 := mul_ne_zero h216 hden
    have hYden_eq : toShortY E x₁ y₁ - -toShortY E x₁ y₁ =
        216 * (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K))) := by
      unfold toShortY; ring
    have hnum_eq : 3 * (toShortX E x₁) ^ 2 + (shortA E : K) =
        216 * (6 * (3 * x₁ ^ 2 + 2 * (E.a₂ : K) * x₁ + (E.a₄ : K) - (E.a₁ : K) * y₁) +
          3 * (E.a₁ : K) * (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) := by
      simp only [toShortX, shortA, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow]
      ring
    rw [hYden_eq]
    apply mul_right_cancel₀ h216den
    rw [div_mul_cancel₀ _ h216den, hnum_eq]
    have hrhs :
        (6 * ((3 * x₁ ^ 2 + 2 * (E.a₂ : K) * x₁ + (E.a₄ : K) - (E.a₁ : K) * y₁) /
          (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) + 3 * (E.a₁ : K)) *
          (216 * (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) =
        216 * (6 * (((3 * x₁ ^ 2 + 2 * (E.a₂ : K) * x₁ + (E.a₄ : K) - (E.a₁ : K) * y₁) /
          (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) *
          (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) +
          3 * (E.a₁ : K) * (y₁ - (-y₁ - (E.a₁ : K) * x₁ - (E.a₃ : K)))) := by ring
    rw [hrhs, div_mul_cancel₀ _ hden]
  · have hX : toShortX E x₁ ≠ toShortX E x₂ := by
      intro h
      apply hx
      apply mul_left_cancel₀ h36
      unfold toShortX at h
      linear_combination h
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hXdx : toShortX E x₁ - toShortX E x₂ = 36 * (x₁ - x₂) := by unfold toShortX; ring
    have hYdy : toShortY E x₁ y₁ - toShortY E x₂ y₂ =
        36 * (6 * (y₁ - y₂) + 3 * (E.a₁ : K) * (x₁ - x₂)) := by unfold toShortY; ring
    rw [hXdx, hYdy]
    field_simp [h36, hdx]

end ShortIsoHelpers

/-- **Deliverable 1 (`toShortPointEquiv`):** Explicit `AddEquiv` between `(E.baseChange K).toAffine.Point`
    and `(short (shortA E : K) (shortB E : K)).Point` whenever `(2 : K) ≠ 0` and `(3 : K) ≠ 0`. -/
noncomputable def toShortPointEquiv (E : WeierstrassCurve ℤ) {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (E.baseChange K).toAffine.Point ≃+ (short (shortA E : K) (shortB E : K)).Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h => .some (toShortX E x) (toShortY E x y) ((toShort_nonsingular_iff E h2 h3 x y).mpr h)
  invFun Q := match Q with
    | .zero => .zero
    | .some X Y H => .some (fromShortX E X) (fromShortY E X Y) (fromShort_nonsingular E h2 h3 H)
  left_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [Point.some.injEq]
      exact ⟨fromShortX_toShortX E h2 h3 x, fromShortY_toShortY E h2 h3 x y⟩
  right_inv := by
    rintro (_ | ⟨X, Y, H⟩)
    · rfl
    · simp only [Point.some.injEq]
      exact ⟨toShortX_fromShortX E h2 h3 X, toShortY_fromShortY E h2 h3 X Y⟩
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals simp only [← Point.zero_def, zero_add, add_zero]
    by_cases hxy : x₁ = x₂ ∧ y₁ = (E.baseChange K).toAffine.negY x₂ y₂
    · have hXY := (toShort_opp_iff E h2 h3 x₁ x₂ y₁ y₂).mpr hxy
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hXY.1 hXY.2]
    · have hXY : ¬ (toShortX E x₁ = toShortX E x₂ ∧
          toShortY E x₁ y₁ = (short (shortA E : K) (shortB E : K)).negY (toShortX E x₂) (toShortY E x₂ y₂)) :=
        fun h ↦ hxy ((toShort_opp_iff E h2 h3 x₁ x₂ y₁ y₂).mp h)
      rw [Point.add_some hxy, Point.add_some hXY]
      dsimp only
      rw [Point.some.injEq]
      have hslope := toShort_slope_eq E h2 h3 h₁.1 h₂.1 hxy
      rw [hslope, addX_short, addY_short]
      set ℓ := (E.baseChange K).toAffine.slope x₁ x₂ y₁ y₂
      simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, eq_intCast, toShortX, toShortY, WeierstrassCurve.b₂,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      constructor <;> ring

@[simp]
theorem toShortPointEquiv_zero (E : WeierstrassCurve ℤ) {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    toShortPointEquiv E h2 h3 0 = 0 := rfl

@[simp]
theorem toShortPointEquiv_some (E : WeierstrassCurve ℤ) {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : K}
    (h : (E.baseChange K).toAffine.Nonsingular x y) :
    toShortPointEquiv E h2 h3 (.some x y h) =
      .some (toShortX E x) (toShortY E x y) ((toShort_nonsingular_iff E h2 h3 x y).mpr h) := rfl

@[simp]
theorem toShortPointEquiv_symm_zero (E : WeierstrassCurve ℤ) {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (toShortPointEquiv E h2 h3).symm 0 = 0 := rfl

@[simp]
theorem toShortPointEquiv_symm_some (E : WeierstrassCurve ℤ) {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {X Y : K}
    (H : (short (shortA E : K) (shortB E : K)).Nonsingular X Y) :
    (toShortPointEquiv E h2 h3).symm (.some X Y H) =
      .some (fromShortX E X) (fromShortY E X Y) (fromShort_nonsingular E h2 h3 H) := rfl

/-! ## 2. `p`-adic Valuation Subring of `ℚ`, Mod-`p` Local Ring Hom, and Good-Reduction Homomorphism -/

lemma not_dvd_den_of_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ (p ∣ b)) (hq : q = (a : ℚ) / (b : ℚ)) : ¬ (p ∣ q.den) := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  have hqb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heqQ : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hcrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    exact (div_eq_div_iff hqd0 hqb0).mp heqQ
  have hcrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have habs : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hcrossZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
  have hden_dvd_b : q.den ∣ b := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact fun hp_den ↦ hb (dvd_trans hp_den hden_dvd_b)

/-- The `p`-adic valuation subring `ℤ_(p) = { q : ℚ | ¬ (p ∣ q.den) }` of `ℚ` at a prime `p`. -/
def ratValuationSubringAt (p : ℕ) [hp : Fact p.Prime] : ValuationSubring ℚ where
  carrier := { q : ℚ | ¬ (p ∣ q.den) }
  zero_mem' := by
    change ¬ (p ∣ (0 : ℚ).den)
    rw [Rat.zero_den]
    exact hp.out.not_dvd_one
  one_mem' := by
    change ¬ (p ∣ (1 : ℚ).den)
    rw [Rat.one_den]
    exact hp.out.not_dvd_one
  add_mem' {x y} hx hy := by
    have hxy_den : ¬ (p ∣ x.den * y.den) := fun h ↦ (hp.out.dvd_mul.mp h).elim hx hy
    have hxy_eq : x + y =
        ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
      have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      field_simp [hxd, hyd]
    exact not_dvd_den_of_eq_div hxy_den hxy_eq
  neg_mem' {x} hx := by
    have hx_eq : -x = ((-x.num : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x]
      push_cast
      ring
    exact not_dvd_den_of_eq_div hx hx_eq
  mul_mem' {x y} hx hy := by
    have hxy_den : ¬ (p ∣ x.den * y.den) := fun h ↦ (hp.out.dvd_mul.mp h).elim hx hy
    have hxy_eq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      ring
    exact not_dvd_den_of_eq_div hxy_den hxy_eq
  mem_or_inv_mem' x := by
    by_cases hx : ¬ (p ∣ x.den)
    · exact Or.inl hx
    · right
      have hp_den : p ∣ x.den := not_not.mp hx
      have hnot_num : ¬ (p ∣ x.num.natAbs) := by
        intro hp_num
        have hgcd : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hp_num hp_den
        rw [x.reduced] at hgcd
        exact hp.out.not_dvd_one hgcd
      rcases Int.natAbs_eq x.num with hnum | hnum
      · have hinv_eq : x⁻¹ = ((x.den : ℤ) : ℚ) / (x.num.natAbs : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den x, hnum]
          simp only [Int.cast_natCast, inv_div]
        exact not_dvd_den_of_eq_div hnot_num hinv_eq
      · have hinv_eq : x⁻¹ = (-(x.den : ℤ) : ℚ) / (x.num.natAbs : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den x, hnum]
          simp only [Int.cast_neg, Int.cast_natCast, neg_div, inv_neg, inv_div]
        exact not_dvd_den_of_eq_div hnot_num hinv_eq

@[simp]
theorem mem_ratValuationSubringAt (p : ℕ) [Fact p.Prime] (q : ℚ) :
    q ∈ ratValuationSubringAt p ↔ ¬ (p ∣ q.den) := Iff.rfl

theorem intCast_mem_ratValuationSubringAt (p : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    (n : ℚ) ∈ ratValuationSubringAt p :=
  not_dvd_den_of_eq_div hp.out.not_dvd_one (by simp : (n : ℚ) = (n : ℚ) / ((1 : ℕ) : ℚ))

/-- Explicit integer embedding into `ratValuationSubringAt p` whose underlying rational is
    definitionally `(n : ℚ)`. -/
def intToRatValSubring (p : ℕ) [Fact p.Prime] (n : ℤ) : ratValuationSubringAt p :=
  ⟨(n : ℚ), intCast_mem_ratValuationSubringAt p n⟩

@[simp]
theorem coe_intToRatValSubring (p : ℕ) [Fact p.Prime] (n : ℤ) :
    ((intToRatValSubring p n : ratValuationSubringAt p) : ℚ) = (n : ℚ) := rfl

/-- Reduction of a rational `q` modulo `p`: `(q.num : ZMod p) * (q.den : ZMod p)⁻¹`. -/
def ratModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

theorem ratModP_eq_of_eq_div {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : ¬ (p ∣ b)) (hq : q = (a : ℚ) / (b : ℚ)) :
    ratModP p q = (a : ZMod p) * (b : ZMod p)⁻¹ := by
  have hq_mem : ¬ (p ∣ q.den) := not_dvd_den_of_eq_div hb hq
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ dvd_zero p)
  have hqb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heqQ : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hcrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hqd0 hqb0).mp heqQ
  have hcrossM : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hcrossZ
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have hbZ : (b : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff b p).not.mpr hb
  have hdZ : (q.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff q.den p).not.mpr hq_mem
  unfold ratModP
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hdZ hbZ]
  exact hcrossM

@[simp]
theorem ratModP_intCast (p : ℕ) [hp : Fact p.Prime] (n : ℤ) :
    ratModP p (n : ℚ) = (n : ZMod p) := by
  rw [ratModP_eq_of_eq_div hp.out.not_dvd_one (a := n) (b := 1) (by simp)]
  simp

@[simp]
theorem ratModP_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ratModP p (n : ℚ) = (n : ZMod p) := by
  simpa using ratModP_intCast p (n : ℤ)

/-- Local ring homomorphism `ratValuationSubringAt p →+* ZMod p` sending `q` to
    `(q.num : ZMod p) * (q.den : ZMod p)⁻¹`. -/
def ratModPHom (p : ℕ) [hp : Fact p.Prime] : ratValuationSubringAt p →+* ZMod p where
  toFun q := ratModP p q.1
  map_zero' := by simpa using ratModP_intCast p 0
  map_one' := by simpa using ratModP_intCast p 1
  map_add' x y := by
    have hxy_den : ¬ (p ∣ x.1.den * y.1.den) := fun h ↦ (hp.out.dvd_mul.mp h).elim x.2 y.2
    have hxy_eq : (x + y : ratValuationSubringAt p).1 =
        ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
          ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 + y.1 = _
      have hxd : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hyd : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast
      field_simp [hxd, hyd]
    rw [ratModP_eq_of_eq_div hxy_den hxy_eq]
    have hxdZ : (x.1.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff x.1.den p).not.mpr x.2
    have hydZ : (y.1.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff y.1.den p).not.mpr y.2
    unfold ratModP
    push_cast
    field_simp [hxdZ, hydZ]
  map_mul' x y := by
    have hxy_den : ¬ (p ∣ x.1.den * y.1.den) := fun h ↦ (hp.out.dvd_mul.mp h).elim x.2 y.2
    have hxy_eq : (x * y : ratValuationSubringAt p).1 =
        ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 * y.1 = _
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast
      ring
    rw [ratModP_eq_of_eq_div hxy_den hxy_eq]
    have hxdZ : (x.1.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff x.1.den p).not.mpr x.2
    have hydZ : (y.1.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff y.1.den p).not.mpr y.2
    unfold ratModP
    push_cast
    field_simp [hxdZ, hydZ]

@[simp]
theorem ratModPHom_apply (p : ℕ) [Fact p.Prime] (q : ratValuationSubringAt p) :
    ratModPHom p q = ratModP p q.1 := rfl

@[simp]
theorem ratModPHom_intToRatValSubring (p : ℕ) [Fact p.Prime] (n : ℤ) :
    ratModPHom p (intToRatValSubring p n) = (n : ZMod p) :=
  ratModP_intCast p n

/-- `ratModPHom p` is a local ring homomorphism: any element with unit residue in `ZMod p`
    is a unit in `ratValuationSubringAt p`. -/
instance instIsLocalHomRatModPHom (p : ℕ) [Fact p.Prime] : IsLocalHom (ratModPHom p) where
  map_nonunit x hx := by
    have hnz : ratModP p x.1 ≠ 0 := hx.ne_zero
    unfold ratModP at hnz
    have hnumZ : (x.1.num : ZMod p) ≠ 0 := left_ne_zero_of_mul hnz
    have hnot_dvd_num : ¬ ((p : ℤ) ∣ x.1.num) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.1.num p).not.mp hnumZ
    have hnot_abs : ¬ (p ∣ x.1.num.natAbs) := by
      rwa [Int.natCast_dvd] at hnot_dvd_num
    have hx0 : x.1 ≠ 0 := by
      intro h0
      rw [h0, Rat.zero_num, Int.cast_zero] at hnumZ
      exact hnumZ rfl
    have hinv_mem : x.1⁻¹ ∈ ratValuationSubringAt p := by
      rw [mem_ratValuationSubringAt]
      rcases Int.natAbs_eq x.1.num with hnum | hnum
      · have hinv_eq : x.1⁻¹ = ((x.1.den : ℤ) : ℚ) / (x.1.num.natAbs : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den x.1, hnum]
          simp only [Int.cast_natCast, inv_div]
        exact not_dvd_den_of_eq_div hnot_abs hinv_eq
      · have hinv_eq : x.1⁻¹ = (-(x.1.den : ℤ) : ℚ) / (x.1.num.natAbs : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den x.1, hnum]
          simp only [Int.cast_neg, Int.cast_natCast, neg_div, inv_neg, inv_div]
        exact not_dvd_den_of_eq_div hnot_abs hinv_eq
    exact IsUnit.of_mul_eq_one ⟨x.1⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

lemma two_ne_zero_zmod_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

lemma three_ne_zero_zmod_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Good reduction of the associated short curve at any prime `p ≥ 5` not dividing `E.Δ`. -/
theorem good_short_at_prime (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ)) :
    Good (ratValuationSubringAt p)
      (intToRatValSubring p (shortA E)) (intToRatValSubring p (shortB E)) where
  h2 := by
    apply isUnit_of_residue_ne_zero (ρ := ratModPHom p)
    simpa only [map_ofNat] using two_ne_zero_zmod_of_ge_five hp5
  hΔ := by
    apply isUnit_of_residue_ne_zero (ρ := ratModPHom p)
    simp only [map_add, map_mul, map_pow, map_ofNat, ratModPHom_intToRatValSubring]
    have hid := congrArg (Int.cast : ℤ → ZMod p) (short_disc_eq E)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at hid
    rw [hid]
    have h2 := two_ne_zero_zmod_of_ge_five hp5
    have h3 := three_ne_zero_zmod_of_ge_five hp5
    have hΔZ : (E.Δ : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd E.Δ p).not.mpr hgood
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 12 h3))) hΔZ

/-- Group isomorphism across equal short-Weierstrass coefficients. -/
def shortPointCongr {F : Type*} [Field F] [DecidableEq F] {a₁ a₂ b₁ b₂ : F}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (short a₁ b₁).Point ≃+ (short a₂ b₂).Point :=
  ha ▸ hb ▸ AddEquiv.refl _

theorem shortPointCongr_some {F : Type*} [Field F] [DecidableEq F] {a₁ a₂ b₁ b₂ : F}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {x y : F} (h₁ : (short a₁ b₁).Nonsingular x y)
    (h₂ : (short a₂ b₂).Nonsingular x y) :
    shortPointCongr ha hb (.some x y h₁) = .some x y h₂ := by
  subst ha; subst hb; rfl

theorem point_some_congr {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F}
    {x₁ y₁ x₂ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx
  subst hy
  rfl

/-- **Deliverable 2 (`weierstrassRatRedHom`):** Good-reduction group homomorphism
    `(E.baseChange ℚ).toAffine.Point →+ (E.baseChange (ZMod p)).toAffine.Point`
    for any integral Weierstrass curve `E` and prime `p ≥ 5` with `¬ ((p : ℤ) ∣ E.Δ)`. -/
noncomputable def weierstrassRatRedHom (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ)) :
    (E.baseChange ℚ).toAffine.Point →+ (E.baseChange (ZMod p)).toAffine.Point :=
  let eQ := toShortPointEquiv E (K := ℚ) (by norm_num) (by norm_num)
  let hg := good_short_at_prime E p hp5 hgood
  let rHom := redHom (ratModPHom p) hg
  let cFp := shortPointCongr (ratModPHom_intToRatValSubring p (shortA E))
    (ratModPHom_intToRatValSubring p (shortB E))
  let eFp := (toShortPointEquiv E (K := ZMod p)
    (two_ne_zero_zmod_of_ge_five hp5) (three_ne_zero_zmod_of_ge_five hp5)).symm
  eFp.toAddMonoidHom.comp (cFp.toAddMonoidHom.comp (rHom.comp eQ.toAddMonoidHom))

theorem weierstrassRatRedHom_apply (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ))
    (P : (E.baseChange ℚ).toAffine.Point) :
    weierstrassRatRedHom E p hp5 hgood P =
      (toShortPointEquiv E (K := ZMod p)
        (two_ne_zero_zmod_of_ge_five hp5) (three_ne_zero_zmod_of_ge_five hp5)).symm
      (shortPointCongr (ratModPHom_intToRatValSubring p (shortA E))
        (ratModPHom_intToRatValSubring p (shortB E))
        (red (ratModPHom p) (good_short_at_prime E p hp5 hgood)
          (toShortPointEquiv E (K := ℚ) (by norm_num) (by norm_num) P))) := rfl

/-- Nonsingularity of the coordinatewise mod-`p` reduction `(ratModP p x, ratModP p y)` for any
    `p`-integral rational point `(x, y)` on `E(ℚ)` when `¬ ((p : ℤ) ∣ E.Δ)`. -/
theorem nonsingular_ratModP (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hgood : ¬ ((p : ℤ) ∣ E.Δ)) {x y : ℚ}
    (h : (E.baseChange ℚ).toAffine.Nonsingular x y)
    (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den)) :
    (E.baseChange (ZMod p)).toAffine.Nonsingular (ratModP p x) (ratModP p y) := by
  have hΔ_nz : (E.baseChange (ZMod p)).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd E.Δ p).not.mpr hgood
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ_nz).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
  let xA : ratValuationSubringAt p := ⟨x, hx⟩
  let yA : ratValuationSubringAt p := ⟨y, hy⟩
  have heqQ := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast] at heqQ
  have heqA : yA ^ 2 + intToRatValSubring p E.a₁ * xA * yA + intToRatValSubring p E.a₃ * yA =
      xA ^ 3 + intToRatValSubring p E.a₂ * xA ^ 2 + intToRatValSubring p E.a₄ * xA +
        intToRatValSubring p E.a₆ := by
    apply Subtype.ext
    simpa using heqQ
  have heqFp := congrArg (ratModPHom p) heqA
  simpa only [map_add, map_mul, map_pow, ratModPHom_apply, coe_intToRatValSubring, ratModP_intCast]
    using heqFp

/-- **Explicit Coordinate Reduction (`weierstrassRatRedHom_some`):** On any `p`-integral rational point
    `(x, y)` (`¬ (p ∣ x.den)` and `¬ (p ∣ y.den)`), `weierstrassRatRedHom` reduces both coordinates
    directly via `ratModP p`. -/
theorem weierstrassRatRedHom_some (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ)) {x y : ℚ}
    (h : (E.baseChange ℚ).toAffine.Nonsingular x y)
    (hx : ¬ (p ∣ x.den)) (hy : ¬ (p ∣ y.den)) :
    weierstrassRatRedHom E p hp5 hgood (.some x y h) =
      .some (ratModP p x) (ratModP p y) (nonsingular_ratModP E p hgood h hx hy) := by
  rw [weierstrassRatRedHom_apply, toShortPointEquiv_some]
  let xA : ratValuationSubringAt p := ⟨x, hx⟩
  let yA : ratValuationSubringAt p := ⟨y, hy⟩
  let XA : ratValuationSubringAt p := 36 * xA + 3 * intToRatValSubring p E.b₂
  let YA : ratValuationSubringAt p :=
    108 * (2 * yA + intToRatValSubring p E.a₁ * xA + intToRatValSubring p E.a₃)
  have hXA : toShortX E x = (XA : ℚ) := rfl
  have hYA : toShortY E x y = (YA : ℚ) := rfl
  have hg := good_short_at_prime E p hp5 hgood
  have hns_Q : (curveK (ratValuationSubringAt p)
      (intToRatValSubring p (shortA E)) (intToRatValSubring p (shortB E))).Nonsingular
      (toShortX E x) (toShortY E x y) :=
    (toShort_nonsingular_iff E (by norm_num) (by norm_num) x y).mpr h
  have hns_res : (curveAlong (ratModPHom p)
      (intToRatValSubring p (shortA E)) (intToRatValSubring p (shortB E))).Nonsingular
      (ratModPHom p XA) (ratModPHom p YA) :=
    nonsingular_res (ratModPHom p) hg (x := XA) (y := YA) hns_Q.1
  have hred_eq : red (ratModPHom p) hg (Point.some (toShortX E x) (toShortY E x y) hns_Q) =
      Point.some (ratModPHom p XA) (ratModPHom p YA) hns_res :=
    red_some_eq (ratModPHom p) hg hns_Q XA YA hXA hYA hns_res
  change (toShortPointEquiv E _ _).symm (shortPointCongr _ _
    (red (ratModPHom p) hg (Point.some (toShortX E x) (toShortY E x y) hns_Q))) = _
  rw [hred_eq]
  have h2Fp := two_ne_zero_zmod_of_ge_five hp5
  have h3Fp := three_ne_zero_zmod_of_ge_five hp5
  have hXFp : ratModPHom p XA = toShortX E (ratModP p x) := by
    simp only [XA, map_add, map_mul, map_ofNat, ratModPHom_apply, coe_intToRatValSubring,
      ratModP_intCast, toShortX]
    rfl
  have hYFp : ratModPHom p YA = toShortY E (ratModP p x) (ratModP p y) := by
    simp only [YA, map_add, map_mul, map_ofNat, ratModPHom_apply, coe_intToRatValSubring,
      ratModP_intCast, toShortY]
    rfl
  have hns_shortFp : (short (shortA E : ZMod p) (shortB E : ZMod p)).Nonsingular
      (ratModPHom p XA) (ratModPHom p YA) := by
    rw [hXFp, hYFp]
    exact (toShort_nonsingular_iff E h2Fp h3Fp _ _).mpr (nonsingular_ratModP E p hgood h hx hy)
  rw [shortPointCongr_some _ _ hns_res hns_shortFp, toShortPointEquiv_symm_some,
    Point.some.injEq, hXFp, hYFp]
  exact ⟨fromShortX_toShortX E h2Fp h3Fp _, fromShortY_toShortY E h2Fp h3Fp _ _⟩

/-- Nonsingularity of `(x : ZMod p, y : ZMod p)` for any integral point `(x, y)` on `E(ℚ)`. -/
theorem nonsingular_intModP (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hgood : ¬ ((p : ℤ) ∣ E.Δ)) {x y : ℤ}
    (h : (E.baseChange ℚ).toAffine.Nonsingular (x : ℚ) (y : ℚ)) :
    (E.baseChange (ZMod p)).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) := by
  simpa only [ratModP_intCast] using
    nonsingular_ratModP E p hgood h
      (intCast_mem_ratValuationSubringAt p x) (intCast_mem_ratValuationSubringAt p y)

/-- Explicit coordinate reduction on integral rational points `(x : ℚ, y : ℚ)`. -/
theorem weierstrassRatRedHom_int_some (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ)) (x y : ℤ)
    (h : (E.baseChange ℚ).toAffine.Nonsingular (x : ℚ) (y : ℚ)) :
    weierstrassRatRedHom E p hp5 hgood (.some (x : ℚ) (y : ℚ) h) =
      .some (x : ZMod p) (y : ZMod p) (nonsingular_intModP E p hgood h) :=
  (weierstrassRatRedHom_some E p hp5 hgood h
    (intCast_mem_ratValuationSubringAt p x) (intCast_mem_ratValuationSubringAt p y)).trans
    (point_some_congr (ratModP_intCast p x) (ratModP_intCast p y) _ _)

/-- **Prime-to-`p` Torsion Injectivity (`eq_zero_of_torsion_prime_to_p_of_red_eq_zero`):**
    The kernel of `weierstrassRatRedHom E p` contains no nonzero `n`-torsion for `p ∤ n`. -/
theorem eq_zero_of_torsion_prime_to_p_of_red_eq_zero (E : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hgood : ¬ ((p : ℤ) ∣ E.Δ))
    {P : (E.baseChange ℚ).toAffine.Point} {n : ℕ}
    (_hn : 0 < n) (hp_ndvd : ¬ (p ∣ n)) (htors : n • P = 0)
    (hred : weierstrassRatRedHom E p hp5 hgood P = 0) : P = 0 := by
  let eQ := toShortPointEquiv E (K := ℚ) (by norm_num) (by norm_num)
  let hg := good_short_at_prime E p hp5 hgood
  let cFp := shortPointCongr (ratModPHom_intToRatValSubring p (shortA E))
    (ratModPHom_intToRatValSubring p (shortB E))
  let eFp := (toShortPointEquiv E (K := ZMod p)
    (two_ne_zero_zmod_of_ge_five hp5) (three_ne_zero_zmod_of_ge_five hp5)).symm
  have hred_short : red (ratModPHom p) hg (eQ P) = 0 := by
    have h1 : eFp (cFp (red (ratModPHom p) hg (eQ P))) = 0 := by
      rw [← weierstrassRatRedHom_apply E p hp5 hgood P]
      exact hred
    have h2 : cFp (red (ratModPHom p) hg (eQ P)) = 0 :=
      eFp.injective (h1.trans (map_zero eFp).symm)
    exact cFp.injective (h2.trans (map_zero cFp).symm)
  have hn_unit : IsUnit (n : ratValuationSubringAt p) := by
    apply isUnit_of_residue_ne_zero (ρ := ratModPHom p)
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff n p).not.mpr hp_ndvd
  have hQ0 : eQ P = 0 := by
    by_contra hQ_ne
    have hnsmul : n • (eQ P) = 0 := by
      rw [← map_nsmul, htors, map_zero]
    exact nsmul_ne_zero_of_red_eq_zero (ratModPHom p) hg hn_unit hred_short hQ_ne hnsmul
  exact eQ.injective (hQ0.trans (map_zero eQ).symm)

private lemma prime_dvd_natCard_of_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {x : G} (hx : x ≠ 0) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓx : ℓ • x = 0) :
    ℓ ∣ Nat.card G := by
  by_contra hndvd
  have hcop : Nat.Coprime ℓ (Nat.card G) := hℓ.coprime_iff_not_dvd.mpr hndvd
  have hbez := Nat.gcd_eq_gcd_ab ℓ (Nat.card G)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hcard : Nat.card G • x = 0 := card_nsmul_eq_zero'
  have hx1 : x = (1 : ℤ) • x := (one_zsmul x).symm
  rw [hbez, add_zsmul, mul_comm (ℓ : ℤ), mul_zsmul, mul_comm (Nat.card G : ℤ), mul_zsmul,
    natCast_zsmul, natCast_zsmul, hℓx, hcard, smul_zero, smul_zero, add_zero] at hx1
  exact hx hx1

/-- **Two-Prime Coprime Point-Count Torsion Killer (`torsion_trivial_of_coprime_good_reductions`):**
    If `E` has good reduction at distinct primes `p₁, p₂ ≥ 5` with coprime point counts
    `#E(𝔽_{p₁})` and `#E(𝔽_{p₂})` such that `p₁ ∤ #E(𝔽_{p₂})` and `p₂ ∤ #E(𝔽_{p₁})`, then
    `E(ℚ)` is unconditionally torsion-free! -/
theorem torsion_trivial_of_coprime_good_reductions (E : WeierstrassCurve ℤ)
    (p₁ p₂ : ℕ) [hp₁P : Fact p₁.Prime] [hp₂P : Fact p₂.Prime]
    (hp₁ : 5 ≤ p₁) (hp₂ : 5 ≤ p₂) (hne : p₁ ≠ p₂)
    (hg₁ : ¬ ((p₁ : ℤ) ∣ E.Δ)) (hg₂ : ¬ ((p₂ : ℤ) ∣ E.Δ))
    (hcop : Nat.Coprime (Nat.card (E.baseChange (ZMod p₁)).toAffine.Point)
      (Nat.card (E.baseChange (ZMod p₂)).toAffine.Point))
    (hndvd₁ : ¬ (p₁ ∣ Nat.card (E.baseChange (ZMod p₂)).toAffine.Point))
    (hndvd₂ : ¬ (p₂ ∣ Nat.card (E.baseChange (ZMod p₁)).toAffine.Point)) :
    ∀ (P : (E.baseChange ℚ).toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0 := by
  suffices h_ind : ∀ (n : ℕ), 0 < n → ∀ (P : (E.baseChange ℚ).toAffine.Point),
      n • P = 0 → P = 0 by
    intro P n hn htors
    exact h_ind n hn P htors
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn P htors
    by_cases hn1 : n = 1
    · subst hn1; simpa using htors
    · have hn2 : 2 ≤ n := by omega
      let ℓ := n.minFac
      have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
      have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm_eq; omega
        · exact hpos
      have hm_lt : m < n := by nlinarith
      let Q := m • P
      have hℓQ : ℓ • Q = 0 := by
        dsimp only [Q]
        rw [← mul_nsmul', ← hm_eq]
        exact htors
      by_cases hQ0 : Q = 0
      · exact ih m hm_lt hm_pos P hQ0
      · exfalso
        by_cases hℓ1 : ℓ = p₁
        · have hp1Q : p₁ • Q = 0 := hℓ1 ▸ hℓQ
          have hp2_ndvd_p1 : ¬ (p₂ ∣ p₁) := fun hdvd ↦
            hne ((hp₁P.out.dvd_iff_eq hp₂P.out.ne_one).mp hdvd)
          let R₂ := weierstrassRatRedHom E p₂ hp₂ hg₂ Q
          have hR₂_ne : R₂ ≠ 0 := fun h0 ↦
            hQ0 (eq_zero_of_torsion_prime_to_p_of_red_eq_zero E p₂ hp₂ hg₂
              hp₁P.out.pos hp2_ndvd_p1 hp1Q h0)
          have hℓR₂ : p₁ • R₂ = 0 := by
            dsimp only [R₂]
            rw [← map_nsmul, hp1Q, map_zero]
          exact hndvd₁ (prime_dvd_natCard_of_nsmul_eq_zero hR₂_ne hp₁P.out hℓR₂)
        · by_cases hℓ2 : ℓ = p₂
          · have hp2Q : p₂ • Q = 0 := hℓ2 ▸ hℓQ
            have hp1_ndvd_p2 : ¬ (p₁ ∣ p₂) := fun hdvd ↦
              hne ((hp₂P.out.dvd_iff_eq hp₁P.out.ne_one).mp hdvd).symm
            let R₁ := weierstrassRatRedHom E p₁ hp₁ hg₁ Q
            have hR₁_ne : R₁ ≠ 0 := fun h0 ↦
              hQ0 (eq_zero_of_torsion_prime_to_p_of_red_eq_zero E p₁ hp₁ hg₁
                hp₂P.out.pos hp1_ndvd_p2 hp2Q h0)
            have hℓR₁ : p₂ • R₁ = 0 := by
              dsimp only [R₁]
              rw [← map_nsmul, hp2Q, map_zero]
            exact hndvd₂ (prime_dvd_natCard_of_nsmul_eq_zero hR₁_ne hp₂P.out hℓR₁)
          · have hp1_ndvd : ¬ (p₁ ∣ ℓ) := fun hdvd ↦
              hℓ1 ((hℓ_prime.dvd_iff_eq hp₁P.out.ne_one).mp hdvd)
            have hp2_ndvd : ¬ (p₂ ∣ ℓ) := fun hdvd ↦
              hℓ2 ((hℓ_prime.dvd_iff_eq hp₂P.out.ne_one).mp hdvd)
            let R₁ := weierstrassRatRedHom E p₁ hp₁ hg₁ Q
            let R₂ := weierstrassRatRedHom E p₂ hp₂ hg₂ Q
            have hR₁_ne : R₁ ≠ 0 := fun h0 ↦
              hQ0 (eq_zero_of_torsion_prime_to_p_of_red_eq_zero E p₁ hp₁ hg₁
                hℓ_prime.pos hp1_ndvd hℓQ h0)
            have hR₂_ne : R₂ ≠ 0 := fun h0 ↦
              hQ0 (eq_zero_of_torsion_prime_to_p_of_red_eq_zero E p₂ hp₂ hg₂
                hℓ_prime.pos hp2_ndvd hℓQ h0)
            have hℓR₁ : ℓ • R₁ = 0 := by dsimp only [R₁]; rw [← map_nsmul, hℓQ, map_zero]
            have hℓR₂ : ℓ • R₂ = 0 := by dsimp only [R₂]; rw [← map_nsmul, hℓQ, map_zero]
            have hd1 := prime_dvd_natCard_of_nsmul_eq_zero hR₁_ne hℓ_prime hℓR₁
            have hd2 := prime_dvd_natCard_of_nsmul_eq_zero hR₂_ne hℓ_prime hℓR₂
            have hgcd : ℓ ∣ Nat.gcd (Nat.card (E.baseChange (ZMod p₁)).toAffine.Point)
                (Nat.card (E.baseChange (ZMod p₂)).toAffine.Point) := Nat.dvd_gcd hd1 hd2
            rw [hcop] at hgcd
            exact hℓ_prime.not_dvd_one hgcd

/-! ## 3. Concrete Rank-2 Curve `curve389a1` (`y² + y = x³ + x² - 2x`, `Δ = 389`) -/

/-- LMFDB `389a1`: minimal Weierstrass curve `y² + y = x³ + x² - 2x` of prime conductor `389`. -/
def curve389a1 : WeierstrassCurve ℤ := ⟨0, 1, 1, -2, 0⟩

/-- Exact discriminant `curve389a1.Δ = 389`. -/
theorem curve389a1_Δ : curve389a1.Δ = 389 := by
  simp only [curve389a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Unconditional global minimal Weierstrass model `minimalModel389a1` (`|Δ| = 389 < 2¹² = 4096`). -/
def minimalModel389a1 : GlobalMinimalWeierstrassModel where
  E := curve389a1
  h_disc_ne_zero := by rw [curve389a1_Δ]; decide
  conductor := 389
  h_conductor_pos := by decide
  h_minimal := by
    intro E' u hu hE' hscale
    rw [curve389a1_Δ] at hscale ⊢
    have hqd0 : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
    have hpow0 : (u.den : ℚ) ^ 12 ≠ 0 := pow_ne_zero 12 hqd0
    have hscale' : (E'.Δ : ℚ) = ((u.num : ℚ) / (u.den : ℚ)) ^ 12 * (389 : ℚ) := by
      rwa [Rat.num_div_den]
    have hmulQ : (E'.Δ : ℚ) * (u.den : ℚ) ^ 12 = (u.num : ℚ) ^ 12 * (389 : ℚ) := by
      rw [hscale', div_pow]
      field_simp [hpow0]
    have hmulZ : E'.Δ * (u.den : ℤ) ^ 12 = u.num ^ 12 * 389 := by exact_mod_cast hmulQ
    have habs : E'.Δ.natAbs * u.den ^ 12 = u.num.natAbs ^ 12 * 389 := by
      have h := congrArg Int.natAbs hmulZ
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] at h
      exact h
    have hdvd_prod : u.den ^ 12 ∣ u.num.natAbs ^ 12 * 389 := ⟨E'.Δ.natAbs, by linarith⟩
    have hcop12 : Nat.Coprime (u.den ^ 12) (u.num.natAbs ^ 12) := (u.reduced.pow 12 12).symm
    have hdvd389 : u.den ^ 12 ∣ 389 := hcop12.dvd_of_dvd_mul_left hdvd_prod
    have hle389 : u.den ^ 12 ≤ 389 := Nat.le_of_dvd (by decide) hdvd389
    have hden_eq_one : u.den = 1 := by
      by_contra hne1
      have hpos := u.den_pos
      have hge2 : 2 ≤ u.den := by omega
      have h4096 : 2 ^ 12 ≤ u.den ^ 12 := Nat.pow_le_pow_left hge2 12
      omega
    rw [hden_eq_one, one_pow, mul_one] at habs
    have hnum_nz : u.num ≠ 0 := Rat.num_ne_zero.mpr hu
    have hnum_pos : 0 < u.num.natAbs := Int.natAbs_pos.mpr hnum_nz
    have hpow_pos : 1 ≤ u.num.natAbs ^ 12 := Nat.one_le_pow 12 u.num.natAbs hnum_pos
    change 389 ≤ E'.Δ.natAbs
    nlinarith

theorem curve389a1_nonsingular_P1 :
    (curve389a1.baseChange ℚ).toAffine.Nonsingular (0 : ℚ) (0 : ℚ) := by
  have hΔ : (curve389a1.baseChange ℚ).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve389a1_Δ, eq_intCast]
    norm_num
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve389a1]

theorem curve389a1_nonsingular_P2 :
    (curve389a1.baseChange ℚ).toAffine.Nonsingular (-1 : ℚ) (1 : ℚ) := by
  have hΔ : (curve389a1.baseChange ℚ).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve389a1_Δ, eq_intCast]
    norm_num
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve389a1]
  norm_num

/-- First generator `P₁ = (0, 0)` in `E389a1(ℚ)`. -/
def P1_389 : (curve389a1.baseChange ℚ).toAffine.Point :=
  .some 0 0 curve389a1_nonsingular_P1

/-- Second generator `P₂ = (-1, 1)` in `E389a1(ℚ)`. -/
def P2_389 : (curve389a1.baseChange ℚ).toAffine.Point :=
  .some (-1) 1 curve389a1_nonsingular_P2

/-- Bijection between `(curve389a1.baseChange (ZMod q)).toAffine.Point` and `Option` of the
    affine solution set for any prime `q` with `(389 : ZMod q) ≠ 0`. -/
def curve389a1ZModPointEquiv (q : ℕ) [Fact q.Prime] (hq : (389 : ZMod q) ≠ 0) :
    (curve389a1.baseChange (ZMod q)).toAffine.Point ≃
      Option { p : ZMod q × ZMod q // p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1 ^ 2 - 2 * p.1 } where
  toFun P := match P with
    | .zero => none
    | .some x y h =>
      some ⟨(x, y), by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve389a1,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast] at heq
        dsimp only
        linear_combination heq⟩
  invFun o := match o with
    | none => .zero
    | some ⟨(x, y), heq⟩ =>
      .some x y <| by
        have hΔ : (curve389a1.baseChange (ZMod q)).toAffine.Δ ≠ 0 := by
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve389a1_Δ, eq_intCast]
          simpa using hq
        apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve389a1,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast]
        dsimp only at heq
        linear_combination heq
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

theorem curve389a1_natCard_zmod (q : ℕ) [Fact q.Prime] (hq : (389 : ZMod q) ≠ 0) :
    Nat.card (curve389a1.baseChange (ZMod q)).toAffine.Point = affCount389 q + 1 := by
  rw [Nat.card_congr (curve389a1ZModPointEquiv q hq), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype]
  rfl

/-- Exact point count `#E389a1(𝔽₅) = 9`. -/
theorem curve389a1_card_mod5 :
    Nat.card (curve389a1.baseChange (ZMod 5)).toAffine.Point = 9 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [curve389a1_natCard_zmod 5 (by decide)]
  exact curve389a1_torsion_and_mod23_mod31_coset_split.1

/-- Exact point count `#E389a1(𝔽₇) = 13`. -/
theorem curve389a1_card_mod7 :
    Nat.card (curve389a1.baseChange (ZMod 7)).toAffine.Point = 13 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [curve389a1_natCard_zmod 7 (by decide)]
  exact curve389a1_torsion_and_mod23_mod31_coset_split.2.1

/-- **Unconditional Torsion-Freeness of `E389a1(ℚ)` (`curve389a1_rat_torsion_trivial`):**
    Proved with ZERO hypotheses on `(curve389a1.baseChange ℚ).toAffine.Point` from `#E(𝔽₅) = 9`
    and `#E(𝔽₇) = 13`. -/
theorem curve389a1_rat_torsion_trivial :
    ∀ (P : (curve389a1.baseChange ℚ).toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply torsion_trivial_of_coprime_good_reductions curve389a1 5 7
    (by decide) (by decide) (by decide)
    (by rw [curve389a1_Δ]; decide) (by rw [curve389a1_Δ]; decide)
  · rw [curve389a1_card_mod5, curve389a1_card_mod7]
    exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.1
  · rw [curve389a1_card_mod7]; decide
  · rw [curve389a1_card_mod5]; decide

/-- `E389a1(ℚ)` has no nonzero `ℤ`-torsion. -/
theorem curve389a1_rat_zsmul_torsion_trivial :
    ∀ (P : (curve389a1.baseChange ℚ).toAffine.Point) (z : ℤ), z ≠ 0 → z • P = 0 → P = 0 := by
  intro P z hz hP
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  rcases Int.natAbs_eq z with h | h
  · rw [h, natCast_zsmul] at hP
    exact curve389a1_rat_torsion_trivial P z.natAbs hpos hP
  · rw [h, neg_zsmul, natCast_zsmul, neg_eq_zero] at hP
    exact curve389a1_rat_torsion_trivial P z.natAbs hpos hP

/-- `E389a1(ℚ)` has trivial `2`-torsion. -/
theorem curve389a1_rat_two_torsion_trivial :
    ∀ (P : (curve389a1.baseChange ℚ).toAffine.Point), (2 : ℤ) • P = 0 → P = 0 :=
  fun P hP ↦ curve389a1_rat_zsmul_torsion_trivial P 2 (by decide) hP

/-- Exact equivalence over `ZMod q` (`(389 : ZMod q) ≠ 0`): an affine point `.some xP yP hP` lies
    in `2 • E389a1(𝔽_q)` (including `Q = 0` and 2-torsion points `Q`, both of whose doubles equal
    `0 ≠ .some xP yP hP`) if and only if `inTwoE389 q xP yP` holds! -/
theorem exists_two_zsmul_eq_some_iff_inTwoE389 (q : ℕ) [Fact q.Prime]
    (hq389 : (389 : ZMod q) ≠ 0) {xP yP : ZMod q}
    (hP : (curve389a1.baseChange (ZMod q)).toAffine.Nonsingular xP yP) :
    (∃ Q : (curve389a1.baseChange (ZMod q)).toAffine.Point,
      (2 : ℤ) • Q = .some xP yP hP) ↔ inTwoE389 q xP yP := by
  constructor
  · rintro ⟨Q, hQ⟩
    rw [two_zsmul] at hQ
    rcases Q with _ | ⟨x, y, h⟩
    · exact absurd hQ.symm (Point.some_ne_zero hP)
    · by_cases hy : y = (curve389a1.baseChange (ZMod q)).toAffine.negY x y
      · rw [Point.add_self_of_Y_eq hy] at hQ
        exact absurd hQ.symm (Point.some_ne_zero hP)
      · rw [Point.add_self_of_Y_ne hy, Point.some.injEq] at hQ
        obtain ⟨hxP, hyP⟩ := hQ
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve389a1,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast] at heq
        have h2y1 : 2 * y + 1 ≠ 0 := by
          intro hz
          apply hy
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
            curve389a1, Int.cast_zero, Int.cast_one, eq_intCast]
          linear_combination hz
        have hslope : (curve389a1.baseChange (ZMod q)).toAffine.slope x x y y =
            (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
            WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, curve389a1, Int.cast_zero,
            Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast]
          congr 1 <;> ring
        refine ⟨(x, y), ?_, h2y1, ?_, ?_⟩
        · dsimp only
          linear_combination heq
        · dsimp only
          rw [WeierstrassCurve.Affine.addX, hslope] at hxP
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            curve389a1, Int.cast_zero, Int.cast_one, eq_intCast] at hxP
          have hxP' : (xP + 2 * x + 1) = ((3 * x ^ 2 + 2 * x - 2) / (2 * y + 1)) ^ 2 := by
            linear_combination -hxP
          rw [hxP', div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y1)]
        · dsimp only
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, hxP, hslope] at hyP
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
            curve389a1, Int.cast_zero, Int.cast_one, eq_intCast] at hyP
          have hyP' : yP + y + 1 = ((3 * x ^ 2 + 2 * x - 2) / (2 * y + 1)) * (x - xP) := by
            linear_combination -hyP
          rw [hyP']
          field_simp [h2y1]
  · rintro ⟨⟨x, y⟩, heq, h2y1, hx_dbl, hy_dbl⟩
    dsimp only at heq h2y1 hx_dbl hy_dbl
    have hΔ : (curve389a1.baseChange (ZMod q)).toAffine.Δ ≠ 0 := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve389a1_Δ, eq_intCast]
      simpa using hq389
    have hns : (curve389a1.baseChange (ZMod q)).toAffine.Nonsingular x y := by
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve389a1,
        Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast]
      linear_combination heq
    have hy : y ≠ (curve389a1.baseChange (ZMod q)).toAffine.negY x y := by
      intro hneg
      apply h2y1
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        curve389a1, Int.cast_zero, Int.cast_one, eq_intCast] at hneg
      linear_combination hneg
    refine ⟨.some x y hns, ?_⟩
    rw [two_zsmul, Point.add_self_of_Y_ne hy, Point.some.injEq]
    have hslope : (curve389a1.baseChange (ZMod q)).toAffine.slope x x y y =
        (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, curve389a1, Int.cast_zero,
        Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast]
      congr 1 <;> ring
    have hx_eq : (curve389a1.baseChange (ZMod q)).toAffine.addX x x
        ((curve389a1.baseChange (ZMod q)).toAffine.slope x x y y) = xP := by
      rw [WeierstrassCurve.Affine.addX, hslope]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        curve389a1, Int.cast_zero, Int.cast_one, eq_intCast]
      apply mul_right_cancel₀ (pow_ne_zero 2 h2y1)
      field_simp [h2y1]
      linear_combination hx_dbl
    refine ⟨hx_eq, ?_⟩
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, hx_eq, hslope]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
      curve389a1, Int.cast_zero, Int.cast_one, eq_intCast]
    have hy_dbl_div : (3 * x ^ 2 + 2 * x - 2) / (2 * y + 1) * (x - xP) = yP + y + 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff h2y1]
      exact hy_dbl
    linear_combination hy_dbl_div

theorem red_P1_389 (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hgood : ¬ ((p : ℤ) ∣ curve389a1.Δ)) :
    ∃ h0 : (curve389a1.baseChange (ZMod p)).toAffine.Nonsingular 0 0,
      weierstrassRatRedHom curve389a1 p hp5 hgood P1_389 = .some 0 0 h0 := by
  have hx : ¬ (p ∣ (0 : ℚ).den) := by rw [Rat.zero_den]; exact hp.out.not_dvd_one
  have hΔ : (curve389a1.baseChange (ZMod p)).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd curve389a1.Δ p).not.mpr hgood
  have h0 : (curve389a1.baseChange (ZMod p)).toAffine.Nonsingular 0 0 := by
    apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [curve389a1]
  have hz : ratModP p (0 : ℚ) = (0 : ZMod p) := by simpa using ratModP_intCast p 0
  refine ⟨h0, ?_⟩
  exact (weierstrassRatRedHom_some curve389a1 p hp5 hgood curve389a1_nonsingular_P1 hx hx).trans
    (point_some_congr hz hz _ h0)

theorem red_P2_389 (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hgood : ¬ ((p : ℤ) ∣ curve389a1.Δ)) :
    ∃ h1 : (curve389a1.baseChange (ZMod p)).toAffine.Nonsingular (-1) 1,
      weierstrassRatRedHom curve389a1 p hp5 hgood P2_389 = .some (-1) 1 h1 := by
  have hx : ¬ (p ∣ (-1 : ℚ).den) :=
    not_dvd_den_of_eq_div hp.out.not_dvd_one (by norm_num : (-1 : ℚ) = ((-1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ))
  have hy : ¬ (p ∣ (1 : ℚ).den) := by
    rw [Rat.one_den]; exact hp.out.not_dvd_one
  have hΔ : (curve389a1.baseChange (ZMod p)).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd curve389a1.Δ p).not.mpr hgood
  have h1 : (curve389a1.baseChange (ZMod p)).toAffine.Nonsingular (-1) 1 := by
    apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, curve389a1,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, eq_intCast]
    ring
  have hm1 : ratModP p (-1 : ℚ) = (-1 : ZMod p) := by simpa using ratModP_intCast p (-1)
  have hp1 : ratModP p (1 : ℚ) = (1 : ZMod p) := by simpa using ratModP_intCast p 1
  refine ⟨h1, ?_⟩
  exact (weierstrassRatRedHom_some curve389a1 p hp5 hgood curve389a1_nonsingular_P2 hx hy).trans
    (point_some_congr hm1 hp1 _ h1)

/-- `P1_389 = (0, 0)` is not divisible by `2` in `E389a1(ℚ)` (witnessed modulo `23`). -/
theorem curve389a1_P1_not_in_two :
    ∀ Q : (curve389a1.baseChange ℚ).toAffine.Point, (2 : ℤ) • Q ≠ P1_389 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  intro Q hQ
  have hgood23 : ¬ ((23 : ℤ) ∣ curve389a1.Δ) := by rw [curve389a1_Δ]; decide
  obtain ⟨hns0, hr1⟩ := red_P1_389 23 (by decide) hgood23
  have hred := congrArg (weierstrassRatRedHom curve389a1 23 (by decide) hgood23) hQ
  rw [map_zsmul, hr1] at hred
  have hin2 : inTwoE389 23 0 0 :=
    (exists_two_zsmul_eq_some_iff_inTwoE389 23 (by decide) hns0).mp ⟨_, hred⟩
  exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.1 hin2

/-- `P2_389 = (-1, 1)` is not divisible by `2` in `E389a1(ℚ)` (witnessed modulo `31`). -/
theorem curve389a1_P2_not_in_two :
    ∀ Q : (curve389a1.baseChange ℚ).toAffine.Point, (2 : ℤ) • Q ≠ P2_389 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  intro Q hQ
  have hgood31 : ¬ ((31 : ℤ) ∣ curve389a1.Δ) := by rw [curve389a1_Δ]; decide
  obtain ⟨hns1, hr2⟩ := red_P2_389 31 (by decide) hgood31
  have hred := congrArg (weierstrassRatRedHom curve389a1 31 (by decide) hgood31) hQ
  rw [map_zsmul, hr2] at hred
  have hin2 : inTwoE389 31 (-1) 1 :=
    (exists_two_zsmul_eq_some_iff_inTwoE389 31 (by decide) hns1).mp ⟨_, hred⟩
  exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.2.2.2 hin2

/-- `P1_389 + P2_389` is not divisible by `2` in `E389a1(ℚ)` (since `red_23 P2_389 ∈ 2 E(𝔽_23)`
    while `red_23 P1_389 ∉ 2 E(𝔽_23)`). -/
theorem curve389a1_P1_add_P2_not_in_two :
    ∀ Q : (curve389a1.baseChange ℚ).toAffine.Point, (2 : ℤ) • Q ≠ P1_389 + P2_389 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  intro Q hQ
  have hgood23 : ¬ ((23 : ℤ) ∣ curve389a1.Δ) := by rw [curve389a1_Δ]; decide
  let ρ23 := weierstrassRatRedHom curve389a1 23 (by decide) hgood23
  obtain ⟨hns0, hr1⟩ := red_P1_389 23 (by decide) hgood23
  obtain ⟨hns1, hr2⟩ := red_P2_389 23 (by decide) hgood23
  have hred := congrArg ρ23 hQ
  rw [map_zsmul, map_add] at hred
  obtain ⟨Q23, hQ23⟩ := (exists_two_zsmul_eq_some_iff_inTwoE389 23 (by decide) hns1).mpr
    curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.2.1
  have hdiff : (2 : ℤ) • (ρ23 Q - Q23) = .some 0 0 hns0 := by
    rw [smul_sub, hred, hQ23]
    dsimp only [ρ23]
    rw [hr1, hr2, add_sub_cancel_right]
  have hin2 : inTwoE389 23 0 0 :=
    (exists_two_zsmul_eq_some_iff_inTwoE389 23 (by decide) hns0).mp ⟨ρ23 Q - Q23, hdiff⟩
  exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.1 hin2

/-- **Unconditional `ℤ`-Linear Independence of `P1_389` and `P2_389` (`curve389a1_P1_P2_z_linearIndependent`):**
    Proved by strong induction on `c₁.natAbs + c₂.natAbs` using mod-23/mod-31 coset separation
    and torsion-freeness of `E389a1(ℚ)`. -/
theorem curve389a1_P1_P2_z_linearIndependent :
    ∀ c₁ c₂ : ℤ, c₁ • P1_389 + c₂ • P2_389 = 0 → c₁ = 0 ∧ c₂ = 0 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hgood23 : ¬ ((23 : ℤ) ∣ curve389a1.Δ) := by rw [curve389a1_Δ]; decide
  have hgood31 : ¬ ((31 : ℤ) ∣ curve389a1.Δ) := by rw [curve389a1_Δ]; decide
  let ρ23 := weierstrassRatRedHom curve389a1 23 (by decide) hgood23
  let ρ31 := weierstrassRatRedHom curve389a1 31 (by decide) hgood31
  obtain ⟨hns23_1, hr23_1⟩ := red_P1_389 23 (by decide) hgood23
  obtain ⟨hns23_2, hr23_2⟩ := red_P2_389 23 (by decide) hgood23
  obtain ⟨hns31_1, hr31_1⟩ := red_P1_389 31 (by decide) hgood31
  obtain ⟨hns31_2, hr31_2⟩ := red_P2_389 31 (by decide) hgood31
  obtain ⟨Q23, hQ23⟩ := (exists_two_zsmul_eq_some_iff_inTwoE389 23 (by decide) hns23_2).mpr
    curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.2.1
  obtain ⟨Q31, hQ31⟩ := (exists_two_zsmul_eq_some_iff_inTwoE389 31 (by decide) hns31_1).mpr
    curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.2.2.1
  suffices h_ind : ∀ n : ℕ, ∀ c₁ c₂ : ℤ, c₁.natAbs + c₂.natAbs = n →
      c₁ • P1_389 + c₂ • P2_389 = 0 → c₁ = 0 ∧ c₂ = 0 by
    intro c₁ c₂ hrel
    exact h_ind (c₁.natAbs + c₂.natAbs) c₁ c₂ rfl hrel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c₁ c₂ hn hrel
    by_cases h0 : n = 0
    · subst h0
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
    · have hc₁_even : c₁ % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one c₁ with hpar | hpar
        · exact hpar
        · exfalso
          have hc₁_div : c₁ = 2 * (c₁ / 2) + 1 := by omega
          have hc₂_div : c₂ = 2 * (c₂ / 2) + (c₂ % 2) := by omega
          have hrel23' := congrArg ρ23 hrel
          rw [map_add, map_zsmul, map_zsmul, map_zero] at hrel23'
          have hr23_2' : ρ23 P2_389 = (2 : ℤ) • Q23 := by
            dsimp only [ρ23]; rw [hr23_2, ← hQ23]
          rw [hr23_2'] at hrel23'
          nth_rw 1 [hc₁_div] at hrel23'
          rw [hc₂_div] at hrel23'
          have hmod : (2 : ℤ) • (-((c₁ / 2) • ρ23 P1_389 + ((c₂ / 2) * 2 + (c₂ % 2)) • Q23)) -
              ρ23 P1_389 =
              -((2 * (c₁ / 2) + 1) • ρ23 P1_389 + (2 * (c₂ / 2) + c₂ % 2) • (2 : ℤ) • Q23) := by
            module
          have heq23 : (2 : ℤ) • (-((c₁ / 2) • ρ23 P1_389 + ((c₂ / 2) * 2 + (c₂ % 2)) • Q23)) =
              .some 0 0 hns23_1 := by
            have hz : (2 : ℤ) • (-((c₁ / 2) • ρ23 P1_389 + ((c₂ / 2) * 2 + (c₂ % 2)) • Q23)) =
                ρ23 P1_389 := sub_eq_zero.mp (by rw [hmod, hrel23', neg_zero])
            rw [hz]
            exact hr23_1
          have hin2 : inTwoE389 23 0 0 :=
            (exists_two_zsmul_eq_some_iff_inTwoE389 23 (by decide) hns23_1).mp ⟨_, heq23⟩
          exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.1 hin2
      have hc₂_even : c₂ % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one c₂ with hpar | hpar
        · exact hpar
        · exfalso
          have hc₁_div : c₁ = 2 * (c₁ / 2) := by omega
          have hc₂_div : c₂ = 2 * (c₂ / 2) + 1 := by omega
          have hrel31' := congrArg ρ31 hrel
          rw [map_add, map_zsmul, map_zsmul, map_zero] at hrel31'
          have hr31_1' : ρ31 P1_389 = (2 : ℤ) • Q31 := by
            dsimp only [ρ31]; rw [hr31_1, ← hQ31]
          rw [hr31_1'] at hrel31'
          rw [hc₁_div] at hrel31'
          nth_rw 1 [hc₂_div] at hrel31'
          have hmod : (2 : ℤ) • (-(((c₁ / 2) * 2) • Q31 + (c₂ / 2) • ρ31 P2_389)) -
              ρ31 P2_389 =
              -((2 * (c₁ / 2)) • (2 : ℤ) • Q31 + (2 * (c₂ / 2) + 1) • ρ31 P2_389) := by
            module
          have heq31 : (2 : ℤ) • (-(((c₁ / 2) * 2) • Q31 + (c₂ / 2) • ρ31 P2_389)) =
              .some (-1) 1 hns31_2 := by
            have hz : (2 : ℤ) • (-(((c₁ / 2) * 2) • Q31 + (c₂ / 2) • ρ31 P2_389)) =
                ρ31 P2_389 := sub_eq_zero.mp (by rw [hmod, hrel31', neg_zero])
            rw [hz]
            exact hr31_2
          have hin2 : inTwoE389 31 (-1) 1 :=
            (exists_two_zsmul_eq_some_iff_inTwoE389 31 (by decide) hns31_2).mp ⟨_, heq31⟩
          exact curve389a1_torsion_and_mod23_mod31_coset_split.2.2.2.2.2.2 hin2
      obtain ⟨d₁, rfl⟩ : (2 : ℤ) ∣ c₁ := Int.dvd_of_emod_eq_zero hc₁_even
      obtain ⟨d₂, rfl⟩ : (2 : ℤ) ∣ c₂ := Int.dvd_of_emod_eq_zero hc₂_even
      have h2rel : (2 : ℤ) • (d₁ • P1_389 + d₂ • P2_389) = 0 := by
        have hmod : (2 : ℤ) • (d₁ • P1_389 + d₂ • P2_389) = (2 * d₁) • P1_389 + (2 * d₂) • P2_389 := by
          module
        rw [hmod]
        exact hrel
      have hd_rel : d₁ • P1_389 + d₂ • P2_389 = 0 := curve389a1_rat_two_torsion_trivial _ h2rel
      have hlt : d₁.natAbs + d₂.natAbs < n := by
        rw [← hn]
        omega
      obtain ⟨rfl, rfl⟩ := ih _ hlt d₁ d₂ rfl hd_rel
      exact ⟨by simp, by simp⟩

/-- **Mordell–Weil Rank ≥ 2 Witness (`curve389a1_P1_P2_linearIndependent`):**
    `![P1_389, P2_389]` is `LinearIndependent ℤ` in `(curve389a1.baseChange ℚ).toAffine.Point`. -/
theorem curve389a1_P1_P2_linearIndependent :
    LinearIndependent ℤ ![P1_389, P2_389] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h := curve389a1_P1_P2_z_linearIndependent (g 0) (g 1) hg
  fin_cases i
  · exact h.1
  · exact h.2

/-! ## 4. Sighted Contrast Curve `curve11a1` (`y² + y = x³ - x² - 10x - 20`, `Δ = -161051`) -/

/-- LMFDB `11a1`: `y² + y = x³ - x² - 10x - 20`, minimal curve of conductor `11`, `Δ = -11⁵`. -/
def curve11a1 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

/-- Exact discriminant `curve11a1.Δ = -161051`. -/
theorem curve11a1_Δ : curve11a1.Δ = -161051 := by
  simp only [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem curve11a1_nonsingular_5_5 :
    (curve11a1.baseChange ℚ).toAffine.Nonsingular (5 : ℚ) (5 : ℚ) := by
  have hΔ : (curve11a1.baseChange ℚ).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve11a1_Δ, eq_intCast]
    norm_num
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve11a1]
  norm_num

theorem curve11a1_nonsingular_16_neg61 :
    (curve11a1.baseChange ℚ).toAffine.Nonsingular (16 : ℚ) (-61 : ℚ) := by
  have hΔ : (curve11a1.baseChange ℚ).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve11a1_Δ, eq_intCast]
    norm_num
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve11a1]
  norm_num

theorem curve11a1_nonsingular_16_60 :
    (curve11a1.baseChange ℚ).toAffine.Nonsingular (16 : ℚ) (60 : ℚ) := by
  have hΔ : (curve11a1.baseChange ℚ).toAffine.Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curve11a1_Δ, eq_intCast]
    norm_num
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve11a1]
  norm_num

/-- Rational torsion point `P_tors11 = (5, 5)` on `E11a1(ℚ)`. -/
def P_tors11 : (curve11a1.baseChange ℚ).toAffine.Point :=
  .some 5 5 curve11a1_nonsingular_5_5

/-- `P_tors11 ≠ 0` in `E11a1(ℚ)`. -/
theorem P_tors11_ne_zero : P_tors11 ≠ 0 :=
  Point.some_ne_zero _

/-- Explicit double `2 • P_tors11 = (16, -61)` in `E11a1(ℚ)`. -/
theorem two_nsmul_P_tors11 :
    (2 : ℕ) • P_tors11 = .some 16 (-61) curve11a1_nonsingular_16_neg61 := by
  rw [two_nsmul]
  unfold P_tors11
  have hy : (5 : ℚ) ≠ (curve11a1.baseChange ℚ).toAffine.negY 5 5 := by
    simp [WeierstrassCurve.Affine.negY, curve11a1]
    norm_num
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, curve11a1]
  norm_num

/-- Explicit triple `3 • P_tors11 = (16, 60)` in `E11a1(ℚ)`. -/
theorem three_nsmul_P_tors11 :
    (3 : ℕ) • P_tors11 = .some 16 60 curve11a1_nonsingular_16_60 := by
  have h3 : (3 : ℕ) • P_tors11 = (2 : ℕ) • P_tors11 + P_tors11 := by abel
  rw [h3, two_nsmul_P_tors11]
  unfold P_tors11
  have hx : (16 : ℚ) ≠ (5 : ℚ) := by norm_num
  rw [Point.add_of_X_ne hx, Point.some.injEq, WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, curve11a1]
  norm_num

/-- `(5 : ℕ) • P_tors11 = 0` in `E11a1(ℚ)`. -/
theorem five_nsmul_P_tors11 : (5 : ℕ) • P_tors11 = 0 := by
  have h5 : (5 : ℕ) • P_tors11 = (2 : ℕ) • P_tors11 + (3 : ℕ) • P_tors11 := by abel
  rw [h5, two_nsmul_P_tors11, three_nsmul_P_tors11]
  apply Point.add_of_Y_eq rfl
  simp [WeierstrassCurve.Affine.negY, curve11a1]
  norm_num

/-- `P_tors11 = (5, 5)` has exact order `5` in `E11a1(ℚ)`. -/
theorem P_tors11_exact_order_five :
    P_tors11 ≠ 0 ∧ (5 : ℕ) • P_tors11 = 0 ∧ addOrderOf P_tors11 = 5 := by
  refine ⟨P_tors11_ne_zero, five_nsmul_P_tors11, ?_⟩
  have hdvd : addOrderOf P_tors11 ∣ 5 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr five_nsmul_P_tors11
  have hne1 : addOrderOf P_tors11 ≠ 1 := by
    intro h1
    have hz : addOrderOf P_tors11 • P_tors11 = 0 := addOrderOf_nsmul_eq_zero P_tors11
    rw [h1, one_nsmul] at hz
    exact P_tors11_ne_zero hz
  exact ((Nat.dvd_prime Nat.prime_five).mp hdvd).resolve_left hne1

end Aperanton.WeierstrassRationalReduction

#print axioms Aperanton.WeierstrassRationalReduction.short_disc_eq
#print axioms Aperanton.WeierstrassRationalReduction.neg_sixteen_mul_short_disc_eq
#print axioms Aperanton.WeierstrassRationalReduction.short_curve_Δ_eq
#print axioms Aperanton.WeierstrassRationalReduction.toShortPointEquiv
#print axioms Aperanton.WeierstrassRationalReduction.ratValuationSubringAt
#print axioms Aperanton.WeierstrassRationalReduction.ratModPHom
#print axioms Aperanton.WeierstrassRationalReduction.instIsLocalHomRatModPHom
#print axioms Aperanton.WeierstrassRationalReduction.weierstrassRatRedHom
#print axioms Aperanton.WeierstrassRationalReduction.weierstrassRatRedHom_some
#print axioms Aperanton.WeierstrassRationalReduction.weierstrassRatRedHom_int_some
#print axioms Aperanton.WeierstrassRationalReduction.eq_zero_of_torsion_prime_to_p_of_red_eq_zero
#print axioms Aperanton.WeierstrassRationalReduction.torsion_trivial_of_coprime_good_reductions
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_Δ
#print axioms Aperanton.WeierstrassRationalReduction.minimalModel389a1
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_card_mod5
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_card_mod7
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_rat_torsion_trivial
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_rat_zsmul_torsion_trivial
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_rat_two_torsion_trivial
#print axioms Aperanton.WeierstrassRationalReduction.exists_two_zsmul_eq_some_iff_inTwoE389
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_P1_not_in_two
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_P2_not_in_two
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_P1_add_P2_not_in_two
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_P1_P2_z_linearIndependent
#print axioms Aperanton.WeierstrassRationalReduction.curve389a1_P1_P2_linearIndependent
#print axioms Aperanton.WeierstrassRationalReduction.curve11a1_Δ
#print axioms Aperanton.WeierstrassRationalReduction.P_tors11_ne_zero
#print axioms Aperanton.WeierstrassRationalReduction.two_nsmul_P_tors11
#print axioms Aperanton.WeierstrassRationalReduction.three_nsmul_P_tors11
#print axioms Aperanton.WeierstrassRationalReduction.five_nsmul_P_tors11
#print axioms Aperanton.WeierstrassRationalReduction.P_tors11_exact_order_five
