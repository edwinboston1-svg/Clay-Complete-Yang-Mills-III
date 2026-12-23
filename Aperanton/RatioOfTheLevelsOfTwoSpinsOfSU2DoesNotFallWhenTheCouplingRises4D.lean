/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D

/-!
# The ratio of the levels of two spins of SU(2) does not fall when the coupling rises

WHAT IT BINDS. `spinChar m`, the character of the spin `m / 2` of SU(2) on the group of the
lattice, with its rule `χ χ_m = χ_{m+1} + χ_{m-1}` (`charPlaq_mul_spinChar`) and its
orthonormality under Haar (`integral_spinChar_mul_self`, `integral_spinChar_mul_of_ne`);
`spinLevel m κ`, the level of Wilson's weight `exp (κ χ)` in the spin `m / 2`; `tiltZ χ κ`.

WHAT IT PROVES.
* `tiltChar_mul_le_of_le`: with `tiltChar m κ` the Haar integral of `exp (κ χ) χ_m`: FOR SPINS
  `a ≤ b` AND COUPLINGS `0 ≤ x ≤ y`, `tiltChar b x * tiltChar a y ≤ tiltChar a x * tiltChar b y`.
* `spinLevel_mul_le_of_le`: THE RATIO INEQUALITY OF THE SPIN LEVELS. For `a ≤ b` and
  `0 ≤ x ≤ y`, `spinLevel b x * spinLevel a y ≤ spinLevel a x * spinLevel b y`.
  `spinLevel_ratio_le`: for `m ≥ 1`,
  `spinLevel m x * spinLevel 1 y ≤ spinLevel 1 x * spinLevel m y`.
  `spinLevel_le_ratio_mul`: if `spinLevel 1 y > 0`,
  `spinLevel m x ≤ spinLevel 1 x / spinLevel 1 y * spinLevel m y`.
* `spinLevel_mono`: every level is nondecreasing in the coupling on `κ ≥ 0`.
* `integral_kern_nonneg`: THE CORE. On two copies of the group, with
  `wedge a b (g, h) = χ_a(g) χ_b(h) - χ_b(g) χ_a(h)`: for `a ≤ b` and all `n`, `p`, the integral
  of `(χ(g) + χ(h)) ^ n χ(h) ^ p wedge a b` is not negative.

THE PROOF. `(χ(g) + χ(h)) wedge a b = wedge (a+1) b + wedge (a-1) b + wedge a (b+1) +
wedge a (b-1)`, with no term of the spin `-1`, and `wedge c c = 0`: for `a < b` every term on
the right is a `wedge c d` with `c ≤ d`. So the integral of `(χ(g) + χ(h)) ^ n χ(h) ^ p wedge a b`
is a sum of integrals of `χ(h) ^ p wedge c d` with `c ≤ d`, and each of those is the integral of
`χ_c` times a moment of `χ_d`, not negative. The exponentials
`exp (x (χ(g) + χ(h))) exp ((y - x) χ(h))` are limits of products of partial sums of their series
with coefficients that are not negative. No Bessel function is used.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2) on the route of the
raised time coupling: the weight of every spin on a link at the coupling `x` is at most
`spinLevel 1 x / spinLevel 1 y` times its weight at the coupling `y ≥ x`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "μ₂" => (MeasureTheory.Measure.prod (probHaar SU2Group) (probHaar SU2Group))

/-! ## The partial sums of the exponential series -/

/-- The partial sum of the exponential series. -/
def expSum (N : ℕ) (u : ℝ) : ℝ := ∑ i ∈ Finset.range N, u ^ i / (i.factorial : ℝ)

theorem continuous_expSum (N : ℕ) : Continuous (expSum N) := by
  unfold expSum
  exact continuous_finsetSum _ fun i _ ↦ (continuous_pow i).div_const _

theorem tendsto_expSum (u : ℝ) : Tendsto (fun N : ℕ ↦ expSum N u) atTop (𝓝 (Real.exp u)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp u).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

theorem abs_expSum_le (N : ℕ) (u : ℝ) : |expSum N u| ≤ Real.exp |u| := by
  unfold expSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    (Real.sum_le_exp_of_nonneg (abs_nonneg u) N)
  rw [abs_div, abs_pow,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos i) : (0 : ℝ) < (i.factorial : ℝ))]

/-! ## The integrals of the characters and of their moments -/

theorem integral_spinChar_zero : ∫ g, spinChar 0 g ∂(probHaar SU2Group) = 1 := by
  have h := integral_spinChar_mul_self 0
  simp only [spinChar_zero, mul_one] at h
  simp only [spinChar_zero]
  exact h

theorem integral_spinChar_of_ne {b : ℕ} (hb : b ≠ 0) :
    ∫ g, spinChar b g ∂(probHaar SU2Group) = 0 := by
  have h := integral_spinChar_mul_of_ne (m := b) (n := 0) hb
  simp only [spinChar_zero, mul_one] at h
  exact h

theorem integral_spinChar_nonneg (b : ℕ) : 0 ≤ ∫ g, spinChar b g ∂(probHaar SU2Group) := by
  by_cases hb : b = 0
  · subst hb
    rw [integral_spinChar_zero]
    exact zero_le_one
  · rw [integral_spinChar_of_ne hb]

theorem integrable_pow_mul_spinChar (p b : ℕ) :
    Integrable (fun g : SU2Group ↦ χ g ^ p * spinChar b g) (probHaar SU2Group) :=
  (((continuous_charPlaq SU2Group su2FundRep).pow p).mul
    (continuous_spinChar b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The moments of the characters are not negative.** -/
theorem integral_pow_mul_spinChar_nonneg :
    ∀ p b : ℕ, 0 ≤ ∫ g, χ g ^ p * spinChar b g ∂(probHaar SU2Group)
  | 0, b => by
    simp only [pow_zero, one_mul]
    exact integral_spinChar_nonneg b
  | p + 1, 0 => by
    have h : ∀ g : SU2Group, χ g ^ (p + 1) * spinChar 0 g = χ g ^ p * spinChar 1 g := fun g ↦ by
      rw [spinChar_zero, spinChar_one]
      ring
    simp only [h]
    exact integral_pow_mul_spinChar_nonneg p 1
  | p + 1, b + 1 => by
    have h : ∀ g : SU2Group, χ g ^ (p + 1) * spinChar (b + 1) g =
        χ g ^ p * spinChar (b + 2) g + χ g ^ p * spinChar b g := fun g ↦ by
      have h1 := charPlaq_mul_spinChar b g
      linear_combination χ g ^ p * h1
    simp only [h]
    rw [integral_add (integrable_pow_mul_spinChar p (b + 2)) (integrable_pow_mul_spinChar p b)]
    exact add_nonneg (integral_pow_mul_spinChar_nonneg p (b + 2))
      (integral_pow_mul_spinChar_nonneg p b)

/-! ## Two copies of the group -/

theorem continuous_char_fst : Continuous fun z : SU2Group × SU2Group ↦ χ z.1 :=
  (continuous_charPlaq SU2Group su2FundRep).comp continuous_fst

theorem continuous_char_snd : Continuous fun z : SU2Group × SU2Group ↦ χ z.2 :=
  (continuous_charPlaq SU2Group su2FundRep).comp continuous_snd

theorem continuous_spinChar_fst (a : ℕ) :
    Continuous fun z : SU2Group × SU2Group ↦ spinChar a z.1 :=
  (continuous_spinChar a).comp continuous_fst

theorem continuous_spinChar_snd (a : ℕ) :
    Continuous fun z : SU2Group × SU2Group ↦ spinChar a z.2 :=
  (continuous_spinChar a).comp continuous_snd

/-- A continuous function of two members of the group is integrable. -/
theorem integrable_of_continuous_two {F : SU2Group × SU2Group → ℝ} (hF : Continuous F) :
    Integrable F μ₂ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The antisymmetric product of the characters of two spins on two copies of the group. -/
def wedge (a b : ℕ) (z : SU2Group × SU2Group) : ℝ :=
  spinChar a z.1 * spinChar b z.2 - spinChar b z.1 * spinChar a z.2

theorem wedge_self (a : ℕ) (z : SU2Group × SU2Group) : wedge a a z = 0 := by
  unfold wedge
  ring

theorem continuous_wedge (a b : ℕ) : Continuous (wedge a b) := by
  have h : Continuous fun z : SU2Group × SU2Group ↦
      spinChar a z.1 * spinChar b z.2 - spinChar b z.1 * spinChar a z.2 :=
    ((continuous_spinChar_fst a).mul (continuous_spinChar_snd b)).sub
      ((continuous_spinChar_fst b).mul (continuous_spinChar_snd a))
  exact h

/-- One step of the lower spin from the spin zero. -/
theorem add_mul_wedge_zero (b : ℕ) (z : SU2Group × SU2Group) :
    (χ z.1 + χ z.2) * wedge 0 (b + 1) z =
      wedge 1 (b + 1) z + wedge 0 (b + 2) z + wedge 0 b z := by
  have h1 := charPlaq_mul_spinChar b z.1
  have h2 := charPlaq_mul_spinChar b z.2
  unfold wedge
  simp only [spinChar_zero, spinChar_one]
  linear_combination h2 - h1

/-- One step of either spin. -/
theorem add_mul_wedge_succ (a b : ℕ) (z : SU2Group × SU2Group) :
    (χ z.1 + χ z.2) * wedge (a + 1) (b + 1) z =
      wedge (a + 2) (b + 1) z + wedge a (b + 1) z + wedge (a + 1) (b + 2) z +
        wedge (a + 1) b z := by
  have ha1 := charPlaq_mul_spinChar a z.1
  have ha2 := charPlaq_mul_spinChar a z.2
  have hb1 := charPlaq_mul_spinChar b z.1
  have hb2 := charPlaq_mul_spinChar b z.2
  unfold wedge
  linear_combination spinChar (b + 1) z.2 * ha1 - spinChar (a + 1) z.2 * hb1 +
    spinChar (a + 1) z.1 * hb2 - spinChar (b + 1) z.1 * ha2

/-- The function `(χ(g) + χ(h)) ^ n χ(h) ^ p wedge a b`. -/
def kern (n p a b : ℕ) (z : SU2Group × SU2Group) : ℝ :=
  (χ z.1 + χ z.2) ^ n * χ z.2 ^ p * wedge a b z

theorem continuous_kern (n p a b : ℕ) : Continuous (kern n p a b) := by
  have h : Continuous fun z : SU2Group × SU2Group ↦
      (χ z.1 + χ z.2) ^ n * χ z.2 ^ p * wedge a b z :=
    (((continuous_char_fst.add continuous_char_snd).pow n).mul
      (continuous_char_snd.pow p)).mul (continuous_wedge a b)
  exact h

theorem integrable_kern (n p a b : ℕ) : Integrable (kern n p a b) μ₂ :=
  integrable_of_continuous_two (continuous_kern n p a b)

/-- **The core.** For spins `a ≤ b` and all `n`, `p`, the integral over two copies of the group
    of `(χ(g) + χ(h)) ^ n χ(h) ^ p (χ_a(g) χ_b(h) - χ_b(g) χ_a(h))` is not negative. -/
theorem integral_kern_nonneg :
    ∀ (n p a b : ℕ), a ≤ b → 0 ≤ ∫ z, kern n p a b z ∂μ₂
  | 0, p, a, b, hab => by
    have h : ∀ z : SU2Group × SU2Group, kern 0 p a b z =
        spinChar a z.1 * (χ z.2 ^ p * spinChar b z.2) -
          spinChar b z.1 * (χ z.2 ^ p * spinChar a z.2) := fun z ↦ by
      unfold kern wedge
      ring
    have hi1 : Integrable (fun z : SU2Group × SU2Group ↦
        spinChar a z.1 * (χ z.2 ^ p * spinChar b z.2)) μ₂ :=
      integrable_of_continuous_two ((continuous_spinChar_fst a).mul
        ((continuous_char_snd.pow p).mul (continuous_spinChar_snd b)))
    have hi2 : Integrable (fun z : SU2Group × SU2Group ↦
        spinChar b z.1 * (χ z.2 ^ p * spinChar a z.2)) μ₂ :=
      integrable_of_continuous_two ((continuous_spinChar_fst b).mul
        ((continuous_char_snd.pow p).mul (continuous_spinChar_snd a)))
    have e1 : ∫ z : SU2Group × SU2Group, spinChar a z.1 * (χ z.2 ^ p * spinChar b z.2) ∂μ₂ =
        (∫ g, spinChar a g ∂(probHaar SU2Group)) *
          ∫ g, χ g ^ p * spinChar b g ∂(probHaar SU2Group) :=
      integral_prod_mul (spinChar a) (fun g ↦ χ g ^ p * spinChar b g)
    have e2 : ∫ z : SU2Group × SU2Group, spinChar b z.1 * (χ z.2 ^ p * spinChar a z.2) ∂μ₂ =
        (∫ g, spinChar b g ∂(probHaar SU2Group)) *
          ∫ g, χ g ^ p * spinChar a g ∂(probHaar SU2Group) :=
      integral_prod_mul (spinChar b) (fun g ↦ χ g ^ p * spinChar a g)
    simp only [h]
    rw [integral_sub hi1 hi2, e1, e2]
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      subst hb
      subst ha
      exact le_of_eq (sub_self _).symm
    · rw [integral_spinChar_of_ne hb, zero_mul, sub_zero]
      exact mul_nonneg (integral_spinChar_nonneg a) (integral_pow_mul_spinChar_nonneg p b)
  | n + 1, p, a, b, hab => by
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · have h : ∀ z : SU2Group × SU2Group, kern (n + 1) p a a z = 0 := fun z ↦ by
        unfold kern
        rw [wedge_self, mul_zero]
      simp only [h, integral_zero]
      exact le_rfl
    · obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
      cases a with
      | zero =>
        have h : ∀ z : SU2Group × SU2Group, kern (n + 1) p 0 (b' + 1) z =
            kern n p 1 (b' + 1) z + kern n p 0 (b' + 2) z + kern n p 0 b' z := fun z ↦ by
          have h1 := add_mul_wedge_zero b' z
          unfold kern
          linear_combination ((χ z.1 + χ z.2) ^ n * χ z.2 ^ p) * h1
        simp only [h]
        have hs1 : Integrable (fun z : SU2Group × SU2Group ↦
            kern n p 1 (b' + 1) z + kern n p 0 (b' + 2) z) μ₂ :=
          (integrable_kern n p 1 (b' + 1)).add (integrable_kern n p 0 (b' + 2))
        rw [integral_add hs1 (integrable_kern n p 0 b'),
          integral_add (integrable_kern n p 1 (b' + 1)) (integrable_kern n p 0 (b' + 2))]
        exact add_nonneg (add_nonneg (integral_kern_nonneg n p 1 (b' + 1) (by omega))
          (integral_kern_nonneg n p 0 (b' + 2) (by omega)))
          (integral_kern_nonneg n p 0 b' (by omega))
      | succ a' =>
        have h : ∀ z : SU2Group × SU2Group, kern (n + 1) p (a' + 1) (b' + 1) z =
            kern n p (a' + 2) (b' + 1) z + kern n p a' (b' + 1) z +
              kern n p (a' + 1) (b' + 2) z + kern n p (a' + 1) b' z := fun z ↦ by
          have h1 := add_mul_wedge_succ a' b' z
          unfold kern
          linear_combination ((χ z.1 + χ z.2) ^ n * χ z.2 ^ p) * h1
        simp only [h]
        have hs1 : Integrable (fun z : SU2Group × SU2Group ↦
            kern n p (a' + 2) (b' + 1) z + kern n p a' (b' + 1) z) μ₂ :=
          (integrable_kern n p (a' + 2) (b' + 1)).add (integrable_kern n p a' (b' + 1))
        have hs2 : Integrable (fun z : SU2Group × SU2Group ↦
            kern n p (a' + 2) (b' + 1) z + kern n p a' (b' + 1) z +
              kern n p (a' + 1) (b' + 2) z) μ₂ :=
          hs1.add (integrable_kern n p (a' + 1) (b' + 2))
        rw [integral_add hs2 (integrable_kern n p (a' + 1) b'),
          integral_add hs1 (integrable_kern n p (a' + 1) (b' + 2)),
          integral_add (integrable_kern n p (a' + 2) (b' + 1)) (integrable_kern n p a' (b' + 1))]
        exact add_nonneg (add_nonneg (add_nonneg
          (integral_kern_nonneg n p (a' + 2) (b' + 1) (by omega))
          (integral_kern_nonneg n p a' (b' + 1) (by omega)))
          (integral_kern_nonneg n p (a' + 1) (b' + 2) (by omega)))
          (integral_kern_nonneg n p (a' + 1) b' (by omega))

/-! ## The exponentials -/

/-- **The integral of the two exponentials against the antisymmetric product.** For spins
    `a ≤ b` and `x, δ ≥ 0`, the integral over two copies of the group of
    `exp (x (χ(g) + χ(h))) exp (δ χ(h)) (χ_a(g) χ_b(h) - χ_b(g) χ_a(h))` is not negative. -/
theorem integral_exp_mul_wedge_nonneg {a b : ℕ} (hab : a ≤ b) {x δ : ℝ} (hx : 0 ≤ x)
    (hδ : 0 ≤ δ) :
    0 ≤ ∫ z : SU2Group × SU2Group,
      Real.exp (x * (χ z.1 + χ z.2)) * Real.exp (δ * χ z.2) * wedge a b z ∂μ₂ := by
  have hs : Continuous fun z : SU2Group × SU2Group ↦ x * (χ z.1 + χ z.2) :=
    continuous_const.mul (continuous_char_fst.add continuous_char_snd)
  have ht : Continuous fun z : SU2Group × SU2Group ↦ δ * χ z.2 :=
    continuous_const.mul continuous_char_snd
  have hN : ∀ N : ℕ, 0 ≤ ∫ z : SU2Group × SU2Group,
      expSum N (x * (χ z.1 + χ z.2)) * expSum N (δ * χ z.2) * wedge a b z ∂μ₂ := by
    intro N
    have h : ∀ z : SU2Group × SU2Group,
        expSum N (x * (χ z.1 + χ z.2)) * expSum N (δ * χ z.2) * wedge a b z =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (x ^ i / (i.factorial : ℝ) * (δ ^ j / (j.factorial : ℝ))) * kern i j a b z :=
      fun z ↦ by
        unfold expSum kern
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, mul_pow]
        ring
    simp only [h]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_kern i j a b).const_mul _]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_kern i j a b).const_mul _]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [integral_const_mul]
    exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg hδ j) (Nat.cast_nonneg _))) (integral_kern_nonneg i j a b hab)
  have hlim : Tendsto (fun N : ℕ ↦ ∫ z : SU2Group × SU2Group,
      expSum N (x * (χ z.1 + χ z.2)) * expSum N (δ * χ z.2) * wedge a b z ∂μ₂) atTop
      (𝓝 (∫ z : SU2Group × SU2Group,
        Real.exp (x * (χ z.1 + χ z.2)) * Real.exp (δ * χ z.2) * wedge a b z ∂μ₂)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ Real.exp |x * (χ z.1 + χ z.2)| * Real.exp |δ * χ z.2| * |wedge a b z|)
      (fun N ↦ ?_) ?_ (fun N ↦ Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((((continuous_expSum N).comp hs).mul ((continuous_expSum N).comp ht)).mul
        (continuous_wedge a b)).aestronglyMeasurable
    · exact integrable_of_continuous_two
        (((Real.continuous_exp.comp (continuous_abs.comp hs)).mul
          (Real.continuous_exp.comp (continuous_abs.comp ht))).mul
            (continuous_abs.comp (continuous_wedge a b)))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (abs_expSum_le N _) (abs_expSum_le N _) (abs_nonneg _)
        (Real.exp_pos _).le) le_rfl (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    · exact ((tendsto_expSum _).mul (tendsto_expSum _)).mul_const _
  exact ge_of_tendsto' hlim hN

/-- The Haar integral of Wilson's weight `exp (κ χ)` against the character of the spin `m / 2`. -/
def tiltChar (m : ℕ) (κ : ℝ) : ℝ := ∫ g, Real.exp (κ * χ g) * spinChar m g ∂(probHaar SU2Group)

/-- The integral of the two exponentials against the antisymmetric product, as products of the
    integrals over one copy. -/
theorem integral_exp_mul_wedge (a b : ℕ) (x δ : ℝ) :
    ∫ z : SU2Group × SU2Group,
        Real.exp (x * (χ z.1 + χ z.2)) * Real.exp (δ * χ z.2) * wedge a b z ∂μ₂ =
      tiltChar a x * tiltChar b (x + δ) - tiltChar b x * tiltChar a (x + δ) := by
  have h : ∀ z : SU2Group × SU2Group,
      Real.exp (x * (χ z.1 + χ z.2)) * Real.exp (δ * χ z.2) * wedge a b z =
        Real.exp (x * χ z.1) * spinChar a z.1 *
            (Real.exp ((x + δ) * χ z.2) * spinChar b z.2) -
          Real.exp (x * χ z.1) * spinChar b z.1 *
            (Real.exp ((x + δ) * χ z.2) * spinChar a z.2) := fun z ↦ by
    have e : Real.exp (x * (χ z.1 + χ z.2)) * Real.exp (δ * χ z.2) =
        Real.exp (x * χ z.1) * Real.exp ((x + δ) * χ z.2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    unfold wedge
    rw [e]
    ring
  have hc : ∀ (m : ℕ) (κ : ℝ), Continuous fun g : SU2Group ↦ Real.exp (κ * χ g) * spinChar m g :=
    fun m κ ↦ (Real.continuous_exp.comp (continuous_const.mul
      (continuous_charPlaq SU2Group su2FundRep))).mul (continuous_spinChar m)
  have hi1 : Integrable (fun z : SU2Group × SU2Group ↦
      Real.exp (x * χ z.1) * spinChar a z.1 *
        (Real.exp ((x + δ) * χ z.2) * spinChar b z.2)) μ₂ :=
    integrable_of_continuous_two (((hc a x).comp continuous_fst).mul
      ((hc b (x + δ)).comp continuous_snd))
  have hi2 : Integrable (fun z : SU2Group × SU2Group ↦
      Real.exp (x * χ z.1) * spinChar b z.1 *
        (Real.exp ((x + δ) * χ z.2) * spinChar a z.2)) μ₂ :=
    integrable_of_continuous_two (((hc b x).comp continuous_fst).mul
      ((hc a (x + δ)).comp continuous_snd))
  have e1 : ∫ z : SU2Group × SU2Group, Real.exp (x * χ z.1) * spinChar a z.1 *
      (Real.exp ((x + δ) * χ z.2) * spinChar b z.2) ∂μ₂ = tiltChar a x * tiltChar b (x + δ) :=
    integral_prod_mul (fun g ↦ Real.exp (x * χ g) * spinChar a g)
      (fun g ↦ Real.exp ((x + δ) * χ g) * spinChar b g)
  have e2 : ∫ z : SU2Group × SU2Group, Real.exp (x * χ z.1) * spinChar b z.1 *
      (Real.exp ((x + δ) * χ z.2) * spinChar a z.2) ∂μ₂ = tiltChar b x * tiltChar a (x + δ) :=
    integral_prod_mul (fun g ↦ Real.exp (x * χ g) * spinChar b g)
      (fun g ↦ Real.exp ((x + δ) * χ g) * spinChar a g)
  simp only [h]
  rw [integral_sub hi1 hi2, e1, e2]

/-! ## The ratio inequality -/

/-- **The integrals of the weight against the characters of two spins.** For spins `a ≤ b` and
    couplings `0 ≤ x ≤ y`, `tiltChar b x * tiltChar a y ≤ tiltChar a x * tiltChar b y`. -/
theorem tiltChar_mul_le_of_le {a b : ℕ} (hab : a ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    tiltChar b x * tiltChar a y ≤ tiltChar a x * tiltChar b y := by
  have h := integral_exp_mul_wedge_nonneg hab hx (sub_nonneg.mpr hxy)
  have e : x + (y - x) = y := by ring
  rw [integral_exp_mul_wedge, e] at h
  linarith

theorem spinLevel_eq_tiltChar (m : ℕ) (κ : ℝ) :
    spinLevel m κ = tiltChar m κ / (((m : ℝ) + 1) * tiltZ χ κ) := rfl

/-- **The ratio inequality of the spin levels.** For spins `a ≤ b` and couplings `0 ≤ x ≤ y`,
    `spinLevel b x * spinLevel a y ≤ spinLevel a x * spinLevel b y`: the ratio of the level of
    the higher spin to the level of the lower spin does not fall when the coupling rises. -/
theorem spinLevel_mul_le_of_le {a b : ℕ} (hab : a ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    spinLevel b x * spinLevel a y ≤ spinLevel a x * spinLevel b y := by
  have hZx : 0 < tiltZ χ x := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) x
  have hZy : 0 < tiltZ χ y := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) y
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hD : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1) * (tiltZ χ x * tiltZ χ y) :=
    mul_pos (mul_pos ha hb) (mul_pos hZx hZy)
  have h := tiltChar_mul_le_of_le hab hx hxy
  have e1 : spinLevel b x * spinLevel a y =
      tiltChar b x * tiltChar a y *
        (((a : ℝ) + 1) * ((b : ℝ) + 1) * (tiltZ χ x * tiltZ χ y))⁻¹ := by
    rw [spinLevel_eq_tiltChar, spinLevel_eq_tiltChar, div_mul_div_comm, div_eq_mul_inv]
    congr 2
    ring
  have e2 : spinLevel a x * spinLevel b y =
      tiltChar a x * tiltChar b y *
        (((a : ℝ) + 1) * ((b : ℝ) + 1) * (tiltZ χ x * tiltZ χ y))⁻¹ := by
    rw [spinLevel_eq_tiltChar, spinLevel_eq_tiltChar, div_mul_div_comm, div_eq_mul_inv]
    congr 2
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hD.le)

/-- **The ratio inequality against the spin one half.** For `m ≥ 1` and `0 ≤ x ≤ y`,
    `spinLevel m x * spinLevel 1 y ≤ spinLevel 1 x * spinLevel m y`. -/
theorem spinLevel_ratio_le {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    spinLevel m x * spinLevel 1 y ≤ spinLevel 1 x * spinLevel m y :=
  spinLevel_mul_le_of_le hm hx hxy

/-- The weight of a spin at the lower coupling is at most the ratio of the levels of the spin
    one half times its weight at the higher coupling. -/
theorem spinLevel_le_ratio_mul {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hpos : 0 < spinLevel 1 y) :
    spinLevel m x ≤ spinLevel 1 x / spinLevel 1 y * spinLevel m y := by
  have h := spinLevel_ratio_le hm hx hxy
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact h

theorem spinLevel_zero_eq_one (κ : ℝ) : spinLevel 0 κ = 1 := by
  have hZ : tiltZ χ κ ≠ 0 := (tiltZ_pos (continuous_charPlaq SU2Group su2FundRep) κ).ne'
  have h : tiltChar 0 κ = tiltZ χ κ := by
    unfold tiltChar tiltZ
    simp only [spinChar_zero, mul_one]
  rw [spinLevel_eq_tiltChar, h, Nat.cast_zero, zero_add, one_mul]
  exact div_self hZ

/-- **Every level is nondecreasing in the coupling.** For `0 ≤ x ≤ y`,
    `spinLevel m x ≤ spinLevel m y`. -/
theorem spinLevel_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    spinLevel m x ≤ spinLevel m y := by
  have h := spinLevel_mul_le_of_le (Nat.zero_le m) hx hxy
  rwa [spinLevel_zero_eq_one, spinLevel_zero_eq_one, mul_one, one_mul] at h

end

end Aperanton.RatioOfTheLevelsOfTwoSpinsOfSU2DoesNotFallWhenTheCouplingRises4D
