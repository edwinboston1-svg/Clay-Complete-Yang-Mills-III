/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D
/-!
# The turn that leaves a fluctuation orthogonal to all turns at a pair near the unit pair

Namespace `Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D`.

## What it binds

One framed block step of the side `L` on a torus in four dimensions. A fluctuation of a pair of a
fine field and frames is a vector `w e` at every link and a vector `ζ (y, z)` at every frame of a
coarse site `y` at a fine site `z` near it. A turn `ρ` of the fine sites changes the links by
`linkTurn O ρ`, where `O e` is the rotation of the link `e` of the pair, and the frames by `ρ`.
`stepSize` is the scale invariant sum of the squares of a fluctuation, `stepInner` its inner
product, `vecForm` the linear form of the step at the unit field (set 1222sv), summed over the
coordinates.

## What it proves

1. `exists_orthogonal`: THE NEAREST POINT IS ORTHOGONAL TO ALL DIRECTIONS, for weighted sums and
   families of linear maps on a space of finite dimension.
2. `exists_orthogonal_turn`, `stepSize_turned_le`: one turn leaves of a fluctuation a rest that is
   orthogonal to the change of the pair under every turn, and no larger than the fluctuation.
3. `abs_stepInner_turn_le`: A SLOWLY VARYING MULTIPLE OF THE REST is almost orthogonal to all turns,
   up to the change `ε / L` of the weight over one link.
4. `stepSize_le_vecForm`: a fluctuation that is almost orthogonal to all turns has a size of at most
   `4 * 10 ^ 13` times its flat form, when the rotations of the links are near one in the root of
   the sum of the fourth powers.
5. `sum_divergence_le`, `fourth_le_vecForm`: its divergence, the root of the sum of the fourth
   powers of its links and all differences of its links are paid by the flat form as well.
6. `exists_turn_weighted_sizes`: THE GAUGE OF A FLUCTUATION AT A PAIR NEAR THE UNIT PAIR. One turn
   serves for every slowly varying weight.

## The proof

The flat form pays the size up to some turn (set 1222sv). A fluctuation orthogonal to the turns of
the pair is almost orthogonal to the turns at the unit field, for the difference is `O - 1`, read by
the inequality of Hoelder with fourth powers and that of Sobolev on the torus. So the size in the
gauge of the flat form bounds the size itself. The same orthogonality, read against the divergence,
bounds the divergence; with the curls all differences are bounded, and the fourth powers by
Sobolev's inequality once more. The bounds are free of the number of the coordinates, for all sums
are taken over them.

## The row

The inequality between four values of the effective weight of a level is read at the rest of the
difference of two configurations near the least pair. The errors of second order at a pair near the
unit pair are products of the size, of the fourth powers and of the differences of the weighted rest
with the distance of the pair from the unit pair in the fourth powers. The gain of the potential is
the flat form. So this module pays these errors by the gain.

## The constants at the values the hypotheses force

`18 s + 3 ε ≤ 1 / 8`: the root of the sum of the fourth powers of `O - 1` is at most `s ^ 2` with
`s` below `1 / 144`, and the weight changes over a block by less than the part `1 / 24`. At a pair
over a coarse field of small plaquettes `s` is an inverse power of the logarithm of the coupling.
The numbers `4 * 10 ^ 13`, `10 ^ 18`, `10 ^ 17` are free of the side, of the torus and of the pair.

## The controls

At the unit pair `O` is one, `s` is zero, and the rest is the fluctuation in the gauge of the
divergence. A fluctuation that is the change of the pair under a turn has the rest zero. The forged
claim leaves the factor `2` out of the last step in numbers.

## The field it works towards

The exchange of outsides at every level (roots 2982, 3002), which is asked in the second hypothesis
of the end theorem of SU(2) (root 2935).

## The names it supplies

`exists_orthogonal`; `linkTurn`; `SlowWeight`; `sum_links_shift`; `sum_links_first`;
`sqrt_sum_sq_sum_le`; `inner_numbers`; `sq_norm_sub_le_two`; `two_parts`; `cross_numbers`;
`flat_numbers`; `slope_numbers`; `size_numbers`; `div_numbers`; `divergence_numbers`;
`fourth_numbers`; `stepInner`; `stepSize`; `vecForm`; `vecForm_nonneg`; `links_part_nonneg`;
`frames_part_nonneg`; `stepSize_nonneg`; `links_le_stepSize`; `frames_le_stepSize`; `near_inner_le`;
`stepInner_le`; `sum_parts_eq`; `near_own`; `sum_sites_le_near`; `sum_near_le`; `sum_mul_near_le`;
`sum_sq_coord`; `exists_flat_gauge`; `exists_orthogonal_turn`; `stepSize_sub`; `stepSize_turned_le`;
`abs_stepInner_turn_le`; `sum_rotation_le`; `stepSize_le_vecForm`; `inner_coord`; `sum_div_eq`;
`sum_divergence_le`; `sqrt_sum_fourth_le`; `sum_curl_le_vecForm`; `fourth_le_vecForm`;
`exists_turn_weighted_sizes`.

## The domain of the statements

Tori with `Nf = L Nc`, `L > 0`, at least four coarse sites in every direction, vectors in a
Euclidean space of any finite dimension, linear maps `O e` of a norm of at most one.
-/

set_option autoImplicit false

namespace Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D



noncomputable section

open Finset
open scoped RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.FourthPowerSobolevInequalityOnAFourDimensionalTorus4D
  (sqrt_sum_norm_pow_four_le sum_shift_site_eq)
open Aperanton.TheLinearFormOfAFramedBlockStepIsCoerciveWithANumberFreeOfTheSide4D
  (stepForm stepForm_nonneg stepForm_parts nearSites card_near_le sum_sum_le_of_count
    exists_gauge_le_stepForm)
open Aperanton.TheScaleInvariantNormOfAFramedBlockStepIsBelowItsLinearForm4D
  (allDiff allDiff_eq divReal sum_mul_divReal sqrt_sum_four_links_le mem_nearSites)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (NearBlock coarseOf)

open scoped BigOperators

/-! ## Section 1. The point of a family of directions nearest to given values -/

/-- **THE NEAREST POINT IS ORTHOGONAL TO ALL DIRECTIONS.** Linear maps `g i` of one space with
    weights `c i`, which together are zero at zero alone: for all given values `a i` there is a
    point `ρ` such that `a - g ρ` is orthogonal to every `g σ` in the weighted sum. -/
theorem exists_orthogonal {V I E : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : I → ℝ} (g : I → V →ₗ[ℝ] E)
    (hg : ∀ σ, ∑ i, c i * ‖g i σ‖ ^ 2 = 0 → σ = 0) (a : I → E) :
    ∃ ρ : V, ∀ σ, ∑ i, c i * ⟪a i - g i ρ, g i σ⟫ = 0 := by
  have ha₁ : ∀ σ τ, ∑ i, c i * ⟪a i, g i (σ + τ)⟫ =
      ∑ i, c i * ⟪a i, g i σ⟫ + ∑ i, c i * ⟪a i, g i τ⟫ := fun σ τ ↦ by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add, inner_add_right, mul_add]
  have ha₂ : ∀ (r : ℝ) σ, ∑ i, c i * ⟪a i, g i (r • σ)⟫ = r * ∑ i, c i * ⟪a i, g i σ⟫ :=
    fun r σ ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
      ring
  have h₁ : ∀ ρ ρ' σ, ∑ i, c i * ⟪g i (ρ + ρ'), g i σ⟫ =
      ∑ i, c i * ⟪g i ρ, g i σ⟫ + ∑ i, c i * ⟪g i ρ', g i σ⟫ := fun ρ ρ' σ ↦ by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add, inner_add_left, mul_add]
  have h₂ : ∀ (r : ℝ) ρ σ, ∑ i, c i * ⟪g i (r • ρ), g i σ⟫ =
      r * ∑ i, c i * ⟪g i ρ, g i σ⟫ := fun r ρ σ ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left]
    ring
  have h₃ : ∀ ρ σ τ, ∑ i, c i * ⟪g i ρ, g i (σ + τ)⟫ =
      ∑ i, c i * ⟪g i ρ, g i σ⟫ + ∑ i, c i * ⟪g i ρ, g i τ⟫ := fun ρ σ τ ↦ by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add, inner_add_right, mul_add]
  have h₄ : ∀ (r : ℝ) ρ σ, ∑ i, c i * ⟪g i ρ, g i (r • σ)⟫ =
      r * ∑ i, c i * ⟪g i ρ, g i σ⟫ := fun r ρ σ ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    ring
  let B : V →ₗ[ℝ] Module.Dual ℝ V :=
    LinearMap.mk₂ ℝ (fun ρ σ ↦ ∑ i, c i * ⟪g i ρ, g i σ⟫) h₁ h₂ h₃ h₄
  have hB : ∀ ρ σ, B ρ σ = ∑ i, c i * ⟪g i ρ, g i σ⟫ := fun _ _ ↦ rfl
  let A : Module.Dual ℝ V :=
    { toFun := fun σ ↦ ∑ i, c i * ⟪a i, g i σ⟫
      map_add' := ha₁
      map_smul' := ha₂ }
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun ρ h ↦ hg ρ ?_
    have h5 : B ρ ρ = 0 := by rw [h]; rfl
    rw [hB] at h5
    rw [← h5]
    exact sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]
  obtain ⟨ρ, hρ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hinj A
  refine ⟨ρ, fun σ ↦ ?_⟩
  have h6 : B ρ σ = ∑ i, c i * ⟪a i, g i σ⟫ := by rw [hρ]; rfl
  rw [hB] at h6
  have h7 : ∀ i, c i * ⟪a i - g i ρ, g i σ⟫ =
      c i * ⟪a i, g i σ⟫ - c i * ⟪g i ρ, g i σ⟫ := fun i ↦ by rw [inner_sub_left, mul_sub]
  rw [sum_congr rfl fun i _ ↦ h7 i, sum_sub_distrib, h6, sub_self]

/-! ## Section 2. Fluctuations of a pair and the turns of the fine sites -/

section Turn

variable {N : Fin 4 → ℕ} {ι : Type*} [Fintype ι]

/-- **THE CHANGE OF THE LINKS UNDER A TURN** `σ` of the sites, to the first order: `σ` at the first
    site less `σ` at the second one, which the rotation `O` of the link brings back. -/
def linkTurn (O : Link4D N → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (σ : Site4D N → EuclideanSpace ℝ ι) (e : Link4D N) : EuclideanSpace ℝ ι :=
  σ e.1 - O e (σ (shiftSite4D e.1 e.2))

/-- **A POSITIVE WEIGHT THAT CHANGES SLOWLY**: over one link by at most the part `ε / L`. -/
structure SlowWeight (L : ℕ) (ε : ℝ) (m : Site4D N → ℝ) : Prop where
  /-- The weight is positive. -/
  pos : ∀ z, 0 < m z
  /-- The change over one link. -/
  slope : ∀ e : Link4D N, |m (shiftSite4D e.1 e.2) - m e.1| ≤ ε / L * m e.1

variable [∀ μ, NeZero (N μ)]

/-- The sum over all links of a function of the second site. -/
theorem sum_links_shift (h : Site4D N → ℝ) :
    ∑ e : Link4D N, h (shiftSite4D e.1 e.2) = 4 * ∑ z, h z := by
  rw [Fintype.sum_prod_type_right]
  change ∑ μ : Fin 4, ∑ z, h (shiftSite4D z μ) = _
  have h1 : ∀ μ : Fin 4, ∑ z, h (shiftSite4D z μ) = ∑ z, h z := fun μ ↦ sum_shift_site_eq h μ
  rw [sum_congr rfl fun μ _ ↦ h1 μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The sum over all links of a function of the first site. -/
theorem sum_links_first (h : Site4D N → ℝ) : ∑ e : Link4D N, h e.1 = 4 * ∑ z, h z := by
  rw [Fintype.sum_prod_type_right]
  change ∑ _μ : Fin 4, ∑ z, h z = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The root of a sum of squares of sums is at most the sum of the roots. -/
theorem sqrt_sum_sq_sum_le {α κ : Type*} [Fintype α] [Fintype κ] (g : κ → α → ℝ) :
    √(∑ a, (∑ i, g i a) ^ 2) ≤ ∑ i, √(∑ a, g i a ^ 2) := by
  obtain ⟨G, hG⟩ : ∃ G : κ → EuclideanSpace ℝ α, ∀ i a, G i a = g i a :=
    ⟨fun i ↦ WithLp.toLp 2 (g i), fun _ _ ↦ rfl⟩
  have h1 : ∀ v : EuclideanSpace ℝ α, ‖v‖ = √(∑ a, v a ^ 2) := fun v ↦ by
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
  have h2 := norm_sum_le univ G
  rw [h1] at h2
  have h3 : ∀ a, (∑ i, G i) a = ∑ i, g i a := fun a ↦ by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ hG i a
  have h4 : ∀ i, ‖G i‖ = √(∑ a, g i a ^ 2) := fun i ↦ by
    rw [h1]
    exact congrArg Real.sqrt (sum_congr rfl fun a _ ↦ by rw [hG])
  have h5 : ∑ a, (∑ i, G i) a ^ 2 = ∑ a, (∑ i, g i a) ^ 2 := sum_congr rfl fun a _ ↦ by rw [h3 a]
  have h6 : ∑ i, ‖G i‖ = ∑ i, √(∑ a, g i a ^ 2) := sum_congr rfl fun i _ ↦ h4 i
  rw [h5, h6] at h2
  exact h2

end Turn

/-! ## Section 3. Numbers -/

/-- How the two parts of an inner product go together. -/
theorem inner_numbers {a b X X' Y Y' I K : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (X0 : 0 ≤ X) (X0' : 0 ≤ X')
    (Y0 : 0 ≤ Y) (Y0' : 0 ≤ Y') (h1 : I ≤ √X * √X') (h2 : K ≤ √Y * √Y') :
    a * I + b * K ≤ √(a * X + b * Y) * √(a * X' + b * Y') := by
  obtain ⟨p, p0, rfl⟩ : ∃ p, 0 ≤ p ∧ X = p ^ 2 := ⟨√X, Real.sqrt_nonneg X, (Real.sq_sqrt X0).symm⟩
  obtain ⟨p', p0', rfl⟩ : ∃ p, 0 ≤ p ∧ X' = p ^ 2 :=
    ⟨√X', Real.sqrt_nonneg X', (Real.sq_sqrt X0').symm⟩
  obtain ⟨q, q0, rfl⟩ : ∃ p, 0 ≤ p ∧ Y = p ^ 2 := ⟨√Y, Real.sqrt_nonneg Y, (Real.sq_sqrt Y0).symm⟩
  obtain ⟨q', q0', rfl⟩ : ∃ p, 0 ≤ p ∧ Y' = p ^ 2 :=
    ⟨√Y', Real.sqrt_nonneg Y', (Real.sq_sqrt Y0').symm⟩
  rw [Real.sqrt_sq p0, Real.sqrt_sq p0'] at h1
  rw [Real.sqrt_sq q0, Real.sqrt_sq q0'] at h2
  rw [← Real.sqrt_mul (add_nonneg (mul_nonneg a0 X0) (mul_nonneg b0 Y0))]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 a0) (mul_le_mul_of_nonneg_left h2 b0)).trans
    (Real.le_sqrt_of_sq_le ?_)
  have h3 := mul_nonneg (mul_nonneg a0 b0) (sq_nonneg (p * q' - q * p'))
  linarith only [h3, show (a * p ^ 2 + b * q ^ 2) * (a * p' ^ 2 + b * q' ^ 2) =
    (a * (p * p') + b * (q * q')) ^ 2 + a * b * (p * q' - q * p') ^ 2 by ring]

/-- The square of the length of a difference. -/
theorem sq_norm_sub_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  have h2 := sq_nonneg (‖a‖ - ‖b‖)
  linarith only [h1, h2, show (‖a‖ + ‖b‖) ^ 2 + (‖a‖ - ‖b‖) ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 by ring]

/-- A sum that is at most twice two others, with one number in front. -/
theorem two_parts {l A B C N K : ℝ} (l0 : 0 ≤ l) (h : C ≤ 2 * A + 2 * B) (h1 : l * A ≤ N)
    (h2 : l * B ≤ K) : l * C ≤ 2 * (N + K) := by
  have h3 := mul_le_mul_of_nonneg_left h l0
  linarith only [h3, h1, h2]

/-- Two sums of squares in the size of a side, against each other. -/
theorem cross_numbers {l A B N T X : ℝ} (hl : 0 < l) (hA : (l ^ 2)⁻¹ * A ≤ N) (hB : B ≤ l ^ 2 * T)
    (hX : X ≤ √A * √B) : (l ^ 2)⁻¹ * X ≤ √N * √T := by
  have h1 : ∀ {C M : ℝ}, C ≤ l ^ 2 * M → √C ≤ l * √M := fun h ↦
    (Real.sqrt_le_sqrt h).trans (le_of_eq (by
      rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]))
  have h2 := h1 ((inv_mul_le_iff₀ (pow_pos hl 2)).mp hA)
  have h3 := hX.trans (mul_le_mul h2 (h1 hB) (Real.sqrt_nonneg B)
    (mul_nonneg hl.le (Real.sqrt_nonneg N)))
  rw [inv_mul_le_iff₀ (pow_pos hl 2)]
  linarith only [h3]

/-- The numbers of the flat gauge. -/
theorem flat_numbers {l A B Q : ℝ} (hl : 0 < l) (Q0 : 0 ≤ Q) (hA : A ≤ 10 ^ 12 * l ^ 2 * Q)
    (hB : B ≤ 10 ^ 13 * l ^ 4 * Q) : (l ^ 2)⁻¹ * A + (l ^ 4)⁻¹ * B ≤ 2 * 10 ^ 13 * Q := by
  have h1 : (l ^ 2)⁻¹ * A ≤ 10 ^ 12 * Q := by
    rw [inv_mul_le_iff₀ (pow_pos hl 2)]
    linarith only [hA]
  have h2 : (l ^ 4)⁻¹ * B ≤ 10 ^ 13 * Q := by
    rw [inv_mul_le_iff₀ (pow_pos hl 4)]
    linarith only [hB]
  linarith only [h1, h2, Q0]

/-- The numbers of the change of the weight over the links. -/
theorem slope_numbers {l ε A B N I : ℝ} (hl : 0 < l) (ε0 : 0 ≤ ε)
    (hA : (l ^ 2)⁻¹ * A ≤ N) (hI : I ≤ ε / l * (√A * √(4 * B))) :
    (l ^ 2)⁻¹ * I ≤ 2 * ε * √N * √((l ^ 4)⁻¹ * B) := by
  have h1 : √A ≤ l * √N := by
    have h2 : A ≤ l ^ 2 * N := (inv_mul_le_iff₀ (pow_pos hl 2)).mp hA
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have h3 : √(4 * B) = 2 * √B := by
    rw [show (4 : ℝ) * B = 2 ^ 2 * B by ring, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
      Real.sqrt_sq zero_le_two]
  have h4 : √((l ^ 4)⁻¹ * B) = (l ^ 2)⁻¹ * √B := by
    rw [show (l ^ 4)⁻¹ * B = ((l ^ 2)⁻¹) ^ 2 * B by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg l))]
  have h5 : I ≤ 2 * ε * √N * √B := by
    refine hI.trans ?_
    rw [h3]
    have h6 : ε / l * (√A * (2 * √B)) ≤ ε / l * (l * √N * (2 * √B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
        (mul_nonneg zero_le_two (Real.sqrt_nonneg B))) (div_nonneg ε0 hl.le)
    refine h6.trans (le_of_eq ?_)
    have h7 : ε / l * l = ε := div_mul_cancel₀ ε hl.ne'
    linear_combination (√N * (2 * √B)) * h7
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr (sq_nonneg l))).trans (le_of_eq ?_)
  ring

/-- The numbers of the size of a fluctuation that is almost orthogonal to all turns. -/
theorem size_numbers {n k s ε X Y : ℝ} (n0 : 0 ≤ n) (k0 : 0 ≤ k) (s0 : 0 ≤ s) (ε0 : 0 ≤ ε)
    (hs : 18 * s + 3 * ε ≤ 1 / 8) (hX : X ≤ n * √(296 * s ^ 2 * (n ^ 2 + k ^ 2)))
    (hY : Y ≤ 2 * ε * n * √(2 * (n ^ 2 + k ^ 2))) (h : n ^ 2 ≤ n * k + X + Y) :
    n ^ 2 ≤ 2 * k ^ 2 := by
  have h1 : √(296 * s ^ 2 * (n ^ 2 + k ^ 2)) ≤ 18 * s * (n + k) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : (18 * s * (n + k)) ^ 2 - 296 * s ^ 2 * (n ^ 2 + k ^ 2) =
        s ^ 2 * (28 * (n ^ 2 + k ^ 2) + 648 * (n * k)) := by ring
    have h3 : 0 ≤ s ^ 2 * (28 * (n ^ 2 + k ^ 2) + 648 * (n * k)) := by positivity
    linarith only [h2, h3]
  have h4 : √(2 * (n ^ 2 + k ^ 2)) ≤ 3 / 2 * (n + k) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : (3 / 2 * (n + k)) ^ 2 - 2 * (n ^ 2 + k ^ 2) =
        1 / 4 * (n ^ 2 + k ^ 2) + 9 / 2 * (n * k) := by ring
    have h3 : 0 ≤ 1 / 4 * (n ^ 2 + k ^ 2) + 9 / 2 * (n * k) := by positivity
    linarith only [h2, h3]
  have h5 : X ≤ n * (18 * s * (n + k)) := hX.trans (mul_le_mul_of_nonneg_left h1 n0)
  have h6 : Y ≤ n * (3 * ε * (n + k)) := by
    refine hY.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_))
    ring
  have h7 : n * (18 * s * (n + k)) + n * (3 * ε * (n + k)) ≤ n * (1 / 8 * (n + k)) := by
    have h8 := mul_le_mul_of_nonneg_left hs (mul_nonneg n0 (add_nonneg n0 k0))
    linarith only [h8, show n * (18 * s * (n + k)) + n * (3 * ε * (n + k)) =
      n * (n + k) * (18 * s + 3 * ε) by ring, show n * (1 / 8 * (n + k)) =
        n * (n + k) * (1 / 8) by ring]
  have h8 : 7 * n ^ 2 ≤ 9 * (n * k) := by
    linarith only [h, h5, h6, h7, show n * (1 / 8 * (n + k)) =
      1 / 8 * n ^ 2 + 1 / 8 * (n * k) by ring]
  rcases n0.eq_or_lt with h9 | h9
  · rw [← h9, zero_pow two_ne_zero]
    positivity
  · have h10 : 7 * n ≤ 9 * k := by
      have h11 : n * (7 * n) ≤ n * (9 * k) := by linarith only [h8]
      exact le_of_mul_le_mul_left h11 h9
    have h12 := mul_le_mul h10 h10 (by positivity) (by positivity)
    have h13 := sq_nonneg k
    linarith only [h12, h13]

/-- The numbers of the part of the divergence that the turns see. -/
theorem div_numbers {l ε A C D E N : ℝ} (hl : 0 < l) (hE : (l ^ 4)⁻¹ * E ≤ N)
    (h1 : (l ^ 2)⁻¹ * A + (l ^ 4)⁻¹ * C ≤ 2 * ε * √N * √((l ^ 4)⁻¹ * D))
    (h2 : -C ≤ √E * √(81 * D)) : A ≤ (2 * ε + 9) * √N * √D := by
  have h3 : √((l ^ 4)⁻¹ * D) = (l ^ 2)⁻¹ * √D := by
    rw [show (l ^ 4)⁻¹ * D = ((l ^ 2)⁻¹) ^ 2 * D by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg l))]
  have h4 : √(81 * D) = 9 * √D := by
    rw [show (81 : ℝ) * D = 9 ^ 2 * D by ring, Real.sqrt_mul (show (0 : ℝ) ≤ 9 ^ 2 by norm_num),
      Real.sqrt_sq (show (0 : ℝ) ≤ 9 by norm_num)]
  have h5 : √E ≤ l ^ 2 * √N := by
    refine (Real.sqrt_le_sqrt ((inv_mul_le_iff₀ (pow_pos hl 4)).mp hE)).trans (le_of_eq ?_)
    rw [show l ^ 4 * N = (l ^ 2) ^ 2 * N by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg l)]
  have h6 : -C ≤ l ^ 2 * √N * (9 * √D) := by
    refine h2.trans ?_
    rw [h4]
    exact mul_le_mul_of_nonneg_right h5 (mul_nonneg (by norm_num) (Real.sqrt_nonneg D))
  rw [h3] at h1
  have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg l)
  have h8 := mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr (sq_nonneg l))
  have i1 : l ^ 2 * (l ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hl.ne')
  have i2 : l ^ 2 * (l ^ 4)⁻¹ = (l ^ 2)⁻¹ := by
    rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring, mul_inv, ← mul_assoc, i1, one_mul]
  have h9 : l ^ 2 * ((l ^ 2)⁻¹ * A + (l ^ 4)⁻¹ * C) = A + (l ^ 2)⁻¹ * C := by
    linear_combination A * i1 + C * i2
  have h10 : l ^ 2 * (2 * ε * √N * ((l ^ 2)⁻¹ * √D)) = 2 * ε * √N * √D := by
    linear_combination (2 * ε * √N * √D) * i1
  have h11 : (l ^ 2)⁻¹ * (l ^ 2 * √N * (9 * √D)) = 9 * √N * √D := by
    linear_combination (9 * √N * √D) * i1
  rw [h9, h10] at h7
  rw [h11] at h8
  linarith only [h7, h8]

/-- The numbers of the divergence. -/
theorem divergence_numbers {N K D s ε : ℝ} (N0 : 0 ≤ N) (K0 : 0 ≤ K) (D0 : 0 ≤ D)
    (ε1 : ε ≤ 1 / 2) (h : D ≤ (2 * ε + 9) * √N * √D + 2 * √D * (s * √K)) :
    D ≤ 200 * N + 8 * s ^ 2 * K := by
  obtain ⟨d, d0, rfl⟩ : ∃ d, 0 ≤ d ∧ D = d ^ 2 := ⟨√D, Real.sqrt_nonneg D, (Real.sq_sqrt D0).symm⟩
  obtain ⟨n, n0, rfl⟩ : ∃ d, 0 ≤ d ∧ N = d ^ 2 := ⟨√N, Real.sqrt_nonneg N, (Real.sq_sqrt N0).symm⟩
  obtain ⟨k, k0, rfl⟩ : ∃ d, 0 ≤ d ∧ K = d ^ 2 := ⟨√K, Real.sqrt_nonneg K, (Real.sq_sqrt K0).symm⟩
  rw [Real.sqrt_sq d0, Real.sqrt_sq n0, Real.sqrt_sq k0] at h
  have h1 : (2 * ε + 9) * n * d ≤ 10 * n * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ε1]) n0) d0
  have h2 := sq_nonneg (d - 2 * (10 * n))
  have h3 := sq_nonneg (d - 2 * (2 * (s * k)))
  linarith only [h, h1, h2, h3, show (d - 2 * (10 * n)) ^ 2 + (d - 2 * (2 * (s * k))) ^ 2 =
    2 * d ^ 2 - 4 * (10 * n * d) - 4 * (2 * d * (s * k)) + 2 * (200 * n ^ 2 +
      8 * s ^ 2 * k ^ 2) by ring]

/-- The numbers of the fourth powers. -/
theorem fourth_numbers {s N V K D P A X : ℝ} (s0 : 0 ≤ s) (s1 : 18 * s ≤ 1 / 8) (K0 : 0 ≤ K)
    (V0 : 0 ≤ V) (h1 : N ≤ 4 * 10 ^ 13 * V) (h2 : D ≤ 200 * N + 8 * s ^ 2 * K)
    (h3 : K ≤ 2 * X + 72 * A) (h5 : P ≤ V) (h6 : X ≤ N) (h7 : A = P + D) :
    K ≤ 10 ^ 18 * V ∧ A ≤ 10 ^ 17 * V := by
  have h8 : s ^ 2 ≤ 1 / 20736 := by
    have h9 : s ≤ 1 / 144 := by linarith only [s1]
    exact (pow_le_pow_left₀ s0 h9 2).trans (by norm_num)
  have h10 : 8 * s ^ 2 * K ≤ 1 / 2592 * K := by
    have h11 := mul_le_mul_of_nonneg_right h8 K0
    linarith only [h11]
  have h12 : K ≤ 10 ^ 18 * V := by
    linarith only [h1, h2, h3, h5, h6, h7, h10, V0, K0]
  exact ⟨h12, by linarith only [h1, h2, h5, h7, h10, h12, V0]⟩

/-! ## Section 4. The size of a fluctuation of a framed step and its flat form -/

section Size

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {ι : Type*} [Fintype ι]

/-- **THE INNER PRODUCT OF TWO FLUCTUATIONS** of a framed step: that of the links over the square of
    the side, and that of the frames at the sites near their coarse sites over its fourth power. -/
def stepInner (L : ℕ) (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) (w' : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ' : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ e, ⟪w e, w' e⟫ +
    ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪ζ (y, z), ζ' (y, z)⟫

/-- **THE SIZE OF A FLUCTUATION** of a framed step, the square of the norm. -/
def stepSize (L : ℕ) (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖w e‖ ^ 2 +
    ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2

/-- **THE FLAT FORM OF A FLUCTUATION**: the form of a framed step at the unit field, summed over the
    coordinates. -/
def vecForm (L : ℕ) (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, stepForm L (fun e ↦ w e i) fun p ↦ ζ p i

theorem vecForm_nonneg (hL : 0 < L) (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) : 0 ≤ vecForm L w ζ :=
  sum_nonneg fun _ _ ↦ stepForm_nonneg hL _ _

theorem links_part_nonneg (w : Link4D Nf → EuclideanSpace ℝ ι) :
    0 ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖w e‖ ^ 2 :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem frames_part_nonneg (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    0 ≤ ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg L) 4))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem stepSize_nonneg (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) : 0 ≤ stepSize L w ζ :=
  add_nonneg (links_part_nonneg w) (frames_part_nonneg ζ)

theorem links_le_stepSize (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖w e‖ ^ 2 ≤ stepSize L w ζ :=
  le_add_of_nonneg_right (frames_part_nonneg ζ)

theorem frames_le_stepSize (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 ≤ stepSize L w ζ :=
  le_add_of_nonneg_left (links_part_nonneg w)

/-- The inequality of Cauchy and Schwarz for the frames. -/
theorem near_inner_le (ζ ζ' : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪ζ (y, z), ζ' (y, z)⟫ ≤
      √(∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2) *
        √(∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ' (y, z)‖ ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ((_ : Site4D Nc) × Site4D Nf),
      S = univ.sigma fun y : Site4D Nc ↦ (nearSites L y : Finset (Site4D Nf)) := ⟨_, rfl⟩
  have h3 : ∀ F : (_ : Site4D Nc) × Site4D Nf → ℝ,
      ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, F ⟨y, z⟩ = ∑ p ∈ S, F p := fun F ↦ by
    rw [hS]
    exact (sum_sigma _ _ F).symm
  have h4 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪ζ (y, z), ζ' (y, z)⟫ =
      ∑ p ∈ S, ⟪ζ (p.1, p.2), ζ' (p.1, p.2)⟫ := h3 fun p ↦ ⟪ζ (p.1, p.2), ζ' (p.1, p.2)⟫
  have h5 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 =
      ∑ p ∈ S, ‖ζ (p.1, p.2)‖ ^ 2 := h3 fun p ↦ ‖ζ (p.1, p.2)‖ ^ 2
  have h6 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ' (y, z)‖ ^ 2 =
      ∑ p ∈ S, ‖ζ' (p.1, p.2)‖ ^ 2 := h3 fun p ↦ ‖ζ' (p.1, p.2)‖ ^ 2
  have h7 : ∑ p ∈ S, ⟪ζ (p.1, p.2), ζ' (p.1, p.2)⟫ ≤
      ∑ p ∈ S, ‖ζ (p.1, p.2)‖ * ‖ζ' (p.1, p.2)‖ :=
    sum_le_sum fun p _ ↦ real_inner_le_norm (ζ (p.1, p.2)) (ζ' (p.1, p.2))
  have h8 := Real.sum_mul_le_sqrt_mul_sqrt S (fun p ↦ ‖ζ (p.1, p.2)‖) fun p ↦ ‖ζ' (p.1, p.2)‖
  rw [h4, h5, h6]
  exact h7.trans h8

/-- The inequality of Cauchy and Schwarz for fluctuations. -/
theorem stepInner_le (w w' : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ ζ' : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    stepInner L w ζ w' ζ' ≤ √(stepSize L w ζ) * √(stepSize L w' ζ') := by
  obtain ⟨a, ha⟩ : ∃ a, a = ((L : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ((L : ℝ) ^ 4)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have h1 : ∑ e, ⟪w e, w' e⟫ ≤ √(∑ e, ‖w e‖ ^ 2) * √(∑ e, ‖w' e‖ ^ 2) :=
    (sum_le_sum fun e _ ↦ real_inner_le_norm (w e) (w' e)).trans
      (Real.sum_mul_le_sqrt_mul_sqrt univ (fun e ↦ ‖w e‖) fun e ↦ ‖w' e‖)
  have h2 := near_inner_le (L := L) ζ ζ'
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ e, ‖w e‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = ∑ e, ‖w' e‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ' (y, z)‖ ^ 2 :=
    ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have X0' : 0 ≤ X' := by rw [hX']; exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have Y0 : 0 ≤ Y := by rw [hY]; exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have Y0' : 0 ≤ Y' := by rw [hY']; exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← hX, ← hX'] at h1
  rw [← hY, ← hY'] at h2
  unfold stepInner stepSize
  rw [← hX, ← hX', ← hY, ← hY', ← ha, ← hb]
  exact inner_numbers a0 b0 X0 X0' Y0 Y0' h1 h2

/-- The sums over the links and over the frames as one sum. -/
theorem sum_parts_eq (a b : ℝ) (F : Link4D Nf → ℝ) (G : Site4D Nc × Site4D Nf → ℝ) :
    ∑ i : Link4D Nf ⊕ (Site4D Nc × Site4D Nf),
      (Sum.elim (fun _ ↦ a) (fun p ↦ if p.2 ∈ nearSites L p.1 then b else 0) i : ℝ) *
        Sum.elim F G i = a * ∑ e, F e + b * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, G (y, z) := by
  rw [Fintype.sum_sum_type]
  change ∑ e, a * F e + ∑ p : Site4D Nc × Site4D Nf,
    (if p.2 ∈ nearSites L p.1 then b else 0) * G p = _
  have h0 : ∑ p : Site4D Nc × Site4D Nf, (if p.2 ∈ nearSites L p.1 then b else 0) * G p =
      ∑ y : Site4D Nc, ∑ z : Site4D Nf, (if z ∈ nearSites L y then b else 0) * G (y, z) :=
    Fintype.sum_prod_type _
  have h9 : ∑ e, a * F e = a * ∑ e, F e := (mul_sum _ _ _).symm
  rw [h0, h9, mul_sum _ _ b]
  refine congrArg (fun t ↦ a * ∑ e, F e + t) (sum_congr rfl fun y _ ↦ ?_)
  have h1 : ∀ z, (if z ∈ nearSites L y then b else 0) * G (y, z) =
      if z ∈ nearSites L y then b * G (y, z) else 0 := fun z ↦ by
    split_ifs
    · rfl
    · exact zero_mul _
  refine (sum_congr rfl fun z _ ↦ h1 z).trans ?_
  rw [Finset.sum_ite_mem_eq, mul_sum]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- A fine site is near the coarse site of its block. -/
theorem near_own (z : Site4D Nf) : NearBlock L (coarseOf L z : Site4D Nc) z :=
  ⟨fun _ ↦ 1, fun μ ↦ by
    change (coarseOf L z : Site4D Nc) μ + 1 = (coarseOf L z : Site4D Nc) μ + ((1 : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_one]⟩

/-- A sum over the sites is at most the sum over the sites near all coarse sites. -/
theorem sum_sites_le_near {h : Site4D Nf → ℝ} (h0 : ∀ z, 0 ≤ h z) :
    ∑ z, h z ≤ ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, h z := by
  have h1 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, h z =
      ∑ z, ∑ y : Site4D Nc, if z ∈ nearSites L y then h z else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_mem_eq]
  rw [h1]
  refine sum_le_sum fun z _ ↦ ?_
  have h2 := single_le_sum (f := fun y : Site4D Nc ↦ if z ∈ nearSites L y then h z else 0)
    (fun y _ ↦ by
      change 0 ≤ if z ∈ nearSites L y then h z else 0
      split_ifs
      · exact h0 z
      · exact le_refl 0) (mem_univ (coarseOf L z : Site4D Nc))
  refine le_trans (le_of_eq ?_) h2
  exact (ite_eq_left (mem_nearSites.mpr (near_own z))).symm

/-- The sum over the sites near all coarse sites is at most `81` times the sum over the sites. -/
theorem sum_near_le {h : Site4D Nf → ℝ} (h0 : ∀ z, 0 ≤ h z) :
    ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, h z ≤ 81 * ∑ z, h z := by
  have h1 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, h z ≤ (81 : ℕ) * ∑ z, h z :=
    sum_sum_le_of_count (S := fun y : Site4D Nc ↦ (nearSites L y : Finset (Site4D Nf)))
      (fun z T hT ↦ card_near_le z T fun y hy ↦ mem_nearSites.mp (hT y hy)) (F := h) h0
  exact_mod_cast h1

/-- The frames against a function of the sites. -/
theorem sum_mul_near_le (η : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι)
    (F : Site4D Nf → EuclideanSpace ℝ ι) :
    ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), F z⟫ ≤
      √(∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2) * √(81 * ∑ z, ‖F z‖ ^ 2) :=
  (near_inner_le (L := L) η fun p ↦ F p.2).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sum_near_le fun z ↦ sq_nonneg ‖F z‖)) (Real.sqrt_nonneg _))

/-- The squares of the lengths are the squares of the coordinates. -/
theorem sum_sq_coord {α : Type*} (s : Finset α) (v : α → EuclideanSpace ℝ ι) :
    ∑ a ∈ s, ‖v a‖ ^ 2 = ∑ i, ∑ a ∈ s, v a i ^ 2 := by
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ EuclideanSpace.real_norm_sq_eq (v a)

/-- **THE GAUGE OF THE FLAT FORM**: up to one turn of the sites the size of a fluctuation is paid by
    its flat form. -/
theorem exists_flat_gauge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (w : Link4D Nf → EuclideanSpace ℝ ι) (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ∃ ρ : Site4D Nf → EuclideanSpace ℝ ι,
      stepSize L (fun e ↦ w e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) (fun p ↦ ζ p - ρ p.2) ≤
        2 * 10 ^ 13 * vecForm L w ζ := by
  have h1 := fun i ↦ exists_gauge_le_stepForm hL hNf h4 (fun e ↦ w e i) fun p ↦ ζ p i
  choose r hr hr' using h1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site4D Nf → EuclideanSpace ℝ ι, ∀ z i, ρ z i = r i z :=
    ⟨fun z ↦ WithLp.toLp 2 fun i ↦ r i z, fun _ _ ↦ rfl⟩
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have Q0 := vecForm_nonneg hL w ζ
  have h2 : ∑ e, ‖w e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)‖ ^ 2 ≤
      10 ^ 12 * (L : ℝ) ^ 2 * vecForm L w ζ := by
    rw [sum_sq_coord]
    unfold vecForm
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    refine le_trans (le_of_eq (sum_congr rfl fun e _ ↦ ?_)) (hr i)
    rw [PiLp.add_apply, PiLp.sub_apply, hρ, hρ]
    rfl
  have h3 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z) - ρ z‖ ^ 2 ≤
      10 ^ 13 * (L : ℝ) ^ 4 * vecForm L w ζ := by
    have h5 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z) - ρ z‖ ^ 2 =
        ∑ i, ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (ζ (y, z) i - r i z) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_sq_coord]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun z _ ↦ ?_
      rw [PiLp.sub_apply, hρ]
    rw [h5]
    unfold vecForm
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ hr' i
  refine ⟨ρ, ?_⟩
  unfold stepSize
  exact flat_numbers hL1 Q0 h2 h3

/-- **THE TURN THAT LEAVES A FLUCTUATION ORTHOGONAL TO ALL TURNS.** For every fluctuation of links
    and frames there is a turn `ρ` of the fine sites such that what is left of the fluctuation is
    orthogonal to the change of the pair under every turn. -/
theorem exists_orthogonal_turn (hL : 0 < L)
    (O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (w : Link4D Nf → EuclideanSpace ℝ ι) (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ∃ ρ : Site4D Nf → EuclideanSpace ℝ ι, ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      stepInner L (fun e ↦ w e - linkTurn O ρ e) (fun p ↦ ζ p - ρ p.2) (linkTurn O σ)
        (fun p ↦ σ p.2) = 0 := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let g : Link4D Nf ⊕ (Site4D Nc × Site4D Nf) →
      (Site4D Nf → EuclideanSpace ℝ ι) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    Sum.elim (fun e ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Site4D Nf ↦ EuclideanSpace ℝ ι) e.1 -
      (O e).comp (LinearMap.proj (R := ℝ) (φ := fun _ : Site4D Nf ↦ EuclideanSpace ℝ ι)
        (shiftSite4D e.1 e.2)))
      fun p ↦ LinearMap.proj (R := ℝ) (φ := fun _ : Site4D Nf ↦ EuclideanSpace ℝ ι) p.2
  have hg : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      ∑ i, (Sum.elim (fun _ ↦ ((L : ℝ) ^ 2)⁻¹) (fun p : Site4D Nc × Site4D Nf ↦
        if p.2 ∈ nearSites L p.1 then ((L : ℝ) ^ 4)⁻¹ else 0) i : ℝ) * ‖g i σ‖ ^ 2 = 0 →
          σ = 0 := fun σ h ↦ by
    have h1 : ∑ i, (Sum.elim (fun _ ↦ ((L : ℝ) ^ 2)⁻¹) (fun p : Site4D Nc × Site4D Nf ↦
        if p.2 ∈ nearSites L p.1 then ((L : ℝ) ^ 4)⁻¹ else 0) i : ℝ) * ‖g i σ‖ ^ 2 =
        stepSize L (linkTurn O σ) (fun p : Site4D Nc × Site4D Nf ↦ σ p.2) :=
      (sum_congr rfl fun i _ ↦ by cases i <;> rfl).trans
        (sum_parts_eq ((L : ℝ) ^ 2)⁻¹ ((L : ℝ) ^ 4)⁻¹ (fun e ↦ ‖linkTurn O σ e‖ ^ 2)
          fun p : Site4D Nc × Site4D Nf ↦ ‖σ p.2‖ ^ 2)
    have h2 : ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖σ z‖ ^ 2 ≤ 0 :=
      (frames_le_stepSize (L := L) (linkTurn O σ)
        fun p : Site4D Nc × Site4D Nf ↦ σ p.2).trans (le_of_eq (h1.symm.trans h))
    have h3 : ∑ z, ‖σ z‖ ^ 2 ≤ 0 := by
      have h5 : ((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖σ z‖ ^ 2 ≤ 0 :=
        (mul_le_mul_of_nonneg_left (sum_sites_le_near (Nc := Nc) (L := L)
          fun z ↦ sq_nonneg ‖σ z‖) (inv_nonneg.mpr (pow_nonneg hL1.le 4))).trans h2
      rwa [inv_mul_le_iff₀ (pow_pos hL1 4), mul_zero] at h5
    funext z
    have h6 : ‖σ z‖ ^ 2 ≤ 0 :=
      (single_le_sum (f := fun z ↦ ‖σ z‖ ^ 2) (fun z _ ↦ sq_nonneg _) (mem_univ z)).trans h3
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h6 (sq_nonneg _)))
  obtain ⟨ρ, hρ⟩ := exists_orthogonal g hg (Sum.elim w ζ)
  refine ⟨ρ, fun σ ↦ Eq.trans ?_ (hρ σ)⟩
  refine (sum_parts_eq ((L : ℝ) ^ 2)⁻¹ ((L : ℝ) ^ 4)⁻¹
    (fun e ↦ ⟪w e - linkTurn O ρ e, linkTurn O σ e⟫)
      fun p : Site4D Nc × Site4D Nf ↦ ⟪ζ p - ρ p.2, σ p.2⟫).symm.trans ?_
  exact sum_congr rfl fun i _ ↦ by cases i <;> rfl

/-- The size of a fluctuation in terms of what is left and what is taken off. -/
theorem stepSize_sub (w w' : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ ζ' : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    stepSize L w ζ = stepSize L (fun e ↦ w e - w' e) (fun p ↦ ζ p - ζ' p) +
      2 * stepInner L (fun e ↦ w e - w' e) (fun p ↦ ζ p - ζ' p) w' ζ' + stepSize L w' ζ' := by
  have h : ∀ a b : EuclideanSpace ℝ ι, ‖a‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * ⟪a - b, b⟫ + ‖b‖ ^ 2 :=
    fun a b ↦ by
      have h1 := norm_add_sq_real (a - b) b
      rwa [sub_add_cancel] at h1
  have h1 : ∑ e, ‖w e‖ ^ 2 =
      ∑ e, (‖w e - w' e‖ ^ 2 + 2 * ⟪w e - w' e, w' e⟫ + ‖w' e‖ ^ 2) :=
    sum_congr rfl fun e _ ↦ h (w e) (w' e)
  have h2 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ζ (y, z)‖ ^ 2 =
      ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, (‖ζ (y, z) - ζ' (y, z)‖ ^ 2 +
        2 * ⟪ζ (y, z) - ζ' (y, z), ζ' (y, z)⟫ + ‖ζ' (y, z)‖ ^ 2) :=
    sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ h (ζ (y, z)) (ζ' (y, z))
  unfold stepSize stepInner
  rw [h1, h2]
  simp only [sum_add_distrib, ← mul_sum]
  ring

/-- **WHAT IS LEFT IS NOT LARGER** than the fluctuation itself. -/
theorem stepSize_turned_le {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {w : Link4D Nf → EuclideanSpace ℝ ι} {ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι}
    {ρ : Site4D Nf → EuclideanSpace ℝ ι}
    (h : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι, stepInner L (fun e ↦ w e - linkTurn O ρ e)
      (fun p ↦ ζ p - ρ p.2) (linkTurn O σ) (fun p ↦ σ p.2) = 0) :
    stepSize L (fun e ↦ w e - linkTurn O ρ e) (fun p ↦ ζ p - ρ p.2) ≤ stepSize L w ζ := by
  have h1 := stepSize_sub (L := L) w (linkTurn O ρ) ζ fun p ↦ ρ p.2
  rw [h ρ, mul_zero, add_zero] at h1
  rw [h1]
  exact le_add_of_nonneg_right (stepSize_nonneg _ _)

/-- **A SLOWLY VARYING MULTIPLE OF WHAT IS LEFT** is almost orthogonal to all turns. -/
theorem abs_stepInner_turn_le (hL : 0 < L)
    {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hO : ∀ e v, ‖O e v‖ ≤ ‖v‖) {w : Link4D Nf → EuclideanSpace ℝ ι}
    {ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι}
    (h : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      stepInner L w ζ (linkTurn O σ) (fun p ↦ σ p.2) = 0)
    {m : Site4D Nf → ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (hm : SlowWeight L ε m)
    (σ : Site4D Nf → EuclideanSpace ℝ ι) :
    |stepInner L (fun e ↦ m e.1 • w e) (fun p ↦ m p.2 • ζ p) (linkTurn O σ) fun p ↦ σ p.2| ≤
      2 * ε * √(stepSize L (fun e ↦ m e.1 • w e) fun p ↦ m p.2 • ζ p) *
        √(((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖σ z‖ ^ 2) := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨I, hI⟩ : ∃ I, I = ∑ e : Link4D Nf, (m (shiftSite4D e.1 e.2) - m e.1) *
      ⟪w e, O e (σ (shiftSite4D e.1 e.2))⟫ := ⟨_, rfl⟩
  have h1 : stepInner L (fun e ↦ m e.1 • w e) (fun p ↦ m p.2 • ζ p) (linkTurn O σ)
      (fun p ↦ σ p.2) = ((L : ℝ) ^ 2)⁻¹ * I := by
    have h2 : ((L : ℝ) ^ 2)⁻¹ * ∑ e, ⟪w e, linkTurn O (fun z ↦ m z • σ z) e⟫ +
        ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪ζ (y, z), m z • σ z⟫ = 0 :=
      h fun z ↦ m z • σ z
    have h3 : ∀ e : Link4D Nf, ⟪m e.1 • w e, linkTurn O σ e⟫ =
        ⟪w e, linkTurn O (fun z ↦ m z • σ z) e⟫ + (m (shiftSite4D e.1 e.2) - m e.1) *
          ⟪w e, O e (σ (shiftSite4D e.1 e.2))⟫ := fun e ↦ by
      change ⟪m e.1 • w e, σ e.1 - O e (σ (shiftSite4D e.1 e.2))⟫ =
        ⟪w e, m e.1 • σ e.1 - O e (m (shiftSite4D e.1 e.2) • σ (shiftSite4D e.1 e.2))⟫ +
          (m (shiftSite4D e.1 e.2) - m e.1) * ⟪w e, O e (σ (shiftSite4D e.1 e.2))⟫
      rw [map_smul, real_inner_smul_left, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right]
      ring
    have h5 : ∑ e : Link4D Nf, ⟪m e.1 • w e, linkTurn O σ e⟫ =
        ∑ e, ⟪w e, linkTurn O (fun z ↦ m z • σ z) e⟫ + I := by
      rw [hI, ← sum_add_distrib]
      exact sum_congr rfl fun e _ ↦ h3 e
    have h6 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪m z • ζ (y, z), σ z⟫ =
        ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪ζ (y, z), m z • σ z⟫ :=
      sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]
    change ((L : ℝ) ^ 2)⁻¹ * ∑ e : Link4D Nf, ⟪m e.1 • w e, linkTurn O σ e⟫ +
      ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪m z • ζ (y, z), σ z⟫ = _
    rw [h5, h6, mul_add]
    linarith only [h2]
  have h7 : |I| ≤ ε / L * (√(∑ e : Link4D Nf, ‖m e.1 • w e‖ ^ 2) *
      √(4 * ∑ z, ‖σ z‖ ^ 2)) := by
    have h8 : ∀ e : Link4D Nf, |(m (shiftSite4D e.1 e.2) - m e.1) *
        ⟪w e, O e (σ (shiftSite4D e.1 e.2))⟫| ≤
          ε / L * (‖m e.1 • w e‖ * ‖σ (shiftSite4D e.1 e.2)‖) := fun e ↦ by
      have h10 : |⟪w e, O e (σ (shiftSite4D e.1 e.2))⟫| ≤
          ‖w e‖ * ‖σ (shiftSite4D e.1 e.2)‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hO e _) (norm_nonneg _))
      rw [abs_mul, norm_smul, Real.norm_of_nonneg (hm.pos e.1).le]
      refine (mul_le_mul (hm.slope e) h10 (abs_nonneg _)
        (mul_nonneg (div_nonneg ε0 hL1.le) (hm.pos e.1).le)).trans (le_of_eq ?_)
      ring
    rw [hI]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ ↦ h8 e).trans ?_)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ε0 hL1.le)
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun e : Link4D Nf ↦ ‖m e.1 • w e‖)
      fun e ↦ ‖σ (shiftSite4D e.1 e.2)‖).trans (le_of_eq ?_)
    rw [sum_links_shift fun z ↦ ‖σ z‖ ^ 2]
  rw [h1, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (L : ℝ)))]
  exact slope_numbers hL1 ε0
    (links_le_stepSize (L := L) (fun e ↦ m e.1 • w e) fun p ↦ m p.2 • ζ p) h7

/-- The rotations of the links against a function of the sites, in the fourth powers. -/
theorem sum_rotation_le {α : Link4D Nf → ℝ} {s : ℝ} (hs : √(∑ e, α e ^ 4) ≤ s ^ 2)
    (σ : Site4D Nf → EuclideanSpace ℝ ι) :
    ∑ e : Link4D Nf, α e ^ 2 * ‖σ (shiftSite4D e.1 e.2)‖ ^ 2 ≤
      s ^ 2 * (2 * √(∑ z, ‖σ z‖ ^ 4)) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun e : Link4D Nf ↦ α e ^ 2)
    fun e ↦ ‖σ (shiftSite4D e.1 e.2)‖ ^ 2
  have h2 : ∑ e : Link4D Nf, (α e ^ 2) ^ 2 = ∑ e, α e ^ 4 :=
    sum_congr rfl fun e _ ↦ by ring
  have h3 : ∑ e : Link4D Nf, (‖σ (shiftSite4D e.1 e.2)‖ ^ 2) ^ 2 = 4 * ∑ z, ‖σ z‖ ^ 4 := by
    rw [← sum_links_shift fun z ↦ ‖σ z‖ ^ 4]
    exact sum_congr rfl fun e _ ↦ by ring
  have h4 : √(4 * ∑ z, ‖σ z‖ ^ 4) = 2 * √(∑ z, ‖σ z‖ ^ 4) := by
    rw [show (4 : ℝ) * ∑ z, ‖σ z‖ ^ 4 = 2 ^ 2 * ∑ z, ‖σ z‖ ^ 4 by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), Real.sqrt_sq zero_le_two]
  rw [h2, h3, h4] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hs
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

/-- **A FLUCTUATION THAT IS ALMOST ORTHOGONAL TO ALL TURNS** has a size that its flat form pays,
    when the rotations of the links are near one in the fourth powers. -/
theorem stepSize_le_vecForm (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {α : Link4D Nf → ℝ}
    (hα : ∀ e v, ‖O e v - v‖ ≤ α e * ‖v‖) {s ε : ℝ} (s0 : 0 ≤ s) (ε0 : 0 ≤ ε)
    (hs : √(∑ e, α e ^ 4) ≤ s ^ 2) (hsε : 18 * s + 3 * ε ≤ 1 / 8)
    {u : Link4D Nf → EuclideanSpace ℝ ι} {η : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι}
    (h : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      |stepInner L u η (linkTurn O σ) fun p ↦ σ p.2| ≤
        2 * ε * √(stepSize L u η) * √(((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖σ z‖ ^ 2)) :
    stepSize L u η ≤ 4 * 10 ^ 13 * vecForm L u η := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨ρ, hρ⟩ := exists_flat_gauge hL hNf h4 u η
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = stepSize L u η := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = stepSize L
    (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) fun p ↦ η p - ρ p.2 := ⟨_, rfl⟩
  have N0 : 0 ≤ N₂ := by rw [hN₂]; exact stepSize_nonneg _ _
  have K0 : 0 ≤ K₂ := by rw [hK₂]; exact stepSize_nonneg _ _
  -- the turn itself and its differences
  obtain ⟨S, hS⟩ : ∃ S, S = ((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖ρ z‖ ^ 2 := ⟨_, rfl⟩
  have l4 : (0 : ℝ) ≤ ((L : ℝ) ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hL1.le 4)
  have l2 : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hS2 : S ≤ 2 * (N₂ + K₂) := by
    have h1 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖ρ z‖ ^ 2 ≤
        2 * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2 +
          2 * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z) - ρ z‖ ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_
      have h2 := sq_norm_sub_le_two (η (y, z)) (η (y, z) - ρ z)
      rwa [sub_sub_cancel] at h2
    have h3 : ((L : ℝ) ^ 4)⁻¹ *
        ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2 ≤ N₂ := by
      rw [hN₂]
      exact frames_le_stepSize (L := L) u η
    have h5 : ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y,
        ‖η (y, z) - ρ z‖ ^ 2 ≤ K₂ := by
      rw [hK₂]
      exact frames_le_stepSize (L := L)
        (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) fun p ↦ η p - ρ p.2
    rw [hS]
    exact (mul_le_mul_of_nonneg_left (sum_sites_le_near (Nc := Nc) (L := L)
      fun z ↦ sq_nonneg ‖ρ z‖) l4).trans (two_parts l4 h1 h3 h5)
  obtain ⟨G, hG⟩ : ∃ G, G = ((L : ℝ) ^ 2)⁻¹ *
    ∑ e : Link4D Nf, ‖ρ (shiftSite4D e.1 e.2) - ρ e.1‖ ^ 2 := ⟨_, rfl⟩
  have hG2 : G ≤ 2 * (N₂ + K₂) := by
    have h1 : ∑ e : Link4D Nf, ‖ρ (shiftSite4D e.1 e.2) - ρ e.1‖ ^ 2 ≤
        2 * ∑ e, ‖u e‖ ^ 2 + 2 * ∑ e, ‖u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)‖ ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e _ ↦ ?_
      have h2 := sq_norm_sub_le_two (u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) (u e)
      rw [add_sub_cancel_left] at h2
      linarith only [h2]
    have h3 : ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖u e‖ ^ 2 ≤ N₂ := by
      rw [hN₂]
      exact links_le_stepSize (L := L) u η
    have h5 : ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)‖ ^ 2 ≤ K₂ := by
      rw [hK₂]
      exact links_le_stepSize (L := L)
        (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) fun p ↦ η p - ρ p.2
    rw [hG]
    exact two_parts l2 h1 h3 h5
  -- the fourth powers of the turn
  have hF : √(∑ z, ‖ρ z‖ ^ 4) ≤ (L : ℝ) ^ 2 * (148 * (N₂ + K₂)) := by
    have hN : ∀ μ, (L : ℝ) ≤ Nf μ := fun μ ↦ by
      rw [hNf μ]
      exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right L (lt_of_lt_of_le (by norm_num) (h4 μ)))
    have h1 := sqrt_sum_norm_pow_four_le hL1 hN ρ
    have h2 : ∑ μ, ∑ z, ‖ρ (shiftSite4D z μ) - ρ z‖ ^ 2 = (L : ℝ) ^ 2 * G := by
      rw [hG, mul_inv_cancel_left₀ (pow_ne_zero 2 hL1.ne')]
      exact (Fintype.sum_prod_type_right fun e : Link4D Nf ↦
        ‖ρ (shiftSite4D e.1 e.2) - ρ e.1‖ ^ 2).symm
    have h3 : (∑ z, ‖ρ z‖ ^ 2) / (L : ℝ) ^ 2 = (L : ℝ) ^ 2 * S := by
      rw [hS, div_eq_iff (pow_ne_zero 2 hL1.ne')]
      have h5 : (L : ℝ) ^ 4 * ((L : ℝ) ^ 4)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 4 hL1.ne')
      linear_combination -(∑ z, ‖ρ z‖ ^ 2) * h5
    rw [h2, h3] at h1
    refine h1.trans ?_
    have h5 : 2 * S + 72 * G ≤ 148 * (N₂ + K₂) := by linarith only [hS2, hG2]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (L : ℝ))
    linarith only [h6]
  -- the three parts of the size
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ e : Link4D Nf,
    ⟪u e, O e (ρ (shiftSite4D e.1 e.2)) - ρ (shiftSite4D e.1 e.2)⟫ := ⟨_, rfl⟩
  have hX2 : ((L : ℝ) ^ 2)⁻¹ * X ≤ √N₂ * √(296 * s ^ 2 * (√N₂ ^ 2 + √K₂ ^ 2)) := by
    have h1 : X ≤ √(∑ e, ‖u e‖ ^ 2) *
        √(∑ e : Link4D Nf, α e ^ 2 * ‖ρ (shiftSite4D e.1 e.2)‖ ^ 2) := by
      rw [hX]
      have h2 : ∀ e : Link4D Nf, ⟪u e, O e (ρ (shiftSite4D e.1 e.2)) -
          ρ (shiftSite4D e.1 e.2)⟫ ≤ ‖u e‖ * (α e * ‖ρ (shiftSite4D e.1 e.2)‖) := fun e ↦
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hα e _) (norm_nonneg _))
      refine (sum_le_sum fun e _ ↦ h2 e).trans ((Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun e ↦ ‖u e‖) fun e ↦ α e * ‖ρ (shiftSite4D e.1 e.2)‖).trans (le_of_eq ?_))
      refine congrArg (fun t ↦ √(∑ e, ‖u e‖ ^ 2) * √t) (sum_congr rfl fun e _ ↦ ?_)
      rw [mul_pow]
    refine cross_numbers hL1 ((links_le_stepSize (L := L) u η).trans (le_of_eq hN₂.symm)) ?_ h1
    rw [Real.sq_sqrt N0, Real.sq_sqrt K0]
    refine (sum_rotation_le hs ρ).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hF (mul_nonneg zero_le_two (sq_nonneg s))
    linarith only [h2]
  have hY2 : stepInner L u η (linkTurn O ρ) (fun p ↦ ρ p.2) ≤
      2 * ε * √N₂ * √(2 * (√N₂ ^ 2 + √K₂ ^ 2)) := by
    refine ((le_abs_self _).trans (h ρ)).trans ?_
    rw [← hN₂, ← hS, Real.sq_sqrt N0, Real.sq_sqrt K0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS2) (by positivity)
  have hsum : N₂ = stepInner L u η (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1))
      (fun p ↦ η p - ρ p.2) + ((L : ℝ) ^ 2)⁻¹ * X +
        stepInner L u η (linkTurn O ρ) fun p ↦ ρ p.2 := by
    have h1 : ∑ e, ‖u e‖ ^ 2 = ∑ e, ⟪u e, u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)⟫ + X +
        ∑ e, ⟪u e, linkTurn O ρ e⟫ := by
      rw [hX, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_add_right]
      refine congrArg (fun t ↦ ⟪u e, t⟫) ?_
      unfold linkTurn
      abel
    have h2 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2 =
        ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), η (y, z) - ρ z⟫ +
          ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), ρ z⟫ := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, sub_add_cancel]
    have h3 : stepSize L u η = ((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖u e‖ ^ 2 +
        ((L : ℝ) ^ 4)⁻¹ * ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2 := rfl
    have h5 : stepInner L u η (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1))
        (fun p ↦ η p - ρ p.2) = ((L : ℝ) ^ 2)⁻¹ *
          ∑ e, ⟪u e, u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)⟫ + ((L : ℝ) ^ 4)⁻¹ *
            ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), η (y, z) - ρ z⟫ := rfl
    have h6 : stepInner L u η (linkTurn O ρ) (fun p ↦ ρ p.2) = ((L : ℝ) ^ 2)⁻¹ *
        ∑ e, ⟪u e, linkTurn O ρ e⟫ + ((L : ℝ) ^ 4)⁻¹ *
          ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), ρ z⟫ := rfl
    rw [hN₂, h3, h5, h6, h1, h2]
    ring
  have h1 := stepInner_le (L := L) u (fun e ↦ u e + (ρ (shiftSite4D e.1 e.2) - ρ e.1)) η
    fun p ↦ η p - ρ p.2
  rw [← hN₂, ← hK₂] at h1
  have h2 := size_numbers (Real.sqrt_nonneg N₂) (Real.sqrt_nonneg K₂) s0 ε0 hsε hX2 hY2 (by
    rw [Real.sq_sqrt N0]
    linarith only [hsum, h1])
  rw [Real.sq_sqrt N0, Real.sq_sqrt K0] at h2
  rw [← hN₂]
  rw [← hK₂] at hρ
  linarith only [h2, hρ]

/-- The inner product in coordinates. -/
theorem inner_coord (a b : EuclideanSpace ℝ ι) : ⟪a, b⟫ = ∑ i, a i * b i := by
  have h1 := norm_add_sq_real a b
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq a,
    EuclideanSpace.real_norm_sq_eq b] at h1
  have h2 : ∑ i, (a + b) i ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.add_apply]
    ring
  linarith only [h1, h2]

/-- The squares of the divergences of all coordinates, as one inner product with the field. -/
theorem sum_div_eq (u : Link4D Nf → EuclideanSpace ℝ ι) {F : Site4D Nf → EuclideanSpace ℝ ι}
    (hF : ∀ x i, F x i = divReal (fun e ↦ u e i) x) :
    ∑ x, ‖F x‖ ^ 2 = ∑ e : Link4D Nf, ⟪u e, F e.1 - F (shiftSite4D e.1 e.2)⟫ := by
  have h2 : ∀ i, ∑ x, F x i ^ 2 =
      ∑ e : Link4D Nf, u e i * (F e.1 i - F (shiftSite4D e.1 e.2) i) := fun i ↦ by
    have h3 : ∑ x, divReal (fun e ↦ u e i) x * divReal (fun e ↦ u e i) x =
        -∑ e : Link4D Nf, latticeGrad4D (fun x ↦ divReal (fun e ↦ u e i) x) e * u e i :=
      sum_mul_divReal (fun x ↦ divReal (fun e ↦ u e i) x) fun e ↦ u e i
    have h5 : ∑ x, F x i ^ 2 =
        ∑ x, divReal (fun e ↦ u e i) x * divReal (fun e ↦ u e i) x :=
      sum_congr rfl fun x _ ↦ by rw [hF, pow_two]
    rw [h5, h3, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [hF, hF]
    change -((divReal (fun e ↦ u e i) (shiftSite4D e.1 e.2) -
      divReal (fun e ↦ u e i) e.1) * u e i) = _
    ring
  rw [sum_sq_coord, sum_congr rfl fun i _ ↦ h2 i, sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [inner_coord]
  exact sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]

/-- **THE DIVERGENCE OF A FLUCTUATION THAT IS ALMOST ORTHOGONAL TO ALL TURNS** is paid by its size
    and by a small part of the root of its fourth powers. -/
theorem sum_divergence_le (hL : 0 < L)
    {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {α : Link4D Nf → ℝ}
    (hα : ∀ e v, ‖O e v - v‖ ≤ α e * ‖v‖) {s ε : ℝ} (s0 : 0 ≤ s) (ε1 : ε ≤ 1 / 2)
    (hs : √(∑ e, α e ^ 4) ≤ s ^ 2)
    {u : Link4D Nf → EuclideanSpace ℝ ι} {η : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι}
    (h : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      |stepInner L u η (linkTurn O σ) fun p ↦ σ p.2| ≤
        2 * ε * √(stepSize L u η) * √(((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖σ z‖ ^ 2)) :
    ∑ i, ∑ x, divReal (fun e ↦ u e i) x ^ 2 ≤
      200 * stepSize L u η + 8 * s ^ 2 * √(∑ e, ‖u e‖ ^ 4) := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨F, hF⟩ : ∃ F : Site4D Nf → EuclideanSpace ℝ ι,
      ∀ x i, F x i = divReal (fun e ↦ u e i) x :=
    ⟨fun x ↦ WithLp.toLp 2 fun i ↦ divReal (fun e ↦ u e i) x, fun _ _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ x, ‖F x‖ ^ 2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD' : ∑ i, ∑ x, divReal (fun e ↦ u e i) x ^ 2 = D := by
    rw [hD, sum_sq_coord]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ by rw [hF]
  have h1 : D = ∑ e : Link4D Nf, ⟪u e, F e.1 - F (shiftSite4D e.1 e.2)⟫ :=
    hD.trans (sum_div_eq u hF)
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ e, ⟪u e, linkTurn O F e⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ e : Link4D Nf,
    ⟪u e, O e (F (shiftSite4D e.1 e.2)) - F (shiftSite4D e.1 e.2)⟫ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), F z⟫ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2 := ⟨_, rfl⟩
  have hAB : D = A + B := by
    rw [h1, hA, hB, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← inner_add_right]
    refine congrArg (fun t ↦ ⟪u e, t⟫) ?_
    unfold linkTurn
    abel
  have hA2 : A ≤ (2 * ε + 9) * √(stepSize L u η) * √D := by
    have h2 : ((L : ℝ) ^ 2)⁻¹ * A + ((L : ℝ) ^ 4)⁻¹ * C ≤
        2 * ε * √(stepSize L u η) * √(((L : ℝ) ^ 4)⁻¹ * D) := by
      rw [hA, hC, hD]
      exact (le_abs_self _).trans (h F)
    have h3 : -C ≤ √E * √(81 * D) := by
      have h5 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), -F z⟫ ≤
          √(∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ‖η (y, z)‖ ^ 2) *
            √(81 * ∑ z, ‖-F z‖ ^ 2) := sum_mul_near_le (L := L) η fun z ↦ -F z
      have h6 : ∑ y : Site4D Nc, ∑ z ∈ nearSites L y, ⟪η (y, z), -F z⟫ = -C := by
        rw [hC, ← sum_neg_distrib]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun z _ ↦ inner_neg_right _ _
      have h7 : ∑ z, ‖-F z‖ ^ 2 = D := by
        rw [hD]
        exact sum_congr rfl fun z _ ↦ by rw [norm_neg]
      rwa [h6, h7, ← hE] at h5
    have h8 : ((L : ℝ) ^ 4)⁻¹ * E ≤ stepSize L u η := by
      rw [hE]
      exact frames_le_stepSize u η
    exact div_numbers hL1 h8 h2 h3
  have hB2 : B ≤ 2 * √D * (s * √(√(∑ e, ‖u e‖ ^ 4))) := by
    have h2 : ∀ e : Link4D Nf, ⟪u e, O e (F (shiftSite4D e.1 e.2)) - F (shiftSite4D e.1 e.2)⟫ ≤
        α e * ‖u e‖ * ‖F (shiftSite4D e.1 e.2)‖ := fun e ↦ by
      refine ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hα e _) (norm_nonneg _))).trans (le_of_eq ?_)
      ring
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun e : Link4D Nf ↦ α e * ‖u e‖)
      fun e ↦ ‖F (shiftSite4D e.1 e.2)‖
    have h5 : ∑ e : Link4D Nf, ‖F (shiftSite4D e.1 e.2)‖ ^ 2 = 2 ^ 2 * D := by
      rw [sum_links_shift fun z ↦ ‖F z‖ ^ 2, hD]
      norm_num
    have h6 : ∑ e : Link4D Nf, (α e * ‖u e‖) ^ 2 ≤ s ^ 2 * √(∑ e, ‖u e‖ ^ 4) := by
      have h7 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun e : Link4D Nf ↦ α e ^ 2)
        fun e ↦ ‖u e‖ ^ 2
      have h8 : ∑ e : Link4D Nf, (α e ^ 2) ^ 2 = ∑ e, α e ^ 4 :=
        sum_congr rfl fun e _ ↦ by ring
      have h9 : ∑ e : Link4D Nf, (‖u e‖ ^ 2) ^ 2 = ∑ e, ‖u e‖ ^ 4 :=
        sum_congr rfl fun e _ ↦ by ring
      rw [h8, h9] at h7
      refine le_trans (le_of_eq (sum_congr rfl fun e _ ↦ mul_pow _ _ _)) (h7.trans ?_)
      exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    rw [h5, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num), Real.sqrt_sq zero_le_two] at h3
    rw [hB]
    refine (sum_le_sum fun e _ ↦ h2 e).trans (h3.trans ?_)
    have h10 := Real.sqrt_le_sqrt h6
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq s0] at h10
    have h11 := mul_le_mul_of_nonneg_right h10 (mul_nonneg zero_le_two (Real.sqrt_nonneg D))
    linarith only [h11]
  rw [hD']
  exact divergence_numbers (stepSize_nonneg u η) (Real.sqrt_nonneg _) D0 ε1 (by
    linarith only [hAB, hA2, hB2])

/-- **THE FOURTH POWERS OF THE LINKS** by their squares and all their differences. -/
theorem sqrt_sum_fourth_le (hL : 0 < L) (hN : ∀ μ, (L : ℝ) ≤ Nf μ)
    (u : Link4D Nf → EuclideanSpace ℝ ι) :
    √(∑ e, ‖u e‖ ^ 4) ≤ 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ e, ‖u e‖ ^ 2) +
      72 * ∑ i, allDiff fun e ↦ u e i := by
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : ∑ e, ‖u e‖ ^ 4 = ∑ e, (∑ i, u e i ^ 2) ^ 2 := sum_congr rfl fun e _ ↦ by
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring
  have h2 : ∀ i, √(∑ e, (u e i ^ 2) ^ 2) ≤
      2 * ((∑ e, u e i ^ 2) / (L : ℝ) ^ 2) + 72 * allDiff fun e ↦ u e i := fun i ↦ by
    refine le_trans (le_of_eq (congrArg Real.sqrt (sum_congr rfl fun e _ ↦ ?_)))
      (sqrt_sum_four_links_le hL1 hN fun e ↦ u e i)
    ring
  rw [h1]
  refine (sqrt_sum_sq_sum_le fun i e ↦ u e i ^ 2).trans
    ((sum_le_sum fun i _ ↦ h2 i).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_sq_coord, div_eq_inv_mul]

/-- The curls are a part of the flat form. -/
theorem sum_curl_le_vecForm (hL : 0 < L) (u : Link4D Nf → EuclideanSpace ℝ ι)
    (η : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ∑ i, ∑ p, linPlaqCurl (fun e ↦ u e i) p ^ 2 ≤ vecForm L u η := by
  unfold vecForm
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨-, h2, h3⟩ := stepForm_parts hL (fun e ↦ u e i) fun p ↦ η p i
  unfold stepForm
  linarith only [h2, h3]

/-- **THE FOURTH POWERS AND ALL DIFFERENCES** of a fluctuation that is almost orthogonal to all
    turns are paid by its flat form. -/
theorem fourth_le_vecForm (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {α : Link4D Nf → ℝ}
    (hα : ∀ e v, ‖O e v - v‖ ≤ α e * ‖v‖) {s ε : ℝ} (s0 : 0 ≤ s) (ε0 : 0 ≤ ε)
    (hs : √(∑ e, α e ^ 4) ≤ s ^ 2) (hsε : 18 * s + 3 * ε ≤ 1 / 8)
    {u : Link4D Nf → EuclideanSpace ℝ ι} {η : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι}
    (h : ∀ σ : Site4D Nf → EuclideanSpace ℝ ι,
      |stepInner L u η (linkTurn O σ) fun p ↦ σ p.2| ≤
        2 * ε * √(stepSize L u η) * √(((L : ℝ) ^ 4)⁻¹ * ∑ z, ‖σ z‖ ^ 2)) :
    √(∑ e, ‖u e‖ ^ 4) ≤ 10 ^ 18 * vecForm L u η ∧
      ∑ i, allDiff (fun e ↦ u e i) ≤ 10 ^ 17 * vecForm L u η := by
  have hN : ∀ μ, (L : ℝ) ≤ Nf μ := fun μ ↦ by
    rw [hNf μ]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right L (lt_of_lt_of_le (by norm_num) (h4 μ)))
  have h1 := stepSize_le_vecForm hL hNf h4 hα s0 ε0 hs hsε h
  have h2 := sum_divergence_le hL hα s0 (by linarith only [hsε, s0]) hs h
  have h3 := sqrt_sum_fourth_le hL hN u
  have h5 := sum_curl_le_vecForm hL u η
  have h6 := links_le_stepSize (L := L) u η
  have h7 : ∑ i, allDiff (fun e ↦ u e i) = ∑ i, ∑ p, linPlaqCurl (fun e ↦ u e i) p ^ 2 +
      ∑ i, ∑ x, divReal (fun e ↦ u e i) x ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ allDiff_eq fun e ↦ u e i
  exact fourth_numbers s0 (by linarith only [hsε, ε0]) (Real.sqrt_nonneg _)
    (vecForm_nonneg hL u η) h1 h2 h3 h5 h6 h7

/-- **THE GAUGE OF A FLUCTUATION AT A PAIR NEAR THE UNIT PAIR.** For every fluctuation `w`, `ζ` of
    the links and the frames there is one turn `ρ` of the fine sites such that what is left (`w`
    less the change of the links, `ζ` less `ρ`) is orthogonal to all turns and of no larger size;
    and for EVERY slowly varying weight `m` the size of `m` times what is left, the root of the sum
    of the fourth powers of its links, and all its differences are paid by its flat form. -/
theorem exists_turn_weighted_sizes (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) {O : Link4D Nf → EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hO : ∀ e v, ‖O e v‖ ≤ ‖v‖) {α : Link4D Nf → ℝ} (hα : ∀ e v, ‖O e v - v‖ ≤ α e * ‖v‖)
    {s ε : ℝ} (s0 : 0 ≤ s) (ε0 : 0 ≤ ε) (hs : √(∑ e, α e ^ 4) ≤ s ^ 2)
    (hsε : 18 * s + 3 * ε ≤ 1 / 8) (w : Link4D Nf → EuclideanSpace ℝ ι)
    (ζ : Site4D Nc × Site4D Nf → EuclideanSpace ℝ ι) :
    ∃ ρ : Site4D Nf → EuclideanSpace ℝ ι,
      (∀ σ : Site4D Nf → EuclideanSpace ℝ ι, stepInner L (fun e ↦ w e - linkTurn O ρ e)
        (fun p ↦ ζ p - ρ p.2) (linkTurn O σ) (fun p ↦ σ p.2) = 0) ∧
      stepSize L (fun e ↦ w e - linkTurn O ρ e) (fun p ↦ ζ p - ρ p.2) ≤ stepSize L w ζ ∧
      ∀ m : Site4D Nf → ℝ, SlowWeight L ε m →
        stepSize L (fun e ↦ m e.1 • (w e - linkTurn O ρ e)) (fun p ↦ m p.2 • (ζ p - ρ p.2)) ≤
            4 * 10 ^ 13 * vecForm L (fun e ↦ m e.1 • (w e - linkTurn O ρ e))
              (fun p ↦ m p.2 • (ζ p - ρ p.2)) ∧
          √(∑ e : Link4D Nf, ‖m e.1 • (w e - linkTurn O ρ e)‖ ^ 4) ≤
            10 ^ 18 * vecForm L (fun e ↦ m e.1 • (w e - linkTurn O ρ e))
              (fun p ↦ m p.2 • (ζ p - ρ p.2)) ∧
          ∑ i, allDiff (fun e : Link4D Nf ↦ (m e.1 • (w e - linkTurn O ρ e)) i) ≤
            10 ^ 17 * vecForm L (fun e ↦ m e.1 • (w e - linkTurn O ρ e))
              (fun p ↦ m p.2 • (ζ p - ρ p.2)) := by
  obtain ⟨ρ, hρ⟩ := exists_orthogonal_turn hL O w ζ
  refine ⟨ρ, hρ, stepSize_turned_le hρ, fun m hm ↦ ?_⟩
  have h1 := abs_stepInner_turn_le hL hO hρ ε0 hm
  exact ⟨stepSize_le_vecForm hL hNf h4 hα s0 ε0 hs hsε h1,
    fourth_le_vecForm hL hNf h4 hα s0 ε0 hs hsε h1⟩

end Size

end

end Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D
