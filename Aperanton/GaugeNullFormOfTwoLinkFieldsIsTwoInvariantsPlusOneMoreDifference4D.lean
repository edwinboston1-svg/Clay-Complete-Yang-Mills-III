/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D
import Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D

/-!
# A gauge-null form of two link fields is two invariants plus a part with one more difference

Namespace `Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D`.

## What it binds

A kernel `q` on the links of the cubic torus of the side `M` with `CubicGaugeNullKernel q` (root
1186): it does not see the gradients, it is symmetric, it is unchanged by the translations, and
its moments are unchanged by the permutations of the axes. Its two numbers `refKappa q` and
`refThird q` (root 1187, written `κ` and `r` below). The pairing `curlPair` of the curls of two
link fields, the sum `coarseCurlForm` of the squared curls, the Maxwell current `maxwellCur`,
whose squared norm is the sum of the squared first differences of the curls (root 2600), and the
Landau gauge of a link field (root 2764).

## What it proves

Let the rows of `q`, weighted with the sixth power of one plus the distance, have sums at most
`η`, and let `M ≥ 2`.

1. EVERY PAIR OF LINK FIELDS (`abs_gaugeNullForm_sub_twoInvariants_le`). For all link fields
   `X`, `Y`, with `|F_X|` the square norm of the curls of `X` and `|dF_Y|` that of the first
   differences of the curls of `Y`:
   `|∑ e e', q e e' X e Y e' - ((κ + 4 r) curlPair X Y - 2 r anisoPair X Y)| ≤`
   `2000000 η |F_X| |dF_Y| + 65536 η M⁻⁵ |X| |Y|`.
   `anisoPair` is the second curvature invariant of two fields: over the sites and the
   directions, the product of the two sums of the curls of the planes that hold the direction.
2. NO TERM OF THE FAR LAYERS (`abs_gaugeNullForm_sub_twoInvariants_le_of_sum_zero`). When `X` has
   mean zero in each direction the second term on the right is absent.
3. ONE FIELD (`abs_gaugeNullForm_self_sub_le`), and FIELDS WITH VALUES IN A EUCLIDEAN SPACE with
   the same constants (`abs_gaugeNullForm_sub_twoInvariants_le_inner`,
   `abs_gaugeNullForm_sub_twoInvariants_le_inner_of_sum_zero`).
4. THE TWO NUMBERS ARE SMALL WITH THE KERNEL (`abs_refNumbers_le`): `|κ + 4 r| ≤ 5/2 η` and
   `|2 r| ≤ η`.
5. ON THE WAY: the first moments of every cross kernel vanish up to the far layers
   (`abs_firstMoment_le_far`), and two functions of the sites, one of them of mean zero, pair to
   at most twice the side times a first difference times a square norm (`abs_pairAt_zero_le`).

## The proof

The pairing of a part of `X` with a part of `Y` shifted by `n` is a function of the point `n` of
the integer lattice. Its third differences are at most a first difference of `X` times a second
difference of `Y`, by a summation by parts, so it is its polynomial of the second order at `n = 0`
up to the third power of the number of steps (`abs_sub_zTaylor_le`, `abs_pairAt_sub_zTaylor_le`).
Against the kernel this leaves its total, its first moments and its stiffness tensor. The first two
are far sums; the tensor is the model tensor of the two numbers up to far sums (root 1187); a far
sum is `4096 η M⁻⁶` and pays the powers of the side that a mean or a second difference costs. The
model tensor against the second differences is the two invariants, up to one more difference
(`abs_modelTensor_contraction_le`, `curlPair_eq`, `anisoPair_eq`). Last, neither side changes by a
gradient, and in the Landau gauge the first differences of `X` are its curls and the second
differences of `Y` the first differences of its curls (root 2764).

## From which hypotheses

The fields of `CubicGaugeNullKernel`, the weighted bound of the rows, and `2 ≤ M`.

## The constants at the values the hypotheses force

`η` is a bound of `q` itself, so the statement is linear in `q`. On fields that a chain of `m`
block steps lifts from a coarse field, `|dF_Y|` is of the order `2⁻ᵐ` of the curl, so the part with
one more difference is below any given share of the curl form after a number of steps free of the
depth, of the coupling and of `M`.

## The controls

At a gradient in the place of `X` or of `Y` every term of the difference is zero
(`kernelForm_sub_latticeGrad`, `curlPair_sub_latticeGrad`, `anisoPair_sub_latticeGrad`). On plane
waves the two numbers and the two invariants are those of the symbol at the second order of root
1187. The forged claim leaves the second invariant out.

## The field it works towards

The member `form` of `LevelBounds` (root 2727) at the next level: the quadratic form of a level at
the unit field, less its classical part, is a gauge-null form; it is two marginal numbers and a
part that falls with every block step. Through `su2_chartModulusOfLevelWeights` (root 2727) for
the chart modulus of the weight of every level, the ingredient (iii-a) of root 845.

## The names it supplies

`stepNorm`; `zd`; `zd_comm`; `exists_step`; `abs_sub_zero_le`; `sum_single_mul`; `zTaylor`;
`zTaylor_zero`; `zd_zTaylor`; `abs_sub_zTaylor_le`; `red`; `cc`; `red_cc`; `red_zero`;
`red_add_single`; `sdiff`; `l2`; `pairAt`; `l2_nonneg`; `l2_sq`; `abs_pairAt_le`; `zd_pairAt`;
`pairAt_sdiff_right`; `abs_pairAt_sub_zTaylor_le`; `stepNorm_cc`; `stepNorm_cc_le`; `sum_sdiff`;
`abs_pairAt_zero_le`; `pairAt_self_zero`; `l2_le_of_sum_zero`; `abs_pairAt_zero_le_second`;
`stepNorm_cc_le_dist`; `abs_sum_mul_pairAt_sub_le`; `sum_mul_zTaylor`; `farAbs_le_of_weighted`;
`abs_stiffTensor_le_of_weighted`; `abs_firstMoment_le_far`; `crossKernel_weighted`;
`farTotal_le_of_weighted`; `abs_sum_mul_pairAt_add_le`; `sum_kd_left`; `sum_maxwellTensor_mul`;
`sum_anisoTensor_mul`; `abs_sum2_le`; `abs_sum3_le`; `abs_modelTensor_contraction_le`; `dirPart`;
`anisoPair`; `anisoPair_self`; `linOrientedCurl_eq_sdiff`; `pairAt_zero_eq`;
`curlPair_eq_half_sum`; `sum_linOrientedCurl_mul`; `curlPair_eq`; `anisoPair_eq`; `sdiff_comm`;
`abs_pairAt_second_add_le`; `linOrientedCurl_sub_latticeGrad`; `curlPair_sub_latticeGrad`;
`anisoPair_sub_latticeGrad`; `l2_dirPart_le`; `sdiff_dirPart`; `linkNormSq_nonneg'`;
`l2_sdiff_dirPart_le`; `l2_sdiff_sdiff_dirPart_le`; `kernelForm_eq`; `kernelForm_sub_latticeGrad`;
`side_pow_four_mul_farTotal_le`; `abs_refNumbers_le`; `abs_kernelForm_sub_mass_sub_invariants_le`;
`abs_gaugeNullForm_sub_twoInvariants_le`; `abs_gaugeNullForm_sub_twoInvariants_le_of_sum_zero`;
`abs_gaugeNullForm_self_sub_le`; `anisoPairIn`; `anisoPairIn_self`; `coordField`;
`linOrientedCurl_coordField`; `linPlaqCurl_coordField`; `maxwellCur_coordField`; `sum_coord_mul`;
`coarseCurlForm_nonneg_real`; `sum_coarseCurlForm_coordField`; `sum_linkNormSq_coordField`;
`sum_curlPair_coordField`; `sum_anisoPair_coordField`; `innerForm_sub_eq_sum`;
`abs_gaugeNullForm_sub_twoInvariants_le_inner`;
`abs_gaugeNullForm_sub_twoInvariants_le_inner_of_sum_zero`.
-/

set_option autoImplicit false

namespace Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredCoord centredNorm)
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.MixedStiffnessOfTheCrossKernelIsMinusHalfTheTransverseStiffness4D
open Aperanton.GaugeNullRelationsOfTheStiffnessTensorWithAThirdCoordinate4D
open Aperanton.StiffnessEntriesWithAThirdCoordinateAreOneNumberOnACubicTorus4D
open Aperanton.CurvatureFormIsOneNumberUnderTheSignedAxisPermutations4D (anisoForm)
open Aperanton.StiffnessSymbolAtTheSecondOrderIsTwoInvariantsOnACubicTorus4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
open Aperanton.LandauGaugeOfALinkFieldAndItsGradientsFromItsCurlsAndItsMaxwellCurrent4D

noncomputable section

/-! ## Section 1. A function of the integer lattice with bounded third differences -/

/-- The number of unit steps from the origin to a point of the integer lattice. -/
def stepNorm (n : Fin 4 → ℤ) : ℕ := ∑ ρ, (n ρ).natAbs

/-- The difference of a function of the integer lattice along the axis `ρ`. -/
def zd (ρ : Fin 4) (h : (Fin 4 → ℤ) → ℝ) (n : Fin 4 → ℤ) : ℝ := h (n + Pi.single ρ 1) - h n

theorem zd_comm (ρ σ : Fin 4) (h : (Fin 4 → ℤ) → ℝ) : zd ρ (zd σ h) = zd σ (zd ρ h) := by
  funext n
  unfold zd
  rw [add_right_comm n (Pi.single ρ 1) (Pi.single σ 1)]
  ring

/-- From a point with `k + 1` steps there is a neighbour with `k` steps. -/
theorem exists_step {n : Fin 4 → ℤ} {k : ℕ} (hn : stepNorm n = k + 1) :
    ∃ (ρ : Fin 4) (n' : Fin 4 → ℤ), stepNorm n' = k ∧
      (n = n' + Pi.single ρ 1 ∨ n' = n + Pi.single ρ 1) := by
  have h : ∃ ρ, n ρ ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [stepNorm, hc] at hn
  obtain ⟨ρ, hρ⟩ := h
  have hsplit : ∀ m : Fin 4 → ℤ, stepNorm m =
      (m ρ).natAbs + ∑ σ ∈ Finset.univ.erase ρ, (m σ).natAbs := fun m ↦
    (Finset.add_sum_erase _ _ (Finset.mem_univ ρ)).symm
  have hoff : ∀ c : ℤ, ∑ σ ∈ Finset.univ.erase ρ, ((n + Pi.single ρ c : Fin 4 → ℤ) σ).natAbs =
      ∑ σ ∈ Finset.univ.erase ρ, (n σ).natAbs := fun c ↦
    Finset.sum_congr rfl fun σ hσ ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hσ), add_zero]
  have hon : ∀ c : ℤ, (n + Pi.single ρ c : Fin 4 → ℤ) ρ = n ρ + c := fun c ↦ by
    rw [Pi.add_apply, Pi.single_eq_same]
  have h0 := hsplit n
  rcases lt_or_gt_of_ne hρ with h | h
  · refine ⟨ρ, n + Pi.single ρ 1, ?_, Or.inr rfl⟩
    rw [hsplit, hoff, hon]
    omega
  · refine ⟨ρ, n + Pi.single ρ (-1), ?_, Or.inl ?_⟩
    · rw [hsplit, hoff, hon]
      omega
    · rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]

/-- A function whose differences are at most `K` at every point with at most `k` steps differs
    at a point with `k` steps from its value at the origin by at most `k K`. -/
theorem abs_sub_zero_le {v : (Fin 4 → ℤ) → ℝ} {K : ℝ} :
    ∀ (k : ℕ) (n : Fin 4 → ℤ), stepNorm n = k →
      (∀ m ρ, stepNorm m ≤ k → |zd ρ v m| ≤ K) → |v n - v 0| ≤ k * K
  | 0, n, hn, _ => by
    have h0 : n = 0 := funext fun ρ ↦ by
      have h := (Finset.sum_eq_zero_iff.mp hn) ρ (Finset.mem_univ ρ)
      exact Int.natAbs_eq_zero.mp h
    rw [h0, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | k + 1, n, hn, h => by
    obtain ⟨ρ, n', hn', hc⟩ := exists_step hn
    have ih := abs_sub_zero_le k n' hn' fun m ρ hm ↦ h m ρ (hm.trans (Nat.le_succ k))
    have step : |v n - v n'| ≤ K := by
      rcases hc with hc | hc
      · have h1 := h n' ρ (by omega)
        unfold zd at h1
        rwa [← hc] at h1
      · have h1 := h n ρ hn.le
        unfold zd at h1
        rwa [← hc, abs_sub_comm] at h1
    calc |v n - v 0| = |(v n - v n') + (v n' - v 0)| := by rw [sub_add_sub_cancel]
      _ ≤ |v n - v n'| + |v n' - v 0| := abs_add_le _ _
      _ ≤ K + k * K := add_le_add step ih
      _ = ((k + 1 : ℕ) : ℝ) * K := by push_cast; ring

/-- The sum of a function against the coordinates of a unit step. -/
theorem sum_single_mul (σ : Fin 4) (g : Fin 4 → ℝ) :
    ∑ ρ, (((Pi.single σ 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) * g ρ = g σ := by
  rw [Finset.sum_eq_single σ]
  · rw [Pi.single_eq_same, Int.cast_one, one_mul]
  · intro ρ _ hρ
    rw [Pi.single_eq_of_ne hρ, Int.cast_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ σ) h

/-- The polynomial of the second order at the origin of a function of the integer lattice. -/
def zTaylor (h : (Fin 4 → ℤ) → ℝ) (n : Fin 4 → ℤ) : ℝ :=
  h 0 + ∑ ρ, (n ρ : ℝ) * (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) +
    1 / 2 * ∑ ρ, (n ρ : ℝ) * ∑ σ, (n σ : ℝ) * zd ρ (zd σ h) 0

theorem zTaylor_zero (h : (Fin 4 → ℤ) → ℝ) : zTaylor h 0 = h 0 := by
  unfold zTaylor
  simp

/-- The difference of the polynomial of the second order. -/
theorem zd_zTaylor (h : (Fin 4 → ℤ) → ℝ) (σ : Fin 4) (n : Fin 4 → ℤ) :
    zd σ (zTaylor h) n = zd σ h 0 + ∑ ρ, (n ρ : ℝ) * zd ρ (zd σ h) 0 := by
  have hcast : ∀ ρ, (((n + Pi.single σ 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) =
      (n ρ : ℝ) + (((Pi.single σ 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) := fun ρ ↦ by
    rw [Pi.add_apply, Int.cast_add]
  have h1 : ∑ ρ, (((n + Pi.single σ 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) *
        (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) =
      ∑ ρ, (n ρ : ℝ) * (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) +
        (zd σ h 0 - 1 / 2 * zd σ (zd σ h) 0) := by
    rw [← sum_single_mul σ fun ρ ↦ zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hcast, add_mul]
  have h2 : ∀ ρ, ∑ τ, (((n + Pi.single σ 1 : Fin 4 → ℤ) τ : ℤ) : ℝ) * zd ρ (zd τ h) 0 =
      ∑ τ, (n τ : ℝ) * zd ρ (zd τ h) 0 + zd ρ (zd σ h) 0 := fun ρ ↦ by
    rw [← sum_single_mul σ fun τ ↦ zd ρ (zd τ h) 0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [hcast, add_mul]
  have h3 : ∑ ρ, (((n + Pi.single σ 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) *
        ∑ τ, (((n + Pi.single σ 1 : Fin 4 → ℤ) τ : ℤ) : ℝ) * zd ρ (zd τ h) 0 =
      ∑ ρ, (n ρ : ℝ) * ∑ τ, (n τ : ℝ) * zd ρ (zd τ h) 0 +
        ∑ ρ, (n ρ : ℝ) * zd ρ (zd σ h) 0 +
        (∑ τ, (n τ : ℝ) * zd σ (zd τ h) 0 + zd σ (zd σ h) 0) := by
    rw [← sum_single_mul σ fun ρ ↦ ∑ τ, (n τ : ℝ) * zd ρ (zd τ h) 0 + zd ρ (zd σ h) 0,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [h2, hcast]; ring
  have h4 : ∑ τ, (n τ : ℝ) * zd σ (zd τ h) 0 = ∑ ρ, (n ρ : ℝ) * zd ρ (zd σ h) 0 :=
    Finset.sum_congr rfl fun τ _ ↦ by rw [zd_comm σ τ h]
  unfold zTaylor
  change (h 0 + _ + _) - (h 0 + _ + _) = _
  rw [h1, h3, h4]
  ring

/-- **THE POLYNOMIAL OF THE SECOND ORDER.** A function of the integer lattice whose third
    differences are at most `B` differs from its polynomial of the second order at the origin
    by at most `B` times the third power of the number of steps. -/
theorem abs_sub_zTaylor_le {h : (Fin 4 → ℤ) → ℝ} {B : ℝ}
    (hB : ∀ l ρ σ m, |zd l (zd ρ (zd σ h)) m| ≤ B) (n : Fin 4 → ℤ) :
    |h n - zTaylor h n| ≤ (stepNorm n : ℝ) ^ 3 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0 0)
  have s1 : ∀ ρ σ m, |zd ρ (zd σ h) m - zd ρ (zd σ h) 0| ≤ stepNorm m * B := fun ρ σ m ↦
    abs_sub_zero_le (stepNorm m) m rfl fun m' l _ ↦ hB l ρ σ m'
  have s2 : ∀ σ m, |zd σ h m - zd σ (zTaylor h) m| ≤ (stepNorm m : ℝ) ^ 2 * B := by
    intro σ m
    have hv : ∀ m', zd σ h m' - zd σ (zTaylor h) m' =
        (fun x ↦ zd σ h x - ∑ ρ, (x ρ : ℝ) * zd ρ (zd σ h) 0) m' - zd σ h 0 := fun m' ↦ by
      rw [zd_zTaylor]
      ring
    have hz : (fun x : Fin 4 → ℤ ↦ zd σ h x - ∑ ρ, (x ρ : ℝ) * zd ρ (zd σ h) 0) 0 =
        zd σ h 0 := by simp
    rw [hv, ← hz]
    have h1 := abs_sub_zero_le (K := stepNorm m * B)
      (v := fun x ↦ zd σ h x - ∑ ρ, (x ρ : ℝ) * zd ρ (zd σ h) 0) (stepNorm m) m rfl ?_
    · refine h1.trans_eq ?_
      ring
    · intro m' l hm'
      have e : zd l (fun x ↦ zd σ h x - ∑ ρ, (x ρ : ℝ) * zd ρ (zd σ h) 0) m' =
          zd l (zd σ h) m' - zd l (zd σ h) 0 := by
        have e1 : ∑ ρ, (((m' + Pi.single l 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) * zd ρ (zd σ h) 0 =
            ∑ ρ, (m' ρ : ℝ) * zd ρ (zd σ h) 0 + zd l (zd σ h) 0 := by
          rw [← sum_single_mul l fun ρ ↦ zd ρ (zd σ h) 0, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ρ _ ↦ by rw [Pi.add_apply, Int.cast_add, add_mul]
        change (zd σ h (m' + Pi.single l 1) -
          ∑ ρ, (((m' + Pi.single l 1 : Fin 4 → ℤ) ρ : ℤ) : ℝ) * zd ρ (zd σ h) 0) -
          (zd σ h m' - ∑ ρ, (m' ρ : ℝ) * zd ρ (zd σ h) 0) = _
        rw [e1]
        change _ = (zd σ h (m' + Pi.single l 1) - zd σ h m') - _
        ring
      rw [e]
      exact (s1 l σ m').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm') hB0)
  have h2 := abs_sub_zero_le (K := (stepNorm n : ℝ) ^ 2 * B)
    (v := fun x ↦ h x - zTaylor h x) (stepNorm n) n rfl ?_
  · have h3 : h 0 - zTaylor h 0 = 0 := by rw [zTaylor_zero, sub_self]
    rw [h3, sub_zero] at h2
    refine h2.trans_eq ?_
    ring
  · intro m ρ hm
    have e : zd ρ (fun x ↦ h x - zTaylor h x) m = zd ρ h m - zd ρ (zTaylor h) m := by
      unfold zd
      ring
    rw [e]
    refine (s2 ρ m).trans (mul_le_mul_of_nonneg_right ?_ hB0)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 2

/-! ## Section 2. The pairing of a function of the sites with a shifted one -/

section Pairing

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- The site of the torus under a point of the integer lattice. -/
def red (n : Fin 4 → ℤ) : Site4D N := fun μ ↦ ((n μ : ℤ) : ZMod (N μ))

omit [∀ μ, NeZero (N μ)] in
/-- The centred representative of a site. -/
def cc (z : Site4D N) : Fin 4 → ℤ := fun μ ↦ (z μ).valMinAbs

omit [∀ μ, NeZero (N μ)] in
theorem red_cc (z : Site4D N) : red (cc z) = z :=
  funext fun μ ↦ ZMod.coe_valMinAbs (z μ)

omit [∀ μ, NeZero (N μ)] in
theorem red_zero : red (N := N) 0 = 0 := funext fun _ ↦ Int.cast_zero

omit [∀ μ, NeZero (N μ)] in
theorem red_add_single (n : Fin 4 → ℤ) (ρ : Fin 4) :
    red (N := N) (n + Pi.single ρ 1) = red n + unitSite ρ := by
  funext μ
  change (((n + Pi.single ρ 1 : Fin 4 → ℤ) μ : ℤ) : ZMod (N μ)) =
    ((n μ : ℤ) : ZMod (N μ)) + unitSite ρ μ
  rw [Pi.add_apply, Int.cast_add]
  congr 1
  unfold unitSite
  by_cases h : μ = ρ
  · rw [h, Pi.single_eq_same, ite_eq_left rfl, Int.cast_one]
  · rw [Pi.single_eq_of_ne h, ite_eq_right h, Int.cast_zero]

omit [∀ μ, NeZero (N μ)] in
/-- The difference of a function of the sites along the axis `ρ`. -/
def sdiff (ρ : Fin 4) (f : Site4D N → ℝ) : Site4D N → ℝ := fun x ↦ f (x + unitSite ρ) - f x

/-- The square norm of a function of the sites. -/
def l2 (f : Site4D N → ℝ) : ℝ := √(∑ x, f x ^ 2)

/-- The pairing of `f` with `g` shifted by a point of the integer lattice. -/
def pairAt (f g : Site4D N → ℝ) (n : Fin 4 → ℤ) : ℝ := ∑ x, f x * g (x + red n)

theorem l2_nonneg (f : Site4D N → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _

theorem l2_sq (f : Site4D N → ℝ) : l2 f ^ 2 = ∑ x, f x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem abs_pairAt_le (f g : Site4D N → ℝ) (n : Fin 4 → ℤ) :
    |pairAt f g n| ≤ l2 f * l2 g := by
  have h1 : ∑ x, g (x + red n) ^ 2 = ∑ x, g x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (red n : Site4D N)) fun x ↦ g x ^ 2
  have h2 : pairAt f g n ^ 2 ≤ (l2 f * l2 g) ^ 2 := by
    rw [mul_pow, l2_sq, l2_sq, ← h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact abs_le_of_sq_le_sq h2 (mul_nonneg (l2_nonneg f) (l2_nonneg g))

theorem zd_pairAt (ρ : Fin 4) (f g : Site4D N → ℝ) :
    zd ρ (pairAt f g) = pairAt f (sdiff ρ g) := by
  funext n
  unfold zd pairAt sdiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [red_add_single, ← add_assoc, mul_sub]

/-- A difference of the second function is a difference of the first one, one step on. -/
theorem pairAt_sdiff_right (ρ : Fin 4) (f g : Site4D N → ℝ) (n : Fin 4 → ℤ) :
    pairAt f (sdiff ρ g) n = -pairAt (sdiff ρ f) g (n + Pi.single ρ 1) := by
  unfold pairAt sdiff
  have h1 : ∑ x, f (x + unitSite ρ) * g (x + red (n + Pi.single ρ 1)) =
      ∑ x, f x * g (x + red n) := by
    rw [← Equiv.sum_comp (Equiv.addRight (unitSite ρ : Site4D N)) fun x ↦ f x * g (x + red n)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [red_add_single]
    change _ = f (x + unitSite ρ) * g (x + unitSite ρ + red n)
    rw [add_assoc x, add_comm (unitSite ρ)]
  have h2 : ∑ x, f x * g (x + red (n + Pi.single ρ 1)) =
      ∑ x, f x * g (x + red n + unitSite ρ) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [red_add_single, ← add_assoc]
  have h3 : ∑ x, (f (x + unitSite ρ) - f x) * g (x + red (n + Pi.single ρ 1)) =
      ∑ x, f (x + unitSite ρ) * g (x + red (n + Pi.single ρ 1)) -
        ∑ x, f x * g (x + red (n + Pi.single ρ 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ sub_mul _ _ _
  rw [h3, h1, h2, neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ mul_sub _ _ _

/-- **THE PAIRING AT A SHIFT AGAINST ITS POLYNOMIAL OF THE SECOND ORDER.** With the first
    differences of `f` at most `A` and the second differences of `g` at most `A'` in square
    norm, the pairing of `f` with `g` shifted by `n` differs from its polynomial of the second
    order in `n` by at most the third power of the number of steps times `A A'`. -/
theorem abs_pairAt_sub_zTaylor_le {f g : Site4D N → ℝ} {A A' : ℝ}
    (hf : ∀ ρ, l2 (sdiff ρ f) ≤ A) (hg : ∀ ρ σ, l2 (sdiff ρ (sdiff σ g)) ≤ A')
    (n : Fin 4 → ℤ) :
    |pairAt f g n - zTaylor (pairAt f g) n| ≤ (stepNorm n : ℝ) ^ 3 * (A * A') := by
  refine abs_sub_zTaylor_le (fun l ρ σ m ↦ ?_) n
  rw [zd_pairAt, zd_pairAt, zd_pairAt, pairAt_sdiff_right, abs_neg]
  exact (abs_pairAt_le _ _ _).trans
    (mul_le_mul (hf l) (hg ρ σ) (l2_nonneg _) ((l2_nonneg _).trans (hf l)))

end Pairing

/-! ## Section 3. Functions of mean zero on a cubic torus -/

/-- The number of steps of the centred representative of a site is its centred norm. -/
theorem stepNorm_cc {N : Fin 4 → ℕ} (z : Site4D N) :
    (stepNorm (cc z) : ℝ) = centredNorm z := by
  unfold stepNorm centredNorm cc centredCoord
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [Nat.cast_natAbs, Int.cast_abs]

section Cube

variable {M : ℕ} [NeZero M]

theorem stepNorm_cc_le (z : Site4D (cube4 M)) : (stepNorm (cc z) : ℝ) ≤ 2 * M := by
  rw [stepNorm_cc]
  unfold centredNorm
  have h : ∀ α : Fin 4, |centredCoord (z α)| ≤ (M : ℝ) / 2 := fun α ↦
    abs_centredCoord_le_half (z α)
  refine (Finset.sum_le_sum fun α _ ↦ h α).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_sdiff (ρ : Fin 4) (f : Site4D (cube4 M) → ℝ) : ∑ x, sdiff ρ f x = 0 := by
  unfold sdiff
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (unitSite ρ : Site4D (cube4 M))) f)

/-- **THE PAIRING OF TWO FUNCTIONS, ONE OF THEM OF MEAN ZERO,** is at most twice the side times
    the square norm of the first differences of the first times the square norm of the
    second. -/
theorem abs_pairAt_zero_le {f g : Site4D (cube4 M) → ℝ} (h0 : (∑ x, f x) * ∑ x, g x = 0) {A : ℝ}
    (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A) : |pairAt f g 0| ≤ 2 * M * (A * l2 g) := by
  have hK : 0 ≤ A * l2 g := mul_nonneg ((l2_nonneg _).trans (hA 0)) (l2_nonneg g)
  have h1 : ∀ z : Site4D (cube4 M),
      |pairAt f g (cc z) - pairAt f g 0| ≤ 2 * M * (A * l2 g) := fun z ↦ by
    have h := abs_sub_zero_le (K := A * l2 g) (v := pairAt f g) (stepNorm (cc z)) (cc z) rfl
      fun m ρ _ ↦ by
        rw [zd_pairAt, pairAt_sdiff_right, abs_neg]
        exact (abs_pairAt_le _ _ _).trans (mul_le_mul_of_nonneg_right (hA ρ) (l2_nonneg g))
    exact h.trans (mul_le_mul_of_nonneg_right (stepNorm_cc_le z) hK)
  have h2 : ∑ z : Site4D (cube4 M), pairAt f g (cc z) = 0 := by
    unfold pairAt
    rw [Finset.sum_comm]
    have h3 : ∀ x, ∑ z : Site4D (cube4 M), f x * g (x + red (cc z)) = f x * ∑ w, g w := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      simp only [red_cc]
      exact Equiv.sum_comp (Equiv.addLeft x) g
    rw [Finset.sum_congr rfl fun x _ ↦ h3 x, ← Finset.sum_mul, h0]
  have hcard : (0 : ℝ) < (Fintype.card (Site4D (cube4 M)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h3 : (Fintype.card (Site4D (cube4 M)) : ℝ) * pairAt f g 0 =
      -∑ z : Site4D (cube4 M), (pairAt f g (cc z) - pairAt f g 0) := by
    rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h4 : (Fintype.card (Site4D (cube4 M)) : ℝ) * |pairAt f g 0| ≤
      (Fintype.card (Site4D (cube4 M)) : ℝ) * (2 * M * (A * l2 g)) := by
    rw [← abs_of_pos hcard, ← abs_mul, h3, abs_neg, abs_of_pos hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ ↦ h1 z).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left h4 hcard

theorem pairAt_self_zero (f : Site4D (cube4 M) → ℝ) : pairAt f f 0 = l2 f ^ 2 := by
  rw [l2_sq]
  unfold pairAt
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [red_zero, add_zero, sq]

/-- A function of mean zero has a square norm at most twice the side times that of its first
    differences. -/
theorem l2_le_of_sum_zero {f : Site4D (cube4 M) → ℝ} (h0 : ∑ x, f x = 0) {A : ℝ}
    (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A) : l2 f ≤ 2 * M * A := by
  have h := (le_abs_self _).trans
    (abs_pairAt_zero_le (g := f) (by rw [h0, zero_mul]) hA)
  rw [pairAt_self_zero, sq] at h
  rcases (l2_nonneg f).eq_or_lt with h1 | h1
  · rw [← h1]
    exact mul_nonneg (by positivity) ((l2_nonneg _).trans (hA 0))
  · exact le_of_mul_le_mul_right (h.trans_eq (by ring)) h1

/-- The pairing of a function of mean zero with another one, from the first differences of the
    first and the second differences of the second. -/
theorem abs_pairAt_zero_le_second {f g : Site4D (cube4 M) → ℝ} (h0 : ∑ x, f x = 0)
    {A A' : ℝ} (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A)
    (hA' : ∀ ρ σ, l2 (sdiff ρ (sdiff σ g)) ≤ A') :
    |pairAt f g 0| ≤ 8 * (M : ℝ) ^ 3 * (A * A') := by
  have hcard : (0 : ℝ) < (Fintype.card (Site4D (cube4 M)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (∑ x, g x) / (Fintype.card (Site4D (cube4 M)) : ℝ) :=
    ⟨_, rfl⟩
  have hg0 : ∑ x : Site4D (cube4 M), (g x - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
      mul_div_cancel₀ _ hcard.ne', sub_self]
  have hd : ∀ ρ, sdiff ρ (fun x ↦ g x - c) = sdiff ρ g := fun ρ ↦ by
    funext x
    unfold sdiff
    ring
  have h1 : ∀ σ, l2 (sdiff σ g) ≤ 2 * M * A' := fun σ ↦
    l2_le_of_sum_zero (sum_sdiff σ g) fun ρ ↦ hA' ρ σ
  have h2 : l2 (fun x ↦ g x - c) ≤ 2 * M * (2 * M * A') :=
    l2_le_of_sum_zero hg0 fun ρ ↦ by rw [hd]; exact h1 ρ
  have h3 : pairAt f g 0 = pairAt f (fun x ↦ g x - c) 0 := by
    unfold pairAt
    have e : ∑ x : Site4D (cube4 M), f x * (g (x + red 0) - c) =
        ∑ x, f x * g (x + red 0) - (∑ x, f x) * c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ mul_sub _ _ _
    rw [e, h0, zero_mul, sub_zero]
  have hA0 : 0 ≤ A := (l2_nonneg _).trans (hA 0)
  rw [h3]
  refine (abs_pairAt_zero_le (by rw [h0, zero_mul]) hA).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA0) (by positivity)).trans_eq
    ?_
  ring

end Cube

/-! ## Section 4. The moments of a kernel with a weighted sum -/

section Moments

variable {M : ℕ} [NeZero M]

/-- The number of steps to the centred representative is at most four times the distance. -/
theorem stepNorm_cc_le_dist (z : Site4D (cube4 M)) :
    (stepNorm (cc z) : ℝ) ≤ 4 * (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := by
  rw [stepNorm_cc]
  exact centredNorm_le_four_mul_siteInfDist z

/-- **THE KERNEL AGAINST THE PAIRINGS IS THE KERNEL AGAINST THEIR POLYNOMIALS OF THE SECOND
    ORDER**, up to `64 η A A'`. -/
theorem abs_sum_mul_pairAt_sub_le {k : Site4D (cube4 M) → ℝ} {η : ℝ}
    (hk : ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z| ≤ η)
    {f g : Site4D (cube4 M) → ℝ} {A A' : ℝ} (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A)
    (hA' : ∀ ρ σ, l2 (sdiff ρ (sdiff σ g)) ≤ A') :
    |∑ z, k z * pairAt f g (cc z) - ∑ z, k z * zTaylor (pairAt f g) (cc z)| ≤
      64 * η * (A * A') := by
  have h0 : 0 ≤ A * A' :=
    mul_nonneg ((l2_nonneg _).trans (hA 0)) ((l2_nonneg _).trans (hA' 0 0))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ z ∈ (Finset.univ : Finset (Site4D (cube4 M))),
      |k z * pairAt f g (cc z) - k z * zTaylor (pairAt f g) (cc z)| ≤
        ((1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z|) * (64 * (A * A')) := by
    intro z _
    have hd : (0 : ℝ) ≤ (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := Nat.cast_nonneg _
    obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := ⟨_, rfl⟩
    have h2 : (stepNorm (cc z) : ℝ) ^ 3 ≤ 64 * (1 + d) ^ 6 := by
      have h3 : (stepNorm (cc z) : ℝ) ^ 3 ≤ (4 * d) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hdd ▸ stepNorm_cc_le_dist z) 3
      have hd0 : 0 ≤ d := hdd ▸ hd
      have h4 : d ^ 3 ≤ (1 + d) ^ 3 := pow_le_pow_left₀ hd0 (by linarith) 3
      have h5 : (1 + d) ^ 3 ≤ (1 + d) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (stepNorm (cc z) : ℝ) ^ 3 ≤ (4 * d) ^ 3 := h3
        _ = 64 * d ^ 3 := by ring
        _ ≤ 64 * (1 + d) ^ 6 := by linarith
    rw [← hdd, ← mul_sub, abs_mul]
    calc |k z| * |pairAt f g (cc z) - zTaylor (pairAt f g) (cc z)|
        ≤ |k z| * ((stepNorm (cc z) : ℝ) ^ 3 * (A * A')) :=
          mul_le_mul_of_nonneg_left (abs_pairAt_sub_zTaylor_le hA hA' _) (abs_nonneg _)
      _ ≤ |k z| * (64 * (1 + d) ^ 6 * (A * A')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h0) (abs_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  ring

/-- The kernel against a polynomial of the second order is its total, its first moments and its
    stiffness tensor against the coefficients. -/
theorem sum_mul_zTaylor (k : Site4D (cube4 M) → ℝ) (h : (Fin 4 → ℤ) → ℝ) :
    ∑ z, k z * zTaylor h (cc z) = (∑ z, k z) * h 0 +
      ∑ ρ, (∑ z, k z * centredCoord (z ρ)) * (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) -
        ∑ ρ, ∑ σ, stiffTensor k ρ σ * zd ρ (zd σ h) 0 := by
  have h1 : ∑ ρ, (∑ z, k z * centredCoord (z ρ)) * (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) =
      ∑ z, k z * ∑ ρ, centredCoord (z ρ) * (zd ρ h 0 - 1 / 2 * zd ρ (zd ρ h) 0) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun ρ _ ↦ mul_assoc _ _ _
  have h2 : ∑ ρ, ∑ σ, stiffTensor k ρ σ * zd ρ (zd σ h) 0 =
      -∑ z, k z * (1 / 2 * ∑ ρ, centredCoord (z ρ) *
        ∑ σ, centredCoord (z σ) * zd ρ (zd σ h) 0) := by
    unfold stiffTensor
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    have e1 : ∀ ρ : Fin 4, ∑ σ, ∑ z, -(1 / 2) * (k z * centredCoord (z ρ) *
          centredCoord (z σ)) * zd ρ (zd σ h) 0 =
        ∑ z, ∑ σ, -(1 / 2) * (k z * centredCoord (z ρ) * centredCoord (z σ)) *
          zd ρ (zd σ h) 0 := fun ρ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun ρ _ ↦ e1 ρ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [h1, h2, sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  unfold zTaylor cc
  change k z * (h 0 + ∑ ρ, centredCoord (z ρ) * _ + 1 / 2 * ∑ ρ, centredCoord (z ρ) *
    ∑ σ, centredCoord (z σ) * _) = _
  ring

/-- The far absolute sums of a kernel with a weighted sum at most `η` are at most
    `64 η / M ^ 6`. -/
theorem farAbs_le_of_weighted {k : Site4D (cube4 M) → ℝ} {η : ℝ}
    (hk : ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z| ≤ η) (δ : Fin 4) :
    farAbs k δ ≤ 64 * η / (M : ℝ) ^ 6 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [le_div_iff₀ (pow_pos hM 6)]
  unfold farAbs
  rw [Finset.sum_mul]
  calc ∑ z : Site4D (cube4 M),
        (if (cube4 M δ : ℝ) / 2 - 1 ≤ |centredCoord (z δ)| then |k z| else 0) * (M : ℝ) ^ 6
      ≤ ∑ z, 64 * ((1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z|) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with hz
        · have h1 : (M : ℝ) / 2 ≤ 1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := by
            have h2 := hz.trans (abs_centredCoord_le_siteInfDist z δ)
            change (M : ℝ) / 2 - 1 ≤ _ at h2
            linarith
          have h2 := pow_le_pow_left₀ (by positivity) h1 6
          have h3 : (M : ℝ) ^ 6 = 64 * ((M : ℝ) / 2) ^ 6 := by ring
          rw [h3]
          have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (k z))
          linarith
        · rw [zero_mul]
          positivity
    _ = 64 * ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z| := by
        rw [Finset.mul_sum]
    _ ≤ 64 * η := mul_le_mul_of_nonneg_left hk (by norm_num)

/-- The entries of the stiffness tensor of a kernel with a weighted sum at most `η` are at most
    `η / 2`. -/
theorem abs_stiffTensor_le_of_weighted {k : Site4D (cube4 M) → ℝ} {η : ℝ}
    (hk : ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z| ≤ η)
    (ρ σ : Fin 4) : |stiffTensor k ρ σ| ≤ η / 2 := by
  unfold stiffTensor
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∑ z : Site4D (cube4 M), k z * centredCoord (z ρ) * centredCoord (z σ)| ≤ η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun z _ ↦ ?_) hk)
    have hd : (0 : ℝ) ≤ (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := Nat.cast_nonneg _
    have a := abs_centredCoord_le_siteInfDist z ρ
    have b := abs_centredCoord_le_siteInfDist z σ
    obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = (siteInfDist (0 : Site4D (cube4 M)) z : ℝ) := ⟨_, rfl⟩
    rw [← hdd] at a b hd ⊢
    rw [abs_mul, abs_mul, mul_assoc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |centredCoord (z ρ)| * |centredCoord (z σ)| ≤ d * d :=
          mul_le_mul a b (abs_nonneg _) hd
      _ ≤ (1 + d) ^ 2 := by nlinarith
      _ ≤ (1 + d) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end Moments

/-! ## Section 5. The first moments of a gauge-null kernel on a cubic torus -/

section First

variable {M : ℕ} [NeZero M]

/-- **THE FIRST MOMENTS VANISH UP TO THE FAR LAYERS.** For a gauge-null kernel on a cubic torus
    of the side `M ≥ 2` every first moment of every cross kernel is at most `2 M²` times the
    total far sum. -/
theorem abs_firstMoment_le_far {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ}
    (hq : CubicGaugeNullKernel q) (hM : 2 ≤ M) (a b c : Fin 4) :
    |∑ z : Site4D (cube4 M), crossKernel q a b z * centredCoord (z c)| ≤
      2 * (M : ℝ) ^ 2 * farTotal q := by
  have hF := farTotal_nonneg q
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hhalf : ∀ (z : Site4D (cube4 M)) (α : Fin 4), |centredCoord (z α)| ≤ (M : ℝ) / 2 :=
    fun z α ↦ abs_centredCoord_le_half (z α)
  have hwrap : ∀ (z : Site4D (cube4 M)) (α : Fin 4), |wrapDef (z α)| ≤ (M : ℝ) + 1 :=
    fun z α ↦ abs_wrapDef_le (z α)
  have hanti : ∀ (z : Site4D (cube4 M)) (α : Fin 4), |antiDef (z α)| ≤ (M : ℝ) :=
    fun z α ↦ abs_antiDef_le (z α)
  -- the transposition
  have ht : ∀ a b c : Fin 4,
      |∑ z : Site4D (cube4 M), crossKernel q a b z * centredCoord (z c) +
        ∑ z : Site4D (cube4 M), crossKernel q b a z * centredCoord (z c)| ≤
        (M : ℝ) * farTotal q := by
    intro a b c
    rw [firstMoment_transpose_eq q hq.symm hq.translation a b c, sub_add_cancel]
    refine (abs_sum_mul_farWeight_le (crossKernel q b a) c (fun z ↦ antiDef (z c))
      (fun z ↦ hanti z c) fun z hz ↦ antiDef_eq_zero_of_not_far (z c) hz).trans ?_
    exact mul_le_mul_of_nonneg_left (farAbs_le_farTotal q b a c) (Nat.cast_nonneg M)
  -- the relation of two directions
  have hp : ∀ a {b c : Fin 4}, b ≠ c →
      |∑ z : Site4D (cube4 M), crossKernel q a b z * centredCoord (z c) +
        ∑ z : Site4D (cube4 M), crossKernel q a c z * centredCoord (z b)| ≤
        ((M : ℝ) + 1) * M * farTotal q := by
    intro a b c hbc
    rw [firstMoment_pair_row_eq q hq.gaugeNull a hbc, abs_neg]
    have hW : (0 : ℝ) ≤ ((M : ℝ) + 1) * ((M : ℝ) / 2) := by positivity
    have h1 := (abs_sum_mul_farWeight_le (crossKernel q a b) b
      (fun z ↦ wrapDef (z b) * centredCoord (z c)) (W := ((M : ℝ) + 1) * ((M : ℝ) / 2))
      (fun z ↦ by
        rw [abs_mul]
        exact mul_le_mul (hwrap z b) (hhalf z c) (abs_nonneg _) (by positivity))
      fun z hz ↦ by
        have h : wrapDef (z b) = 0 := wrapDef_eq_zero_of_not_far (n := cube4 M b) hM (z b) hz
        rw [h, zero_mul]).trans
      (mul_le_mul_of_nonneg_left (farAbs_le_farTotal q a b b) hW)
    have h2 := (abs_sum_mul_farWeight_le (crossKernel q a c) c
      (fun z ↦ centredCoord (z b) * wrapDef (z c)) (W := ((M : ℝ) + 1) * ((M : ℝ) / 2))
      (fun z ↦ by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hwrap z c) (hhalf z b) (abs_nonneg _) (by positivity))
      fun z hz ↦ by
        have h : wrapDef (z c) = 0 := wrapDef_eq_zero_of_not_far (n := cube4 M c) hM (z c) hz
        rw [h, mul_zero]).trans
      (mul_le_mul_of_nonneg_left (farAbs_le_farTotal q a c c) hW)
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  -- a row equal to its direction
  have hd : ∀ a c : Fin 4,
      |∑ z : Site4D (cube4 M), crossKernel q a a z * centredCoord (z c)| ≤
        (M : ℝ) / 2 * farTotal q := by
    intro a c
    have h := ht a a c
    rw [← two_mul, abs_mul, abs_two] at h
    linarith
  have key : ∀ x : ℝ, x ≤ 2 * (M : ℝ) ^ 2 → x * farTotal q ≤ 2 * (M : ℝ) ^ 2 * farTotal q :=
    fun x hx ↦ mul_le_mul_of_nonneg_right hx hF
  by_cases hbc : b = c
  · subst hbc
    exact (abs_ownFirstMoment_le_far hq a b).trans (key _ (by nlinarith))
  by_cases hab : a = b
  · subst hab
    exact (hd a c).trans (key _ (by nlinarith))
  by_cases hac : a = c
  · subst hac
    have h1 := hp a hbc
    have h2 := hd a b
    have h3 : |∑ z : Site4D (cube4 M), crossKernel q a b z * centredCoord (z a)| ≤
        ((M : ℝ) + 1) * M * farTotal q + (M : ℝ) / 2 * farTotal q := by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine h3.trans ?_
    rw [← add_mul]
    exact key _ (by nlinarith)
  · have h1 := ht a b c
    have h2 := hq.perm1 (Equiv.swap a b) a b c
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)] at h2
    rw [h2, ← two_mul, abs_mul, abs_two] at h1
    have h3 : |∑ z : Site4D (cube4 M), crossKernel q a b z * centredCoord (z c)| ≤
        (M : ℝ) / 2 * farTotal q := by linarith
    exact h3.trans (key _ (by nlinarith))

/-- The weighted sum of the cross kernels of a kernel whose rows have weighted sums at most
    `η`. -/
theorem crossKernel_weighted {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ}
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η) (μ' μ : Fin 4) :
    ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |crossKernel q μ' μ z| ≤
      η := by
  refine le_trans ?_ (hη ((0 : Site4D (cube4 M)), μ'))
  rw [sum_link_eq_sum_dir_sum_site]
  exact Finset.single_le_sum (f := fun ν : Fin 4 ↦ ∑ z : Site4D (cube4 M),
      (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |q (0, μ') (z, ν)|)
    (fun ν _ ↦ Finset.sum_nonneg fun z _ ↦ by positivity) (Finset.mem_univ μ)

/-- The total far sum of a kernel whose rows have weighted sums at most `η` is at most
    `4096 η / M ^ 6`. -/
theorem farTotal_le_of_weighted {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ}
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η) :
    farTotal q ≤ 4096 * η / (M : ℝ) ^ 6 := by
  unfold farTotal
  refine (Finset.sum_le_sum fun μ' _ ↦ Finset.sum_le_sum fun ν _ ↦
    Finset.sum_le_sum fun δ _ ↦ farAbs_le_of_weighted (crossKernel_weighted hη μ' ν)
      δ).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end First

/-! ## Section 6. The kernel against the pairings is a tensor against their second differences -/

section Pair

variable {M : ℕ} [NeZero M]

/-- **ONE CROSS KERNEL AGAINST THE PAIRINGS OF TWO FUNCTIONS.** With the first moments of `k` at
    most `m₁` and its stiffness tensor within `m₂` of `K`, the sum of `k` against the pairings
    of `f` with the shifts of `g` is its total times the pairing at no shift, less `K` against
    the pairings of `f` with the second differences of `g`, up to a multiple of `A A'`. -/
theorem abs_sum_mul_pairAt_add_le {k : Site4D (cube4 M) → ℝ} {η m₁ m₂ : ℝ}
    {K : Fin 4 → Fin 4 → ℝ}
    (hk : ∑ z, (1 + (siteInfDist (0 : Site4D (cube4 M)) z : ℝ)) ^ 6 * |k z| ≤ η)
    (h1 : ∀ ρ, |∑ z, k z * centredCoord (z ρ)| ≤ m₁)
    (h2 : ∀ ρ σ, |stiffTensor k ρ σ - K ρ σ| ≤ m₂)
    {f g : Site4D (cube4 M) → ℝ} {A A' : ℝ} (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A)
    (hA' : ∀ ρ σ, l2 (sdiff ρ (sdiff σ g)) ≤ A') :
    |∑ z, k z * pairAt f g (cc z) - (∑ z, k z) * pairAt f g 0 +
        ∑ ρ, ∑ σ, K ρ σ * pairAt f (sdiff ρ (sdiff σ g)) 0| ≤
      (64 * η + 20 * (M : ℝ) ^ 2 * m₁ + 32 * M * m₂) * (A * A') := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hA0 : 0 ≤ A := (l2_nonneg _).trans (hA 0)
  have hA0' : 0 ≤ A' := (l2_nonneg _).trans (hA' 0 0)
  have hAA : 0 ≤ A * A' := mul_nonneg hA0 hA0'
  have hm1 : 0 ≤ m₁ := (abs_nonneg _).trans (h1 0)
  have hm2 : 0 ≤ m₂ := (abs_nonneg _).trans (h2 0 0)
  have hd1 : ∀ σ, l2 (sdiff σ g) ≤ 2 * M * A' := fun σ ↦
    l2_le_of_sum_zero (sum_sdiff σ g) fun ρ ↦ hA' ρ σ
  have b1 : ∀ ρ, |zd ρ (pairAt f g) 0| ≤ 4 * (M : ℝ) ^ 2 * (A * A') := fun ρ ↦ by
    rw [zd_pairAt]
    refine (abs_pairAt_zero_le (by rw [sum_sdiff, mul_zero]) hA).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd1 ρ) hA0)
      (by positivity)).trans_eq ?_
    ring
  have b2 : ∀ ρ σ, |zd ρ (zd σ (pairAt f g)) 0| ≤ 2 * M * (A * A') := fun ρ σ ↦ by
    rw [zd_pairAt, zd_pairAt]
    refine (abs_pairAt_zero_le (by rw [sum_sdiff, mul_zero]) hA).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA' ρ σ) hA0) (by positivity)
  have b3 : ∀ ρ, |zd ρ (pairAt f g) 0 - 1 / 2 * zd ρ (zd ρ (pairAt f g)) 0| ≤
      5 * (M : ℝ) ^ 2 * (A * A') := fun ρ ↦ by
    have e1 := b1 ρ
    have e2 := b2 ρ ρ
    have e3 : (M : ℝ) * (A * A') ≤ (M : ℝ) ^ 2 * (A * A') :=
      mul_le_mul_of_nonneg_right (by nlinarith) hAA
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hT := abs_sum_mul_pairAt_sub_le hk hA hA'
  have e := sum_mul_zTaylor k (pairAt f g)
  have c1 : |∑ ρ, (∑ z, k z * centredCoord (z ρ)) *
      (zd ρ (pairAt f g) 0 - 1 / 2 * zd ρ (zd ρ (pairAt f g)) 0)| ≤
      20 * (M : ℝ) ^ 2 * m₁ * (A * A') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun ρ _ ↦ ?_).trans_eq
      ((Finset.sum_const (m₁ * (5 * (M : ℝ) ^ 2 * (A * A')))).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (h1 ρ) (b3 ρ) (abs_nonneg _) hm1
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have c2 : |∑ ρ, ∑ σ, (stiffTensor k ρ σ - K ρ σ) * zd ρ (zd σ (pairAt f g)) 0| ≤
      32 * M * m₂ * (A * A') := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun ρ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun σ _ ↦ ?_)).trans_eq
      (b := ∑ _ρ : Fin 4, ∑ _σ : Fin 4, m₂ * (2 * M * (A * A'))) ?_
    · rw [abs_mul]
      exact mul_le_mul (h2 ρ σ) (b2 ρ σ) (abs_nonneg _) hm2
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have e4 : ∑ ρ, ∑ σ, (stiffTensor k ρ σ - K ρ σ) * zd ρ (zd σ (pairAt f g)) 0 =
      ∑ ρ, ∑ σ, stiffTensor k ρ σ * zd ρ (zd σ (pairAt f g)) 0 -
        ∑ ρ, ∑ σ, K ρ σ * pairAt f (sdiff ρ (sdiff σ g)) 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [zd_pairAt, zd_pairAt, sub_mul]
  rw [e4] at c2
  rw [e] at hT
  have hsum : (64 * η + 20 * (M : ℝ) ^ 2 * m₁ + 32 * M * m₂) * (A * A') =
      64 * η * (A * A') + 20 * (M : ℝ) ^ 2 * m₁ * (A * A') + 32 * M * m₂ * (A * A') := by ring
  rw [hsum]
  rw [abs_le] at hT c1 c2 ⊢
  constructor <;> linarith [hT.1, hT.2, c1.1, c1.2, c2.1, c2.2]

end Pair

/-! ## Section 7. The contraction of the model tensor against the second differences -/

theorem sum_kd_left (i : Fin 4) (f : Fin 4 → ℝ) : ∑ j, kd i j * f j = f i := by
  unfold kd
  simp

/-- The contraction of the Maxwell tensor with a tensor of four indices. -/
theorem sum_maxwellTensor_mul (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, maxwellTensor a b c d * S a b c d =
      ∑ a, ∑ c, S a a c c - 1 / 2 * (∑ a, ∑ b, S a b a b + ∑ a, ∑ b, S a b b a) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have e : ∀ b c d, maxwellTensor a b c d * S a b c d =
      kd a b * (kd c d * S a b c d) -
        1 / 2 * (kd a c * (kd b d * S a b c d) + kd b c * (kd a d * S a b c d)) := by
    intro b c d
    unfold maxwellTensor
    ring
  have h1 : ∑ b, ∑ c, ∑ d, kd a b * (kd c d * S a b c d) = ∑ c, S a a c c := by
    simp only [← Finset.mul_sum, sum_kd_left]
  have h2 : ∑ b, ∑ c, ∑ d, kd a c * (kd b d * S a b c d) = ∑ b, S a b a b := by
    simp only [← Finset.mul_sum, sum_kd_left]
  have h3 : ∑ b, ∑ c, ∑ d, kd b c * (kd a d * S a b c d) = ∑ b, S a b b a := by
    simp only [← Finset.mul_sum, sum_kd_left]
  rw [← h1, ← h2, ← h3]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- The contraction of the tensor of the second invariant with a tensor of four indices. -/
theorem sum_anisoTensor_mul (S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, anisoTensor a b c d * S a b c d =
      ∑ a, ∑ b, ∑ c, S a b c c -
        1 / 2 * (∑ a, ∑ b, ∑ c, S a b c b + ∑ a, ∑ b, ∑ d, S a b b d +
          ∑ a, ∑ b, ∑ c, S a b c a + ∑ a, ∑ b, ∑ d, S a b a d) +
        ∑ a, ∑ c, ∑ d, S a a c d := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have e : ∀ b c d, anisoTensor a b c d * S a b c d =
      kd c d * S a b c d -
        1 / 2 * (kd b d * S a b c d + kd b c * S a b c d + kd a d * S a b c d +
          kd a c * S a b c d) + kd a b * S a b c d := by
    intro b c d
    unfold anisoTensor
    ring
  have h1 : ∑ b, ∑ c, ∑ d, kd c d * S a b c d = ∑ b, ∑ c, S a b c c := by
    simp only [sum_kd_left]
  have h2 : ∑ b, ∑ c, ∑ d, kd b d * S a b c d = ∑ b, ∑ c, S a b c b := by
    simp only [sum_kd_left]
  have h3 : ∑ b, ∑ c, ∑ d, kd b c * S a b c d = ∑ b, ∑ d, S a b b d := by
    simp only [← Finset.mul_sum, sum_kd_left]
  have h4 : ∑ b, ∑ c, ∑ d, kd a d * S a b c d = ∑ b, ∑ c, S a b c a := by
    simp only [sum_kd_left]
  have h5 : ∑ b, ∑ c, ∑ d, kd a c * S a b c d = ∑ b, ∑ d, S a b a d := by
    simp only [← Finset.mul_sum, sum_kd_left]
  have h6 : ∑ b, ∑ c, ∑ d, kd a b * S a b c d = ∑ c, ∑ d, S a a c d := by
    simp only [← Finset.mul_sum, sum_kd_left]
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]

theorem abs_sum2_le {u : Fin 4 → Fin 4 → ℝ} {E : ℝ} (h : ∀ a b, |u a b| ≤ E) :
    |∑ a, ∑ b, u a b| ≤ 16 * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ ↦ h a b)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem abs_sum3_le {u : Fin 4 → Fin 4 → Fin 4 → ℝ} {E : ℝ} (h : ∀ a b c, |u a b c| ≤ E) :
    |∑ a, ∑ b, ∑ c, u a b c| ≤ 64 * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ abs_sum2_le (h a)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **THE CONTRACTION OF THE MODEL TENSOR.** Let `S a b c d` be within `E` of `-P c a d b` and
    unchanged by the exchange of its last two indices. Then the contraction of the model tensor
    with `S` is, up to `(32 |κ + 4r| + 256 |2r|) E`, minus `κ + 4r` times the Maxwell
    contraction of `P` plus `2r` times its contraction by the second invariant. -/
theorem abs_modelTensor_contraction_le {S P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {E : ℝ}
    (hS : ∀ a b c d, S a b c d = S a b d c) (hE : ∀ a b c d, |S a b c d + P c a d b| ≤ E)
    (κ r : ℝ) :
    |∑ a, ∑ b, ∑ c, ∑ d, modelTensor κ r a b c d * S a b c d +
        ((κ + 4 * r) * (∑ a, ∑ c, P c a c a - ∑ a, ∑ b, P b a a b) -
          2 * r * (∑ a, ∑ b, ∑ c, P c a c b - ∑ a, ∑ b, ∑ d, P b a d b -
            ∑ a, ∑ b, ∑ c, P c a a b + ∑ a, ∑ c, ∑ d, P c a d a))| ≤
      (32 * |κ + 4 * r| + 256 * |2 * r|) * E := by
  have e : ∑ a, ∑ b, ∑ c, ∑ d, modelTensor κ r a b c d * S a b c d =
      (κ + 4 * r) * ∑ a, ∑ b, ∑ c, ∑ d, maxwellTensor a b c d * S a b c d -
        2 * r * ∑ a, ∑ b, ∑ c, ∑ d, anisoTensor a b c d * S a b c d := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    unfold modelTensor
    ring
  rw [e, sum_maxwellTensor_mul, sum_anisoTensor_mul]
  have s1 : ∑ a, ∑ b, S a b a b = ∑ a, ∑ b, S a b b a :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hS a b a b
  have s2 : ∑ a, ∑ b, ∑ c, S a b c b = ∑ a, ∑ b, ∑ d, S a b b d :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ hS a b c b
  have s3 : ∑ a, ∑ b, ∑ d, S a b a d = ∑ a, ∑ b, ∑ c, S a b c a :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ hS a b a c
  rw [s1, s2, s3]
  have t1 := abs_sum2_le (u := fun a c ↦ S a a c c + P c a c a) fun a c ↦ hE a a c c
  have t2 := abs_sum2_le (u := fun a b ↦ S a b b a + P b a a b) fun a b ↦ hE a b b a
  have t3 := abs_sum3_le (u := fun a b c ↦ S a b c c + P c a c b) fun a b c ↦ hE a b c c
  have t4 := abs_sum3_le (u := fun a b d ↦ S a b b d + P b a d b) fun a b d ↦ hE a b b d
  have t5 := abs_sum3_le (u := fun a b c ↦ S a b c a + P c a a b) fun a b c ↦ hE a b c a
  have t6 := abs_sum3_le (u := fun a c d ↦ S a a c d + P c a d a) fun a c d ↦ hE a a c d
  simp only [Finset.sum_add_distrib] at t1 t2 t3 t4 t5 t6
  obtain ⟨u1, hu1⟩ : ∃ u : ℝ, u = (∑ a, ∑ c, S a a c c + ∑ a, ∑ c, P c a c a) -
      (∑ a, ∑ b, S a b b a + ∑ a, ∑ b, P b a a b) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u : ℝ, u = (∑ a, ∑ b, ∑ c, S a b c c + ∑ a, ∑ b, ∑ c, P c a c b) -
      (∑ a, ∑ b, ∑ d, S a b b d + ∑ a, ∑ b, ∑ d, P b a d b) -
      (∑ a, ∑ b, ∑ c, S a b c a + ∑ a, ∑ b, ∑ c, P c a a b) +
      (∑ a, ∑ c, ∑ d, S a a c d + ∑ a, ∑ c, ∑ d, P c a d a) := ⟨_, rfl⟩
  have v1 : |u1| ≤ 32 * E := by
    rw [hu1]
    rw [abs_le] at t1 t2 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have v2 : |u2| ≤ 256 * E := by
    rw [hu2]
    rw [abs_le] at t3 t4 t5 t6 ⊢
    constructor <;> linarith [t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]
  have h1 : |(κ + 4 * r) * u1 - 2 * r * u2| ≤ (32 * |κ + 4 * r| + 256 * |2 * r|) * E := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (κ + 4 * r), abs_mul (2 * r) u2]
    have w1 := mul_le_mul_of_nonneg_left v1 (abs_nonneg (κ + 4 * r))
    have w2 := mul_le_mul_of_nonneg_left v2 (abs_nonneg (2 * r))
    linarith
  refine le_trans (le_of_eq ?_) h1
  rw [hu1, hu2]
  congr 1
  ring

/-! ## Section 8. The two curvature invariants of two link fields -/

section Forms

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- The part of a link field along the direction `a`, a function of the sites. -/
def dirPart (X : Link4D N → ℝ) (a : Fin 4) : Site4D N → ℝ := fun x ↦ X (x, a)

/-- **THE SECOND CURVATURE INVARIANT OF TWO LINK FIELDS**: over the sites and the directions,
    the product of the two sums of the curls of the planes that hold the direction. -/
def anisoPair (X Y : Link4D N → ℝ) : ℝ :=
  ∑ x, ∑ c, (∑ a, linOrientedCurl X x c a) * ∑ b, linOrientedCurl Y x c b

/-- At equal fields it is the sum over the sites of the second invariant of the curvature. -/
theorem anisoPair_self (X : Link4D N → ℝ) :
    anisoPair X X = ∑ x, anisoForm (linOrientedCurl X x) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

omit [∀ μ, NeZero (N μ)] in
theorem linOrientedCurl_eq_sdiff (X : Link4D N → ℝ) (x : Site4D N) (a b : Fin 4) :
    linOrientedCurl X x a b = sdiff a (dirPart X b) x - sdiff b (dirPart X a) x := by
  rw [linOrientedCurl_eq_add]
  unfold sdiff dirPart
  ring

theorem pairAt_zero_eq (f g : Site4D N → ℝ) : pairAt f g 0 = ∑ x, f x * g x := by
  unfold pairAt
  exact Finset.sum_congr rfl fun x _ ↦ by rw [red_zero, add_zero]

/-- The pairing of the curls through the oriented curls. -/
theorem curlPair_eq_half_sum (X Y : Link4D N → ℝ) :
    curlPair X Y = 1 / 2 * ∑ a, ∑ b, ∑ x, linOrientedCurl X x a b * linOrientedCurl Y x a b := by
  have hin : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v ↦ by
    rw [RCLike.inner_apply', conj_trivial]
  unfold curlPair
  rw [Fintype.sum_prod_type_right]
  simp only [hin]
  exact sum_planes_eq_half_sum_pairs
    (fun a b ↦ ∑ y : Site4D N, linOrientedCurl X y a b * linOrientedCurl Y y a b)
    (fun a b ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [linOrientedCurl_swap X y a b, linOrientedCurl_swap Y y a b, neg_mul_neg])
    (fun a ↦ Finset.sum_eq_zero fun y _ ↦ by rw [linOrientedCurl_self, zero_mul])

/-- The products of the oriented curls of two planes, summed over the sites. -/
theorem sum_linOrientedCurl_mul (X Y : Link4D N → ℝ) (c a b : Fin 4) :
    ∑ x, linOrientedCurl X x c a * linOrientedCurl Y x c b =
      pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y b)) 0 -
        pairAt (sdiff c (dirPart X a)) (sdiff b (dirPart Y c)) 0 -
        pairAt (sdiff a (dirPart X c)) (sdiff c (dirPart Y b)) 0 +
        pairAt (sdiff a (dirPart X c)) (sdiff b (dirPart Y c)) 0 := by
  simp only [pairAt_zero_eq]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [linOrientedCurl_eq_sdiff, linOrientedCurl_eq_sdiff]
  ring

theorem curlPair_eq (X Y : Link4D N → ℝ) :
    curlPair X Y =
      ∑ a, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y a)) 0 -
        ∑ a, ∑ b, pairAt (sdiff b (dirPart X a)) (sdiff a (dirPart Y b)) 0 := by
  rw [curlPair_eq_half_sum]
  simp only [sum_linOrientedCurl_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a, ∑ b, pairAt (sdiff a (dirPart X b)) (sdiff a (dirPart Y b)) 0 =
      ∑ a, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y a)) 0 := Finset.sum_comm
  have h2 : ∑ a, ∑ b, pairAt (sdiff a (dirPart X b)) (sdiff b (dirPart Y a)) 0 =
      ∑ a, ∑ b, pairAt (sdiff b (dirPart X a)) (sdiff a (dirPart Y b)) 0 := Finset.sum_comm
  rw [h1, h2]
  ring

theorem anisoPair_eq (X Y : Link4D N → ℝ) :
    anisoPair X Y =
      ∑ a, ∑ b, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y b)) 0 -
        ∑ a, ∑ b, ∑ d, pairAt (sdiff b (dirPart X a)) (sdiff d (dirPart Y b)) 0 -
        ∑ a, ∑ b, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff a (dirPart Y b)) 0 +
        ∑ a, ∑ c, ∑ d, pairAt (sdiff c (dirPart X a)) (sdiff d (dirPart Y a)) 0 := by
  have h0 : anisoPair X Y = ∑ c, ∑ a, ∑ b, ∑ x,
      linOrientedCurl X x c a * linOrientedCurl Y x c b := by
    unfold anisoPair
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [h0]
  simp only [sum_linOrientedCurl_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ c, ∑ a, ∑ b, pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y b)) 0 =
      ∑ a, ∑ b, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff c (dirPart Y b)) 0 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  have h2 : ∑ c, ∑ a, ∑ b, pairAt (sdiff c (dirPart X a)) (sdiff b (dirPart Y c)) 0 =
      ∑ a, ∑ b, ∑ d, pairAt (sdiff b (dirPart X a)) (sdiff d (dirPart Y b)) 0 :=
    Finset.sum_comm
  have h3 : ∑ c, ∑ a, ∑ b, pairAt (sdiff a (dirPart X c)) (sdiff c (dirPart Y b)) 0 =
      ∑ a, ∑ b, ∑ c, pairAt (sdiff c (dirPart X a)) (sdiff a (dirPart Y b)) 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, h2, h3]

omit [∀ μ, NeZero (N μ)] in
theorem sdiff_comm (c d : Fin 4) (g : Site4D N → ℝ) :
    sdiff c (sdiff d g) = sdiff d (sdiff c g) := by
  funext x
  unfold sdiff
  rw [add_right_comm x (unitSite c) (unitSite d)]
  ring

/-- **THE PAIRING WITH A SECOND DIFFERENCE** is minus the pairing of the first differences, up
    to the product of a first difference and a second one. -/
theorem abs_pairAt_second_add_le {f g : Site4D N → ℝ} {A A' : ℝ}
    (hA : ∀ ρ, l2 (sdiff ρ f) ≤ A) (hA' : ∀ ρ σ, l2 (sdiff ρ (sdiff σ g)) ≤ A')
    (c d : Fin 4) :
    |pairAt f (sdiff c (sdiff d g)) 0 + pairAt (sdiff c f) (sdiff d g) 0| ≤ A * A' := by
  have h1 : pairAt f (sdiff c (sdiff d g)) 0 + pairAt (sdiff c f) (sdiff d g) 0 =
      -zd c (pairAt (sdiff c f) (sdiff d g)) 0 := by
    rw [pairAt_sdiff_right]
    unfold zd
    ring
  rw [h1, abs_neg, zd_pairAt]
  exact (abs_pairAt_le _ _ _).trans
    (mul_le_mul (hA c) (hA' c d) (l2_nonneg _) ((l2_nonneg _).trans (hA c)))

omit [∀ μ, NeZero (N μ)] in
/-- The curl of a gradient is zero, so the oriented curls do not see one. -/
theorem linOrientedCurl_sub_latticeGrad (X : Link4D N → ℝ) (φ : Site4D N → ℝ) (x : Site4D N)
    (a b : Fin 4) :
    linOrientedCurl (X - latticeGrad4D φ) x a b = linOrientedCurl X x a b := by
  have hg : ∀ (y : Site4D N) (c : Fin 4),
      (X - latticeGrad4D φ) (y, c) = X (y, c) - (φ (y + unitSite c) - φ y) := by
    intro y c
    change X (y, c) - (φ (shiftSite4D y c) - φ y) = _
    rw [shiftSite4D_eq_add_unitSite]
  rw [linOrientedCurl_eq_add, linOrientedCurl_eq_add, hg, hg, hg, hg,
    add_right_comm x (unitSite b) (unitSite a)]
  ring

theorem curlPair_sub_latticeGrad (X Y : Link4D N → ℝ) (φ ψ : Site4D N → ℝ) :
    curlPair (X - latticeGrad4D φ) (Y - latticeGrad4D ψ) = curlPair X Y := by
  rw [curlPair_eq_half_sum, curlPair_eq_half_sum]
  simp only [linOrientedCurl_sub_latticeGrad]

theorem anisoPair_sub_latticeGrad (X Y : Link4D N → ℝ) (φ ψ : Site4D N → ℝ) :
    anisoPair (X - latticeGrad4D φ) (Y - latticeGrad4D ψ) = anisoPair X Y := by
  unfold anisoPair
  simp only [linOrientedCurl_sub_latticeGrad]

theorem l2_dirPart_le (Z : Link4D N → ℝ) (a : Fin 4) : l2 (dirPart Z a) ≤ √(linkNormSq Z) := by
  refine Real.sqrt_le_sqrt ?_
  unfold linkNormSq
  rw [sum_link_eq_sum_dir_sum_site]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b : Fin 4 ↦
    ∑ x : Site4D N, ‖Z (x, b)‖ ^ 2) (fun b _ ↦ Finset.sum_nonneg fun x _ ↦ by positivity)
    (Finset.mem_univ a))
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

omit [∀ μ, NeZero (N μ)] in
theorem sdiff_dirPart (c : Fin 4) (Z : Link4D N → ℝ) (a : Fin 4) :
    sdiff c (dirPart Z a) = dirPart (diffField c Z) a := rfl

theorem linkNormSq_nonneg' (Z : Link4D N → ℝ) : 0 ≤ linkNormSq Z :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem l2_sdiff_dirPart_le (Z : Link4D N → ℝ) (c a : Fin 4) :
    l2 (sdiff c (dirPart Z a)) ≤ √(linkGradSq Z) := by
  rw [sdiff_dirPart]
  refine (l2_dirPart_le _ a).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun k : Fin 4 ↦ linkNormSq (diffField k Z))
    (fun k _ ↦ linkNormSq_nonneg' _) (Finset.mem_univ c)

theorem l2_sdiff_sdiff_dirPart_le (Z : Link4D N → ℝ) (c d a : Fin 4) :
    l2 (sdiff c (sdiff d (dirPart Z a))) ≤ √(linkGradGradSq Z) := by
  rw [sdiff_dirPart d]
  refine (l2_sdiff_dirPart_le _ c a).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun l : Fin 4 ↦ linkGradSq (diffField l Z))
    (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ linkNormSq_nonneg' _) (Finset.mem_univ d)

end Forms

/-! ## Section 9. The form of a gauge-null kernel at any two link fields -/

section Main

variable {M : ℕ} [NeZero M]

/-- The form of a kernel unchanged by the translations is the sum over the pairs of directions
    of the cross kernel against the pairings at the centred representatives. -/
theorem kernelForm_eq {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ}
    (hT : ∀ (z x y : Site4D (cube4 M)) (μ ν : Fin 4),
      q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (X Y : Link4D (cube4 M) → ℝ) :
    ∑ e, ∑ e', q e e' * X e * Y e' =
      ∑ a, ∑ b, ∑ z, crossKernel q a b z * pairAt (dirPart X a) (dirPart Y b) (cc z) := by
  rw [sum_link_eq_sum_dir_sum_site]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∀ x : Site4D (cube4 M), ∑ e', q (x, a) e' * X (x, a) * Y e' =
      ∑ b, ∑ y, q (x, a) (y, b) * dirPart Y b y * dirPart X a x := fun x ↦ by
    rw [sum_link_eq_sum_dir_sum_site]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    unfold dirPart
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_sum_pair_eq_sum_crossKernel q hT a b (dirPart X a) (dirPart Y b)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  unfold pairAt
  rw [red_cc]

/-- **A GAUGE-NULL FORM DOES NOT SEE THE GRADIENTS** in either of its two fields. -/
theorem kernelForm_sub_latticeGrad {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ}
    (hq : CubicGaugeNullKernel q) (X Y : Link4D (cube4 M) → ℝ)
    (φ ψ : Site4D (cube4 M) → ℝ) :
    ∑ e, ∑ e', q e e' * (X - latticeGrad4D φ) e * (Y - latticeGrad4D ψ) e' =
      ∑ e, ∑ e', q e e' * X e * Y e' := by
  have h1 : ∀ (W Z : Link4D (cube4 M) → ℝ) (χ : Site4D (cube4 M) → ℝ),
      ∑ e, ∑ e', q e e' * W e * (Z - latticeGrad4D χ) e' =
        ∑ e, ∑ e', q e e' * W e * Z e' := by
    intro W Z χ
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h := hq.gaugeNull χ e
    have e1 : ∑ e', q e e' * W e * (Z - latticeGrad4D χ) e' =
        ∑ e', q e e' * W e * Z e' -
          W e * ∑ e', q e e' * (χ (shiftSite4D e'.1 e'.2) - χ e'.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      change q e e' * W e * (Z e' - (χ (shiftSite4D e'.1 e'.2) - χ e'.1)) = _
      ring
    rw [e1, h, mul_zero, sub_zero]
  have h2 : ∀ W Z : Link4D (cube4 M) → ℝ,
      ∑ e, ∑ e', q e e' * W e * Z e' = ∑ e, ∑ e', q e e' * Z e * W e' := by
    intro W Z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [hq.symm e' e]
    ring
  rw [h1, h2, h1, h2]

/-- On a torus of the side `M ≥ 2` the fourth power of the side times the total far sum of a
    kernel whose rows have weighted sums at most `η` is at most `1024 η`. -/
theorem side_pow_four_mul_farTotal_le {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ}
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η) (hM : 2 ≤ M) :
    (M : ℝ) ^ 4 * farTotal q ≤ 1024 * η := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h := farTotal_le_of_weighted hη
  rw [le_div_iff₀ (by positivity)] at h
  have h4 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) 4) (farTotal_nonneg q) :
      (0 : ℝ) ≤ (M : ℝ) ^ 4 * farTotal q)
  have h6 : (M : ℝ) ^ 2 * ((M : ℝ) ^ 4 * farTotal q) = farTotal q * (M : ℝ) ^ 6 := by ring
  linarith

/-- The two numbers of a gauge-null kernel are at most multiples of `η`. -/
theorem abs_refNumbers_le {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ}
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η) :
    |refKappa q + 4 * refThird q| ≤ 5 / 2 * η ∧ |2 * refThird q| ≤ η := by
  have h1 : |refKappa q| ≤ η / 2 :=
    abs_stiffTensor_le_of_weighted (crossKernel_weighted hη 0 0) 1 1
  have h2 : |refThird q| ≤ η / 2 :=
    abs_stiffTensor_le_of_weighted (crossKernel_weighted hη 0 1) 1 2
  rw [abs_le] at h1 h2
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **THE FORM LESS ITS MASS TERM AND ITS TWO INVARIANTS**, from bounds of the first differences
    of the parts of the first field and of the second differences of those of the second. -/
theorem abs_kernelForm_sub_mass_sub_invariants_le
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    {X Y : Link4D (cube4 M) → ℝ} {A A' : ℝ}
    (hA : ∀ c a, l2 (sdiff c (dirPart X a)) ≤ A)
    (hA' : ∀ c d b, l2 (sdiff c (sdiff d (dirPart Y b))) ≤ A') :
    |∑ e, ∑ e', q e e' * X e * Y e' -
        ∑ a, ∑ b, (∑ z, crossKernel q a b z) * pairAt (dirPart X a) (dirPart Y b) 0 -
        ((refKappa q + 4 * refThird q) * curlPair X Y -
          2 * refThird q * anisoPair X Y)| ≤ 1836368 * η * (A * A') := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hAA : 0 ≤ A * A' :=
    mul_nonneg ((l2_nonneg _).trans (hA 0 0)) ((l2_nonneg _).trans (hA' 0 0 0))
  have hF := farTotal_nonneg q
  have hfar := side_pow_four_mul_farTotal_le hη hM
  have hnum : 64 * η + 20 * (M : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2 * farTotal q) +
      32 * M * ((M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q) ≤ 114752 * η := by
    have h1 : ((M : ℝ) + 1) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by nlinarith
    have h2 : (M : ℝ) ^ 2 * ((M : ℝ) + 1) ^ 2 * farTotal q ≤
        (M : ℝ) ^ 2 * (9 / 4 * (M : ℝ) ^ 2) * farTotal q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hF
    have e1 : (M : ℝ) ^ 2 * (9 / 4 * (M : ℝ) ^ 2) * farTotal q =
        9 / 4 * ((M : ℝ) ^ 4 * farTotal q) := by ring
    have e2 : 20 * (M : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2 * farTotal q) =
        40 * ((M : ℝ) ^ 4 * farTotal q) := by ring
    have e3 : 32 * M * ((M : ℝ) * ((M : ℝ) + 1) ^ 2 * farTotal q) =
        32 * ((M : ℝ) ^ 2 * ((M : ℝ) + 1) ^ 2 * farTotal q) := by ring
    rw [e2, e3]
    linarith
  have hpair := abs_sum2_le (E := 114752 * η * (A * A')) (u := fun a b ↦
    ∑ z, crossKernel q a b z * pairAt (dirPart X a) (dirPart Y b) (cc z) -
      (∑ z, crossKernel q a b z) * pairAt (dirPart X a) (dirPart Y b) 0 +
      ∑ c, ∑ d, modelTensor (refKappa q) (refThird q) a b c d *
        pairAt (dirPart X a) (sdiff c (sdiff d (dirPart Y b))) 0) fun a b ↦
    (abs_sum_mul_pairAt_add_le (crossKernel_weighted hη a b)
      (fun ρ ↦ abs_firstMoment_le_far hq hM a b ρ)
      (fun ρ σ ↦ abs_entry_sub_modelTensor_le hq hM a b ρ σ)
      (fun ρ ↦ hA ρ a) fun ρ σ ↦ hA' ρ σ b).trans (mul_le_mul_of_nonneg_right hnum hAA)
  have hcon := abs_modelTensor_contraction_le
    (S := fun a b c d ↦ pairAt (dirPart X a) (sdiff c (sdiff d (dirPart Y b))) 0)
    (P := fun c a d b ↦ pairAt (sdiff c (dirPart X a)) (sdiff d (dirPart Y b)) 0)
    (E := A * A') (fun a b c d ↦ by rw [sdiff_comm])
    (fun a b c d ↦ abs_pairAt_second_add_le (fun ρ ↦ hA ρ a) (fun ρ σ ↦ hA' ρ σ b) c d)
    (refKappa q) (refThird q)
  rw [← curlPair_eq, ← anisoPair_eq] at hcon
  obtain ⟨n1, n2⟩ := abs_refNumbers_le hη
  have hcon2 : (32 * |refKappa q + 4 * refThird q| + 256 * |2 * refThird q|) * (A * A') ≤
      336 * η * (A * A') := mul_le_mul_of_nonneg_right (by linarith) hAA
  rw [kernelForm_eq hq.translation]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpair
  have hc := hcon.trans hcon2
  rw [abs_le] at hpair hc ⊢
  constructor <;> linarith [hpair.1, hpair.2, hc.1, hc.2]

/-- **A GAUGE-NULL FORM IS TWO NUMBERS TIMES THE TWO CURVATURE INVARIANTS PLUS A PART THAT READS
    ONE MORE DIFFERENCE, AT EVERY PAIR OF LINK FIELDS.** Let `q` be a gauge-null kernel on a
    cubic torus of the side `M ≥ 2` whose rows, weighted with the sixth power of one plus the
    distance, have sums at most `η`. Then for all link fields `X` and `Y` the form is
    `κ + 4r` times the pairing of the curls less `2r` times the second invariant, up to
    `2000000 η` times the square norm of the curl of `X` times the square norm of the first
    differences of the curl of `Y`, plus a term of the far layers, `65536 η / M ^ 5` times the
    square norms of the two fields. -/
theorem abs_gaugeNullForm_sub_twoInvariants_le
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    (X Y : Link4D (cube4 M) → ℝ) :
    |∑ e, ∑ e', q e e' * X e * Y e' -
        ((refKappa q + 4 * refThird q) * curlPair X Y -
          2 * refThird q * anisoPair X Y)| ≤
      2000000 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) +
        65536 * η / (M : ℝ) ^ 5 * (√(linkNormSq X) * √(linkNormSq Y)) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun e' _ ↦ by positivity)
    (hη ((0 : Site4D (cube4 M)), 0))
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨φ, -, hφ1, -, hφ2⟩ := exists_landau_gauge X
  obtain ⟨ψ, -, -, hψ1, hψ2⟩ := exists_landau_gauge Y
  have hzero : latticeGrad4D (0 : Site4D (cube4 M) → ℝ) = 0 := by
    funext e
    change (0 : ℝ) - 0 = 0
    ring
  have hX : linkNormSq (X - latticeGrad4D φ) ≤ linkNormSq X := by
    have h := hφ2 0
    rwa [hzero, add_zero] at h
  have hY : linkNormSq (Y - latticeGrad4D ψ) ≤ linkNormSq Y := by
    have h := hψ2 0
    rwa [hzero, add_zero] at h
  have hmain := abs_kernelForm_sub_mass_sub_invariants_le hq hM hη
    (X := X - latticeGrad4D φ) (Y := Y - latticeGrad4D ψ)
    (A := √(coarseCurlForm X)) (A' := √(linkNormSq (maxwellCur Y)))
    (fun c a ↦ by rw [← hφ1]; exact l2_sdiff_dirPart_le _ c a)
    (fun c d b ↦ by rw [← hψ1]; exact l2_sdiff_sdiff_dirPart_le _ c d b)
  rw [kernelForm_sub_latticeGrad hq, curlPair_sub_latticeGrad, anisoPair_sub_latticeGrad]
    at hmain
  have hfar : (M : ℝ) * farTotal q ≤ 4096 * η / (M : ℝ) ^ 5 := by
    have h := farTotal_le_of_weighted hη
    rw [le_div_iff₀ (by positivity)] at h ⊢
    calc (M : ℝ) * farTotal q * (M : ℝ) ^ 5 = farTotal q * (M : ℝ) ^ 6 := by ring
      _ ≤ 4096 * η := h
  have hmass := abs_sum2_le
    (E := 4096 * η / (M : ℝ) ^ 5 * (√(linkNormSq X) * √(linkNormSq Y)))
    (u := fun a b ↦ (∑ z, crossKernel q a b z) *
      pairAt (dirPart (X - latticeGrad4D φ) a) (dirPart (Y - latticeGrad4D ψ) b) 0)
    fun a b ↦ by
      rw [abs_mul]
      refine mul_le_mul ((abs_mass_le_far hq a b).trans hfar) ?_ (abs_nonneg _)
        (by positivity)
      refine (abs_pairAt_le _ _ _).trans ?_
      exact mul_le_mul ((l2_dirPart_le _ a).trans (Real.sqrt_le_sqrt hX))
        ((l2_dirPart_le _ b).trans (Real.sqrt_le_sqrt hY)) (l2_nonneg _) (Real.sqrt_nonneg _)
  have hR : 0 ≤ η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) :=
    mul_nonneg hη0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have e : 16 * (4096 * η / (M : ℝ) ^ 5 * (√(linkNormSq X) * √(linkNormSq Y))) =
      65536 * η / (M : ℝ) ^ 5 * (√(linkNormSq X) * √(linkNormSq Y)) := by ring
  rw [e] at hmass
  rw [abs_le] at hmain hmass ⊢
  constructor <;> linarith [hmain.1, hmain.2, hmass.1, hmass.2]

/-- **THE SAME WITH NO TERM OF THE FAR LAYERS** when the first field has mean zero in each
    direction. -/
theorem abs_gaugeNullForm_sub_twoInvariants_le_of_sum_zero
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    {X : Link4D (cube4 M) → ℝ} (h0 : ∀ a, ∑ x, X (x, a) = 0) (Y : Link4D (cube4 M) → ℝ) :
    |∑ e, ∑ e', q e e' * X e * Y e' -
        ((refKappa q + 4 * refThird q) * curlPair X Y -
          2 * refThird q * anisoPair X Y)| ≤
      2000000 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun e' _ ↦ by positivity)
    (hη ((0 : Site4D (cube4 M)), 0))
  obtain ⟨φ, -, hφ1, -, -⟩ := exists_landau_gauge X
  obtain ⟨ψ, -, -, hψ1, -⟩ := exists_landau_gauge Y
  have hA : ∀ c a, l2 (sdiff c (dirPart (X - latticeGrad4D φ) a)) ≤ √(coarseCurlForm X) :=
    fun c a ↦ by rw [← hφ1]; exact l2_sdiff_dirPart_le _ c a
  have hA' : ∀ c d b, l2 (sdiff c (sdiff d (dirPart (Y - latticeGrad4D ψ) b))) ≤
      √(linkNormSq (maxwellCur Y)) :=
    fun c d b ↦ by rw [← hψ1]; exact l2_sdiff_sdiff_dirPart_le _ c d b
  have hmain := abs_kernelForm_sub_mass_sub_invariants_le hq hM hη hA hA'
  rw [kernelForm_sub_latticeGrad hq, curlPair_sub_latticeGrad, anisoPair_sub_latticeGrad]
    at hmain
  have hzero : ∀ a, ∑ x, dirPart (X - latticeGrad4D φ) a x = 0 := fun a ↦ by
    have e : ∀ x, dirPart (X - latticeGrad4D φ) a x = X (x, a) - sdiff a φ x := fun x ↦ by
      change X (x, a) - (φ (shiftSite4D x a) - φ x) = X (x, a) - (φ (x + unitSite a) - φ x)
      rw [shiftSite4D_eq_add_unitSite]
    rw [Finset.sum_congr rfl fun x _ ↦ e x, Finset.sum_sub_distrib, h0, sum_sdiff, sub_zero]
  have hR : 0 ≤ √(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hfar := side_pow_four_mul_farTotal_le hη hM
  have hmass := abs_sum2_le
    (E := 8192 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))))
    (u := fun a b ↦ (∑ z, crossKernel q a b z) *
      pairAt (dirPart (X - latticeGrad4D φ) a) (dirPart (Y - latticeGrad4D ψ) b) 0)
    fun a b ↦ by
      rw [abs_mul]
      refine (mul_le_mul (abs_mass_le_far hq a b)
        (abs_pairAt_zero_le_second (hzero a) (fun ρ ↦ hA ρ a) fun ρ σ ↦ hA' ρ σ b)
        (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg M) (farTotal_nonneg q))).trans ?_
      have e : (M : ℝ) * farTotal q * (8 * (M : ℝ) ^ 3 *
          (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y)))) =
          8 * ((M : ℝ) ^ 4 * farTotal q) *
            (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hR
  have hR2 : 0 ≤ η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) :=
    mul_nonneg hη0 hR
  rw [abs_le] at hmain hmass ⊢
  constructor <;> linarith [hmain.1, hmain.2, hmass.1, hmass.2]

/-- **ONE FIELD**: the quadratic form of a gauge-null kernel is `κ + 4r` times the sum of the
    squared curls less `2r` times the sum of the second invariant, up to the product of the
    curl and its first differences and the term of the far layers. -/
theorem abs_gaugeNullForm_self_sub_le
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    (X : Link4D (cube4 M) → ℝ) :
    |∑ e, ∑ e', q e e' * X e * X e' -
        ((refKappa q + 4 * refThird q) * coarseCurlForm X -
          2 * refThird q * ∑ x, anisoForm (linOrientedCurl X x))| ≤
      2000000 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur X))) +
        65536 * η / (M : ℝ) ^ 5 * linkNormSq X := by
  have h := abs_gaugeNullForm_sub_twoInvariants_le hq hM hη X X
  rwa [curlPair_self, anisoPair_self, Real.mul_self_sqrt (linkNormSq_nonneg' X)] at h

end Main

/-! ## Section 10. Fields with values in a Euclidean space -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second curvature invariant of two link fields with values in a Euclidean space. -/
def anisoPairIn {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (X Y : Link4D N → E) : ℝ :=
  ∑ x, ∑ c, inner ℝ (∑ a, linOrientedCurl X x c a) (∑ b, linOrientedCurl Y x c b)

/-- At equal fields it is a sum of squares: over the sites and the directions, the squared norm
    of the sum of the curls of the planes that hold the direction. -/
theorem anisoPairIn_self {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (X : Link4D N → E) :
    anisoPairIn X X = ∑ x, ∑ c, ‖∑ a, linOrientedCurl X x c a‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- The coordinate of a link field along a vector. -/
def coordField {N : Fin 4 → ℕ} (v : E) (X : Link4D N → E) : Link4D N → ℝ :=
  fun e ↦ inner ℝ v (X e)

theorem linOrientedCurl_coordField {N : Fin 4 → ℕ} (v : E) (X : Link4D N → E) (x : Site4D N)
    (a b : Fin 4) :
    linOrientedCurl (coordField v X) x a b = inner ℝ v (linOrientedCurl X x a b) := by
  unfold linOrientedCurl coordField
  rw [inner_sub_right, inner_sub_right, inner_add_right]

theorem linPlaqCurl_coordField {N : Fin 4 → ℕ} (v : E) (X : Link4D N → E)
    (P : Plaquette4D N) : linPlaqCurl (coordField v X) P = inner ℝ v (linPlaqCurl X P) :=
  linOrientedCurl_coordField v X P.1 P.2.1.1 P.2.1.2

theorem maxwellCur_coordField {N : Fin 4 → ℕ} (v : E) (X : Link4D N → E) :
    maxwellCur (coordField v X) = coordField v (maxwellCur X) := by
  funext ℓ
  unfold maxwellCur curlBack
  simp only [linOrientedCurl_coordField]
  change _ = inner ℝ v (∑ k, (linOrientedCurl X ℓ.1 ℓ.2 k -
    linOrientedCurl X (ℓ.1 - unitSite k) ℓ.2 k))
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (inner_sub_right _ _ _).symm

variable {ι : Type*} [Fintype ι]

theorem sum_coord_mul (b : OrthonormalBasis ι ℝ E) (u v : E) :
    ∑ i, inner ℝ (b i) u * inner ℝ (b i) v = inner ℝ u v := by
  rw [← b.sum_inner_mul_inner u v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm u (b i)]

section Coordinates

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem coarseCurlForm_nonneg_real (Z : Link4D N → ℝ) : 0 ≤ coarseCurlForm Z :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem sum_coarseCurlForm_coordField (b : OrthonormalBasis ι ℝ E) (X : Link4D N → E) :
    ∑ i, coarseCurlForm (coordField (b i) X) = coarseCurlForm X := by
  unfold coarseCurlForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [linPlaqCurl_coordField]
  exact b.sum_sq_norm_inner_right _

theorem sum_linkNormSq_coordField (b : OrthonormalBasis ι ℝ E) (X : Link4D N → E) :
    ∑ i, linkNormSq (coordField (b i) X) = linkNormSq X := by
  unfold linkNormSq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ b.sum_sq_norm_inner_right _

theorem sum_curlPair_coordField (b : OrthonormalBasis ι ℝ E) (X Y : Link4D N → E) :
    ∑ i, curlPair (coordField (b i) X) (coordField (b i) Y) = curlPair X Y := by
  unfold curlPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [linPlaqCurl_coordField]
  rw [← sum_coord_mul b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply', conj_trivial]

theorem sum_anisoPair_coordField (b : OrthonormalBasis ι ℝ E) (X Y : Link4D N → E) :
    ∑ i, anisoPair (coordField (b i) X) (coordField (b i) Y) = anisoPairIn X Y := by
  unfold anisoPair anisoPairIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [linOrientedCurl_coordField, ← inner_sum]
  exact sum_coord_mul b _ _

end Coordinates

variable {M : ℕ} [NeZero M]

/-- The form of a kernel at two fields with values in a Euclidean space, less its two invariants,
    is the sum of the same differences of the coordinates. -/
theorem innerForm_sub_eq_sum (b : OrthonormalBasis ι ℝ E)
    (q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ) (X Y : Link4D (cube4 M) → E) (k₁ k₂ : ℝ) :
    ∑ e, ∑ e', q e e' * inner ℝ (X e) (Y e') -
        (k₁ * curlPair X Y - k₂ * anisoPairIn X Y) =
      ∑ i, (∑ e, ∑ e', q e e' * coordField (b i) X e * coordField (b i) Y e' -
        (k₁ * curlPair (coordField (b i) X) (coordField (b i) Y) -
          k₂ * anisoPair (coordField (b i) X) (coordField (b i) Y))) := by
  have hT : ∑ i, ∑ e, ∑ e', q e e' * coordField (b i) X e * coordField (b i) Y e' =
      ∑ e, ∑ e', q e e' * inner ℝ (X e) (Y e') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [← sum_coord_mul b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hT, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_curlPair_coordField, sum_anisoPair_coordField]

variable [FiniteDimensional ℝ E]

/-- **THE STATEMENT FOR FIELDS WITH VALUES IN A EUCLIDEAN SPACE**, with the same constants. -/
theorem abs_gaugeNullForm_sub_twoInvariants_le_inner
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    (X Y : Link4D (cube4 M) → E) :
    |∑ e, ∑ e', q e e' * inner ℝ (X e) (Y e') -
        ((refKappa q + 4 * refThird q) * curlPair X Y -
          2 * refThird q * anisoPairIn X Y)| ≤
      2000000 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) +
        65536 * η / (M : ℝ) ^ 5 * (√(linkNormSq X) * √(linkNormSq Y)) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun e' _ ↦ by positivity)
    (hη ((0 : Site4D (cube4 M)), 0))
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  rw [innerForm_sub_eq_sum b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    abs_gaugeNullForm_sub_twoInvariants_le hq hM hη _ _).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · refine (Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun i ↦ coarseCurlForm_nonneg_real _)
      fun i ↦ linkNormSq_nonneg' _).trans_eq ?_
    rw [sum_coarseCurlForm_coordField]
    simp only [maxwellCur_coordField]
    rw [sum_linkNormSq_coordField]
  · refine (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i ↦ linkNormSq_nonneg' _)
      fun i ↦ linkNormSq_nonneg' _).trans_eq ?_
    rw [sum_linkNormSq_coordField, sum_linkNormSq_coordField]

/-- **THE SAME WITH NO TERM OF THE FAR LAYERS** when the first field has mean zero in each
    direction. -/
theorem abs_gaugeNullForm_sub_twoInvariants_le_inner_of_sum_zero
    {q : Link4D (cube4 M) → Link4D (cube4 M) → ℝ} {η : ℝ} (hq : CubicGaugeNullKernel q)
    (hM : 2 ≤ M)
    (hη : ∀ e : Link4D (cube4 M),
      ∑ e', (1 + (siteInfDist e.1 e'.1 : ℝ)) ^ 6 * |q e e'| ≤ η)
    {X : Link4D (cube4 M) → E} (h0 : ∀ a, ∑ x, X (x, a) = 0) (Y : Link4D (cube4 M) → E) :
    |∑ e, ∑ e', q e e' * inner ℝ (X e) (Y e') -
        ((refKappa q + 4 * refThird q) * curlPair X Y -
          2 * refThird q * anisoPairIn X Y)| ≤
      2000000 * η * (√(coarseCurlForm X) * √(linkNormSq (maxwellCur Y))) := by
  have hη0 : 0 ≤ η := le_trans (Finset.sum_nonneg fun e' _ ↦ by positivity)
    (hη ((0 : Site4D (cube4 M)), 0))
  obtain ⟨b, -⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  rw [innerForm_sub_eq_sum b]
  have h1 : ∀ i a, ∑ x, coordField (b i) X (x, a) = 0 := fun i a ↦ by
    change ∑ x, inner ℝ (b i) (X (x, a)) = 0
    rw [← inner_sum, h0, inner_zero_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    abs_gaugeNullForm_sub_twoInvariants_le_of_sum_zero hq hM hη (h1 i) _).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun i ↦ coarseCurlForm_nonneg_real _)
    fun i ↦ linkNormSq_nonneg' _).trans_eq ?_
  rw [sum_coarseCurlForm_coordField]
  simp only [maxwellCur_coordField]
  rw [sum_linkNormSq_coordField]

end Vector

end

end Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D
