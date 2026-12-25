/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ScaleOfThePairOfTwoWordsOfCornerBilinearsOfSU2OnThePowerWindow4D
import Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D

/-!
# The laws of the pseudoscalar field and of a stress component of SU(2) at the scale of the lattice

Namespace `Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) on an even torus through `wCov` (root 2212); the pseudoscalar field
`plaqDualPseudoscalarField` and the component `(0, 1)` of the stress field
`plaqStressTensorField` (root 383); the kernels `wordKernel` of their words and the pairs on
the power window (the two modules before this one); the entries of the lattice projection with
their limit numerators `pnum`, `pim` (root 2350).

## What it proves

* `tendsto_entry_mul`: `|x|⁸` times the product of two entries of the lattice projection less
  the product of the two limits tends to `0` along the cofinite filter of `ℤ⁴`.
* `angWord`, `tendsto_wordKernel`: for two words, `|x|⁸ wordKernel w w' x` less
  `3072 angWord w w' x / (4 π² |x|²)²` tends to `0`; `angWord` is the sum over the pairs of
  letters of the product of the weights times the two products of two limit numerators.
* `angWord_pseudo`, `angWord_off`: THE ANGULAR SUMS. For every site `x`, with `Q = |x|²`:
  `angWord pseudoWord pseudoWord x = -Q² / 768`, the same in every direction, and
  `angWord offWord offWord x = (Q² - 2 Q (x₀² + x₁²) + 8 x₀² x₁²) / 512`.
* `tendsto_pseudoKernel`: `|x|⁸` times the kernel of two pseudoscalar fields tends to
  `-1 / (4 π⁴)`. `tendsto_offKernel`: `|x|⁸` times the kernel of two components `(0, 1)` of
  the stress field less `offLimit x = 3 (Q² - 2 Q (x₀² + x₁²) + 8 x₀² x₁²) / (8 π⁴ Q²)` tends
  to `0`. `offLimit_ax`: on the axis `0` the limit is `-3 / (8 π⁴)`. `offLimit_cone`: in the
  cone `15 Q ≤ 16 x₀²` it is at most `-3 / (16 π⁴)`.
* `law_of_window`: from a bound `t¹⁸ |V - K x| ≤ C₀` on the window and a limit of `|x|⁸ K x`,
  the number `|x|⁸ V` is within `ε` of the limit at the displacements `t ≤ |x|_∞ ≤ 8 t - 1`
  for all large `t`.
* `su2_pseudoscalar_pair_law`, `su2_offdiag_pair_law`: THE LAWS AT THE SCALE OF THE LATTICE.
  For every `ε > 0` there is `T₀` such that for `t ≥ T₀`, an even side `M ≥ 16 t³⁶`,
  `β ≥ t³⁰⁰`, every site `z` and every displacement `x` with `t ≤ |x|_∞ ≤ 8 t - 1`:

      | |x|⁸ β² wCov (P z) (P (z + x)) + 1 / (4 π⁴) | ≤ ε,
      | |x|⁸ β² wCov (T₀₁ z) (T₀₁ (z + x)) - offLimit x | ≤ ε.

* `su2_pseudoscalar_pair_neg`, `su2_offdiag_pair_cone`: under the same conditions
  `|x|⁸ β² wCov (P z) (P (z + x)) ≤ -1 / (8 π⁴)` in every direction, and
  `|x|⁸ β² wCov (T₀₁ z) (T₀₁ (z + x)) ≤ -3 / (32 π⁴)` in the cone `15 |x|² ≤ 16 x₀²`.

## The constants at the values their hypotheses force

`1 / (4 π⁴)` is about `2.57 · 10⁻³`, four times the constant `1 / (16 π⁴)` of the pair of two
cube fields (root 2354); `3 / (8 π⁴)` is about `3.85 · 10⁻³`. The numbers come out of the desk
count: per colour the pair of two densities `E · B` is `-3 · 4 / (π⁴ |x|⁸)`, three colours,
`256` pairs of corners over `192²`: `-12 · 3 · 256 / 192² = -1 / 4`. The polynomial
`Q² - 2 Q (x₀² + x₁²) + 8 x₀² x₁²` is `Q²` times `I₀₀ I₁₁ + I₀₁²` with `I = 1 - 2 x xᵀ / Q` the
inversion: `-Q²` on the axes `0` and `1`, `Q²` on the axes `2` and `3`, between `-Q²` and
`Q²` in every direction. The cone `15 Q ≤ 16 x₀²` has a half opening of about `14.5` degrees.
`T₀` is not computed: it is the first `t` past the finite set where the kernel is far from its
limit and past `2 · 256⁴ · bilPairCost 1 6 1 / (16 ε)`.

## The controls

The desk check with exact integers at the `6561` sites of `[-4, 4]⁴`
(`proofplan_1219/hb/tower_1224/angular_words.cjs`) gave the two angular sums and gave `0` for
the mixed sum of the pseudoscalar word with the stress word. Both pairs are negative on the
axis `0`, the sign that reflection positivity gives a field that is odd under the reflection of
the axis `0`. The hypothesis `t ≤ |x|_∞` cannot be dropped: at `x = 0` the covariance is a
variance and `|x|⁸` is `0`.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42, the positive floors of the reflected
two-point functions of the pseudoscalar field and of the component `(0, 1)` of the stress
field. Here the two pairs have their sign and their constant for Wilson's weight at the scale
of the lattice, on the power window. The floors of the conjuncts are asked at the rungs of the
schedule, at separations beyond the window; the carry of the pair of a word through the levels
is not in this text. It concludes no clause of the tower statement.
-/

namespace Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D

open Filter Topology
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (ax ax_zero normSq_ax)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D (cornerFace bilPairCost)
open Aperanton.PairOfTwoWordsOfCornerBilinears4D
open Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D
  (all_pseudoscalar_pairs all_offdiag_pairs)
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The limit of a product of two entries -/

/-- **The limit of a product of two entries of the lattice projection.** -/
theorem tendsto_entry_mul (q₁ p₁ q₂ p₂ : CubeFace4D) :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * (entry x q₁ p₁ * entry x q₂ p₂) -
      pim q₁.1.2 p₁.1.2 x * pim q₂.1.2 p₂.1.2 x) cofinite (𝓝 0) := by
  have h₁ := tendsto_entry q₁ p₁
  have h₂ := tendsto_entry q₂ p₂
  have hb : Tendsto (fun x : SiteZ4 ↦
      ‖normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x‖ *
          ‖normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x‖ +
        (4 * ‖normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x‖ +
          4 * ‖normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x‖)) cofinite (𝓝 0) := by
    have h := (h₁.norm.mul h₂.norm).add ((h₁.norm.const_mul 4).add (h₂.norm.const_mul 4))
    simp only [norm_zero,mul_zero,add_zero] at h
    exact h
  refine squeeze_zero_norm' (Eventually.of_forall fun x ↦ ?_) hb
  have hv₁ := abs_pim_le q₁.1.2 p₁.1.2 x
  have hv₂ := abs_pim_le q₂.1.2 p₂.1.2 x
  have e : normSq x ^ 4 * (entry x q₁ p₁ * entry x q₂ p₂) -
      pim q₁.1.2 p₁.1.2 x * pim q₂.1.2 p₂.1.2 x =
      (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x) *
          (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x) +
        (pim q₂.1.2 p₂.1.2 x * (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x) +
          pim q₁.1.2 p₁.1.2 x * (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x)) := by
    ring
  rw [e,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  have h3 := abs_add_le
    ((normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x) *
      (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x))
    (pim q₂.1.2 p₂.1.2 x * (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x) +
      pim q₁.1.2 p₁.1.2 x * (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x))
  have h4 := abs_add_le
    (pim q₂.1.2 p₂.1.2 x * (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x))
    (pim q₁.1.2 p₁.1.2 x * (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x))
  have h5 := abs_mul (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x)
    (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x)
  have h6 : |pim q₂.1.2 p₂.1.2 x * (normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x)| ≤
      4 * |normSq x ^ 2 * entry x q₁ p₁ - pim q₁.1.2 p₁.1.2 x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv₂ (abs_nonneg _)
  have h7 : |pim q₁.1.2 p₁.1.2 x * (normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x)| ≤
      4 * |normSq x ^ 2 * entry x q₂ p₂ - pim q₂.1.2 p₂.1.2 x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv₁ (abs_nonneg _)
  linarith only [h3,h4,h5,h6,h7]

/-! ## Section 2. The limit of the kernel of two words -/

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The plane of the face of a corner in a plane is the plane. -/
theorem cornerFace_plane (ε : Fin 4 → Bool) (l : Plane) : (cornerFace ε l).1.2 = l := rfl

/-- The two products of two limits of entries for a letter of each of two words. -/
def pairPim (w : Word κ) (w' : Word κ') (x : SiteZ4) (k : κ) (k' : κ') : ℝ :=
  pim (w'.fst k') (w.snd k) x * pim (w'.snd k') (w.fst k) x +
    pim (w'.fst k') (w.fst k) x * pim (w'.snd k') (w.snd k) x

/-- The angular sum of two words: the sum over the pairs of letters of the product of the
weights times the two products of two limit numerators. -/
def angWord (w : Word κ) (w' : Word κ') (x : SiteZ4) : ℝ :=
  ∑ k, ∑ k', w.wt k * w'.wt k' *
    (pnum (w'.fst k') (w.snd k) x * pnum (w'.snd k') (w.fst k) x +
      pnum (w'.fst k') (w.fst k) x * pnum (w'.snd k') (w.snd k) x)

omit [Fintype κ] [Fintype κ'] in
theorem tendsto_pairEntries (w : Word κ) (w' : Word κ') (a : (Fin 4 → Bool) × κ)
    (b : (Fin 4 → Bool) × κ') :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * pairEntries w w' x a b -
      pairPim w w' x a.2 b.2) cofinite (𝓝 0) := by
  have h₁ := tendsto_entry_mul (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.snd a.2))
    (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.fst a.2))
  have h₂ := tendsto_entry_mul (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.fst a.2))
    (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.snd a.2))
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr fun x ↦ ?_
  simp only [pairEntries,pairPim,cornerFace_plane]
  ring

/-- The sum over the corners and the letters of the limits, in the angular sum. -/
theorem sum_pairPim (w : Word κ) (w' : Word κ') (x : SiteZ4) :
    ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
        w.wt a.2 * w'.wt b.2 * pairPim w w' x a.2 b.2 =
      256 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := by
  have h1 (k : κ) (k' : κ') : pairPim w w' x k k' =
      (pnum (w'.fst k') (w.snd k) x * pnum (w'.snd k') (w.fst k) x +
        pnum (w'.fst k') (w.fst k) x * pnum (w'.snd k') (w.snd k) x) /
          (4 * π ^ 2 * normSq x) ^ 2 := by
    unfold pairPim pim
    ring
  have h2 (a : (Fin 4 → Bool) × κ) : ∑ b : (Fin 4 → Bool) × κ',
      w.wt a.2 * w'.wt b.2 * pairPim w w' x a.2 b.2 =
      16 * ∑ k' : κ', w.wt a.2 * w'.wt k' * pairPim w w' x a.2 k' := by
    rw [Fintype.sum_prod_type' (f := fun (_ : Fin 4 → Bool) (k' : κ') ↦
      w.wt a.2 * w'.wt k' * pairPim w w' x a.2 k'),Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h3 : ∑ a : (Fin 4 → Bool) × κ, ∑ k' : κ',
      w.wt a.2 * w'.wt k' * pairPim w w' x a.2 k' =
      16 * ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k' := by
    rw [Fintype.sum_prod_type' (f := fun (_ : Fin 4 → Bool) (k : κ) ↦
      ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k'),Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h4 : ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k' =
      angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := by
    unfold angWord
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [h1 k k']
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ h2 a,← Finset.mul_sum,h3,h4]
  ring

/-- **The limit of the kernel of two words**: along the cofinite filter of `ℤ⁴`, `|x|⁸` times
the kernel less `3072` times the angular sum over `(4 π² |x|²)²` tends to `0`. -/
theorem tendsto_wordKernel (w : Word κ) (w' : Word κ') :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * wordKernel w w' x -
      3072 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2) cofinite (𝓝 0) := by
  have h0 : Tendsto (fun x : SiteZ4 ↦ (12 : ℝ) *
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2))
      cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset ((Fin 4 → Bool) × κ)) fun a _ ↦
      tendsto_finsetSum (Finset.univ : Finset ((Fin 4 → Bool) × κ')) fun b _ ↦
        (tendsto_pairEntries w w' a b).const_mul (w.wt a.2 * w'.wt b.2)).const_mul (12 : ℝ)
    simp only [mul_zero,Finset.sum_const_zero] at h
    exact h
  have key : ∀ x : SiteZ4, (12 : ℝ) *
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2) =
      normSq x ^ 4 * wordKernel w w' x -
        3072 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := fun x ↦ by
    have e : ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (normSq x ^ 4 * pairEntries w w' x a b - pairPim w w' x a.2 b.2) =
        normSq x ^ 4 * (∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
            w.wt a.2 * w'.wt b.2 * pairEntries w w' x a b) -
          ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
            w.wt a.2 * w'.wt b.2 * pairPim w w' x a.2 b.2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    unfold wordKernel
    rw [e,sum_pairPim]
    ring
  exact h0.congr key

/-! ## Section 3. The angular sums of the two words -/

theorem pseudo_fst_zero : pseudoWord.fst 0 = p01 := rfl

theorem pseudo_fst_one : pseudoWord.fst 1 = p02 := rfl

theorem pseudo_fst_two : pseudoWord.fst 2 = p03 := rfl

theorem pseudo_snd_zero : pseudoWord.snd 0 = p23 := rfl

theorem pseudo_snd_one : pseudoWord.snd 1 = p13 := rfl

theorem pseudo_snd_two : pseudoWord.snd 2 = p12 := rfl

theorem pseudo_wt_zero : pseudoWord.wt 0 = 1 / 192 := rfl

theorem pseudo_wt_one : pseudoWord.wt 1 = -(1 / 192) := rfl

theorem pseudo_wt_two : pseudoWord.wt 2 = 1 / 192 := rfl

theorem off_fst_zero : offWord.fst 0 = p02 := rfl

theorem off_fst_one : offWord.fst 1 = p03 := rfl

theorem off_snd_zero : offWord.snd 0 = p12 := rfl

theorem off_snd_one : offWord.snd 1 = p13 := rfl

theorem off_wt_zero : offWord.wt 0 = 1 / 128 := rfl

theorem off_wt_one : offWord.wt 1 = 1 / 128 := rfl

/-- **THE ANGULAR SUM OF THE PSEUDOSCALAR WORD**: `-|x|⁴ / 768`, the same in every
direction. -/
theorem angWord_pseudo (x : SiteZ4) :
    angWord pseudoWord pseudoWord x = -(1 / 768) * normSq x ^ 2 := by
  unfold angWord
  simp only [Fin.sum_univ_three,pseudo_fst_zero,pseudo_fst_one,pseudo_fst_two,pseudo_snd_zero,
    pseudo_snd_one,pseudo_snd_two,pseudo_wt_zero,pseudo_wt_one,pseudo_wt_two]
  simp only [pnum,tt,p01,p02,p03,p12,p13,p23,kr_self,kr_01,kr_02,kr_03,kr_10,kr_12,kr_13,
    kr_20,kr_21,kr_23,kr_30,kr_31,kr_32,normSq,Fin.sum_univ_four]
  ring

/-- **THE ANGULAR SUM OF THE WORD OF THE STRESS COMPONENT `(0, 1)`**:
`(|x|⁴ - 2 |x|² (x₀² + x₁²) + 8 x₀² x₁²) / 512`. -/
theorem angWord_off (x : SiteZ4) :
    angWord offWord offWord x =
      1 / 512 * (normSq x ^ 2 - 2 * normSq x * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) +
        8 * (x 0 : ℝ) ^ 2 * (x 1 : ℝ) ^ 2) := by
  unfold angWord
  simp only [Fin.sum_univ_two,off_fst_zero,off_fst_one,off_snd_zero,off_snd_one,off_wt_zero,
    off_wt_one]
  simp only [pnum,tt,p02,p03,p12,p13,kr_self,kr_01,kr_02,kr_03,kr_10,kr_12,kr_13,
    kr_20,kr_21,kr_23,kr_30,kr_31,kr_32,normSq,Fin.sum_univ_four]
  ring

/-! ## Section 4. The limits of the two kernels -/

/-- **THE LIMIT OF THE KERNEL OF TWO PSEUDOSCALAR FIELDS**: `|x|⁸` times the kernel tends to
`-1 / (4 π⁴)` along the cofinite filter of `ℤ⁴`. -/
theorem tendsto_pseudoKernel :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * wordKernel pseudoWord pseudoWord x) cofinite
      (𝓝 (-1 / (4 * π ^ 4))) := by
  have h1 := (tendsto_wordKernel pseudoWord pseudoWord).add_const (-1 / (4 * π ^ 4))
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_one_le_normSq] with x hx
  have hQ : normSq x ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  have hd : (4 * π ^ 2 * normSq x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (by positivity) hQ)
  have hd2 : (4 * π ^ 4 : ℝ) ≠ 0 := by positivity
  have e : 3072 * (-(1 / 768) * normSq x ^ 2) / (4 * π ^ 2 * normSq x) ^ 2 =
      -1 / (4 * π ^ 4) := by
    rw [div_eq_div_iff hd hd2]
    ring
  rw [angWord_pseudo,e]
  ring

/-- The limit of `|x|⁸` times the kernel of two components `(0, 1)` of the stress field. -/
def offLimit (x : SiteZ4) : ℝ :=
  3 * (normSq x ^ 2 - 2 * normSq x * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) +
    8 * (x 0 : ℝ) ^ 2 * (x 1 : ℝ) ^ 2) / (8 * π ^ 4 * normSq x ^ 2)

/-- **THE LIMIT OF THE KERNEL OF TWO COMPONENTS `(0, 1)` OF THE STRESS FIELD**: along the
cofinite filter of `ℤ⁴`, `|x|⁸` times the kernel less `offLimit x` tends to `0`. -/
theorem tendsto_offKernel :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * wordKernel offWord offWord x - offLimit x)
      cofinite (𝓝 0) := by
  have key : ∀ x : SiteZ4, normSq x ^ 4 * wordKernel offWord offWord x -
      3072 * angWord offWord offWord x / (4 * π ^ 2 * normSq x) ^ 2 =
      normSq x ^ 4 * wordKernel offWord offWord x - offLimit x := fun x ↦ by
    rw [angWord_off]
    unfold offLimit
    ring
  exact (tendsto_wordKernel offWord offWord).congr key

/-- On the axis `0` the limit is `-3 / (8 π⁴)`. -/
theorem offLimit_ax {n : ℤ} (hn : n ≠ 0) : offLimit (ax n) = -3 / (8 * π ^ 4) := by
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hπ : (8 * π ^ 4 : ℝ) ≠ 0 := by positivity
  have h1 : ax n 1 = 0 := ite_eq_right (by decide)
  unfold offLimit
  rw [normSq_ax,ax_zero,h1,Int.cast_zero,
    div_eq_div_iff (mul_ne_zero hπ (pow_ne_zero 2 (pow_ne_zero 2 hn0))) hπ]
  ring

/-- The squares of the first two coordinates are at most the square of the norm. -/
theorem two_sq_le_normSq (x : SiteZ4) : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 ≤ normSq x := by
  unfold normSq
  rw [Fin.sum_univ_four]
  linarith only [sq_nonneg (x 2 : ℝ),sq_nonneg (x 3 : ℝ)]

/-- The polynomial of the limit in the cone round the axis `0`. -/
theorem off_angle_cone {Q a b : ℝ} (hQ : 0 ≤ Q) (hab : a + b ≤ Q) (hc : 15 * Q ≤ 16 * a) :
    Q ^ 2 - 2 * Q * (a + b) + 8 * a * b ≤ -(Q ^ 2 / 2) := by
  have h1 : 0 ≤ (Q - a - b) * (8 * a - 2 * Q) :=
    mul_nonneg (by linarith only [hab]) (by linarith only [hc,hQ])
  have h2 : 0 ≤ (16 * a - 15 * Q) * (16 * a - Q) :=
    mul_nonneg (by linarith only [hc]) (by linarith only [hc,hQ])
  nlinarith only [h1,h2,sq_nonneg Q]

/-- In the cone `15 |x|² ≤ 16 x₀²` the limit is at most `-3 / (16 π⁴)`. -/
theorem offLimit_cone {x : SiteZ4} (hQ : 0 < normSq x)
    (hc : 15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2) : offLimit x ≤ -3 / (16 * π ^ 4) := by
  have hP := off_angle_cone hQ.le (two_sq_le_normSq x) hc
  have hQ2 : (0 : ℝ) < normSq x ^ 2 := pow_pos hQ 2
  have h1 : (normSq x ^ 2 - 2 * normSq x * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) +
      8 * (x 0 : ℝ) ^ 2 * (x 1 : ℝ) ^ 2) / normSq x ^ 2 ≤ -(1 / 2) := by
    rw [div_le_iff₀ hQ2]
    linarith only [hP]
  have e : offLimit x = 3 / (8 * π ^ 4) *
      ((normSq x ^ 2 - 2 * normSq x * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) +
        8 * (x 0 : ℝ) ^ 2 * (x 1 : ℝ) ^ 2) / normSq x ^ 2) := by
    unfold offLimit
    ring
  have h3 : (0 : ℝ) ≤ 3 / (8 * π ^ 4) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have e2 : (3 / (8 * π ^ 4) : ℝ) * -(1 / 2) = -3 / (16 * π ^ 4) := by ring
  rw [e]
  linarith only [h4,e2]

/-! ## Section 5. From the window and the limit to the law at the scale of the lattice -/

/-- **From a pair on the power window and the limit of its kernel to the law at the scale of
the lattice.** -/
theorem law_of_window {Kf Lf : SiteZ4 → ℝ} {C₀ : ℝ}
    (hlim : Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * Kf x - Lf x) cofinite (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ {t : ℕ}, T₀ ≤ t → ∀ {x : SiteZ4}, t ≤ infNormZ4 x →
      infNormZ4 x + 1 ≤ 8 * t → ∀ {V : ℝ}, (t : ℝ) ^ 18 * |V - Kf x| ≤ C₀ →
        |normSq x ^ 4 * V - Lf x| ≤ ε := by
  have hk := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx ↦ Finset.le_sup hx⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 ^ 4 * C₀ := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (K + 1) (max 2 T₁), le_max_of_le_right (le_max_left 2 T₁), ?_⟩
  intro t ht x hxt hx8 V hV
  have ht2 : 2 ≤ t := (le_max_of_le_right (le_max_left 2 T₁)).trans ht
  have htK : K + 1 ≤ t := (le_max_left _ _).trans ht
  have htT : T₁ ≤ t := (le_max_of_le_right (le_max_right 2 T₁)).trans ht
  have htr : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith only [htr]
  have hxk : dist (normSq x ^ 4 * Kf x - Lf x) 0 < ε / 2 := by
    by_contra hcon
    have h1 := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq,sub_zero] at hxk
  have hN : (infNormZ4 x : ℝ) ≤ 8 * (t : ℝ) := by
    have h1 : infNormZ4 x ≤ 8 * t := by omega
    exact_mod_cast h1
  have h4 := normSq_le x
  have h5 : (infNormZ4 x : ℝ) ^ 2 ≤ (8 * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hQ : normSq x ≤ 256 * (t : ℝ) ^ 2 := by nlinarith only [h4,h5]
  have hQ4 : normSq x ^ 4 ≤ 256 ^ 4 * (t : ℝ) ^ 8 := by
    have h7 := pow_le_pow_left₀ (normSq_nonneg x) hQ 4
    calc normSq x ^ 4 ≤ (256 * (t : ℝ) ^ 2) ^ 4 := h7
      _ = 256 ^ 4 * (t : ℝ) ^ 8 := by ring
  have ht18 : (0 : ℝ) < (t : ℝ) ^ 18 := pow_pos ht0 18
  have ht10 : (0 : ℝ) < (t : ℝ) ^ 10 := pow_pos ht0 10
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |V - Kf x| := ⟨_, rfl⟩
  rw [← hD] at hV
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact abs_nonneg _
  have hd : D ≤ C₀ / (t : ℝ) ^ 18 := by
    rw [le_div_iff₀ ht18,mul_comm D]
    exact hV
  have h1 : normSq x ^ 4 * D ≤ C / (t : ℝ) ^ 10 := by
    have h8 : normSq x ^ 4 * D ≤ 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) :=
      mul_le_mul hQ4 hd hD0 (by positivity)
    have h9 : 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) = C / (t : ℝ) ^ 10 := by
      rw [eq_div_iff ht10.ne',hC]
      calc 256 ^ 4 * (t : ℝ) ^ 8 * (C₀ / (t : ℝ) ^ 18) * (t : ℝ) ^ 10
          = 256 ^ 4 * (C₀ / (t : ℝ) ^ 18 * (t : ℝ) ^ 18) := by ring
        _ = 256 ^ 4 * C₀ := by rw [div_mul_cancel₀ _ ht18.ne']
    rw [h9] at h8
    exact h8
  have h2 : C / (t : ℝ) ^ 10 ≤ ε / 2 := by
    rw [div_le_iff₀ ht10]
    have h3 : 2 * C / ε < (t : ℝ) := hT₁.trans_le (by exact_mod_cast htT)
    rw [div_lt_iff₀ hε] at h3
    have h6 : (t : ℝ) ≤ (t : ℝ) ^ 10 :=
      le_self_pow₀ (by linarith only [htr]) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hε.le
    linarith only [h3,h7]
  have e : normSq x ^ 4 * V - Lf x =
      normSq x ^ 4 * (V - Kf x) + (normSq x ^ 4 * Kf x - Lf x) := by ring
  rw [e]
  have h3 := abs_add_le (normSq x ^ 4 * (V - Kf x)) (normSq x ^ 4 * Kf x - Lf x)
  have h10 : |normSq x ^ 4 * (V - Kf x)| = normSq x ^ 4 * D := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4),hD]
  linarith only [h3,h10,h1,h2,hxk]

/-! ## Section 6. The two laws at the scale of the lattice -/

/-- The covariance under Wilson's mean is symmetric. -/
theorem wCov_comm {M : ℕ} [NeZero M] (β : ℝ) (F H : (Link4D (cube4 M) → G₂) → ℝ) :
    wCov χ β (cube4 M) F H = wCov χ β (cube4 M) H F := by
  have e : (fun U ↦ F U * H U) = fun U ↦ H U * F U := funext fun U ↦ mul_comm _ _
  unfold wCov
  rw [e,mul_comm (ymExpect4D G₂ χ β (cube4 M) F)]

/-- **THE LAW OF TWO PSEUDOSCALAR FIELDS OF SU(2) AT THE SCALE OF THE LATTICE.** For every
`ε > 0` there is `T₀` such that for `t ≥ T₀`, an even side `M = 2 m ≥ 16 t³⁶`, `β ≥ t³⁰⁰`,
every site `z` and every displacement `x` with `t ≤ |x|_∞ ≤ 8 t - 1`: `|x|⁸ β²` times the
covariance of the pseudoscalar fields at `z` and `z + x` is within `ε` of `-1 / (4 π⁴)`. -/
theorem su2_pseudoscalar_pair_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqDualPseudoscalarField χ z)
              (plaqDualPseudoscalarField χ (atSite z x))) - -1 / (4 * π ^ 4)| ≤ ε := by
  have hlim : Tendsto (fun x : SiteZ4 ↦
      normSq x ^ 4 * wordKernel pseudoWord pseudoWord x - -1 / (4 * π ^ 4)) cofinite
      (𝓝 0) := by
    have h := tendsto_pseudoKernel.sub_const (-1 / (4 * π ^ 4))
    rwa [sub_self] at h
  obtain ⟨T₀, hT₂, hT⟩ := law_of_window (C₀ := bilPairCost 1 6 1 / 16) hlim hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := all_pseudoscalar_pairs he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

/-- **THE LAW OF TWO COMPONENTS `(0, 1)` OF THE STRESS FIELD OF SU(2) AT THE SCALE OF THE
LATTICE.** Under the same conditions `|x|⁸ β²` times the covariance of the components at `z`
and `z + x` is within `ε` of `offLimit x`. -/
theorem su2_offdiag_pair_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 1 z)
              (plaqStressTensorField χ 0 1 (atSite z x))) - offLimit x| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := law_of_window (C₀ := bilPairCost 1 6 1 / 16) tendsto_offKernel hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := all_offdiag_pairs he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

/-- **The pair of two pseudoscalar fields of SU(2) is negative at the scale of the lattice**,
in every direction: `|x|⁸ β²` times the covariance is at most `-1 / (8 π⁴)`. -/
theorem su2_pseudoscalar_pair_neg :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqDualPseudoscalarField χ z)
            (plaqDualPseudoscalarField χ (atSite z x))) ≤ -1 / (8 * π ^ 4) := by
  have hpos : (0 : ℝ) < 1 / (8 * π ^ 4) := by positivity
  obtain ⟨T₀, hT⟩ := su2_pseudoscalar_pair_law hpos
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have h := abs_le.mp (hT he hm ht hM hb z hxt hx8)
  have e : (-1 / (4 * π ^ 4) : ℝ) + 1 / (8 * π ^ 4) = -1 / (8 * π ^ 4) := by ring
  linarith only [h.2,e]

/-- **The pair of two components `(0, 1)` of the stress field of SU(2) is negative at the
scale of the lattice in the cone round the axis `0`**: for `15 |x|² ≤ 16 x₀²`, `|x|⁸ β²` times
the covariance is at most `-3 / (32 π⁴)`. -/
theorem su2_offdiag_pair_cone :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2 →
            normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (plaqStressTensorField χ 0 1 z)
              (plaqStressTensorField χ 0 1 (atSite z x))) ≤ -3 / (32 * π ^ 4) := by
  have hpos : (0 : ℝ) < 3 / (32 * π ^ 4) := by positivity
  obtain ⟨T₀, hT⟩ := su2_offdiag_pair_law hpos
  refine ⟨max T₀ 1, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8 hcone
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have hQ : 0 < normSq x := normSq_pos_of_infNorm (ht1.trans hxt)
  have h := abs_le.mp (hT he hm ((le_max_left _ _).trans ht) hM hb z hxt hx8)
  have hl := offLimit_cone hQ hcone
  have e : (-3 / (16 * π ^ 4) : ℝ) + 3 / (32 * π ^ 4) = -3 / (32 * π ^ 4) := by ring
  linarith only [h.2,hl,e]

end

end Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
