/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairOfTwoCornerBilinearsOfSU2InOneChartAndTheLatticeProjection4D
import Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D

/-!
# The pair of two words of corner bilinears of SU(2) in one chart, with its kernel

Namespace `Aperanton.PairOfTwoWordsOfCornerBilinears4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) on an even torus; the covariance `wCov` of two functions under Wilson's
mean (root 2212) and the covariance `lawCov` under the law of the chart chain; the pseudoscalar
field `plaqDualPseudoscalarField` and the component `(0, 1)` of the stress field
`plaqStressTensorField` (root 383); the scaled corner bilinears `cornerBil` and the pair of two
of them in one chart (`bilinear_pair`, the module before this one); the entries `entry x q p`
of the lattice projection (root 1788).

## What it proves

* `lawCov_wsum`, `lawCov_smul`, `wCov_eq_lawCov`: the covariance of two weighted finite sums
  is the weighted double sum of the covariances; `wCov` of two continuous functions is
  `lawCov`.
* `Word`, `wordField`, `wordKernel`, `wordSize`: a word is a finite family of pairs of
  different planes with real weights; its field at a site is the sum over the sixteen corners
  of the unit cube and over the letters of the weight times the scaled corner bilinear; the
  kernel of two words is twelve times the double sum of the products of the weights times
  `pairEntries`, the two products of two entries of the lattice projection.
* `word_pair`: THE PAIR OF TWO WORDS IN ONE CHART.

      |lawCov (wordField w at x) (wordField w' at 0) - wordKernel w w' x| ≤
        wordSize w * wordSize w' * bilPairCost β r K.

* `pseudo_field`, `off_field`: `β` times the pseudoscalar field is the field of the word
  `pseudoWord` (the planes `(01, 23)`, `(02, 13)`, `(03, 12)`, the weights `1 / 192`,
  `-1 / 192`, `1 / 192`); `β` times the component `(0, 1)` of the stress field is the field of
  the word `offWord` (the planes `(02, 12)`, `(03, 13)`, the weights `1 / 128`).
* `pseudoscalar_pair`, `offdiag_pair`: for the two fields at a site `z` and at the site
  displaced by `x`, `β²` times `wCov` is within `bilPairCost β r K / 16` of the kernel of the
  word with itself.

## The constants at the values their hypotheses force

`wordSize pseudoWord = wordSize offWord = 1 / 4` (sixteen corners, three letters of size
`1 / 192`, or two of size `1 / 128`), so the error of each of the two pairs is
`bilPairCost β r K / 16`. The kernels are sums of `256 · 9` and of `256 · 4` terms of size at
most `2 · 12 / 192²` and `2 · 12 / 128²`: at most `3 / 2` in size each.

## The controls

`pseudo_field` and `off_field` are identities of functions with no error, checked letter by
letter against the definitions of root 383: the two terms of the stress component in the
directions `0` and `1` of the sum over the third direction vanish (`orientedCornerPlaq_self`).
A word with one letter and one corner would be `bilinear_pair`.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42, the floors of the reflected two-point
functions of the pseudoscalar field and of the component `(0, 1)` of the stress field. Here the
pair of each field in one chart is its kernel up to `bilPairCost β r K / 16`. It concludes no
clause of the tower statement.
-/

namespace Aperanton.PairOfTwoWordsOfCornerBilinears4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.GaugeCurvatureDualAndStress4D
  (curvBilinear orientedCornerPlaq orientedCornerPlaq_self curvBilinear_one_left
    curvBilinear_one_right cornerDualDensity plaqDualPseudoscalarField plaqStressTensorField
    continuous_plaqDualPseudoscalarField continuous_plaqStressTensorField)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
  (p01 p02 p03 p12 p13 p23)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r d K m : ℕ} {β : ℝ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N

/-! ## Section 1. The covariance of weighted finite sums -/

/-- **The covariance of two weighted finite sums** is the weighted double sum of the
covariances. -/
theorem lawCov_wsum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → ℝ) (e : κ → ℝ)
    {F : ι → Ω → ℝ} {H : κ → Ω → ℝ} (hF : ∀ a, Continuous (F a))
    (hH : ∀ b, Continuous (H b)) :
    lawCov β (fun U ↦ ∑ a ∈ s, c a * F a U) (fun U ↦ ∑ b ∈ t, e b * H b U) =
      ∑ a ∈ s, ∑ b ∈ t, c a * e b * lawCov β (F a) (H b) := by
  have hm₁ : mean β (fun U ↦ ∑ a ∈ s, c a * F a U) = ∑ a ∈ s, c a * mean β (F a) := by
    change (∫ U, ∑ a ∈ s, c a * F a U ∂law M β) = _
    rw [integral_finsetSum _ fun a _ ↦ (integrable β (hF a)).const_mul (c a)]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  have hm₂ : mean β (fun U ↦ ∑ b ∈ t, e b * H b U) = ∑ b ∈ t, e b * mean β (H b) := by
    change (∫ U, ∑ b ∈ t, e b * H b U ∂law M β) = _
    rw [integral_finsetSum _ fun b _ ↦ (integrable β (hH b)).const_mul (e b)]
    exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  have hi (a : ι) (b : κ) :
      Integrable (fun U ↦ c a * e b * (F a U * H b U)) (law M β) :=
    (integrable β ((hF a).mul (hH b))).const_mul _
  have hd : dot β (fun U ↦ ∑ a ∈ s, c a * F a U) (fun U ↦ ∑ b ∈ t, e b * H b U) =
      ∑ a ∈ s, ∑ b ∈ t, c a * e b * dot β (F a) (H b) := by
    have hp : (fun U ↦ (∑ a ∈ s, c a * F a U) * ∑ b ∈ t, e b * H b U) =
        fun U ↦ ∑ a ∈ s, ∑ b ∈ t, c a * e b * (F a U * H b U) := by
      funext U
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    change (∫ U, (∑ a ∈ s, c a * F a U) * ∑ b ∈ t, e b * H b U ∂law M β) = _
    rw [hp,integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hi a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul]
    rfl
  unfold lawCov
  rw [hd,hm₁,hm₂,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The covariance of two multiples. -/
theorem lawCov_smul (c e : ℝ) {F H : Ω → ℝ} (hF : Continuous F) (hH : Continuous H) :
    lawCov β (fun U ↦ c * F U) (fun U ↦ e * H U) = c * e * lawCov β F H := by
  have h := lawCov_wsum (β := β) ({()} : Finset Unit) ({()} : Finset Unit) (fun _ ↦ c)
    (fun _ ↦ e) (F := fun _ ↦ F) (H := fun _ ↦ H) (fun _ ↦ hF) (fun _ ↦ hH)
  simpa only [Finset.sum_singleton] using h

/-- The covariance under Wilson's mean of two continuous functions is the covariance under
the law of the chart chain. -/
theorem wCov_eq_lawCov {X Y : Ω → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    wCov χ β N X Y = lawCov β X Y := by
  have hXY : Continuous (fun U : Ω ↦ X U * Y U) := hX.mul hY
  have e₁ : dot β X Y = ymExpect4D G₂ χ β N (fun U ↦ X U * Y U) := full β hXY
  have e₂ : mean β X = ymExpect4D G₂ χ β N X := full β hX
  have e₃ : mean β Y = ymExpect4D G₂ χ β N Y := full β hY
  unfold lawCov wCov
  rw [e₁,e₂,e₃]

/-! ## Section 2. Words of corner bilinears, their fields and the kernel of a pair -/

/-- A word of corner bilinears: finitely many pairs of different planes with real weights. -/
structure Word (κ : Type) where
  /-- The first plane of a letter. -/
  fst : κ → Plane
  /-- The second plane of a letter. -/
  snd : κ → Plane
  /-- The weight of a letter. -/
  wt : κ → ℝ
  /-- The two planes of a letter differ. -/
  ne : ∀ k, snd k ≠ fst k

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The field of a word at a site: the sum over the sixteen corners of the unit cube and over
the letters of the weight times the scaled corner bilinear. -/
def wordField (β : ℝ) (w : Word κ) (y : S) (U : Ω) : ℝ :=
  ∑ a : (Fin 4 → Bool) × κ, w.wt a.2 * cornerBil β y a.1 (w.fst a.2) (w.snd a.2) U

omit [NeZero M] in
theorem continuous_wordField (β : ℝ) (w : Word κ) (y : S) :
    Continuous (wordField β w y) := by
  change Continuous (fun U : Ω ↦ ∑ a : (Fin 4 → Bool) × κ,
    w.wt a.2 * cornerBil β y a.1 (w.fst a.2) (w.snd a.2) U)
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (cornerBil_cont β y a.1 _ _)

/-- The two products of two entries of the lattice projection for a letter at a corner of the
cube at the displacement `x` and a letter at a corner of the cube at the origin. -/
def pairEntries (w : Word κ) (w' : Word κ') (x : SiteZ4) (a : (Fin 4 → Bool) × κ)
    (b : (Fin 4 → Bool) × κ') : ℝ :=
  entry x (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.snd a.2)) *
      entry x (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.fst a.2)) +
    entry x (cornerFace b.1 (w'.fst b.2)) (cornerFace a.1 (w.fst a.2)) *
      entry x (cornerFace b.1 (w'.snd b.2)) (cornerFace a.1 (w.snd a.2))

/-- The kernel of the pair of two words. -/
def wordKernel (w : Word κ) (w' : Word κ') (x : SiteZ4) : ℝ :=
  12 * ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
    w.wt a.2 * w'.wt b.2 * pairEntries w w' x a b

/-- The size of a word: the sum over the corners and the letters of the sizes of the
weights. -/
def wordSize (w : Word κ) : ℝ := ∑ a : (Fin 4 → Bool) × κ, |w.wt a.2|

theorem wordSize_nonneg (w : Word κ) : 0 ≤ wordSize w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem wordSize_eq (w : Word κ) : wordSize w = 16 * ∑ k, |w.wt k| := by
  unfold wordSize
  rw [Fintype.sum_prod_type' (f := fun (_ : Fin 4 → Bool) (k : κ) ↦ |w.wt k|),
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- **The pair of two words of corner bilinears in one chart.** -/
theorem word_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (w : Word κ) (w' : Word κ') :
    |lawCov β (wordField β w (atSite z x)) (wordField β w' z) - wordKernel w w' x| ≤
      wordSize w * wordSize w' * bilPairCost β r K := by
  have e₁ : lawCov β (wordField β w (atSite z x)) (wordField β w' z) =
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        lawCov β (cornerBil β (atSite z x) a.1 (w.fst a.2) (w.snd a.2))
          (cornerBil β z b.1 (w'.fst b.2) (w'.snd b.2)) :=
    lawCov_wsum (β := β) Finset.univ Finset.univ (fun a : (Fin 4 → Bool) × κ ↦ w.wt a.2)
      (fun b : (Fin 4 → Bool) × κ' ↦ w'.wt b.2)
      (F := fun a ↦ cornerBil β (atSite z x) a.1 (w.fst a.2) (w.snd a.2))
      (H := fun b ↦ cornerBil β z b.1 (w'.fst b.2) (w'.snd b.2))
      (fun a ↦ cornerBil_cont β _ a.1 _ _) (fun b ↦ cornerBil_cont β _ b.1 _ _)
  have e₂ : lawCov β (wordField β w (atSite z x)) (wordField β w' z) - wordKernel w w' x =
      ∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ', w.wt a.2 * w'.wt b.2 *
        (lawCov β (cornerBil β (atSite z x) a.1 (w.fst a.2) (w.snd a.2))
          (cornerBil β z b.1 (w'.fst b.2) (w'.snd b.2)) - 12 * pairEntries w w' x a b) := by
    rw [e₁]
    unfold wordKernel
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h₁ (a : (Fin 4 → Bool) × κ) (b : (Fin 4 → Bool) × κ') :
      |w.wt a.2 * w'.wt b.2 *
        (lawCov β (cornerBil β (atSite z x) a.1 (w.fst a.2) (w.snd a.2))
          (cornerBil β z b.1 (w'.fst b.2) (w'.snd b.2)) - 12 * pairEntries w w' x a b)| ≤
      |w.wt a.2| * |w'.wt b.2| * bilPairCost β r K := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (bilinear_pair he hm hb hM hK hr ht z hx a.1 b.1 (w.ne a.2) (w'.ne b.2))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have e₃ : (∑ a : (Fin 4 → Bool) × κ, ∑ b : (Fin 4 → Bool) × κ',
      |w.wt a.2| * |w'.wt b.2| * bilPairCost β r K) =
      wordSize w * wordSize w' * bilPairCost β r K := by
    unfold wordSize
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
  rw [e₂]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ h₁ a b)).trans_eq e₃)

/-! ## Section 3. The pseudoscalar field and the component `(0, 1)` of the stress field -/

/-- The value of the character of SU(2) at the unit. -/
theorem chi_one : χ (1 : G₂) = 2 :=
  (Aperanton.CarrierSmallBallRate4D.charPlaq_one_dim su2FundRep).trans (by norm_num)

/-- The word of the pseudoscalar field: the three pairs of complementary planes with the signs
`+`, `-`, `+`, over `96 χ 1 = 192`. -/
def pseudoWord : Word (Fin 3) where
  fst := ![p01, p02, p03]
  snd := ![p23, p13, p12]
  wt := ![1 / 192, -(1 / 192), 1 / 192]
  ne := by decide

/-- The word of the component `(0, 1)` of the stress field: the two pairs of planes through
the third direction, over `64 χ 1 = 128`. -/
def offWord : Word (Fin 2) where
  fst := ![p02, p03]
  snd := ![p12, p13]
  wt := ![1 / 128, 1 / 128]
  ne := by decide

omit [NeZero M] in
/-- **`β` times the pseudoscalar field of SU(2) is the field of its word.** -/
theorem pseudo_field (β : ℝ) (y : S) (U : Ω) :
    β * plaqDualPseudoscalarField χ y U = wordField β pseudoWord y U := by
  have hε (ε : Fin 4 → Bool) : (∑ k : Fin 3, pseudoWord.wt k *
      cornerBil β y ε (pseudoWord.fst k) (pseudoWord.snd k) U) =
      β * cornerDualDensity χ U y ε / 192 := by
    rw [Fin.sum_univ_three]
    change 1 / 192 * (β * curvBilinear χ (orientedCornerPlaq U y ε 0 1)
        (orientedCornerPlaq U y ε 2 3)) +
      -(1 / 192) * (β * curvBilinear χ (orientedCornerPlaq U y ε 0 2)
        (orientedCornerPlaq U y ε 1 3)) +
      1 / 192 * (β * curvBilinear χ (orientedCornerPlaq U y ε 0 3)
        (orientedCornerPlaq U y ε 1 2)) = _
    unfold cornerDualDensity
    ring
  have hsum : (∑ ε : Fin 4 → Bool, β * cornerDualDensity χ U y ε / 192) =
      β * (∑ ε : Fin 4 → Bool, cornerDualDensity χ U y ε) / 192 := by
    rw [← Finset.sum_div,← Finset.mul_sum]
  unfold wordField plaqDualPseudoscalarField
  rw [Fintype.sum_prod_type' (f := fun (ε : Fin 4 → Bool) (k : Fin 3) ↦
    pseudoWord.wt k * cornerBil β y ε (pseudoWord.fst k) (pseudoWord.snd k) U),chi_one]
  simp_rw [hε]
  rw [hsum]
  ring

omit [NeZero M] in
/-- **`β` times the component `(0, 1)` of the stress field of SU(2) is the field of its
word.** -/
theorem off_field (β : ℝ) (y : S) (U : Ω) :
    β * plaqStressTensorField χ 0 1 y U = wordField β offWord y U := by
  have hα (ε : Fin 4 → Bool) : (∑ α : Fin 4,
      curvBilinear χ (orientedCornerPlaq U y ε 0 α) (orientedCornerPlaq U y ε 1 α)) =
      curvBilinear χ (orientedCornerPlaq U y ε 0 2) (orientedCornerPlaq U y ε 1 2) +
        curvBilinear χ (orientedCornerPlaq U y ε 0 3) (orientedCornerPlaq U y ε 1 3) := by
    rw [Fin.sum_univ_four,orientedCornerPlaq_self,orientedCornerPlaq_self,
      curvBilinear_one_left,curvBilinear_one_right χ (charPlaq_inv G₂ su2FundRep),zero_add,
      zero_add]
  have hε (ε : Fin 4 → Bool) : (∑ k : Fin 2, offWord.wt k *
      cornerBil β y ε (offWord.fst k) (offWord.snd k) U) =
      β * (∑ α : Fin 4, curvBilinear χ (orientedCornerPlaq U y ε 0 α)
        (orientedCornerPlaq U y ε 1 α)) / 128 := by
    rw [Fin.sum_univ_two,hα]
    change 1 / 128 * (β * curvBilinear χ (orientedCornerPlaq U y ε 0 2)
        (orientedCornerPlaq U y ε 1 2)) +
      1 / 128 * (β * curvBilinear χ (orientedCornerPlaq U y ε 0 3)
        (orientedCornerPlaq U y ε 1 3)) = _
    ring
  have hsum : (∑ ε : Fin 4 → Bool, β * (∑ α : Fin 4,
      curvBilinear χ (orientedCornerPlaq U y ε 0 α) (orientedCornerPlaq U y ε 1 α)) / 128) =
      β * (∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
        curvBilinear χ (orientedCornerPlaq U y ε 0 α) (orientedCornerPlaq U y ε 1 α)) / 128 := by
    rw [← Finset.sum_div,← Finset.mul_sum]
  unfold wordField plaqStressTensorField
  rw [ite_eq_right (by decide : (0 : Fin 4) ≠ 1),
    Fintype.sum_prod_type' (f := fun (ε : Fin 4 → Bool) (k : Fin 2) ↦
      offWord.wt k * cornerBil β y ε (offWord.fst k) (offWord.snd k) U),chi_one]
  simp_rw [hε]
  rw [hsum]
  ring

theorem pseudo_size : wordSize pseudoWord = 1 / 4 := by
  rw [wordSize_eq,Fin.sum_univ_three]
  change 16 * (|(1 / 192 : ℝ)| + |(-(1 / 192) : ℝ)| + |(1 / 192 : ℝ)|) = 1 / 4
  rw [abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  norm_num

theorem off_size : wordSize offWord = 1 / 4 := by
  rw [wordSize_eq,Fin.sum_univ_two]
  change 16 * (|(1 / 128 : ℝ)| + |(1 / 128 : ℝ)|) = 1 / 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128)]
  norm_num

/-! ## Section 4. The pair of two pseudoscalar fields and of two stress components -/

/-- `β²` times the covariance under Wilson's mean of two continuous functions whose multiples
by `β` are the fields of two words. -/
theorem sq_wCov_eq {X Y : Ω → ℝ} (hX : Continuous X) (hY : Continuous Y) (w : Word κ)
    (w' : Word κ') (y y' : S) (eX : ∀ U, β * X U = wordField β w y U)
    (eY : ∀ U, β * Y U = wordField β w' y' U) :
    β ^ 2 * wCov χ β N X Y = lawCov β (wordField β w y) (wordField β w' y') := by
  have f₁ : wordField β w y = fun U ↦ β * X U := funext fun U ↦ (eX U).symm
  have f₂ : wordField β w' y' = fun U ↦ β * Y U := funext fun U ↦ (eY U).symm
  rw [wCov_eq_lawCov hX hY,f₁,f₂,lawCov_smul β β hX hY]
  ring

/-- **The pair of two pseudoscalar fields of SU(2) in one chart.** -/
theorem pseudoscalar_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) :
    |β ^ 2 * wCov χ β N (plaqDualPseudoscalarField χ (atSite z x))
        (plaqDualPseudoscalarField χ z) - wordKernel pseudoWord pseudoWord x| ≤
      bilPairCost β r K / 16 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hX : Continuous (plaqDualPseudoscalarField χ (atSite z x)) :=
    continuous_plaqDualPseudoscalarField hc (atSite z x)
  have hY : Continuous (plaqDualPseudoscalarField χ z) :=
    continuous_plaqDualPseudoscalarField hc z
  rw [sq_wCov_eq hX hY pseudoWord pseudoWord (atSite z x) z
    (fun U ↦ pseudo_field β _ U) (fun U ↦ pseudo_field β _ U)]
  refine (word_pair he hm hb hM hK hr ht z hx pseudoWord pseudoWord).trans (le_of_eq ?_)
  rw [pseudo_size]
  ring

/-- **The pair of two components `(0, 1)` of the stress field of SU(2) in one chart.** -/
theorem offdiag_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) :
    |β ^ 2 * wCov χ β N (plaqStressTensorField χ 0 1 (atSite z x))
        (plaqStressTensorField χ 0 1 z) - wordKernel offWord offWord x| ≤
      bilPairCost β r K / 16 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hX : Continuous (plaqStressTensorField χ 0 1 (atSite z x)) :=
    continuous_plaqStressTensorField hc 0 1 (atSite z x)
  have hY : Continuous (plaqStressTensorField χ 0 1 z) :=
    continuous_plaqStressTensorField hc 0 1 z
  rw [sq_wCov_eq hX hY offWord offWord (atSite z x) z
    (fun U ↦ off_field β _ U) (fun U ↦ off_field β _ U)]
  refine (word_pair he hm hb hM hK hr ht z hx offWord offWord).trans (le_of_eq ?_)
  rw [off_size]
  ring

end

end Aperanton.PairOfTwoWordsOfCornerBilinears4D
