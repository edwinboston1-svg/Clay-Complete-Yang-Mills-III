/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponentOfSU2AtTheScaleOfTheLattice4D
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# The law of the difference of two curvature components of SU(2) at the scale of the lattice

Namespace `Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law of SU(2) on an even torus through `wCov` (root 2212); the curvature product
`latticeCurvQuadRaw` of two oriented plaquettes at a site (root 391) and the difference
`ivfsWeylCurvDiff R x U = latticeCurvQuadRaw R 0 1 2 3 x U - latticeCurvQuadRaw R 0 2 3 1 x U`
(root 759), the third of the three fields whose reflected pairs the library asks a floor of;
the corner bilinears `cornerBil` and their pair in one chart (root 2517); the words of root
2521, the power window of root 2522 and the passage from a window to a law of root 2523.

## What it proves

* `curvQuadRaw_eq_bilinear`: for every continuous unitary representation `R` of a group, every
  four directions and every site, `latticeCurvQuadRaw R i j k l y U` is twice the bilinear
  `curvBilinear` of the character of `R` at the two oriented plaquettes `(i, j)` and `(k, l)`
  of the site. No hypothesis.
* `corner_false`: for `μ < ν` the corner plaquette of the planes `(μ, ν)` at the corner of the
  unit cube with every sign false is the oriented plaquette of the site.
* `diff_eq`, `diff_field`: for SU(2) the difference is
  `2 curvBilinear χ P₀₁ P₂₃ + 2 curvBilinear χ P₀₂ P₁₃`, and `β` times it is the field
  `cornerWordField β c₀ diffWord` of the word `diffWord` (the letters `(01, 23)` and
  `(02, 13)`, each with the weight `2`) at the ONE corner `c₀` with every sign false.
* `cornerWordField`, `cornerWordKernel`, `cornerWord_pair`: the field of a word at one corner
  of the unit cube and the pair of two such fields in one chart: the covariance of the fields
  at `z + x` and at `z` is `cornerWordKernel ε ε' w w' x` within
  `letterSize w * letterSize w' * bilPairCost β r K`. The fields of root 2521 are the sums of
  these over the sixteen corners.
* `diff_pair`, `all_cornerWord_pairs`, `all_diff_pairs`: the pair of two differences in one
  chart, within `16 bilPairCost β r K`, and on the power window: `t¹⁸` times the error is at
  most `16 bilPairCost 1 6 1`.
* `tendsto_cornerWordKernel`: `|x|⁸` times the kernel of two words at two corners, less
  `12 angWord w w' x / (4 π² |x|²)²`, tends to `0` along the cofinite filter of `ℤ⁴`, the same
  for every pair of corners.
* `angWord_diff`: THE ANGULAR SUM. For every site `x`:
  `angWord diffWord diffWord x = 1024 (x₀² x₃² + x₁² x₂²) - 128 ((x₀² + x₃²)² + (x₁² + x₂²)²)`.
* `diffLimit`, `tendsto_diffKernel`: `|x|⁸` times the kernel of two differences less
  `diffLimit x = 3 (256 (x₀² x₃² + x₁² x₂²) - 32 ((x₀² + x₃²)² + (x₁² + x₂²)²)) / (π⁴ |x|⁴)`
  tends to `0`. `diff_angle_cone`, `diffLimit_cone`: in the cone `15 |x|² ≤ 16 x₀²` the limit
  is at most `-51 / π⁴`.
* `su2_curvDiff_pair_law`: THE LAW AT THE SCALE OF THE LATTICE. For every `ε > 0` there is `T₀`
  such that for `t ≥ T₀`, an even side `M ≥ 16 t³⁶`, `β ≥ t³⁰⁰`, every site `z` and every
  displacement `x` with `t ≤ |x|_∞ ≤ 8 t - 1`:

      | |x|⁸ β² wCov (D z) (D (z + x)) - diffLimit x | ≤ ε,    D = ivfsWeylCurvDiff su2FundRep.

* `su2_curvDiff_pair_cone`: under the same conditions, in the cone `15 |x|² ≤ 16 x₀²`,
  `|x|⁸ β² wCov (D z) (D (z + x)) ≤ -48 / π⁴`.

## The constants at the values their hypotheses force

On the axis `0` the limit is `-96 / π⁴`, about `-0.986`; the bound of the cone `-51 / π⁴` is
about `-0.524`; it is the value on the edge of the real cone at `x₃² = |x|² / 16`, `x₁ = x₂ = 0`:
`17 |x|⁴` plus the numerator is `-(15 a - s)(a - 15 s) - (b + c)(192 a - 64 s) - 64 (b - c)²`
with `a, b, c, e` the four squares and `s = b + c + e`. The field carries no normalisation: it
is the sum of two bilinears with the weight `2` at one corner, where the pseudoscalar field of
root 2523 is a mean over sixteen corners with the weights `1 / 192`; with `12` for the three
colours and the two pairings, `12 · 4 · (-32) / 16 = -96`. The limit is not the same in every
direction: on the diagonal `x₀ = x₃`, `x₁ = x₂ = 0` it is `+96 / π⁴`. `T₀` is not computed: it
is the first `t` past the finite set where the kernel is far from its limit and past
`2 · 256⁴ · 16 bilPairCost 1 6 1 / ε`.

## The controls

The desk check with exact integers at the `6561` sites of `[-4, 4]⁴`
(`proofplan_1219/hb/tower_1224/angular_weyl.cjs`) gave the angular sum, gave `0` for the mixed
sums of this word with the pseudoscalar word and with the word of the component `(0, 1)` of the
stress field, and gave `-17.83 |x|⁴` as the largest value of the numerator on the sites of the
cone. The pair is negative on the axis `0`, the sign that reflection positivity gives a field
that is odd under the reflection of the axis `0` (each letter has one plane through the axis
`0`). The cone cannot be dropped: the limit is positive on the diagonal named above. The
hypothesis `t ≤ |x|_∞` cannot be dropped: at `x = 0` the covariance is a variance and `|x|⁸` is
`0`.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: the first member of its conjunct 43, a state of a curvature channel
outside the span of the scalar, the pseudoscalar and the sixteen stress states in every limit
of the mixed correlators. Root 693 (`identityCover_weyl_excited_of_reflPair_diff_pos`) concludes
that member from a positive floor of the reflected pair of this difference at the rungs of the
schedule. Here the pair has its sign and its constant for Wilson's weight at the scale of the
lattice, on the power window, in the cone round the axis `0`. The floor is asked at separations
beyond the window; the carry of the pair through the levels is not in this text. It concludes
no clause of the tower statement.
-/

namespace Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D

open MeasureTheory Filter Topology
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
  (curvBilinear orientedCornerPlaq curvBilinear_inv_right
    orientedCornerPlaq_eq_conj_plaquetteHolonomy4D)
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (latticeCurvQuadRaw orientedPlaqHolonomy4D orientedPlaqHolonomy4D_swap_inv)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
  (p01 p02 p13 p23 pnum pim tt kr_self kr_01 kr_02 kr_03 kr_10 kr_12 kr_13 kr_20 kr_21 kr_23
    kr_30 kr_31 kr_32)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D
open Aperanton.PairOfTwoWordsOfCornerBilinears4D
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D (chart_sizes)
open Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D (bil_bound)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
  (tendsto_pairEntries pairPim angWord law_of_window wCov_comm)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open scoped Real

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "c₀" => (fun _ : Fin 4 ↦ false)

/-! ## Section 1. The curvature product of two plaquettes is twice their bilinear -/

/-- **The curvature product of two oriented plaquettes of a site is twice the bilinear of the
character at the two plaquettes**, for every continuous unitary representation. -/
theorem curvQuadRaw_eq_bilinear {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (i j k l : Fin 4) (y : Site4D N) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j k l y U =
      2 * curvBilinear (charPlaq G R) (orientedPlaqHolonomy4D U y i j)
        (orientedPlaqHolonomy4D U y k l) := by
  have hcp : ∀ z : G, charPlaq G R z = (Matrix.trace (R.ρ z)).re := fun _ ↦ rfl
  have hinv := charPlaq_inv G R
  have hcomm : ∀ a b : G, charPlaq G R (a * b) = charPlaq G R (b * a) := fun a b ↦ by
    rw [hcp,hcp,R.ρ_mul,R.ρ_mul,Matrix.trace_mul_comm]
  obtain ⟨A, hA⟩ : ∃ A : G, A = orientedPlaqHolonomy4D U y i j := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : G, B = orientedPlaqHolonomy4D U y k l := ⟨_, rfl⟩
  have e : ((R.ρ A - R.ρ A⁻¹) * (R.ρ B - R.ρ B⁻¹)).trace.re =
      charPlaq G R (A * B) - charPlaq G R (A * B⁻¹) - charPlaq G R (A⁻¹ * B) +
        charPlaq G R (A⁻¹ * B⁻¹) := by
    rw [hcp,hcp,hcp,hcp,R.ρ_mul,R.ρ_mul,R.ρ_mul,R.ρ_mul,sub_mul,mul_sub,mul_sub,
      Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,Complex.sub_re,
      Complex.sub_re]
    ring
  have e₁ : charPlaq G R (A * B⁻¹) = charPlaq G R (A⁻¹ * B) := by
    rw [← hinv (A * B⁻¹),mul_inv_rev,inv_inv,hcomm]
  have e₂ : charPlaq G R (A⁻¹ * B⁻¹) = charPlaq G R (A * B) := by
    rw [← hinv (A⁻¹ * B⁻¹),mul_inv_rev,inv_inv,inv_inv,hcomm]
  unfold latticeCurvQuadRaw curvBilinear
  rw [orientedPlaqHolonomy4D_swap_inv U y i j,orientedPlaqHolonomy4D_swap_inv U y k l,← hA,
    ← hB,e,e₁,e₂]
  ring

/-- **The corner plaquette at the corner with every sign false is the oriented plaquette of
the site**, for an ordered pair of directions. -/
theorem corner_false {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) (y : Site4D N)
    {μ ν : Fin 4} (h : μ < ν) :
    orientedCornerPlaq U y (fun _ : Fin 4 ↦ false) μ ν = orientedPlaqHolonomy4D U y μ ν := by
  have hf (i : Fin 4) : Function.update (fun _ : Fin 4 ↦ false) i false =
      (fun _ ↦ false) := by
    funext k
    by_cases hk : k = i <;> simp [hk]
  have hs : cubeShiftSite y (fun _ : Fin 4 ↦ false) = y := by
    funext k
    simp [cubeShiftSite_apply]
  have h0 := orientedCornerPlaq_eq_conj_plaquetteHolonomy4D U y (fun _ : Fin 4 ↦ false) h
  simp only [Bool.false_eq_true,↓reduceIte,hf,hs] at h0
  rw [h0]
  rfl

/-- **The difference of two curvature components of SU(2) as two bilinears** of oriented
plaquettes of the site. -/
theorem diff_eq {N : Fin 4 → ℕ} (y : Site4D N) (U : Link4D N → G₂) :
    ivfsWeylCurvDiff su2FundRep y U =
      2 * curvBilinear χ (orientedPlaqHolonomy4D U y 0 1) (orientedPlaqHolonomy4D U y 2 3) +
        2 * curvBilinear χ (orientedPlaqHolonomy4D U y 0 2)
          (orientedPlaqHolonomy4D U y 1 3) := by
  unfold ivfsWeylCurvDiff
  rw [curvQuadRaw_eq_bilinear,curvQuadRaw_eq_bilinear,
    orientedPlaqHolonomy4D_swap_inv U y 1 3,
    curvBilinear_inv_right χ (charPlaq_conj G₂ su2FundRep) (charPlaq_inv G₂ su2FundRep)]
  ring

/-! ## Section 2. The field of a word at one corner and the pair of two such fields -/

section Chart

variable {M : ℕ} [NeZero M] {r d K m : ℕ} {β : ℝ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The field of a word at one corner of the unit cube at a site: the sum over the letters of
the weight times the scaled corner bilinear at that corner. -/
def cornerWordField (β : ℝ) (ε : Fin 4 → Bool) (w : Word κ) (y : S) (U : Ω) : ℝ :=
  ∑ k : κ, w.wt k * cornerBil β y ε (w.fst k) (w.snd k) U

omit [NeZero M] in
theorem continuous_cornerWordField (β : ℝ) (ε : Fin 4 → Bool) (w : Word κ) (y : S) :
    Continuous (cornerWordField β ε w y) := by
  change Continuous (fun U : Ω ↦ ∑ k : κ, w.wt k * cornerBil β y ε (w.fst k) (w.snd k) U)
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (cornerBil_cont β y ε _ _)

/-- The kernel of the pair of the fields of two words, each at one corner. -/
def cornerWordKernel (ε ε' : Fin 4 → Bool) (w : Word κ) (w' : Word κ') (x : SiteZ4) : ℝ :=
  12 * ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairEntries w w' x (ε, k) (ε', k')

/-- The sum of the sizes of the weights of the letters of a word. -/
def letterSize (w : Word κ) : ℝ := ∑ k : κ, |w.wt k|

theorem letterSize_nonneg (w : Word κ) : 0 ≤ letterSize w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **The pair of the fields of two words at two corners in one chart.** -/
theorem cornerWord_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) (ε ε' : Fin 4 → Bool) (w : Word κ)
    (w' : Word κ') :
    |lawCov β (cornerWordField β ε w (atSite z x)) (cornerWordField β ε' w' z) -
        cornerWordKernel ε ε' w w' x| ≤
      letterSize w * letterSize w' * bilPairCost β r K := by
  have e₁ : lawCov β (cornerWordField β ε w (atSite z x)) (cornerWordField β ε' w' z) =
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        lawCov β (cornerBil β (atSite z x) ε (w.fst k) (w.snd k))
          (cornerBil β z ε' (w'.fst k') (w'.snd k')) :=
    lawCov_wsum (β := β) Finset.univ Finset.univ (fun k : κ ↦ w.wt k)
      (fun k' : κ' ↦ w'.wt k')
      (F := fun k ↦ cornerBil β (atSite z x) ε (w.fst k) (w.snd k))
      (H := fun k' ↦ cornerBil β z ε' (w'.fst k') (w'.snd k'))
      (fun k ↦ cornerBil_cont β _ ε _ _) (fun k' ↦ cornerBil_cont β _ ε' _ _)
  have e₂ : lawCov β (cornerWordField β ε w (atSite z x)) (cornerWordField β ε' w' z) -
        cornerWordKernel ε ε' w w' x =
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (lawCov β (cornerBil β (atSite z x) ε (w.fst k) (w.snd k))
          (cornerBil β z ε' (w'.fst k') (w'.snd k')) -
            12 * pairEntries w w' x (ε, k) (ε', k')) := by
    rw [e₁]
    unfold cornerWordKernel
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k' _ ↦ by ring
  have h₁ (k : κ) (k' : κ') :
      |w.wt k * w'.wt k' *
        (lawCov β (cornerBil β (atSite z x) ε (w.fst k) (w.snd k))
          (cornerBil β z ε' (w'.fst k') (w'.snd k')) -
            12 * pairEntries w w' x (ε, k) (ε', k'))| ≤
      |w.wt k| * |w'.wt k'| * bilPairCost β r K := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (bilinear_pair he hm hb hM hK hr ht z hx ε ε' (w.ne k) (w'.ne k'))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have e₃ : (∑ k : κ, ∑ k' : κ', |w.wt k| * |w'.wt k'| * bilPairCost β r K) =
      letterSize w * letterSize w' * bilPairCost β r K := by
    unfold letterSize
    rw [Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  rw [e₂]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ ↦ h₁ k k')).trans_eq e₃)

/-- **The pair of the fields of two words at two corners on the power window.** -/
theorem all_cornerWord_pairs {t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) (ε ε' : Fin 4 → Bool) (w : Word κ) (w' : Word κ') :
    (t : ℝ) ^ 18 *
        |lawCov β (cornerWordField β ε w (atSite z x)) (cornerWordField β ε' w' z) -
          cornerWordKernel ε ε' w w' x| ≤
      letterSize w * letterSize w' * bilPairCost 1 6 1 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := cornerWord_pair he hm hp hw hk hr hc z (x := x) (by omega) ε ε' w w'
  have hs := bil_bound (show 1 ≤ t by omega) hb
  have hnn : 0 ≤ letterSize w * letterSize w' :=
    mul_nonneg (letterSize_nonneg w) (letterSize_nonneg w')
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs hnn

/-! ## Section 3. The difference of two curvature components as the field of a word -/

/-- The word of the difference of two curvature components: the pairs of planes `(01, 23)` and
`(02, 13)`, each with the weight `2`. -/
def diffWord : Word (Fin 2) where
  fst := ![p01, p02]
  snd := ![p23, p13]
  wt := ![2, 2]
  ne := by decide

omit [NeZero M] in
/-- **`β` times the difference of two curvature components of SU(2) is the field of its word
at the corner with every sign false.** -/
theorem diff_field (β : ℝ) (y : S) (U : Ω) :
    β * ivfsWeylCurvDiff su2FundRep y U = cornerWordField β c₀ diffWord y U := by
  unfold cornerWordField
  rw [Fin.sum_univ_two,diff_eq]
  change β * (2 * curvBilinear χ (orientedPlaqHolonomy4D U y 0 1)
        (orientedPlaqHolonomy4D U y 2 3) +
      2 * curvBilinear χ (orientedPlaqHolonomy4D U y 0 2)
        (orientedPlaqHolonomy4D U y 1 3)) =
    2 * (β * curvBilinear χ (orientedCornerPlaq U y c₀ 0 1)
        (orientedCornerPlaq U y c₀ 2 3)) +
      2 * (β * curvBilinear χ (orientedCornerPlaq U y c₀ 0 2)
        (orientedCornerPlaq U y c₀ 1 3))
  rw [corner_false U y (by decide : (0 : Fin 4) < 1),
    corner_false U y (by decide : (2 : Fin 4) < 3),
    corner_false U y (by decide : (0 : Fin 4) < 2),
    corner_false U y (by decide : (1 : Fin 4) < 3)]
  ring

omit [NeZero M] in
theorem continuous_diff (y : S) : Continuous (ivfsWeylCurvDiff su2FundRep y) := by
  have e : ivfsWeylCurvDiff su2FundRep y = cornerWordField 1 c₀ diffWord y :=
    funext fun U ↦ by rw [← diff_field 1 y U,one_mul]
  rw [e]
  exact continuous_cornerWordField 1 c₀ diffWord y

theorem diff_size : letterSize diffWord = 4 := by
  unfold letterSize
  rw [Fin.sum_univ_two]
  change |(2 : ℝ)| + |(2 : ℝ)| = 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- `β²` times the covariance under Wilson's mean of two continuous functions whose multiples
by `β` are two given functions. -/
theorem sq_wCov_fields {X Y : Ω → ℝ} (X' Y' : Ω → ℝ) (hX : Continuous X)
    (hY : Continuous Y) (eX : ∀ U, β * X U = X' U) (eY : ∀ U, β * Y U = Y' U) :
    β ^ 2 * wCov χ β N X Y = lawCov β X' Y' := by
  have f₁ : X' = fun U ↦ β * X U := funext fun U ↦ (eX U).symm
  have f₂ : Y' = fun U ↦ β * Y U := funext fun U ↦ (eY U).symm
  rw [wCov_eq_lawCov hX hY,f₁,f₂,lawCov_smul β β hX hY]
  ring

/-- **The pair of two differences of curvature components of SU(2) in one chart.** -/
theorem diff_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 2 * d) :
    |β ^ 2 * wCov χ β N (ivfsWeylCurvDiff su2FundRep (atSite z x))
        (ivfsWeylCurvDiff su2FundRep z) - cornerWordKernel c₀ c₀ diffWord diffWord x| ≤
      16 * bilPairCost β r K := by
  rw [sq_wCov_fields (cornerWordField β c₀ diffWord (atSite z x))
    (cornerWordField β c₀ diffWord z) (continuous_diff (atSite z x)) (continuous_diff z)
    (fun U ↦ diff_field β _ U) (fun U ↦ diff_field β _ U)]
  refine (cornerWord_pair he hm hb hM hK hr ht z hx c₀ c₀ diffWord diffWord).trans
    (le_of_eq ?_)
  rw [diff_size]
  ring

/-- **The pair of two differences of curvature components of SU(2) on the power window.** -/
theorem all_diff_pairs {t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 18 *
        |β ^ 2 * wCov χ β N (ivfsWeylCurvDiff su2FundRep (atSite z x))
          (ivfsWeylCurvDiff su2FundRep z) - cornerWordKernel c₀ c₀ diffWord diffWord x| ≤
      16 * bilPairCost 1 6 1 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := diff_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bil_bound (show 1 ≤ t by omega) hb) (by norm_num)

end Chart

/-! ## Section 4. The limit of the kernel of two words at two corners -/

section Limit

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- The sum over the letters of the limits, in the angular sum. -/
theorem sum_letters_pairPim (w : Word κ) (w' : Word κ') (x : SiteZ4) :
    ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k' =
      angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := by
  unfold angWord
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  unfold pairPim pim
  ring

/-- **The limit of the kernel of two words at two corners**: along the cofinite filter of
`ℤ⁴`, `|x|⁸` times the kernel less `12` times the angular sum over `(4 π² |x|²)²` tends to
`0`. -/
theorem tendsto_cornerWordKernel (ε ε' : Fin 4 → Bool) (w : Word κ) (w' : Word κ') :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * cornerWordKernel ε ε' w w' x -
      12 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2) cofinite (𝓝 0) := by
  have h0 : Tendsto (fun x : SiteZ4 ↦ (12 : ℝ) *
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k'))
      cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset κ) fun k _ ↦
      tendsto_finsetSum (Finset.univ : Finset κ') fun k' _ ↦
        (tendsto_pairEntries w w' (ε, k) (ε', k')).const_mul
          (w.wt k * w'.wt k')).const_mul (12 : ℝ)
    simp only [mul_zero,Finset.sum_const_zero] at h
    exact h
  have key : ∀ x : SiteZ4, (12 : ℝ) *
      ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k') =
      normSq x ^ 4 * cornerWordKernel ε ε' w w' x -
        12 * angWord w w' x / (4 * π ^ 2 * normSq x) ^ 2 := fun x ↦ by
    have e : ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' *
        (normSq x ^ 4 * pairEntries w w' x (ε, k) (ε', k') - pairPim w w' x k k') =
        normSq x ^ 4 * (∑ k : κ, ∑ k' : κ',
            w.wt k * w'.wt k' * pairEntries w w' x (ε, k) (ε', k')) -
          ∑ k : κ, ∑ k' : κ', w.wt k * w'.wt k' * pairPim w w' x k k' := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k' _ ↦ by ring
    unfold cornerWordKernel
    rw [e,sum_letters_pairPim]
    ring
  exact h0.congr key

/-! ## Section 5. The angular sum and the limit of the kernel of two differences -/

theorem diff_fst_zero : diffWord.fst 0 = p01 := rfl

theorem diff_fst_one : diffWord.fst 1 = p02 := rfl

theorem diff_snd_zero : diffWord.snd 0 = p23 := rfl

theorem diff_snd_one : diffWord.snd 1 = p13 := rfl

theorem diff_wt_zero : diffWord.wt 0 = 2 := rfl

theorem diff_wt_one : diffWord.wt 1 = 2 := rfl

/-- **THE ANGULAR SUM OF THE WORD OF THE DIFFERENCE OF TWO CURVATURE COMPONENTS.** -/
theorem angWord_diff (x : SiteZ4) :
    angWord diffWord diffWord x =
      1024 * ((x 0 : ℝ) ^ 2 * (x 3 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 * (x 2 : ℝ) ^ 2) -
        128 * (((x 0 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2) ^ 2 +
          ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ^ 2) := by
  unfold angWord
  simp only [Fin.sum_univ_two,diff_fst_zero,diff_fst_one,diff_snd_zero,diff_snd_one,
    diff_wt_zero,diff_wt_one]
  simp only [pnum,tt,p01,p02,p13,p23,kr_self,kr_01,kr_02,kr_03,kr_10,kr_12,kr_13,
    kr_20,kr_21,kr_23,kr_30,kr_31,kr_32,normSq,Fin.sum_univ_four]
  ring

/-- The limit of `|x|⁸` times the kernel of two differences of curvature components. -/
def diffLimit (x : SiteZ4) : ℝ :=
  3 * (256 * ((x 0 : ℝ) ^ 2 * (x 3 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 * (x 2 : ℝ) ^ 2) -
    32 * (((x 0 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2) ^ 2 + ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ^ 2)) /
      (π ^ 4 * normSq x ^ 2)

/-- **THE LIMIT OF THE KERNEL OF TWO DIFFERENCES OF CURVATURE COMPONENTS**: along the cofinite
filter of `ℤ⁴`, `|x|⁸` times the kernel less `diffLimit x` tends to `0`. -/
theorem tendsto_diffKernel :
    Tendsto (fun x : SiteZ4 ↦ normSq x ^ 4 * cornerWordKernel c₀ c₀ diffWord diffWord x -
      diffLimit x) cofinite (𝓝 0) := by
  have key : ∀ x : SiteZ4, normSq x ^ 4 * cornerWordKernel c₀ c₀ diffWord diffWord x -
      12 * angWord diffWord diffWord x / (4 * π ^ 2 * normSq x) ^ 2 =
      normSq x ^ 4 * cornerWordKernel c₀ c₀ diffWord diffWord x - diffLimit x := fun x ↦ by
    rw [angWord_diff]
    unfold diffLimit
    ring
  exact (tendsto_cornerWordKernel c₀ c₀ diffWord diffWord).congr key

/-- The polynomial of the limit in the cone round the axis `0`: with `a, b, c, e` the squares
of the four coordinates. -/
theorem diff_angle_cone {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcone : 15 * (b + c + e) ≤ a) :
    256 * (a * e + b * c) - 32 * ((a + e) ^ 2 + (b + c) ^ 2) ≤
      -17 * (a + b + c + e) ^ 2 := by
  have h1 : 0 ≤ (15 * a - (b + c + e)) * (a - 15 * (b + c + e)) :=
    mul_nonneg (by linarith only [ha,hcone]) (by linarith only [hcone])
  have h2 : 0 ≤ (b + c) * (192 * a - 64 * (b + c + e)) :=
    mul_nonneg (by linarith only [hb,hc]) (by linarith only [ha,hcone])
  nlinarith only [h1,h2,sq_nonneg (b - c)]

/-- In the cone `15 |x|² ≤ 16 x₀²` the limit is at most `-51 / π⁴`. -/
theorem diffLimit_cone {x : SiteZ4} (hQ : 0 < normSq x)
    (hc : 15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2) : diffLimit x ≤ -51 / π ^ 4 := by
  have hn : normSq x =
      (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2 := by
    unfold normSq
    rw [Fin.sum_univ_four]
  have hcone : 15 * ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2) ≤ (x 0 : ℝ) ^ 2 := by
    rw [hn] at hc
    linarith only [hc]
  have hP := diff_angle_cone (e := (x 3 : ℝ) ^ 2) (sq_nonneg (x 0 : ℝ)) (sq_nonneg (x 1 : ℝ))
    (sq_nonneg (x 2 : ℝ)) hcone
  rw [← hn] at hP
  have hQ2 : (0 : ℝ) < normSq x ^ 2 := pow_pos hQ 2
  have h1 : (256 * ((x 0 : ℝ) ^ 2 * (x 3 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 * (x 2 : ℝ) ^ 2) -
      32 * (((x 0 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2) ^ 2 + ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ^ 2)) /
        normSq x ^ 2 ≤ -17 := by
    rw [div_le_iff₀ hQ2]
    exact hP
  have e : diffLimit x = 3 / π ^ 4 *
      ((256 * ((x 0 : ℝ) ^ 2 * (x 3 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 * (x 2 : ℝ) ^ 2) -
        32 * (((x 0 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2) ^ 2 + ((x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) ^ 2)) /
          normSq x ^ 2) := by
    unfold diffLimit
    ring
  have h3 : (0 : ℝ) ≤ 3 / π ^ 4 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have e2 : (3 / π ^ 4 : ℝ) * -17 = -51 / π ^ 4 := by ring
  rw [e]
  linarith only [h4,e2]

/-! ## Section 6. The law at the scale of the lattice -/

/-- **THE LAW OF TWO DIFFERENCES OF CURVATURE COMPONENTS OF SU(2) AT THE SCALE OF THE
LATTICE.** For every `ε > 0` there is `T₀` such that for `t ≥ T₀`, an even side
`M = 2 m ≥ 16 t³⁶`, `β ≥ t³⁰⁰`, every site `z` and every displacement `x` with
`t ≤ |x|_∞ ≤ 8 t - 1`: `|x|⁸ β²` times the covariance of the differences at `z` and `z + x` is
within `ε` of `diffLimit x`. -/
theorem su2_curvDiff_pair_law {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          |normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (ivfsWeylCurvDiff su2FundRep z)
              (ivfsWeylCurvDiff su2FundRep (atSite z x))) - diffLimit x| ≤ ε := by
  obtain ⟨T₀, hT₂, hT⟩ := law_of_window (C₀ := 16 * bilPairCost 1 6 1) tendsto_diffKernel hε
  refine ⟨T₀, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8
  have hp := all_diff_pairs he hm (hT₂.trans ht) hM hb z (x := x) hx8
  rw [wCov_comm]
  exact hT ht hxt hx8 hp

/-- **The pair of two differences of curvature components of SU(2) is negative at the scale
of the lattice in the cone round the axis `0`**: for `15 |x|² ≤ 16 x₀²`, `|x|⁸ β²` times the
covariance is at most `-48 / π⁴`. -/
theorem su2_curvDiff_pair_cone :
    ∃ T₀ : ℕ, ∀ {M m t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m → T₀ ≤ t →
      16 * t ^ 36 ≤ M → (t : ℝ) ^ 300 ≤ β → ∀ (z : Site4D (cube4 M)) {x : SiteZ4},
        t ≤ infNormZ4 x → infNormZ4 x + 1 ≤ 8 * t →
          15 * normSq x ≤ 16 * (x 0 : ℝ) ^ 2 →
            normSq x ^ 4 * (β ^ 2 * wCov χ β (cube4 M) (ivfsWeylCurvDiff su2FundRep z)
              (ivfsWeylCurvDiff su2FundRep (atSite z x))) ≤ -48 / π ^ 4 := by
  have hpos : (0 : ℝ) < 3 / π ^ 4 := by positivity
  obtain ⟨T₀, hT⟩ := su2_curvDiff_pair_law hpos
  refine ⟨max T₀ 1, ?_⟩
  intro M m t _ β he hm ht hM hb z x hxt hx8 hcone
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have hQ : 0 < normSq x := normSq_pos_of_infNorm (ht1.trans hxt)
  have h := abs_le.mp (hT he hm ((le_max_left _ _).trans ht) hM hb z hxt hx8)
  have hl := diffLimit_cone hQ hcone
  have e : (-51 / π ^ 4 : ℝ) + 3 / π ^ 4 = -48 / π ^ 4 := by ring
  linarith only [h.2,hl,e]

end Limit

end

end Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
