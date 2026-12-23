/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D

/-!
# A Wick estimate for three Wilson plaquettes in one axial chart

Namespace `Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson law `law M β` of SU(2) on an even torus; the centred scaled defect `mark β q` of a
plaquette, the signed pair `corr`, the singly cancelled insertion `remainder` and its linear
form `testForm` of the module on the contact cancellation; the contact estimate `contact` of
the Wick estimate for two plaquettes.

## What it proves

* `mark_fourth`, `pairMark_cost`: the fourth moment of a mark is at most `markFourth`, and so
  is the second moment of the product `pairMark β q t` of two marks.
* `inserted2_identity`: THE WARD IDENTITY WITH TWO ENERGY INSERTIONS. In the frame adapted to a
  link `e`, the mean of the product of two marks with a field component of `p` and the row of
  `e` is `incidence e p` times the mean of the two marks with the face of `p`, plus
  `incidence e q` times the mark of `t` with the pair of `p` and `q`, plus `incidence e t`
  times the mark of `q` with the pair of `p` and `t`.
* `remainder2`, `doubleForm`, `doubleForm_apply`: the doubly cancelled insertion: the insertion
  of two marks less the covariance of the marks times the mean, less half of each signed pair
  times the single insertion of the other mark; it is a linear form of the tested function.
* `double_row`, `double_cycle`, `double_tail`: its value on a row of the Wilson equations, on
  a Bianchi defect and on a distant average, each bounded by prices of the pair estimate and by
  the bounds of the singly cancelled insertion at the faces of `q` and `t`.
* `double_contact`: the doubly cancelled insertion at the field of a face of the chart is at
  most `contactPrice2`.
* `third_split`, `corr_self_sum`, `third_wick_bound`: THE WICK LAW OF THREE PLAQUETTES. For
  three faces of the chart of `z`, the third cumulant `third β p q t` of their marks is within
  `wickError3` (in the square) of
  `wick3 = (∑ j, corr j p q * corr j q t * corr j t p) / 8`.

## The domain of the theorems

SU(2) with its trace, an even torus `M = 2 m`, `m ≥ 2`, every `β > 0`, the faces
`moved z u x` with `x` in the box of radius `2 d`, the radii `K`, `K₁` with
`2 d + 2 K + 1 < r`, `32 (lineLength K)³ ≤ β` and the same for `K₁`. No hypothesis is asked of
the measure.

## Its place

THE FIELD IT WORKS TOWARDS: the third cumulant `wCum3 (A ∘ θ) A B` in the hypothesis of
`exists_fourPointClause_of_thirdCumulant_excess` (root 2252), whose conclusion is the last
conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626). Here the third cumulant of three marks
is computed in one chart, at the lattice distances of the chart.
-/

namespace Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D
  (current_difference conjugate_distance reverse_current four_characters)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D hiding remainder

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.PlaquetteFourthCumulant4D (plaqThrough planeOf_of_lt planeOf_of_gt
  exists_plaqThrough_eq unshiftSite4D)
open Aperanton.PlaquetteSliceCumulant4D (shiftSite4D_unshiftSite4D)

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells
  (weights_sum weights_nonneg kernel_sum weights_layer weights_bound)
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D (cutConstant cutConstant_pos)
open Aperanton.StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw)
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.DiscreteHarmonicAveragingOnFourDimensionalShells (representation kernel_nonneg)
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
local notation "dotF" =>
  Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D.dotForm
variable {β : ℝ} {m : ℕ}
variable {R K d : ℕ} {v : Site4D (cube4 M)} {e : Link4D (cube4 M)}
  {p q t : Plaquette4D (cube4 M)}

/-! ## Section 1. Two rules of real numbers, and the product of two marks -/

/-- The fourth power of a difference is at most eight times the sum of the fourth powers. -/
theorem sub_pow_four_le (X c : ℝ) : (X - c) ^ 4 ≤ 8 * (X ^ 4 + c ^ 4) := by
  have h1 : (X - c) ^ 2 ≤ 2 * X ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (X + c)]
  have h2 : ((X - c) ^ 2) ^ 2 ≤ (2 * X ^ 2 + 2 * c ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (2 * X ^ 2 + 2 * c ^ 2) ^ 2 ≤ 8 * (X ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (X ^ 2 - c ^ 2)]
  calc (X - c) ^ 4 = ((X - c) ^ 2) ^ 2 := by ring
    _ ≤ (2 * X ^ 2 + 2 * c ^ 2) ^ 2 := h2
    _ ≤ 8 * (X ^ 4 + c ^ 4) := h3

/-- The square of a sum of two numbers is at most twice the sum of two bounds of their
    squares. -/
theorem add_sq_le2 {x y X Y : ℝ} (hx : x ^ 2 ≤ X) (hy : y ^ 2 ≤ Y) :
    (x + y) ^ 2 ≤ 2 * (X + Y) := by
  nlinarith [sq_nonneg (x - y)]

/-- The bound of the fourth moment of a mark. -/
def markFourth : ℝ := 8 * ((6 / Real.exp 1) ^ 4 * 9 + secondPrice ^ 2)

theorem markFourth_nonneg : 0 ≤ markFourth := by
  unfold markFourth
  positivity

/-- The fourth moment of a mark is at most `markFourth`. -/
theorem mark_fourth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q : P) :
    (∫ U, mark β q U ^ 4 ∂law M β) ≤ markFourth := by
  have hh := su2_plaquette_moment_bound_4D («N» := N) (p := q) q.2.1.1
    (Or.inl rfl) he hm hb 4
  have hc : Continuous (fun U : Ω ↦ (β * defect q U) ^ 4) :=
    (continuous_const.mul (defect_cont q)).pow 4
  have ha : (∫ U, (β * defect q U) ^ 4 ∂law M β) ≤ (6 / Real.exp 1) ^ 4 * 9 := by
    rw [full β hc]
    exact hh.trans_eq (by push_cast; ring)
  have hc2 : mean β (fun V ↦ β * defect q V) ^ 2 ≤ secondPrice :=
    cost_mean (basic_defect he hm hb q)
  have hc4 : mean β (fun V ↦ β * defect q V) ^ 4 ≤ secondPrice ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg (mean β (fun V ↦ β * defect q V))) hc2 2
    calc mean β (fun V ↦ β * defect q V) ^ 4
        = (mean β (fun V ↦ β * defect q V) ^ 2) ^ 2 := by ring
      _ ≤ secondPrice ^ 2 := h
  have hpt (U : Ω) : mark β q U ^ 4 ≤
      8 * ((β * defect q U) ^ 4 + mean β (fun V ↦ β * defect q V) ^ 4) :=
    sub_pow_four_le _ _
  have hi : Integrable (fun U : Ω ↦
      8 * ((β * defect q U) ^ 4 + mean β (fun V ↦ β * defect q V) ^ 4)) (law M β) :=
    integrable β (continuous_const.mul (hc.add continuous_const))
  refine (integral_mono (integrable β ((mark_cont β q).pow 4)) hi hpt).trans ?_
  rw [integral_const_mul, integral_add (integrable β hc) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold markFourth
  linarith only [ha, hc4]

/-- The product of the marks of two plaquettes. -/
def pairMark (β : ℝ) (q t : P) (U : Ω) := mark β q U * mark β t U

theorem pairMark_cont (β : ℝ) (q t : P) : Continuous (pairMark β q t) :=
  (mark_cont β q).mul (mark_cont β t)

/-- The second moment of the product of two marks is at most `markFourth`. -/
theorem pairMark_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q t : P) :
    SqCost β markFourth (pairMark β q t) := by
  refine ⟨pairMark_cont β q t, ?_⟩
  have hq := mark_fourth he hm hb q
  have ht := mark_fourth he hm hb t
  have hpt (U : Ω) : pairMark β q t U ^ 2 ≤ (mark β q U ^ 4 + mark β t U ^ 4) / 2 := by
    unfold pairMark
    nlinarith [sq_nonneg (mark β q U ^ 2 - mark β t U ^ 2)]
  have hi (s : P) : Integrable (fun U : Ω ↦ mark β s U ^ 4) (law M β) :=
    integrable β ((mark_cont β s).pow 4)
  have hsum : Integrable (fun U : Ω ↦ (mark β q U ^ 4 + mark β t U ^ 4) / 2) (law M β) :=
    ((hi q).add (hi t)).div_const 2
  refine (integral_mono (integrable β ((pairMark_cont β q t).pow 2)) hsum hpt).trans ?_
  rw [integral_div, integral_add (hi q) (hi t)]
  linarith only [hq, ht]

/-- The covariance of two marks. -/
def cov2 (β : ℝ) (q t : P) := mean β (pairMark β q t)

theorem cov2_sq (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q t : P) :
    cov2 β q t ^ 2 ≤ markFourth :=
  cost_mean (pairMark_cost he hm hb q t)

/-! ## Section 2. The insertion of two marks and the doubly cancelled insertion -/

/-- The product of two marks against a field component of `p` times a tested function. -/
def inserted2 (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p q t : P) (Z : Ω → ℝ) :=
  dot β (pairMark β q t) (normal β B j p Z)

/-- The doubly cancelled insertion: the insertion of two marks, less the covariance of the
    marks times the mean, less half of each signed pair times the single insertion of the
    other mark. -/
def remainder2 (β : ℝ) (v : S) (j : Fin 3) (p q t : P) (Z : Ω → ℝ) :=
  inserted2 β (frame v) j p q t Z - cov2 β q t * mean β (normal β (frame v) j p Z) -
    corr β (frame v) j p q / 2 * inserted β (frame v) j q t Z -
    corr β (frame v) j p t / 2 * inserted β (frame v) j t q Z

/-! ## Section 3. The Ward identity with two energy insertions -/

/-- **The Ward identity with two energy insertions.** In the frame adapted to the link `e`,
    the two marks against the field component of `p` times the row of `e`. -/
theorem inserted2_identity (hm : 2 ≤ M) (β : ℝ) (v : S) (j : Fin 3) (p q t : P)
    {y : P} (hy : Bypass e y) :
    let B := adapted v e y
    inserted2 β B j p q t (row e B j) =
      incidence e p * mean β (fun U ↦ pairMark β q t U * face p U) +
        incidence e q * dot β (mark β t) (pair β B j p q) +
        incidence e t * dot β (mark β q) (pair β B j p t) := by
  intro B
  let g := fixedSite v e y
  let C := fixedFrames v e y
  let f (U : Ω) := mark β q U * mark β t U * field B j p U
  let df (U : Ω) := incidence e p * (pairMark β q t U * face p U) +
    incidence e q * (mark β t U * pair β B j p q U) +
    incidence e t * (mark β q U * pair β B j p t U)
  have hg : Continuous g := fixedSite_cont _ _ _
  have hge : Fixed e g := site_fixed hm v hy
  have hce : ∀ s, s ∉ linkStaplePlaquettes N e → Fixed e (C s) :=
    fun s _ ↦ frames_fixed hm v hy s
  have hB : ∀ s, Continuous (B s) := adapted_cont v e y
  have hf : Continuous f :=
    ((mark_cont β q).mul (mark_cont β t)).mul (field_cont hB j p)
  have hs : Continuous (fun U ↦ pairMark β q t U * face p U) :=
    (pairMark_cont β q t).mul (face_cont p)
  have hpq : Continuous (pair β B j p q) := normal_cont β hB j p (field_cont hB j q)
  have hpt : Continuous (pair β B j p t) := normal_cont β hB j p (field_cont hB j t)
  have h1c : Continuous (fun U ↦ mark β t U * pair β B j p q U) := (mark_cont β t).mul hpq
  have h2c : Continuous (fun U ↦ mark β q U * pair β B j p t U) := (mark_cont β q).mul hpt
  have hd : Continuous df :=
    ((continuous_const.mul hs).add (continuous_const.mul h1c)).add (continuous_const.mul h2c)
  have hh (U τ₀) : HasDerivAt (fun τ ↦ f (move e g j τ U)) (df (move e g j τ₀ U)) τ₀ := by
    refine (((mark_deriv hm β hge C j q U τ₀).mul (mark_deriv hm β hge C j t U τ₀)).mul
      (field_deriv hm hge hce j p U τ₀)).congr_deriv ?_
    unfold df pair pairMark B adapted g C
    simp only [Pi.mul_apply]
    ring
  have hE : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have h := moving_ward hm β 0 hE 1 hg hge j hf hd hh
  have hu : Continuous (fun U ↦ β * f U * force e g j U) :=
    (continuous_const.mul hf).mul (force_cont e hg j)
  have hv : Continuous (fun U ↦ df U - β * f U * force e g j U) := hd.sub hu
  have ha := ((ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M M 0 1).2 _ hv).trans h
  change mean β (fun U ↦ df U - β * f U * force e g j U) = 0 at ha
  rw [mean_sub hd hu] at ha
  have heq (U : Ω) : β * f U * force e g j U =
      pairMark β q t U * normal β B j p (row e B j) U := by
    rw [force_divergence hm e g C]
    change β * (mark β q U * mark β t U * field B j p U) * row e B j U =
      mark β q U * mark β t U * (β * (field B j p U * row e B j U))
    ring
  simp_rw [heq] at ha
  refine (sub_eq_zero.mp ha).symm.trans ?_
  have hi12 : Integrable (fun U : Ω ↦ incidence e p * (pairMark β q t U * face p U) +
      incidence e q * (mark β t U * pair β B j p q U)) (law M β) :=
    ((integrable β hs).const_mul _).add ((integrable β h1c).const_mul _)
  unfold mean df
  rw [integral_add hi12 ((integrable β h2c).const_mul _),
    integral_add ((integrable β hs).const_mul _) ((integrable β h1c).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-! ## Section 4. The doubly cancelled insertion on a row of the Wilson equations -/

/-- The insertion of two marks at a row changes little between the common frame and the frame
    adapted to the link. -/
theorem inserted2_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3) (q t : P) (hp : inBox4D R (p.1 + v)) :
    (inserted2 β (frame v) j p q t (row e (frame v) j) -
      inserted2 β (adapted v e y) j p q t (row e (adapted v e y) j)) ^ 2 ≤
        markFourth * (fluxBound R / β) := by
  have h₁ := flux_cont e (frame_cont v) j p
  have h₂ := flux_cont e (adapted_cont v e y) j p
  have ht := scaled_sq hb (h₁.sub h₂) (flux_error he hm hb hin y j hp)
  change SqCost β (fluxBound R / β) (fun U ↦
    β * (flux e (frame v) j p U - flux e (adapted v e y) j p U)) at ht
  simp_rw [mul_sub] at ht
  have hh := dot_bound (pairMark_cost he hm hb q t) ht
  have h₃ : Continuous (fun U ↦ β * flux e (frame v) j p U) := continuous_const.mul h₁
  have h₄ : Continuous (fun U ↦ β * flux e (adapted v e y) j p U) := continuous_const.mul h₂
  rw [dot_sub_right (pairMark_cont β q t) h₃ h₄] at hh
  exact hh

/-- The two marks against the face of `p`: twice their covariance, up to the order `1 / β`. -/
theorem pairMark_face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p q t : P) :
    (mean β (fun U ↦ pairMark β q t U * face p U) - 2 * cov2 β q t) ^ 2 ≤
      markFourth * secondPrice / β ^ 2 := by
  have hh := dot_bound (pairMark_cost he hm hb q t) (basic_defect he hm hb p)
  have hpc : Continuous (fun U ↦ pairMark β q t U * face p U) :=
    (pairMark_cont β q t).mul (face_cont p)
  have hm' : dot β (pairMark β q t) (fun U ↦ β * defect p U) =
      -β * (mean β (fun U ↦ pairMark β q t U * face p U) - 2 * cov2 β q t) := by
    have hf (U : Ω) : pairMark β q t U * (β * defect p U) =
        β * (2 * pairMark β q t U - pairMark β q t U * face p U) := by
      unfold defect
      ring
    unfold dot cov2 mean
    simp_rw [hf]
    rw [integral_const_mul, integral_sub ((integrable β (pairMark_cont β q t)).const_mul 2)
      (integrable β hpc), integral_const_mul]
    ring
  rw [hm', mul_pow, neg_sq] at hh
  rwa [le_div_iff₀ (by positivity : 0 < β ^ 2), mul_comm]

/-- A mark against a pair changes little between the common frame and the adapted frame. -/
theorem marked_pair_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3) (t : P)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v)) :
    (dot β (mark β t) (pair β (frame v) j p q) -
      dot β (mark β t) (pair β (adapted v e y) j p q)) ^ 2 ≤
        markPrice * (changePrice R / β) := by
  have h := changePair_bound he hm hb (frame_cont v) (adapted_cont v e y)
    j (frame_close hin y p hp) (frame_close hin y q hq)
  have ht := scaled_sq hb (changePair_cont (frame_cont v) (adapted_cont v e y) j p q) h
  have hh := dot_bound (mark_cost he hm hb t) ht
  have h₁ : Continuous (pair β (frame v) j p q) :=
    normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j q)
  have h₂ : Continuous (pair β (adapted v e y) j p q) :=
    normal_cont β (adapted_cont v e y) j p (field_cont (adapted_cont v e y) j q)
  have e₁ : (fun U ↦ β * changePair (frame v) (adapted v e y) j p q U) =
      fun U ↦ pair β (frame v) j p q U - pair β (adapted v e y) j p q U := by
    funext U
    unfold changePair pair
    ring
  rw [e₁, dot_sub_right (mark_cont β t) h₁ h₂] at hh
  exact hh

/-- The price of the doubly cancelled insertion on a row. -/
def rowPrice2 (β : ℝ) (R : ℕ) (Cq Ct : ℝ) : ℝ :=
  16 * (markFourth * (fluxBound R / β) + markFourth * secondPrice / β ^ 2 +
    Cq + markPrice * (changePrice R / β) + Ct + markPrice * (changePrice R / β) +
    markFourth * divCost β R + productPrice / 4 * divPrice β R +
    productPrice / 4 * (productPrice / 4 * divCost β R) +
    productPrice / 4 * divPrice β R + productPrice / 4 * (productPrice / 4 * divCost β R))

/-- **The doubly cancelled insertion on a row of the Wilson equations.** Its square is at most
    `rowPrice2`, with `Cq`, `Ct` bounds of the singly cancelled insertions at the fields of `q`
    and of `t`. -/
theorem double_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (j : Fin 3)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v)) (htb : inBox4D R (t.1 + v))
    {Cq Ct : ℝ}
    (hcq : remainder β v j p t (field (frame v) j q) ^ 2 ≤ Cq)
    (hct : remainder β v j p q (field (frame v) j t) ^ 2 ≤ Ct) :
    remainder2 β v j p q t (row e (frame v) j) ^ 2 ≤ rowPrice2 β R Cq Ct := by
  obtain ⟨y, hy⟩ := bypass_exists e
  have hinc (x X : ℝ) (hx : x ^ 2 ≤ X) (s : P) : (incidence e s * x) ^ 2 ≤ X := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (incidence_bound e s)).trans hx
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc p q)
  have b1 := inserted2_change he hm hb hin y j q t hp
  have b2 := hinc _ _ (pairMark_face he hm hb p q t) p
  have b3 := hinc _ _ hcq q
  have b4 : (-(incidence e q * (dot β (mark β t) (pair β (frame v) j p q) -
      dot β (mark β t) (pair β (adapted v e y) j p q)))) ^ 2 ≤
      markPrice * (changePrice R / β) :=
    (neg_sq _).trans_le (hinc _ _ (marked_pair_change he hm hb hin y j t hp hq) q)
  have b5 := hinc _ _ hct t
  have b6 : (-(incidence e t * (dot β (mark β q) (pair β (frame v) j p t) -
      dot β (mark β q) (pair β (adapted v e y) j p t)))) ^ 2 ≤
      markPrice * (changePrice R / β) :=
    (neg_sq _).trans_le (hinc _ _ (marked_pair_change he hm hb hin y j q hp htb) t)
  have b7 : (-(cov2 β q t * (mean β (normal β (frame v) j p (row e (frame v) j)) -
      2 * incidence e p))) ^ 2 ≤ markFourth * divCost β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (cov2_sq he hm hb q t) (plain_row he hm hb hin j hp) (sq_nonneg _)
      markFourth_nonneg
  have b8 : (-(corr β (frame v) j p q / 2 * remainder β v j q t (row e (frame v) j))) ^ 2 ≤
      productPrice / 4 * divPrice β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p q) (remainder_row he hm hb hin j hq htb) (sq_nonneg _) hpp
  have b9 : (-(corr β (frame v) j p q / 2 * (corr β (frame v) j q t / 2 *
      (mean β (normal β (frame v) j t (row e (frame v) j)) - 2 * incidence e t)))) ^ 2 ≤
      productPrice / 4 * (productPrice / 4 * divCost β R) := by
    rw [neg_sq, mul_pow, mul_pow]
    exact mul_le_mul (hc p q)
      (mul_le_mul (hc q t) (plain_row he hm hb hin j htb) (sq_nonneg _) hpp)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpp
  have b10 : (-(corr β (frame v) j p t / 2 * remainder β v j t q (row e (frame v) j))) ^ 2 ≤
      productPrice / 4 * divPrice β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p t) (remainder_row he hm hb hin j htb hq) (sq_nonneg _) hpp
  have b11 : (-(corr β (frame v) j p t / 2 * (corr β (frame v) j t q / 2 *
      (mean β (normal β (frame v) j q (row e (frame v) j)) - 2 * incidence e q)))) ^ 2 ≤
      productPrice / 4 * (productPrice / 4 * divCost β R) := by
    rw [neg_sq, mul_pow, mul_pow]
    exact mul_le_mul (hc p t)
      (mul_le_mul (hc t q) (plain_row he hm hb hin j hq) (sq_nonneg _) hpp)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpp
  have h2 : inserted2 β (adapted v e y) j p q t (row e (adapted v e y) j) =
      incidence e p * mean β (fun U ↦ pairMark β q t U * face p U) +
        incidence e q * dot β (mark β t) (pair β (adapted v e y) j p q) +
        incidence e t * dot β (mark β q) (pair β (adapted v e y) j p t) :=
    inserted2_identity (by omega) β v j p q t hy
  have h5 : dot β (mark β t) (pair β (frame v) j p q) =
      remainder β v j p t (field (frame v) j q) +
        corr β (frame v) j p t / 2 * corr β (frame v) j t q := by
    have e1 : inserted β (frame v) j p t (field (frame v) j q) =
        dot β (mark β t) (pair β (frame v) j p q) := rfl
    have e2 : mean β (normal β (frame v) j t (field (frame v) j q)) =
        corr β (frame v) j t q := rfl
    unfold remainder
    rw [e1, e2]
    ring
  have h5' : dot β (mark β q) (pair β (frame v) j p t) =
      remainder β v j p q (field (frame v) j t) +
        corr β (frame v) j p q / 2 * corr β (frame v) j q t := by
    have e1 : inserted β (frame v) j p q (field (frame v) j t) =
        dot β (mark β q) (pair β (frame v) j p t) := rfl
    have e2 : mean β (normal β (frame v) j q (field (frame v) j t)) =
        corr β (frame v) j q t := rfl
    unfold remainder
    rw [e1, e2]
    ring
  have h7 : inserted β (frame v) j q t (row e (frame v) j) =
      remainder β v j q t (row e (frame v) j) +
        corr β (frame v) j q t / 2 * mean β (normal β (frame v) j t (row e (frame v) j)) := by
    unfold remainder
    ring
  have h8 : inserted β (frame v) j t q (row e (frame v) j) =
      remainder β v j t q (row e (frame v) j) +
        corr β (frame v) j t q / 2 * mean β (normal β (frame v) j q (row e (frame v) j)) := by
    unfold remainder
    ring
  have hid : remainder2 β v j p q t (row e (frame v) j) =
      ((((inserted2 β (frame v) j p q t (row e (frame v) j) -
            inserted2 β (adapted v e y) j p q t (row e (adapted v e y) j)) +
          incidence e p * (mean β (fun U ↦ pairMark β q t U * face p U) - 2 * cov2 β q t)) +
        (incidence e q * remainder β v j p t (field (frame v) j q) +
          -(incidence e q * (dot β (mark β t) (pair β (frame v) j p q) -
            dot β (mark β t) (pair β (adapted v e y) j p q))))) +
      ((incidence e t * remainder β v j p q (field (frame v) j t) +
          -(incidence e t * (dot β (mark β q) (pair β (frame v) j p t) -
            dot β (mark β q) (pair β (adapted v e y) j p t)))) +
        (-(cov2 β q t * (mean β (normal β (frame v) j p (row e (frame v) j)) -
            2 * incidence e p)) +
          -(corr β (frame v) j p q / 2 * remainder β v j q t (row e (frame v) j))))) +
      ((-(corr β (frame v) j p q / 2 * (corr β (frame v) j q t / 2 *
            (mean β (normal β (frame v) j t (row e (frame v) j)) - 2 * incidence e t))) +
          -(corr β (frame v) j p t / 2 * remainder β v j t q (row e (frame v) j))) +
        -(corr β (frame v) j p t / 2 * (corr β (frame v) j t q / 2 *
            (mean β (normal β (frame v) j q (row e (frame v) j)) - 2 * incidence e q)))) := by
    unfold remainder2
    linear_combination h2 + incidence e q * h5 + incidence e t * h5' -
      corr β (frame v) j p q / 2 * h7 - corr β (frame v) j p t / 2 * h8
  have s12 := add_sq_le2 b1 b2
  have s34 := add_sq_le2 b3 b4
  have s56 := add_sq_le2 b5 b6
  have s78 := add_sq_le2 b7 b8
  have s910 := add_sq_le2 b9 b10
  have s1234 := add_sq_le2 s12 s34
  have s5678 := add_sq_le2 s56 s78
  have s91011 := add_sq_le2 s910 b11
  have s18 := add_sq_le2 s1234 s5678
  have sall := add_sq_le2 s18 s91011
  have n9 := (sq_nonneg _).trans b9
  have n10 := (sq_nonneg _).trans b10
  have n11 := (sq_nonneg _).trans b11
  rw [hid]
  unfold rowPrice2
  linarith only [sall, n9, n10, n11]

/-! ## Section 5. The doubly cancelled insertion on a Bianchi defect and on a distant average -/

/-- The price of the doubly cancelled insertion on a Bianchi defect. -/
def cycPrice2 (β : ℝ) (R : ℕ) : ℝ :=
  4 * (markFourth * cycleCost β R + markFourth * cycleCost β R +
    productPrice / 4 * (markPrice * cycleCost β R) +
    productPrice / 4 * (markPrice * cycleCost β R))

/-- **The doubly cancelled insertion on a Bianchi defect.** -/
theorem double_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q t : P) (x : S) (l k c : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    remainder2 β v j p q t (cycleDiff v j x l k c) ^ 2 ≤ cycPrice2 β R := by
  let F := cycleDiff v j x l k c
  have hf := signed_estimate he hm hb j v x l k c hx h
  have hn (s : P) : SqCost β (cycleCost β R) (normal β (frame v) j s F) := by
    have hh := scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j s)) (hf.pair hb v j s)
    change SqCost β (cycleCost β R) (fun U ↦ β * (F U * field (frame v) j s U)) at hh
    simp_rw [mul_comm (F _)] at hh
    exact hh
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc p q)
  have ha : inserted2 β (frame v) j p q t F ^ 2 ≤ markFourth * cycleCost β R :=
    dot_bound (pairMark_cost he hm hb q t) (hn p)
  have hb' : (-(cov2 β q t * mean β (normal β (frame v) j p F))) ^ 2 ≤
      markFourth * cycleCost β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (cov2_sq he hm hb q t) (cost_mean (hn p)) (sq_nonneg _)
      markFourth_nonneg
  have hc1 : (corr β (frame v) j p q / 2 * inserted β (frame v) j q t F) ^ 2 ≤
      productPrice / 4 * (markPrice * cycleCost β R) := by
    rw [mul_pow]
    exact mul_le_mul (hc p q) (dot_bound (mark_cost he hm hb t) (hn q)) (sq_nonneg _) hpp
  have hc2 : (corr β (frame v) j p t / 2 * inserted β (frame v) j t q F) ^ 2 ≤
      productPrice / 4 * (markPrice * cycleCost β R) := by
    rw [mul_pow]
    exact mul_le_mul (hc p t) (dot_bound (mark_cost he hm hb q) (hn t)) (sq_nonneg _) hpp
  have hs := four_terms ha hb' hc1 hc2
  have hid : remainder2 β v j p q t F =
      inserted2 β (frame v) j p q t F + -(cov2 β q t * mean β (normal β (frame v) j p F)) -
        corr β (frame v) j p q / 2 * inserted β (frame v) j q t F -
        corr β (frame v) j p t / 2 * inserted β (frame v) j t q F := by
    unfold remainder2
    ring
  change remainder2 β v j p q t F ^ 2 ≤ _
  rw [hid]
  unfold cycPrice2
  exact hs

/-- The constant of the doubly cancelled insertion at a distant average. -/
def tailConstant2 : ℝ := 4 * (2 * markFourth + productPrice / 2 * markPrice) * mixConstant

/-- **The doubly cancelled insertion at a distant average.** -/
theorem double_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q t : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    remainder2 β v j p q t Y ^ 2 ≤ tailConstant2 / K := by
  have hx (s : P) := mixCost he hm hb v j s Y hK hy
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc p q)
  have ha : inserted2 β (frame v) j p q t Y ^ 2 ≤ markFourth * (mixConstant / (K : ℝ)) :=
    dot_bound (pairMark_cost he hm hb q t) (hx p)
  have hb' : (-(cov2 β q t * mean β (normal β (frame v) j p Y))) ^ 2 ≤
      markFourth * (mixConstant / (K : ℝ)) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (cov2_sq he hm hb q t) (cost_mean (hx p)) (sq_nonneg _)
      markFourth_nonneg
  have hc1 : (corr β (frame v) j p q / 2 * inserted β (frame v) j q t Y) ^ 2 ≤
      productPrice / 4 * (markPrice * (mixConstant / (K : ℝ))) := by
    rw [mul_pow]
    exact mul_le_mul (hc p q) (dot_bound (mark_cost he hm hb t) (hx q)) (sq_nonneg _) hpp
  have hc2 : (corr β (frame v) j p t / 2 * inserted β (frame v) j t q Y) ^ 2 ≤
      productPrice / 4 * (markPrice * (mixConstant / (K : ℝ))) := by
    rw [mul_pow]
    exact mul_le_mul (hc p t) (dot_bound (mark_cost he hm hb q) (hx t)) (sq_nonneg _) hpp
  have hs := four_terms ha hb' hc1 hc2
  have hid : remainder2 β v j p q t Y =
      inserted2 β (frame v) j p q t Y + -(cov2 β q t * mean β (normal β (frame v) j p Y)) -
        corr β (frame v) j p q / 2 * inserted β (frame v) j q t Y -
        corr β (frame v) j p t / 2 * inserted β (frame v) j t q Y := by
    unfold remainder2
    ring
  rw [hid]
  refine hs.trans_eq ?_
  unfold tailConstant2
  ring

/-! ## Section 6. The doubly cancelled insertion as a linear form, and its contact estimate -/

theorem dotF_apply (β : ℝ) (A Z : C(Ω, ℝ)) : dotF β A Z = dot β A Z := rfl

/-- The doubly cancelled insertion as a linear form of the tested function. -/
def doubleForm (β : ℝ) (v : S) (j : Fin 3) (p q t : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  dotF β ⟨fun U ↦ pairMark β q t U * (β * field (frame v) j p U),
      (pairMark_cont β q t).mul (continuous_const.mul (field_cont (frame_cont v) j p))⟩ -
    cov2 β q t • dotF β ⟨fun U ↦ β * field (frame v) j p U,
      continuous_const.mul (field_cont (frame_cont v) j p)⟩ -
    (corr β (frame v) j p q / 2) • dotF β
      ⟨fun U ↦ mark β t U * (β * field (frame v) j q U),
        (mark_cont β t).mul (continuous_const.mul (field_cont (frame_cont v) j q))⟩ -
    (corr β (frame v) j p t / 2) • dotF β
      ⟨fun U ↦ mark β q U * (β * field (frame v) j t U),
        (mark_cont β q).mul (continuous_const.mul (field_cont (frame_cont v) j t))⟩

theorem doubleForm_apply (β : ℝ) (v : S) (j : Fin 3) (p q t : P) (Z : C(Ω, ℝ)) :
    doubleForm β v j p q t Z = remainder2 β v j p q t Z := by
  have e1 : dot β (fun U ↦ pairMark β q t U * (β * field (frame v) j p U)) Z =
      inserted2 β (frame v) j p q t Z := by
    unfold inserted2 dot
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change pairMark β q t U * (β * field (frame v) j p U) * Z U =
      pairMark β q t U * (β * (field (frame v) j p U * Z U))
    ring
  have e2 : dot β (fun U ↦ β * field (frame v) j p U) Z =
      mean β (normal β (frame v) j p Z) := by
    unfold dot mean
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change β * field (frame v) j p U * Z U = β * (field (frame v) j p U * Z U)
    ring
  have e3 (x' y' : P) : dot β (fun U ↦ mark β y' U * (β * field (frame v) j x' U)) Z =
      inserted β (frame v) j x' y' Z := by
    unfold inserted dot
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change mark β y' U * (β * field (frame v) j x' U) * Z U =
      mark β y' U * (β * (field (frame v) j x' U * Z U))
    ring
  simp only [doubleForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    dotF_apply, ContinuousMap.coe_mk]
  rw [e1, e2, e3 q t, e3 t q]
  rfl

/-- The price of the doubly cancelled insertion at the field of a face. -/
def contactPrice2 (β : ℝ) (r K : ℕ) (Cq Ct : ℝ) : ℝ :=
  2 * (tailConstant2 / (K : ℝ) +
    smoothingCost K (32 * rowPrice2 β (width r) Cq Ct + 128 * cycPrice2 β (width r)))

/-- **The doubly cancelled insertion at the field of a face of the chart.** -/
theorem double_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (u : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d))
    (hp : inBox4D (width r) (p.1 + chart r z))
    (hq : inBox4D (width r) (q.1 + chart r z))
    (htb : inBox4D (width r) (t.1 + chart r z))
    {Cq Ct : ℝ}
    (hcq : remainder β (chart r z) j p t (field (frame (chart r z)) j q) ^ 2 ≤ Cq)
    (hct : remainder β (chart r z) j p q (field (frame (chart r z)) j t) ^ 2 ≤ Ct) :
    remainder2 β (chart r z) j p q t (readFace z (chart r z) j u x) ^ 2 ≤
      contactPrice2 β r K Cq Ct := by
  let v := chart r z
  let J := doubleForm β v j p q t
  have hJ (Z : C(Ω, ℝ)) : J Z = remainder2 β v j p q t Z := doubleForm_apply β v j p q t Z
  let f := values J v (origin z u) j u.1.2.1.1 u.1.2.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) : lapZ4 f (x + y) ^ 2 ≤
      32 * rowPrice2 β (width r) Cq Ct + 128 * cycPrice2 β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact zero_source (by omega) J v (origin z u) j _ _ (x + y)
      (local_stencil hM z u (by omega))
      (fun e' hin ↦ by
        rw [hJ]
        exact double_row he hm hb hin j hp hq htb hcq hct)
      (fun y' i hy' h' ↦ by
        rw [hJ]
        exact double_cycle he hm hb v j p q t y' i _ _ hy' h')
  have hs := scalar_smear hK f x h
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j u hx
  have hl : J (displaced r K z j u x) ^ 2 ≤ tailConstant2 / K := by
    rw [hJ]
    exact double_tail he hm hb v j p q t _ hK hy
  have e : J (displaced r K z j u x) = smear K (fun y ↦ f (x + y)) := by
    simp only [displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,smear,f,values,v]
  rw [e] at hl
  rw [← hJ, readFace_eq]
  change f x ^ 2 ≤ _
  unfold contactPrice2
  linarith only [hl,hs,sq_nonneg (f x - 2 * smear K (fun y ↦ f (x + y)))]

/-! ## Section 7. The third cumulant of three marks and its Wick law -/

/-- The third cumulant of the marks of three plaquettes. -/
def third (β : ℝ) (p q t : P) := mean β (fun U ↦ mark β p U * pairMark β q t U)

/-- The Wick value of the third cumulant: one eighth of the sum over the three components of
    the product of the three signed pairs. -/
def wick3 (β : ℝ) (v : S) (p q t : P) :=
  (∑ j, corr β (frame v) j p q * corr β (frame v) j q t * corr β (frame v) j t p) / 8

/-- The Pauli identity under the two marks of `q` and `t`. -/
theorem third_split (β : ℝ) (v : S) (p q t : P) :
    4 * third β p q t = (∑ j, inserted2 β (frame v) j p q t (field (frame v) j p)) +
      dot β (pairMark β q t) (small β p) -
      4 * mean β (fun V ↦ β * defect p V) * cov2 β q t := by
  let c := mean β (fun V ↦ β * defect p V)
  let f (j : Fin 3) (U : Ω) := pairMark β q t U * pair β (frame v) j p p U
  let g (U : Ω) := pairMark β q t U * small β p U
  have hf (j) : Continuous (f j) :=
    (pairMark_cont β q t).mul
      (normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j p))
  have hg : Continuous g :=
    (pairMark_cont β q t).mul (continuous_const.mul ((defect_cont p).pow 2))
  have h (U : Ω) : 4 * (mark β p U * pairMark β q t U) =
      ((∑ j, f j U) + g U) - 4 * c * pairMark β q t U := by
    have hs : 4 * defect p U = (∑ j, field (frame v) j p U ^ 2) + defect p U ^ 2 := by
      have h' := split (frame v p U) (plaquetteHolonomy4D U p)
      unfold defect face field
      unfold power at h'
      linarith only [h']
    change 4 * ((β * defect p U - c) * pairMark β q t U) = _
    simp only [f, g, pair, small, ← Finset.mul_sum, ← sq]
    linear_combination (pairMark β q t U * β) * hs
  unfold third cov2 mean dot
  rw [← integral_const_mul]
  simp_rw [h]
  have hi (j) (_ : j ∈ Finset.univ) := integrable β (hf j)
  have hl : Integrable (fun U ↦ (∑ j, f j U) + g U) (law M β) :=
    (integrable_finsetSum _ hi).add (integrable β hg)
  rw [integral_sub hl ((integrable β (pairMark_cont β q t)).const_mul (4 * c)),
    integral_add (integrable_finsetSum _ hi) (integrable β hg),
    integral_finsetSum _ hi, integral_const_mul]
  rfl

/-- The sum over the components of the signed pair of a plaquette with itself. -/
theorem corr_self_sum (β : ℝ) (v : S) (p : P) :
    ∑ j, corr β (frame v) j p p =
      4 * mean β (fun V ↦ β * defect p V) - mean β (small β p) := by
  have hpt (U : Ω) : ∑ j, pair β (frame v) j p p U = 4 * (β * defect p U) - small β p U := by
    have hs : 4 * defect p U = (∑ j, field (frame v) j p U ^ 2) + defect p U ^ 2 := by
      have h' := split (frame v p U) (plaquetteHolonomy4D U p)
      unfold defect face field
      unfold power at h'
      linarith only [h']
    simp only [pair, small, ← Finset.mul_sum, ← sq]
    linear_combination (-β) * hs
  have hpc (j : Fin 3) : Continuous (pair β (frame v) j p p) :=
    normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j p)
  have hdc : Continuous (fun U : Ω ↦ β * defect p U) := continuous_const.mul (defect_cont p)
  have hsc : Continuous (small β p) := continuous_const.mul ((defect_cont p).pow 2)
  unfold corr mean
  rw [← integral_finsetSum _ (fun j _ ↦ integrable β (hpc j))]
  simp_rw [hpt]
  rw [integral_sub ((integrable β hdc).const_mul 4) (integrable β hsc), integral_const_mul]

/-- The error of the Wick law of three plaquettes. -/
def wickError3 (β : ℝ) (r K K₁ : ℕ) : ℝ :=
  3 * contactPrice2 β r K (contactPrice β r K₁) (contactPrice β r K₁) +
    6 * (productPrice / 4 * contactPrice β r K₁) + 2 * (markFourth * fourthPrice β)

/-- **The Wick law of three plaquettes.** For three faces of the chart of `z`, the third
    cumulant of their marks is within `wickError3` (in the square) of one eighth of the sum
    over the components of the product of the three signed pairs. -/
theorem third_wick_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    {K₁ : ℕ} (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (z : S) (u₁ u₂ u₃ : CubeFace4D) {x₁ x₂ x₃ : SiteZ4}
    (hx₁ : x₁ ∈ boxZ4 (2 * d)) (hx₂ : x₂ ∈ boxZ4 (2 * d)) (hx₃ : x₃ ∈ boxZ4 (2 * d)) :
    (third β (moved z u₁ x₁) (moved z u₂ x₂) (moved z u₃ x₃) -
      wick3 β (chart r z) (moved z u₁ x₁) (moved z u₂ x₂) (moved z u₃ x₃)) ^ 2 ≤
      wickError3 β r K K₁ := by
  let v := chart r z
  let p := moved z u₁ x₁
  let q := moved z u₂ x₂
  let t := moved z u₃ x₃
  have hp := local_box hM z u₁ hx₁ (by omega)
  have hq := local_box hM z u₂ hx₂ (by omega)
  have htb := local_box hM z u₃ hx₃ (by omega)
  have hc (j : Fin 3) (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc 0 p q)
  -- the singly cancelled insertions at the three faces
  have hcq (j : Fin 3) : remainder β v j p t (field (frame v) j q) ^ 2 ≤ contactPrice β r K₁ :=
    contact he hm hb hM hK₁ hr₁ ht₁ z j u₂ hx₂ hp htb
  have hct (j : Fin 3) : remainder β v j p q (field (frame v) j t) ^ 2 ≤ contactPrice β r K₁ :=
    contact he hm hb hM hK₁ hr₁ ht₁ z j u₃ hx₃ hp hq
  have hE (j : Fin 3) : remainder β v j q t (field (frame v) j p) ^ 2 ≤ contactPrice β r K₁ :=
    contact he hm hb hM hK₁ hr₁ ht₁ z j u₁ hx₁ hq htb
  have hE' (j : Fin 3) : remainder β v j t q (field (frame v) j p) ^ 2 ≤ contactPrice β r K₁ :=
    contact he hm hb hM hK₁ hr₁ ht₁ z j u₁ hx₁ htb hq
  have hD (j : Fin 3) : remainder2 β v j p q t (field (frame v) j p) ^ 2 ≤
      contactPrice2 β r K (contactPrice β r K₁) (contactPrice β r K₁) :=
    double_contact he hm hb hM hK hr ht z j u₁ hx₁ hp hq htb (hcq j) (hct j)
  have hP (j : Fin 3) : (corr β (frame v) j p q / 2 *
      remainder β v j q t (field (frame v) j p)) ^ 2 ≤
      productPrice / 4 * contactPrice β r K₁ := by
    rw [mul_pow]
    exact mul_le_mul (hc j p q) (hE j) (sq_nonneg _) hpp
  have hQ (j : Fin 3) : (corr β (frame v) j p t / 2 *
      remainder β v j t q (field (frame v) j p)) ^ 2 ≤
      productPrice / 4 * contactPrice β r K₁ := by
    rw [mul_pow]
    exact mul_le_mul (hc j p t) (hE' j) (sq_nonneg _) hpp
  have hS1 : dot β (pairMark β q t) (small β p) ^ 2 ≤ markFourth * fourthPrice β :=
    dot_bound (pairMark_cost he hm hb q t) (small_cost he hm hb p)
  have hS2 : (-(cov2 β q t * mean β (small β p))) ^ 2 ≤ markFourth * fourthPrice β := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (cov2_sq he hm hb q t) (cost_mean (small_cost he hm hb p)) (sq_nonneg _)
      markFourth_nonneg
  -- the identity of each component
  have hI (j : Fin 3) : inserted2 β (frame v) j p q t (field (frame v) j p) =
      remainder2 β v j p q t (field (frame v) j p) + cov2 β q t * corr β (frame v) j p p +
        corr β (frame v) j p q / 2 * remainder β v j q t (field (frame v) j p) +
        corr β (frame v) j p t / 2 * remainder β v j t q (field (frame v) j p) +
        corr β (frame v) j p q * corr β (frame v) j q t * corr β (frame v) j t p / 2 := by
    have e0 : mean β (normal β (frame v) j p (field (frame v) j p)) =
        corr β (frame v) j p p := rfl
    have e1 : mean β (normal β (frame v) j t (field (frame v) j p)) =
        corr β (frame v) j t p := rfl
    have e2 : mean β (normal β (frame v) j q (field (frame v) j p)) =
        corr β (frame v) j q p := rfl
    have s1 : corr β (frame v) j t q = corr β (frame v) j q t := corr_swap β v j q t
    have s2 : corr β (frame v) j q p = corr β (frame v) j p q := corr_swap β v j p q
    have s3 : corr β (frame v) j p t = corr β (frame v) j t p := corr_swap β v j t p
    unfold remainder2 remainder
    rw [e0, e1, e2, s1, s2, s3]
    ring
  have hsplit := third_split β v p q t
  have hcs := corr_self_sum β v p
  rw [Fin.sum_univ_three] at hsplit hcs
  have hid : 4 * (third β p q t - wick3 β v p q t) =
      ((((remainder2 β v 0 p q t (field (frame v) 0 p) +
              corr β (frame v) 0 p q / 2 * remainder β v 0 q t (field (frame v) 0 p)) +
            corr β (frame v) 0 p t / 2 * remainder β v 0 t q (field (frame v) 0 p)) +
          ((remainder2 β v 1 p q t (field (frame v) 1 p) +
              corr β (frame v) 1 p q / 2 * remainder β v 1 q t (field (frame v) 1 p)) +
            corr β (frame v) 1 p t / 2 * remainder β v 1 t q (field (frame v) 1 p))) +
        (((remainder2 β v 2 p q t (field (frame v) 2 p) +
              corr β (frame v) 2 p q / 2 * remainder β v 2 q t (field (frame v) 2 p)) +
            corr β (frame v) 2 p t / 2 * remainder β v 2 t q (field (frame v) 2 p)) +
          (dot β (pairMark β q t) (small β p) + -(cov2 β q t * mean β (small β p))))) := by
    unfold wick3
    rw [Fin.sum_univ_three]
    linear_combination hsplit + hI 0 + hI 1 + hI 2 + cov2 β q t * hcs
  have g0 := add_sq_le2 (add_sq_le2 (hD 0) (hP 0)) (hQ 0)
  have g1 := add_sq_le2 (add_sq_le2 (hD 1) (hP 1)) (hQ 1)
  have g2 := add_sq_le2 (add_sq_le2 (hD 2) (hP 2)) (hQ 2)
  have gs := add_sq_le2 hS1 hS2
  have g01 := add_sq_le2 g0 g1
  have g2s := add_sq_le2 g2 gs
  have gall := add_sq_le2 g01 g2s
  rw [← hid] at gall
  have nP := (sq_nonneg _).trans (hP 0)
  have nS := (sq_nonneg _).trans hS1
  have nD := (sq_nonneg _).trans (hD 0)
  have e16 : (4 * (third β p q t - wick3 β v p q t)) ^ 2 =
      16 * (third β p q t - wick3 β v p q t) ^ 2 := by ring
  rw [e16] at gall
  change (third β p q t - wick3 β v p q t) ^ 2 ≤ _
  unfold wickError3
  linarith only [gall, nP, nS, nD]

end

end Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
