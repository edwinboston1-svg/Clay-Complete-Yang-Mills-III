/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D

/-!
# A Wick estimate for four Wilson plaquettes in one axial chart

Namespace `Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson law `law M β` of SU(2) on an even torus; the marks, the signed pairs and the singly
cancelled insertion of the module on the contact cancellation; the doubly cancelled insertion
and its contact estimate of the Wick estimate for three plaquettes (root 2265); the Wick law
of two plaquettes (`wick_bound`).

## What it proves

* `mark_sixth`, `tripleMark_cost`: the sixth moment of a mark, and the second moment of a
  product of three marks, are at most `markSixth`.
* `inserted3_identity`: THE WARD IDENTITY WITH THREE ENERGY INSERTIONS, in the frame adapted to
  a link.
* `remainder3`, `tripleForm`, `tripleForm_apply`: the triply cancelled insertion, a linear form
  of the tested function.
* `insert2_face`, `insert2_row`: the insertion of two marks at the field of a face and at a
  row, each against its three Gaussian terms.
* `triple_row`, `triple_cycle`, `triple_tail`, `triple_contact`: the triply cancelled insertion
  on a row of the Wilson equations (all its main terms cancel), on a Bianchi defect, on a
  distant average, and at the field of a face of the chart.
* `weighted_split`: the Pauli identity under a continuous weight.
* `fourth_wick_bound`: THE WICK LAW OF FOUR PLAQUETTES. For four faces of the chart of `z`,
  the fourth cumulant `cum4` of their marks is within `wickError4` (in the square) of
  `wick4`, one sixteenth of the sum over the three components of the three four-cycles of
  signed pairs.

## The domain of the theorems

SU(2) with its trace, an even torus `M = 2 m`, `m ≥ 2`, every `β > 0`, four faces
`moved z u x` with `x` in the box of radius `2 d`, three radii `K`, `K₁`, `K₂` with
`2 d + 2 K + 1 < r` and `32 (lineLength K)³ ≤ β` and the same for `K₁`, `K₂`. No separation of
the four faces is asked and no hypothesis of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: `hrem` of `cubeFieldFourPointFloor_of_treeLevel_lower_remainder`
(root 1227): the lower bound of Wilson's own connected four-point function of the cube field
by the free four-cycle less a remainder. Here that four-cycle with its remainder is the
kernel's for Wilson's measure at the lattice distances of one chart; the rungs of root 1227
stand at lattice distances outside every chart of this module.
-/

namespace Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D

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
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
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
  {p q t u : Plaquette4D (cube4 M)}

/-! ## Section 1. Rules of real numbers, the sixth moment of a mark, three marks -/

theorem sq3 {a b c A B C : ℝ} (ha : a ^ 2 ≤ A) (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ C) :
    (a + b + c) ^ 2 ≤ 4 * (A + B + C) := by
  have h := add_sq_le2 (add_sq_le2 ha hb) hc
  linarith only [h, sq_nonneg c, hc]

theorem sq4 {a b c d A B C D : ℝ} (ha : a ^ 2 ≤ A) (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ C)
    (hd : d ^ 2 ≤ D) : (a + b + c + d) ^ 2 ≤ 4 * (A + B + C + D) := by
  have h := add_sq_le2 (add_sq_le2 ha hb) (add_sq_le2 hc hd)
  have e : a + b + c + d = a + b + (c + d) := by ring
  rw [e]
  linarith only [h]

theorem sq5 {a b c d f A B C D F : ℝ} (ha : a ^ 2 ≤ A) (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ C)
    (hd : d ^ 2 ≤ D) (hf : f ^ 2 ≤ F) :
    (a + b + c + d + f) ^ 2 ≤ 8 * (A + B + C + D + F) := by
  have h := add_sq_le2 (sq4 ha hb hc hd) hf
  linarith only [h, sq_nonneg f, hf]

/-- The sixth power of a difference is at most thirty-two times the sum of the sixth
    powers. -/
theorem sub_pow_six_le (X c : ℝ) : (X - c) ^ 6 ≤ 32 * (X ^ 6 + c ^ 6) := by
  have h1 : (X - c) ^ 2 ≤ 2 * (X ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (X + c)]
  have h2 : ((X - c) ^ 2) ^ 3 ≤ (2 * (X ^ 2 + c ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 3
  have h3 : (2 * (X ^ 2 + c ^ 2)) ^ 3 ≤ 32 * (X ^ 6 + c ^ 6) := by
    have k := mul_nonneg (add_nonneg (sq_nonneg X) (sq_nonneg c)) (sq_nonneg (X ^ 2 - c ^ 2))
    nlinarith [k]
  calc (X - c) ^ 6 = ((X - c) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (X ^ 2 + c ^ 2)) ^ 3 := h2
    _ ≤ 32 * (X ^ 6 + c ^ 6) := h3

/-- The product of three numbers that are not negative is at most the mean of their cubes. -/
theorem amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

/-- The bound of the sixth moment of a mark. -/
def markSixth : ℝ := 32 * ((8 / Real.exp 1) ^ 6 * 16 + secondPrice ^ 3)

theorem markSixth_nonneg : 0 ≤ markSixth := by
  unfold markSixth secondPrice
  positivity

theorem markPrice_nn : 0 ≤ markPrice := by
  unfold markPrice secondPrice
  positivity

/-- The sixth moment of a mark is at most `markSixth`. -/
theorem mark_sixth (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q : P) :
    (∫ U, mark β q U ^ 6 ∂law M β) ≤ markSixth := by
  have hh := su2_plaquette_moment_bound_4D («N» := N) (p := q) q.2.1.1
    (Or.inl rfl) he hm hb 6
  have hc : Continuous (fun U : Ω ↦ (β * defect q U) ^ 6) :=
    (continuous_const.mul (defect_cont q)).pow 6
  have ha : (∫ U, (β * defect q U) ^ 6 ∂law M β) ≤ (8 / Real.exp 1) ^ 6 * 16 := by
    rw [full β hc]
    exact hh.trans_eq (by push_cast; ring)
  have hc2 : mean β (fun V ↦ β * defect q V) ^ 2 ≤ secondPrice :=
    cost_mean (basic_defect he hm hb q)
  have hc6 : mean β (fun V ↦ β * defect q V) ^ 6 ≤ secondPrice ^ 3 := by
    have h := pow_le_pow_left₀ (sq_nonneg (mean β (fun V ↦ β * defect q V))) hc2 3
    calc mean β (fun V ↦ β * defect q V) ^ 6
        = (mean β (fun V ↦ β * defect q V) ^ 2) ^ 3 := by ring
      _ ≤ secondPrice ^ 3 := h
  have hpt (U : Ω) : mark β q U ^ 6 ≤
      32 * ((β * defect q U) ^ 6 + mean β (fun V ↦ β * defect q V) ^ 6) :=
    sub_pow_six_le _ _
  have hi : Integrable (fun U : Ω ↦
      32 * ((β * defect q U) ^ 6 + mean β (fun V ↦ β * defect q V) ^ 6)) (law M β) :=
    integrable β (continuous_const.mul (hc.add continuous_const))
  refine (integral_mono (integrable β ((mark_cont β q).pow 6)) hi hpt).trans ?_
  rw [integral_const_mul, integral_add (integrable β hc) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  unfold markSixth
  linarith only [ha, hc6]

/-- The product of the marks of three plaquettes. -/
def tripleMark (β : ℝ) (q t u : P) (U : Ω) := mark β q U * pairMark β t u U

theorem tripleMark_cont (β : ℝ) (q t u : P) : Continuous (tripleMark β q t u) :=
  (mark_cont β q).mul (pairMark_cont β t u)

/-- The second moment of the product of three marks is at most `markSixth`. -/
theorem tripleMark_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q t u : P) :
    SqCost β markSixth (tripleMark β q t u) := by
  refine ⟨tripleMark_cont β q t u, ?_⟩
  have hq := mark_sixth he hm hb q
  have ht := mark_sixth he hm hb t
  have hu := mark_sixth he hm hb u
  have hpt (U : Ω) : tripleMark β q t u U ^ 2 ≤
      (mark β q U ^ 6 + mark β t U ^ 6 + mark β u U ^ 6) / 3 := by
    have h := amgm3 (sq_nonneg (mark β q U)) (sq_nonneg (mark β t U)) (sq_nonneg (mark β u U))
    calc tripleMark β q t u U ^ 2 = mark β q U ^ 2 * mark β t U ^ 2 * mark β u U ^ 2 := by
          unfold tripleMark pairMark
          ring
      _ ≤ ((mark β q U ^ 2) ^ 3 + (mark β t U ^ 2) ^ 3 + (mark β u U ^ 2) ^ 3) / 3 := h
      _ = (mark β q U ^ 6 + mark β t U ^ 6 + mark β u U ^ 6) / 3 := by ring
  have hi (s : P) : Integrable (fun U : Ω ↦ mark β s U ^ 6) (law M β) :=
    integrable β ((mark_cont β s).pow 6)
  have hqt : Integrable (fun U : Ω ↦ mark β q U ^ 6 + mark β t U ^ 6) (law M β) :=
    (hi q).add (hi t)
  have hsum : Integrable (fun U : Ω ↦ (mark β q U ^ 6 + mark β t U ^ 6 + mark β u U ^ 6) / 3)
      (law M β) := (hqt.add (hi u)).div_const 3
  refine (integral_mono (integrable β ((tripleMark_cont β q t u).pow 2)) hsum hpt).trans ?_
  rw [integral_div, integral_add hqt (hi u), integral_add (hi q) (hi t)]
  linarith only [hq, ht, hu]

/-- The third cumulant of three marks is at most the root of `markPrice * markFourth`. -/
theorem third_sq (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (q t u : P) :
    third β q t u ^ 2 ≤ markPrice * markFourth :=
  dot_bound (mark_cost he hm hb q) (pairMark_cost he hm hb t u)

/-! ## Section 2. The insertion of three marks, and its Ward identity -/

/-- The product of three marks against a field component of `p` times a tested function. -/
def inserted3 (β : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p q t u : P) (Z : Ω → ℝ) :=
  dot β (tripleMark β q t u) (normal β B j p Z)

/-- The triply cancelled insertion. -/
def remainder3 (β : ℝ) (v : S) (j : Fin 3) (p q t u : P) (Z : Ω → ℝ) :=
  inserted3 β (frame v) j p q t u Z - third β q t u * mean β (normal β (frame v) j p Z) -
    corr β (frame v) j p q / 2 * inserted2 β (frame v) j q t u Z -
    corr β (frame v) j p t / 2 * inserted2 β (frame v) j t q u Z -
    corr β (frame v) j p u / 2 * inserted2 β (frame v) j u q t Z

/-- **The Ward identity with three energy insertions**, in the frame adapted to the link
    `e`. -/
theorem inserted3_identity (hm : 2 ≤ M) (β : ℝ) (v : S) (j : Fin 3) (p q t u : P)
    {y : P} (hy : Bypass e y) :
    let B := adapted v e y
    inserted3 β B j p q t u (row e B j) =
      incidence e p * mean β (fun U ↦ tripleMark β q t u U * face p U) +
        incidence e q * dot β (pairMark β t u) (pair β B j p q) +
        incidence e t * dot β (pairMark β q u) (pair β B j p t) +
        incidence e u * dot β (pairMark β q t) (pair β B j p u) := by
  intro B
  let g := fixedSite v e y
  let C := fixedFrames v e y
  let f (U : Ω) := mark β q U * mark β t U * mark β u U * field B j p U
  let df (U : Ω) := incidence e p * (tripleMark β q t u U * face p U) +
    incidence e q * (pairMark β t u U * pair β B j p q U) +
    incidence e t * (pairMark β q u U * pair β B j p t U) +
    incidence e u * (pairMark β q t U * pair β B j p u U)
  have hg : Continuous g := fixedSite_cont _ _ _
  have hge : Fixed e g := site_fixed hm v hy
  have hce : ∀ s, s ∉ linkStaplePlaquettes N e → Fixed e (C s) :=
    fun s _ ↦ frames_fixed hm v hy s
  have hB : ∀ s, Continuous (B s) := adapted_cont v e y
  have hf : Continuous f :=
    (((mark_cont β q).mul (mark_cont β t)).mul (mark_cont β u)).mul (field_cont hB j p)
  have hs : Continuous (fun U ↦ tripleMark β q t u U * face p U) :=
    (tripleMark_cont β q t u).mul (face_cont p)
  have hpq : Continuous (pair β B j p q) := normal_cont β hB j p (field_cont hB j q)
  have hpt : Continuous (pair β B j p t) := normal_cont β hB j p (field_cont hB j t)
  have hpu : Continuous (pair β B j p u) := normal_cont β hB j p (field_cont hB j u)
  have h1c : Continuous (fun U ↦ pairMark β t u U * pair β B j p q U) :=
    (pairMark_cont β t u).mul hpq
  have h2c : Continuous (fun U ↦ pairMark β q u U * pair β B j p t U) :=
    (pairMark_cont β q u).mul hpt
  have h3c : Continuous (fun U ↦ pairMark β q t U * pair β B j p u U) :=
    (pairMark_cont β q t).mul hpu
  have hd : Continuous df :=
    (((continuous_const.mul hs).add (continuous_const.mul h1c)).add
      (continuous_const.mul h2c)).add (continuous_const.mul h3c)
  have hh (U τ₀) : HasDerivAt (fun τ ↦ f (move e g j τ U)) (df (move e g j τ₀ U)) τ₀ := by
    refine ((((mark_deriv hm β hge C j q U τ₀).mul (mark_deriv hm β hge C j t U τ₀)).mul
      (mark_deriv hm β hge C j u U τ₀)).mul (field_deriv hm hge hce j p U τ₀)).congr_deriv ?_
    unfold df pair tripleMark pairMark B adapted g C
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
      tripleMark β q t u U * normal β B j p (row e B j) U := by
    rw [force_divergence hm e g C]
    change β * (mark β q U * mark β t U * mark β u U * field B j p U) * row e B j U =
      mark β q U * (mark β t U * mark β u U) * (β * (field B j p U * row e B j U))
    ring
  simp_rw [heq] at ha
  refine (sub_eq_zero.mp ha).symm.trans ?_
  have i0 := (integrable β hs).const_mul (incidence e p)
  have i1 := (integrable β h1c).const_mul (incidence e q)
  have i2 := (integrable β h2c).const_mul (incidence e t)
  have i3 := (integrable β h3c).const_mul (incidence e u)
  have i01 : Integrable (fun U : Ω ↦ incidence e p * (tripleMark β q t u U * face p U) +
      incidence e q * (pairMark β t u U * pair β B j p q U)) (law M β) := i0.add i1
  have i012 : Integrable (fun U : Ω ↦ incidence e p * (tripleMark β q t u U * face p U) +
      incidence e q * (pairMark β t u U * pair β B j p q U) +
      incidence e t * (pairMark β q u U * pair β B j p t U)) (law M β) := i01.add i2
  unfold mean df
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-! ## Section 3. The changes between the common frame and the adapted frame -/

/-- The insertion of three marks at a row changes little between the two frames. -/
theorem inserted3_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3) (q t u : P) (hp : inBox4D R (p.1 + v)) :
    (inserted3 β (frame v) j p q t u (row e (frame v) j) -
      inserted3 β (adapted v e y) j p q t u (row e (adapted v e y) j)) ^ 2 ≤
        markSixth * (fluxBound R / β) := by
  have h₁ := flux_cont e (frame_cont v) j p
  have h₂ := flux_cont e (adapted_cont v e y) j p
  have ht := scaled_sq hb (h₁.sub h₂) (flux_error he hm hb hin y j hp)
  change SqCost β (fluxBound R / β) (fun U ↦
    β * (flux e (frame v) j p U - flux e (adapted v e y) j p U)) at ht
  simp_rw [mul_sub] at ht
  have hh := dot_bound (tripleMark_cost he hm hb q t u) ht
  have h₃ : Continuous (fun U ↦ β * flux e (frame v) j p U) := continuous_const.mul h₁
  have h₄ : Continuous (fun U ↦ β * flux e (adapted v e y) j p U) := continuous_const.mul h₂
  rw [dot_sub_right (tripleMark_cont β q t u) h₃ h₄] at hh
  exact hh

/-- The three marks against the face of `p`: twice their third cumulant, up to `1 / β`. -/
theorem tripleMark_face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p q t u : P) :
    (mean β (fun U ↦ tripleMark β q t u U * face p U) - 2 * third β q t u) ^ 2 ≤
      markSixth * secondPrice / β ^ 2 := by
  have hh := dot_bound (tripleMark_cost he hm hb q t u) (basic_defect he hm hb p)
  have hpc : Continuous (fun U ↦ tripleMark β q t u U * face p U) :=
    (tripleMark_cont β q t u).mul (face_cont p)
  have hm' : dot β (tripleMark β q t u) (fun U ↦ β * defect p U) =
      -β * (mean β (fun U ↦ tripleMark β q t u U * face p U) - 2 * third β q t u) := by
    have hf (U : Ω) : tripleMark β q t u U * (β * defect p U) =
        β * (2 * tripleMark β q t u U - tripleMark β q t u U * face p U) := by
      unfold defect
      ring
    have e3 : third β q t u = ∫ U, tripleMark β q t u U ∂law M β := rfl
    rw [e3]
    unfold dot mean
    simp_rw [hf]
    rw [integral_const_mul, integral_sub
      ((integrable β (tripleMark_cont β q t u)).const_mul 2) (integrable β hpc),
      integral_const_mul]
    ring
  rw [hm', mul_pow, neg_sq] at hh
  rwa [le_div_iff₀ (by positivity : 0 < β ^ 2), mul_comm]

/-- Two marks against a pair change little between the two frames. -/
theorem pairMarked_pair_change (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (y : P) (j : Fin 3) (a b : P) {x : P}
    (hp : inBox4D R (p.1 + v)) (hx : inBox4D R (x.1 + v)) :
    (inserted2 β (frame v) j p a b (field (frame v) j x) -
      dot β (pairMark β a b) (pair β (adapted v e y) j p x)) ^ 2 ≤
        markFourth * (changePrice R / β) := by
  have h := changePair_bound he hm hb (frame_cont v) (adapted_cont v e y)
    j (frame_close hin y p hp) (frame_close hin y x hx)
  have ht := scaled_sq hb (changePair_cont (frame_cont v) (adapted_cont v e y) j p x) h
  have hh := dot_bound (pairMark_cost he hm hb a b) ht
  have h₁ : Continuous (pair β (frame v) j p x) :=
    normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j x)
  have h₂ : Continuous (pair β (adapted v e y) j p x) :=
    normal_cont β (adapted_cont v e y) j p (field_cont (adapted_cont v e y) j x)
  have e₁ : (fun U ↦ β * changePair (frame v) (adapted v e y) j p x U) =
      fun U ↦ pair β (frame v) j p x U - pair β (adapted v e y) j p x U := by
    funext U
    unfold changePair pair
    ring
  rw [e₁, dot_sub_right (pairMark_cont β a b) h₁ h₂] at hh
  exact hh

/-! ## Section 4. The insertion of two marks against its three Gaussian terms -/

/-- The price of the insertion of two marks at the field of a face. -/
def facePrice (C2 C1 : ℝ) : ℝ := 4 * (C2 + productPrice / 4 * C1 + productPrice / 4 * C1)

/-- The insertion of two marks at the field of a face is its three Gaussian terms up to the
    doubly cancelled insertion and two singly cancelled insertions. -/
theorem insert2_face (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (j : Fin 3)
    (x a b w : P) {C2 C1 : ℝ}
    (h2 : remainder2 β v j x a b (field (frame v) j w) ^ 2 ≤ C2)
    (h1 : remainder β v j a b (field (frame v) j w) ^ 2 ≤ C1)
    (h1' : remainder β v j b a (field (frame v) j w) ^ 2 ≤ C1) :
    (inserted2 β (frame v) j x a b (field (frame v) j w) -
      (cov2 β a b * corr β (frame v) j x w +
        corr β (frame v) j x a / 2 * (corr β (frame v) j a b / 2 * corr β (frame v) j b w) +
        corr β (frame v) j x b / 2 *
          (corr β (frame v) j b a / 2 * corr β (frame v) j a w))) ^ 2 ≤ facePrice C2 C1 := by
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc x a)
  have b2 : (corr β (frame v) j x a / 2 * remainder β v j a b (field (frame v) j w)) ^ 2 ≤
      productPrice / 4 * C1 := by
    rw [mul_pow]
    exact mul_le_mul (hc x a) h1 (sq_nonneg _) hpp
  have b3 : (corr β (frame v) j x b / 2 * remainder β v j b a (field (frame v) j w)) ^ 2 ≤
      productPrice / 4 * C1 := by
    rw [mul_pow]
    exact mul_le_mul (hc x b) h1' (sq_nonneg _) hpp
  have key := sq3 h2 b2 b3
  refine le_trans (le_of_eq ?_) (key.trans_eq rfl)
  congr 1
  have e0 : mean β (normal β (frame v) j x (field (frame v) j w)) =
      corr β (frame v) j x w := rfl
  have e1 : mean β (normal β (frame v) j b (field (frame v) j w)) =
      corr β (frame v) j b w := rfl
  have e2 : mean β (normal β (frame v) j a (field (frame v) j w)) =
      corr β (frame v) j a w := rfl
  unfold remainder2 remainder
  rw [e0, e1, e2]
  ring

/-- The price of the insertion of two marks at a row. -/
def rowExpandPrice (β : ℝ) (R : ℕ) (Cq Ct : ℝ) : ℝ :=
  8 * (rowPrice2 β R Cq Ct + markFourth * divCost β R + productPrice / 4 * divPrice β R +
    productPrice / 4 * (productPrice / 4 * divCost β R) + productPrice / 4 * divPrice β R +
    productPrice / 4 * (productPrice / 4 * divCost β R))

/-- The insertion of two marks at a row of the Wilson equations is its three Gaussian terms up
    to `rowExpandPrice`. -/
theorem insert2_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (j : Fin 3) {x a b : P}
    (hx : inBox4D R (x.1 + v)) (ha : inBox4D R (a.1 + v)) (hb' : inBox4D R (b.1 + v))
    {Cq Ct : ℝ}
    (hcq : remainder β v j x b (field (frame v) j a) ^ 2 ≤ Cq)
    (hct : remainder β v j x a (field (frame v) j b) ^ 2 ≤ Ct) :
    (inserted2 β (frame v) j x a b (row e (frame v) j) -
      (cov2 β a b * (2 * incidence e x) +
        corr β (frame v) j x a / 2 * (corr β (frame v) j a b / 2 * (2 * incidence e b)) +
        corr β (frame v) j x b / 2 *
          (corr β (frame v) j b a / 2 * (2 * incidence e a)))) ^ 2 ≤
      rowExpandPrice β R Cq Ct := by
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc x a)
  have b1 := double_row he hm hb hin j hx ha hb' hcq hct
  have b2 : (cov2 β a b * (mean β (normal β (frame v) j x (row e (frame v) j)) -
      2 * incidence e x)) ^ 2 ≤ markFourth * divCost β R := by
    rw [mul_pow]
    exact mul_le_mul (cov2_sq he hm hb a b) (plain_row he hm hb hin j hx) (sq_nonneg _)
      markFourth_nonneg
  have b3 : (corr β (frame v) j x a / 2 * remainder β v j a b (row e (frame v) j)) ^ 2 ≤
      productPrice / 4 * divPrice β R := by
    rw [mul_pow]
    exact mul_le_mul (hc x a) (remainder_row he hm hb hin j ha hb') (sq_nonneg _) hpp
  have b4 : (corr β (frame v) j x a / 2 * (corr β (frame v) j a b / 2 *
      (mean β (normal β (frame v) j b (row e (frame v) j)) - 2 * incidence e b))) ^ 2 ≤
      productPrice / 4 * (productPrice / 4 * divCost β R) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (hc x a)
      (mul_le_mul (hc a b) (plain_row he hm hb hin j hb') (sq_nonneg _) hpp)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpp
  have b5 : (corr β (frame v) j x b / 2 * remainder β v j b a (row e (frame v) j)) ^ 2 ≤
      productPrice / 4 * divPrice β R := by
    rw [mul_pow]
    exact mul_le_mul (hc x b) (remainder_row he hm hb hin j hb' ha) (sq_nonneg _) hpp
  have b6 : (corr β (frame v) j x b / 2 * (corr β (frame v) j b a / 2 *
      (mean β (normal β (frame v) j a (row e (frame v) j)) - 2 * incidence e a))) ^ 2 ≤
      productPrice / 4 * (productPrice / 4 * divCost β R) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (hc x b)
      (mul_le_mul (hc b a) (plain_row he hm hb hin j ha) (sq_nonneg _) hpp)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpp
  have key := add_sq_le2 (sq3 b1 b2 b3) (sq3 b4 b5 b6)
  refine le_trans (le_of_eq ?_) (key.trans_eq ?_)
  · congr 1
    unfold remainder2 remainder
    ring
  · unfold rowExpandPrice
    ring

/-! ## Section 5. The triply cancelled insertion on a row of the Wilson equations -/

/-- The price of the triply cancelled insertion on a row. -/
def rowPrice3 (β : ℝ) (R : ℕ) (C2 C1 : ℝ) : ℝ :=
  4 * (4 * (markSixth * (fluxBound R / β) + markSixth * secondPrice / β ^ 2 +
      markPrice * markFourth * divCost β R + markFourth * (changePrice R / β)) +
    4 * (markFourth * (changePrice R / β) + markFourth * (changePrice R / β) +
      facePrice C2 C1 + facePrice C2 C1) +
    4 * (facePrice C2 C1 + productPrice / 4 * rowExpandPrice β R C1 C1 +
      productPrice / 4 * rowExpandPrice β R C1 C1 +
      productPrice / 4 * rowExpandPrice β R C1 C1))

/-- **The triply cancelled insertion on a row of the Wilson equations.** All its main terms
    cancel; its square is at most `rowPrice3`, with `C2` a bound of the three doubly cancelled
    insertions and `C1` a bound of the six singly cancelled insertions at the fields of `q`,
    `t`, `u`. -/
theorem triple_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hin : inside v R e) (j : Fin 3)
    (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v)) (htb : inBox4D R (t.1 + v))
    (hub : inBox4D R (u.1 + v)) {C2 C1 : ℝ}
    (h2q : remainder2 β v j p t u (field (frame v) j q) ^ 2 ≤ C2)
    (h2t : remainder2 β v j p q u (field (frame v) j t) ^ 2 ≤ C2)
    (h2u : remainder2 β v j p q t (field (frame v) j u) ^ 2 ≤ C2)
    (k₁ : remainder β v j t u (field (frame v) j q) ^ 2 ≤ C1)
    (k₂ : remainder β v j u t (field (frame v) j q) ^ 2 ≤ C1)
    (k₃ : remainder β v j q u (field (frame v) j t) ^ 2 ≤ C1)
    (k₄ : remainder β v j u q (field (frame v) j t) ^ 2 ≤ C1)
    (k₅ : remainder β v j q t (field (frame v) j u) ^ 2 ≤ C1)
    (k₆ : remainder β v j t q (field (frame v) j u) ^ 2 ≤ C1) :
    remainder3 β v j p q t u (row e (frame v) j) ^ 2 ≤ rowPrice3 β R C2 C1 := by
  obtain ⟨y, hy⟩ := bypass_exists e
  have hinc (x X : ℝ) (hx : x ^ 2 ≤ X) (s : P) : (incidence e s * x) ^ 2 ≤ X := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (incidence_bound e s)).trans hx
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc p q)
  have b1 := inserted3_change he hm hb hin y j q t u hp
  have b2 := hinc _ _ (tripleMark_face he hm hb p q t u) p
  have b3 : (-(third β q t u * (mean β (normal β (frame v) j p (row e (frame v) j)) -
      2 * incidence e p))) ^ 2 ≤ markPrice * markFourth * divCost β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (third_sq he hm hb q t u) (plain_row he hm hb hin j hp) (sq_nonneg _)
      (mul_nonneg markPrice_nn markFourth_nonneg)
  have b4 : (-(incidence e q * (inserted2 β (frame v) j p t u (field (frame v) j q) -
      dot β (pairMark β t u) (pair β (adapted v e y) j p q)))) ^ 2 ≤
      markFourth * (changePrice R / β) :=
    (neg_sq _).trans_le (hinc _ _ (pairMarked_pair_change he hm hb hin y j t u hp hq) q)
  have b5 : (-(incidence e t * (inserted2 β (frame v) j p q u (field (frame v) j t) -
      dot β (pairMark β q u) (pair β (adapted v e y) j p t)))) ^ 2 ≤
      markFourth * (changePrice R / β) :=
    (neg_sq _).trans_le (hinc _ _ (pairMarked_pair_change he hm hb hin y j q u hp htb) t)
  have b6 : (-(incidence e u * (inserted2 β (frame v) j p q t (field (frame v) j u) -
      dot β (pairMark β q t) (pair β (adapted v e y) j p u)))) ^ 2 ≤
      markFourth * (changePrice R / β) :=
    (neg_sq _).trans_le (hinc _ _ (pairMarked_pair_change he hm hb hin y j q t hp hub) u)
  have b7 := hinc _ _ (insert2_face he hm hb v j p t u q h2q k₁ k₂) q
  have b8 := hinc _ _ (insert2_face he hm hb v j p q u t h2t k₃ k₄) t
  have b9 := hinc _ _ (insert2_face he hm hb v j p q t u h2u k₅ k₆) u
  have b10 : (-(corr β (frame v) j p q / 2 *
      (inserted2 β (frame v) j q t u (row e (frame v) j) -
        (cov2 β t u * (2 * incidence e q) +
          corr β (frame v) j q t / 2 * (corr β (frame v) j t u / 2 * (2 * incidence e u)) +
          corr β (frame v) j q u / 2 *
            (corr β (frame v) j u t / 2 * (2 * incidence e t)))))) ^ 2 ≤
      productPrice / 4 * rowExpandPrice β R C1 C1 := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p q) (insert2_row he hm hb hin j hq htb hub k₃ k₅) (sq_nonneg _) hpp
  have b11 : (-(corr β (frame v) j p t / 2 *
      (inserted2 β (frame v) j t q u (row e (frame v) j) -
        (cov2 β q u * (2 * incidence e t) +
          corr β (frame v) j t q / 2 * (corr β (frame v) j q u / 2 * (2 * incidence e u)) +
          corr β (frame v) j t u / 2 *
            (corr β (frame v) j u q / 2 * (2 * incidence e q)))))) ^ 2 ≤
      productPrice / 4 * rowExpandPrice β R C1 C1 := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p t) (insert2_row he hm hb hin j htb hq hub k₁ k₆) (sq_nonneg _) hpp
  have b12 : (-(corr β (frame v) j p u / 2 *
      (inserted2 β (frame v) j u q t (row e (frame v) j) -
        (cov2 β q t * (2 * incidence e u) +
          corr β (frame v) j u q / 2 * (corr β (frame v) j q t / 2 * (2 * incidence e t)) +
          corr β (frame v) j u t / 2 *
            (corr β (frame v) j t q / 2 * (2 * incidence e q)))))) ^ 2 ≤
      productPrice / 4 * rowExpandPrice β R C1 C1 := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p u) (insert2_row he hm hb hin j hub hq htb k₂ k₄) (sq_nonneg _) hpp
  have h3 : inserted3 β (adapted v e y) j p q t u (row e (adapted v e y) j) =
      incidence e p * mean β (fun U ↦ tripleMark β q t u U * face p U) +
        incidence e q * dot β (pairMark β t u) (pair β (adapted v e y) j p q) +
        incidence e t * dot β (pairMark β q u) (pair β (adapted v e y) j p t) +
        incidence e u * dot β (pairMark β q t) (pair β (adapted v e y) j p u) :=
    inserted3_identity (by omega) β v j p q t u hy
  have key := sq3 (sq4 b1 b2 b3 b4) (sq4 b5 b6 b7 b8) (sq4 b9 b10 b11 b12)
  refine le_trans (le_of_eq ?_) (key.trans_eq rfl)
  congr 1
  unfold remainder3
  linear_combination h3

/-! ## Section 6. On a Bianchi defect and on a distant average -/

/-- The price of the triply cancelled insertion on a Bianchi defect. -/
def cycPrice3 (β : ℝ) (R : ℕ) : ℝ :=
  8 * (markSixth * cycleCost β R + markPrice * markFourth * cycleCost β R +
    productPrice / 4 * (markFourth * cycleCost β R) +
    productPrice / 4 * (markFourth * cycleCost β R) +
    productPrice / 4 * (markFourth * cycleCost β R))

/-- **The triply cancelled insertion on a Bianchi defect.** -/
theorem triple_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q t u : P) (x : S) (l k c : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    remainder3 β v j p q t u (cycleDiff v j x l k c) ^ 2 ≤ cycPrice3 β R := by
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
  have b1 : inserted3 β (frame v) j p q t u F ^ 2 ≤ markSixth * cycleCost β R :=
    dot_bound (tripleMark_cost he hm hb q t u) (hn p)
  have b2 : (-(third β q t u * mean β (normal β (frame v) j p F))) ^ 2 ≤
      markPrice * markFourth * cycleCost β R := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (third_sq he hm hb q t u) (cost_mean (hn p)) (sq_nonneg _)
      (mul_nonneg markPrice_nn markFourth_nonneg)
  have b3 : (-(corr β (frame v) j p q / 2 * inserted2 β (frame v) j q t u F)) ^ 2 ≤
      productPrice / 4 * (markFourth * cycleCost β R) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p q) (dot_bound (pairMark_cost he hm hb t u) (hn q)) (sq_nonneg _) hpp
  have b4 : (-(corr β (frame v) j p t / 2 * inserted2 β (frame v) j t q u F)) ^ 2 ≤
      productPrice / 4 * (markFourth * cycleCost β R) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p t) (dot_bound (pairMark_cost he hm hb q u) (hn t)) (sq_nonneg _) hpp
  have b5 : (-(corr β (frame v) j p u / 2 * inserted2 β (frame v) j u q t F)) ^ 2 ≤
      productPrice / 4 * (markFourth * cycleCost β R) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p u) (dot_bound (pairMark_cost he hm hb q t) (hn u)) (sq_nonneg _) hpp
  have key := sq5 b1 b2 b3 b4 b5
  change remainder3 β v j p q t u F ^ 2 ≤ _
  refine le_trans (le_of_eq ?_) (key.trans_eq rfl)
  congr 1

/-- The constant of the triply cancelled insertion at a distant average. -/
def tailConstant3 : ℝ :=
  8 * (markSixth + markPrice * markFourth + productPrice / 4 * markFourth +
    productPrice / 4 * markFourth + productPrice / 4 * markFourth) * mixConstant

/-- **The triply cancelled insertion at a distant average.** -/
theorem triple_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (p q t u : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    remainder3 β v j p q t u Y ^ 2 ≤ tailConstant3 / K := by
  have hx (s : P) := mixCost he hm hb v j s Y hK hy
  have hc (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc p q)
  have b1 : inserted3 β (frame v) j p q t u Y ^ 2 ≤ markSixth * (mixConstant / (K : ℝ)) :=
    dot_bound (tripleMark_cost he hm hb q t u) (hx p)
  have b2 : (-(third β q t u * mean β (normal β (frame v) j p Y))) ^ 2 ≤
      markPrice * markFourth * (mixConstant / (K : ℝ)) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (third_sq he hm hb q t u) (cost_mean (hx p)) (sq_nonneg _)
      (mul_nonneg markPrice_nn markFourth_nonneg)
  have b3 : (-(corr β (frame v) j p q / 2 * inserted2 β (frame v) j q t u Y)) ^ 2 ≤
      productPrice / 4 * (markFourth * (mixConstant / (K : ℝ))) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p q) (dot_bound (pairMark_cost he hm hb t u) (hx q)) (sq_nonneg _) hpp
  have b4 : (-(corr β (frame v) j p t / 2 * inserted2 β (frame v) j t q u Y)) ^ 2 ≤
      productPrice / 4 * (markFourth * (mixConstant / (K : ℝ))) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p t) (dot_bound (pairMark_cost he hm hb q u) (hx t)) (sq_nonneg _) hpp
  have b5 : (-(corr β (frame v) j p u / 2 * inserted2 β (frame v) j u q t Y)) ^ 2 ≤
      productPrice / 4 * (markFourth * (mixConstant / (K : ℝ))) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (hc p u) (dot_bound (pairMark_cost he hm hb q t) (hx u)) (sq_nonneg _) hpp
  have key := sq5 b1 b2 b3 b4 b5
  refine le_trans (le_of_eq ?_) (key.trans_eq ?_)
  · congr 1
  · unfold tailConstant3
    ring

/-! ## Section 7. The triply cancelled insertion as a linear form, and its contact estimate -/

/-- The insertion of two marks as a linear form of the tested function. -/
def insert2Form (β : ℝ) (v : S) (j : Fin 3) (x a b : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  dotF β ⟨fun U ↦ pairMark β a b U * (β * field (frame v) j x U),
    (pairMark_cont β a b).mul (continuous_const.mul (field_cont (frame_cont v) j x))⟩

theorem insert2Form_apply (β : ℝ) (v : S) (j : Fin 3) (x a b : P) (Z : C(Ω, ℝ)) :
    insert2Form β v j x a b Z = inserted2 β (frame v) j x a b Z := by
  change dot β (fun U ↦ pairMark β a b U * (β * field (frame v) j x U)) Z = _
  unfold inserted2 dot
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change pairMark β a b U * (β * field (frame v) j x U) * Z U =
    pairMark β a b U * (β * (field (frame v) j x U * Z U))
  ring

/-- The triply cancelled insertion as a linear form of the tested function. -/
def tripleForm (β : ℝ) (v : S) (j : Fin 3) (p q t u : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  dotF β ⟨fun U ↦ tripleMark β q t u U * (β * field (frame v) j p U),
      (tripleMark_cont β q t u).mul (continuous_const.mul (field_cont (frame_cont v) j p))⟩ -
    third β q t u • dotF β ⟨fun U ↦ β * field (frame v) j p U,
      continuous_const.mul (field_cont (frame_cont v) j p)⟩ -
    (corr β (frame v) j p q / 2) • insert2Form β v j q t u -
    (corr β (frame v) j p t / 2) • insert2Form β v j t q u -
    (corr β (frame v) j p u / 2) • insert2Form β v j u q t

theorem tripleForm_apply (β : ℝ) (v : S) (j : Fin 3) (p q t u : P) (Z : C(Ω, ℝ)) :
    tripleForm β v j p q t u Z = remainder3 β v j p q t u Z := by
  have e1 : dot β (fun U ↦ tripleMark β q t u U * (β * field (frame v) j p U)) Z =
      inserted3 β (frame v) j p q t u Z := by
    unfold inserted3 dot
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change tripleMark β q t u U * (β * field (frame v) j p U) * Z U =
      tripleMark β q t u U * (β * (field (frame v) j p U * Z U))
    ring
  have e2 : dot β (fun U ↦ β * field (frame v) j p U) Z =
      mean β (normal β (frame v) j p Z) := by
    unfold dot mean
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change β * field (frame v) j p U * Z U = β * (field (frame v) j p U * Z U)
    ring
  simp only [tripleForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    dotF_apply, ContinuousMap.coe_mk, insert2Form_apply]
  rw [e1, e2]
  rfl

/-- The price of the triply cancelled insertion at the field of a face. -/
def contactPrice3 (β : ℝ) (r K : ℕ) (C2 C1 : ℝ) : ℝ :=
  2 * (tailConstant3 / (K : ℝ) +
    smoothingCost K (32 * rowPrice3 β (width r) C2 C1 + 128 * cycPrice3 β (width r)))

/-- **The triply cancelled insertion at the field of a face of the chart.** -/
theorem triple_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (w : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d))
    (hp : inBox4D (width r) (p.1 + chart r z))
    (hq : inBox4D (width r) (q.1 + chart r z))
    (htb : inBox4D (width r) (t.1 + chart r z))
    (hub : inBox4D (width r) (u.1 + chart r z))
    {C2 C1 : ℝ}
    (h2q : remainder2 β (chart r z) j p t u (field (frame (chart r z)) j q) ^ 2 ≤ C2)
    (h2t : remainder2 β (chart r z) j p q u (field (frame (chart r z)) j t) ^ 2 ≤ C2)
    (h2u : remainder2 β (chart r z) j p q t (field (frame (chart r z)) j u) ^ 2 ≤ C2)
    (k₁ : remainder β (chart r z) j t u (field (frame (chart r z)) j q) ^ 2 ≤ C1)
    (k₂ : remainder β (chart r z) j u t (field (frame (chart r z)) j q) ^ 2 ≤ C1)
    (k₃ : remainder β (chart r z) j q u (field (frame (chart r z)) j t) ^ 2 ≤ C1)
    (k₄ : remainder β (chart r z) j u q (field (frame (chart r z)) j t) ^ 2 ≤ C1)
    (k₅ : remainder β (chart r z) j q t (field (frame (chart r z)) j u) ^ 2 ≤ C1)
    (k₆ : remainder β (chart r z) j t q (field (frame (chart r z)) j u) ^ 2 ≤ C1) :
    remainder3 β (chart r z) j p q t u (readFace z (chart r z) j w x) ^ 2 ≤
      contactPrice3 β r K C2 C1 := by
  let v := chart r z
  let J := tripleForm β v j p q t u
  have hJ (Z : C(Ω, ℝ)) : J Z = remainder3 β v j p q t u Z :=
    tripleForm_apply β v j p q t u Z
  let f := values J v (origin z w) j w.1.2.1.1 w.1.2.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) : lapZ4 f (x + y) ^ 2 ≤
      32 * rowPrice3 β (width r) C2 C1 + 128 * cycPrice3 β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact zero_source (by omega) J v (origin z w) j _ _ (x + y)
      (local_stencil hM z w (by omega))
      (fun e' hin ↦ by
        rw [hJ]
        exact triple_row he hm hb hin j hp hq htb hub h2q h2t h2u k₁ k₂ k₃ k₄ k₅ k₆)
      (fun y' i hy' h' ↦ by
        rw [hJ]
        exact triple_cycle he hm hb v j p q t u y' i _ _ hy' h')
  have hs := scalar_smear hK f x h
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j w hx
  have hl : J (displaced r K z j w x) ^ 2 ≤ tailConstant3 / K := by
    rw [hJ]
    exact triple_tail he hm hb v j p q t u _ hK hy
  have e : J (displaced r K z j w x) = smear K (fun y ↦ f (x + y)) := by
    simp only [displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,smear,f,values,v]
  rw [e] at hl
  rw [← hJ, readFace_eq]
  change f x ^ 2 ≤ _
  unfold contactPrice3
  linarith only [hl,hs,sq_nonneg (f x - 2 * smear K (fun y ↦ f (x + y)))]

/-! ## Section 8. The fourth cumulant of four marks and its Wick law -/

/-- The mean of the product of four marks. -/
def fourth (β : ℝ) (p q t u : P) := mean β (fun U ↦ mark β p U * tripleMark β q t u U)

/-- The fourth cumulant of the marks of four plaquettes. -/
def cum4 (β : ℝ) (p q t u : P) :=
  fourth β p q t u - cov2 β p q * cov2 β t u - cov2 β p t * cov2 β q u -
    cov2 β p u * cov2 β q t

/-- The Wick value of the fourth cumulant: one sixteenth of the sum over the three components
    of the three four-cycles of signed pairs. -/
def wick4 (β : ℝ) (v : S) (p q t u : P) :=
  (∑ j, (corr β (frame v) j p q * corr β (frame v) j q t * corr β (frame v) j t u *
        corr β (frame v) j p u +
      corr β (frame v) j p q * corr β (frame v) j q u * corr β (frame v) j t u *
        corr β (frame v) j p t +
      corr β (frame v) j p t * corr β (frame v) j q t * corr β (frame v) j q u *
        corr β (frame v) j p u)) / 16

/-- The covariance of two marks in the two orders of the library. -/
theorem cov2_eq_covariance (β : ℝ) (p q : P) : cov2 β p q = covariance β p q :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- **The Pauli identity under a continuous weight.** -/
theorem weighted_split (β : ℝ) (v : S) (p : P) {W : Ω → ℝ} (hW : Continuous W) :
    4 * mean β (fun U ↦ mark β p U * W U) =
      (∑ j, dot β W (normal β (frame v) j p (field (frame v) j p))) + dot β W (small β p) -
        4 * mean β (fun V ↦ β * defect p V) * mean β W := by
  let c := mean β (fun V ↦ β * defect p V)
  let f (j : Fin 3) (U : Ω) := W U * pair β (frame v) j p p U
  let g (U : Ω) := W U * small β p U
  have hf (j) : Continuous (f j) :=
    hW.mul (normal_cont β (frame_cont v) j p (field_cont (frame_cont v) j p))
  have hg : Continuous g := hW.mul (continuous_const.mul ((defect_cont p).pow 2))
  have h (U : Ω) : 4 * (mark β p U * W U) = ((∑ j, f j U) + g U) - 4 * c * W U := by
    have hs : 4 * defect p U = (∑ j, field (frame v) j p U ^ 2) + defect p U ^ 2 := by
      have h' := split (frame v p U) (plaquetteHolonomy4D U p)
      unfold defect face field
      unfold power at h'
      linarith only [h']
    change 4 * ((β * defect p U - c) * W U) = _
    simp only [f, g, pair, small, ← Finset.mul_sum, ← sq]
    linear_combination (W U * β) * hs
  unfold mean dot
  rw [← integral_const_mul]
  simp_rw [h]
  have hi (j) (_ : j ∈ Finset.univ) := integrable β (hf j)
  have hl : Integrable (fun U ↦ (∑ j, f j U) + g U) (law M β) :=
    (integrable_finsetSum _ hi).add (integrable β hg)
  rw [integral_sub hl ((integrable β hW).const_mul (4 * c)),
    integral_add (integrable_finsetSum _ hi) (integrable β hg),
    integral_finsetSum _ hi, integral_const_mul]
  rfl

/-- The price of one component of the Pauli split in the Wick law of four plaquettes. -/
def componentPrice4 (β : ℝ) (r K K₁ K₂ : ℕ) : ℝ :=
  4 * (contactPrice3 β r K
      (contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂))
      (contactPrice β r K₂) +
    productPrice / 4 * facePrice
      (contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂))
      (contactPrice β r K₂) +
    productPrice / 4 * facePrice
      (contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂))
      (contactPrice β r K₂) +
    productPrice / 4 * facePrice
      (contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂))
      (contactPrice β r K₂))

/-- The error of the Wick law of four plaquettes. -/
def wickError4 (β : ℝ) (r K K₁ K₂ : ℕ) : ℝ :=
  (4 * (4 * (componentPrice4 β r K K₁ K₂ + componentPrice4 β r K K₁ K₂ +
        componentPrice4 β r K K₁ K₂) +
      2 * (markSixth * fourthPrice β + markPrice * markFourth * fourthPrice β) +
      4 * (16 * (wickError β r K₂ * markFourth) + 16 * (wickError β r K₂ * markFourth) +
        16 * (wickError β r K₂ * markFourth)))) / 16

/-- **The Wick law of four plaquettes.** For four faces of the chart of `z`, the fourth
    cumulant of their marks is within `wickError4` (in the square) of one sixteenth of the sum
    over the components of the three four-cycles of signed pairs. -/
theorem fourth_wick_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    {K₁ K₂ : ℕ} (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (hr₂ : 2 * d + 2 * K₂ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (ht₂ : 32 * (lineLength K₂ : ℝ) ^ 3 ≤ β)
    (z : S) (u₁ u₂ u₃ u₄ : CubeFace4D) {x₁ x₂ x₃ x₄ : SiteZ4}
    (hx₁ : x₁ ∈ boxZ4 (2 * d)) (hx₂ : x₂ ∈ boxZ4 (2 * d)) (hx₃ : x₃ ∈ boxZ4 (2 * d))
    (hx₄ : x₄ ∈ boxZ4 (2 * d)) :
    (cum4 β (moved z u₁ x₁) (moved z u₂ x₂) (moved z u₃ x₃) (moved z u₄ x₄) -
      wick4 β (chart r z) (moved z u₁ x₁) (moved z u₂ x₂) (moved z u₃ x₃)
        (moved z u₄ x₄)) ^ 2 ≤ wickError4 β r K K₁ K₂ := by
  let v := chart r z
  let a₁ := moved z u₁ x₁
  let a₂ := moved z u₂ x₂
  let a₃ := moved z u₃ x₃
  let a₄ := moved z u₄ x₄
  have hb₁ := local_box hM z u₁ hx₁ (by omega)
  have hb₂ := local_box hM z u₂ hx₂ (by omega)
  have hb₃ := local_box hM z u₃ hx₃ (by omega)
  have hb₄ := local_box hM z u₄ hx₄ (by omega)
  have hc (j : Fin 3) (x' y' : P) : (corr β (frame v) j x' y' / 2) ^ 2 ≤ productPrice / 4 := by
    have h' : corr β (frame v) j x' y' ^ 2 ≤ productPrice :=
      corr_sq he hm hb (frame_cont v) j x' y'
    linarith only [h']
  have hpp : 0 ≤ productPrice / 4 := (sq_nonneg _).trans (hc 0 a₁ a₂)
  -- the singly cancelled insertions at the field of a face of the chart
  have c1 : ∀ (j : Fin 3) (w : CubeFace4D) (xw : SiteZ4), xw ∈ boxZ4 (2 * d) →
      ∀ a b : P, inBox4D (width r) (a.1 + v) → inBox4D (width r) (b.1 + v) →
      remainder β v j a b (field (frame v) j (moved z w xw)) ^ 2 ≤ contactPrice β r K₂ :=
    fun j w xw hw a b ha hb' ↦ contact he hm hb hM hK₂ hr₂ ht₂ z j w hw ha hb'
  -- the doubly cancelled insertions at the field of a face of the chart
  have c2 : ∀ (j : Fin 3) (w : CubeFace4D) (xw : SiteZ4), xw ∈ boxZ4 (2 * d) →
      ∀ (w₁ w₂ : CubeFace4D) (y₁ y₂ : SiteZ4), y₁ ∈ boxZ4 (2 * d) → y₂ ∈ boxZ4 (2 * d) →
      ∀ a : P, inBox4D (width r) (a.1 + v) →
      remainder2 β v j a (moved z w₁ y₁) (moved z w₂ y₂)
        (field (frame v) j (moved z w xw)) ^ 2 ≤
        contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂) :=
    fun j w xw hw w₁ w₂ y₁ y₂ h₁ h₂ a ha ↦
      double_contact he hm hb hM hK₁ hr₁ ht₁ z j w hw ha
        (local_box hM z w₁ h₁ (by omega)) (local_box hM z w₂ h₂ (by omega))
        (c1 j w₁ y₁ h₁ a _ ha (local_box hM z w₂ h₂ (by omega)))
        (c1 j w₂ y₂ h₂ a _ ha (local_box hM z w₁ h₁ (by omega)))
  -- the triply cancelled insertion at the field of the first face
  have c3 (j : Fin 3) : remainder3 β v j a₁ a₂ a₃ a₄ (field (frame v) j a₁) ^ 2 ≤
      contactPrice3 β r K
        (contactPrice2 β r K₁ (contactPrice β r K₂) (contactPrice β r K₂))
        (contactPrice β r K₂) :=
    triple_contact he hm hb hM hK hr ht z j u₁ hx₁ hb₁ hb₂ hb₃ hb₄
      (c2 j u₂ x₂ hx₂ u₃ u₄ x₃ x₄ hx₃ hx₄ a₁ hb₁)
      (c2 j u₃ x₃ hx₃ u₂ u₄ x₂ x₄ hx₂ hx₄ a₁ hb₁)
      (c2 j u₄ x₄ hx₄ u₂ u₃ x₂ x₃ hx₂ hx₃ a₁ hb₁)
      (c1 j u₂ x₂ hx₂ a₃ a₄ hb₃ hb₄) (c1 j u₂ x₂ hx₂ a₄ a₃ hb₄ hb₃)
      (c1 j u₃ x₃ hx₃ a₂ a₄ hb₂ hb₄) (c1 j u₃ x₃ hx₃ a₄ a₂ hb₄ hb₂)
      (c1 j u₄ x₄ hx₄ a₂ a₃ hb₂ hb₃) (c1 j u₄ x₄ hx₄ a₃ a₂ hb₃ hb₂)
  -- the three insertions of two marks at the field of the first face
  have f2 (j : Fin 3) := insert2_face he hm hb v j a₂ a₃ a₄ a₁
    (c2 j u₁ x₁ hx₁ u₃ u₄ x₃ x₄ hx₃ hx₄ a₂ hb₂)
    (c1 j u₁ x₁ hx₁ a₃ a₄ hb₃ hb₄) (c1 j u₁ x₁ hx₁ a₄ a₃ hb₄ hb₃)
  have f3 (j : Fin 3) := insert2_face he hm hb v j a₃ a₂ a₄ a₁
    (c2 j u₁ x₁ hx₁ u₂ u₄ x₂ x₄ hx₂ hx₄ a₃ hb₃)
    (c1 j u₁ x₁ hx₁ a₂ a₄ hb₂ hb₄) (c1 j u₁ x₁ hx₁ a₄ a₂ hb₄ hb₂)
  have f4 (j : Fin 3) := insert2_face he hm hb v j a₄ a₂ a₃ a₁
    (c2 j u₁ x₁ hx₁ u₂ u₃ x₂ x₃ hx₂ hx₃ a₄ hb₄)
    (c1 j u₁ x₁ hx₁ a₂ a₃ hb₂ hb₃) (c1 j u₁ x₁ hx₁ a₃ a₂ hb₃ hb₂)
  have g (j : Fin 3) := sq4 (c3 j)
    (show (corr β (frame v) j a₁ a₂ / 2 * _) ^ 2 ≤ productPrice / 4 * _ from by
      rw [mul_pow]
      exact mul_le_mul (hc j a₁ a₂) (f2 j) (sq_nonneg _) hpp)
    (show (corr β (frame v) j a₁ a₃ / 2 * _) ^ 2 ≤ productPrice / 4 * _ from by
      rw [mul_pow]
      exact mul_le_mul (hc j a₁ a₃) (f3 j) (sq_nonneg _) hpp)
    (show (corr β (frame v) j a₁ a₄ / 2 * _) ^ 2 ≤ productPrice / 4 * _ from by
      rw [mul_pow]
      exact mul_le_mul (hc j a₁ a₄) (f4 j) (sq_nonneg _) hpp)
  -- the identity of each component
  have hJ (j : Fin 3) : inserted3 β (frame v) j a₁ a₂ a₃ a₄ (field (frame v) j a₁) =
      (remainder3 β v j a₁ a₂ a₃ a₄ (field (frame v) j a₁) +
        corr β (frame v) j a₁ a₂ / 2 *
          (inserted2 β (frame v) j a₂ a₃ a₄ (field (frame v) j a₁) -
            (cov2 β a₃ a₄ * corr β (frame v) j a₂ a₁ +
              corr β (frame v) j a₂ a₃ / 2 *
                (corr β (frame v) j a₃ a₄ / 2 * corr β (frame v) j a₄ a₁) +
              corr β (frame v) j a₂ a₄ / 2 *
                (corr β (frame v) j a₄ a₃ / 2 * corr β (frame v) j a₃ a₁))) +
        corr β (frame v) j a₁ a₃ / 2 *
          (inserted2 β (frame v) j a₃ a₂ a₄ (field (frame v) j a₁) -
            (cov2 β a₂ a₄ * corr β (frame v) j a₃ a₁ +
              corr β (frame v) j a₃ a₂ / 2 *
                (corr β (frame v) j a₂ a₄ / 2 * corr β (frame v) j a₄ a₁) +
              corr β (frame v) j a₃ a₄ / 2 *
                (corr β (frame v) j a₄ a₂ / 2 * corr β (frame v) j a₂ a₁))) +
        corr β (frame v) j a₁ a₄ / 2 *
          (inserted2 β (frame v) j a₄ a₂ a₃ (field (frame v) j a₁) -
            (cov2 β a₂ a₃ * corr β (frame v) j a₄ a₁ +
              corr β (frame v) j a₄ a₂ / 2 *
                (corr β (frame v) j a₂ a₃ / 2 * corr β (frame v) j a₃ a₁) +
              corr β (frame v) j a₄ a₃ / 2 *
                (corr β (frame v) j a₃ a₂ / 2 * corr β (frame v) j a₂ a₁)))) +
      (third β a₂ a₃ a₄ * corr β (frame v) j a₁ a₁ +
        (corr β (frame v) j a₁ a₂ ^ 2 * cov2 β a₃ a₄ +
          corr β (frame v) j a₁ a₃ ^ 2 * cov2 β a₂ a₄ +
          corr β (frame v) j a₁ a₄ ^ 2 * cov2 β a₂ a₃) / 2 +
        (corr β (frame v) j a₁ a₂ * corr β (frame v) j a₂ a₃ * corr β (frame v) j a₃ a₄ *
            corr β (frame v) j a₁ a₄ +
          corr β (frame v) j a₁ a₂ * corr β (frame v) j a₂ a₄ * corr β (frame v) j a₃ a₄ *
            corr β (frame v) j a₁ a₃ +
          corr β (frame v) j a₁ a₃ * corr β (frame v) j a₂ a₃ * corr β (frame v) j a₂ a₄ *
            corr β (frame v) j a₁ a₄) / 4) := by
    have e0 : mean β (normal β (frame v) j a₁ (field (frame v) j a₁)) =
        corr β (frame v) j a₁ a₁ := rfl
    have s21 : corr β (frame v) j a₂ a₁ = corr β (frame v) j a₁ a₂ := corr_swap β v j a₁ a₂
    have s31 : corr β (frame v) j a₃ a₁ = corr β (frame v) j a₁ a₃ := corr_swap β v j a₁ a₃
    have s41 : corr β (frame v) j a₄ a₁ = corr β (frame v) j a₁ a₄ := corr_swap β v j a₁ a₄
    have s32 : corr β (frame v) j a₃ a₂ = corr β (frame v) j a₂ a₃ := corr_swap β v j a₂ a₃
    have s42 : corr β (frame v) j a₄ a₂ = corr β (frame v) j a₂ a₄ := corr_swap β v j a₂ a₄
    have s43 : corr β (frame v) j a₄ a₃ = corr β (frame v) j a₃ a₄ := corr_swap β v j a₃ a₄
    unfold remainder3
    rw [e0, s21, s31, s41, s32, s42, s43]
    ring
  have hsplit : 4 * fourth β a₁ a₂ a₃ a₄ =
      (inserted3 β (frame v) 0 a₁ a₂ a₃ a₄ (field (frame v) 0 a₁) +
        inserted3 β (frame v) 1 a₁ a₂ a₃ a₄ (field (frame v) 1 a₁) +
        inserted3 β (frame v) 2 a₁ a₂ a₃ a₄ (field (frame v) 2 a₁)) +
      dot β (tripleMark β a₂ a₃ a₄) (small β a₁) -
        4 * mean β (fun V ↦ β * defect a₁ V) * third β a₂ a₃ a₄ := by
    have h := weighted_split β v a₁ (tripleMark_cont β a₂ a₃ a₄)
    rw [Fin.sum_univ_three] at h
    exact h
  have hcs := corr_self_sum β v a₁
  rw [Fin.sum_univ_three] at hcs
  -- the two small terms and the three covariances
  have s1 : dot β (tripleMark β a₂ a₃ a₄) (small β a₁) ^ 2 ≤ markSixth * fourthPrice β :=
    dot_bound (tripleMark_cost he hm hb a₂ a₃ a₄) (small_cost he hm hb a₁)
  have s2 : (-(third β a₂ a₃ a₄ * mean β (small β a₁))) ^ 2 ≤
      markPrice * markFourth * fourthPrice β := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul (third_sq he hm hb a₂ a₃ a₄) (cost_mean (small_cost he hm hb a₁))
      (sq_nonneg _) (mul_nonneg markPrice_nn markFourth_nonneg)
  have hw : ∀ (b c e' : P), (wick β v a₁ b - cov2 β a₁ b) ^ 2 ≤ wickError β r K₂ →
      (4 * ((wick β v a₁ b - cov2 β a₁ b) * cov2 β c e')) ^ 2 ≤
        16 * (wickError β r K₂ * markFourth) := by
    intro b c e' hab
    have h := mul_le_mul hab (cov2_sq he hm hb c e') (sq_nonneg _) ((sq_nonneg _).trans hab)
    calc (4 * ((wick β v a₁ b - cov2 β a₁ b) * cov2 β c e')) ^ 2
        = 16 * ((wick β v a₁ b - cov2 β a₁ b) ^ 2 * cov2 β c e' ^ 2) := by ring
      _ ≤ 16 * (wickError β r K₂ * markFourth) := by linarith only [h]
  have hwb : ∀ b : P, inBox4D (width r) (b.1 + v) →
      (wick β v a₁ b - cov2 β a₁ b) ^ 2 ≤ wickError β r K₂ := by
    intro b hbb
    have h := wick_bound he hm hb hM hK₂ hr₂ ht₂ z u₁ hx₁ hbb
    rw [cov2_eq_covariance]
    calc (wick β v a₁ b - covariance β a₁ b) ^ 2
        = (covariance β a₁ b - wick β v a₁ b) ^ 2 := by ring
      _ ≤ wickError β r K₂ := h
  have w1 := hw a₂ a₃ a₄ (hwb a₂ hb₂)
  have w2 := hw a₃ a₂ a₄ (hwb a₃ hb₃)
  have w3 := hw a₄ a₂ a₃ (hwb a₄ hb₄)
  have key := sq3 (sq3 (g 0) (g 1) (g 2)) (add_sq_le2 s1 s2) (sq3 w1 w2 w3)
  have gall : (4 * (cum4 β a₁ a₂ a₃ a₄ - wick4 β v a₁ a₂ a₃ a₄)) ^ 2 ≤
      16 * wickError4 β r K K₁ K₂ := by
    refine le_trans (le_of_eq ?_) (key.trans_eq ?_)
    · congr 1
      unfold cum4 wick4 wick
      simp only [Fin.sum_univ_three]
      linear_combination hsplit + hJ 0 + hJ 1 + hJ 2 + third β a₂ a₃ a₄ * hcs
    · unfold wickError4 componentPrice4
      ring
  have e16 : (4 * (cum4 β a₁ a₂ a₃ a₄ - wick4 β v a₁ a₂ a₃ a₄)) ^ 2 =
      16 * (cum4 β a₁ a₂ a₃ a₄ - wick4 β v a₁ a₂ a₃ a₄) ^ 2 := by ring
  rw [e16] at gall
  change (cum4 β a₁ a₂ a₃ a₄ - wick4 β v a₁ a₂ a₃ a₄) ^ 2 ≤ _
  linarith only [gall]

end

end Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D
