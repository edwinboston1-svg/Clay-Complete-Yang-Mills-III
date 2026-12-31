/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonRatioFromTwoDisjointStarsInEachColourOfTheUnitCube4D
import Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D
import Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

/-!
# Weighted link comparison for the signed SU(2) Wilson ratios

There are 33 free link classes on the parity words of the fixed forest.
A single integer weighting brings the free row coefficient from 104
to 100 on every even torus. The original Wilson measure enters the
comparison via the decimated one-link law and the gauge average. Its
window now reaches 381/2000. The fourth Haar moment covers the first
blocked weight through 41/200.

The ratio of full to squared half partitions at the fine level is
divided by that ratio at the next level. Its logarithm decays
exponentially in the side, uniformly in the level throughout the
Wilson window and for all positive levels through 41/200.
-/

set_option autoImplicit false

namespace Aperanton.TiltFifth

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

private lemma shc_h96 : shc (96 / 20) ≤ 126576 / 10000 := by
  have h := exp_grid20 96
  rw [show ((96 : ℕ) : ℝ) / 20 = 96 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 96 / 20) (by norm_num) h).trans (by norm_num)

private lemma twice_half_shc {u c : ℝ} (h : shc u ≤ c) : shc (2 * (u / 2)) ≤ c := by
  rw [show 2 * (u / 2) = u by ring]
  exact h

/- The only extra strip in κ spans 561/250 to 12/5. The bound on v from
below is common to every cell. The first cell uses both endpoints of the
variance interval, and the other twenty retain the anisotropy term. -/
set_option maxHeartbeats 4800000 in
-- Twenty-one rational covariance estimates share the same variance bounds.
private lemma strip_fifth {κ a b v : ℝ} (hκ1 : (561 / 250 : ℝ) ≤ κ)
    (hκ2 : κ ≤ 12 / 5) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (3285 / 10000 : ℝ) with h0 | h0
  · apply cellA5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 1) (vb := 2123 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := ha) (ha2 := h0) (h := h)
      (hS2 := twice_half_shc shc_h32) (hS3 := shc_h48) <;> norm_num
  rcases le_total a (3984 / 10000 : ℝ) with h1 | h1
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 9446 / 10000) (bl := 9172 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h0) (ha2 := h1) (h := h)
      (hS2 := twice_half_shc shc_h40) (hS3 := shc_h46) <;> norm_num
  rcases le_total a (4394 / 10000 : ℝ) with h2 | h2
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 9173 / 10000) (bl := 8982 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h1) (ha2 := h2) (h := h)
      (hS2 := twice_half_shc shc_h44) (hS3 := shc_h45) <;> norm_num
  rcases le_total a (4723 / 10000 : ℝ) with h3 | h3
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8983 / 10000) (bl := 8814 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h2) (ha2 := h3) (h := h)
      (hS2 := twice_half_shc shc_h46) (hS3 := shc_h44) <;> norm_num
  rcases le_total a (5000 / 10000 : ℝ) with h4 | h4
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8815 / 10000) (bl := 8660 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h3) (ha2 := h4) (h := h)
      (hS2 := twice_half_shc shc_h48) (hS3 := shc_h43) <;> norm_num
  rcases le_total a (5208 / 10000 : ℝ) with h5 | h5
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8661 / 10000) (bl := 8536 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h4) (ha2 := h5) (h := h)
      (hS2 := twice_half_shc shc_h50) (hS3 := shc_h42) <;> norm_num
  rcases le_total a (5416 / 10000 : ℝ) with h6 | h6
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8537 / 10000) (bl := 8406 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h5) (ha2 := h6) (h := h)
      (hS2 := twice_half_shc shc_h52) (hS3 := shc_h41) <;> norm_num
  rcases le_total a (5617 / 10000 : ℝ) with h7 | h7
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8407 / 10000) (bl := 8273 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h6) (ha2 := h7) (h := h)
      (hS2 := twice_half_shc shc_h54) (hS3 := shc_h41) <;> norm_num
  rcases le_total a (5826 / 10000 : ℝ) with h8 | h8
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8274 / 10000) (bl := 8127 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h7) (ha2 := h8) (h := h)
      (hS2 := twice_half_shc shc_h56) (hS3 := shc_h40) <;> norm_num
  rcases le_total a (5993 / 10000 : ℝ) with h9 | h9
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8128 / 10000) (bl := 8005 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h8) (ha2 := h9) (h := h)
      (hS2 := twice_half_shc shc_h58) (hS3 := shc_h40) <;> norm_num
  rcases le_total a (6171 / 10000 : ℝ) with h10 | h10
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 8006 / 10000) (bl := 7868 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h9) (ha2 := h10) (h := h)
      (hS2 := twice_half_shc shc_h60) (hS3 := shc_h39) <;> norm_num
  rcases le_total a (6372 / 10000 : ℝ) with h11 | h11
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 7869 / 10000) (bl := 7706 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h10) (ha2 := h11) (h := h)
      (hS2 := twice_half_shc shc_h62) (hS3 := shc_h38) <;> norm_num
  rcases le_total a (6613 / 10000 : ℝ) with h12 | h12
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 7707 / 10000) (bl := 7501 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h11) (ha2 := h12) (h := h)
      (hS2 := twice_half_shc shc_h64) (hS3 := shc_h37) <;> norm_num
  rcases le_total a (6858 / 10000 : ℝ) with h13 | h13
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 7502 / 10000) (bl := 7277 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h12) (ha2 := h13) (h := h)
      (hS2 := twice_half_shc shc_h66) (hS3 := shc_h37) <;> norm_num
  rcases le_total a (7110 / 10000 : ℝ) with h14 | h14
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 7278 / 10000) (bl := 7031 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h13) (ha2 := h14) (h := h)
      (hS2 := twice_half_shc shc_h70) (hS3 := shc_h35) <;> norm_num
  rcases le_total a (7461 / 10000 : ℝ) with h15 | h15
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 7032 / 10000) (bl := 6658 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h14) (ha2 := h15) (h := h)
      (hS2 := twice_half_shc shc_h72) (hS3 := shc_h34) <;> norm_num
  rcases le_total a (7903 / 10000 : ℝ) with h16 | h16
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 6659 / 10000) (bl := 6127 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h15) (ha2 := h16) (h := h)
      (hS2 := twice_half_shc shc_h76) (hS3 := shc_h32) <;> norm_num
  rcases le_total a (8333 / 10000 : ℝ) with h17 | h17
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 6128 / 10000) (bl := 5528 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h16) (ha2 := h17) (h := h)
      (hS2 := twice_half_shc shc_h80) (hS3 := shc_h30) <;> norm_num
  rcases le_total a (8750 / 10000 : ℝ) with h18 | h18
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 5529 / 10000) (bl := 4841 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h17) (ha2 := h18) (h := h)
      (hS2 := twice_half_shc shc_h84) (hS3 := shc_h27) <;> norm_num
  rcases le_total a (9375 / 10000 : ℝ) with h19 | h19
  · apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 4842 / 10000) (bl := 3479 / 10000) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h18) (ha2 := h19) (h := h)
      (hS2 := twice_half_shc shc_h90) (hS3 := shc_h24) <;> norm_num
  apply cellB5 (vl := 2044 / 10000) (r := 8914 / 10000)
      (bb := 3480 / 10000) (bl := 0) (hκ1 := hκ1) (hκ2 := hκ2)
      (ha1 := h19) (ha2 := ha') (h := h)
      (hS2 := twice_half_shc shc_h96) (hS3 := shc_h17) <;> norm_num

/-- One-link response through the tilt radius for β = 1/5. -/
theorem tiltKR_fifth : TiltKR (2549 / 10000) (6 * (1 / 5)) := by
  apply tiltKR_of_frameCov (by norm_num)
  apply frameCov_of_num5 (t := 3 / 5) (by norm_num) (by norm_num)
  intro κ a b v hk hk' ha hb hab hv hv4 hvA hvN hvan
  rcases le_total κ (561 / 250) with h | h
  · exact num_bound_wide hk h ha hb hab hv hv4 hvA hvN hvan
  · exact strip_fifth h (by linarith only [hk']) ha
      (by nlinarith only [hab, sq_nonneg b]) ⟨hb, hab, hv, hv4, hvA, hvN, hvan⟩

end Aperanton.TiltFifth

namespace Aperanton.WilsonWeightedRow

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.S3MeridianW1AndKeptDobrushinRow4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
open Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D
open Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
open Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D
open Aperanton.KantorovichRowOfTheDecimatedWeightOfSU2OverTheLinksOutsideTheForest4D
open Aperanton.Peristrophe

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-- A positive weight on the 33 free parity classes. The other entries
are zero so that summing incidences omits all fixed and cover links. -/
private def wt : Fin 16 → Fin 4 → ℕ :=
  ![![0, 0, 0, 118], ![0, 0, 102, 115], ![112, 118, 109, 0],
    ![117, 111, 0, 0], ![0, 0, 115, 115], ![113, 105, 103, 0],
    ![110, 0, 0, 118], ![115, 0, 0, 115], ![115, 109, 0, 112],
    ![110, 0, 105, 0], ![117, 0, 0, 0], ![112, 0, 0, 105],
    ![113, 0, 0, 105], ![0, 102, 0, 0], ![0, 115, 118, 112],
    ![0, 103, 111, 0]]

private def face (g : Fin 16 → Fin 4 → ℕ) (s : Fin 16) (i j : Fin 4) : ℕ :=
  g s i + g (flip s i) j + g (flip s j) i + g s j

private def through (s : Fin 16) (i : Fin 4) : ℕ :=
  cvW s i * starW (face wt) s i

private theorem wt_spec : ∀ s l, (coverDir s = l → wt s l = 0) ∧
    (frozenW s l = true → wt s l = 0) ∧
    (coverDir s ≠ l → frozenW s l = false → 100 ≤ wt s l ∧ wt s l ≤ 200) := by
  decide +kernel

/-- The same-plaquette coefficient has a diagonal contribution of 30.
Removing it gives a free row of at most 100 in these weights. -/
private theorem wt_test : ∀ s l, coverDir s ≠ l → frozenW s l = false →
    4 * starW (face wt) s l + starW (face through) s l ≤ 130 * wt s l := by
  decide +kernel

section Box

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

private def mass (x : KeptLink N) : ℕ := wt (siteWord x.1.1) x.1.2

private def count (x y : KeptLink N) : ℕ :=
  5 * (∑ a : CoverLink N, triPlaq a.1 x.1 y.1) +
    ∑ a : CoverLink N, medPlaq a.1 x.1 y.1

private theorem face_inc (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (g : Fin 16 → Fin 4 → ℕ) (z : Site4D N)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    ∑ l : Link4D N, inc l (z, pq) * g (siteWord l.1) l.2 =
      face g (siteWord z) pq.1.1 pq.1.2 := by
  rw [sum_inc_mul_link h2 z pq (fun l ↦ g (siteWord l.1) l.2),
    siteWord_shift h2 hE, siteWord_shift h2 hE]
  rfl

private theorem direct (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x y : KeptLink N) :
    ∑ a : CoverLink N, triPlaq a.1 x.1 y.1 =
      ∑ p : Plaquette4D N, inc x.1 p * inc y.1 p := by
  simpa only [Finset.sum_singleton] using sum_triPlaq_set h2 hE {y} x.1

private theorem diagonal (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) : 30 ≤ count x x := by
  unfold count
  rw [direct h2 hE]
  simp only [inc_mul_self, sum_inc_plaq h2]
  omega

private theorem entry (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x y : KeptLink N) :
    count x y = 4 * (∑ p : Plaquette4D N, inc x.1 p * inc y.1 p) +
      ∑ p : Plaquette4D N, inc x.1 p * ∑ a : CoverLink N, inc a.1 p *
        ∑ q : Plaquette4D N, inc a.1 q * inc y.1 q := by
  have h := sum_medPlaq_set h2 hE {y} x.1
  simp only [Finset.sum_singleton] at h
  unfold count
  rw [direct h2 hE, ← h]
  ring

private theorem mass_face (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (z : Site4D N) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    ∑ y : KeptLink N, inc y.1 (z, pq) * mass y = face wt (siteWord z) pq.1.1 pq.1.2 := by
  have hz : ∑ a : CoverLink N, inc a.1 (z, pq) * wt (siteWord a.1.1) a.1.2 = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [(wt_spec _ _).1 a.2, mul_zero]
  rw [← face_inc h2 hE, ← Fintype.sum_subtype_add_sum_subtype (fun e : Link4D N ↦ IsCover e)
    (fun l ↦ inc l (z, pq) * wt (siteWord l.1) l.2), hz, zero_add]
  rfl

private theorem push_mass {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (f : ι → KeptLink N → ℕ) :
    ∑ y, (∑ i, a i * f i y) * mass y = ∑ i, a i * ∑ y, f i y * mass y := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem row_mass (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) :
    ∑ y, count x y * mass y = 4 * starW (face wt) (siteWord x.1.1) x.1.2 +
      starW (face through) (siteWord x.1.1) x.1.2 := by
  let P : Plaquette4D N → ℕ := fun p ↦ ∑ y : KeptLink N, inc y.1 p * mass y
  have hp (l : Link4D N) : ∑ q, inc l q * P q = starW (face wt) (siteWord l.1) l.2 :=
    sum_inc_plaq_word h2 hE _ P (mass_face h2 hE) l.1 l.2
  have hq (z : Site4D N) (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
      ∑ a : CoverLink N, inc a.1 (z, pq) * ∑ q, inc a.1 q * P q =
        face through (siteWord z) pq.1.1 pq.1.2 := by
    rw [← face_inc h2 hE, sum_coverLink (fun l ↦ inc l (z, pq) * ∑ q, inc l q * P q)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hp]
    unfold through
    ring
  simp only [entry h2 hE, add_mul, mul_assoc 4, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, push_mass (inc x.1) (fun p y ↦ inc y.1 p), hp x.1,
    push_mass (inc x.1) (fun p y ↦ ∑ a : CoverLink N, inc a.1 p *
      ∑ q, inc a.1 q * inc y.1 q)]
  congr 1
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (sum_inc_plaq_word h2 hE _
    (fun p ↦ ∑ a : CoverLink N, inc a.1 p * ∑ q, inc a.1 q * P q) hq x.1.1 x.1.2)
  rw [push_mass (fun a : CoverLink N ↦ inc a.1 p) (fun a y ↦ ∑ q, inc a.1 q * inc y.1 q)]
  exact congrArg (inc x.1 p * ·) (Finset.sum_congr rfl fun a _ ↦
    congrArg (inc a.1 p * ·) (push_mass (inc a.1) (fun q y ↦ inc y.1 q)))

private theorem free_class {x : KeptLink N} (hx : x ∉ frozenSet) :
    frozenW (siteWord x.1.1) x.1.2 = false := by
  simpa [frozenSet] using hx

private theorem off_diagonal (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : KeptLink N) (hx : x ∉ frozenSet) :
    ∑ y ∈ Finset.univ.erase x, count x y * mass y ≤ 100 * mass x := by
  have h : ∑ y, count x y * mass y ≤ 130 * mass x :=
    (row_mass h2 hE x).trans_le (wt_test _ _ x.2 (free_class hx))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h
  have hd := Nat.mul_le_mul_right (mass x) (diagonal h2 hE x)
  omega

/-- The exact SU(2) interdependence matrix on the free links admits a
uniformly conditioned weighting on every even box. -/
theorem weighted_free_row (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    {k t : ℝ} (h6 : 6 * (2 * k * t) ^ 2 < 1) :
    ∃ w : KeptLink N → ℝ, (∀ x, 1 ≤ w x ∧ w x ≤ 2) ∧
      ∀ x, x ∉ frozenSet → ∑ y, (if y ∈ frozenSet then 0 else rowC k t x y) * w y ≤
        (100 * (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2)) * w x := by
  let w : KeptLink N → ℝ := fun x ↦ if x ∈ frozenSet then 1 else (mass x : ℝ) / 100
  refine ⟨w, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [w]
    split_ifs with hx
    · norm_num
    have h : 100 ≤ mass x ∧ mass x ≤ 200 := (wt_spec _ _).2.2 x.2 (free_class hx)
    have h1 : (100 : ℝ) ≤ mass x := by exact_mod_cast h.1
    have h2 : (mass x : ℝ) ≤ 200 := by exact_mod_cast h.2
    constructor <;> linarith only [h1, h2]
  let c := (2 * k * t) ^ 2 / (1 - 6 * (2 * k * t) ^ 2)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  have hd : ∑ y ∈ Finset.univ.erase x, (count x y : ℝ) * mass y ≤ 100 * (mass x : ℝ) := by
    exact_mod_cast off_diagonal h2 hE x hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hz : rowC k t x x = 0 := ite_eq_left rfl
  rw [hz, ite_eq_right hx, zero_mul, zero_add]
  calc
    _ = ∑ y ∈ Finset.univ.erase x, c / 100 * ((count x y : ℝ) * mass y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hxy := (Finset.mem_erase.mp hy).1.symm
      by_cases hf : y ∈ frozenSet
      · have h0 : mass y = 0 := (wt_spec _ _).2.1 (Finset.mem_filter.mp hf).2
        simp [hf, h0]
      · simp only [hf, ite_false, w, rowC, hxy, count, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, c]
        ring
    _ ≤ c / 100 * (100 * (mass x : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by simp only [w, hx, ite_false, c]; ring

end Box

/-! ## Propagation of weighted link sensitivities

Use the diagonal conjugation of the Dobrushin sweeps. The conditional
probability kernels still use the original chordal distance. With row
bound r and link weights between one and two, the factor two in the
unweighted tail is absorbed by choosing α = (1+r)/2.
-/

open private abs_gibbs'_sweep_sub_le_kr from Aperanton.KantorovichDobrushinAndS3Hessian4D

private def FreeRows {S : Type*} [Fintype S] [DecidableEq S] (C : S → S → ℝ)
    (A : Finset S) (α : ℝ) : Prop :=
  0 ≤ 2 * α - 1 ∧ ∃ w : S → ℝ, (∀ x, 1 ≤ w x ∧ w x ≤ 2) ∧
    ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) * w y ≤ (2 * α - 1) * w x

private theorem removed_far {S : Type*} [Fintype S] [DecidableEq S]
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hrow : ∀ s, ∑ t, C s t ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    (d : S → ℝ) (hd0 : ∀ t, 0 ≤ d t) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0) :
    ∀ (L : List S) (t : S), a + R ≤ φ t →
      removed C L d t ≤ α ^ R * (∑ t, d t) / (1 - α) := by
  intro L t ht
  have hr := removed_nonneg C hC L d hd0
  have hinv : ∀ t, removed C L d t ≤ d t + CT C (removed C L d) t := fun t ↦
    le_trans (le_add_of_nonneg_right (applyB_nonneg C hC L d hd0 t))
      (removed_invariant C hC L d hd0 t)
  have hneu := neumann_le C hC d (removed C L d) hinv R t
  have hzero : ∑ k ∈ Finset.range R, CTpow C k d t = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    exact CTpow_level C φ hφ k d a hd t (by omega)
  rw [hzero, zero_add] at hneu
  calc removed C L d t ≤ CTpow C R (removed C L d) t := hneu
    _ ≤ ∑ s, CTpow C R (removed C L d) s := single_le_sum' _ (CTpow_nonneg C hC R _ hr) t
    _ ≤ α ^ R * ∑ s, removed C L d s := sum_CTpow_le C hC α hα0 hrow R _ hr
    _ ≤ α ^ R * ((∑ t, d t) / (1 - α)) :=
        mul_le_mul_of_nonneg_left (sum_removed_le C hC α hα1 hrow L d hd0) (pow_nonneg hα0 R)
    _ = α ^ R * (∑ t, d t) / (1 - α) := by ring

private theorem compare_weighted {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Measure.Weight W m M) (hW' : Measure.Weight W' m' M')
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr0 : 0 ≤ 2 * α - 1) (w : S → ℝ) (hw : ∀ t, 1 ≤ w t ∧ w t ≤ 2)
    (hrow : ∀ s, ∑ t, C s t * w t ≤ (2 * α - 1) * w s)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    (b : S → ℝ) (hb0 : ∀ t, 0 ≤ b t) (hb : KrDiscrep μ ρ_dist W W' b)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d)
    (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0) (hbR : ∀ t, φ t < a + R → b t = 0) :
    |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  have hd0 : ∀ t, 0 ≤ d t := hfd.1
  let r := 2 * α - 1
  have hr : r ≤ α := by dsimp [r]; linarith
  have hr1 := hr.trans_lt hα1
  have hw0 : ∀ t, 0 < w t := fun t ↦ lt_of_lt_of_le zero_lt_one (hw t).1
  let B := Measure.rescaleC C w
  have hB0 := Measure.rescaleC_nonneg C hC w hw0
  have hrows := Measure.sum_rescaleC_le C w hw0 r hrow
  have hlev : RangeOne B φ := fun s t h ↦ by
    change C s t * w t / w s = 0
    rw [hφ s t h, zero_mul, zero_div]
  let u : S → ℝ := fun t ↦ w t * d t
  have hu : ∀ t, 0 ≤ u t := fun t ↦ mul_nonneg (hw0 t).le (hd0 t)
  have hdu : ∀ t, a < φ t → u t = 0 := fun t h ↦ by simp [u, hd t h]
  have hsum : ∑ t, u t ≤ 2 * ∑ t, d t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hw t).2 (hd0 t)
  have hrem : ∀ (L : List S) (t : S), a + R ≤ φ t →
      removed C L d t ≤ α ^ R * (∑ t, d t) / (1 - α) := by
    intro L t ht
    calc
      _ ≤ w t * removed C L d t :=
        le_mul_of_one_le_left (removed_nonneg C hC L d hd0 t) (hw t).1
      _ = removed B L u t := (Measure.removed_rescaleC C w hw0 L d t).symm
      _ ≤ r ^ R * (∑ t, u t) / (1 - r) :=
        removed_far B hB0 r hr0 hr1 hrows φ hlev u hu a R hdu L t ht
      _ ≤ α ^ R * (2 * ∑ t, d t) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hr0 hr _) hsum
          (Finset.sum_nonneg fun t _ ↦ hu t) (pow_nonneg hα0 _)) (by linarith)
      _ = _ := by
        rw [show 1 - r = 2 * (1 - α) by dsimp [r]; ring, mul_left_comm (α ^ R),
          mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hm : ∀ n : ℕ, |Measure.gibbs μ W' f - Measure.gibbs μ W f| ≤
      (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) + α ^ n * (D_max * ∑ t, u t) := by
    intro n
    have hA := abs_gibbs'_sweep_sub_le_kr μ hρ hW hW' C hC hCW b hb (fullSweeps S n) hf d hfd
    have hlip_n := lipBound_sweep μ hρ hW C hC hCW (fullSweeps S n) hf d hfd
    have hosc_n : Measure.OscBound (Measure.sweep μ W (fullSweeps S n) f)
        (fun t ↦ D_max * applyB C (fullSweeps S n) d t) := fun s ω g g' ↦ by
      calc |Measure.sweep μ W (fullSweeps S n) f (Function.update ω s g) -
              Measure.sweep μ W (fullSweeps S n) f (Function.update ω s g')|
          ≤ applyB C (fullSweeps S n) d s * ρ_dist g g' := hlip_n.2 s ω g g'
        _ ≤ applyB C (fullSweeps S n) d s * D_max :=
              mul_le_mul_of_nonneg_left (hρ.2.2.2.2 g g') (hlip_n.1 s)
        _ = D_max * applyB C (fullSweeps S n) d s := mul_comm _ _
    have hB : |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
          Measure.gibbs μ W (Measure.sweep μ W (fullSweeps S n) f)| ≤
        α ^ n * (D_max * ∑ t, u t) := by
      have hglob := fun ω ω' ↦ Measure.abs_sub_le_sum_osc _ _ hosc_n ω ω'
      have hstep1 := Measure.abs_gibbs_sub_gibbs_le (μ := μ) hW hW'
        (Measure.sweep_obs hW (fullSweeps S n) hf) _ hglob
      have hstep2 : ∑ t, D_max * applyB C (fullSweeps S n) d t ≤
          α ^ n * (D_max * ∑ t, u t) := by
        rw [← Finset.mul_sum]
        have hit : ∑ t, applyB C (fullSweeps S n) d t ≤ α ^ n * ∑ t, u t := by
          refine le_trans (b := ∑ t, applyB B (fullSweeps S n) u t) ?_
            (applyB_iter_le B hB0 α hα0 hα1.le (fun s ↦ (hrows s).trans hr) n u hu)
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [show applyB B (fullSweeps S n) u t = w t * applyB C (fullSweeps S n) d t from
            Measure.applyB_rescaleC C w hw0 _ _ _]
          exact le_mul_of_one_le_left (hlip_n.1 t) (hw t).1
        have hm1 := mul_le_mul_of_nonneg_left hit hD0
        linarith
      exact le_trans hstep1 hstep2
    have hremsum : ∑ t, b t * removed C (fullSweeps S n) d t ≤
        (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by
      calc ∑ t, b t * removed C (fullSweeps S n) d t
          ≤ ∑ t, b t * (α ^ R * (∑ t, d t) / (1 - α)) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              by_cases ht : a + R ≤ φ t
              · exact mul_le_mul_of_nonneg_left (hrem _ t ht) (hb0 t)
              · simp [hbR t (by omega)]
        _ = (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) := by rw [← Finset.sum_mul]; ring
    rw [Measure.gibbs_sweep hW (fullSweeps S n) hf] at hB
    calc |Measure.gibbs μ W' f - Measure.gibbs μ W f|
        = |(Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)) +
            (Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f)| := by rw [sub_add_sub_cancel]
      _ ≤ |Measure.gibbs μ W' f -
              Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f)| +
            |Measure.gibbs μ W' (Measure.sweep μ W (fullSweeps S n) f) -
              Measure.gibbs μ W f| := abs_add_le _ _
      _ ≤ (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α) + α ^ n * (D_max * ∑ t, u t) :=
          add_le_add (le_trans hA hremsum) hB
  by_contra hcon
  push Not at hcon
  set M_tail : ℝ := D_max * ∑ t, u t
  have hM0 : 0 ≤ M_tail := mul_nonneg hD0 (Finset.sum_nonneg fun t _ ↦ hu t)
  rcases hM0.lt_or_eq with hMpos | hMzero
  · have hεpos : 0 < (|Measure.gibbs μ W' f - Measure.gibbs μ W f| -
        (∑ t, b t) * (∑ t, d t) * α ^ R / (1 - α)) / M_tail :=
      div_pos (by linarith) hMpos
    obtain ⟨n, hnε⟩ := exists_pow_lt_of_lt_one hεpos hα1
    have h2 := mul_lt_mul_of_pos_right hnε hMpos
    rw [div_mul_cancel₀ _ hMpos.ne'] at h2
    linarith [hm n]
  · have h0 := hm 0
    change _ ≤ _ + α ^ 0 * M_tail at h0
    rw [← hMzero] at h0
    linarith

private theorem cov_weighted_kr {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep μ ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr0 : 0 ≤ 2 * α - 1) (w : S → ℝ) (hw : ∀ t, 1 ≤ w t ∧ w t ≤ 2)
    (hrow : ∀ s, ∑ t, C s t * w t ≤ (2 * α - 1) * w s)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs μ W (fun ω ↦ f ω * g ω) -
        Measure.gibbs μ W f * Measure.gibbs μ W g| ≤
      Measure.gibbs μ W g *
        ((∑ t, if reads t then D_max else 0) * (∑ t, d t) * α ^ R / (1 - α)) := by
  have hD0 : 0 ≤ D_max := by
    obtain ⟨g₀⟩ : Nonempty G := inferInstance
    exact le_trans (hρ.2.2.2.1 g₀ g₀) (hρ.2.2.2.2 g₀ g₀)
  have hW' : Measure.Weight (fun ω ↦ g ω * W ω) (mg * m) (Mg * M) :=
    ⟨hg.meas.mul hW.meas, mul_pos hg.mpos hW.mpos,
      fun ω ↦ mul_le_mul (hg.lo ω) (hW.lo ω) hW.mpos.le (hg.pos ω).le,
      fun ω ↦ mul_le_mul (hg.hi ω) (hW.hi ω) (hW.pos ω).le
        (le_trans (hg.pos ω).le (hg.hi ω))⟩
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hZ := Measure.integral_W_pos (μ := μ) hW
  have hgpos : 0 < Measure.gibbs μ W g :=
    lt_of_lt_of_le hg.mpos (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  have hdisc : KrDiscrep μ ρ_dist W (fun ω ↦ g ω * W ω)
      (fun s ↦ if reads s then D_max else 0) := by
    intro s ω
    beta_reduce
    by_cases hs : reads s
    · rw [ite_eq_left hs]
      have htv := Measure.tv_le_one μ _ _ (Measure.cond_nonneg hW s ω)
        (Measure.cond_nonneg hW' s ω) (Measure.cond_integrable hW s ω)
        (Measure.cond_integrable hW' s ω) (Measure.cond_integral hW s ω)
        (Measure.cond_integral hW' s ω)
      have hkr := krBounded_of_tv μ hρ (Measure.cond_integrable hW s ω)
        (Measure.cond_integrable hW' s ω)
        (by rw [Measure.cond_integral hW s ω, Measure.cond_integral hW' s ω])
      refine ⟨hD0, fun ψ hψ hlip ↦ le_trans (hkr.2 ψ hψ hlip) ?_⟩
      calc Measure.tv μ (Measure.cond μ W s ω)
              (Measure.cond μ (fun ω ↦ g ω * W ω) s ω) * D_max
          ≤ 1 * D_max := mul_le_mul_of_nonneg_right htv hD0
        _ = D_max := one_mul D_max
    · rw [ite_eq_right hs]
      have heq : Measure.cond μ (fun ω ↦ g ω * W ω) s ω = Measure.cond μ W s ω := by
        funext x
        simp only [Measure.cond, Measure.zsite, hfree s hs ω]
        rw [integral_const_mul, mul_div_mul_left _ _ (hg.pos ω).ne']
      refine ⟨le_rfl, fun ψ _ _ ↦ ?_⟩
      rw [heq]
      simp
  have htilt : Measure.gibbs μ (fun ω ↦ g ω * W ω) f =
      Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g := by
    simp only [Measure.gibbs]
    have hnum : ∫ ω, g ω * W ω * f ω ∂(Measure.conf μ) =
        ∫ ω, W ω * (f ω * g ω) ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hden : ∫ ω, g ω * W ω ∂(Measure.conf μ) =
        ∫ ω, W ω * g ω ∂(Measure.conf μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']
  have hcomp := compare_weighted μ hρ hW hW' C hC hCW α hα0 hα1 hr0 w hw hrow φ hφ
    (fun s ↦ if reads s then D_max else 0) (fun t ↦ by split_ifs <;> linarith) hdisc
    hf d hfd a R hd fun t ht ↦ by simp [hreads t ht]
  rw [htilt] at hcomp
  have hkey : Measure.gibbs μ W (fun ω ↦ f ω * g ω) -
        Measure.gibbs μ W f * Measure.gibbs μ W g =
      Measure.gibbs μ W g *
        (Measure.gibbs μ W (fun ω ↦ f ω * g ω) / Measure.gibbs μ W g -
          Measure.gibbs μ W f) := by
    rw [mul_sub, mul_div_cancel₀ _ hgpos.ne']
    ring
  rw [hkey, abs_mul, abs_of_pos hgpos]
  exact mul_le_mul_of_nonneg_left hcomp hgpos.le

section Fixed

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem fixed_weighted_kr {T : Type*} (src tgt : S → T)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e' ∧ own e ≠ tgt e')
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (hWinv : ∀ (γ : T → G) (u : S → G), W (act src tgt γ u) = W u)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep (probHaar G) ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : FreeRows C A α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (hfinv : ∀ (γ : T → G) (u : S → G), f (act src tgt γ u) = f u)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hginv : ∀ (γ : T → G) (u : S → G), g (act src tgt γ u) = g u)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs (probHaar G) W (fun ω ↦ f ω * g ω) -
        Measure.gibbs (probHaar G) W f * Measure.gibbs (probHaar G) W g| ≤
      Measure.gibbs (probHaar G) W g *
        ((∑ t, if reads t then D_max else 0) * (∑ t, d t) * α ^ R / (1 - α)) := by
  have hgo : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hfg : Measure.Obs (fun ω ↦ f ω * g ω) (K * Mg) :=
    ⟨hf.meas.mul hg.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf.bd ω) (hgo.bd ω) (abs_nonneg _) hf.nonneg_K⟩
  have e1 := gibbs_eq_gibbs_fixOn src tgt hW hfg hWinv
    (fun γ u ↦ by rw [hfinv, hginv]) own rank A hown hord
  have e2 := gibbs_eq_gibbs_fixOn src tgt hW hf hWinv hfinv own rank A hown hord
  have e3 := gibbs_eq_gibbs_fixOn src tgt hW hgo hWinv hginv own rank A hown hord
  have hW' : Measure.Weight (fun u ↦ W (fixOn A u)) m M :=
    ⟨hW.meas.comp (measurable_fixOn A), hW.mpos, fun ω ↦ hW.lo _, fun ω ↦ hW.hi _⟩
  have hC' : ∀ s t, 0 ≤ (if s ∈ A ∨ t ∈ A then 0 else C s t) := fun s t ↦ by
    split_ifs
    · exact le_rfl
    · exact hC s t
  obtain ⟨hr0, w, hw, hrow⟩ := hrow
  have hrow' : ∀ s, ∑ t, (if s ∈ A ∨ t ∈ A then 0 else C s t) * w t ≤
      (2 * α - 1) * w s := fun s ↦ by
    by_cases hs : s ∈ A
    · simpa [hs] using mul_nonneg hr0 (zero_le_one.trans (hw s).1)
    · simpa [hs] using hrow s hs
  have hφ' : RangeOne (fun s t ↦ if s ∈ A ∨ t ∈ A then 0 else C s t) φ := fun s t hst ↦ by
    change (if s ∈ A ∨ t ∈ A then 0 else C s t) = 0
    rw [hφ s t hst]
    simp
  have hf' : Measure.Obs (fun u ↦ f (fixOn A u)) K :=
    ⟨hf.meas.comp (measurable_fixOn A), fun ω ↦ hf.bd _⟩
  have hfd' : LipBound ρ_dist (fun u ↦ f (fixOn A u)) d := by
    refine ⟨hfd.1, fun s ω x x' ↦ ?_⟩
    change |f (fixOn A (Function.update ω s x)) - f (fixOn A (Function.update ω s x'))| ≤
      d s * ρ_dist x x'
    by_cases hs : s ∈ A
    · rw [fixOn_update_of_mem hs, fixOn_update_of_mem hs, sub_self, abs_zero]
      exact mul_nonneg (hfd.1 s) (hρ.2.2.2.1 x x')
    · rw [fixOn_update_of_not_mem hs, fixOn_update_of_not_mem hs]
      exact hfd.2 s (fixOn A ω) x x'
  have hg' : Measure.Weight (fun u ↦ g (fixOn A u)) mg Mg :=
    ⟨hg.meas.comp (measurable_fixOn A), hg.mpos, fun ω ↦ hg.lo _, fun ω ↦ hg.hi _⟩
  have hfree' : ∀ s, ¬ reads s → ∀ ω x,
      g (fixOn A (Function.update ω s x)) = g (fixOn A ω) := fun s hs ω x ↦ by
    by_cases hsA : s ∈ A
    · rw [fixOn_update_of_mem hsA]
    · rw [fixOn_update_of_not_mem hsA]
      exact hfree s hs (fixOn A ω) x
  have hcov := cov_weighted_kr (μ := probHaar G) hρ hW' _ hC'
    (krInterdep_comp_fixOn A hW.pos hCW) α hα0 hα1 hr0 w hw hrow' φ hφ' hf' d hfd' a R hd hg' reads
    hfree' hreads
  rw [e1, e2, e3]
  exact hcov

end Fixed

/-! ## From the fixed-gauge estimate to the Wilson boxes

We carry FreeRows through the gauge average of the boundary insertion,
the difference of plaquette means and the coupling integral. The three
arguments follow the corresponding fixed-gauge proofs with the weighted
comparison in place of the unweighted comparison.
-/

private theorem decimated_cov_weighted {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k j : ℕ}
    (hN0 : N 0 = 2 * k + 2) (hkj : k = 2 * j + 3) {t α : ℝ}
    (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (C : KeptLink N → KeptLink N → ℝ) (hC0 : ∀ x y, 0 ≤ C x y)
    (hCW : KrInterdep (probHaar SU2Group) su2ChordDist
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C)
    (A : Finset (KeptLink N)) (hA : Fixable A)
    (hrow : FreeRows C A α)
    (hφ : RangeOne C (fun x : KeptLink N ↦ lev k x.1 / 2))
    (p : Plaquette4D N) (hp : (p.1 0).val = k)
    {g : (Link4D N → SU2Group) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * k + 1 → Measure.Free g e)
    (hginv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      g (gaugeTransform4D γ U) = g U) :
    |Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
          (fun U ↦ χ (plaquetteHolonomy4D U p) * g U) -
        Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
            (fun U ↦ χ (plaquetteHolonomy4D U p)) *
          Measure.gibbs (probHaar SU2Group)
            (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g| ≤
      Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g *
        ((2 * (Fintype.card (KeptLink N) : ℝ)) *
          ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
          α ^ j / (1 - α)) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨W, hWdef⟩ : ∃ W : (Link4D N → SU2Group) → ℝ, W = wilsonBoltzmann4D χ t := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨mW, MW, hW⟩ : ∃ mW MW : ℝ, Measure.Weight W mW MW := by
    rw [hWdef]; exact ⟨_, _, wilson_weight (N := N) hχ su2_abs_charPlaq_le t⟩
  have hcf : ∀ {a e : Link4D N},
      (∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.CondFree (probHaar SU2Group) W a e := fun hno ↦ by
    rw [hWdef]; exact wilson_condFree χ t hno
  obtain ⟨a, ⟨hap, hac⟩, -⟩ := existsUnique_cover h2 hE p
  obtain ⟨f, hfdef⟩ : ∃ f : (Link4D N → SU2Group) → ℝ,
      f = fun U ↦ χ (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hf : Measure.Obs f 2 := by rw [hfdef]; exact plaq_obs hχ su2_abs_charPlaq_le p
  have hffree : ∀ e : Link4D N, e ∉ plaqBoundary p → Measure.Free f e := fun e he ω x ↦ by
    rw [hfdef]; exact congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω he x)
  obtain ⟨f', hf'def⟩ : ∃ f' : (Link4D N → SU2Group) → ℝ,
      f' = Measure.condExp (probHaar SU2Group) W a f := ⟨_, rfl⟩
  have hf' : Measure.Obs f' 2 := by rw [hf'def]; exact Measure.condExp_obs hW a hf
  have hf'free : ∀ e : Link4D N,
      (e ≠ a → ∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.Free f' e := fun e he ↦ by
    rw [hf'def]
    by_cases hea : e = a
    · rw [hea]; exact Measure.free_condExp_self W a f
    · exact Measure.free_condExp hea (hcf (he hea)) (hffree e (he hea p hap))
  have hf'cov : ∀ e : Link4D N, IsCover e → Measure.Free f' e := fun e hec ↦
    hf'free e fun hea q haq ↦ not_mem_plaqBoundary_of_cover h2 hE hac hec (Ne.symm hea) haq
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  obtain ⟨L, hLdef⟩ : ∃ L : List (Link4D N), L = (Finset.univ.filter (fun e : Link4D N ↦
      IsCover e ∧ (linkTime e = 0 ∨ linkTime e = 2 * k + 1))).toList := ⟨_, rfl⟩
  have hLmem : ∀ s : Link4D N, s ∈ L ↔
      IsCover s ∧ (linkTime s = 0 ∨ linkTime s = 2 * k + 1) := fun s ↦ by
    rw [hLdef, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : (Link4D N → SU2Group) → ℝ,
      g' = Measure.sweep (probHaar SU2Group) W L g := ⟨_, rfl⟩
  have hg'obs : Measure.Obs g' Mg := by rw [hg'def]; exact Measure.sweep_obs hW L hgobs
  have hg'lo : ∀ ω, mg ≤ g' ω := fun ω ↦ by rw [hg'def]; exact Measure.le_sweep hW L hgobs hg.lo ω
  have hLcf : ∀ s ∈ L, ∀ e : Link4D N, IsCover e → s ≠ e →
      Measure.CondFree (probHaar SU2Group) W s e := fun s hs e hec hse ↦
    hcf fun q hsq ↦ not_mem_plaqBoundary_of_cover h2 hE ((hLmem s).mp hs).1 hec hse hsq
  have hg'cov : ∀ e : Link4D N, IsCover e → Measure.Free g' e := fun e hec ↦ by
    rw [hg'def]
    by_cases heL : e ∈ L
    · exact Measure.free_sweep_mem L
        (fun s hs s' hs' hss ↦ hLcf s hs s' ((hLmem s').mp hs').1 hss) g e heL
    · have hne : ¬(linkTime e = 0 ∨ linkTime e = 2 * k + 1) :=
        fun h ↦ heL ((hLmem e).mpr ⟨hec, h⟩)
      exact Measure.free_sweep L (fun s hs hse ↦ hLcf s hs e hec hse)
        (hgfree e (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h)))
  have hg'far : ∀ e : Link4D N,
      ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1) →
      Measure.Free g' e := fun e he ↦ by
    rw [hg'def]
    exact Measure.free_sweep L
      (fun s hs _ ↦ hcf (no_common_of_cut hN0 ((hLmem s).mp hs).2 he))
      (hgfree e (fun h ↦ he (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ he (Or.inr (Or.inl h))))
  have hta := linkTime_of_mem hN0 hp hap
  have hga : Measure.Free g a := hgfree a (by omega) (by omega)
  have hfg : Measure.Obs (fun U ↦ g U * f U) (Mg * 2) :=
    ⟨hgobs.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hgobs.bd ω) (hf.bd ω) (abs_nonneg _) hgobs.nonneg_K⟩
  have hE1a : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    have e1 : (fun U ↦ f U * g U) = fun U ↦ g U * f U := funext fun U ↦ mul_comm _ _
    have e3 : (fun U ↦ f' U * g U) = fun U ↦ g U * f' U := funext fun U ↦ mul_comm _ _
    have e2 := Measure.gibbs_condExp (μ := probHaar SU2Group) hW a hfg
    rw [Measure.condExp_mul_of_free hga f, ← hf'def] at e2
    rw [e1, e3]; exact e2.symm
  have hE1b : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g' U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    rw [hg'def]
    exact Measure.gibbs_mul_sweep hW hf' L (fun s hs ↦ hf'cov s ((hLmem s).mp hs).1) hgobs
  have hE3a : Measure.gibbs (probHaar SU2Group) W g' =
      Measure.gibbs (probHaar SU2Group) W g := by
    rw [hg'def]; exact Measure.gibbs_sweep hW L hgobs
  have hE2a : Measure.gibbs (probHaar SU2Group) W f' =
      Measure.gibbs (probHaar SU2Group) W f := by
    rw [hf'def]; exact Measure.gibbs_condExp hW a hf
  have htr : ∀ {Φ : (Link4D N → SU2Group) → ℝ} {K : ℝ}, Measure.Obs Φ K →
      (∀ e : Link4D N, IsCover e → Measure.Free Φ e) →
      Measure.gibbs (probHaar SU2Group) W Φ =
        Measure.gibbs (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
          (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := fun hΦ hfree ↦ by
    rw [hWdef]; exact gibbs_wilson_eq_gibbs_decimated hχ su2_abs_charPlaq_le t hΦ hfree
  let F : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀)
  let Γ : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ g' (merge (fun _ ↦ 1) u₀)
  have hmm : Measurable fun u₀ : KeptLink N → SU2Group ↦
      merge (fun _ : CoverLink N ↦ (1 : SU2Group)) u₀ := measurable_merge_kept _
  have hFobs : Measure.Obs F 2 := ⟨hf'.meas.comp hmm, fun u₀ ↦ hf'.bd _⟩
  have hΓw : Measure.Weight Γ mg Mg :=
    ⟨hg'obs.meas.comp hmm, hg.mpos, fun u₀ ↦ hg'lo _,
      fun u₀ ↦ le_trans (le_abs_self _) (hg'obs.bd _)⟩
  have hD2 : Measure.gibbs (probHaar SU2Group) W f =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) F := by
    rw [← hE2a, htr hf' hf'cov]
  have hD3 : Measure.gibbs (probHaar SU2Group) W g =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) Γ := by
    rw [← hE3a, htr hg'obs hg'cov]
  have hfg' : Measure.Obs (fun U ↦ f' U * g' U) (2 * Mg) :=
    ⟨hf'.meas.mul hg'obs.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hf'.bd ω) (hg'obs.bd ω) (abs_nonneg _) hf'.nonneg_K⟩
  have hfg'cov : ∀ e : Link4D N, IsCover e → Measure.Free (fun U ↦ f' U * g' U) e :=
    fun e hec ω x ↦ by
      change f' (Function.update ω e x) * g' (Function.update ω e x) = f' ω * g' ω
      rw [hf'cov e hec ω x, hg'cov e hec ω x]
  have hD1 : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
        (fun u₀ ↦ F u₀ * Γ u₀) := by
    rw [hE1a, ← hE1b, htr hfg' hfg'cov]
  have hla : lev k a ≤ 1 := by unfold lev Nat.dist; omega
  let L_c : ℝ := 8 + 64 * t * Real.exp (32 * t)
  have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
  let d : KeptLink N → ℝ := fun x ↦ if commonPlaq a x.1 = 0 then 0 else L_c
  have hF_lip : LipBound su2ChordDist F d := by
    have h := decimated_plaq_condExp_lip_su2ChordDist h3 ht p a hac hap
    simpa [F, d, L_c, hf'def, hfdef, hWdef] using h
  have hdsum : ∑ x : KeptLink N, d x ≤ L_c * (Fintype.card (KeptLink N) : ℝ) := by
    have k1 : ∑ x : KeptLink N, d x ≤ ∑ _x : KeptLink N, L_c :=
      Finset.sum_le_sum fun x _ ↦ by dsimp [d]; split_ifs <;> linarith
    have k2 : (∑ _x : KeptLink N, L_c) = L_c * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hdlev : ∀ x : KeptLink N, 1 < lev k x.1 / 2 → d x = 0 := fun x hx ↦ by
    have hc : commonPlaq a x.1 = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      have k1 := lev_le_of_common_even hN0 hq.1 hq.2
      omega
    dsimp [d]; rw [ite_eq_left hc]
  have hΓfree : ∀ x : KeptLink N,
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) →
      ∀ ω v, Γ (Function.update ω x v) = Γ ω := fun x hx ω v ↦ by
    dsimp [Γ]; rw [merge_update_kept]; exact hg'far x.1 hx _ v
  have hreads : ∀ x : KeptLink N, lev k x.1 / 2 < 1 + j →
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) := by
    intro x hx h; unfold lev Nat.dist at hx; omega
  obtain ⟨mD, MD, hWD⟩ : ∃ mD MD : ℝ, Measure.Weight
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) mD MD :=
    ⟨_, _, decimated_weight hχ su2_abs_charPlaq_le t⟩
  have hWinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      W (gaugeTransform4D γ U) = W U := fun γ U ↦ by
    rw [hWdef]
    exact wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj SU2Group su2FundRep) t γ U
  have hfinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      f (gaugeTransform4D γ U) = f U := fun γ U ↦ by
    rw [hfdef]
    change χ (plaquetteHolonomy4D (gaugeTransform4D γ U) p) = χ (plaquetteHolonomy4D U p)
    rw [plaquetteHolonomy4D_gaugeTransform]
    exact charPlaq_conj SU2Group su2FundRep _ _
  have hf'inv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      f' (gaugeTransform4D γ U) = f' U := fun γ U ↦ by
    rw [hf'def]
    exact condExp_bitrans hW.meas hf.meas (fun e ↦ γ (lSrc e)) (fun e ↦ (γ (lTgt e))⁻¹)
      (hWinv γ) (hfinv γ) a U
  have hg'inv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      g' (gaugeTransform4D γ U) = g' U := fun γ U ↦ by
    rw [hg'def]
    exact sweep_bitrans hW (fun e ↦ γ (lSrc e)) (fun e ↦ (γ (lTgt e))⁻¹) (hWinv γ) L hgobs
      (hginv γ) U
  have hDinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      decimatedWeight χ t (act kSrc kTgt γ u) = decimatedWeight χ t u := fun γ u ↦
    decimatedWeight_act hχ (charPlaq_conj SU2Group su2FundRep) t γ u
  have hFinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      F (act kSrc kTgt γ u) = F u := fun γ u ↦
    kept_invariant_of_free_cover hf'cov hf'inv γ u
  have hΓinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      Γ (act kSrc kTgt γ u) = Γ u := fun γ u ↦
    kept_invariant_of_free_cover hg'cov hg'inv γ u
  obtain ⟨own, rank, hown, hord⟩ := hA
  have hcov := fixed_weighted_kr kSrc kTgt own rank A hown hord
    su2ChordDist_isBoundedPseudometric hWD hDinv C hC0 hCW α hα0 hα1 hrow
    (fun x : KeptLink N ↦ lev k x.1 / 2) hφ hFobs hFinv d hF_lip 1 j hdlev hΓw hΓinv
    (fun x : KeptLink N ↦
      linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨ linkTime x.1 = 1)
    hΓfree hreads
  rw [← hD1, ← hD2, ← hD3] at hcov
  have h1α : 0 < 1 - α := by linarith
  have hsr : (∑ x : KeptLink N,
      if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ 2 * (Fintype.card (KeptLink N) : ℝ) := by
    have hle : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ ∑ _x : KeptLink N, (2 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _x : KeptLink N, (2 : ℝ)) = 2 * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hd0 : 0 ≤ ∑ x : KeptLink N, d x := Finset.sum_nonneg fun x _ ↦ hF_lip.1 x
  have hB : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) * (∑ x : KeptLink N, d x) *
        α ^ j / (1 - α) ≤
      (2 * (Fintype.card (KeptLink N) : ℝ)) * (L_c * (Fintype.card (KeptLink N) : ℝ)) *
        α ^ j / (1 - α) := by
    rw [div_le_div_iff_of_pos_right h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsr hdsum hd0 (by positivity))
      (pow_nonneg hα0 _)
  have hgpos : 0 ≤ Measure.gibbs (probHaar SU2Group) W g :=
    le_trans hg.mpos.le (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  subst hfdef
  exact le_trans hcov (mul_le_mul_of_nonneg_left hB hgpos)

private theorem swap_weighted (j : ℕ) {β α : ℝ}
    (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ t ∈ Set.Icc (0 : ℝ) β,
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∃ A : Finset (KeptLink N), Fixable A ∧
          FreeRows C A α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤
      β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        (α ^ j / (1 - α))) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  let Ms := spaceSides (4 * j + 7)
  let N := cons4 (4 * j + 7 + 1) Ms
  have hMs : ∀ a : Fin 3, 3 ≤ Ms a := fun _ ↦ by change 3 ≤ 2 * (4 * j + 7 + 1); omega
  have hMsE : ∀ a : Fin 3, Even (Ms a) := fun _ ↦ by
    change Even (2 * (4 * j + 7 + 1))
    exact even_two_mul _
  have hN0 : N 0 = 2 * (2 * j + 3) + 2 := by dsimp [N]; omega
  have h3 : ∀ μ : Fin 4, 3 ≤ N μ := fun μ ↦
    Fin.cases (by dsimp [N]; omega) (fun a ↦ hMs a) μ
  have hE : ∀ μ : Fin 4, Even (N μ) := fun μ ↦
    Fin.cases (by dsimp [N]; exact ⟨2 * j + 4, by omega⟩) (fun a ↦ hMsE a) μ
  have hcSN : Fintype.card (Site4D N) = 8 * (4 * j + 8) ^ 4 := by
    dsimp [N, Ms]; rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hcLN : Fintype.card (Link4D N) = 32 * (4 * j + 8) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]; ring
  have hcS : (Fintype.card (Site4D N) : ℝ) = 8 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]; push_cast; ring
  have hcL : (Fintype.card (Link4D N) : ℝ) = 32 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]; push_cast; ring
  have h1α : 0 < 1 - α := by linarith
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D SU2Group χ t N (plaqSum χ) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms) (plaqSum χ)| ≤
        196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α)) := by
    intro t ht
    obtain ⟨C, hC0, hCW, ⟨A, hA, hrow⟩, hφ⟩ := hkr t ht
    obtain ⟨jj, hjj⟩ : ∃ jj : Fin (4 * j + 7), jj.val = 2 * j + 3 := ⟨⟨2 * j + 3, by omega⟩, rfl⟩
    have hL_mono : 8 + 64 * t * Real.exp (32 * t) ≤ 8 + 64 * β * Real.exp (32 * β) := by
      have hexp : Real.exp (32 * t) ≤ Real.exp (32 * β) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hm := mul_le_mul ht.2 hexp (Real.exp_pos _).le hβ
      linarith
    have hshift : ∀ p : Plaquette4D N, (p.1 0).val = 2 * j + 3 →
        |ymExpect4D SU2Group χ t N (fun U ↦ χ (plaquetteHolonomy4D U p)) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V) p))| ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
      intro p hp
      obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 4 * j + 7) hχ t
      have hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * (2 * j + 3) + 1 →
          Measure.Free (swapInner χ t Ms (4 * j + 7)) e := fun e h0 hm ω x ↦
        swapInner_update_of_inner χ t ω h0 (fun h ↦ hm (by omega)) x
      have hWw := wilson_weight (N := N) hχ su2_abs_charPlaq_le t
      have hWinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          wilsonBoltzmann4D χ t (gaugeTransform4D γ U) = wilsonBoltzmann4D χ t U := fun γ U ↦
        wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj SU2Group su2FundRep) t γ U
      have hfo := plaq_obs (N := N) hχ su2_abs_charPlaq_le p
      have hfinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          χ (plaquetteHolonomy4D (gaugeTransform4D γ U) p) = χ (plaquetteHolonomy4D U p) :=
        fun γ U ↦ by
          rw [plaquetteHolonomy4D_gaugeTransform]
          exact charPlaq_conj SU2Group su2FundRep _ _
      have hgo : Measure.Obs (swapInner χ t Ms (4 * j + 7)) Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
      have hav := gaugeAvg_weight (lSrc (N := N)) lTgt hg
      have havfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * (2 * j + 3) + 1 →
          Measure.Free (gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7))) e :=
        fun e h0 hm ω x ↦ gaugeAvg_free lSrc lTgt (hgfree e h0 hm) ω x
      have havinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7)) (gaugeTransform4D γ U) =
            gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7)) U :=
        fun γ U ↦ gaugeAvg_act lSrc lTgt hg.meas γ U
      have hcov := decimated_cov_weighted h3 hE hN0 rfl ht.1 hα0 hα1 C hC0 hCW
        A hA hrow hφ p hp hav havfree havinv
      have hconv := gibbs_mul_gaugeAvg (lSrc (N := N)) lTgt hWw hfo hgo hWinv hfinv
      rw [hconv.1, hconv.2] at hcov
      have hUW := unwrap_covariance hχ t Ms (4 * j + 7)
        (φ := fun U ↦ χ (plaquetteHolonomy4D U p))
        (hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
      have hpos := swapMean_pos hχ t Ms (4 * j + 7)
      have hcard : (Fintype.card (KeptLink N) : ℝ) ≤ (Fintype.card (Link4D N) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le _
      have hLt_nn : 0 ≤ 8 + 64 * t * Real.exp (32 * t) := by
        have := ht.1; positivity
      have hB : (2 * (Fintype.card (KeptLink N) : ℝ)) *
            ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
            α ^ j / (1 - α) ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
        rw [div_le_div_iff_of_pos_right h1α]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 _)
        refine mul_le_mul (by linarith) ?_ (mul_nonneg hLt_nn (Nat.cast_nonneg _)) (by positivity)
        exact mul_le_mul hL_mono hcard (Nat.cast_nonneg _) (by linarith)
      exact abs_le_of_mul_cov_fixed hpos hUW hcov hB
    have h1 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have h2 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have hcardN : Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) =
        2 * Fintype.card (Site4D N) := by
      dsimp [N]; rw [card_site4D_cons4, card_site4D_cons4]; ring
    have hcard : (Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) : ℝ) =
        2 * (Fintype.card (Site4D N) : ℝ) := by exact_mod_cast hcardN
    have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        |ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)))| ≤
        (2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α) := by
      intro pq
      have hfb : (fun V : Link4D (cons4 (2 * (4 * j + 7 + 1)) Ms) → SU2Group ↦
          χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) =
          fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V)
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)) :=
        funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
      rw [hfb]
      refine hshift _ ?_
      change (timeOf (4 * j + 7) jj.castSucc).val = 2 * j + 3
      rw [timeOf_val, Fin.val_castSucc, hjj]
    rw [h1, h2, hcard]
    have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        (ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))))| ≤
        6 * ((2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_orientedPlanes4D]
      norm_num
    rw [Finset.sum_sub_distrib] at hsum
    have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
    have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D N) : ℝ) := by positivity
    rw [heq, abs_mul, abs_of_nonneg h2c]
    have hstep := mul_le_mul_of_nonneg_left hsum h2c
    rw [hcS, hcL] at hstep
    rw [hcS]
    exact hstep.trans_eq (by ring)
  exact swapDefect4D_le_of_slope_bound hχ hβ (4 * j + 7) hslope

private theorem window_weighted {β_max α : ℝ}
    (hβ : 0 ≤ β_max) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ β_max →
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∃ A : Finset (KeptLink N), Fixable A ∧
          FreeRows C A α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    SU2ColdWindowUpTo β_max := by
  let A_c : ℝ := β_max * (196608 * (8 + 64 * β_max * Real.exp (32 * β_max)))
  have hA_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
  obtain ⟨j, hj⟩ := exists_decBound_le hA_nn hα0 hα1
  refine ⟨32 * (4 * j + 7 + 1), fun N hN β hβ0 hβ_le ↦ ?_⟩
  have hside : swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤ 1 / 80 := by
    have h := swap_weighted j hβ0 hα0 hα1
      (fun t ht ↦ hkr j t ht.1 (ht.2.trans hβ_le))
    have hL_mono : 8 + 64 * β * Real.exp (32 * β) ≤ 8 + 64 * β_max * Real.exp (32 * β_max) := by
      have hexp : Real.exp (32 * β) ≤ Real.exp (32 * β_max) := Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul hβ_le hexp (Real.exp_pos _).le hβ
      linarith
    have hprod_le : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) ≤ A_c := by
      dsimp [A_c]
      have h1 : 196608 * (8 + 64 * β * Real.exp (32 * β)) ≤
          196608 * (8 + 64 * β_max * Real.exp (32 * β_max)) := by linarith
      exact mul_le_mul hβ_le h1 (by positivity) hβ
    have hfac_nn : 0 ≤ ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by
      have h1α : 0 < 1 - α := by linarith
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 12) (div_nonneg (pow_nonneg hα0 j) h1α.le)
    have hmul := mul_le_mul_of_nonneg_right hprod_le hfac_nn
    have hrew1 : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) *
        (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α))) := by ring
    have hrew2 : A_c * (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        A_c * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by ring
    linarith
  have hfar := carrier_far su2GaugeCarrier β (N := 4 * j + 7 + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

/-- Uniform coldness for the original Wilson weight up through 381/2000. -/
theorem su2_window_1905 : SU2ColdWindowUpTo (381 / 2000) := by
  refine window_weighted (α := 9999 / 10000) (by norm_num) (by norm_num) (by norm_num)
    fun j t ht0 htβ ↦ ?_
  let Ms := spaceSides (4 * j + 7)
  let N := cons4 (4 * j + 7 + 1) Ms
  have hMs : ∀ a : Fin 3, 3 ≤ Ms a := fun _ ↦ by change 3 ≤ 2 * (4 * j + 7 + 1); omega
  have hMsE : ∀ a : Fin 3, Even (Ms a) := fun _ ↦ by
    change Even (2 * (4 * j + 7 + 1)); exact even_two_mul _
  have hN0 : N 0 = 2 * (2 * j + 3) + 2 := by dsimp [N]; omega
  have h3 : ∀ μ : Fin 4, 3 ≤ N μ := fun μ ↦
    Fin.cases (by dsimp [N]; omega) (fun a ↦ hMs a) μ
  have hE : ∀ μ : Fin 4, Even (N μ) := fun μ ↦
    Fin.cases (by dsimp [N]; exact ⟨2 * j + 4, by omega⟩) (fun a ↦ hMsE a) μ
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  let k : ℝ := 2549 / 10000
  have hk : 0 ≤ k := by norm_num [k]
  have ht : 0 ≤ 2 * k * t := by positivity
  have ht' : 2 * k * t ≤ 2 * k * (381 / 2000) :=
    mul_le_mul_of_nonneg_left htβ (by positivity)
  have hsq := pow_le_pow_left₀ ht ht' 2
  have h6 : 6 * (2 * k * t) ^ 2 < 1 := by unfold k at hsq ⊢; linarith only [hsq]
  have h12 : 12 * k * t < 1 := by unfold k; linarith only [htβ]
  have hK : TiltKR k (6 * t) := tiltKR_mono TiltFifth.tiltKR_fifth (by linarith only [htβ])
  obtain ⟨w, hw, hwc⟩ := weighted_free_row h2 hE h6
  refine ⟨rowC k t, rowC_nonneg h6, su2_decimated_krInterdep h3 hE ht0 hk hK h12,
    ⟨frozenSet, fixable_frozenSet h2 hE, by norm_num, w, hw, fun x hx ↦ ?_⟩, ?_⟩
  · refine (hwc x hx).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (hw x).1))
    rw [div_le_iff₀ (by linarith only [h6])]
    unfold k at hsq ⊢
    linarith only [hsq]
  · intro x y hlev
    exact rowC_eq_zero_of_decimC (rangeOne_decimC hN0 1 x y hlev)

end
end Aperanton.WilsonWeightedRow

namespace Aperanton.WilsonInverseStep

open Real Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.EachZoom4D
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelDefect levelDefect_zero)
open Aperanton.WeightedMoveCurvature4D (weightedMove weightedMove_eq)
open private actual to_all_sides from
  Aperanton.SignedWilsonComparisonBelowAnInverseBlockingThresholdOfSU24D

noncomputable section
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

private lemma initial_cost {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 41 / 200) (k : ℕ) :
    seamCost (energy β k) ≤ 1 := by
  cases k with
  | zero =>
    exact (cost_zero hb).trans (by linarith only [pow_le_pow_left₀ hb hu 2])
  | succ j =>
    have hd (l : ℕ) : ∀ x y, energy β (l + 1) x - energy β (l + 1) y ≤ 18 / 100 := by
      induction l with
      | zero => exact star_first_range hb hu
      | succ l ih =>
        exact fun x y ↦ (blocking_range (actual hb (l + 1)) ih x y).trans (by norm_num)
    exact (cost_quadratic (actual hb _) (hd j)).trans (by norm_num)

/-- One starting side and one bound for arbitrarily many doublings. -/
theorem dyadic_weighted_window :
    ∃ M : ℕ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 41 / 200 →
      ∀ k : ℕ, (k ≠ 0 ∨ β ≤ 381 / 2000) →
      ∀ j N : ℕ, ∀ [NeZero N], 2 ^ j * M ≤ N →
        levelDefect χ β k N ≤ 25 * (1 / 11) ^ (2 ^ j : ℕ) := by
  obtain ⟨U, hU, hs⟩ := signed_window_stars
  obtain ⟨T, ht⟩ := WilsonWeightedRow.su2_window_1905
  refine ⟨U + T, by omega, fun β hb hu k hk j N _ hn ↦ ?_⟩
  by_cases h : k = 0
  · subst k
    refine (to_all_sides hb 0 (M := U + T) (by omega) ?_ j N hn).2
    rw [levelDefect_zero]
    exact ht _ (by omega) _ hb (hk.resolve_left (by simp))
  · exact (hs β hb hu k (.inl h) j N ((Nat.mul_le_mul_left _ (Nat.le_add_right U T)).trans hn)).1

/-- The decay applies at every positive side, with a common prefactor
and length independent of both the coupling and the blocking index. -/
theorem all_side_ratio_weighted :
    ∃ L : ℕ, 0 < L ∧ ∃ C : ℝ, 0 < C ∧
      ∀ β : ℝ, 0 ≤ β → β ≤ 41 / 200 → ∀ k : ℕ, (k ≠ 0 ∨ β ≤ 381 / 2000) →
      ∀ N : ℕ, ∀ [NeZero N],
        |weightedMove χ β k N| ≤ C * (1 / 11) ^ (N / L) ∧
        exp (-(C * (1 / 11) ^ (N / L))) ≤ boxRatio β k (2 * N) / boxRatio β (k + 1) N ∧
        boxRatio β k (2 * N) / boxRatio β (k + 1) N ≤ exp (C * (1 / 11) ^ (N / L)) := by
  obtain ⟨M, hm, hs⟩ := dyadic_weighted_window
  let C : ℝ := 25 + (2 * (M : ℝ)) ^ 3
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2 * M, by omega, C, hc, fun β hb hu k hk N _ ↦ ?_⟩
  have bound (l n : ℕ) [NeZero n] (hl : l ≠ 0 ∨ β ≤ 381 / 2000) (hn : N ≤ n) :
      0 ≤ levelDefect χ β l n ∧
        levelDefect χ β l n ≤ C * (1 / 11) ^ (N / (2 * M)) := by
    constructor
    · rw [levelDefect_eq χ hb]
      exact defect_nonneg (actual hb l) n
    by_cases h : n < M
    · rw [Nat.div_eq_of_lt (show N < 2 * M by omega), pow_zero, mul_one, levelDefect_eq χ hb]
      refine (defect_le_slice_cost (actual hb l) n).trans ?_
      have hnm : (n : ℝ) ≤ M := by exact_mod_cast h.le
      calc
        _ ≤ (2 * (n : ℝ)) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (initial_cost hb hu l) (by positivity)
        _ ≤ C := by
          rw [mul_one]
          exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hnm
            (by norm_num : (0 : ℝ) ≤ 2)) 3).trans (le_add_of_nonneg_left (by norm_num))
    let j := Nat.log 2 (n / M)
    have hd : 0 < n / M := Nat.div_pos (by omega) hm
    have hj : 2 ^ j ≤ n / M := Nat.pow_log_le_self _ hd.ne'
    have hj' : n / M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hg : N / (2 * M) ≤ 2 ^ j := by
      rw [mul_comm 2 M, ← Nat.div_div_eq_div_mul]
      rw [pow_succ] at hj'
      have hsub : N / M ≤ n / M := Nat.div_le_div_right hn
      omega
    refine (hs β hb hu l hl j n ((Nat.le_div_iff_mul_le hm).mp hj)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hg) (by positivity) hc.le
  have ha := bound k (2 * N) hk (by omega)
  have hd := bound (k + 1) N (.inl (by omega)) le_rfl
  have hmove : |weightedMove χ β k N| ≤ C * (1 / 11) ^ (N / (2 * M)) := by
    rw [weightedMove_eq (continuous_charPlaq G su2FundRep) (charPlaq_conj G su2FundRep) hb]
    exact abs_le.mpr ⟨by linarith only [ha.2, hd.1], by linarith only [ha.1, hd.2]⟩
  rw [(signed_ratio hb k N).1, exp_le_exp, exp_le_exp]
  exact ⟨hmove, abs_le.mp hmove⟩

/-- Exclusion of the all-side hot level even at the lower bar 21/200. -/
theorem no_hot_weighted {β : ℝ} (hb : 0 ≤ β) (hu : β ≤ 41 / 200) (k : ℕ)
    (hk : k ≠ 0 ∨ β ≤ 381 / 2000) :
    ¬ ∀ N : ℕ, 0 < N → 21 / 200 ≤ levelDefect χ β k N := by
  intro h
  obtain ⟨M, hm, hs⟩ := dyadic_weighted_window
  have hn : 0 < 2 ^ 2 * M := by positivity
  let _ : NeZero (2 ^ 2 * M) := ⟨hn.ne'⟩
  exact (h _ hn).not_gt ((hs β hb hu k hk 2 _ le_rfl).trans_lt (by norm_num))

end
end Aperanton.WilsonInverseStep
