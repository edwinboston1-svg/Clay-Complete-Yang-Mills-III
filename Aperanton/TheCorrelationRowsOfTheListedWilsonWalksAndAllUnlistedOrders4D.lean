/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D

/-!
# The common spatial correlation matrix and the complement of the listed walks

A row of the matrix counts squared correlations of the real walks with
their two global means subtracted. One representative is chosen per
assignment. The residual square uses every other assignment in the band.
Both mixed rectangles are retained before the high-degree estimate.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ListedFrame
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange (retained_exact)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.OffWalk (pair_kernel kernelPart)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm_add_const_mul_self cenForm_self_nonneg)
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open private part_ct part_symm from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private sp_ct compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.WilsonHaarContraction4D.PrivateBond (regression)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private listed_witness from
  Aperanton.TheMinimumOverCompatibleFreeLinksInTheOrderedWilsonSquare4D
open private read_ct from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fluctuation fluctuation_ct fluctuation_pair fluctuation_cost cInt from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private integral_mul_sq_le from
  Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

open scoped Classical in
def representative (m : Pattern) : Desc :=
  if h : m ∈ listedCycles then Classical.choose (listed_witness h) else ⟨0,0,0,[],[]⟩

private lemma spec {m : Pattern} (h : m ∈ listedCycles) :
    m = descChoice 11 (representative m) ∧ goodD (representative m) = true ∧
      ((walkD (representative m)).map stepSrc).Nodup ∧ 2 ≤ (representative m).fr.length := by
  rw [representative,dite_eq_left h]
  exact Classical.choose_spec (listed_witness h)

private def f (m : Pattern) := readWalk (representative m)
private def v (m : Pattern) := sliceVariance (f m)
private def s (m : Pattern) := Real.sqrt (v m)
private def a (m : Pattern) := fundamental ^ (representative m).mvs.length * v m

private lemma vp {m : Pattern} (hm : m ∈ listedCycles) : 0 < v m := by
  have hg := (spec hm).2.1
  have hne := walkD_ne_nil hg
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
    (show (walkD (representative m)).map Prod.fst ≠ [] by simpa using hne)
  have hl : 0.529 ≤ v m := by
    simpa [v,f] using regression hg e he
      (show Continuous (fun _ : Ω ↦ (0:ℝ)) from continuous_const) (fun _ _ ↦ rfl) 0
  exact lt_of_lt_of_le (by norm_num) hl

/-- The square root of density is included in each column. Thus the Gram
integral has exactly one copy of the normalized interacting measure. -/
def column (m : Pattern) (X : Ω) := (s m)⁻¹ * fluctuation (f m) X
def corr (m n : Pattern) := ∫ X, column m X * column n X ∂μ₃
def row (m : Pattern) := ∑ n ∈ listedCycles, corr m n ^ 2

private lemma fc (m : Pattern) : Continuous (f m) := read_ct _

private lemma ct (m : Pattern) : Continuous (column m) :=
  continuous_const.mul (fluctuation_ct (fc _))

private lemma swap (m n : Pattern) : corr m n = corr n m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem standardized (m n : Pattern) :
    corr m n = (s m * s n)⁻¹ * ∫ X, source (f m) X * f n X ∂μ₃ := by
  rw [← fluctuation_pair (fc _) (fc _),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [column,mul_inv_rev]
  ring

private lemma one {m : Pattern} (hm : m ∈ listedCycles) : corr m m = 1 := by
  rw [standardized,← fluctuation_pair (fc _) (fc _),fluctuation_cost (fc _)]
  change (s m * s m)⁻¹ * v m = 1
  unfold s
  rw [Real.mul_self_sqrt (vp hm).le,inv_mul_cancel₀ (vp hm).ne']

theorem price {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    actualCell m n = a m * a n * corr m n ^ 2 := by
  obtain ⟨em,gm,sm,_⟩ := spec hm
  obtain ⟨en,gn,sn,_⟩ := spec hn
  rw [em,en,walk_cell gm gn sm sn,← em,← en,standardized,mul_pow,inv_pow,mul_pow]
  rw [show s m ^ 2 = v m from Real.sq_sqrt (vp hm).le,
      show s n ^ 2 = v n from Real.sq_sqrt (vp hn).le]
  have hp := (vp hm).ne'
  have hq := (vp hn).ne'
  unfold a f
  field_simp

private lemma diagonal {m : Pattern} (hm : m ∈ listedCycles) : actualCell m m = a m ^ 2 := by
  rw [price hm hm,one hm]
  ring

def combination (b : Pattern → ℝ) (X : Ω) :=
  ∑ m ∈ listedCycles, b m * column m X

/-- The Rayleigh bound for all signed combinations of the centered
variance-normalized listed words. -/
def FrameBound (L : ℝ) : Prop :=
  ∀ b : Pattern → ℝ, (∫ X, combination b X * combination b X ∂μ₃) ≤
    L * ∑ n ∈ listedCycles, b n ^ 2

/-- Only one test per row is needed from the full matrix bound. -/
theorem row_bound {L : ℝ} (h : FrameBound L) {m : Pattern} (hm : m ∈ listedCycles) :
    row m ≤ L := by
  let b := corr m
  have hb : Continuous (combination b) :=
    continuous_finsetSum _ (fun n _ ↦ continuous_const.mul (ct n))
  have he : (∫ X, column m X * combination b X ∂μ₃) = row m := by
    unfold combination
    simp only [Finset.mul_sum]
    rw [integral_finsetSum listedCycles
      (f := fun n X ↦ column m X * (b n * column n X))
      (fun n _ ↦ cInt μ₃ ((ct m).mul (continuous_const.mul (ct n))))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [mul_left_comm (column m _) (b n) _,integral_const_mul]
    exact (sq (corr m n)).symm
  have hc := integral_mul_sq_le μ₃ (ct m) hb
  rw [he,show (∫ X, column m X * column m X ∂μ₃) = 1 from one hm,one_mul] at hc
  have hp : 0 < row m := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨m,hm,by rw [one hm]; norm_num⟩
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact hc.trans (h b)

private def side (m n : Pattern) := actualCell m m * corr m n ^ 2

private lemma two_orders {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    2 * actualCell m n ≤ side m n + side n m := by
  rw [side,side,swap n m,diagonal hm,diagonal hn,price hm hn]
  linarith only [mul_nonneg (sq_nonneg (a m - a n)) (sq_nonneg (corr m n))]

/-- Weighted average of the row energies. This estimate remains valid for
nonuniform row bounds and leaves repeated descriptors at multiplicity one. -/
theorem weighted_rows :
    pairAmount listedCycles listedCycles ≤
      ∑ m ∈ listedCycles, actualCell m m * row m := by
  have h := Finset.sum_le_sum (s := listedCycles) fun m hm ↦
    Finset.sum_le_sum (s := listedCycles) fun n hn ↦ two_orders hm hn
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (s := listedCycles) (t := listedCycles) (f := fun m n ↦ side n m)] at h
  unfold row
  simp only [Finset.mul_sum]
  change pairAmount listedCycles listedCycles ≤ ∑ m ∈ listedCycles, ∑ n ∈ listedCycles, side m n
  unfold pairAmount
  linarith only [h]

def listedDiagonal := ∑ m ∈ listedCycles, actualCell m m

theorem price_rows {L : ℝ} (h : ∀ m ∈ listedCycles, row m ≤ L) :
    pairAmount listedCycles listedCycles ≤ L * listedDiagonal := by
  rw [listedDiagonal,mul_comm,Finset.sum_mul]
  exact weighted_rows.trans (Finset.sum_le_sum fun m hm ↦
    mul_le_mul_of_nonneg_left (h m hm) (actualCell_nonneg m m))

def unlisted : Finset Pattern := middleList 194 \ listedCycles
def unlistedSquare := pairAmount unlisted unlisted
def mixedOrder := pairAmount listedCycles unlisted

private lemma nonneg (S T : Finset Pattern) : 0 ≤ pairAmount S T :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _

/-- Both mixed orders and the entire unlisted square. The four-link
exchange and separated-row prices are not charged in this partition. -/
theorem exact_orders :
    bandPrice = pairAmount listedCycles listedCycles + 2 * mixedOrder + unlistedSquare := by
  unfold bandPrice band mixedOrder unlistedSquare
  rw [← retained_exact,Finset.sum_product]
  have split (g : Pattern → ℝ) :
      (∑ m ∈ middleList 194, g m) =
      (∑ m ∈ listedCycles, g m) + ∑ m ∈ unlisted, g m := by
    rw [add_comm]
    exact (Finset.sum_sdiff listed_band).symm
  rw [split]
  have hrow (m : Pattern) := split (actualCell m)
  simp_rw [hrow,Finset.sum_add_distrib]
  change pairAmount listedCycles listedCycles + pairAmount listedCycles unlisted +
    (pairAmount unlisted listedCycles + pairAmount unlisted unlisted) = _
  rw [pair_swap unlisted listedCycles]
  ring

theorem both_orders : mixedOrder ^ 2 ≤ pairAmount listedCycles listedCycles * unlistedSquare :=
  by
    unfold mixedOrder unlistedSquare
    apply sq_le_mul_of_forall_nonneg
    intro t
    have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
      (fun X Y ↦ kernelPart listedCycles X Y + t * kernelPart unlisted X Y)
      ((part_ct _).add (continuous_const.mul (part_ct _)))
      (fun X Y ↦ by rw [part_symm listedCycles X Y,part_symm unlisted X Y])
    rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (part_ct _) (part_ct _),
      pair_kernel,pair_kernel,pair_kernel] at h
    apply nonneg_of_mul_nonneg_right _
      (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
    linarith only [h]

theorem reserve {L : ℝ} (h : ∀ m ∈ listedCycles, row m ≤ L) :
    restPrice ≤ (L - 1) * listedDiagonal +
      2 * Real.sqrt (L * listedDiagonal * unlistedSquare) + unlistedSquare := by
  have hx := both_orders.trans
    (mul_le_mul_of_nonneg_right (price_rows h) (nonneg unlisted unlisted))
  have hh := (le_abs_self mixedOrder).trans
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hx))
  have he : listedDiagonal + restPrice = pairAmount listedCycles listedCycles +
      2 * mixedOrder + unlistedSquare := split_square.symm.trans exact_orders
  linarith only [price_rows h,hh,he]

private theorem explicit_reserve {L b : ℝ} (hl : 1 ≤ L)
    (h : ∀ m ∈ listedCycles, row m ≤ L) (hu : unlistedSquare ≤ 0.000060)
    (hb : 0 ≤ b) (hc : L * 0.000107749509 * 0.000060 ≤ b ^ 2) :
    restPrice ≤ (L - 1) * 0.000107749509 + 2*b + 0.000060 := by
  have hd : listedDiagonal ≤ 0.000107749509 := diagonal_bound
  have hl0 : 0 ≤ L := by linarith
  have hs : Real.sqrt (L * listedDiagonal * unlistedSquare) ≤ b :=
    (Real.sqrt_le_iff.mpr ⟨hb,
      (mul_le_mul (mul_le_mul_of_nonneg_left hd hl0) hu (nonneg _ _)
        (by positivity)).trans hc⟩)
  exact (reserve h).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hl))
    (mul_le_mul_of_nonneg_left hs (by norm_num))) hu)

/-- Numerical check at the original proposed correlation bound. -/
theorem two (hl : FrameBound 2) (hu : unlistedSquare ≤ 0.000060) :
    restPrice ≤ 0.000395169307 := by
  exact (explicit_reserve (b := 0.000113709899)
    (by norm_num : (1:ℝ) ≤ 2) (fun _ hm ↦ row_bound hl hm) hu
    (by norm_num) (by norm_num)).trans (by norm_num)

/-- The test of single rows suffices up to 4.25. -/
theorem four_and_quarter (hl : ∀ m ∈ listedCycles, row m ≤ 4.25)
    (hu : unlistedSquare ≤ 0.000060) : restPrice ≤ 0.000741704380 := by
  exact (explicit_reserve (b := 0.0001657592375)
    (by norm_num : (1:ℝ) ≤ 4.25) hl hu
    (by norm_num) (by norm_num)).trans (by norm_num)

theorem endpoint_of_rows (hl : ∀ m ∈ listedCycles, row m ≤ 4.25)
    (hu : unlistedSquare ≤ 0.000060) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_remainder ((four_and_quarter hl hu).trans (by norm_num))

end
end Aperanton.WilsonHaarContraction4D.ListedFrame
