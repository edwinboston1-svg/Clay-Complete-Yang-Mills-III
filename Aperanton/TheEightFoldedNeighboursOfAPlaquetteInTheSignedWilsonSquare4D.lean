/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTheParallelWindingRowsOfTheUnshiftedWilsonTransfer4D

/-!
# The eight perpendicular neighbours with one free edge

Bound the variance of the one-edge prediction under the exponential law
before transporting the complete four-walk charge to the polynomial law.
Each replaced price is identified by its original weight in the row.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.Folded
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SixtyOneSquaresNotFar4D
open Aperanton.ClassesOfPairsOfSquares4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D (mem_starSet_self)
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.VarianceOfASquareAtTheSecondWindow4D (su2_square_variance_le_sharp_second)
open Aperanton.SquaresThatShareALinkAtTheSecondWindow4D (wint_abs_centred_le
  su2_abs_cov_square_one_link_le_second)
open Aperanton.SharpCovarianceOfTwoSquares4D
open Aperanton.PairsOfTwoPlanes4D (tupOf_update_link)
open Aperanton.SomeLinksOfASquare4D (tupOf)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D (hol_eq_word4_tupOf)
open Aperanton.BondMoveDecimation4D (Plane3 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourSquaresOfALink4D (starSet_subset_image)
open private cInt sp_ct expSpatial compare_sp vacuum_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private exposed average_line line_ct from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private even4 from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private lo hi from Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private triple_debit from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WindingLinesAtTheSecondWindow4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "Face" => Plaquette3D Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)
local notation "M₁" => (fun (p : Face) (l : Fin 4) ↦
  condList SU2Group W₀ [plaqLinks3D p l] (sqChar p))

set_option maxHeartbeats 1600000 in
-- Integrate the original face at its actual site, including inverse readings.
private lemma prediction (q : Face) (l : Fin 4) {g : Ω → ℝ} (hg : Continuous g)
    (hfix : ∀ V x, g (Function.update V (plaqLinks3D q l) x) = g V) :
    0.52938 * Z₀ ≤ ∫ U, (sqChar q U - g U)^2 * expSpatial U ∂μ₃ := by
  let e := plaqLinks3D q l
  let f := fun U ↦ sqChar q U - g U
  have hf : Continuous f := (continuous_sqChar q).sub hg
  have hc : Continuous (fun U ↦ f U ^ 2) := hf.pow 2
  have hw := continuous_wilsonP (endpoint : ℝ)
  have hp : ∀ p x, 0 < W₀ p x := fun _ _ ↦ Real.exp_pos _
  have h := integral_condList SU2Group hw hp [e] hc
    (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h
  refine (average_line e).trans (?_ : _ ≤ ∫ U, f U ^ 2 * expSpatial U ∂μ₃)
  refine le_trans ?_ h.symm.le
  refine integral_mono (cInt _ ((line_ct e).mul sp_ct.2)) (cInt _
    ((continuous_condList SU2Group hw hp [e] hc).mul sp_ct.2)) fun V ↦ ?_
  apply mul_le_mul_of_nonneg_right _ (positive_exp V).le
  refine exposed e V hf (g V) (tupOf q V) l fun x ↦ ?_
  simp only [e,f,hfix,sqChar,hol_eq_word4_tupOf even4,tupOf_update_link even4]

set_option maxHeartbeats 1500000 in
-- Expand both means on the same law before subtracting the prediction error.
theorem one_variance (p : Face) (l : Fin 4) :
    Z₀ * (∫ X, M₁ p l X ^ 2 * expSpatial X ∂μ₃) -
      (∫ X, M₁ p l X * expSpatial X ∂μ₃) ^ 2 ≤ 0.42129 * Z₀ ^ 2 := by
  let f := sqChar p
  let g := M₁ p l
  have hf := continuous_sqChar p
  have hw := continuous_wilsonP (endpoint : ℝ)
  have hp : ∀ s x, 0 < W₀ s x := fun _ _ ↦ Real.exp_pos _
  have hg : Continuous g := continuous_condList SU2Group hw hp _ hf
  have hfix (V x) : g (Function.update V (plaqLinks3D p l) x) = g V :=
    condList_update_of_mem SU2Group W₀ _ _ (List.mem_singleton_self _) V x
  have hk := integral_condList SU2Group hw hp [plaqLinks3D p l] hf
    (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at hk
  have hm : (∫ X, f X * expSpatial X ∂μ₃) = ∫ X, g X * expSpatial X ∂μ₃ := hk
  have hc : (∫ X, f X * g X * expSpatial X ∂μ₃) = ∫ X, g X ^ 2 * expSpatial X ∂μ₃ := by
    simp only [sq]
    exact integral_condList SU2Group hw hp [plaqLinks3D p l] hf hg (by simpa using hfix)
  have ha : Integrable (fun X ↦ f X ^ 2 * expSpatial X) μ₃ :=
    cInt μ₃ ((hf.pow 2).mul sp_ct.2)
  have hb : Integrable (fun X ↦ g X ^ 2 * expSpatial X) μ₃ :=
    cInt μ₃ ((hg.pow 2).mul sp_ct.2)
  have hd : Integrable (fun X ↦ f X * g X * expSpatial X) μ₃ :=
    cInt μ₃ ((hf.mul hg).mul sp_ct.2)
  have hA : 0.52938 * Z₀ ≤ (∫ X, f X ^ 2 * expSpatial X ∂μ₃) -
      ∫ X, g X ^ 2 * expSpatial X ∂μ₃ := by
    refine (prediction p l hg hfix).trans_eq ?_
    calc
      _ = ∫ X, f X ^ 2 * expSpatial X - 2 * (f X * g X * expSpatial X) +
          g X ^ 2 * expSpatial X ∂μ₃ :=
        integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by unfold f; ring)
      _ = _ := by
        erw [integral_add (ha.sub (hd.const_mul 2)) hb,integral_sub ha (hd.const_mul 2),
          integral_const_mul,hc]
        ring
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  have hV : Z₀ * (∫ X, f X ^ 2 * expSpatial X ∂μ₃) -
      (∫ X, f X * expSpatial X ∂μ₃) ^ 2 ≤ (95067/100000) * Z₀ ^ 2 :=
    su2_square_variance_le_sharp_second even4 (fun _ ↦ by norm_num) lo hi p
  rw [hm] at hV
  change Z₀ * (∫ X, g X ^ 2 * expSpatial X ∂μ₃) -
      (∫ X, g X * expSpatial X ∂μ₃) ^ 2 ≤ _
  linarith only [hV,mul_le_mul_of_nonneg_left hA hz]

set_option maxHeartbeats 1400000 in
-- The free edge and the triple use their original conditional normalizers.
theorem crossing (p p' : Face) (h : oneFreeP p p') :
    |covW (endpoint : ℝ) (sqChar p) (sqChar p')| ≤
      (34145/100000) * (6491/10000) * Z₀ ^ 2 := by
  have hM := even4
  have hM3 : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hβ1 := lo
  have hβ2 := hi
  obtain ⟨j, i', h1, hfree⟩ := h
  have h2 : ∀ i : Fin 4, i ≠ j → ∀ q ∈ starSet (plaqLinks3D p' i'), ∀ k,
      plaqLinks3D q k ≠ plaqLinks3D p i := by
    intro i hi' q hq k
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (starSet_subset_image _ hq)
    exact hfree i hi' c (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1 k
  unfold covW sqChar expSpatial
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ (endpoint : ℝ) q) :=
    fun q ↦ continuous_wilsonP (endpoint : ℝ) q
  have hpos : ∀ q g, 0 < wilsonP χ (endpoint : ℝ) q g := fun _ _ ↦ Real.exp_pos _
  have hW : Continuous fun V : Link3D Λ → SU2Group ↦ spatW SU2Group W₀ V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D Λ → SU2Group, 0 < spatW SU2Group W₀ V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hXp : Continuous fun V : Link3D Λ → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX' : Continuous fun V : Link3D Λ → SU2Group ↦ χ (plaquetteHolonomy3D V p') :=
    hχc.comp (continuous_plaquetteHolonomy3D SU2Group p')
  have hHc := continuous_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
  have hHfree : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D Λ → SU2Group) (x : SU2Group),
      condList SU2Group W₀ [plaqLinks3D p' i']
          (fun V ↦ χ (plaquetteHolonomy3D V p')) (Function.update V (plaqLinks3D p i) x) =
        condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V := by
    intro i hi V x
    have hfar : FarFromSome p' [i'] (plaqLinks3D p i) :=
      ⟨fun k ↦ h2 i hi p' (mem_starSet_self p' i') k, fun i'' hi'' q hq k ↦ by
        rw [List.mem_singleton.mp hi''] at hq
        exact h2 i hi q (mem_outerSet.mp hq).2 k⟩
    exact condList_some_update_of_far hM3 hpos p' [i'] (χ) hfar V x
  have hpfree : ∀ e ∈ [plaqLinks3D p' i'], ∀ (V : Link3D Λ → SU2Group) (x : SU2Group),
      χ (plaquetteHolonomy3D (Function.update V e x) p) = χ (plaquetteHolonomy3D V p) := by
    intro e he V x
    rw [List.mem_singleton.mp he, plaquetteHolonomy3D_eq_plaqLinks3D,
      plaquetteHolonomy3D_eq_plaqLinks3D, Function.update_of_ne (h1 0),
      Function.update_of_ne (h1 1), Function.update_of_ne (h1 2),
      Function.update_of_ne (h1 3)]
  have ta := integral_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
    (Φ := fun V ↦ χ (plaquetteHolonomy3D V p)) hXp hpfree
  have tb := integral_condList SU2Group hw hpos [plaqLinks3D p' i'] hX'
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at tb
  have e1 : ∀ V : Link3D Λ → SU2Group,
      χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') * spatW SU2Group W₀ V =
        χ (plaquetteHolonomy3D V p') * χ (plaquetteHolonomy3D V p) *
          spatW SU2Group W₀ V :=
    fun V ↦ by ring
  have e2 : ∀ V : Link3D Λ → SU2Group,
      χ (plaquetteHolonomy3D V p) *
          condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          spatW SU2Group W₀ V =
        condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          χ (plaquetteHolonomy3D V p) * spatW SU2Group W₀ V := fun V ↦ by ring
  have hpeel := su2_abs_cov_square_one_link_le_second hM hM3 hβ1 hβ2 p j
    (F := fun _ ↦ 1)
    (H := fun V ↦ condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V)
    continuous_const hHc (fun _ _ _ _ ↦ rfl) hHfree
  simp only [mul_one, one_mul, sub_self, abs_zero, mul_zero, add_zero, e2] at hpeel
  have hG := wint_abs_centred_le hW hWp hHc (σ := 6491 / 10000) (v := 0.42129)
    (by norm_num) (by norm_num) (one_variance p' i')
  simp only [e1]
  rw [ta, tb]
  calc _ ≤ 34145 / 100000 * ∫ V, |(∫ V, spatW SU2Group W₀ V ∂μ₃) *
          condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V -
        ∫ V, condList SU2Group W₀ [plaqLinks3D p' i']
        (fun V ↦ χ (plaquetteHolonomy3D V p')) V *
          spatW SU2Group W₀ V ∂μ₃| * spatW SU2Group W₀ V
        ∂μ₃ := hpeel
    _ ≤ 34145 / 100000 * (6491 / 10000 *
        (∫ V, spatW SU2Group W₀ V ∂μ₃) ^ 2) :=
      mul_le_mul_of_nonneg_left hG (by norm_num)
    _ = 34145 / 100000 * (6491 / 10000) *
        (∫ V, spatW SU2Group W₀ V ∂μ₃) ^ 2 := by ring

def neighbours (p : Face) : Finset Face :=
  (cand2 p).filter (fun q ↦ wgt p q = 7704216546173702500)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 9500000 in
-- Evaluate original class weights at each of the three possible base planes.
private theorem base : ∀ pl : Plane3, (neighbours (0,pl)).card = 8 := by
  decide +kernel

theorem eight (p : Face) : (neighbours p).card = 8 := by
  let b : Face := (0,p.2)
  have hp : trP p.1 b = p := by simp [b,trP]
  have ht : neighbours (trP p.1 b) = (neighbours b).image (trP p.1) := by
    rw [neighbours,cand2_trP,Finset.filter_image]
    simp only [wgt_trP,neighbours]
  rw [hp] at ht
  rw [ht,Finset.card_image_of_injective _ (trP_injective _)]
  exact base _

theorem exclusive {p q : Face} (h : q ∈ neighbours p) :
    oneFreeP p q ∧ q ∉ triplePairs p := by
  have hw := (Finset.mem_filter.mp h).2
  have hn : ¬ noCommon p q ∧ oneFreeP p q := by
    unfold wgt at hw
    split at hw
    · contradiction
    split at hw
    · split at hw <;> contradiction
    next h =>
      split at hw
      · contradiction
      split at hw
      · exact ⟨h,by assumption⟩
      contradiction
  exact ⟨hn.2,fun hq ↦ hn.1 (Finset.mem_filter.mp hq).2.1⟩

open Aperanton.CovarianceOfTwoFarSquares4D (FarLink)
local notation "deduct" => ((7704216546173702500 : ℝ) / 10^20 -
  (34145/100000 * (6491/10000)) ^ 2)

section
variable {t u : ℝ}
  (hT : ∀ p q : Face, twoTriples p q →
    |covW (endpoint : ℝ) (sqChar p) (sqChar q)| ≤ t * Z₀ ^ 2)
  (hU : ∀ p q : Face, (∀ k, FarLink p (plaqLinks3D q k)) →
    |covW (endpoint : ℝ) (sqChar p) (sqChar q)| ≤ u * Z₀ ^ 2)

include hT in
private lemma debit (p q : Face) :
    covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 +
      (if q ∈ triplePairs p then (3144306863214422500 / 10 ^ 20 - t ^ 2) * Z₀ ^ 4 else 0) +
      (if q ∈ neighbours p then deduct * Z₀ ^ 4 else 0) ≤
        (wgt p q : ℝ) / 10 ^ 20 * Z₀ ^ 4 := by
  by_cases h : q ∈ neighbours p
  · obtain ⟨ha,hb⟩ := exclusive h
    rw [ite_eq_left h,ite_eq_right hb,(Finset.mem_filter.mp h).2]
    push_cast
    linarith only [sq_le_of_abs_le (crossing p q ha)]
  rw [ite_eq_right h,add_zero]
  exact triple_debit hT p q

set_option maxHeartbeats 2200000 in
-- Both replacements are summed against the same original row.
include hT hU in
theorem replaced_row (p : Face) :
    ∑ q : Face, covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 ≤
      (242164759162465897500 / 10 ^ 20 - 22 * (3144306863214422500 / 10 ^ 20 - t ^ 2)
        - 8 * deduct + 131 * u ^ 2) *
        Z₀ ^ 4 := by
  let v := fun q : Face ↦ covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2
  let z := (3144306863214422500 / 10 ^ 20 - t ^ 2) * Z₀ ^ 4
  have hc : (∑ q ∈ cand2 p, v q) + 22 * z + 8 * (deduct * Z₀ ^ 4) ≤
      242164759162465897500 / 10 ^ 20 * Z₀ ^ 4 := by
    have h := Finset.sum_le_sum (s := cand2 p) (fun q _ ↦ debit hT p q)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter] at h
    have ht : (cand2 p).filter (fun x ↦ x ∈ triplePairs p) = triplePairs p := by
      ext x
      simp [triplePairs]
    have hu : (cand2 p).filter (fun x ↦ x ∈ neighbours p) = neighbours p := by
      ext x
      simp [neighbours]
    rw [ht,hu,Finset.sum_const,triple_count,nsmul_eq_mul,
      Finset.sum_const,eight,nsmul_eq_mul,← Finset.sum_mul,
      ← Finset.sum_div, ← Nat.cast_sum, sum_wgt_side_four] at h
    push_cast at h
    exact h
  have hf : ∑ q ∈ Finset.univ \ cand2 p, v q ≤
      131 * u ^ 2 * Z₀ ^ 4 := by
    have hcard : (Finset.univ \ cand2 p).card = 131 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_plaquettes_side_four, card_cand2_side_four]
    calc
      _ ≤ ∑ _q ∈ Finset.univ \ cand2 p, u ^ 2 * Z₀ ^ 4 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hn : q ∉ secondSet p := fun h ↦ (Finset.mem_sdiff.mp hq).2 (secondSet_subset_cand2 p h)
        exact sq_le_of_abs_le (hU p q (farLink_of_not_mem_secondSet hn))
      _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul]; push_cast; ring
  rw [← Finset.sum_sdiff (Finset.subset_univ (cand2 p))]
  unfold z at hc
  unfold v at hc hf
  linarith only [hc,hf]

end

open Aperanton.WilsonHaarContraction4D.ParallelRows (parallel)
local notation "lineCost" => ((1.0376:ℝ)^2 + 4*0.264^2 + 11*0.067092^2)
local notation "faceCost" => ((242164759162465897500:ℝ) / 10^20 -
  22 * (3144306863214422500 / 10^20 - 0.11321505^2) - 8 * deduct + 131 * 0.03277777^2)

open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.ClassesOfPairsOfSquares4D (farFromSome_of_farSomeC)
open private sharp_range from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

private lemma face_total (p : Plaquette3D Λ) :
    ∑ q : Plaquette3D Λ, covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 ≤ faceCost * Z₀^4 := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hM : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  refine replaced_row (t := 0.11321505) (u := 0.03277777) ?_ ?_ p
  · intro p q h
    obtain ⟨hd,_,i,j,hk⟩ := h
    have hs := sharp_range p q (othersOf i) (othersOf j) (fun k _ l ↦ hd k l)
      (fun k h ↦ farFromSome_of_farSomeC (hk k ((mem_othersOf k j).mp h)))
      (c := 41245 / 100000) (r := 34145 / 100000) (by norm_num) (by norm_num)
      (su2_three_links_range_second he hM hl hu p i)
      (su2_three_links_range_second he hM hl hu q j)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro p q h
    have hs := sharp_range p q [0,1,2,3] [0,1,2,3] (fun i _ k ↦ ((h k).ne_link i).symm)
      (fun k _ ↦ farFromSome_of_farLink (h k) _)
      (c := 45345 / 100000) (r := 18185 / 100000) (by norm_num) (by norm_num)
      (su2_four_links_range_second he hM hl hu p)
      (su2_four_links_range_second he hM hl hu q)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

private theorem exponential :
    charge μ₃ expSpatial walkFam ≤ (192 * faceCost + 48 * lineCost) * Z₀^4 := by
  change (∑ i : WalkIdx, ∑ j : WalkIdx,
    covW (endpoint : ℝ) (walkFam i) (walkFam j) ^ 2) ≤ _
  have hsq : ∀ p : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
      ∑ j : WalkIdx, covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam j) ^ 2 ≤
        faceCost * (∫ V, expSpatial V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro p
    rw [Fintype.sum_sum_type]
    have h0 : ∑ ℓ' : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
        covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ' _ ↦ by
        have e : covW (endpoint : ℝ) (walkFam (Sum.inl p)) (walkFam (Sum.inr ℓ')) = 0 := by
          rw [covW_comm]
          exact covW_line_square (endpoint : ℝ) ℓ' p
        rw [e]
        norm_num
    rw [h0, add_zero]
    exact face_total p
  have hln : ∀ ℓ : Fin 3 × ZMod (2 * 2) × ZMod (2 * 2),
      ∑ j : WalkIdx, covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam j) ^ 2 ≤
        lineCost * (∫ V, expSpatial V
          ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))) ^ 4 := by
    intro ℓ
    rw [Fintype.sum_sum_type]
    have h0 : ∑ p' : Plaquette3D (fun _ : Fin 3 ↦ 2 * 2),
        covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p' _ ↦ by
        have e : covW (endpoint : ℝ) (walkFam (Sum.inr ℓ)) (walkFam (Sum.inl p')) = 0 :=
          covW_line_square (endpoint : ℝ) ℓ p'
        rw [e]
        norm_num
    rw [h0, zero_add]
    exact parallel ℓ
  rw [Fintype.sum_sum_type]
  refine (add_le_add (Finset.sum_le_sum fun p _ ↦ hsq p)
    (Finset.sum_le_sum fun ℓ _ ↦ hln ℓ)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    card_plaquettes_side_four, card_lines_side_four]
  simp only [nsmul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
-- Both comparisons are on nonnegative integrals, for the complete charge and its normalizer.
theorem polynomial :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.00411023 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  let k := 192 * faceCost + 48 * lineCost
  have hx : 0.23527 ^ 8 * 1.0000002 ^ 8 * k ≤ 0.00411023 := by norm_num [k]
  have hd := charge_le μ₃ sp_ct.1 sp_ct.2 (fun V ↦ (compare_sp V).1.le)
    (fun V ↦ (compare_sp V).2.1) continuous_walkFam
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hq0 : 0 ≤ Z₀ := integral_nonneg fun U ↦ (positive_exp U).le
  have hc : charge μ₃ expSpatial walkFam ≤ k * Z₀^4 := exponential
  have h₃ : 0 ≤ fundamental := by linarith [fundamental_window.1]
  have hs : 0 ≤ charge μ₃ spatial walkFam :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ k := by norm_num [k]
  calc
    _ ≤ 0.23527 ^ 8 * charge μ₃ spatial walkFam :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ fundamental_window.2 _) hs
    _ ≤ 0.23527 ^ 8 * (1.0000002 ^ 4 * (k * (1.0000002 * ∫ V, spatial V ∂μ₃) ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hd.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 4) hp
    _ = (0.23527 ^ 8 * 1.0000002 ^ 8 * k) * (∫ V, spatial V ∂μ₃) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

theorem four_walks : selected ≤ 0.00411023 := by
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos vacuum_pos 2)
    (pow_pos (show 0 < sliceTotal from common_probability.1) 4))
  rw [selected_price,walkBlock,sliceTotal,
    div_mul_cancel₀ _ (pow_ne_zero 2 common_probability.1.ne')]
  refine (mul_le_mul_of_nonneg_left polynomial (sq_nonneg vacuum)).trans ?_
  exact le_of_eq (by ring)

open Aperanton.WilsonHaarContraction4D.OffWalk (otherSquare)
open Aperanton.WilsonHaarContraction4D.PrivateBond (improved_exchange)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (restCharge split_price)
open Aperanton.WilsonHaarContraction4D.AllSlabs (surplus pay_diagonal surplus_nn)
open Aperanton.WilsonHaarContraction4D.TwoReturns (tailAmount directed_price)
open Aperanton.RaisedWilsonPairs4D (taylorTotal taylorTotal_error)
open private full_sq full_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxHeartbeats 1800000 in
-- Rebalance both orders against the single improved four-walk square.
theorem signed_square :
    0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598 ≤
      1.598 * (vacuum ^ 2 * sliceTotal ^ 4) * (otherSquare - 0.00147086) := by
  have h := joint_exact 0.598
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  unfold unpaid at h
  rw [← selected_price] at h
  unfold surplus
  linarith only [h,hn,signed_full_credit,mul_le_mul_of_nonneg_left four_walks hn]

private lemma exchange :
    0.06605317 * (otherSquare - 0.00147086) ≤
      0.0767 * (tailAmount - 0.000604327) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hv := Real.sq_sqrt (show 0 ≤ restCharge + 0.000440711458 by linarith)
  have hu := outside_high_paid
  rw [split_square,split_rest] at hu
  linarith only [PlanarDifference.remaining, hv, hu, diagonal_bound, improved_exchange,
    split_price, sq_nonneg (Real.sqrt (restCharge + 0.000440711458) - 0.03835),
    pay_diagonal,TwoReturns.split,directed_price]

set_option maxHeartbeats 1800000 in
-- The old four-walk allowance is replaced in full. Each deleted cell is accounted once.
theorem signed_return :
    0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (tailAmount - 0.000604327) := by
  refine (mul_le_mul_of_nonneg_left signed_square
    (by norm_num : (0 : ℝ) ≤ 0.06605317)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left exchange
    (by positivity : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4)]

theorem endpoint_of_paid_tail (h : tailAmount ≤ 0.000604327) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hq := signed_return.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
  have hs := mul_nonneg (sq_nonneg vacuum) (loss_nonneg 0.598)
  have hr : (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) *
      sliceTotal ^ 2 ≤ 0 := by
    linarith only [hq,hs,surplus_nn,sq_nonneg (secondForm * sliceTotal / firstForm - firstForm)]
  have ha := sub_nonpos.mp (nonpos_of_mul_nonpos_left hr
    (pow_pos (show 0 < sliceTotal from common_probability.1) 2))
  have hh := (taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

end
end Aperanton.WilsonHaarContraction4D.Folded
