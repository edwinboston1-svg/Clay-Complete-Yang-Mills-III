import Aperanton.ThePriceOfDiagonalDominationWithTheWilsonParityZeros4D

/-!
# Separated free bonds in the ordered six-step Wilson square

Use the same positive spatial density for both conditional replacements.
The exterior covariance stays in the integral. The free lists need not
exhaust either walk. The assigned cells form a subset of the surviving
ordered mask, so overlaps between different descriptions cost nothing.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SeparatedPanel
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.WilsonHaarContraction4D.DiagonalTests
open Aperanton.WilsonHaarContraction4D.OffWalk
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.ClosedWalksOnTheTorus4D (coord coord_lt)
open Aperanton.WalksByMovesOnTheTorus4D (lcode)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (su2_integral_condList_walk_sq_le_of_square_mean)
open Aperanton.LevelAtMostHalfTheTilt4D (integral_square_le_second)
open private plane_ct plane_pos cInt sp_ct compare_sp expSpatial fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private read_ct sixAt six_valid valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private lo hi line_square link_transfer positive_variance from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private left_mem from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D

noncomputable section

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "J" => descChoice 11
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W" => wilsonP χ (endpoint : ℝ)

open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2 (spinLevel_one_nonneg tiltPoly)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (level_le_at)
open Aperanton.LevelAtMostHalfTheTilt4D (spinLevel_one_le_half_mul)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)

set_option maxHeartbeats 2000000 in
-- Two finite tilt-polynomial certificates at different endpoints.
/-- A three-interval bound for the eighth power. Estimate seven powers
on the two upper intervals. At small tilt keep one power linear. -/
theorem tilt_line (κ : ℝ) (h0 : 0 ≤ κ) (hk : κ ≤ 4 * endpoint) :
    spinLevel 1 κ ^ 8 ≤ 0 + 0.027 * (κ * spinLevel 1 κ) := by
  have hn := spinLevel_one_nonneg h0
  rw [zero_add,show 8 = 7 + 1 by rfl,pow_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  rcases le_total κ 1.67 with a|a
  · have hb : |spinLevel 1 κ| ≤ 0.61 :=
      level_le_at 1 (K := 14) h0 a (by norm_num) (by norm_num) (by
        norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,Nat.factorial])
    rw [show 7 = 6 + 1 by rfl,pow_succ]
    refine (mul_le_mul (pow_le_pow_left₀ hn (le_of_abs_le hb) 6)
      (spinLevel_one_le_half_mul h0) hn (by norm_num)).trans ?_
    linarith only [h0]
  rcases le_total κ 1.87 with b|b
  · have hb : |spinLevel 1 κ| ≤ 0.642 :=
      level_le_at 1 (K := 14) h0 b (by norm_num) (by norm_num) (by
        norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,Nat.factorial])
    exact (pow_le_pow_left₀ hn (le_of_abs_le hb) 7).trans (by linarith only [a])
  have ht := (level_four_second_le h0 (hk.trans (by norm_num [endpoint]))).1
  exact (pow_le_pow_left₀ hn (le_of_abs_le ht) 7).trans (by linarith only [b])

set_option maxHeartbeats 1600000 in
-- Use both normalization comparisons for the winding energy.
private lemma transfer_bound {v : ℝ} (hv : 0 ≤ v) {b d : Ω → ℝ}
    (hb : Continuous b) (hd : Continuous d)
    (h : ∀ V, |b V| ≤ 2 ∧ |d V - b V| ≤ 0.000002208)
    (he : (∫ V, b V ^ 2 * expSpatial V ∂μ₃) ≤
      v * (∫ V, expSpatial V ∂μ₃)) :
    sliceVariance d ≤ 1.0000002 ^ 2 * v + 0.000009 := by
  have hs : (∫ X, expSpatial X ∂μ₃) ≤ 1.0000002 * (∫ X, spatial X ∂μ₃) := by
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) ((cInt _ sp_ct.1).const_mul _) fun X ↦ (compare_sp X).2.2
  have hl : (∫ V, d V ^ 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, b V ^ 2 * expSpatial V ∂μ₃) +
        0.000009 * (∫ V, spatial V ∂μ₃) := by
    have hL : Continuous (fun V ↦ b V ^ 2 * expSpatial V) := (hb.pow 2).mul sp_ct.2
    have hi := (cInt μ₃ hL).const_mul (1.0000002 : ℝ)
    have hj := (cInt μ₃ sp_ct.1).const_mul (0.000009 : ℝ)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
    refine integral_mono (cInt _ (show Continuous (fun V ↦ d V ^ 2 * spatial V)
      from (hd.pow 2).mul sp_ct.1)) (hi.add hj) fun V ↦ ?_
    have hh := mul_le_mul_of_nonneg_right (line_square (h V).1 (h V).2) (compare_sp V).1.le
    have hh' := mul_le_mul_of_nonneg_left (compare_sp V).2.1 (sq_nonneg (b V))
    linarith only [hh,hh']
  unfold sliceVariance
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  have hdv : (∫ V, density V * d V ^ 2 ∂μ₃) =
      (∫ V, d V ^ 2 * spatial V ∂μ₃) / sliceTotal := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      simp only [density,sliceTotal]; ring)
  rw [hdv,div_le_iff₀ (show 0 < sliceTotal from common_probability.1)]
  unfold sliceTotal
  linarith only [hl,he,mul_le_mul_of_nonneg_left hs hv]

def rowMean (d : Desc) := condList SU2Group endpointPlane (freeD d).toList (readWalk d)

private lemma row_ct (d : Desc) : Continuous (rowMean d) :=
  continuous_condList SU2Group plane_ct plane_pos _ (read_ct d)

open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
set_option maxHeartbeats 1500000 in
-- Carry both normalizers along the ordered-walk integral.
/-- No straight-line hypothesis. The list may integrate further links,
provided it contains the four free ones and has no repeated bond. -/
theorem walk_energy (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (ht : T.card = 4) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) (l : List E) (hl : l.Nodup)
    (hiL : ∀ e ∈ T, e ∈ l) :
    sliceVariance (condList SU2Group endpointPlane l (fun U ↦ χ (walkVal g U))) ≤ 0.06711 := by
  have hc : Continuous (fun U ↦ χ (walkVal g U)) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  refine le_trans (b := 1.0000002 ^ 2 * (0.067092 : ℝ) + 0.000009) ?_ (by norm_num)
  apply transfer_bound (by norm_num : (0 : ℝ) ≤ 0.067092)
    (continuous_condList SU2Group
      (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
      (fun _ _ ↦ Real.exp_pos _) l hc)
    (continuous_condList SU2Group plane_ct plane_pos l hc)
    (link_transfer l hl hc (fun U ↦ by
      simpa using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g U)))
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ ⟨2,rfl⟩
  have hp : 1 ≤ T.card := by omega
  have htμ := su2_integral_condList_walk_sq_le_of_square_mean (M := Λ) hM
    (show (0 : ℝ) ≤ endpoint by norm_num [endpoint]) hsep
    (Finset.card_pos.mp hp) (g := g) hg hmem l hiL
    (a := 0) (b := 0.027) (π := 6353/10000)
    (by positivity) (by norm_num) (by rw [ht]; exact tilt_line)
    (fun p ↦ integral_square_le_second hM (fun _ ↦ by norm_num) lo hi p)
  refine htμ.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun V ↦ (positive_exp V).le)))
  norm_num [endpoint]

theorem row_energy {d : Desc} (hd : d ∈ sixAt 4) :
    sliceVariance (rowMean d) ≤ 0.06711 := by
  obtain ⟨hg,_,_,hf⟩ := six_valid 4 d hd
  exact walk_energy _ (nodup_links_walkD hg) _ ((card_freeD hg).trans hf)
    (mutuallyFree_freeD hg) (fun _ he ↦ freeD_subset he) _
    (Finset.nodup_toList _) (fun _ he ↦ Finset.mem_toList.mpr he)

def held (l : List E) (f : Ω → ℝ) : Prop :=
  ∀ e ∈ l, ∀ (V : Ω) (x : SU2Group), f (Function.update V e x) = f V

private lemma replace_mean (l : List E) {g f : Ω → ℝ} (hc : Continuous g) (hf : Continuous f)
    (hu : held l f) :
    (∫ X, source f X * g X ∂μ₃) =
      ∫ X, source f X * condList SU2Group endpointPlane l g X ∂μ₃ := by
  let b := condList SU2Group endpointPlane l g
  have eq : (∫ X, source f X * g X ∂μ₃) = ∫ X, source f X * b X ∂μ₃ := by
    let c := ∫ X, density X * f X ∂μ₃
    let F : Ω → ℝ := fun X ↦ f X - c
    have ha : Continuous F := hf.sub continuous_const
    have hi : (∫ X, g X * F X * spatial X ∂μ₃) =
        ∫ X, b X * F X * spatial X ∂μ₃ :=
      integral_condList SU2Group plane_ct plane_pos l hc ha
        (fun e he V x ↦ by simp only [F,hu e he])
    have he (u : Ω → ℝ) : (∫ X, source f X * u X ∂μ₃) =
        (∫ X, u X * F X * spatial X ∂μ₃) / sliceTotal := by
      rw [← integral_div]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun X ↦ by
        simp only [source,density,F,c,sliceTotal]
        ring
    rw [he,he,hi]
  exact eq

private lemma swap {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ X, source f X * g X ∂μ₃) = ∫ X, source g X * f X ∂μ₃ := by
  rw [← fluctuation_pair hf hg, ← fluctuation_pair hg hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private def blockMean (d : Desc) (A : Finset E) :=
  condList SU2Group endpointPlane A.toList (readWalk d)

private lemma block_ct (d : Desc) (A : Finset E) : Continuous (blockMean d A) :=
  continuous_condList SU2Group plane_ct plane_pos _ (read_ct d)

private def fits (d e : Desc) (A B : Finset E) : Prop :=
  Apart A.toList B.toList ∧
  (∀ a ∈ A, a ∉ (walkD e).map Prod.fst) ∧
  (∀ a ∈ B, a ∉ (walkD d).map Prod.fst)

def separated (d e : Desc) : Prop := fits d e (freeD d) (freeD e)

open Aperanton.SquareOfTheSlice4D (listInt listInt_mul_of_free listInt_pos)
open Aperanton.RunsOfAWalk4D (condList_append_of_apart)

private lemma extract {l : List E} {f : Ω → ℝ} (h : held l f) (g : Ω → ℝ) (U : Ω) :
    condList SU2Group endpointPlane l (fun V ↦ f V * g V) U =
      f U * condList SU2Group endpointPlane l g U := by
  unfold condList
  change listInt SU2Group l (fun V ↦ f V * g V * spatial V) U / listInt SU2Group l spatial U =
    f U * (listInt SU2Group l (fun V ↦ g V * spatial V) U / listInt SU2Group l spatial U)
  simp_rw [mul_assoc (f _)]
  rw [listInt_mul_of_free SU2Group l (c := f) h (fun V ↦ g V * spatial V),mul_div_assoc]

private lemma held_constant {l : List E} {f : Ω → ℝ} (h : held l f) (U : Ω) :
    condList SU2Group endpointPlane l f U = f U := by
  have hp := listInt_pos SU2Group l sp_ct.1 (fun X ↦ (compare_sp X).1) U
  change listInt SU2Group l (fun V ↦ f V * spatial V) U / listInt SU2Group l spatial U = f U
  rw [listInt_mul_of_free SU2Group l (c := f) h spatial,mul_div_cancel_right₀ _ hp.ne']

private lemma held_on {d e : Desc} {A B : Finset E} (h : fits d e A B) :
    held B.toList (readWalk d) ∧ held A.toList (blockMean e B) := by
  constructor
  · intro a ha V x
    unfold readWalk
    rw [walkVal_update_of_not_mem (h.2.2 a (Finset.mem_toList.mp ha)) V x]
  intro a ha V x
  exact condList_update_of_apart plane_pos h.1.symm (readWalk e) ha (fun U y ↦ by
    unfold readWalk
    rw [walkVal_update_of_not_mem (h.2.1 a (Finset.mem_toList.mp ha)) U y]) V x

/-- Conditional product and both marginals for every exterior. All three
use the same joint list and the degree-twelve factor on each face. -/
private lemma conditional_on {d e : Desc} {A B : Finset E} (h : fits d e A B) (V : Ω) :
    let C := fun g ↦ condList SU2Group endpointPlane
      (A.toList ++ B.toList) g V
    C (readWalk d) = blockMean d A V ∧ C (readWalk e) = blockMean e B V ∧
    C (fun U ↦ readWalk d U * readWalk e U) - C (readWalk d) * C (readWalk e) = 0 := by
  obtain ⟨ha,hb⟩ := held_on h
  let L := A.toList
  let R := B.toList
  let C := fun g ↦ condList SU2Group endpointPlane (L ++ R) g V
  have hl : C (readWalk d) = blockMean d A V := by
    unfold C
    rw [condList_append_of_apart plane_ct plane_pos h.1.symm]
    simp_rw [held_constant ha]
    rfl
  have hr : C (readWalk e) = blockMean e B V := by
    unfold C
    rw [condList_append_of_apart plane_ct plane_pos h.1.symm]
    exact held_constant hb V
  refine ⟨hl,hr,sub_eq_zero.mpr ?_⟩
  change C (fun U ↦ readWalk d U * readWalk e U) = C (readWalk d) * C (readWalk e)
  rw [hl,hr]
  unfold C
  rw [condList_append_of_apart plane_ct plane_pos h.1.symm]
  simp_rw [extract ha]
  have swapMul : (fun U ↦ readWalk d U * blockMean e B U) =
      fun U ↦ blockMean e B U * readWalk d U := funext fun _ ↦ mul_comm _ _
  change condList SU2Group endpointPlane L (fun U ↦ readWalk d U * blockMean e B U) V = _
  rw [swapMul,extract hb,mul_comm]
  rfl

private lemma twice_on {d e : Desc} {A B : Finset E} (h : fits d e A B) :
    (∫ X, source (readWalk d) X * readWalk e X ∂μ₃) =
      ∫ X, source (blockMean d A) X * blockMean e B X ∂μ₃ := by
  obtain ⟨hx,hy⟩ := held_on h
  rw [replace_mean _ (read_ct e) (read_ct d) hx]
  change (∫ X, source (readWalk d) X * blockMean e B X ∂μ₃) = _
  rw [swap (read_ct d) (block_ct e B),replace_mean _ (read_ct d) (block_ct e B) hy]
  exact swap (block_ct e B) (block_ct d A)

/-- Conditional product and both marginals for every exterior. All three
use the same joint list and the degree-twelve factor on each face. -/
theorem conditional_product {d e : Desc} (h : separated d e) (V : Ω) :
    let C := fun g ↦ condList SU2Group endpointPlane
      ((freeD d).toList ++ (freeD e).toList) g V
    C (readWalk d) = rowMean d V ∧ C (readWalk e) = rowMean e V ∧
    C (fun U ↦ readWalk d U * readWalk e U) - C (readWalk d) * C (readWalk e) = 0 := by
  exact conditional_on (A := freeD d) (B := freeD e) (d := d) (e := e) h V

theorem twice {d e : Desc} (h : separated d e) :
    (∫ X, source (readWalk d) X * readWalk e X ∂μ₃) =
      ∫ X, source (rowMean d) X * rowMean e X ∂μ₃ := by
  exact twice_on (A := freeD d) (B := freeD e) (d := d) (e := e) h

theorem two_walk_price {d e : Desc} (hd : d ∈ sixAt 4) (he : e ∈ sixAt 4)
    (h : separated d e) :
    actualCell (J d) (J e) ≤ (0.23527 : ℝ) ^ 12 * 0.06711 ^ 2 := by
  obtain ⟨gd,sd,ld,_⟩ := six_valid 4 d hd
  obtain ⟨ge,se,le,_⟩ := six_valid 4 e he
  rw [walk_cell gd ge sd se,ld,le,twice h,← pow_add]
  have hp := pow_le_pow_left₀ (show 0 ≤ fundamental by linarith only [fundamental_window.1])
    fundamental_window.2 12
  refine mul_le_mul hp ((signed_spatial_cauchy (row_ct d) (row_ct e)).trans ?_)
    (sq_nonneg _) (by norm_num)
  rw [sq]
  exact mul_le_mul (row_energy hd) (row_energy he) (positive_variance (row_ct e)) (by norm_num)

/-- The source code of an edge is three times its site, plus its axis.
Count only the positive link that wraps at coordinate three. -/
private def crossing (i : Fin 3) (c : ℕ) : ℕ :=
  if c % 3 = i.val ∧ c / (3 * 4^i.val) % 4 = 3 then 1 else 0

private lemma crossing_link (i : Fin 3) (e : E) :
    crossing i (lcode e) = if e.2 = i ∧ (e.1 i).val = 3 then 1 else 0 := by
  have h0 := coord_lt e.1 0
  have h1 := coord_lt e.1 1
  have h2 := coord_lt e.1 2
  have ha := e.2.isLt
  unfold crossing
  change _ = if e.2 = i ∧ coord e.1 i = 3 then 1 else 0
  have haxis : lcode e % 3 = e.2.val := by unfold lcode; omega
  have hpos : lcode e / (3 * 4^i.val) % 4 = coord e.1 i := by
    fin_cases i
    · change lcode e / 3 % 4 = coord e.1 0
      unfold lcode
      omega
    · change lcode e / 12 % 4 = coord e.1 1
      unfold lcode
      omega
    · change lcode e / 48 % 4 = coord e.1 2
      unfold lcode
      omega
  rw [haxis,hpos]
  split_ifs <;> first | rfl | omega

def flag (i : Fin 3) (d : Desc) : Bool :=
  (((codesD d).map (crossing i)).sum % 2 == 1)

theorem flag_iff {d : Desc} (hd : goodD d = true) (i : Fin 3) :
    flag i d = true ↔ Odd (cutCount i (J d)) := by
  let L := (walkD d).map Prod.fst
  have he (e : E) : (if e.2 = i ∧ (e.1 i).val = 3 then (J d e : ℕ) else 0) =
      if e ∈ L.toFinset then crossing i (lcode e) else 0 := by
    simp only [List.mem_toFinset,crossing_link]
    by_cases h : e ∈ L
    · have hu := walkChoice_val_of_mem (N := 11) (show e ∈ (walkD d).map Prod.fst from h)
      rw [ite_eq_left h,show (J d e : ℕ) = 1 from hu]
    have hu := walkChoice_val_of_not_mem (N := 11)
      (show e ∉ (walkD d).map Prod.fst from h)
    rw [ite_eq_right h,show (J d e : ℕ) = 0 from hu, ite_self]
  have eq : cutCount i (J d) = ((codesD d).map (crossing i)).sum := by
    unfold cutCount
    simp only [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [List.sum_toFinset _ (show L.Nodup from nodup_links_walkD hd),← map_lcode_walkD hd]
    simp only [L,List.map_map,Function.comp_def]
  rw [eq,Nat.odd_iff]
  exact beq_iff_eq

set_option maxHeartbeats 8000000 in
-- Check the winding for every actual descriptor, including wraps.
private theorem all_flags :
    (sixAt 4).all (fun d ↦ flag 0 d || flag 1 d || flag 2 d) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Count the three translated cut families by kernel evaluation.
private theorem flag_count (i : Fin 3) : ((sixAt 4).filter (flag i)).length = 384 := by
  fin_cases i <;> decide +kernel

def charged (i : Fin 3) := panel.filter fun m ↦ Odd (cutCount i m)

private lemma covered {m : Pattern} (hm : m ∈ panel) : ∃ i, m ∈ charged i := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have ha := List.all_eq_true.mp all_flags d hd
  have hg := (six_valid 4 d hd).1
  simp only [Bool.or_eq_true,flag_iff hg] at ha
  rcases ha with (a|a)|a
  · exact ⟨0,Finset.mem_filter.mpr ⟨hm,a⟩⟩
  · exact ⟨1,Finset.mem_filter.mpr ⟨hm,a⟩⟩
  · exact ⟨2,Finset.mem_filter.mpr ⟨hm,a⟩⟩

theorem charged_size (i : Fin 3) : (charged i).card ≤ 384 := by
  have hs : charged i ⊆ keys ((sixAt 4).filter (flag i)) := by
    intro m hm
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,
      List.mem_filter.mpr ⟨hd,(flag_iff (six_valid 4 d hd).1 i).mpr hb⟩,rfl⟩)
  refine (Finset.card_le_card hs).trans ?_
  unfold keys
  exact (List.toFinset_card_le _).trans (by rw [List.length_map,flag_count])

open scoped Classical in
def doubleRows := surviving.filter fun p ↦
  ∃ d ∈ sixAt 4, ∃ e ∈ sixAt 4, p = (J d,J e) ∧ separated d e

theorem double_swap {p : Pattern × Pattern} (h : p ∈ doubleRows) : p.swap ∈ doubleRows := by
  classical
  obtain ⟨hp,d,hd,e,he,rfl,hde⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨swap_surviving _ hp,e,he,d,hd,rfl,hde.1.symm,hde.2.2,hde.2.1⟩

private lemma membership {m n : Pattern} (h : (m, n) ∈ doubleRows) :
    m ∈ panel ∧ n ∈ panel ∧ m ≠ n ∧ compatible (m, n) := by
  classical
  obtain ⟨hp,d,hd,e,he,hu,_⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
  have h₁ : J d ∈ panel := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)
  have h₂ : J e ∈ panel := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact ⟨h₁,h₂,fun hh ↦ ((left_mem _ _).mp hl).1.1.2 ⟨(panel_member h₁).1,hh⟩,hc⟩

private lemma span {m : Pattern} (hm : m ∈ panel) :
    (doubleRows.filter (fun p ↦ p.1 = m)).card ≤ 383 := by
  obtain ⟨i,hi⟩ := covered hm
  have hsub : doubleRows.filter (fun p ↦ p.1 = m) ⊆ {m} ×ˢ ((charged i).erase m) := by
    rintro ⟨a,n⟩ hab
    obtain ⟨hha,he⟩ := Finset.mem_filter.mp hab
    change a = m at he
    subst a
    obtain ⟨_,hn,hne,hc⟩ := membership hha
    have hx : Odd (cutCount i m) := (Finset.mem_filter.mp hi).2
    have hu : Even (cutCount i m + cutCount i n) := hc.2.2 i
    have hv : Odd (cutCount i n) := by
      rw [Nat.odd_iff] at hx ⊢
      rw [Nat.even_iff] at hu
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_filter.mpr ⟨hn,hv⟩⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product,Finset.card_singleton,one_mul,Finset.card_erase_of_mem hi]
  have := charged_size i
  omega

theorem double_bound :
    ∑ p ∈ doubleRows, actualCell p.1 p.2 ≤ 0.000057151070 := by
  classical
  let u := (0.23527 : ℝ) ^ 12 * 0.06711 ^ 2
  have sub (p : Pattern × Pattern) (hp : p ∈ doubleRows) : p.1 ∈ panel :=
    (membership (m := p.1) (n := p.2) hp).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) sub]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (383 : ℝ)*u) fun m hm ↦ ?_) ?_
  · let S := doubleRows.filter fun p ↦ p.1 = m
    have hb : (S.card : ℝ) ≤ 383 := by exact_mod_cast span hm
    calc
      _ ≤ ∑ _p ∈ S, u := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨_,d,hd,e,he,rfl,hde⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact two_walk_price hd he hde
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hb (by unfold u; positivity)
  · rw [Finset.sum_const,nsmul_eq_mul,panel_size]
    norm_num [u]

def rest := surviving \ doubleRows

def restCharge := ∑ p ∈ rest, actualCell p.1 p.2

theorem split_rows :
    restCharge + (∑ p ∈ doubleRows, actualCell p.1 p.2) = remaining := by
  rw [surviving_exact]
  classical
  exact Finset.sum_sdiff (Finset.filter_subset _ _)

theorem split_price : remaining ≤ restCharge + 0.000057151070 := by
  rw [← split_rows]
  exact add_le_add le_rfl double_bound

set_option maxHeartbeats 1600000 in
-- The payment on the disjoint subfamily leaves the full denominator in place.
theorem signed_after_two_means :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (restCharge - 0.000229365971) := by
  refine joint_after_exchange.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [split_price]

theorem endpoint_of_rest (h : restCharge ≤ 0.000229365971) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_remaining (by linarith only [h,split_price])

end
end Aperanton.WilsonHaarContraction4D.SeparatedPanel
