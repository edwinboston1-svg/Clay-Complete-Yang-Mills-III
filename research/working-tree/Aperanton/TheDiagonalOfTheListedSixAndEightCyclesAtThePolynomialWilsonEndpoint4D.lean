import Aperanton.OverlapsOfAllSixReflectedSlabsInThePolynomialWilsonTransfer4D
import Aperanton.SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D
import Aperanton.SliceRulesOfTheWalksAndOfTheSquaresOfSU2OnTheWindowOfTheSecondRung4D
import Aperanton.MeanOverSeparatedRunsOfAWalkOfTheSliceIsAProductOfLevelsTimesAMember4D
import Aperanton.ThreeNewEdgesAndOneSeparatedReturnOnWilsonDetours4D

/-!
# Diagonal cells of the listed six- and eight-link cycles

The input lists carry positions, axes, orientations and mutually free
links. The assignment is the set of positive links read by the walk.
Use one diagonal cell for each distinct assignment. Any additional
presentations can increase the upper estimate only. Keep all other
ordered cells under the original polynomial spatial density.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.LengthsSixAndEightPaid4D (descsK spec_of_mem_descsK length_descsK
  spec_of_mem_filter)
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites
  sum_toFinset_le_length_mul)
open Aperanton.ChoiceWithASectorOfRankOne4D (prod_eq_pow_length_of_nodup
  walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.SliceRulesAtTheSecondWindow4D (su2_integral_walk_sq_le_second)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.AllSlabs (endpoint_of_six_splits)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private oneSpin scalar_eigen feature_price cell_price cInt sp_ct expSpatial
  compare_sp fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11

def readWalk (d : Desc) (X : Ω) := charPlaq SU2Group su2FundRep (walkVal (walkD d) X)

private lemma read_ct (d : Desc) : Continuous (readWalk d) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal _)

private lemma dim_prod {d : Desc} (h : goodD d = true) (f : Fin 13 → ℝ) (hf : f 0 = 1) :
    (∏ e, f (J d e)) = f 1 ^ (walkD d).length := by
  have a := prod_eq_pow_length_of_nodup (nodup_links_walkD h)
    (fun e ↦ f (J d e)) (f 1)
    (fun e he ↦ congrArg f (Fin.ext (walkChoice_val_of_mem (N := 11) he)))
    (fun e he ↦ (congrArg f (Fin.ext (walkChoice_val_of_not_mem (N := 11) he))).trans hf)
  rwa [List.length_map] at a

theorem walk_degree {d : Desc} (h : goodD d = true) :
    labelDegree (J d) = d.mvs.length := by
  let L := (walkD d).map Prod.fst
  have he (e : Link3D Λ) : (J d e : ℕ) = if e ∈ L.toFinset then 1 else 0 := by
    rw [List.mem_toFinset]
    split
    · exact walkChoice_val_of_mem (N := 11) (g := walkD d) (by assumption)
    · exact walkChoice_val_of_not_mem (N := 11) (g := walkD d) (by assumption)
  have hl : L.Nodup := nodup_links_walkD h
  unfold labelDegree
  simp only [he, ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,List.toFinset_card_of_nodup hl,smul_eq_mul,mul_one]
  exact (List.length_map).trans (length_walkD d)

theorem walk_weight {d : Desc} (h : goodD d = true) :
    assignmentWeight (J d) = fundamental ^ d.mvs.length := by
  rw [assignmentWeight,dim_prod h eigen scalar_eigen,eigen_one_poly,length_walkD]

set_option maxHeartbeats 1800000 in
-- Use the full closed-walk projection and cancel all fundamental dimension factors.
/-- Each site projection is done before multiplying the two feature readings. -/
theorem walk_projected {d : Desc} (h : goodD d = true) (hs : ((walkD d).map stepSrc).Nodup)
    (X Y : Ω) : physicalBlock (J d) X Y = readWalk d X * readWalk d Y := by
  have hd := dim_prod h (fun i ↦ (i:ℝ)+1) (by norm_num)
  have hs₁ := sector_closed_walk (walkD_ne_nil h) (chained_walkD h) hs
    (nodup_links_walkD h) (fun e ↦ (J d e : ℕ))
    (fun _ he ↦ walkChoice_val_of_mem he) (fun _ he ↦ walkChoice_val_of_not_mem he) Y X
  have he (τ : Site3D Λ → SU2Group) :
      blockKernel (J d) (gauge3D τ X) Y =
        (2:ℝ)^(walkD d).length * ∏ e, spinChar (J d e) (linkArg τ Y X e) := by
    unfold blockKernel oneSpin
    rw [Finset.prod_mul_distrib,hd]
    norm_num [linkArg,gauge3D]
  unfold physicalBlock
  simp_rw [he]
  rw [integral_const_mul, hs₁, mul_div_cancel₀ _ (by positivity : (2:ℝ)^(walkD d).length ≠ 0)]
  exact mul_comm _ _

theorem walk_cell {d e : Desc} (hd : goodD d = true) (he : goodD e = true)
    (hs : ((walkD d).map stepSrc).Nodup) (ht : ((walkD e).map stepSrc).Nodup) :
    actualCell (J d) (J e) =
      fundamental ^ d.mvs.length * fundamental ^ e.mvs.length *
        (∫ X, source (readWalk d) X * readWalk e X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have ep {a : Desc} (h : goodD a = true) (ha : ((walkD a).map stepSrc).Nodup) :
      physicalBlock (J a) = fun X Y ↦ readWalk a X * readWalk a Y :=
    funext fun X ↦ funext fun Y ↦ walk_projected h ha X Y
  rw [← cell_price, ep hd hs, ep he ht, walk_weight hd, walk_weight he,
    feature_price (read_ct d) (read_ct e)]
  ring

def secondPrice (k : ℕ) : ℝ := 1.0000002^2 * (1 + 3 * (3345 / 10000)^k)

set_option maxHeartbeats 2100000 in
-- Transfer the walk second moment with the two polynomial normalization factors.
/-- Use the exponential second moment with one comparison for the
numerator and one for the total of the slice. -/
theorem walk_variance {d : Desc} (hd : goodD d = true) :
    0 ≤ sliceVariance (readWalk d) ∧ sliceVariance (readWalk d) ≤ secondPrice d.fr.length := by
  have hf := read_ct d
  constructor
  · rw [← fluctuation_cost hf]
    exact integral_nonneg fun X ↦ mul_self_nonneg _
  have h := su2_integral_walk_sq_le_second (M := Λ) (fun _ ↦ by decide)
    (β := endpoint) (by norm_num [endpoint]) (by norm_num [endpoint])
    (mutuallyFree_freeD hd) (g := walkD d) ((nodup_links_walkD hd).filter _)
    (fun _ he ↦ freeD_subset he) (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  simp only [one_mul,mul_one,card_freeD hd] at h
  let b : ℝ := 1 + 3 * (3345/10000 : ℝ)^d.fr.length
  change (∫ V, readWalk d V ^ 2 * expSpatial V ∂μ₃) ≤ b * ∫ V, expSpatial V ∂μ₃ at h
  have hb : 0 ≤ b := by unfold b; positivity
  have h₁ : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * sliceTotal := by
    unfold sliceTotal
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) (cInt _ (continuous_const.mul sp_ct.1))
      fun X ↦ (compare_sp X).2.2
  have h₂ : (∫ V, spatial V * readWalk d V ^ 2 ∂μ₃) ≤ secondPrice d.fr.length * sliceTotal := by
    calc
      _ ≤ ∫ V, 1.0000002 * (readWalk d V ^ 2 * expSpatial V) ∂μ₃ := by
        refine integral_mono (cInt _ (sp_ct.1.mul (hf.pow 2)))
          (cInt _ (continuous_const.mul ((hf.pow 2).mul sp_ct.2))) fun X ↦ ?_
        rw [mul_left_comm (1.0000002:ℝ), mul_comm (spatial X)]
        exact mul_le_mul_of_nonneg_left (compare_sp X).2.1 (sq_nonneg _)
      _ ≤ 1.0000002 * (b * (1.0000002 * sliceTotal)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h₁ hb)) (by norm_num)
      _ = _ := by unfold b secondPrice; ring
  unfold sliceVariance
  refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
  simp only [density,div_mul_eq_mul_div,integral_div]
  exact (div_le_iff₀ common_probability.1).mpr h₂

def price (n f : ℕ) : ℝ := (0.23527 ^ n * secondPrice f)^2

theorem single {d : Desc} (hd : goodD d = true) (hs : ((walkD d).map stepSrc).Nodup) :
    actualCell (J d) (J d) ≤ price d.mvs.length d.fr.length := by
  have h₁ := walk_variance hd
  have h₂ := signed_spatial_cauchy (read_ct d) (read_ct d)
  rw [walk_cell hd hd hs hs,price,mul_pow,← sq (fundamental^_)]
  have hw := pow_le_pow_left₀ (by linarith only [fundamental_window.1]) fundamental_window.2
    d.mvs.length
  refine mul_le_mul (pow_le_pow_left₀
    (pow_nonneg (by linarith only [fundamental_window.1]) _) hw 2) ?_ (sq_nonneg _) (by positivity)
  rw [sq (secondPrice _)]
  exact h₂.trans (mul_self_le_mul_self h₁.1 h₁.2)

def keys (l : List Desc) : Finset Pattern := (l.map (descChoice 11)).toFinset

private def valid (d : Desc) (n f : ℕ) : Prop :=
  goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ d.mvs.length = n ∧ d.fr.length = f

private lemma bill (l : List Desc) (n f : ℕ) (h : ∀ d ∈ l, valid d n f) :
    (∑ m ∈ keys l, actualCell m m) ≤ l.length * price n f := by
  have hr : 0 ≤ price n f := sq_nonneg _
  have hx := sum_toFinset_le_length_mul (l.map (descChoice 11))
    (f := fun m ↦ actualCell m m) hr (fun m hm ↦ by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hv,hs,hn,hf⟩ := h d hd
      rw [← hn,← hf]
      exact single hv hs)
  rwa [List.length_map] at hx

private def sixAt (f : ℕ) := descsH.filter fun d ↦ d.fr.length == f
private def eightAt (f : ℕ) := descsO.filter fun d ↦ d.fr.length == f

private lemma six_valid (f : ℕ) : ∀ d ∈ sixAt f, valid d 6 f := by
  intro d hd
  obtain ⟨h,hf⟩ := List.mem_filter.mp hd
  have hg := List.all_eq_true.mp descsH_good d h
  have ha := List.all_eq_true.mp descsH_shape d h
  exact ⟨hg,nodup_sites_walkD hg (List.all_eq_true.mp descsH_sites d h),
    beq_iff_eq.mp (Bool.and_eq_true.mp ha).1,beq_iff_eq.mp hf⟩

def listedCycles : Finset Pattern :=
  keys (sixAt 2) ∪ keys (sixAt 3) ∪ keys (sixAt 4) ∪
    keys (eightAt 3) ∪ keys (eightAt 4 ++ descsK) ∪ keys (eightAt 5)

private lemma union_cost (S T : Finset Pattern) :
    ∑ m ∈ S ∪ T, actualCell m m ≤
    (∑ m ∈ S, actualCell m m) + ∑ m ∈ T, actualCell m m := by
  have h := Finset.sum_union_inter S T (fun m ↦ actualCell m m)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (s := S ∩ T)
    (fun m _ ↦ actualCell_nonneg m m))).trans_eq h

set_option maxHeartbeats 2100000 in
-- Collect the free-link strata of both descriptor lists by exact rational arithmetic.
theorem diagonal_bound :
    (∑ m ∈ listedCycles, actualCell m m) ≤ 0.000107749509 := by
  have a := bill _ _ _ (six_valid 2)
  have b := bill _ _ _ (six_valid 3)
  have c := bill _ _ _ (six_valid 4)
  have d := bill (eightAt 3) 8 3 fun _ h ↦ spec_of_mem_filter h
  have e := bill (eightAt 4 ++ descsK) 8 4 fun _ h ↦ by
    rcases List.mem_append.mp h with h|h
    · exact spec_of_mem_filter h
    · exact spec_of_mem_descsK h
  have f := bill (eightAt 5) 8 5 fun _ h ↦ spec_of_mem_filter h
  unfold listedCycles
  refine le_trans ((union_cost _ _).trans (add_le_add
    ((union_cost _ _).trans (add_le_add
      ((union_cost _ _).trans (add_le_add
        ((union_cost _ _).trans (add_le_add
          ((union_cost _ _).trans (add_le_add a b)) c)) d)) e)) f)) ?_
  rw [List.length_append]
  unfold sixAt eightAt
  rw [count_descsH_two,count_descsH_three,count_descsH_four,count_descsO_three,
    count_descsO_four,length_descsK,count_descsO_five]
  norm_num [price,secondPrice]

private lemma in_band {d : Desc} (h : goodD d = true)
    (hd : d.mvs.length = 6 ∨ d.mvs.length = 8) : J d ∈ band 6 := by
  simp only [band,middleList,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,
    walk_degree h,true_and]
  rcases hd with h|h <;> rw [h] <;> decide

private lemma keys_six (f : ℕ) : keys (sixAt f) ⊆ band 6 := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,_,hn,_⟩ := six_valid f _ hd
  exact in_band hg (Or.inl hn)

private lemma keys_eight (f : ℕ) : keys (eightAt f) ⊆ band 6 := by
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,_,hn,_⟩ := spec_of_mem_filter (f := f) hd
  exact in_band hg (Or.inr hn)

theorem listed_band : listedCycles ⊆ band 6 := by
  have h4 : keys (eightAt 4 ++ descsK) ⊆ band 6 := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rcases List.mem_append.mp hd with hd|hd
    · obtain ⟨hg,_,hn,_⟩ := spec_of_mem_filter (f := 4) hd
      exact in_band hg (Or.inr hn)
    · obtain ⟨hg,_,hn,_⟩ := spec_of_mem_descsK hd
      exact in_band hg (Or.inr hn)
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.union_subset (keys_six 2) (keys_six 3)) (keys_six 4))
    (keys_eight 3)) h4) (keys_eight 5)

open Aperanton.WilsonHaarContraction4D.MarkedSquare (pair_mixed_sq)
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open private card_links from Aperanton.OverlapsOfAllSixReflectedSlabsInThePolynomialWilsonTransfer4D

/-- The inner product is the signed form on the single common slice.
The two factors of sliceTotal^4 have already cancelled in pair_mixed_sq. -/
theorem cell_gram (m n : Pattern) :
    actualCell m n ^ 2 ≤ actualCell m m * actualCell n n := by
  simpa only [pairAmount,Finset.sum_singleton] using pair_mixed_sq {m} {n}

local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ

private lemma shape {m : Pattern} (hm : m ∈ listedCycles) :
    binary (support m) = m ∧ ((support m).card = 6 ∨ (support m).card = 8) := by
  have key (l : List Desc) (hh : ∀ d ∈ l, goodD d = true ∧
      (d.mvs.length = 6 ∨ d.mvs.length = 8)) (ha : m ∈ keys l) :
      binary (support m) = m ∧ ((support m).card = 6 ∨ (support m).card = 8) := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have he : binary (support (J d)) = J d := by
      funext e
      by_cases h : e ∈ (walkD d).map Prod.fst
      · have hu : J d e = 1 := Fin.ext (walkChoice_val_of_mem (N := 11) h)
        simp [binary,support,hu]
      · have hu : J d e = 0 := Fin.ext (walkChoice_val_of_not_mem (N := 11) h)
        simp [binary,support,hu]
    refine ⟨he,?_⟩
    rw [← binary_degree,he,walk_degree (hh d hd).1]
    exact (hh d hd).2
  have h₆ (f : ℕ) (d : Desc) (hd : d ∈ sixAt f) :
      goodD d = true ∧ (d.mvs.length = 6 ∨ d.mvs.length = 8) :=
    ⟨(six_valid f d hd).1,Or.inl (six_valid f d hd).2.2.1⟩
  have h₈ (f : ℕ) (d : Desc) (hd : d ∈ eightAt f) :
      goodD d = true ∧ (d.mvs.length = 6 ∨ d.mvs.length = 8) :=
    ⟨(spec_of_mem_filter (f := f) hd).1,Or.inr (spec_of_mem_filter (f := f) hd).2.2.1⟩
  simp only [listedCycles,Finset.mem_union] at hm
  rcases hm with ((((ha|ha)|ha)|ha)|ha)|ha
  · exact key _ (h₆ 2) ha
  · exact key _ (h₆ 3) ha
  · exact key _ (h₆ 4) ha
  · exact key _ (h₈ 3) ha
  · refine key _ ?_ ha
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact h₈ 4 _ hd
    · exact ⟨(spec_of_mem_descsK hd).1,Or.inr (spec_of_mem_descsK hd).2.2.1⟩
  · exact key _ (h₈ 5) ha

open private touches one_incident from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private forced_loop active active_card from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks lnLinks ln_links_ne)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)

def exchange (m n : Pattern) : Prop :=
  ∃ p : P, (support m \ support n) ∪ (support n \ support m) = sqLinks p

private lemma binary_changes {m n : Pattern} (hm : m ∈ listedCycles)
    (hn : n ∈ listedCycles) :
    (support m \ support n) ∪ (support n \ support m) = oddEdges m n ∧
      labelDistance m n = (oddEdges m n).card := by
  have vals (a) (ha : a ∈ listedCycles) (e : E) : (a e : ℕ) ≤ 1 := by
    have hf := congrFun (shape ha).1 e
    rw [← hf]
    unfold binary
    split <;> decide
  constructor
  · ext e
    have h₁ := vals _ hm e
    have h₂ := vals _ hn e
    simp only [Finset.mem_union,Finset.mem_sdiff,support,oddEdges,Finset.mem_filter,
      Finset.mem_univ,true_and]
    omega
  · unfold labelDistance oddEdges
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have h₁ := vals _ hm e
    have h₂ := vals _ hn e
    unfold Nat.dist
    split <;> omega

theorem distance_four_listed {m n : Pattern} (hm : m ∈ listedCycles)
    (hn : n ∈ listedCycles) (hc : actualCell m n ≠ 0) :
    labelDistance m n = 4 ↔ exchange m n := by
  obtain ⟨hs,hd⟩ := binary_changes hm hn
  rw [hd]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := four_odd_face hc h
    exact ⟨p,hs.trans hp⟩
  · rintro ⟨p,hp⟩
    rw [← hs,hp,card_links]

private def beforeWrap : Desc := ⟨0,0,0,[0,0,2,1,1,3],[0,1]⟩
private def afterWrap : Desc := ⟨0,0,0,[0,0,2,1,1,2,2,2],[0,1,5,6]⟩

private lemma support_J (d : Desc) :
    support (J d) = ((walkD d).map Prod.fst).toFinset := by
  ext e
  rw [List.mem_toFinset]
  by_cases h : e ∈ (walkD d).map Prod.fst
  · have hu : J d e = 1 := Fin.ext (walkChoice_val_of_mem (N := 11) h)
    simp [support,h,hu]
  · have hu : J d e = 0 := Fin.ext (walkChoice_val_of_not_mem (N := 11) h)
    simp [support,h,hu]

set_option maxHeartbeats 2200000 in
-- Test a winding exchange against the two finite lists by kernel reduction.
/-- Both actual descriptor lists contain the winding replacement.
It contributes zero in both orders at the interacting endpoint. -/
theorem winding_control :
    ∃ m ∈ listedCycles, ∃ n ∈ listedCycles,
      labelDegree m = 6 ∧ labelDegree n = 8 ∧ labelDistance m n = 4 ∧
      oddEdges m n = lnLinks (1,0,0) ∧ actualCell m n = 0 ∧ actualCell n m = 0 := by
  have hs : beforeWrap ∈ sixAt 2 := by
    refine List.mem_filter.mpr ⟨?_,rfl⟩
    unfold descsH ofShapes
    exact List.mem_flatMap.mpr ⟨([0,0,2,1,1,3],[0,1]),List.mem_cons_self,
      List.mem_map.mpr ⟨(0,0,0),by decide +kernel,rfl⟩⟩
  have ht : afterWrap ∈ eightAt 4 := by
    refine List.mem_filter.mpr ⟨?_,rfl⟩
    have hf : ([0,0,2,1,1,2,2,2],[0,1,5,6]) ∈ shapesO := by
      unfold shapesO
      exact List.mem_map.mpr ⟨166952304, by decide +kernel, rfl⟩
    unfold descsO ofShapes
    exact List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨(0,0,0),by decide +kernel,rfl⟩⟩
  have hm : J beforeWrap ∈ listedCycles := by
    simp only [listedCycles,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,hs,rfl⟩))))))
  have hn : J afterWrap ∈ listedCycles := by
    simp only [listedCycles,Finset.mem_union]
    exact Or.inl (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_, List.mem_append.mpr (Or.inl ht), rfl⟩)))
  obtain ⟨hu,hv⟩ := binary_changes hm hn
  have hd : oddEdges (J beforeWrap) (J afterWrap) = lnLinks (1,0,0) := by
    rw [← hu,support_J,support_J]
    decide +kernel
  have hz := winding_replacement _ _ _ hd
  refine ⟨_,hm,_,hn,(walk_degree (six_valid 2 _ hs).1).trans rfl,
    (walk_degree (spec_of_mem_filter (f := 4) ht).1).trans rfl,?_,hd,hz,?_⟩
  · rw [hv,hd]
    exact four_walk_size (Sum.inr (1,0,0))
  · rw [actualCell_comm,hz]

private lemma reverse_exchange {m n : Pattern} (h : exchange m n) : exchange n m := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,(Finset.union_comm _ _).trans hp⟩

def degreeLoss (m n : Pattern) := (support m \ support n).card

private theorem four_differences {m n : Pattern} (h : exchange m n) :
    degreeLoss m n + degreeLoss n m = 4 := by
  obtain ⟨p,hp⟩ := h
  have hd : Disjoint (support m \ support n) (support n \ support m) :=
    Finset.disjoint_left.mpr fun _ ha hb ↦
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [degreeLoss,degreeLoss,← Finset.card_union_of_disjoint hd,hp,card_links]

private lemma no_self (m : Pattern) : ¬exchange m m := by
  intro h
  have t := four_differences h
  simp [degreeLoss] at t

open scoped Classical in
def neighbors (m : Pattern) := listedCycles.filter (exchange m)

private lemma hit {p : P} {e : E} (h : e ∈ sqLinks p) : p ∈ starSet e := by
  apply mem_starSet.mpr
  rcases mem_sqLinks.mp h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private lemma one_edge (m : Pattern) (e : E) (he : e ∈ support m) :
    ((neighbors m).filter fun n ↦ e ∉ support n).card ≤ 4 := by
  let changeFace (p : P) := binary ((support m \ sqLinks p) ∪ (sqLinks p \ support m))
  have hs : ((neighbors m).filter fun n ↦ e ∉ support n) ⊆ (starSet e).image changeFace := by
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
    obtain ⟨hc,p,hp⟩ := Finset.mem_filter.mp ha
    have he' : e ∈ sqLinks p := hp ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hb⟩)
    have ht : (support m \ sqLinks p) ∪ (sqLinks p \ support m) = support n := by
      rw [← hp]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    exact Finset.mem_image.mpr ⟨p,hit he',by rw [changeFace,ht,(shape hc).1]⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (card_starSet_le e))

theorem lost_incidence (m : Pattern) :
    (∑ n ∈ neighbors m, degreeLoss m n) ≤ (support m).card * 4 := by
  have he (n) : degreeLoss m n =
      ∑ e ∈ support m, if e ∉ support n then (1:ℕ) else 0 := by
    have h : support m \ support n = (support m).filter (fun e ↦ e ∉ support n) := by
      ext e
      simp
    rw [degreeLoss,h,Finset.card_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 4) (fun e he' ↦ ?_)) ?_
  · rw [← Finset.card_filter]; exact one_edge m e he'
  · simp

/-- Exact lost-link identity. Common links are counted once in each row. -/
private lemma loss_count {m n : Pattern} (h : exchange m n) :
    2 * degreeLoss m n + (support n).card = 4 + (support m).card := by
  have h₁ := four_differences h
  have h₂ := Finset.card_sdiff_add_card_inter (support m) (support n)
  have h₃ := Finset.card_sdiff_add_card_inter (support n) (support m)
  rw [Finset.inter_comm] at h₃
  unfold degreeLoss at h₁ ⊢
  omega

open private minimum_noLeaf from Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D

def drops (m n : Pattern) := Finset.univ.filter fun e ↦ n e < m e

/-- The upper index can have spin label two. No walk decomposition
at that index is assumed. -/
theorem step_shape {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hm : labelDegree m = 6) (hn : labelDegree n = 8) (hd : labelDistance m n = 4) :
    (drops m n).card = 1 ∧ (drops n m).card = 3 ∧
    (∀ e, Nat.dist (m e) (n e) ≤ 1) ∧ ∃ p : P, oddEdges m n = sqLinks p := by
  have hl : (∑ e, ((m e : ℕ) - n e)) = 1 := by
    have eq : labelDistance m n + labelDegree m =
        labelDegree n + 2 * ∑ e, ((m e : ℕ) - n e) := by
      unfold labelDistance labelDegree
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by unfold Nat.dist; omega
    omega
  have hl' : (drops m n).card = 1 := by
    rw [← hl,drops,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have he := six_binary hc hm e
    split <;> omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (drops m n).card by omega)
  have ha' : a ∈ oddEdges m n := by
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := six_binary hc hm a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hlo : 4 ≤ (oddEdges m n).card := by
    refine minimum_noLeaf ?_ ⟨a,ha'⟩
    intro b hb z hz
    by_contra hx
    have ho := one_incident z m n b hb hz fun c hc' ht ↦
      Classical.byContradiction fun hcb ↦ hx ⟨c,hc',hcb,ht⟩
    have hrev : actualCell n m ≠ 0 := by rwa [actualCell_comm]
    exact Nat.not_odd_iff_even.mpr ((even_stars hc z).add (even_stars hrev z)) ho
  have de := distance_decomposition m n
  have hf : ∀ e, Nat.dist (m e) (n e) ≤ 1 := by
    intro e
    have hh : Nat.dist (m e) (n e) / 2 ≤ ∑ i, Nat.dist (m i) (n i) / 2 :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    omega
  refine ⟨hl',?_,hf,four_odd_face hc (by omega)⟩
  have hj : (drops n m).card + (drops m n).card = labelDistance m n := by
    simp only [drops, Finset.card_filter,labelDistance,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have he := hf e
    unfold Nat.dist at he
    unfold Nat.dist
    split_ifs <;> omega
  omega

open scoped Classical in
private lemma incidence_budget (T : Finset Pattern) (S : Finset E) (R : Pattern → Finset E)
    (k : ℕ) (h : ∀ n ∈ T, (R n).card = k ∧ R n ⊆ S)
    (f : Pattern → P) (hf : ∀ n ∈ T, R n ⊆ sqLinks (f n))
    (hinj : ∀ a ∈ T, ∀ b ∈ T, f a = f b → ∀ e ∈ R a, e ∈ R b → a = b) :
    T.card * k ≤ S.card * 4 := by
  have eq (n) (hn : n ∈ T) : k = ∑ e ∈ S, if e ∈ R n then 1 else (0:ℕ) := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (h n hn).2]
    exact (h n hn).1.symm
  calc
    _ = ∑ _ ∈ T, k := by simp
    _ = ∑ e ∈ S, ∑ n ∈ T, if e ∈ R n then 1 else (0:ℕ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl eq
    _ ≤ ∑ _ ∈ S, 4 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [← Finset.card_filter]
      refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) (card_starSet_le e)
      · intro n hn
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
        exact hit (hf n ha hb)
      · intro a ha b hb hh
        obtain ⟨ha₁,ha₂⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
        exact hinj a ha₁ b hb₁ hh e ha₂ hb₂
    _ = _ := by simp


open scoped Classical in
private def moveFace (m n : Pattern) : P :=
  if he : rising m n then (step_shape he.1 he.2.1 he.2.2.1 he.2.2.2).2.2.2.choose
  else (0,⟨(0,1),by decide⟩)

private lemma change_read {m n : Pattern} (h : rising m n) (e : E) :
    (e ∈ sqLinks (moveFace m n) ↔ m e ≠ n e) ∧ Nat.dist (m e) (n e) ≤ 1 := by
  have hh := step_shape h.1 h.2.1 h.2.2.1 h.2.2.2
  have he : oddEdges m n = sqLinks (moveFace m n) := by
    rw [moveFace,dif_pos h]
    exact hh.2.2.2.choose_spec
  rw [← he]
  have hd := hh.2.2.1 e
  refine ⟨?_,hd⟩
  simp only [oddEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Nat.dist at hd
  omega

private lemma forward_unique {m a b : Pattern} (ha : rising m a) (hb : rising m b)
    (he : moveFace m a = moveFace m b)
    (e : E) (hea : e ∈ drops m a) (heb : e ∈ drops m b) : a = b := by
  have hu {n : Pattern} (h : rising m n) (hz : e ∈ drops m n) (j : E) :
      n j < m j ↔ e = j := by
    have hh := (step_shape h.1 h.2.1 h.2.2.1 h.2.2.2).1
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
    rw [hi,Finset.mem_singleton] at hz
    subst i
    rw [← show j ∈ drops m n ↔ n j < m j by simp [drops],hi,Finset.mem_singleton,eq_comm]
  funext j
  have ha' := change_read ha j
  have hb' := change_read hb j
  rw [he] at ha'
  have h₁ := (hu ha hea j).trans (hu hb heb j).symm
  have h₂ := ha'.1.symm.trans hb'.1
  have hd := ha'.2
  have hf := hb'.2
  unfold Nat.dist at hd hf
  omega

private lemma backward_unique {n a b : Pattern} (ha : rising a n) (hb : rising b n)
    (he : moveFace a n = moveFace b n) : a = b := by
  funext j
  have ha' := change_read ha j
  have hb' := change_read hb j
  rw [he] at ha'
  have h₂ := ha'.1.symm.trans hb'.1
  have hd := ha'.2
  have hf := hb'.2
  have hu := six_binary ha.1 ha.2.1 j
  have hv := six_binary hb.1 hb.2.1 j
  unfold Nat.dist at hd hf
  omega

theorem all_six_to_eight (m : Pattern) (T : Finset Pattern)
    (h : ∀ n ∈ T, rising m n) : T.card ≤ 24 := by
  by_cases hn : T.Nonempty
  · obtain ⟨n,h₀⟩ := hn
    have hc := (sixth (h n h₀).1 (h n h₀).2.1).1
    have hh : T.card * 1 ≤ (support m).card * 4 := by
      refine incidence_budget T (support m) (drops m) 1 ?_ (moveFace m) ?_ ?_
      · intro a ha
        have q := h a ha
        refine ⟨(step_shape q.1 q.2.1 q.2.2.1 q.2.2.2).1,?_⟩
        intro e he
        have hx := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro a ha e he
        exact (change_read (h a ha) e).1.mpr (ne_of_gt (Finset.mem_filter.mp he).2)
      · exact fun a ha b hb ↦ forward_unique (h a ha) (h b hb)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem all_eight_to_six (n : Pattern) (T : Finset Pattern)
    (h : ∀ m ∈ T, rising m n) : T.card ≤ 10 := by
  by_cases hn : T.Nonempty
  · obtain ⟨m,h₀⟩ := hn
    have hc : (support n).card ≤ 8 :=
      (active_card n).trans (h m h₀).2.2.1.le
    have hh : T.card * 3 ≤ (support n).card * 4 := by
      refine incidence_budget T (support n) (drops n) 3 ?_ (fun a ↦ moveFace a n) ?_ ?_
      · intro a ha
        have q := h a ha
        refine ⟨(step_shape q.1 q.2.1 q.2.2.1 q.2.2.2).2.1,?_⟩
        intro e he
        have hx := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro a ha e he
        exact (change_read (h a ha) e).1.mpr (ne_of_lt (Finset.mem_filter.mp he).2)
      · exact fun a ha b hb he _ _ _ ↦ backward_unique (h a ha) (h b hb) he
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

open scoped Classical in
/-- The subset with a nonzero cell has no charge for line exchanges.
The two row caps below use the same incidence bound as price_rows. -/
def otherLength (m : Pattern) (k : ℕ) :=
  listedCycles.filter fun n ↦ (support n).card = k ∧ labelDistance m n = 4 ∧
    actualCell m n ≠ 0

theorem mixed_caps {m : Pattern} (hm : m ∈ listedCycles) :
    ((support m).card = 6 → (otherLength m 8).card ≤ 24) ∧
    ((support m).card = 8 → (otherLength m 6).card ≤ 10) := by
  classical
  have hc (k : ℕ) :
      (otherLength m k).card * (4 + (support m).card - k) ≤ 2 * ((support m).card * 4) := by
    have hsub : otherLength m k ⊆ neighbors m := by
      intro n hn
      obtain ⟨h₁,_,h₂,h₃⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨h₁,(distance_four_listed hm h₁ h₃).mp h₂⟩
    have he : (∑ n ∈ otherLength m k, 2 * degreeLoss m n) =
        (otherLength m k).card * (4 + (support m).card - k) := by
      have hz : (∑ _n ∈ otherLength m k, (4 + (support m).card - k)) =
          (otherLength m k).card * (4 + (support m).card - k) := by simp
      rw [← hz]
      apply Finset.sum_congr rfl
      intro n hn
      have ht := (Finset.mem_filter.mp hn).2.1
      have hh := loss_count (Finset.mem_filter.mp (hsub hn)).2
      omega
    rw [← he,← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset hsub).trans (lost_incidence m))
  exact ⟨fun h ↦ by have hh := hc 8; rw [h] at hh; omega,
    fun h ↦ by have hh := hc 6; rw [h] at hh; omega⟩

private def tax (m : Pattern) : ℝ := if (support m).card = 6 then 1/2 else 2/3

private def debit (m n : Pattern) : ℝ :=
  tax m * (degreeLoss m n : ℝ) * actualCell m m

private lemma charged {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles)
    (h : exchange m n) :
    2 * actualCell m n ≤ debit m n + debit n m := by
  have h₁ := loss_count h
  have h₂ := four_differences h
  have he : (1 : ℝ) ≤ (tax m * degreeLoss m n) * (tax n * degreeLoss n m) := by
    rcases (shape hm).2 with ha|ha <;> rcases (shape hn).2 with hb|hb
    · rw [show degreeLoss m n = 2 by omega,show degreeLoss n m = 2 by omega]
      norm_num [tax,ha,hb]
    · rw [show degreeLoss m n = 1 by omega,show degreeLoss n m = 3 by omega]
      norm_num [tax,ha,hb]
    · rw [show degreeLoss m n = 3 by omega,show degreeLoss n m = 1 by omega]
      norm_num [tax,ha,hb]
    · rw [show degreeLoss m n = 2 by omega,show degreeLoss n m = 2 by omega]
      norm_num [tax,ha,hb]
  have h₄ : actualCell m n ^ 2 ≤ debit m n * debit n m := by
    rw [debit,debit,mul_mul_mul_comm]
    exact (cell_gram _ _).trans (le_mul_of_one_le_left
      (mul_nonneg (actualCell_nonneg _ _) (actualCell_nonneg _ _)) he)
  have nn (a b : Pattern) : 0 ≤ debit a b := by
    have hv := actualCell_nonneg a a
    have ht : 0 ≤ tax a := by unfold tax; split <;> norm_num
    unfold debit
    positivity
  apply le_of_sq_le_sq _ (add_nonneg (nn m n) (nn n m))
  nlinarith only [sq_nonneg (debit m n - debit n m), h₄]

def exchanges : Finset (Pattern × Pattern) := by
  classical
  exact (listedCycles ×ˢ listedCycles).filter fun p ↦ exchange p.1 p.2

private lemma exchanged (m n : Pattern) :
    (m,n) ∈ exchanges ↔ m ∈ listedCycles ∧ n ∈ listedCycles ∧ exchange m n := by
  classical
  simp [exchanges,and_assoc]

private lemma reverse_cost :
    (∑ p ∈ exchanges, debit p.2 p.1) = ∑ p ∈ exchanges, debit p.1 p.2 := by
  refine Finset.sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨m,n⟩ hp
    obtain ⟨ha,hb,hh⟩ := (exchanged m n).mp hp
    exact (exchanged n m).mpr ⟨hb,ha,reverse_exchange hh⟩
  · rintro ⟨m,n⟩ hp
    obtain ⟨ha,hb,hh⟩ := (exchanged m n).mp hp
    exact (exchanged n m).mpr ⟨hb,ha,reverse_exchange hh⟩

private lemma price_rows :
    (∑ p ∈ exchanges, actualCell p.1 p.2) ≤
      ∑ m ∈ listedCycles, tax m * (4 * (support m).card : ℝ) * actualCell m m := by
  classical
  have hc : (∑ p ∈ exchanges, actualCell p.1 p.2) ≤ ∑ p ∈ exchanges, debit p.1 p.2 := by
    have hh := Finset.sum_le_sum (s := exchanges)
      (f := fun p ↦ 2 * actualCell p.1 p.2) (g := fun p ↦ debit p.1 p.2 + debit p.2 p.1)
      (fun p hp ↦ by
        obtain ⟨ha,hb,hh⟩ := (exchanged p.1 p.2).mp hp
        exact charged ha hb hh)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,reverse_cost] at hh
    linarith only [hh]
  refine hc.trans ?_
  unfold exchanges
  rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  change (∑ n ∈ listedCycles, if exchange m n then debit m n else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ n ∈ neighbors m, debit m n) ≤ _
  have ht : 0 ≤ tax m := by unfold tax; split <;> norm_num
  simp only [debit,← Finset.sum_mul,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ht) (actualCell_nonneg _ _)
  rw [mul_comm]
  exact_mod_cast lost_incidence m

private def eights := keys (eightAt 3) ∪ keys (eightAt 4 ++ descsK) ∪ keys (eightAt 5)

private lemma eight_bound : (∑ m ∈ eights, actualCell m m) ≤ 0.000003864193 := by
  have d := bill (eightAt 3) 8 3 fun _ h ↦ spec_of_mem_filter h
  have e := bill (eightAt 4 ++ descsK) 8 4 fun _ h ↦ by
    rcases List.mem_append.mp h with h|h
    · exact spec_of_mem_filter h
    · exact spec_of_mem_descsK h
  have f := bill (eightAt 5) 8 5 fun _ h ↦ spec_of_mem_filter h
  unfold eights
  refine le_trans ((union_cost _ _).trans (add_le_add
      ((union_cost _ _).trans (add_le_add d e)) f)) ?_
  rw [List.length_append]
  unfold eightAt
  rw [count_descsO_three,count_descsO_four,length_descsK,count_descsO_five]
  norm_num [price,secondPrice]

private lemma in_eights {m : Pattern} (hm : m ∈ listedCycles)
    (h : (support m).card = 8) : m ∈ eights := by
  have impossible (k : ℕ) : m ∉ keys (sixAt k) := by
    intro hx
    obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ha := six_valid k d hd
    have hb : labelDegree m = 6 := he ▸ (walk_degree ha.1).trans ha.2.2.1
    rw [← binary_degree,(shape hm).1,hb] at h
    contradiction
  simp only [listedCycles,Finset.mem_union,impossible,false_or] at hm
  simpa only [eights,Finset.mem_union] using hm

/-- Both orders for every listed pair whose support difference is
one elementary square, including changes between the two lengths. -/
theorem exchange_bound : (∑ p ∈ exchanges, actualCell p.1 p.2) ≤ 0.001329060 := by
  have h : (∑ m ∈ listedCycles, tax m * (4 * (support m).card : ℝ) * actualCell m m) ≤
      ∑ m ∈ listedCycles, (12 * actualCell m m +
        (28 / 3) * (if m ∈ eights then actualCell m m else 0)) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases (shape hm).2 with h | h
    · have hn := actualCell_nonneg m m
      by_cases he : m ∈ eights <;> norm_num [tax,h,he] <;> linarith only [hn]
    · norm_num [tax,h,in_eights hm h] <;> linarith
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_filter] at h
  have hu := Finset.sum_le_sum_of_subset_of_nonneg
    (show listedCycles.filter (· ∈ eights) ⊆ eights from fun _ h ↦ (Finset.mem_filter.mp h).2)
    (f := fun m ↦ actualCell m m) (fun m _ _ ↦ actualCell_nonneg m m)
  linarith only [price_rows,h,hu,diagonal_bound,eight_bound]


def restPairs := (band 6 ×ˢ band 6) \ listedCycles.diag

theorem split_square :
    pairAmount (band 6) (band 6) =
      (∑ m ∈ listedCycles, actualCell m m) + ∑ p ∈ restPairs, actualCell p.1 p.2 := by
  have hs : listedCycles.diag ⊆ band 6 ×ˢ band 6 := by
    rintro ⟨a,b⟩ h
    have ht : a ∈ listedCycles ∧ a = b := Finset.mem_diag.mp h
    obtain ⟨h,rfl⟩ := ht
    exact Finset.mem_product.mpr ⟨listed_band h,listed_band h⟩
  have he := Finset.sum_sdiff hs (f := fun p ↦ actualCell p.1 p.2)
  rw [Finset.sum_product,Finset.sum_diag] at he
  rw [add_comm]
  exact he.symm

def mixedUntouched : ℝ :=
  ∑ m ∈ fourList, ∑ n ∈ band 6 \ confined 6 m, actualCell m n

def exactRows : Cover 6 where
  cells := fun _ ↦ ∅
  tag := fun _ _ ↦ (0,0)
  mask := fun _ _ _ ↦ true
  subset := fun _ _ ↦ Finset.empty_subset _
  valid := by simp

/-- This price uses no estimate on a squared density outside the
four-walk supports. Every mixed entry still to pay occurs twice. -/
theorem exact_residual :
    remaining exactRows ≤ 2 * mixedUntouched + 0.000107749509 +
      ∑ p ∈ restPairs, actualCell p.1 p.2 := by
  have he : middleList 6 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    have := (Finset.mem_filter.mp hn).2
    omega
  have hz : middleCharge 6 = 0 := by simp [middleCharge,he,pairAmount]
  have ht : traceLeft exactRows = 0 := by simp [traceLeft,exactRows]
  have hm : other exactRows = mixedUntouched := by
    simp only [other,exactRows,low,he,Finset.union_empty,Finset.sdiff_empty,mixedUntouched]
  rw [remaining,ht,hm,hz,split_square]
  linarith only [diagonal_bound]

/-- The inequality required after removing the actual listed cells. -/
theorem endpoint_from_rest
    (h : vacuum ^ 2 * sliceTotal ^ 4 * (2 * mixedUntouched +
      (∑ p ∈ restPairs, actualCell p.1 p.2) - 0.005089620900) ≤
        (secondForm * sliceTotal / firstForm - firstForm)^2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_six_splits exactRows (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  linarith only [exact_residual]

private theorem exchanges_sub : exchanges ⊆ restPairs := by
  rintro ⟨m,n⟩ h
  obtain ⟨hm,hn,he⟩ := (exchanged m n).mp h
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨listed_band hm,listed_band hn⟩,?_⟩
  intro ht
  have hmn : m = n := (Finset.mem_diag.mp ht).2
  exact no_self n (hmn ▸ he)

def unpaidAfter := restPairs \ exchanges

theorem exchange_split :
    (∑ p ∈ restPairs, actualCell p.1 p.2) =
    (∑ p ∈ unpaidAfter, actualCell p.1 p.2) + ∑ p ∈ exchanges, actualCell p.1 p.2 :=
  (Finset.sum_sdiff exchanges_sub (f := fun p ↦ actualCell p.1 p.2)).symm

theorem endpoint_after_exchange
    (h : vacuum ^ 2 * sliceTotal ^ 4 * (2 * mixedUntouched +
      (∑ p ∈ unpaidAfter, actualCell p.1 p.2) - 0.003760560900) ≤
        (secondForm * sliceTotal / firstForm - firstForm)^2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_from_rest
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  linarith only [exchange_split,exchange_bound]

open Aperanton.WilsonHaarContraction4D.SixEightExchange (reduced retained_exact)

theorem endpoint_after_filter
    (h : vacuum ^ 2 * sliceTotal ^ 4 * (2 * mixedUntouched +
      (∑ p ∈ reduced unpaidAfter, actualCell p.1 p.2) - 0.003760560900) ≤
        (secondForm * sliceTotal / firstForm - firstForm)^2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_after_exchange
  rwa [retained_exact]

open Aperanton.WilsonHaarContraction4D.HeldWilson
open private supported_here from Aperanton.SixEdgeCircuitsAndTheNextWilsonCovarianceRows4D

/-- All the four-to-six rows that remain after the same-support deletion.
The sets are of assignments, without any path description multiplicities. -/
def throughSix (m : Pattern) :=
  (band 6 \ confined 6 m).filter fun n ↦ labelDegree n = 6

/-- Both orders of the listed rows against every new-bond assignment.
The second term includes the first assignment weight. -/
def exposedCost (m : Pattern) : ℝ :=
  (∑ n ∈ throughSix m, (actualCell m n + actualCell n m)) +
    2 * BondResponse.rowCost (fun _ ↦ false) (keep (support m)) m 8
      (Finset.univ : Finset (Link3D Λ)).toList

set_option maxHeartbeats 1800000 in
-- Apply the joint support estimate only above the six-link rows.
theorem exposed_both :
    2 * mixedUntouched ≤ ∑ m ∈ fourList, exposedCost m := by
  unfold mixedUntouched
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  let A := band 6 \ confined 6 m
  let T := A.filter (fun n ↦ ¬ labelDegree n = 6)
  let D : Bits := fun _ ↦ false
  let B := keep (support m)
  let l := (Finset.univ : Finset (Link3D Λ)).toList
  have hdb : nested D B := fun _ h ↦ by simp [D] at h
  have ho : outside B m := supported_here (fun _ he ↦ he)
  have hn (n : Pattern) (h : n ∈ T) :
      outside D n ∧ ¬ outside B n ∧ 8 ≤ labelDegree n ∧ ∀ e, n e ≠ 0 → e ∈ l := by
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hb,hc⟩ := Finset.mem_sdiff.mp ha
    refine ⟨fun _ he ↦ by simp [D] at he, ?_, ?_, fun e _ ↦ by simp [l]⟩
    · intro hout
      apply hc
      rw [confined, if_pos hm]
      refine Finset.mem_filter.mpr ⟨hb, fun e he ↦ ?_⟩
      by_contra hem
      have hz := hout e (by simp [B,keep,hem])
      simpa [support,hz] using he
    · obtain ⟨h6,⟨t,ht⟩,_⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
      omega
  have hh := (BondResponse.both_orders hdb ho T 8 l (Finset.nodup_toList _) hn).1
  have ht : 2 * (∑ n ∈ A, actualCell m n) =
      ∑ n ∈ A, (actualCell m n + actualCell n m) := by
    rw [Finset.sum_add_distrib,two_mul]
    exact congrArg (fun x ↦ (∑ n ∈ A, actualCell m n) + x) (Finset.sum_congr rfl fun n _ ↦ actualCell_comm m n)
  rw [ht, ← Finset.sum_filter_add_sum_filter_not A (fun n ↦ labelDegree n = 6)]
  exact add_le_add le_rfl hh

/-! ### Common edges of the ordered four and six rows -/

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx card_plaquettes_side_four
  card_lines_side_four)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ_val_of_mem walkJ_val_of_not_mem)
open Aperanton.WilsonHaarContraction4D.MarkedSquare (winding zero_of_winding)
open Aperanton.WilsonHaarContraction4D.SixEightExchange (six_overlap)
open private four_walk_size from Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D

private lemma walk_support (w : WalkIdx) :
    support (walkPattern w) = walkLinks w := by
  ext e
  unfold support walkPattern
  by_cases he : e ∈ walkLinks w
  · simp [walkJ_val_of_mem he,he]
  · simp [walkJ_val_of_not_mem he,he]

private lemma walk_binary (w : WalkIdx) (e : E) : (walkPattern w e : ℕ) ≤ 1 := by
  unfold walkPattern
  by_cases he : e ∈ walkLinks w
  · rw [walkJ_val_of_mem he]
  rw [walkJ_val_of_not_mem he]
  decide

open scoped Classical in
/-- The index is an actual degree-six assignment on all 192 links.
The four positive edges specify the other slot, including straight windings.
Zero cells need not be detected by this filter. -/
def atOverlap (w : WalkIdx) (i : ℕ) : Finset Pattern :=
  (throughSix (walkPattern w)).filter fun n ↦
    (support n ∩ walkLinks w).card = i ∧
    winding (walkPattern w) = winding n ∧ (support n).card = 6 ∧
    binary (support n) = n ∧ (i = 3 → exchange (walkPattern w) n)

private lemma kept_six (w : WalkIdx) {n : Pattern} (hn : n ∈ throughSix (walkPattern w))
    (hc : actualCell (walkPattern w) n ≠ 0) :
    (support n ∩ walkLinks w).card < 4 ∧
      n ∈ atOverlap w (support n ∩ walkLinks w).card := by
  classical
  have hr : actualCell n (walkPattern w) ≠ 0 := by rwa [actualCell_comm]
  obtain ⟨hs,hb,hv,_⟩ := sixth hr (Finset.mem_filter.mp hn).2
  have hl := six_overlap hs hb.2.1 w
  refine ⟨by omega,Finset.mem_filter.mpr ⟨hn,rfl,
    Classical.byContradiction (fun h ↦ hc (zero_of_winding h)),hs,?_,?_⟩⟩
  · funext e
    apply Fin.ext
    rw [hv]
    unfold binary
    split <;> rfl
  · intro h3
    have hs' : (support n ∩ support (walkPattern w)).card = 3 := by
      rwa [walk_support]
    have ha := Finset.card_sdiff_add_card_inter (support (walkPattern w)) (support n)
    have he := Finset.card_sdiff_add_card_inter (support n) (support (walkPattern w))
    rw [Finset.inter_comm,hs',walk_support,four_walk_size] at ha
    have hu : (support (walkPattern w) \ support n) ∪ (support n \ support (walkPattern w)) =
        oddEdges (walkPattern w) n := by
      ext e
      have hw := walk_binary w e
      have hn' : (n e : ℕ) ≤ 1 := six_binary hr (Finset.mem_filter.mp hn).2 e
      simp only [Finset.mem_union,Finset.mem_sdiff,support,oddEdges,Finset.mem_filter,
        Finset.mem_univ,true_and]
      omega
    have hd : Disjoint (support (walkPattern w) \ support n) (support n \ support (walkPattern w)) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    have hz : (oddEdges (walkPattern w) n).card = 4 := by
      rw [← hu,Finset.card_union_of_disjoint hd,walk_support]
      rw [hs',hs,walk_support] at he
      omega
    obtain ⟨p,hp⟩ := four_odd_face hc hz
    exact ⟨p,hu.trans hp⟩

/-- The same two ordered cells occur on each side. Classifying by intersection
is disjoint and removes only summands proved zero under the common Wilson law. -/
theorem overlap_row (w : WalkIdx) :
    (∑ n ∈ throughSix (walkPattern w),
      (actualCell (walkPattern w) n + actualCell n (walkPattern w))) =
    ∑ i ∈ Finset.range 4, ∑ n ∈ atOverlap w i,
      (actualCell (walkPattern w) n + actualCell n (walkPattern w)) := by
  classical
  let a := walkPattern w
  let C (n : Pattern) := actualCell a n + actualCell n a
  let T := (throughSix a).filter fun n ↦ actualCell a n ≠ 0
  let f (n : Pattern) := (support n ∩ walkLinks w).card
  have hx (n : Pattern) (hn : n ∈ T) : f n < 4 ∧ n ∈ atOverlap w (f n) :=
    kept_six w (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have zero (n : Pattern) (hn : n ∈ throughSix a) (hn' : n ∉ T) : C n = 0 := by
    have h : actualCell a n = 0 := by
      by_contra hc
      exact hn' (Finset.mem_filter.mpr ⟨hn,hc⟩)
    rw [C,actualCell_comm n a,h,add_zero]
  change (∑ n ∈ throughSix a, C n) = ∑ i ∈ Finset.range 4, ∑ n ∈ atOverlap w i, C n
  have hsub : T ⊆ throughSix a := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub zero,← Finset.sum_fiberwise_of_maps_to
    (s := T) (t := Finset.range 4) (g := f) (fun n hn ↦ Finset.mem_range.mpr (hx n hn).1) C]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨ht,rfl⟩ := Finset.mem_filter.mp hn
    exact (hx n ht).2
  · intro n hn hne
    obtain ⟨ht,hi,_⟩ := Finset.mem_filter.mp hn
    exact zero n ht fun hm ↦ hne (Finset.mem_filter.mpr ⟨hm,hi⟩)

private def choices (w : WalkIdx) (e : E) : Finset P :=
  match w with
  | .inl p => (starSet e).erase p
  | .inr _ => starSet e

private def perLink : WalkIdx → ℕ
  | .inl _ => 3
  | .inr _ => 4

private theorem choices_card {w : WalkIdx} {e : E} (he : e ∈ walkLinks w) :
    (choices w e).card ≤ perLink w := by
  have hh := card_starSet_le e
  cases w with
  | inl p =>
    have hp : e ∈ sqLinks p := he
    rw [choices,perLink,Finset.card_erase_of_mem (hit hp)]
    omega
  | inr l => exact hh

/-- The lost edge and the changed plaquette reconstruct the whole spin
assignment. Paths presenting the same assignment are never counted twice. -/
theorem detour_row (w : WalkIdx) :
    (atOverlap w 3).card ≤ 4 * perLink w := by
  classical
  let code (p : P) := binary ((walkLinks w \ sqLinks p) ∪ (sqLinks p \ walkLinks w))
  have hu : atOverlap w 3 ⊆ (walkLinks w).biUnion fun e ↦ (choices w e).image code := by
    intro n hn
    obtain ⟨_,hi,_,hs,hb,hx⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,hp⟩ := hx rfl
    rw [walk_support] at hp
    have hd := Finset.card_sdiff_add_card_inter (walkLinks w) (support n)
    rw [Finset.inter_comm,hi,four_walk_size] at hd
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (walkLinks w \ support n).card by omega)
    have ht : e ∈ sqLinks p := hp ▸ Finset.mem_union_left _ he
    have hmem : p ∈ choices w e := by
      have hhit := hit ht
      cases w with
      | inr l => exact hhit
      | inl q =>
        refine Finset.mem_erase.mpr ⟨?_,hhit⟩
        intro hq
        subst q
        have hsub : support n ⊆ sqLinks p := by
          intro b h
          by_contra hh
          have h' : b ∈ (walkLinks (.inl p) \ support n) ∪ (support n \ walkLinks (.inl p)) :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hh⟩)
          exact hh (hp ▸ h')
        have := Finset.card_le_card hsub
        rw [hs,card_links] at this
        omega
    refine Finset.mem_biUnion.mpr ⟨e,(Finset.mem_sdiff.mp he).1,
      Finset.mem_image.mpr ⟨p,hmem,?_⟩⟩
    have h : (walkLinks w \ sqLinks p) ∪ (sqLinks p \ walkLinks w) = support n := by
      rw [← hp]
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    rw [code,h,hb]
  refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ perLink w) (fun e he ↦
    Finset.card_image_le.trans (choices_card he))).trans ?_
  rw [Finset.sum_const, four_walk_size, smul_eq_mul]

/-- A ceiling on the number of assignments in the three-edge class.
Transposition has no fixed point since the degrees differ. -/
theorem ordered_detours :
    2 * (∑ w : WalkIdx, (atOverlap w 3).card) ≤ 6144 := by
  apply le_trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun w _ ↦ detour_row w)))
  rw [Fintype.sum_sum_type]
  change 2 * ((∑ _ : P, 4 * 3) +
    ∑ _ : Fin 3 × ZMod (2*2) × ZMod (2*2), 4 * 4) ≤ (6144 : ℕ)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    card_plaquettes_side_four,card_lines_side_four,smul_eq_mul,smul_eq_mul]
  decide

def exactLow (i : ℕ) :=
  ∑ w : WalkIdx, ∑ n ∈ atOverlap w i, (actualCell (walkPattern w) n + actualCell n (walkPattern w))

def exposedUpper :=
  ∑ m ∈ fourList, 2 * BondResponse.rowCost (fun _ ↦ false) (keep (support m)) m 8
    (Finset.univ : Finset (Link3D Λ)).toList

theorem four_six_and_above :
    2 * mixedUntouched ≤ (∑ i ∈ Finset.range 4, exactLow i) + exposedUpper := by
  refine exposed_both.trans_eq ?_
  unfold exposedCost
  rw [Finset.sum_add_distrib]
  apply congrArg (· + exposedUpper)
  rw [fourList,Finset.sum_map]
  change (∑ w : WalkIdx, ∑ n ∈ throughSix (walkPattern w),
    (actualCell (walkPattern w) n + actualCell n (walkPattern w))) = _
  simp_rw [overlap_row]
  exact Finset.sum_comm

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam)

/-- The same two-slot cell on the selected overlap row. -/
theorem detour_price {w : WalkIdx} {n : Pattern} (hn : n ∈ atOverlap w 3) :
    actualCell (walkPattern w) n ≤
      fundamental ^ 10 * (0.2893065 * sliceVariance (walkFam w)) :=
  DetourRows.row_cell (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    (Finset.mem_filter.mp hn).2.1

theorem detour_total : exactLow 3 ≤ 0.000898093054 := by
  apply DetourRows.detour_total (fun w ↦ atOverlap w 3)
  intro w n hn
  exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2,
    (Finset.mem_filter.mp hn).2.1⟩

/-- The three other overlaps stay at their exact cost. The higher pairs
retain the signed error of the original trial vector. -/
theorem endpoint_after_detours
    (h : vacuum ^ 2 * sliceTotal ^ 4 *
      ((∑ i ∈ Finset.range 3, exactLow i) + exposedUpper +
        (∑ p ∈ reduced unpaidAfter, actualCell p.1 p.2) - 0.002862467846) ≤
          (secondForm * sliceTotal / firstForm - firstForm)^2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_after_filter
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  have hs := four_six_and_above
  rw [Finset.sum_range_succ] at hs
  linarith only [hs,detour_total]

end
end Aperanton.WilsonHaarContraction4D.EndpointCycles
