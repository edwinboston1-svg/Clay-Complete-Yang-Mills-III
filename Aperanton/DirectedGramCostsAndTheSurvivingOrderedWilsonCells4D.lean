import Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D

/-!
# The directed Gram costs on the remaining Wilson assignments

The tests are on the ordered complement with the listed diagonal and
the listed distance-four cells removed. One six-step row alone sends
a large positive diagonal price to a family of zero columns. We test
both the raw row degree and the row weighted by the actual eigenvalues,
then split the surviving rows before applying either inequality.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice descsH_sites)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
  (plaqLinks3D plaquetteHolonomy3D_eq_plaqLinks3D)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.RaisedWilsonPairs4D (faceTwelve taylorTotal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (integral_slice_resample_real integral_charPlaq_sandwich_sq integral_charPlaq_sandwich
    exists_walkVal_update)
open private sp_ct compare_sp assignmentWeight_nn scalar_eigen density_nn cInt
  rootDensity_sq fluctuation fluctuation_pair read_physical touches from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private factor_cap from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
open private read_ct from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private shape cover_six six_shape from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private allowed shape_pos from Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open private zero_cell_of_leaf from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V₀" => Site3D Λ
local notation "P" => Plaquette3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "μH" => probHaar SU2Group
local notation "J" => descChoice 11

private lemma low_face (U : Ω) (p : P) :
    (1:ℝ)/3 ≤ faceTwelve (endpoint * sqChar p U) := by
  have ht : |sqChar p U| ≤ 2 := by
    simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D U p)
  let x := (endpoint:ℝ) * sqChar p U
  have hx : |x| ≤ 0.98 := by
    unfold x
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num [endpoint])
  have he := (faceTwelve_bound (show |x| ≤ 1 by linarith)).2.1
  have h : Real.exp (-(x - 1/1000000000)) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hx).1] :
      -(x - 1/1000000000) ≤ 1)).trans Real.exp_one_lt_three.le
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),Real.exp_sub] at h
  have hu : (1:ℝ)/3 ≤ Real.exp x / Real.exp (1/1000000000) := by linarith
  exact hu.trans ((div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm]))

set_option maxHeartbeats 1000000 in
-- There are at most four incident factors, with the same partition function.
theorem link_ratio (e : E) (X : Ω) (u : SU2Group) :
    density X ≤ 10000 * density (Function.update X e u) := by
  let Y := Function.update X e u
  let a (p : P) := if p ∈ starSet e then (8:ℝ) else 1
  have ha : (∏ p, a p) ≤ (10000:ℝ) := by
    unfold a
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (card_starSet_le e)).trans (by norm_num)
  have hb (p : P) : faceTwelve (endpoint * sqChar p X) ≤
      a p * faceTwelve (endpoint * sqChar p Y) := by
    unfold a
    split
    · exact (factor_cap (plaquetteHolonomy3D X p)).trans (by linarith only [low_face Y p])
    · rename_i hn
      have hd (j : Fin 4) : plaqLinks3D p j ≠ e := fun h ↦ hn (mem_starSet.mpr ⟨j,h⟩)
      unfold Y sqChar
      rw [one_mul,plaquetteHolonomy3D_eq_plaqLinks3D,plaquetteHolonomy3D_eq_plaqLinks3D,
        Function.update_of_ne (hd 0),Function.update_of_ne (hd 1),
        Function.update_of_ne (hd 2),Function.update_of_ne (hd 3)]
  have hc : spatial X ≤ (∏ p, a p) * spatial Y := by
    unfold spatial
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ by linarith only [low_face X p]) fun p _ ↦ hb p
  unfold density
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right ha (compare_sp Y).1.le)) common_probability.1.le

private lemma den : Continuous density := sp_ct.1.div_const _

private lemma resample (f : Ω → ℝ) (hf : Continuous f) (e : E)
    (h : ∀ X : Ω, 1 ≤ ∫ u, f (Function.update X e u)^2 ∂μH) :
    (1:ℝ)/10000 ≤ ∫ X, density X * f X ^ 2 ∂μ₃ := by
  have hc : Continuous (fun X ↦ density X * f X ^ 2) := den.mul (hf.pow 2)
  have hj : Continuous fun X : Ω ↦ ∫ u, density (Function.update X e u) *
      f (Function.update X e u) ^ 2 ∂μH :=
    continuous_integral_compact μH (fun X u ↦ density (Function.update X e u) *
      f (Function.update X e u)^2) (hc.comp (continuous_fst.update e continuous_snd))
  rw [integral_slice_resample_real e hc,div_le_iff₀' (by norm_num : (0:ℝ) < 10000),
    ← integral_const_mul,← common_probability.2]
  refine integral_mono (cInt _ den) ((cInt _ hj).const_mul _) fun X ↦ ?_
  refine (le_mul_of_one_le_right (density_nn X) (h X)).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  have hu : Continuous fun u : SU2Group ↦ Function.update X e u :=
    continuous_const.update e continuous_id
  refine integral_mono ((cInt _ ((hf.comp hu).pow 2)).const_mul _)
    ((cInt _ (hc.comp hu)).const_mul _) fun u ↦ ?_
  change density X * f (Function.update X e u) ^ 2 ≤
    10000 * (density (Function.update X e u) * f (Function.update X e u) ^ 2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (link_ratio e X u) (sq_nonneg _)

set_option maxHeartbeats 1500000 in
-- Keep the actual Wilson center while integrating a fresh edge only in the comparison.
theorem walk_floor {d : Desc} (hd : goodD d = true) :
    (1:ℝ)/10000 ≤ ∫ X, source (readWalk d) X * readWalk d X ∂μ₃ := by
  let b := ∫ X, density X * readWalk d X ∂μ₃
  have hne := walkD_ne_nil hd
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
    (show (walkD d).map Prod.fst ≠ [] by simpa using hne)
  have h (X : Ω) : 1 ≤ ∫ u, (readWalk d (Function.update X e u) - b)^2 ∂μH := by
    have hu : Continuous fun u : SU2Group ↦ Function.update X e u :=
      continuous_const.update e continuous_id
    have hf := (read_ct d).comp hu
    let g := fun u : SU2Group ↦ readWalk d (Function.update X e u)
    have hg : Continuous g := hf
    obtain ⟨s,A,B,hval⟩ := exists_walkVal_update (G := SU2Group) _ (nodup_links_walkD hd) he
    have ho : (∫ u, g u ∂μH) = 0 := by
      simp only [g,readWalk,hval]
      exact integral_charPlaq_sandwich s _ _
    have hs : (∫ u, g u * g u ∂μH) = 1 := by
      simp only [g,readWalk,hval]
      exact integral_charPlaq_sandwich_sq s _ _
    have ht (u) : (g u - b)^2 = (g u * g u - 2*b * g u) + b^2 := by ring
    change 1 ≤ ∫ u, (g u - b)^2 ∂μH
    simp_rw [ht]
    have hgg : Integrable (fun u ↦ g u * g u) μH := cInt _ (hg.mul hg)
    have hgh : Integrable (fun u ↦ 2 * b * g u) μH := (cInt _ hg).const_mul _
    have hsub : Integrable (fun u ↦ g u * g u - 2*b*g u) μH := hgg.sub hgh
    rw [integral_add hsub (integrable_const _),integral_sub hgg hgh,
      integral_const_mul,ho,hs,integral_const,probReal_univ,one_smul]
    nlinarith only [sq_nonneg b]
  rw [← fluctuation_pair (read_ct d) (read_ct d)]
  have heq (X : Ω) : fluctuation (readWalk d) X * fluctuation (readWalk d) X =
      density X * (readWalk d X - b)^2 := by
    rw [← sq,← rootDensity_sq X,← mul_pow]
    unfold fluctuation b
    ring
  simp_rw [heq]
  exact resample (fun X ↦ readWalk d X - b) ((read_ct d).sub continuous_const) e h

private lemma listed_six_floor :
    ∃ m ∈ listedCycles, labelDegree m = 6 ∧ assignmentWeight m = fundamental ^ 6 ∧
       (1:ℝ)/10000 ^ 2 ≤ shapeForm m m := by
  obtain ⟨m,hm,_,_,h6,_⟩ := winding_control
  have hs : (support m).card = 6 := by rw [← binary_degree,(shape hm).1,h6]
  obtain ⟨d,hd,rfl⟩ := cover_six m hm hs
  obtain ⟨hg,hv,hl,_⟩ := six_shape hd
  have hw := walk_weight hg
  rw [hl] at hw
  refine ⟨_,hm,h6,hw,?_⟩
  have hu := walk_cell hg hg hv hv
  rw [cell_shape,hw,hl] at hu
  have hp : 0 < fundamental := by linarith only [fundamental_window.1]
  rw [mul_left_cancel₀ (by positivity : fundamental ^ 6 * fundamental ^ 6 ≠ 0) hu,
    show (1:ℝ)/10000 ^ 2 = (1/10000:ℝ)^2 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) (walk_floor hg) 2

private lemma binary_weight (S : Finset E) :
    assignmentWeight (binary S) = fundamental ^ S.card := by
  have h (e : E) : eigen (binary S e) = if e ∈ S then fundamental else 1 := by
    unfold binary
    split <;> simp only [eigen_one_poly,scalar_eigen]
  simp only [assignmentWeight,h,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const]

private def transverse : Finset E :=
  (Finset.univ : Finset V₀) ×ˢ ({1,2} : Finset (Fin 3))

private def pin : E := (0,0)
private def rogue (S : Finset E) : Pattern := binary (insert pin S)

private lemma fresh {e : E} (h : e ∈ transverse) : e.2 ≠ 0 := by
  have he : e.2 ∈ ({1,2} : Finset (Fin 3)) := (Finset.mem_product.mp h).2
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  omega

private lemma rogue_on {S : Finset E} (h : S ∈ transverse.powersetCard 19) :
    labelDegree (rogue S) = 20 ∧ assignmentWeight (rogue S) = fundamental ^ 20 ∧
    (∑ e, if e.2 = (0 : Fin 3) then (rogue S e : ℕ) else 0) = 1 := by
  have hs := Finset.mem_powersetCard.mp h
  have hn : pin ∉ S := fun h ↦ fresh (hs.1 h) rfl
  rw [rogue,binary_degree,binary_weight,Finset.card_insert_of_notMem hn,hs.2]
  refine ⟨rfl,rfl,?_⟩
  rw [Finset.sum_eq_single_of_mem pin (Finset.mem_univ _)]
  · simp [binary,pin]
  intro e _ he
  by_cases hz : e.2 = 0
  · have hx : e ∉ S := fun h ↦ fresh (hs.1 h) hz
    simp [binary,he,hx]
  simp [hz]

private lemma transverse_size : 21000000000000000000000 ≤
    (transverse.powersetCard 19).card := by
  have h : transverse.card = 128 := by
    rw [transverse,Finset.card_product,Finset.card_univ,Fintype.card_pi]
    norm_num [ZMod.card]
  rw [Finset.card_powersetCard,h]
  have hu := Nat.choose_mul_factorial_mul_factorial (show 19 ≤ 128 by decide)
  have hl : 21000000000000000000000 * Nat.factorial 19 * Nat.factorial (128 - 19)
      ≤ Nat.factorial 128 := by decide +kernel
  rw [← hu] at hl
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hl
    (Nat.factorial_pos _)) (Nat.factorial_pos _)

-- Avoid reducing the (enormous) underlying lists during membership elaboration.
private def asSet {α : Type} (s : Finset α) : Finset α :=
  Classical.choose (show ∃ t : Finset α, t = s from ⟨s,rfl⟩)

private lemma asSet_eq {α : Type} (s : Finset α) : asSet s = s :=
  Classical.choose_spec (show ∃ t : Finset α, t = s from ⟨s,rfl⟩)

private def rows (m : Pattern) := asSet ((transverse.powersetCard 19).image (fun S ↦ (m,rogue S)))

private lemma rows_size (m : Pattern) : 21000000000000000000000 ≤ (rows m).card := by
  rw [rows,asSet_eq]
  refine transverse_size.trans (Finset.card_image_of_injOn ?_).ge
  intro S hs T ht h
  have he := congrArg (fun p : Pattern × Pattern ↦ support p.2) h
  change support (binary (insert pin S)) = support (binary (insert pin T)) at he
  rw [binary_support,binary_support] at he
  have hb := congrArg (fun s : Finset E ↦ s.erase pin) he
  have hu : pin ∉ S := fun h ↦ fresh ((Finset.mem_powersetCard.mp hs).1 h) rfl
  have hv : pin ∉ T := fun h ↦ fresh ((Finset.mem_powersetCard.mp ht).1 h) rfl
  simpa only [Finset.erase_insert hu,Finset.erase_insert hv] using hb

private def frozen := asSet leftPairs
private lemma frozen_eq : frozen = leftPairs := asSet_eq _

private lemma left_mem (m n : Pattern) :
    (m,n) ∈ frozen ↔
      (((m ∈ middleList 194 ∧ n ∈ middleList 194) ∧ ¬ (m ∈ listedCycles ∧ m = n)) ∧
        keepPair (m,n)) ∧ ¬ ((m ∈ listedCycles ∧ n ∈ listedCycles) ∧ labelDistance m n = 4) := by
  classical
  rw [frozen_eq]
  simp only [leftPairs,restPairs,changed,reduced,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_product, Finset.mem_diag]

theorem transpose_left (p : Pattern × Pattern) (h : p ∈ frozen) : p.swap ∈ frozen := by
  rcases p with ⟨m,n⟩
  have a := (left_mem m n).mp h
  refine (left_mem n m).mpr ⟨⟨⟨⟨a.1.1.1.2,a.1.1.1.1⟩,?_⟩,
    ⟨a.1.2.2,a.1.2.1⟩⟩,?_⟩
  · intro hd
    exact a.1.1.2 ⟨hd.2 ▸ hd.1,hd.2.symm⟩
  intro hg
  have he : labelDistance m n = labelDistance n m := by
    unfold labelDistance
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.dist_comm _ _
  exact a.2 ⟨⟨hg.1.2,hg.1.1⟩,he.trans hg.2⟩

private lemma in_rows {m : Pattern} (hm : labelDegree m = 6)
    {p : Pattern × Pattern} (h : p ∈ rows m) :
    p ∈ frozen ∧ p.1 = m ∧ assignmentWeight p.2 = fundamental ^ 20 ∧
      actualCell p.1 p.2 = 0 := by
  rw [rows,asSet_eq] at h
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hn,hw,ho⟩ := rogue_on hS
  have hl : rogue S ∉ listedCycles := by
    intro h
    have hd := (shape h).2
    rw [← binary_degree,(shape h).1,hn] at hd
    exact (by decide : ¬ ((20 : ℕ) = 6 ∨ 20 = 8)) hd
  refine ⟨(left_mem m (rogue S)).mpr ?_,rfl,hw,?_⟩
  · have h₁ : m ∈ middleList 194 := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [hm];decide⟩
    have h₂ : rogue S ∈ middleList 194 := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [hn];decide⟩
    have hne : m ≠ rogue S := fun he ↦ by rw [he,hn] at hm; exact (by decide : (20:ℕ) ≠ 6) hm
    refine ⟨⟨⟨⟨h₁,h₂⟩,fun hd ↦ hne hd.2⟩,?_,?_⟩,fun hg ↦ hl hg.1.2⟩
    · change allowed m (rogue S)
      intro _ _ _ hy
      omega
    · change allowed (rogue S) m
      intro _ _ _ hy
      omega
  · have hh : Odd (∑ e, if e.2 = (0 : Fin 3) then (rogue S e : ℕ) else 0) := ho.symm ▸ odd_one
    simp [actualCell,fun X Y ↦ odd_axis_vanishes (rogue S) 0 X Y hh]

/-- A coefficient is already included twice in the diagonal. -/
def degreeCost (R : Finset (Pattern × Pattern)) : ℝ :=
  ∑ m ∈ R.image Prod.fst, ((R.filter fun p ↦ p.1 = m).card : ℝ) * actualCell m m

theorem directed (R : Finset (Pattern × Pattern)) :
    degreeCost R = ∑ p ∈ R, actualCell p.1 p.1 := by
  unfold degreeCost
  rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := R.image Prod.fst)
    (g := Prod.fst) (fun _ h ↦ Finset.mem_image_of_mem Prod.fst h)
    (fun p ↦ actualCell p.1 p.1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

theorem with_weights (R : Finset (Pattern × Pattern)) :
    neighborCost R = ∑ p ∈ R,
      assignmentWeight p.1 * shapeForm p.1 p.1 * assignmentWeight p.2 := by
  unfold neighborCost
  rw [← Finset.sum_fiberwise_of_maps_to (s := R) (t := R.image Prod.fst)
    (g := Prod.fst) (fun _ h ↦ Finset.mem_image_of_mem Prod.fst h)
    (fun p ↦ assignmentWeight p.1 * shapeForm p.1 p.1 * assignmentWeight p.2)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

private lemma diag_nn (m : Pattern) : 0 ≤ shapeForm m m := by
  simpa using shape_pos m m 0

private lemma charge_subset (R S : Finset (Pattern × Pattern)) (b : ℝ) (h : S ⊆ R)
    (f : Pattern × Pattern → ℝ) (hf : ∀ p, 0 ≤ f p) (hb : ∀ p ∈ S, b ≤ f p) :
    (∑ _ ∈ S, b) ≤ ∑ p ∈ R, f p :=
  (Finset.sum_le_sum hb).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ ↦ hf p)

private lemma debit_floor (R : Finset (Pattern × Pattern)) (m : Pattern)
    (hm : labelDegree m = 6) (hw : assignmentWeight m = fundamental ^ 6)
    (hp : 1 / 10000 ^ 2 ≤ shapeForm m m) (hr : rows m ⊆ R) :
    0.009 ≤ degreeCost R ∧ 0.009 ≤ neighborCost R := by
  let b : ℝ := 0.23526^6 * (1 / 10000 ^ 2) * 0.23526^20
  have hf := fundamental_window.1
  have hd : 0.009 ≤ ∑ _p ∈ rows m, b := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have hx : (21000000000000000000000:ℝ) ≤ (rows m).card := by exact_mod_cast rows_size m
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by unfold b; positivity))
    norm_num [b]
  have ha : 0.23526^6 * (1 / 10000 ^ 2) ≤ assignmentWeight m * shapeForm m m := by
    rw [hw]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hf 6) hp (by positivity)
      (pow_nonneg (by linarith only [hf]) _)
  constructor
  · rw [directed]
    refine hd.trans (charge_subset R (rows m) b hr (fun p ↦ actualCell p.1 p.1)
      (fun p ↦ actualCell_nonneg p.1 p.1) ?_)
    intro p h
    rw [(in_rows hm h).2.1,cell_shape,mul_right_comm]
    have hc : 0.23526^20 ≤ assignmentWeight m := by
      rw [hw]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hf 6)
    exact mul_le_mul ha hc (by positivity)
      (mul_nonneg (assignmentWeight_nn _) (diag_nn _))
  · rw [with_weights]
    refine hd.trans (charge_subset R (rows m) b hr
      (fun p ↦ assignmentWeight p.1 * shapeForm p.1 p.1 * assignmentWeight p.2)
      (fun p ↦ mul_nonneg (mul_nonneg (assignmentWeight_nn p.1)
        (diag_nn p.1)) (assignmentWeight_nn p.2)) ?_)
    intro p h
    rw [(in_rows hm h).2.1,(in_rows hm h).2.2.1]
    exact mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hf 20) (by positivity)
      (mul_nonneg (assignmentWeight_nn _) (diag_nn _))

/-- On the exact ordered remainder both unfiltered tests exceed the
uncredited allowance, even restricted to a family of zero cells. -/
theorem zero_family :
    ∃ R ⊆ leftPairs, (∀ p ∈ R, actualCell p.1 p.2 = 0) ∧
      21000000000000000000000 ≤ R.card ∧ 0.009 ≤ degreeCost R ∧ 0.009 ≤ neighborCost R := by
  rw [← frozen_eq]
  obtain ⟨m,_,hm,hw,hp⟩ := listed_six_floor
  exact ⟨rows m, fun _ h ↦ (in_rows hm h).1, fun _ h ↦ (in_rows hm h).2.2.2, rows_size m,
    debit_floor _ m hm hw hp Finset.Subset.rfl⟩

theorem unfiltered_fails :
    0.009 ≤ degreeCost leftPairs ∧ 0.009 ≤ neighborCost leftPairs := by
  rw [← frozen_eq]
  obtain ⟨m,_,hm,hw,hp⟩ := listed_six_floor
  exact debit_floor _ m hm hw hp fun _ h ↦ (in_rows hm h).1

private lemma price (R : Finset (Pattern × Pattern))
    (hs : ∀ p ∈ R, p.swap ∈ R) :
    (∑ p ∈ R, actualCell p.1 p.2) ≤ degreeCost R := by
  have he : (∑ p ∈ R, actualCell p.2 p.2) = ∑ p ∈ R, actualCell p.1 p.1 :=
    Finset.sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) hs hs
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h : (∑ p ∈ R, 2 * actualCell p.1 p.2) ≤
      ∑ p ∈ R, (actualCell p.1 p.1 + actualCell p.2 p.2) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    apply le_of_sq_le_sq _ (add_nonneg (actualCell_nonneg _ _) (actualCell_nonneg _ _))
    nlinarith only [gram_cell p.1 p.2,sq_nonneg (actualCell p.1 p.1 - actualCell p.2 p.2)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,he] at h
  rw [directed]
  linarith only [h]

theorem original_prices :
    remaining ≤ degreeCost leftPairs ∧
    remaining + (∑ p ∈ leftPairs, separation p.1 p.2) = neighborCost leftPairs := by
  rw [remaining,← frozen_eq]
  exact ⟨price _ transpose_left,ordered_balance _ transpose_left⟩

/-- Local necessary conditions are imposed on each projected sector
separately. The matching cut test is imposed on the two slots together. -/
def viable (m : Pattern) : Prop :=
  (∀ i : Fin 3, Even (∑ e, if e.2 = i then (m e : ℕ) else 0)) ∧
  (∀ z, Even (starCount z m)) ∧
  (∀ z e, (m e : ℕ) ≠ 0 → touches z e →
    ∃ b, b ≠ e ∧ touches z b ∧ (m b : ℕ) ≠ 0) ∧
  (labelDegree m = 6 → ∀ e, (m e : ℕ) ≤ 1)

def compatible (p : Pattern × Pattern) : Prop :=
  viable p.1 ∧ viable p.2 ∧ ∀ i, Even (cutCount i p.1 + cutCount i p.2)

private lemma needed {m n : Pattern} (h : actualCell m n ≠ 0) : viable m := by
  refine ⟨fun i ↦ Nat.not_odd_iff_even.mp (fun ho ↦ h ?_), even_stars h,?_,six_binary h⟩
  · simp [actualCell,source,fun X Y ↦ odd_axis_vanishes m i X Y ho]
  intro z e he ht
  by_contra hx
  exact h (zero_cell_of_leaf m n z e he ht fun b hb hu ↦
    Classical.byContradiction fun hv ↦ hx ⟨b,hb,hu,hv⟩)

private lemma required {m n : Pattern} (h : actualCell m n ≠ 0) : compatible (m,n) := by
  refine ⟨needed h,needed (m := n) (n := m) (by rwa [actualCell_comm]),
    fun i ↦ Nat.not_odd_iff_even.mp fun ho ↦ h ?_⟩
  have hz (Z T : Ω) : (∫ X, source (physicalBlock m Z) X * physicalBlock n T X ∂μ₃) = 0 := by
    simpa only [read_physical] using
      unequal_cut_centered i m n (physicalBlock m Z) (physicalBlock n T) ho
  unfold actualCell
  simp_rw [hz]
  simp

open scoped Classical in
def surviving := frozen.filter compatible

theorem surviving_exact :
    remaining = ∑ p ∈ surviving, actualCell p.1 p.2 := by
  classical
  rw [remaining,← frozen_eq]
  symm
  refine Finset.sum_subset (Finset.filter_subset compatible frozen) ?_
  intro p hp hx
  exact Classical.byContradiction fun h ↦ hx (Finset.mem_filter.mpr ⟨hp,required h⟩)

theorem swap_surviving (p : Pattern × Pattern) (hp : p ∈ surviving) : p.swap ∈ surviving := by
  classical
  have h : p ∈ frozen ∧ compatible p := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨transpose_left p h.1,h.2.2.1,h.2.1,fun i ↦ by
    change Even (cutCount i p.2 + cutCount i p.1)
    rw [add_comm]
    exact h.2.2.2 i⟩

private lemma axis_pin {m : Pattern} {p : Pattern × Pattern} (hp : p ∈ rows m) :
    (∑ e, if e.2 = (0 : Fin 3) then (p.2 e : ℕ) else 0) = 1 := by
  rw [rows,asSet_eq] at hp
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hp
  exact (rogue_on hS).2.2

private lemma saved {m : Pattern} (hm : labelDegree m = 6) :
    rows m ⊆ frozen \ surviving := by
  classical
  refine Finset.subset_sdiff.mpr ⟨fun _ h ↦ (in_rows hm h).1, Finset.disjoint_left.mpr ?_⟩
  intro p hp hv
  have hh : compatible p := (Finset.mem_filter.mp hv).2
  have h := hh.2.1.1 0
  rw [axis_pin hp] at h
  exact (by decide : ¬ Even (1:ℕ)) h

/-- Both baseline tests decrease by more than thirty times the entire
uncredited allowance. The removed rows have exactly zero actual cost. -/
theorem pruning_gain :
    degreeCost surviving + 0.009 ≤ degreeCost leftPairs ∧
    neighborCost surviving + 0.009 ≤ neighborCost leftPairs := by
  classical
  rw [← frozen_eq]
  obtain ⟨m,_,hm,hw,hp⟩ := listed_six_floor
  have h := debit_floor _ m hm hw hp (saved hm)
  have hs : surviving ⊆ frozen := Finset.filter_subset _ _
  constructor
  · refine (add_le_add (le_refl _) h.1).trans ?_
    rw [directed,directed,directed,add_comm,Finset.sum_sdiff hs]
  · refine (add_le_add (le_refl _) h.2).trans ?_
    rw [with_weights,with_weights,with_weights,add_comm,Finset.sum_sdiff hs]

/-- Ordered geometry is kept together with its reverse. The indices are
total spin, size of the common support, and label distance. -/
def stratum (p : Pattern × Pattern) : ℕ × ℕ × ℕ :=
  (labelDegree p.1 + labelDegree p.2, (support p.1 ∩ support p.2).card, labelDistance p.1 p.2)

def part (k : ℕ × ℕ × ℕ) := surviving.filter fun p ↦ stratum p = k

private lemma reverse_part (k) (p) (h : p ∈ part k) : p.swap ∈ part k := by
  have hs : p ∈ surviving ∧ stratum p = k := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨swap_surviving _ hs.1,Eq.trans ?_ hs.2⟩
  change (labelDegree p.2 + labelDegree p.1, (support p.2 ∩ support p.1).card,
      labelDistance p.2 p.1) = stratum p
  have he : labelDistance p.2 p.1 = labelDistance p.1 p.2 :=
    Finset.sum_congr rfl fun _ _ ↦ Nat.dist_comm _ _
  rw [he,add_comm,Finset.inter_comm]
  rfl

/-- The geometric mean estimate also works if a temporal eigenvalue vanishes. -/
def geometric (R : Finset (Pattern × Pattern)) : ℝ :=
  ∑ p ∈ R, Real.sqrt (actualCell p.1 p.1 * actualCell p.2 p.2)

def priceByClass : ℝ := ∑ k ∈ surviving.image stratum,
  min (geometric (part k)) (min (degreeCost (part k)) (neighborCost (part k)))

theorem classified :
    remaining = ∑ k ∈ surviving.image stratum, ∑ p ∈ part k, actualCell p.1 p.2 := by
  rw [surviving_exact]
  exact (Finset.sum_fiberwise_of_maps_to (s := surviving) (t := surviving.image stratum)
    (g := stratum) (fun _ h ↦ Finset.mem_image_of_mem stratum h)
    (fun p ↦ actualCell p.1 p.2)).symm

theorem classified_bound : remaining ≤ priceByClass := by
  rw [classified]
  refine Finset.sum_le_sum fun k _ ↦ le_min ?_
    (le_min (price _ (reverse_part k)) (ordered_price _ (reverse_part k)))
  exact Finset.sum_le_sum fun p _ ↦ (Real.le_sqrt_of_sq_le (gram_cell p.1 p.2))

theorem surviving_balance :
    remaining + (∑ p ∈ surviving, separation p.1 p.2) = neighborCost surviving := by
  rw [surviving_exact]
  exact ordered_balance _ swap_surviving

set_option maxHeartbeats 1200000 in
-- Both square credits and the four-period denominator remain available.
theorem signed_rows :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 +
       1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (∑ p ∈ surviving, separation p.1 p.2) ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (neighborCost surviving - 0.000286517041) := by
  rw [← surviving_balance,add_sub_right_comm remaining _ _,
    mul_add (1.401 * (vacuum ^ 2 * sliceTotal ^ 4))]
  exact add_le_add joint_after_exchange le_rfl

theorem endpoint_of_class_price (h : priceByClass ≤ 0.000286517041) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_remaining (classified_bound.trans h)

end
end Aperanton.WilsonHaarContraction4D.DirectedRows
