import Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D

/-!
# Choosing the two sets of refreshed links on each ordered Wilson cell

The candidates are subsets of the two actual supports after excluding
the opposite support. The graph is defined by the periodic face map.
The two conditional means use the same held field. Each price is for
one ordered assignment pair, regardless of how many subsets realize it.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.RefreshChoice
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.WilsonHaarContraction4D.SeparatedPanel
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree plaqLinks3D)
open Aperanton.RunsOfAWalk4D (Apart)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList listInt)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.LevelAtMostHalfTheTilt4D (level_line_second integral_square_le_second)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (su2_integral_condList_walk_sq_le_of_square_mean)
open private plane_ct plane_pos compare_sp physical_col from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private low_face from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private read_ct sixAt eightAt six_valid valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private lo hi link_transfer positive_variance from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private blockMean block_ct conditional_on fits twice_on transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open Aperanton.LengthsSixAndEightPaid4D (spec_of_mem_descsK spec_of_mem_filter descsK)
open Aperanton.CyclesEightOnTheTorus4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11
local notation "χ" => charPlaq SU2Group su2FundRep

open scoped Classical in
def candidates (m n : Pattern) :=
  ((support m \ support n).powerset ×ˢ (support n \ support m).powerset).filter
    fun ab ↦ MutuallyFree (ab.1 ∪ ab.2)

private lemma in_walk {d : Desc} {a : E} :
    a ∈ support (J d) ↔ a ∈ (walkD d).map Prod.fst := by
  rw [support_J]
  exact List.mem_toFinset

private lemma separated_union (A B : Finset E)
    (hd : ∀ a ∈ A, a ∉ B) :
    MutuallyFree (A ∪ B) ↔ MutuallyFree A ∧ MutuallyFree B ∧ Apart A.toList B.toList := by
  constructor
  · intro h
    refine ⟨fun q i j hi hj ↦ h q i j (Finset.mem_union_left _ hi)
      (Finset.mem_union_left _ hj),fun q i j hi hj ↦ h q i j
      (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj),?_,?_⟩
    · simpa only [Finset.mem_toList] using hd
    intro q i j hi hj
    have ha := Finset.mem_toList.mp hi
    have hb := Finset.mem_toList.mp hj
    have he := h q i j (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
    exact hd _ ha (he.symm ▸ hb)
  rintro ⟨hA,hB,h⟩ q i j hi hj
  rcases Finset.mem_union.mp hi with ha|ha <;> rcases Finset.mem_union.mp hj with hb|hb
  · exact hA q i j ha hb
  · exact False.elim (h.2 q i j (Finset.mem_toList.mpr ha) (Finset.mem_toList.mpr hb))
  · exact False.elim (h.2 q j i (Finset.mem_toList.mpr hb) (Finset.mem_toList.mpr ha))
  · exact hB q i j ha hb

private lemma eligible {d e : Desc} {A B : Finset E} :
    (A, B) ∈ candidates (J d) (J e) ↔
      (∀ a ∈ A, a ∈ (walkD d).map Prod.fst) ∧ (∀ b ∈ B, b ∈ (walkD e).map Prod.fst) ∧
      MutuallyFree A ∧ MutuallyFree B ∧ fits d e A B := by
  classical
  simp only [candidates,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    have hd : ∀ a ∈ A, a ∉ B :=
      fun a h k ↦ (Finset.mem_sdiff.mp (ha h)).2 (Finset.mem_sdiff.mp (hb k)).1
    obtain ⟨hA,hB,h⟩ := (separated_union A B hd).mp hc
    exact ⟨fun _ t ↦ in_walk.mp (Finset.mem_sdiff.mp (ha t)).1,
      fun _ t ↦ in_walk.mp (Finset.mem_sdiff.mp (hb t)).1,hA,hB,h,
      fun _ t u ↦ (Finset.mem_sdiff.mp (ha t)).2 (in_walk.mpr u),
      fun _ t u ↦ (Finset.mem_sdiff.mp (hb t)).2 (in_walk.mpr u)⟩
  rintro ⟨ha,hb,hA,hB,h,u,v⟩
  exact ⟨⟨fun a t ↦ Finset.mem_sdiff.mpr ⟨in_walk.mpr (ha a t),fun z ↦ u a t (in_walk.mp z)⟩,
    fun a t ↦ Finset.mem_sdiff.mpr ⟨in_walk.mpr (hb a t),fun z ↦ v a t (in_walk.mp z)⟩⟩,
    (separated_union A B (fun a t k ↦ u a t (hb a k))).mpr ⟨hA,hB,h⟩⟩

open Aperanton.CentreFluxSU2Sectors4D
  (su2NegOne_mem_center su2NegOne_mul_self charPlaq_negOne_mul charPlaq_one)
open Aperanton.SquareOfTheSlice4D (plaqLinks3D_ne)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
  (plaquetteHolonomy3D_eq_plaqLinks3D plaquetteHolonomy3D_update_of_forall_ne)
open Aperanton.TwoLinksOfASquare4D (eq_of_two_common_links)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
local notation "P" => Plaquette3D Λ

def face (p : P) (X : Ω) : ℝ := faceTwelve (endpoint * sqChar p X)

private lemma inj (p : P) : Function.Injective (plaqLinks3D p) :=
  fun _ _ h ↦ Classical.byContradiction fun hn ↦ plaqLinks3D_ne (fun _ ↦ dvd_mul_right 2 2) p hn h

private lemma flat (p : P) (i : Fin 4) (X : Ω) :
    ∃ u : SU2Group, plaquetteHolonomy3D (Function.update X (plaqLinks3D p i) u) p = 1 := by
  let a := X (plaqLinks3D p 0)
  let b := X (plaqLinks3D p 1)
  let c := X (plaqLinks3D p 2)
  let d := X (plaqLinks3D p 3)
  fin_cases i
  · refine ⟨d * c * b⁻¹, ?_⟩
    simp [plaquetteHolonomy3D_eq_plaqLinks3D, (inj p).eq_iff, b,c,d]
  · refine ⟨a⁻¹ * d * c, ?_⟩
    simp [plaquetteHolonomy3D_eq_plaqLinks3D, (inj p).eq_iff, a,c,d]
    group
  · refine ⟨d⁻¹ * a * b, ?_⟩
    simp [plaquetteHolonomy3D_eq_plaqLinks3D, (inj p).eq_iff, a,b,d]
  · refine ⟨a * b * c⁻¹, ?_⟩
    simp [plaquetteHolonomy3D_eq_plaqLinks3D, (inj p).eq_iff, a,b,c]


def twistAt (a : E) (X : Ω) := Function.update X a (su2NegOne * X a)

private lemma central (x y : SU2Group) : x * (su2NegOne * y) = su2NegOne * (x*y) := by
  rw [← mul_assoc,Subgroup.mem_center_iff.mp su2NegOne_mem_center x,mul_assoc]

private lemma flip_hol (p : P) (i : Fin 4) (X : Ω) :
    plaquetteHolonomy3D (twistAt (plaqLinks3D p i) X) p = su2NegOne * plaquetteHolonomy3D X p := by
  have hi : su2NegOne⁻¹ = su2NegOne := inv_eq_of_mul_eq_one_right su2NegOne_mul_self
  have hc (x : SU2Group) : x * su2NegOne = su2NegOne * x :=
    Subgroup.mem_center_iff.mp su2NegOne_mem_center x
  fin_cases i <;>
    simp [twistAt,plaquetteHolonomy3D_eq_plaqLinks3D,(inj p).eq_iff,
      mul_inv_rev,hi, mul_assoc,central,hc]

private lemma unchanged (p : P) (a : E) (h : ∀ k, plaqLinks3D p k ≠ a) (X : Ω) :
    face p (twistAt a X) = face p X := by
  unfold face sqChar twistAt
  rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ h]

private lemma other (p : P) {i j : Fin 4} (hij : i ≠ j) (q : P) (hq : q ≠ p) (X : Ω) :
    let a := plaqLinks3D p i
    let b := plaqLinks3D p j
    face q X * face q (twistAt a (twistAt b X)) =
      face q (twistAt a X) * face q (twistAt b X) := by
  dsimp only
  by_cases h : ∀ k, plaqLinks3D q k ≠ plaqLinks3D p i
  · rw [unchanged _ _ h,unchanged _ _ h]
  push Not at h
  obtain ⟨k,hk⟩ := h
  have hb : ∀ l, plaqLinks3D q l ≠ plaqLinks3D p j :=
    fun _ hl ↦ hq (eq_of_two_common_links (fun _ ↦ by decide) hij hk hl)
  have hc : twistAt (plaqLinks3D p i) (twistAt (plaqLinks3D p j) X) =
      twistAt (plaqLinks3D p j) (twistAt (plaqLinks3D p i) X) := by
    have hne := (inj p).ne hij
    unfold twistAt
    rw [Function.update_of_ne hne,Function.update_of_ne hne.symm, Function.update_comm hne.symm]
  rw [hc,unchanged _ _ hb,unchanged _ _ hb, mul_comm]

/-- Product over any chosen faces, with one common link field. -/
def factors (S : Finset P) (X : Ω) := ∏ p ∈ S, face p X

theorem factors_pos (S : Finset P) (X : Ω) : 0 < factors S X :=
  Finset.prod_pos fun p _ ↦ lt_of_lt_of_le (by norm_num) (low_face X p)

set_option maxHeartbeats 2000000 in
-- Evaluate the two factorial polynomials exactly at the endpoint.
private lemma factor_ratio :
    7 * faceTwelve (endpoint * (-2)) < faceTwelve (endpoint * 2) := by
  norm_num [endpoint, faceTwelve, Finset.sum_range_succ, Nat.factorial]

private lemma quotient (S : Finset P) (p : P) (hp : p ∈ S)
    {i j : Fin 4} (hij : i ≠ j) (X : Ω) (h : plaquetteHolonomy3D X p = 1) :
    let a := plaqLinks3D p i
    let b := plaqLinks3D p j
    49 * (factors S (twistAt a X) * factors S (twistAt b X)) <
      factors S X * factors S (twistAt a (twistAt b X)) := by
  let a := plaqLinks3D p i
  let b := plaqLinks3D p j
  have hout : factors (S.erase p) X * factors (S.erase p) (twistAt a (twistAt b X)) =
      factors (S.erase p) (twistAt a X) * factors (S.erase p) (twistAt b X) := by
    unfold factors
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q hq ↦ other p hij q (Finset.mem_erase.mp hq).1 X
  have ha : 49 * (face p (twistAt a X) * face p (twistAt b X)) <
      face p X * face p (twistAt a (twistAt b X)) := by
    have hv : 0 < face p (twistAt a X) := lt_of_lt_of_le (by norm_num) (low_face _ p)
    simp only [face, sqChar, a, b, flip_hol, h, charPlaq_negOne_mul, charPlaq_one,
      neg_neg] at hv ⊢
    nlinarith only [factor_ratio, hv]
  have he (V : Ω) : factors S V = face p V * factors (S.erase p) V :=
    (Finset.mul_prod_erase _ (fun q ↦ face q V) hp).symm
  have c := mul_lt_mul_of_pos_right ha
    (mul_pos (factors_pos (S.erase p) (twistAt a X)) (factors_pos (S.erase p) (twistAt b X)))
  change 49 * (factors S (twistAt a X) * factors S (twistAt b X)) <
    factors S X * factors S (twistAt a (twistAt b X))
  rw [he (twistAt a X),he (twistAt b X),he X,he (twistAt a (twistAt b X))]
  rw [mul_mul_mul_comm (face _ _) (factors _ _),mul_mul_mul_comm (face p X) (factors _ _),hout,
    ← mul_assoc]
  exact c

open scoped Classical in
/-- These are precisely the crossing factors. The exterior enters
through the same field as both sets of refreshed links. -/
def cross (A B : Finset E) := Finset.univ.filter fun p : P ↦
  (∃ i, plaqLinks3D p i ∈ A) ∧ (∃ j, plaqLinks3D p j ∈ B)

def agrees (A : Finset E) (V X : Ω) := ∀ e ∉ A, X e = V e

theorem four_fields (A B : Finset E) (hd : Disjoint A B)
    (h : (cross A B).Nonempty) (V : Ω) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ X : Ω, agrees (A ∪ B) V X ∧
      49 * (factors (cross A B) (twistAt a X) * factors (cross A B) (twistAt b X)) <
        factors (cross A B) X * factors (cross A B) (twistAt a (twistAt b X)) ∧
      49 * (spatial (twistAt a X) * spatial (twistAt b X)) <
        spatial X * spatial (twistAt a (twistAt b X)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (Finset.mem_filter.mp hp).2
  have hij : i ≠ j := fun e ↦ Finset.disjoint_left.mp hd hi (e.symm ▸ hj)
  obtain ⟨u,hu⟩ := flat p i V
  refine ⟨_,hi,_,hj,_,?_,quotient _ _ hp hij _ hu,
    quotient Finset.univ p (Finset.mem_univ _) hij _ hu⟩
  intro e he
  have hn : e ≠ plaqLinks3D p i := fun heq ↦ he (heq.symm ▸ Finset.mem_union_left _ hi)
  exact Function.update_of_ne hn _ _

theorem kernel_price {L : ℝ} (hl : 49 < L) :
    3 < (2 : ℝ) * 2 * ((Real.sqrt L - 1) / (Real.sqrt L + 1)) := by
  have h : 7 < Real.sqrt L := by
    nlinarith only [hl,Real.sq_sqrt (show 0 ≤ L by linarith),Real.sqrt_nonneg L]
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ (by linarith : 0 < Real.sqrt L + 1)).mpr (by linarith)

/-- No choice of positive common normalizer can reduce this uniform
cross-ratio bound. The inequality is needed only on rectangles made
by changing one refreshed link in each block. -/
theorem cost_floor (A B : Finset E) (hd : Disjoint A B)
    (h : (cross A B).Nonempty) (V : Ω) (L Z : ℝ) (hz : 0 < Z)
    (hu : ∀ a ∈ A, ∀ b ∈ B, ∀ X, agrees (A ∪ B) V X →
      (spatial X / Z) * (spatial (twistAt a (twistAt b X)) / Z) ≤
        L * ((spatial (twistAt a X) / Z) * (spatial (twistAt b X) / Z))) :
    49 < L ∧ 3 < (2 : ℝ) * 2 * ((Real.sqrt L - 1) / (Real.sqrt L + 1)) := by
  obtain ⟨a,ha,b,hb,X,hx,_,ht⟩ := four_fields A B hd h V
  have hi := hu a ha b hb X hx
  rw [div_mul_div_comm,div_mul_div_comm,← mul_div_assoc,div_le_div_iff_of_pos_right
    (mul_pos hz hz)] at hi
  have he := lt_of_mul_lt_mul_right (ht.trans_le hi)
    (mul_pos (compare_sp _).1 (compare_sp _).1).le
  exact ⟨he,kernel_price he⟩

theorem candidate_swap {m n : Pattern} {A B : Finset E} (h : (A, B) ∈ candidates m n) :
    (B, A) ∈ candidates n m := by
  classical
  obtain ⟨hs,hf⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,?_⟩
  change MutuallyFree (B ∪ A)
  rw [Finset.union_comm]
  exact hf


open Aperanton.SquareOfTheSlice4D (integral_condList listInt_pos)
open private cInt sp_ct physical_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

def zBlock (l : List E) (V : Ω) := listInt SU2Group l spatial V

def moment (l : List E) (f : Ω → ℝ) (V : Ω) :=
  listInt SU2Group l (fun U ↦ f U * spatial U) V

def inner (l : List E) (f g : Ω → ℝ) (V : Ω) :=
  (zBlock l V * moment l (fun U ↦ f U * g U) V - moment l f V * moment l g V) /
    zBlock l V ^ 2

theorem zBlock_pos (l : List E) (V : Ω) : 0 < zBlock l V :=
  listInt_pos SU2Group l sp_ct.1 (fun X ↦ (compare_sp X).1) V

local notation "Μ" => condList SU2Group endpointPlane

theorem inner_eq (l : List E) (f g : Ω → ℝ) (V : Ω) :
    inner l f g V = Μ l (fun X ↦ f X * g X) V - Μ l f V * Μ l g V := by
  change inner l f g V =
    moment l (fun X ↦ f X * g X) V / zBlock l V -
    moment l f V / zBlock l V * (moment l g V / zBlock l V)
  have hz := (zBlock_pos l V).ne'
  unfold inner
  field_simp


def signedRead (l : List E) (f g : Ω → ℝ) :=
  (∫ V, inner l f g V * spatial V ∂μ₃) / sliceTotal +
    ∫ V, source (Μ l f) V * Μ l g V ∂μ₃

private lemma preserve (l : List E) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ X, f X * spatial X ∂μ₃) = ∫ X, Μ l f X * spatial X ∂μ₃ := by
  have h := integral_condList SU2Group plane_ct plane_pos l hf
    (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h
  exact h

set_option maxHeartbeats 1200000 in
-- Keep the two signed parts under the common outer integral before squaring.
theorem signed_read (l : List E) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ X, source f X * g X ∂μ₃) = signedRead l f g := by
  have hf' : Continuous (Μ l f) := continuous_condList SU2Group plane_ct plane_pos l hf
  have hg' : Continuous (Μ l g) := continuous_condList SU2Group plane_ct plane_pos l hg
  have hp : Continuous (Μ l (fun X ↦ f X * g X)) :=
    continuous_condList SU2Group plane_ct plane_pos l (hf.mul hg)
  have hi : Integrable (fun X ↦ Μ l (fun Y ↦ f Y * g Y) X * spatial X) μ₃ :=
    cInt _ (hp.mul sp_ct.1)
  have hj : Integrable (fun X ↦ Μ l f X * Μ l g X * spatial X) μ₃ :=
    cInt _ ((hf'.mul hg').mul sp_ct.1)
  unfold signedRead
  rw [spatial_center _ _ hf hg,spatial_center _ _ hf' hg']
  simp_rw [inner_eq,sub_mul]
  rw [integral_sub hi hj]
  let z := ∫ X, spatial X ∂μ₃
  let s := fun u : Ω → ℝ ↦ ∫ X, u X * spatial X ∂μ₃
  change (z * s (fun X ↦ f X * g X) - s f * s g) / z ^ 2 =
    (s (Μ l (fun X ↦ f X * g X)) - s (fun X ↦ Μ l f X * Μ l g X)) / z +
    (z * s (fun X ↦ Μ l f X * Μ l g X) - s (Μ l f) * s (Μ l g)) / z ^ 2
  have a : s f = s (Μ l f) := preserve l hf
  have b : s g = s (Μ l g) := preserve l hg
  have c : s (fun X ↦ f X * g X) = s (Μ l (fun X ↦ f X * g X)) := preserve l (hf.mul hg)
  rw [a,b,c]
  have hz : 0 < z := common_probability.1
  field_simp
  ring

set_option maxHeartbeats 3700000 in
-- The spatial covariance is evaluated on two independently projected columns.
/-- An arbitrary common refreshed block per ordered row, including
repeated spins and the rows on which the two tests are coupled. -/
theorem grouped_exact (R : Finset (Pattern × Pattern)) (l : List E) :
    (∑ p ∈ R, actualCell p.1 p.2) =
      ∑ p ∈ R, assignmentWeight p.1 * assignmentWeight p.2 *
        ∫ Z, ∫ T, signedRead l (physicalBlock p.1 Z) (physicalBlock p.2 T) ^ 2 ∂μ₃ ∂μ₃ := by
  have h (m n : Pattern) (Z T : Ω) := signed_read l (physical_col m Z) (physical_col n T)
  simp_rw [actualCell,h]

private lemma listed_witness {m : Pattern} (hm : m ∈ listedCycles) :
    ∃ d : Desc, m = J d ∧ goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧
      2 ≤ d.fr.length := by
  have get (l : List Desc) (k n : ℕ) (hk : 2 ≤ k)
      (hg : ∀ d ∈ l, valid d n k) (h : m ∈ keys l) :
      ∃ d : Desc, m = J d ∧ goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧
        2 ≤ d.fr.length := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨a,b,_,c⟩ := hg d hd
    exact ⟨d,rfl,a,b,by omega⟩
  simp only [listedCycles,Finset.mem_union] at hm
  rcases hm with ((((a|a)|a)|a)|a)|a
  · exact get _ 2 6 (by decide) (six_valid 2) a
  · exact get _ 3 6 (by decide) (six_valid 3) a
  · exact get _ 4 6 (by decide) (six_valid 4) a
  · exact get (eightAt 3) 3 8 (by decide) (fun _ h ↦ spec_of_mem_filter h) a
  · refine get (eightAt 4 ++ descsK) 4 8 (by decide) ?_ a
    intro d h
    rcases List.mem_append.mp h with h|h
    · exact spec_of_mem_filter h
    · exact spec_of_mem_descsK h
  · exact get (eightAt 5) 5 8 (by decide) (fun _ h ↦ spec_of_mem_filter h) a

def estimate (k : ℕ) : ℝ :=
  if k = 0 then secondPrice 2 else if k = 4 then 0.06711 else
    1.0000002 ^ 2 * (4 * (0 + 2 * ((654 / 1000) ^ (2 * k - 2) / 2) * endpoint *
      (6353 / 10000))) + 0.000009

set_option maxHeartbeats 1500000 in
-- Compare the full polynomial integral and its normalization once per projection.
private lemma energy {d : Desc} (hg : goodD d = true) (hl : 2 ≤ d.fr.length)
    {A : Finset E} (h : MutuallyFree A) (hs : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst) :
    sliceVariance (blockMean d A) ≤ estimate A.card := by
  unfold estimate
  split
  · rename_i hz
    have he : blockMean d A = readWalk d := by
      rw [Finset.card_eq_zero.mp hz]
      funext V
      change condList SU2Group endpointPlane (∅ : Finset E).toList (readWalk d) V = _
      rw [Finset.toList_empty]
      change readWalk d V * spatial V / spatial V = readWalk d V
      exact mul_div_cancel_right₀ _ (compare_sp V).1.ne'
    rw [he]
    refine (walk_variance hg).2.trans ?_
    unfold secondPrice
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  rename_i hp
  split
  · rename_i h4
    exact walk_energy _ (nodup_links_walkD hg) A h4 h hs _
      (Finset.nodup_toList _) (fun _ t ↦ Finset.mem_toList.mpr t)
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ ⟨2,rfl⟩
  have hc := read_ct d
  have hβ : 0 ≤ (endpoint : ℝ) := by norm_num [endpoint]
  have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
  refine transfer_bound (by positivity)
    (continuous_condList SU2Group
      (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
      (fun _ _ ↦ Real.exp_pos _) A.toList hc)
    (block_ct d A) (link_transfer _ (Finset.nodup_toList A) hc (fun V ↦ ?_)) ?_
  · simpa [readWalk] using abs_charPlaq_le_dim SU2Group su2FundRep
      (Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D.walkVal (walkD d) V)
  exact su2_integral_condList_walk_sq_le_of_square_mean hM hβ h hne
    (nodup_links_walkD hg) hs A.toList (fun _ t ↦ Finset.mem_toList.mpr t)
    (a := 0) (b := (654 / 1000) ^ (2 * A.card - 2) / 2) (π := 6353 / 10000)
    (by positivity) (by norm_num) (level_line_second (Nat.pos_of_ne_zero hp) hi)
    (fun p ↦ integral_square_le_second hM (fun _ ↦ by decide) lo hi p)

theorem empty_choice (m n : Pattern) : (∅, ∅) ∈ candidates m n := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,?_⟩
  intro p i j hi
  simp at hi

def cost (ab : Finset E × Finset E) := estimate ab.1.card * estimate ab.2.card

def best (m n : Pattern) :=
  (candidates m n).inf' ⟨_,empty_choice m n⟩ cost

theorem best_le {m n : Pattern} {ab : Finset E × Finset E} (h : ab ∈ candidates m n) :
    best m n ≤ cost ab :=
  Finset.inf'_le _ h

theorem covers {d e : Desc} {A B : Finset E} (h : (A, B) ∈ candidates (J d) (J e)) (V : Ω) :
    let C := fun g ↦ condList SU2Group endpointPlane (A.toList ++ B.toList) g V
    C (fun X ↦ readWalk d X * readWalk e X) = C (readWalk d) * C (readWalk e) :=
  sub_eq_zero.mp (conditional_on (eligible.mp h).2.2.2.2 V).2.2

def bestPrice (m n : Pattern) :=
  fundamental ^ labelDegree m * fundamental ^ labelDegree n * best m n

theorem price_le {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    actualCell m n ≤ bestPrice m n := by
  obtain ⟨d,rfl,gd,sd,ld⟩ := listed_witness hm
  obtain ⟨e,rfl,ge,se,le⟩ := listed_witness hn
  rw [walk_cell gd ge sd se,bestPrice,walk_degree gd,walk_degree ge]
  have hu := (show 0 ≤ fundamental by linarith only [fundamental_window.1])
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hu _) (pow_nonneg hu _))
  unfold best
  refine Finset.le_inf' ⟨_,empty_choice (J d) (J e)⟩ _ ?_
  intro ab hab
  obtain ⟨A,B⟩ := ab
  obtain ⟨ha,hb,hA,hB,h⟩ := eligible.mp hab
  rw [twice_on h]
  refine (signed_spatial_cauchy (block_ct d A) (block_ct e B)).trans ?_
  have he := energy gd ld hA ha
  exact mul_le_mul he (energy ge le hB hb) (positive_variance (block_ct e B))
    ((positive_variance (block_ct d A)).trans he)

theorem empty_cheaper {L : ℝ} (hl : 49 < L) (m n : Pattern) (t : ℝ) (ht : 0 ≤ t) :
    best m n < ((2 : ℝ) * 2 * ((Real.sqrt L - 1) / (Real.sqrt L + 1)) + t) ^ 2 := by
  refine lt_of_le_of_lt (best_le (empty_choice m n)) (lt_trans (b := (3 : ℝ) ^ 2) ?_ ?_)
  · norm_num [cost,estimate,secondPrice]
  exact pow_lt_pow_left₀ (by linarith only [kernel_price hl,ht]) (by norm_num) (by decide)

open scoped Classical in
def chosen := rest.filter fun p ↦ p.1 ∈ listedCycles ∧ p.2 ∈ listedCycles

theorem chosen_swap {p : Pattern × Pattern} (h : p ∈ chosen) : p.swap ∈ chosen := by
  classical
  obtain ⟨hs,ha,hb⟩ := Finset.mem_filter.mp h
  obtain ⟨ht,hu⟩ := Finset.mem_sdiff.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨swap_surviving p ht,fun hv ↦ hu (double_swap hv)⟩,hb,ha⟩

def untouched := rest \ chosen

def envelope := (∑ p ∈ untouched, actualCell p.1 p.2) + ∑ p ∈ chosen, bestPrice p.1 p.2

theorem ledger :
    restCharge + (∑ p ∈ chosen, (bestPrice p.1 p.2 - actualCell p.1 p.2)) = envelope := by
  have h : chosen ⊆ rest := Finset.filter_subset _ _
  have hx : (∑ p ∈ untouched, actualCell p.1 p.2) + ∑ p ∈ chosen, actualCell p.1 p.2 =
      restCharge := Finset.sum_sdiff h
  rw [← hx, Finset.sum_sub_distrib,envelope]
  ring

theorem signed_minimum :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm) ^ 2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (envelope - 0.000229365971) := by
  have h : restCharge ≤ envelope := by
    rw [← ledger]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun p hp ↦ ?_)
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hp).2
    exact sub_nonneg.mpr (price_le a b)
  exact signed_after_two_means.trans (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
    (by positivity))

end
end Aperanton.WilsonHaarContraction4D.RefreshChoice
