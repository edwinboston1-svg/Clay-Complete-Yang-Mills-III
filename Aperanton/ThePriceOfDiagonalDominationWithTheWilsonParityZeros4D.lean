import Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D

/-!
# What a diagonal comparison can pay on the actual ordered Wilson mask

We test the positive semidefinite inequality itself on indicators of
cut-signature classes. All zero multipliers from the separate-sector
selection rules and the repeated-label deletions vanish on these tests.
The cost floor uses true polynomial-law variances on 1152 distinct rows.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.DiagonalTests
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.SliceRulesAtTheSecondWindow4D
  (su2_integral_walk_sq_ge_second su2_abs_integral_walk_le_second)
open Aperanton.CutLayerLessTheFourLinkWalks4D (lnLinks ln_links_ne sqLinks)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)
open private touches one_incident cInt sp_ct expSpatial compare_sp
  fluctuation rootDensity_sq fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private forced_loop active from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private odd_cut_filter four_walk_size keep from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open private read_ct sixAt six_valid valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private support_J binary_changes loss_count shape from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private needed required left_mem from
  Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D

noncomputable section

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11

private lemma price_square {b X Y Z : ℝ} (hz : 0 ≤ Z)
    (hy : (1 - 3 * (3345 / 10000 : ℝ) ^ 4) * Z ≤ Y)
    (hx : |X| ≤ 2 * (6526 / 10000 : ℝ) ^ 4 * Z) :
    0.83 * 1.0000002^2 * Z ≤ Y - 2*b*X + b^2*Z := by
  have h : b*X ≤ |b| * (2 * (6526 / 10000 : ℝ) ^ 4 * Z) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hp := mul_nonneg (sq_nonneg (|b| - 2 * (6526 / 10000 : ℝ) ^ 4)) hz
  rw [sub_sq,sq_abs] at hp
  linarith only [hp,hy,h,hz]

set_option maxHeartbeats 1800000 in
-- The centered square uses both spatial integral comparisons.
/-- The lower bound is uniform in the centering constant. -/
theorem four_free {d : Desc} (hd : goodD d = true) (hf : d.fr.length = 4) (b : ℝ) :
    0.83 ≤ ∫ X, density X * (readWalk d X - b)^2 ∂μ₃ := by
  have a := su2_integral_walk_sq_ge_second (M := Λ) (fun _ ↦ by decide)
    (β := endpoint) (by norm_num [endpoint]) (by norm_num [endpoint])
    (mutuallyFree_freeD hd) (g := walkD d) ((nodup_links_walkD hd).filter _)
    (fun _ he ↦ freeD_subset he) (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  have c := su2_abs_integral_walk_le_second (M := Λ) (fun _ ↦ by decide)
    (β := endpoint) (by norm_num [endpoint]) (by norm_num [endpoint])
    (mutuallyFree_freeD hd) (g := walkD d) ((nodup_links_walkD hd).filter _)
    (fun _ he ↦ freeD_subset he) (Φ := fun _ ↦ 1) continuous_const
    (fun _ _ _ _ ↦ rfl)
  simp only [one_mul,mul_one,card_freeD hd,hf,abs_one] at a c
  let Z := ∫ V, expSpatial V ∂μ₃
  change (1 - 3 * (3345 / 10000 : ℝ) ^ 4) * Z ≤ ∫ X, readWalk d X^2 * expSpatial X ∂μ₃ at a
  change |∫ X, readWalk d X * expSpatial X ∂μ₃| ≤ 2 * (6526 / 10000 : ℝ) ^ 4 * Z at c
  have h₁ : sliceTotal ≤ 1.0000002 * Z := by
    unfold sliceTotal Z
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.1) (cInt _ (continuous_const.mul sp_ct.2))
      fun X ↦ (compare_sp X).2.1
  have hs : 0 < sliceTotal := common_probability.1
  have hz : 0 ≤ Z := by linarith only [hs,h₁]
  have h := read_ct d
  have hc : Continuous (fun X ↦ (readWalk d X - b)^2) := (h.sub continuous_const).pow 2
  have h₂ : 0.83 * 1.0000002^2 * Z ≤
      ∫ X, (readWalk d X - b)^2 * expSpatial X ∂μ₃ := by
    have he (X) : (readWalk d X - b)^2 * expSpatial X =
        (readWalk d X ^ 2 * expSpatial X - 2*b*(readWalk d X * expSpatial X)) +
          b^2 * expSpatial X := by ring
    have i : Integrable (fun X ↦ readWalk d X ^ 2 * expSpatial X) μ₃ :=
      cInt μ₃ ((h.pow 2).mul sp_ct.2)
    have j : Integrable (fun X ↦ 2*b*(readWalk d X * expSpatial X)) μ₃ :=
      (cInt μ₃ (h.mul sp_ct.2)).const_mul (2*b)
    have ij : Integrable (fun X ↦ readWalk d X ^ 2 * expSpatial X -
        2*b*(readWalk d X * expSpatial X)) μ₃ := i.sub j
    simp_rw [he]
    rw [integral_add ij ((cInt μ₃ sp_ct.2).const_mul _),integral_sub i j,
      integral_const_mul,integral_const_mul]
    exact price_square hz a c
  have h₃ : (∫ X, (readWalk d X - b)^2 * expSpatial X ∂μ₃) ≤
      1.0000002 * (∫ X, spatial X * (readWalk d X - b)^2 ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono (cInt _ (hc.mul sp_ct.2))
      (cInt _ (continuous_const.mul (sp_ct.1.mul hc))) fun X ↦ ?_
    rw [← mul_assoc, mul_comm ((readWalk d X - b)^2)]
    exact mul_le_mul_of_nonneg_right (compare_sp X).2.2 (sq_nonneg _)
  simp only [density,div_mul_eq_mul_div,integral_div]
  refine (le_div_iff₀ hs).mpr ?_
  linarith only [h₁,h₂,h₃]

def panel := keys (sixAt 4)

theorem panel_size : panel.card = 1152 := by
  have ph : descsH.Pairwise fun a b ↦
      Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD a) ≠
        Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD b) :=
    (List.pairwise_append.mp (List.pairwise_append.mp descs_pairwise).2.1).2.1
  have hn : ((sixAt 4).map (descChoice 11)).Nodup := by
    change ((sixAt 4).map (descChoice 11)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine (ph.filter _).imp ?_
    intro d e h hde
    apply h
    have hx := congrArg support hde
    rw [support_J,support_J] at hx
    exact hx
  rw [panel,keys,List.toFinset_card_of_nodup hn,List.length_map]
  exact count_descsH_four

theorem panel_member {m : Pattern} (hm : m ∈ panel) :
    m ∈ listedCycles ∧ labelDegree m = 6 ∧ 0.0000000198 ≤ actualCell m m := by
  have hlist : m ∈ listedCycles := by
    unfold listedCycles
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hm)))
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,hs,hl,hf⟩ := six_valid 4 d hd
  refine ⟨hlist,(walk_degree hg).trans hl,?_⟩
  rw [walk_cell hg hg hs hs,hl]
  have h : 0.83 ≤ ∫ X, source (readWalk d) X * readWalk d X ∂μ₃ := by
    rw [← fluctuation_pair (read_ct d) (read_ct d)]
    have he (X : Ω) : fluctuation (readWalk d) X * fluctuation (readWalk d) X =
        density X * (readWalk d X - ∫ V, density V * readWalk d V ∂μ₃)^2 := by
      rw [← sq,← rootDensity_sq X,← mul_pow]
      unfold fluctuation
      ring
    simp_rw [he]
    exact four_free hg hf _
  have hp := pow_le_pow_left₀ (by norm_num) fundamental_window.1 6
  have hb := mul_self_le_mul_self (by norm_num) hp
  have hc := mul_le_mul hb (pow_le_pow_left₀ (by norm_num) h 2)
    (by norm_num) (mul_self_nonneg _)
  exact le_trans (by norm_num) hc

abbrev Signature := Fin 3 → Fin 2

def signature (m : Pattern) : Signature :=
  fun i ↦ ⟨cutCount i m % 2, Nat.mod_lt _ (by decide)⟩

def panelFiber (s : Signature) := panel.filter fun m ↦ signature m = s

private lemma viable_panel {m : Pattern} (hm : m ∈ panel) : viable m :=
  needed (m := m) (n := m) (ne_of_gt (lt_of_lt_of_le (by norm_num) (panel_member hm).2.2))

theorem same_band {s : Signature} {m n : Pattern} (hm : m ∈ panelFiber s) (hn : n ∈ panelFiber s) :
    compatible (m, n) ∧ keepPair (m, n) := by
  obtain ⟨am,bm⟩ := Finset.mem_filter.mp hm
  obtain ⟨an,bn⟩ := Finset.mem_filter.mp hn
  have vm := viable_panel am
  have vn := viable_panel an
  refine ⟨⟨vm,vn,fun i ↦ ?_⟩,fun _ _ _ _ ↦ vn.2.2.2 (panel_member an).2.1,
    fun _ _ _ _ ↦ vm.2.2.2 (panel_member am).2.1⟩
  have e := congrArg Fin.val (congrFun (bm.trans bn.symm) i)
  change cutCount i m % 2 = cutCount i n % 2 at e
  change Even (cutCount i m + cutCount i n)
  rw [Nat.even_iff]
  omega

set_option maxHeartbeats 2000000 in
-- Exchange classification from the tests alone. No hypothesis that
-- any particular off-diagonal covariance is nonzero is used here.
private lemma face_of_tests {m n : Pattern} (hc : compatible (m, n))
    (h : (oddEdges m n).card = 4) : ∃ p : Plaquette3D Λ, oddEdges m n = sqLinks p := by
  have hs : active (binary (oddEdges m n)) = oddEdges m n := binary_support _
  have hn : (active (binary (oddEdges m n))).Nonempty := by
    rw [hs,← Finset.card_pos,h]
    decide
  obtain ⟨w,hw⟩ := forced_loop (m := binary (oddEdges m n))
    (fun z e he hz ↦ by
      rw [hs] at he ⊢
      by_contra hx
      have ho := one_incident z m n e he hz fun b hb hbz ↦
        Classical.byContradiction fun hbe ↦ hx ⟨b,hb,hbe,hbz⟩
      exact (Nat.not_odd_iff_even.mpr ((hc.1.2.1 z).add (hc.2.1.2.1 z))) ho)
    hn (by rw [binary_degree,h])
  rw [hs] at hw
  have he := Finset.eq_of_subset_of_card_le hw (by rw [h,four_walk_size])
  cases w with
  | inl p => exact ⟨p,he.symm⟩
  | inr l =>
    have h₁ := odd_cut_filter m n l.1
    rw [← he] at h₁
    have h₂ :
        (∑ e ∈ lnLinks l, if e.2 = l.1 ∧ (e.1 l.1).val = 3 then (1 : ℕ) else 0) = 1 := by
      obtain ⟨a,b,c,d,e,f⟩ := ln_links_ne (lineSite l.1 l.2.1 l.2.2) l.1
      simp only [lnLinks,Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,
        Finset.mem_singleton,a,b,c,d,e,f,or_false,not_false_eq_true]
      simp only [shiftSite3D,Function.update_self,lineSite,ite_true,eq_self,true_and]
      change (if (0 : ZMod 4).val = 3 then 1 else 0) +
        ((if (0+1 : ZMod 4).val = 3 then 1 else 0) +
        ((if (0+1+1 : ZMod 4).val = 3 then 1 else 0) +
        (if (0+1+1+1 : ZMod 4).val = 3 then 1 else 0))) = (1 : ℕ)
      decide
    change (cutCount l.1 m + cutCount l.1 n) % 2 =
      (∑ e ∈ lnLinks l, if e.2 = l.1 ∧ (e.1 l.1).val = 3 then (1 : ℕ) else 0) % 2 at h₁
    rw [h₂] at h₁
    have h₂ : Even (cutCount l.1 m + cutCount l.1 n) := hc.2.2 l.1
    rw [Nat.even_iff] at h₂
    omega

private lemma support_size {m : Pattern} (hm : m ∈ panel) : (support m).card = 6 := by
  rw [← binary_degree,(shape (panel_member hm).1).1,(panel_member hm).2.1]
open scoped Classical in
/-- On one surviving signature the listed omissions are one diagonal
and at most twelve distinct face exchanges per row. -/
theorem deleted_row {s : Signature} {m : Pattern} (hm : m ∈ panelFiber s) :
    ((panelFiber s).filter (fun n ↦ (m, n) ∉ surviving)).card ≤ 13 := by
  classical
  have am := (Finset.mem_filter.mp hm).1
  have lm := (panel_member am).1
  let S := (panelFiber s).filter fun n ↦ labelDistance m n = 4
  have ex {n} (hn : n ∈ S) : exchange m n := by
    obtain ⟨hn',hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := binary_changes lm (panel_member (Finset.mem_filter.mp hn').1).1
    obtain ⟨p,hp⟩ := face_of_tests (same_band hm hn').1 (h₂.symm.trans hd)
    exact ⟨p,h₁.trans hp⟩
  have hsub : S ⊆ neighbors m := by
    intro n hn
    exact Finset.mem_filter.mpr
      ⟨(panel_member (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1,ex hn⟩
  have hcost : S.card * 2 ≤ (support m).card * 4 := by
    calc
      _ = ∑ _n ∈ S, (2 : ℕ) := by simp
      _ ≤ ∑ n ∈ S, degreeLoss m n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have h := loss_count (ex hn)
        rw [support_size am,support_size (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1] at h
        omega
      _ ≤ ∑ n ∈ neighbors m, degreeLoss m n := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := lost_incidence m
  rw [support_size am] at hcost
  have sub : (panelFiber s).filter (fun n ↦ (m, n) ∉ surviving) ⊆ insert m S := by
    intro n hn
    obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hn
    have ln := (panel_member (Finset.mem_filter.mp hb).1).1
    by_cases he : n = m
    · exact Finset.mem_insert.mpr (.inl he)
    by_cases hd : labelDistance m n = 4
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hb,hd⟩))
    obtain ⟨hc,hk⟩ := same_band hm hb
    exact False.elim (hx (Finset.mem_filter.mpr ⟨(left_mem m n).mpr
      ⟨⟨⟨⟨listed_band lm,listed_band ln⟩,fun h ↦ he h.2.symm⟩,hk⟩,
        fun h ↦ hd h.2⟩,hc⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le m S).trans (by omega))

open scoped Classical in
/-- The exact remaining ordered mask, with unit multipliers. Both
eigenvalues are already in actualCell. -/
def mask (m n : Pattern) : ℝ := if (m, n) ∈ surviving then 1 else 0

def domain := middleList 194

def majorizes (D : Pattern → ℝ) (Z : Pattern → Pattern → ℝ) : Prop :=
  ∀ x : Pattern → ℝ,
    (∑ m ∈ domain, ∑ n ∈ domain, (mask m n + Z m n) * x m * x n) ≤
    ∑ m ∈ domain, D m * (x m)^2

/-- Corrections can have arbitrary sizes and signs where the masks
proved a zero, including deleted repeated labels. -/
def viaTests (Z : Pattern → Pattern → ℝ) : Prop :=
  ∀ m ∈ domain, ∀ n ∈ domain, compatible (m, n) → keepPair (m, n) → Z m n = 0

theorem trace_zero {Z : Pattern → Pattern → ℝ} (hz : viaTests Z) :
    (∑ m ∈ domain, ∑ n ∈ domain, Z m n * actualCell m n) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
  by_cases h : actualCell m n = 0
  · rw [h,mul_zero]
  rw [hz m hm n hn (required h) ⟨keep h,keep (m := n) (n := m) (by rwa [actualCell_comm])⟩,
    zero_mul]

private lemma indicator_price (D : Pattern → ℝ) (Z : Pattern → Pattern → ℝ)
    (h : majorizes D Z) (T : Finset Pattern) (ht : T ⊆ domain) :
    (∑ m ∈ T, ∑ n ∈ T, (mask m n + Z m n)) ≤ ∑ m ∈ T, D m := by
  let x : Pattern → ℝ := fun m ↦ if m ∈ T then 1 else 0
  have hd : (∑ m ∈ domain, D m * (x m)^2) = ∑ m ∈ T, D m := by
    rw [← Finset.sum_subset ht (f := fun m ↦ D m * (x m)^2)
      (fun m _ hm ↦ by simp [x,hm])]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [x,hm]
  refine le_trans (le_of_eq ?_) ((h x).trans_eq hd)
  symm
  rw [← Finset.sum_subset ht (f := fun m ↦ ∑ n ∈ domain, (mask m n + Z m n) * x m * x n)
    (fun m _ hm ↦ by simp [x,hm])]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.sum_subset ht (f := fun n ↦ (mask m n + Z m n) * x m * x n)
    (fun n _ hn ↦ by simp [x,hn])]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [x,hm,hn]

private lemma row_mass {s : Signature} {m : Pattern} (hm : m ∈ panelFiber s) :
    ((panelFiber s).card : ℝ) - 13 ≤ ∑ n ∈ panelFiber s, mask m n := by
  classical
  have a := deleted_row hm
  have b := Finset.card_filter_add_card_filter_not (s := panelFiber s) (fun n ↦ (m, n) ∈ surviving)
  let T := (panelFiber s).filter fun n ↦ (m, n) ∈ surviving
  have ht : T ⊆ panelFiber s := Finset.filter_subset _ _
  have hsum : (∑ n ∈ panelFiber s, mask m n) = ∑ _n ∈ T, (1 : ℝ) := by
    rw [← Finset.sum_subset ht (f := mask m) (fun n hn hu ↦ by
      have he : (m, n) ∉ surviving := fun h ↦ hu (Finset.mem_filter.mpr ⟨hn,h⟩)
      exact ite_eq_right he)]
    exact Finset.sum_congr rfl fun _ hn ↦ ite_eq_left (Finset.mem_filter.mp hn).2
  rw [hsum,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hh : (panelFiber s).card ≤ T.card + 13 := by
    unfold T
    omega
  apply sub_le_iff_le_add.mpr
  exact_mod_cast hh

def sameCorrection (Z : Pattern → Pattern → ℝ) :=
  ∑ s : Signature, ∑ m ∈ panelFiber s, ∑ n ∈ panelFiber s, Z m n

private lemma grouped (f : Pattern → ℝ) :
    (∑ s : Signature, ∑ m ∈ panelFiber s, f m) = ∑ m ∈ panel, f m :=
  Finset.sum_fiberwise_of_maps_to (s := panel) (t := Finset.univ)
    (g := signature) (fun _ _ ↦ Finset.mem_univ _) f

private lemma sub_domain (s : Signature) : panelFiber s ⊆ domain :=
  fun _ hm ↦ listed_band (panel_member (Finset.mem_filter.mp hm).1).1

/-- No cut-signature census is assumed. The affine minorant below
is the tangent of k(k-13) at k=1152/8. -/
theorem panel_test (D : Pattern → ℝ) (Z : Pattern → Pattern → ℝ) (h : majorizes D Z) :
    150912 + sameCorrection Z ≤ ∑ m ∈ panel, D m := by
  have hs (s : Signature) :
      (∑ _m ∈ panelFiber s, (275 : ℝ)) - 20736 + (∑ m ∈ panelFiber s, ∑ n ∈ panelFiber s, Z m n) ≤
        ∑ m ∈ panelFiber s, D m := by
    refine le_trans ?_ (indicator_price D Z h _ (sub_domain s))
    simp_rw [Finset.sum_add_distrib]
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (Finset.sum_le_sum (s := panelFiber s) (fun m hm ↦ row_mass hm))
    simp only [Finset.sum_const, nsmul_eq_mul]
    nlinarith only [sq_nonneg (((panelFiber s).card : ℝ) - 144)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ hs s)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,grouped (fun _ ↦ 275),grouped D] at hsum
  have hc : Fintype.card Signature = 8 := by
    simp [Signature]
  norm_num [Finset.sum_const, nsmul_eq_mul,Finset.card_univ,panel_size,hc] at hsum
  exact hsum

def charge (D : Pattern → ℝ) (B : Pattern → ℝ) := ∑ m ∈ domain, D m * B m

theorem correction_cost {D B : Pattern → ℝ} {Z : Pattern → Pattern → ℝ}
    (h : majorizes D Z) (hd : ∀ m ∈ domain, 0 ≤ D m)
    (hb : ∀ m ∈ domain, actualCell m m ≤ B m) :
    0.0000000198 * (150912 + sameCorrection Z) ≤ charge D B := by
  have hsub : panel ⊆ domain := fun m hm ↦ listed_band (panel_member hm).1
  calc
    _ ≤ 0.0000000198 * ∑ m ∈ panel, D m := by
      exact mul_le_mul_of_nonneg_left (panel_test D Z h) (by norm_num)
    _ ≤ ∑ m ∈ panel, D m * B m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((panel_member hm).2.2.trans (hb m (hsub hm)))
        (hd m (hsub hm))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦
      mul_nonneg (hd m hm) ((actualCell_nonneg m m).trans (hb m hm))

theorem parity_price {D B : Pattern → ℝ} {Z : Pattern → Pattern → ℝ}
    (h : majorizes D Z) (hd : ∀ m ∈ domain, 0 ≤ D m)
    (hb : ∀ m ∈ domain, actualCell m m ≤ B m) (hz : viaTests Z) :
    0.0029880576 ≤ charge D B := by
  have z : sameCorrection Z = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m hm ↦
      Finset.sum_eq_zero fun n hn ↦ ?_
    exact hz m (sub_domain s hm) n (sub_domain s hn) (same_band hm hn).1 (same_band hm hn).2
  have h₁ := correction_cost h hd hb
  rw [z] at h₁
  norm_num at h₁ ⊢
  exact h₁

/-- This tests the sufficient allowance before spending the retained
mismatch, denominator, and joint loss. It is a lower bound on the
majorant, never a lower bound on the actual ordered off-diagonal sum. -/
theorem required_correction {D B : Pattern → ℝ} {Z : Pattern → Pattern → ℝ}
    (h : majorizes D Z) (hd : ∀ m ∈ domain, 0 ≤ D m)
    (hb : ∀ m ∈ domain, actualCell m m ≤ B m)
    (hcost : charge D B ≤ 0.000286517041) :
    sameCorrection Z < -136441 := by
  linarith only [correction_cost h hd hb, hcost]

end
end Aperanton.WilsonHaarContraction4D.DiagonalTests
