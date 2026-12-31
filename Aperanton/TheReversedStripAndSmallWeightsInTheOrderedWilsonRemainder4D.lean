import Aperanton.TheTwoFaceDiagonalAndItsActualMeanInTheUnshiftedWilsonSquare4D

/-!
# Reverse entries left by the directed Wilson strip payment

The forward payment is indexed by spin assignments. Its transpose against
degree ten and higher is still due. We separate it from both orders of a
small-weight part of the actual leftover. The diagonal of the remaining
long assignments is kept in the same square as its off-diagonal entries.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ReturnedStrip
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RaisedWilsonPairs4D (taylorTotal taylorTotal_error)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.DirectedRows
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (rest doubleRows double_swap)
open Aperanton.WilsonHaarContraction4D.PrivateBond (strip)
open Aperanton.WilsonHaarContraction4D.StripCover (paid partners leftover misses)
open private full_sq full_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private keep from Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open private shape from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private frozen left_mem required from
  Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel_member)
open private membership from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private strip_member from Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "T" => middleList 194

/-! ### An ordered integration of the gauge sites on the four-torus -/

open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
  (far atS linkF hol oth linkF_update_off linkF_update_at integral_site continuous_inner
   continuous_bondF far_ne_of_two_le card_atS_le)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf)
open Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D
  (lintegral_prod_rpow_le_of_sum_le_one)
open Aperanton.BallotMomentsOfSU2 (tiltB abs_tiltB_le ballot tiltPoly)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.BondMoveDecimation4D (tempPlane)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
open private cInt plane_pos cont_pair_on density_nn assignmentWeight_nn
  physical_ct level_zero from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private sixth_price trace_le den_ct from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D

local notation "Σ₀" => Site3D Λ
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "μ₀" => probHaar SU2Group
local notation "ν₀" => siteHaar3D SU2Group Λ
local notation "χ₁" => charPlaq SU2Group su2FundRep

set_option maxHeartbeats 2600000 in
-- The third moment uses the degree-twelve weight on one Haar link.
private lemma third_price :
    (∫ g, |faceTwelve (endpoint * χ₁ g)| ^ 3 ∂μ₀) ≤ (1.365 ^ 3 : ℝ) := by
  have hb := abs_tiltB_le 0 (K := 16) (κ := 3 * (endpoint : ℝ))
    (κ' := 3 * (endpoint : ℝ)) (by norm_num [endpoint]) le_rfl (by norm_num [endpoint])
  have h₀ : tiltB 0 (3 * (endpoint : ℝ)) ≤ 2.541 := by
    refine (le_abs_self _).trans (hb.trans ?_)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, show ballot 14 0 = 429 by decide,
      show ballot 15 0 = 0 by decide, Nat.factorial]
  simp only [tiltB,spinChar_zero,mul_one] at h₀
  have he : Real.exp (3 * (1/1000000000)) ≤ 1.00001 := by
    have h := (abs_le.mp (Real.exp_bound
      (by norm_num : |(3 : ℝ) * (1/1000000000)| ≤ 1) (by decide : 0 < 1))).2
    norm_num at h
    linarith
  have hc : Continuous (fun g ↦ Real.exp (3 * (endpoint : ℝ) * χ₁ g)) :=
    (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)).rexp
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    ((cInt μ₀ hc).const_mul (1.00001 : ℝ)) (Filter.Eventually.of_forall fun g ↦ ?_)).trans ?_
  · have ht : |χ₁ g| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
    have h := faceTwelve_bound (x := endpoint * χ₁ g) (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num [endpoint]))
    rw [abs_of_pos h.1]
    refine (pow_le_pow_left₀ h.1.le h.2.2 3).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      ← mul_assoc (3 : ℝ) (endpoint : ℝ)]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  · rw [integral_const_mul]
    linarith only [h₀]

private def factor (X : Ω) (e : E) (g : Γ) : ℝ := faceTwelve (endpoint * linkF X g e)

private lemma factor_ct (X : Ω) (e : E) : Continuous (factor X e) := by
  have h : Continuous fun g : Γ ↦ (endpoint : ℝ) * linkF X g e :=
    continuous_const.mul (continuous_bondF _ _ _)
  unfold factor faceTwelve
  exact continuous_finsetSum _ fun _ _ ↦ (h.pow _).div_const _

private lemma factor_nn (X : Ω) (e : E) (g : Γ) : 0 ≤ factor X e g :=
  (plane_pos (tempPlane 0) (g e.1 * X e * (g (far e))⁻¹ * (X e)⁻¹)).le

private def massOn (X : Ω) (A : Finset E) := ∫ g, ∏ e ∈ A, factor X e g ∂ν₀

private lemma block_ct (X : Ω) (A : Finset E) :
    Continuous fun g ↦ ∏ e ∈ A, factor X e g :=
  continuous_finsetProd _ fun e _ ↦ factor_ct X e

private lemma block_nn (X : Ω) (A : Finset E) (g : Γ) : 0 ≤ ∏ e ∈ A, factor X e g :=
  Finset.prod_nonneg fun e _ ↦ factor_nn X e g

set_option maxHeartbeats 1800000 in
-- Holder at just the variable being removed, even when fewer than d factors remain.
private lemma site_holder (B : Finset E) (f : E → SU2Group → ℝ)
    (hc : ∀ e, Continuous (f e)) {d : ℕ} (hd : 0 < d) (hn : B.card ≤ d)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ e ∈ B, (∫ x, |f e x| ^ d ∂μ₀) ≤ r ^ d) :
    (∫ x, ∏ e ∈ B, f e x ∂μ₀) ≤ r ^ B.card := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : (∑ _e ∈ B, 1 / (d : ℝ)) ≤ 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_le_one hp]
    exact_mod_cast hn
  let G := fun e x ↦ ENNReal.ofReal (|f e x| ^ d)
  have hb := lintegral_prod_rpow_le_of_sum_le_one μ₀ B (G := G)
    (fun e _ ↦ ((hc e).abs.pow d).measurable.ennreal_ofReal)
    (r := fun _ ↦ 1 / (d : ℝ)) (fun _ _ ↦ by positivity) hs
  have he (e : E) (x : SU2Group) :
      (G e x) ^ (1 / (d : ℝ)) = ENNReal.ofReal |f e x| := by
    unfold G
    rw [ENNReal.ofReal_pow (abs_nonneg _),one_div,
      ENNReal.pow_rpow_inv_natCast hd.ne']
  simp_rw [he] at hb
  have hu : (∫⁻ x, ∏ e ∈ B, ENNReal.ofReal |f e x| ∂μ₀) ≤ ENNReal.ofReal r ^ B.card := by
    refine hb.trans ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun e he' ↦ ?_
    have eq := ofReal_integral_eq_lintegral_ofReal (cInt μ₀ ((hc e).abs.pow d))
      (Filter.Eventually.of_forall fun x ↦ pow_nonneg (abs_nonneg _) d)
    simp only [Pi.pow_apply] at eq
    unfold G
    rw [← eq]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h e he')) (by positivity)).trans ?_
    rw [ENNReal.ofReal_pow hr,one_div,ENNReal.pow_rpow_inv_natCast hd.ne']
  refine (le_abs_self _).trans ?_
  have h₁ := norm_integral_le_lintegral_norm (μ := μ₀) (fun x ↦ ∏ e ∈ B, f e x)
  have hnrm (x : SU2Group) : ENNReal.ofReal (∏ e ∈ B, |f e x|) =
      ∏ e ∈ B, ENNReal.ofReal |f e x| :=
    ENNReal.ofReal_prod_of_nonneg fun e _ ↦ abs_nonneg _
  simp only [Real.norm_eq_abs, Finset.abs_prod, hnrm] at h₁
  refine h₁.trans ?_
  rw [← ENNReal.ofReal_pow hr] at hu
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans
    (ENNReal.toReal_ofReal (pow_nonneg hr _)).le

private def off (A : Finset E) (C : Finset Σ₀) :=
  A.filter fun e ↦ e.1 ∉ C ∧ far e ∉ C

private lemma off_sub (A : Finset E) (C : Finset Σ₀) : off A C ⊆ A :=
  Finset.filter_subset _ _

private lemma off_insert (A : Finset E) (C : Finset Σ₀) (s : Σ₀) :
    off A (insert s C) = off A C \ atS (off A C) s := by
  ext e
  simp only [off,atS,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_insert]
  tauto

set_option maxHeartbeats 2000000 in
-- Move one site to the inner integral. All the other factors are held fixed.
private theorem remove_site (X : Ω) (A : Finset E) (s : Σ₀)
    {d : ℕ} (hd : 0 < d) (hn : (atS A s).card ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (h : (∫ x, |faceTwelve (endpoint * χ₁ x)| ^ d ∂μ₀) ≤ r ^ d) :
    massOn X A ≤ r ^ (atS A s).card * massOn X (A \ atS A s) := by
  have hs : atS A s ⊆ A := Finset.filter_subset _ _
  unfold massOn
  rw [integral_site s (block_ct X A), ← integral_const_mul]
  refine integral_mono (cInt ν₀ (continuous_inner s (block_ct X A)))
    ((cInt ν₀ (block_ct X _)).const_mul _) fun g ↦ ?_
  let f (e : E) (x : SU2Group) := factor X e (Function.update g s x)
  have hc (e : E) : Continuous (f e) :=
    (factor_ct X e).comp (continuous_const.update s continuous_id)
  have he (x : SU2Group) : (∏ e ∈ A, f e x) =
      (∏ e ∈ atS A s, f e x) * ∏ e ∈ A \ atS A s, factor X e g := by
    rw [← Finset.prod_sdiff hs (f := fun e ↦ f e x),mul_comm]
    refine congrArg ((∏ e ∈ atS A s, f e x) * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
    obtain ⟨he,ha⟩ := Finset.mem_sdiff.mp he
    unfold f factor
    rw [linkF_update_off X g (fun ht ↦ ha (Finset.mem_filter.mpr ⟨he,ht⟩))]
  change (∫ x, ∏ e ∈ A, f e x ∂μ₀) ≤ _
  simp_rw [he,integral_mul_const]
  refine mul_le_mul_of_nonneg_right (site_holder _ f hc hd hn hr ?_) (block_nn _ _ _)
  intro e he'
  have hl : ∀ a : E, far a ≠ a.1 :=
    far_ne_of_two_le (by intro i; norm_num)
  have ht : e.1 = s ∨ far e = s := (Finset.mem_filter.mp he').2
  unfold f factor
  simp_rw [linkF_update_at hl X g ht]
  rw [← integral_mul_right_eq_self (μ := μ₀) (fun z ↦ |faceTwelve (endpoint * χ₁ z)| ^ d)
    (BondThroughTheGaugeMembersOfTheSlice4D.hol X s e * (g (oth s e))⁻¹ *
      (BondThroughTheGaugeMembersOfTheSlice4D.hol X s e)⁻¹)] at h
  exact h

private theorem sweep (X : Ω) (A : Finset E) (C : Finset Σ₀)
    {d : ℕ} (hd : 0 < d) (hn : ∀ s ∈ C, (atS A s).card ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (h : (∫ x, |faceTwelve (endpoint * χ₁ x)| ^ d ∂μ₀) ≤ r ^ d) :
    massOn X A ≤ r ^ (A.card - (off A C).card) * massOn X (off A C) := by
  induction C using Finset.induction_on with
  | empty => simp [off]
  | @insert s C hs ih =>
    have hb : atS (off A C) s ⊆ atS A s := Finset.filter_subset_filter _ (off_sub A C)
    have ht := (Finset.card_le_card hb).trans (hn s (Finset.mem_insert_self _ _))
    refine (ih (fun a ha ↦ hn a (Finset.mem_insert_of_mem ha))).trans ?_
    refine (mul_le_mul_of_nonneg_left (remove_site X _ s hd ht hr h) (pow_nonneg hr _)).trans ?_
    rw [off_insert, ← mul_assoc, ← pow_add]
    have hu := Finset.card_le_card (off_sub A C)
    have hv : atS (off A C) s ⊆ off A C := Finset.filter_subset _ _
    have hw := Finset.card_le_card hv
    rw [Finset.card_sdiff_of_subset hv,show A.card - (off A C).card +
        (atS (off A C) s).card = A.card - ((off A C).card - (atS (off A C) s).card) by omega]

private lemma removed (A : Finset E) (C : Finset Σ₀) :
    A.card - (off A C).card ≤ C.card * 6 := by
  induction C using Finset.induction_on with
  | empty => simp [off]
  | @insert s C hs ih =>
    have hv : atS (off A C) s ⊆ off A C := Finset.filter_subset _ _
    have hw := card_atS_le (off A C) s
    rw [off_insert,Finset.card_sdiff_of_subset hv,Finset.card_insert_of_notMem hs]
    omega

private def colour (s : Σ₀) : ZMod 4 := s 0 + s 1 + s 2

private def layer (k : ZMod 4) := Finset.univ.filter fun s ↦ colour s = k

private lemma step (e : E) : colour (far e) = colour e.1 + 1 := by
  rcases e with ⟨a,b⟩
  fin_cases b <;> simp [colour,far,shiftSite3D,Function.update] <;> ring

private lemma size_zero : (layer 0).card ≤ 16 := by
  have h : (layer 0).card ≤ (Finset.univ : Finset (ZMod 4 × ZMod 4)).card := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (s 0,s 1)) (fun _ _ ↦ Finset.mem_univ _) ?_
    intro a ha b hb hab
    have h0 : a 0 = b 0 := congrArg Prod.fst hab
    have h1 : a 1 = b 1 := congrArg Prod.snd hab
    have hh : colour a = colour b :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    unfold colour at hh
    rw [h0,h1] at hh
    have h2 := add_left_cancel hh
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simpa [ZMod.card] using h

private def tail := off Finset.univ (layer 0)

private def oddSites := layer 1 ∪ layer 3

private lemma tail_ends (s : Σ₀) (hs : s ∈ oddSites) : (atS tail s).card ≤ 3 := by
  have hc : colour s = 1 ∨ colour s = 3 := by simpa [oddSites,layer] using hs
  have dir (f : E) (hf : f ∈ atS tail s) : (colour s = 1 → f.1 = s) ∧
      (colour s = 3 → far f = s) := by
    obtain ⟨ht,hf⟩ := Finset.mem_filter.mp hf
    have hb : colour f.1 ≠ 0 ∧ colour (far f) ≠ 0 := by simpa [tail,off,layer] using ht
    constructor
    · intro h1
      refine hf.resolve_right fun h ↦ hb.1 ?_
      have he := step f
      rw [h,h1] at he
      exact add_right_cancel (he.symm.trans (zero_add _).symm)
    · intro h3
      refine hf.resolve_left fun h ↦ hb.2 ?_
      rw [step,h,h3]
      decide
  have h : (atS tail s).card ≤ (Finset.univ : Finset (Fin 3)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    have hd : f.2 = g.2 := hfg
    refine Prod.ext ?_ hd
    rcases hc with h1|h3
    · exact ((dir f hf).1 h1).trans ((dir g hg).1 h1).symm
    · have ht : far f = far g := ((dir f hf).2 h3).trans ((dir g hg).2 h3).symm
      unfold far at ht
      rw [← hd] at ht
      funext b
      by_cases hb : b = f.2
      · have ha := congrFun ht f.2
        unfold shiftSite3D at ha
        rw [Function.update_self,Function.update_self] at ha
        rw [hb]
        exact add_right_cancel ha
      · have ha := congrFun ht b
        unfold shiftSite3D at ha
        rw [Function.update_of_ne hb,Function.update_of_ne hb] at ha
        exact ha
  simpa using h

private lemma tail_clear : off tail oddSites = ∅ := by
  have hall : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k + 1 = 3 ∨ k = 3 := by decide
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e h
  obtain ⟨ht,hs,hf⟩ := Finset.mem_filter.mp h
  have hz : colour e.1 ≠ 0 := fun he ↦
    (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  simp only [oddSites,layer,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,step]
    at hs hf
  have hh := hall (colour e.1)
  tauto

set_option maxHeartbeats 3000000 in
-- Compare the two powers after counting the incident links.
/-- Sum of coordinates modulo four increases by one across every link, including
the seam. Clearing colour zero costs at most 96 sixth-moment factors. Every
remaining edge has a unique odd end, with at most three edges there. -/
theorem gauge_bound (X : Ω) :
    layerOf SU2Group Λ endpointPlane X X ≤ (1.63 * 1.365 : ℝ)^96 := by
  have ne : (Finset.univ : Finset E).card = 192 := by
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_pi]
    simp [ZMod.card]
  have h₁ : massOn X Finset.univ ≤ 1.63 ^ (192 - tail.card) * massOn X tail := by
    have h := sweep X Finset.univ (layer 0) (d := 6) (by decide)
      (fun s _ ↦ card_atS_le _ s) (r := 1.63) (by norm_num) (sixth_price.trans (by norm_num))
    rw [ne] at h
    unfold tail
    exact h
  have h₂ := sweep X tail oddSites (d := 3) (by decide) tail_ends (r := 1.365)
    (by norm_num) third_price
  rw [tail_clear,Finset.card_empty,Nat.sub_zero,show massOn X ∅ = 1 by simp [massOn],mul_one]
    at h₂
  have hl : 96 ≤ tail.card := by
    have h := removed Finset.univ (layer 0)
    rw [ne] at h
    unfold tail
    have := size_zero
    omega
  have hu : tail.card ≤ 192 := by
    exact (Finset.card_le_card (off_sub _ _)).trans_eq ne
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  have he : (1.365 : ℝ)^tail.card = 1.365^(tail.card - 96) * 1.365^96 := by
    rw [← pow_add,Nat.sub_add_cancel hl]
  rw [mul_pow,he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1.365 : ℝ) ≤ 1.63) (tail.card - 96))
    (by positivity)).trans ?_
  rw [← pow_add,show 192 - tail.card + (tail.card - 96) = 96 by omega]

set_option maxHeartbeats 1900000 in
-- Use the degree-twelve constant coefficient on all 192 temporal bonds.
theorem diagonal_bound_at (X : Ω) :
    (∑ m : Pattern, assignmentWeight m * physicalBlock m X X) ≤
      (1.63 * 1.365 : ℝ)^96 / 1.124^192 := by
  have hv : 1.124^192 ≤ vacuum := by
    rw [vacuum, ← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, Nat.factorial]
  have h := gauge_bound X
  rw [all_physical_spins] at h
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hv ?_).trans h
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (assignmentWeight_nn m) ?_
  rw [← physical_reproduces]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

set_option maxHeartbeats 1900000 in
-- Integrate the full trace at the improved diagonal bound.
theorem trace_bound :
    (∑ m : Pattern, actualTrace m) ≤ (1.63 * 1.365 : ℝ)^96 / 1.124^192 := by
  refine (Finset.sum_le_sum fun m _ ↦ trace_le m).trans ?_
  have hp (m : Pattern) : Continuous (fun X : Ω ↦ physicalBlock m X X) := by
    exact cont_pair_on (physicalBlock m) (physical_ct m) (fun X : Ω ↦ X) (fun X ↦ X)
      continuous_id continuous_id
  have hc (m : Pattern) : Continuous (fun X ↦ density X *
      (assignmentWeight m * physicalBlock m X X)) := by
    exact den_ct.mul (continuous_const.mul (hp m))
  rw [← integral_finsetSum _ (fun m _ ↦ cInt μ₃ (hc m))]
  refine (integral_mono (integrable_finsetSum _ (fun m _ ↦ cInt μ₃ (hc m)))
    ((cInt μ₃ den_ct).mul_const ((1.63 * 1.365 : ℝ)^96 / 1.124^192)) (fun X ↦ ?_)).trans ?_
  · change (∑ m : Pattern, density X * (assignmentWeight m * physicalBlock m X X)) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (diagonal_bound_at X) (density_nn X)
  · rw [integral_mul_const,common_probability.2,one_mul]

def chargeOn (S : Finset (Pattern × Pattern)) : ℝ := ∑ p ∈ S, actualCell p.1 p.2

theorem charge_nonneg (S : Finset (Pattern × Pattern)) : 0 ≤ chargeOn S :=
  Finset.sum_nonneg fun p _ ↦ actualCell_nonneg p.1 p.2

theorem charge_mono {S B : Finset (Pattern × Pattern)} (h : S ⊆ B) :
    chargeOn S ≤ chargeOn B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ ↦ actualCell_nonneg p.1 p.2)

theorem rectangle_charge (A B : Finset Pattern) : chargeOn (A ×ˢ B) = pairAmount A B := by
  rw [chargeOn, Finset.sum_product, pairAmount]

/-- A common refreshed block for the two columns. The signed read adds the
mean conditional covariance to the covariance of the two conditional means
before squaring. The same formula works in either direction. -/
theorem conditional_charge (S : Finset (Pattern × Pattern)) (l : List E) :
    chargeOn S = ∑ p ∈ S, assignmentWeight p.1 * assignmentWeight p.2 *
      ∫ Z, ∫ Y, RefreshChoice.signedRead l (physicalBlock p.1 Z) (physicalBlock p.2 Y) ^ 2
        ∂μ₃ ∂μ₃ :=
  RefreshChoice.grouped_exact S l

theorem link_charge (e : E) (S : Finset (Pattern × Pattern)) :
    WilsonLinkMoments.total e S = sliceTotal ^ 4 * chargeOn S :=
  WilsonLinkMoments.total_eq e S

def light : Finset Pattern :=
  (middleList 194).filter fun m ↦ 10 ≤ labelDegree m ∧ assignmentWeight m ≤ 0.23527 ^ 178

def heavy : Finset Pattern :=
  (middleList 194).filter fun m ↦ 10 ≤ labelDegree m ∧ 0.23527 ^ 178 < assignmentWeight m

theorem light_of_degree {m : Pattern} (hm : m ∈ T) (h : 178 ≤ labelDegree m) :
    m ∈ light := by
  refine Finset.mem_filter.mpr ⟨hm,by omega,?_⟩
  simpa only [show (178:ℕ) - 192 = 0 by decide,pow_zero,mul_one] using repeat_cap 178 m h

theorem heavy_range {m : Pattern} (h : m ∈ heavy) :
    10 ≤ labelDegree m ∧ labelDegree m < 178 ∧ Even (labelDegree m) := by
  obtain ⟨hm,hl,hw⟩ := Finset.mem_filter.mp h
  refine ⟨hl,lt_of_not_ge fun hd ↦ ?_,(Finset.mem_filter.mp hm).2.2.1⟩
  exact hw.not_ge (Finset.mem_filter.mp (light_of_degree hm hd)).2.2

/-- Keep the true eigenvalue in deciding the cut. A repeated label can
therefore put an assignment below the cut before total degree 178. -/
theorem light_of_repetitions {m : Pattern} (hm : m ∈ T) (hl : 10 ≤ labelDegree m)
    (hc : (0.23527 : ℝ) ^ labelDegree m *
      (17 / 25) ^ (∑ e, ((m e : ℕ) - 1)) ≤ 0.23527 ^ 178) :
    m ∈ light := by
  refine Finset.mem_filter.mpr ⟨hm,hl,le_trans ?_ hc⟩
  unfold assignmentWeight labelDegree
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have he (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (Aperanton.BallotMomentsOfSU2.tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity)
        (Aperanton.BallotMomentsOfSU2.tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  exact Finset.prod_le_prod₀ (fun e _ ↦ he (m e)) (fun e _ ↦ eigen_repeated (m e))

set_option maxHeartbeats 2000000 in
-- Apply Bessel to whole rows, including all Haar columns of each assignment.
theorem light_column :
    pairAmount Finset.univ light ≤ 0.000000205 := by
  have h : pairAmount Finset.univ light ≤ (∑ m : Pattern, actualTrace m) *
      (0.23527 ^ 178 * (1.0000002 * 2.66 ^ 192)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ density_row m light spatial_density_cap
      (by positivity) (fun _ hn ↦ (Finset.mem_filter.mp hn).2.2)
  refine h.trans ((mul_le_mul_of_nonneg_right trace_bound (by positivity)).trans ?_)
  norm_num

/-- Only degree-six assignments or assignments of degree at least
ten can participate. In particular no degree-eight trial is removed. -/
def corridor := (middleList 194).filter fun m ↦ labelDegree m = 6 ∨ 10 ≤ labelDegree m

def lightFirst := leftover.filter fun p ↦ p.1 ∈ light ∧ p.2 ∈ corridor

def lightSecond := leftover.filter fun p ↦ p.1 ∉ light ∧ p.1 ∈ corridor ∧ p.2 ∈ light

def lightPairs := lightFirst ∪ lightSecond

theorem light_disjoint : Disjoint lightFirst lightSecond := by
  exact Finset.disjoint_left.mpr fun _ ha hb ↦
    (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1

theorem light_subset : lightPairs ⊆ leftover :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma in_rectangle (A B : Finset Pattern) (p : Pattern × Pattern) :
    p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B := Finset.mem_product

set_option maxHeartbeats 1800000 in
-- Sum the disjoint masks before using the two rectangular upper bounds.
private lemma two_bounds (A B : Finset Pattern) (C D : Finset (Pattern × Pattern))
    (hu : ∀ m, m ∈ A) (hc : ∀ p ∈ C, p.1 ∈ B) (he' : ∀ p ∈ D, p.2 ∈ B)
    (hd : Disjoint C D)
    (h : pairAmount A B ≤ 0.000000205) : chargeOn (C ∪ D) ≤ 0.00000041 := by
  have hs : C ⊆ B ×ˢ A :=
    fun p hp ↦ (in_rectangle _ _ p).mpr ⟨hc p hp,hu _⟩
  have ht : D ⊆ A ×ˢ B :=
    fun p hp ↦ (in_rectangle _ _ p).mpr ⟨hu _,he' p hp⟩
  have he := add_le_add (charge_mono hs) (charge_mono ht)
  rw [rectangle_charge,rectangle_charge,pair_swap B] at he
  rw [chargeOn,Finset.sum_union hd]
  change chargeOn C + chargeOn D ≤ _
  linarith only [he,h]

theorem light_price : chargeOn lightPairs ≤ 0.00000041 := by
  exact two_bounds Finset.univ light lightFirst lightSecond Finset.mem_univ
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2.1)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2.2.2) light_disjoint light_column

private theorem long_unlisted {m : Pattern} (h : 10 ≤ labelDegree m) : m ∉ listedCycles := by
  intro hm
  obtain ⟨he,hc⟩ := shape hm
  rw [← he,binary_degree] at h
  omega

/-- Keep the large list behind a propositional equality during reduction. -/
def signedStrip : Finset Pattern := Classical.choose (show ∃ A, A = strip from ⟨strip,rfl⟩)

theorem signedStrip_eq : signedStrip = strip :=
  Classical.choose_spec (show ∃ A, A = strip from ⟨strip,rfl⟩)

private theorem signed_member {m : Pattern} (h : m ∈ signedStrip) :
    m ∈ listedCycles ∧ labelDegree m = 6 ∧ 0.000000008 ≤ actualCell m m := by
  rw [signedStrip_eq] at h
  exact strip_member h

private theorem long_off {m : Pattern} (h : 10 ≤ labelDegree m) : m ∉ signedStrip :=
  fun hm ↦ long_unlisted h (signed_member hm).1

private theorem rest_swap {m n : Pattern} (h : (m, n) ∈ rest) : (n, m) ∈ rest := by
  obtain ⟨hs,hd⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨swap_surviving _ hs,fun ha ↦ hd (double_swap ha)⟩

private lemma rect_spec (S A : Finset Pattern) (Q : Pattern → Pattern → Prop)
    [∀ m, DecidablePred (Q m)] (m n : Pattern) :
    (m, n) ∈ (S ×ˢ A).filter (fun p ↦ p.2 ∈ A.filter (Q p.1)) ↔
      m ∈ S ∧ n ∈ A ∧ Q m n := by
  simp only [Finset.mem_filter,Finset.mem_product]
  tauto

theorem paid_iff (A : Finset Pattern) (m n : Pattern) :
    (m, n) ∈ paid A ↔ m ∈ signedStrip ∧ n ∈ A ∧ (m, n) ∈ rest ∧ misses m n := by
  classical
  rw [signedStrip_eq]
  exact rect_spec strip A (fun a b ↦ (a, b) ∈ rest ∧ misses a b) m n

/-- Membership in the original outstanding sum, before our price. Both
orientations must pass their own final test. Existence of any number of
descriptions of a double row is one exclusion. -/
theorem leftover_iff (m n : Pattern) :
    (m, n) ∈ leftover ↔
      ((((m ∈ T ∧ n ∈ T) ∧ ¬ (m ∈ listedCycles ∧ m = n)) ∧ keepPair (m, n)) ∧
        ¬ ((m ∈ listedCycles ∧ n ∈ listedCycles) ∧ labelDistance m n = 4)) ∧
      compatible (m, n) ∧ (m, n) ∉ doubleRows ∧ ¬ (m ∈ signedStrip ∧ misses m n) := by
  classical
  have he : (m, n) ∈ rest ↔ ((m, n) ∈ frozen ∧ compatible (m, n)) ∧ (m, n) ∉ doubleRows :=
    Finset.mem_sdiff.trans (and_congr_left fun _ ↦ Finset.mem_filter)
  rw [leftover,Finset.mem_sdiff,paid_iff]
  rw [left_mem] at he
  constructor
  · rintro ⟨hr,hp⟩
    obtain ⟨⟨hf,hc⟩,hd⟩ := he.mp hr
    exact ⟨hf,hc,hd,fun h ↦ hp ⟨h.1,hf.1.1.1.2,hr,h.2⟩⟩
  · rintro ⟨hf,hc,hd,hp⟩
    exact ⟨he.mpr ⟨⟨hf,hc⟩,hd⟩,fun h ↦ hp ⟨h.1,h.2.2.2⟩⟩

private def asPairs (S : Finset (Pattern × Pattern)) :=
  Classical.choose (show ∃ A, A = S from ⟨S,rfl⟩)

private theorem asPairs_eq (S : Finset (Pattern × Pattern)) : asPairs S = S :=
  Classical.choose_spec (show ∃ A, A = S from ⟨S,rfl⟩)

/-- The actual transposed mask, held opaque to finite enumeration. -/
def reversePairs := asPairs ((paid heavy).image Prod.swap)

theorem reverse_eq : reversePairs = (paid heavy).image Prod.swap := asPairs_eq _

private lemma swap_mem (A : Finset (Pattern × Pattern)) (m n : Pattern) :
    (m, n) ∈ A.image Prod.swap ↔ (n, m) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hp
  · exact fun h ↦ Finset.mem_image.mpr ⟨(n, m),h,rfl⟩

theorem reverse_iff (m n : Pattern) :
    (m, n) ∈ reversePairs ↔ n ∈ signedStrip ∧ m ∈ heavy ∧ (m, n) ∈ rest ∧ misses n m := by
  rw [reverse_eq,swap_mem,paid_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨rest_swap,rest_swap⟩

theorem reverse_subset : reversePairs ⊆ leftover := by
  rintro ⟨m,n⟩ h
  rw [reverse_iff] at h
  rw [leftover,Finset.mem_sdiff,paid_iff]
  exact ⟨h.2.2.1,fun hx ↦ long_off (heavy_range h.2.1).1 hx.1⟩

theorem reverse_exact : chargeOn reversePairs = chargeOn (paid heavy) := by
  rw [reverse_eq,chargeOn,Finset.sum_image (Prod.swap_injective.injOn)]
  exact Finset.sum_congr rfl fun p _ ↦ actualCell_comm p.2 p.1

theorem reverse_price :
    chargeOn reversePairs ≤ 0.01064683 * Real.sqrt (pairAmount heavy heavy) :=
  reverse_exact.trans_le (PlanarDifference.strip_price heavy)

private theorem heavy_off {m : Pattern} (h : m ∈ heavy) : m ∉ light := by
  intro hl
  exact (Finset.mem_filter.mp h).2.2.not_ge (Finset.mem_filter.mp hl).2.2

theorem light_reverse_disjoint : Disjoint lightPairs reversePairs := by
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨m,n⟩ hl hr
  rw [reverse_iff] at hr
  have hm := hr.2.1
  have hn := hr.1
  rcases Finset.mem_union.mp hl with h|h
  · exact heavy_off hm (Finset.mem_filter.mp h).2.1
  · exact long_off (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.2.2).2.1 hn

private lemma corridor_degree {m : Pattern} (h : m ∈ corridor) :
    labelDegree m = 6 ∨ 10 ≤ labelDegree m := by
  exact (Finset.mem_filter.mp h).2

private lemma corridor_long {m : Pattern} (hm : m ∈ T) (hl : 10 ≤ labelDegree m) :
    m ∈ corridor := Finset.mem_filter.mpr ⟨hm,Or.inr hl⟩

/-- Both slots avoid all two-face trials and the entire four-walk panel. -/
theorem excluded {m n : Pattern} (h : (m, n) ∈ lightPairs ∪ reversePairs) :
    (m ∉ AllSlabs.trials ∧ m ∉ fourList) ∧ (n ∉ AllSlabs.trials ∧ n ∉ fourList) := by
  have hx (a : Pattern) (ha : a ∈ corridor) : a ∉ AllSlabs.trials ∧ a ∉ fourList := by
    have hd := corridor_degree ha
    constructor
    · intro ht
      have := AllSlabs.trials_eight ht
      omega
    · intro ht
      have := degree_walk_mem ht
      omega
  have hy (a : Pattern) (ha : a ∈ light) : a ∈ corridor :=
    corridor_long (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2.1
  suffices m ∈ corridor ∧ n ∈ corridor from ⟨hx m this.1,hx n this.2⟩
  rcases Finset.mem_union.mp h with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp h
      exact ⟨hy _ h₁,h₂⟩
    · obtain ⟨_,_,h₁,h₂⟩ := Finset.mem_filter.mp h
      exact ⟨h₁,hy _ h₂⟩
  · rw [reverse_iff] at h
    have hm := h.2.1
    have he := (signed_member h.1).2.1
    have ht : n ∈ T := by
      norm_num [middleList,he]
    exact ⟨corridor_long (Finset.mem_filter.mp hm).1 (heavy_range hm).1,
      Finset.mem_filter.mpr ⟨ht,Or.inl he⟩⟩

theorem fresh : lightPairs ∪ reversePairs ⊆ AllSlabs.otherEntries := by
  rintro ⟨m,n⟩ h
  refine Finset.mem_sdiff.mpr ⟨Finset.union_subset light_subset reverse_subset h,fun hd ↦ ?_⟩
  exact (excluded h).1.1 (Finset.mem_diag.mp hd).1

def pending := AllSlabs.otherEntries \ (lightPairs ∪ reversePairs)

def amount := chargeOn pending

theorem account :
    amount + (chargeOn lightPairs + chargeOn reversePairs) = AllSlabs.otherAmount := by
  unfold amount pending chargeOn AllSlabs.otherAmount
  rw [← Finset.sum_union light_reverse_disjoint, Finset.sum_sdiff fresh]

/-- A nonzero long-long entry survives every prior mask. This includes
the diagonal, both orders of every off-diagonal, and all repeated spins. -/
theorem long_pair {m n : Pattern} (hm : m ∈ heavy) (hn : n ∈ heavy)
    (h : actualCell m n ≠ 0) : (m, n) ∈ pending := by
  classical
  have mx := long_unlisted (heavy_range hm).1
  have nx := long_unlisted (heavy_range hn).1
  have ms := long_off (heavy_range hm).1
  have ns := long_off (heavy_range hn).1
  have hkeep : keepPair (m, n) :=
    ⟨keep h,keep (m := n) (n := m) (by rwa [actualCell_comm])⟩
  have hf : (m, n) ∈ frozen :=
    (left_mem _ _).mpr ⟨⟨⟨⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hn).1⟩,
      fun he ↦ mx he.1⟩,hkeep⟩,fun he ↦ nx he.1.2⟩
  have hs : (m, n) ∈ surviving := Finset.mem_filter.mpr ⟨hf,required h⟩
  have hr : (m, n) ∈ rest := Finset.mem_sdiff.mpr ⟨hs,fun hd ↦
    mx (panel_member (membership hd).1).1⟩
  have hu : (m, n) ∈ leftover := by
    rw [leftover,Finset.mem_sdiff,paid_iff]
    exact ⟨hr,fun hp ↦ ms hp.1⟩
  have ht : (m, n) ∈ AllSlabs.otherEntries := by
    refine Finset.mem_sdiff.mpr ⟨hu,fun hd ↦ ?_⟩
    have hh : labelDegree m = 8 := AllSlabs.trials_eight (Finset.mem_diag.mp hd).1
    have := (heavy_range hm).1
    omega
  refine Finset.mem_sdiff.mpr ⟨ht,fun ha ↦ ?_⟩
  rcases Finset.mem_union.mp ha with ha|ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · exact heavy_off hm (Finset.mem_filter.mp ha).2.1
    · exact heavy_off hn (Finset.mem_filter.mp ha).2.2.2
  · rw [reverse_iff] at ha
    exact ns ha.1

/-- No unpriced pair with two long entries is left outside the heavy square. -/
theorem short_contact {m n : Pattern} (h : (m, n) ∈ pending \ (heavy ×ˢ heavy)) :
    (labelDegree m = 6 ∨ labelDegree m = 8) ∨
      (labelDegree n = 6 ∨ labelDegree n = 8) := by
  obtain ⟨hp,hb⟩ := Finset.mem_sdiff.mp h
  obtain ⟨ha,ho⟩ := Finset.mem_sdiff.mp hp
  have hu : (m, n) ∈ leftover := (Finset.mem_sdiff.mp ha).1
  obtain ⟨hm,hn⟩ := ((leftover_iff _ _).mp hu).1.1.1.1
  have hl (a : Pattern) (ht : a ∈ T) (hs : ¬ (labelDegree a = 6 ∨ labelDegree a = 8)) :
      10 ≤ labelDegree a := by
    obtain ⟨_,h₆,⟨k,hk⟩,_⟩ := Finset.mem_filter.mp ht
    omega
  by_contra hs
  have h₁ := hl m hm (fun ht ↦ hs (Or.inl ht))
  have h₂ := hl n hn (fun ht ↦ hs (Or.inr ht))
  have he : m ∉ light := fun ht ↦ ho (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,ht,corridor_long hn h₂⟩)))
  have hf : n ∉ light := fun ht ↦ ho (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,he,corridor_long hm h₁,ht⟩)))
  exact hb (Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hm,h₁,lt_of_not_ge fun hw ↦ he (Finset.mem_filter.mpr ⟨hm,h₁,hw⟩)⟩,
     Finset.mem_filter.mpr ⟨hn,h₂,lt_of_not_ge fun hw ↦ hf (Finset.mem_filter.mpr ⟨hn,h₂,hw⟩)⟩⟩)

def balance := chargeOn (pending \ (heavy ×ˢ heavy))

theorem square_exact : amount = balance + pairAmount heavy heavy := by
  have hx : chargeOn (pending ∩ (heavy ×ˢ heavy)) = chargeOn (heavy ×ˢ heavy) := by
    unfold chargeOn
    apply Finset.sum_subset Finset.inter_subset_right
    rintro ⟨m,n⟩ h ha
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp h
    exact Classical.byContradiction fun he ↦ ha (Finset.mem_inter.mpr ⟨long_pair hm hn he,h⟩)
  rw [← rectangle_charge,← hx,amount,balance,chargeOn,chargeOn,chargeOn,add_comm]
  exact (Finset.sum_inter_add_sum_sdiff pending (heavy ×ˢ heavy) _).symm

theorem net_price :
    AllSlabs.otherAmount ≤ amount + 0.00000041 +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) := by
  linarith only [account,light_price,reverse_price]

theorem signed_net :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * AllSlabs.surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) *
      (amount + 0.01064683 * Real.sqrt (pairAmount heavy heavy) - 0.000124245552) := by
  exact AllSlabs.signed_after_diagonal.trans
    (mul_le_mul_of_nonneg_left (by linarith only [net_price]) (by positivity))

/-- Specialize the allowance at the original two periods. -/
theorem endpoint_of_strip (h : StripCover.unpaid ≤ 0.00012736861) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hq := AllSlabs.signed_slabs.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
  have hs := mul_nonneg (sq_nonneg vacuum) (loss_nonneg 0.409)
  have hr : (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) *
      sliceTotal ^ 2 ≤ 0 := by
    linarith only [hq,hs,AllSlabs.surplus_nn,
      sq_nonneg (secondForm * sliceTotal / firstForm - firstForm)]
  have ha := sub_nonpos.mp (nonpos_of_mul_nonpos_left hr
    (pow_pos (show 0 < sliceTotal from common_probability.1) 2))
  have hh := (taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

theorem endpoint_of_net
    (h : balance + pairAmount heavy heavy +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) ≤ 0.000124245552) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_strip
  linarith only [AllSlabs.pay_diagonal,net_price,square_exact,h]

theorem endpoint_of_amount (h : amount ≤ 0.00004940) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      (3176/3125) * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hb : 0 ≤ balance := charge_nonneg _
  have hs : Real.sqrt (pairAmount heavy heavy) ≤ 0.0070293 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by linarith only [h,hb,square_exact]⟩
  apply endpoint_of_strip
  linarith only [AllSlabs.pay_diagonal,net_price,hs,h]

/-! ### Additional ordered strip deletions

A further deletion with both entries in the strip is disjoint from both
payments above. Its charge cancels from the two accounts. -/

def afterStrip (S : Finset (Pattern × Pattern)) := pending \ S

theorem strip_subset {S : Finset (Pattern × Pattern)} (hs : S ⊆ AllSlabs.otherEntries)
    (ht : ∀ m n, (m, n) ∈ S → m ∈ signedStrip ∧ n ∈ signedStrip) :
    S ⊆ pending \ (heavy ×ˢ heavy) := by
  rintro ⟨m,n⟩ hp
  have h₁ : m ∈ signedStrip := (ht m n hp).1
  have h₂ : n ∈ signedStrip := (ht m n hp).2
  have ha : m ∉ light := fun h ↦ long_off (Finset.mem_filter.mp h).2.1 h₁
  have hb : n ∉ light := fun h ↦ long_off (Finset.mem_filter.mp h).2.1 h₂
  have hc : m ∉ heavy := fun h ↦ long_off (heavy_range h).1 h₁
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hs hp,?_⟩,
    fun h ↦ hc (Finset.mem_product.mp h).1⟩
  intro h
  rcases Finset.mem_union.mp h with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact ha (Finset.mem_filter.mp h).2.1
    · exact hb (Finset.mem_filter.mp h).2.2.2
  · rw [reverse_iff] at h
    exact hc h.2.1

private lemma remove_price {S A : Finset (Pattern × Pattern)} (h : S ⊆ A) :
    chargeOn (A \ S) + chargeOn S = chargeOn A :=
  Finset.sum_sdiff h

theorem post_strip {S : Finset (Pattern × Pattern)} (hs : S ⊆ AllSlabs.otherEntries)
    (ht : ∀ m n, (m, n) ∈ S → m ∈ signedStrip ∧ n ∈ signedStrip) :
    chargeOn (AllSlabs.otherEntries \ S) =
        chargeOn (afterStrip S) + (chargeOn lightPairs + chargeOn reversePairs) ∧
      pairAmount heavy heavy ≤ chargeOn (afterStrip S) := by
  have hi := strip_subset hs ht
  have hp : S ⊆ pending := fun _ h ↦ (Finset.mem_sdiff.mp (hi h)).1
  have h₁ : chargeOn (afterStrip S) + chargeOn S = amount := remove_price hp
  have h₂ : chargeOn (AllSlabs.otherEntries \ S) + chargeOn S = AllSlabs.otherAmount :=
    remove_price hs
  have h₃ : chargeOn S ≤ balance := charge_mono hi
  constructor
  · linarith only [account,h₁,h₂]
  · linarith only [square_exact,h₁,h₃]

theorem post_price {S : Finset (Pattern × Pattern)} (hs : S ⊆ AllSlabs.otherEntries)
    (ht : ∀ m n, (m, n) ∈ S → m ∈ signedStrip ∧ n ∈ signedStrip) :
    chargeOn (AllSlabs.otherEntries \ S) ≤ chargeOn (afterStrip S) +
      0.01064683 * Real.sqrt (pairAmount heavy heavy) + 0.00000041 := by
  linarith only [(post_strip hs ht).1,light_price,reverse_price]

theorem tail_sufficient {S : Finset (Pattern × Pattern)} (hs : S ⊆ AllSlabs.otherEntries)
    (ht : ∀ m n, (m, n) ∈ S → m ∈ signedStrip ∧ n ∈ signedStrip)
    (h : chargeOn (afterStrip S) ≤ 0.00024432) :
    chargeOn (AllSlabs.otherEntries \ S) ≤ 0.00041118730 := by
  have hr : Real.sqrt (pairAmount heavy heavy) ≤ 0.015631 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,((post_strip hs ht).2.trans h).trans (by norm_num)⟩
  linarith only [post_price hs ht,hr,h]

end
end Aperanton.WilsonHaarContraction4D.ReturnedStrip
