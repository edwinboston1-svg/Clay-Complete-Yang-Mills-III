import Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
import Aperanton.CutLayerOfSU2LessTheTermsOfTheFourLinkWalksIsASumOverTheOtherChoicesOfSpins4D

/-!
# Which entries the four-walk estimate pays

Work with the degree-twelve polynomial and the two periods at the endpoint.
The spatial gauge projection of a four-walk assignment has rank one. The
factor sixteen from the four fundamental dimensions cancels the divisor
sixteen in the gauge integral. The two mixed orders remain in the
complement of the paid square. Only after this exact split do we apply
the mixed-row bound, including its squared-density cost.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
open scoped Finset

namespace Aperanton.WilsonHaarContraction4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_one)
open Aperanton.BallotMomentsOfSU2 (tiltPoly)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam continuous_walkFam
  sqChar lineChar lineSite card_plaquettes_side_four card_lines_side_four)
open Aperanton.SectorsOfTheFourLinkWalks4D (prod_four_of_support sector_sqChar sector_line)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ walkJ_injective sq_walkJ ln_walkJ
  sq_links_ne ln_links_ne)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private oneSpin scalar_eigen feature_price cell_price from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

/-- The exponent is the spin index. Each of the four positive links
is read once, including for a winding line. -/
def walkPattern (w : WalkIdx) : Pattern := walkJ 11 w

theorem walkPattern_injective : Function.Injective walkPattern := walkJ_injective 11

theorem eigen_one_poly : eigen 1 = fundamental := by
  have h₀ := face_moment endpoint 0
  have h₁ := face_moment endpoint 1
  simp only [spinChar_zero, mul_one] at h₀
  simp only [spinChar_one] at h₁
  rw [fundamental, h₀, h₁]
  change tiltPoly 13 1 endpoint / ((((1 : ℕ) : ℝ) + 1) * tiltPoly 13 0 endpoint) = _
  norm_num

private lemma on_four (f : Fin 13 → ℝ) (hf : f 0 = 1) (m : Pattern)
    {a b c d : Link3D Λ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : (m a : ℕ) = 1) (hb : (m b : ℕ) = 1) (hc : (m c : ℕ) = 1) (hd : (m d : ℕ) = 1)
    (h0 : ∀ e, e ≠ a → e ≠ b → e ≠ c → e ≠ d → (m e : ℕ) = 0) :
    (∏ e, f (m e)) = f 1 ^ 4 := by
  have ez (e) (h1 : e ≠ a) (h2 : e ≠ b) (h3 : e ≠ c) (h4 : e ≠ d) : f (m e) = 1 := by
    rw [show m e = 0 from Fin.ext (h0 e h1 h2 h3 h4), hf]
  rw [prod_four_of_support (fun e ↦ f (m e)) hab hac had hbc hbd hcd ez]
  rw [show m a = 1 from Fin.ext ha, show m b = 1 from Fin.ext hb,
      show m c = 1 from Fin.ext hc, show m d = 1 from Fin.ext hd]
  ring

set_option maxHeartbeats 1200000 in
-- Apply the actual four positive link identifications in each geometry.
private lemma prod_walkPattern (f : Fin 13 → ℝ) (hf : f 0 = 1) (w : WalkIdx) :
    (∏ e, f (walkPattern w e)) = f 1 ^ 4 := by
  cases w with
  | inl p =>
    obtain ⟨h1,h2,h3,h4,h0⟩ := sq_walkJ 11 p
    obtain ⟨a,b,c,d,e,g⟩ := sq_links_ne p
    exact on_four f hf (walkPattern (Sum.inl p)) a b c d e g h1 h2 h3 h4 h0
  | inr l =>
    obtain ⟨h1,h2,h3,h4,h0⟩ := ln_walkJ 11 l
    obtain ⟨a,b,c,d,e,g⟩ := ln_links_ne (lineSite l.1 l.2.1 l.2.2) l.1
    exact on_four f hf (walkPattern (Sum.inr l)) a b c d e g h1 h2 h3 h4 h0

theorem assignmentWeight_walk (w : WalkIdx) :
    assignmentWeight (walkPattern w) = fundamental ^ 4 := by
  rw [assignmentWeight, prod_walkPattern eigen scalar_eigen, eigen_one_poly]

set_option maxHeartbeats 1600000 in
-- The lower and upper fields in linkArg occur in the opposite order.
private lemma spin_walk_integral (w : WalkIdx) (X Y : Ω) :
    (∫ τ, ∏ e, spinChar (walkPattern w e) (linkArg τ Y X e) ∂siteHaar3D SU2Group Λ) =
      walkFam w Y * walkFam w X / 16 := by
  cases w with
  | inl p =>
    obtain ⟨h1,h2,h3,h4,h0⟩ := sq_walkJ 11 p
    exact sector_sqChar (fun _ ↦ by norm_num) p (fun e ↦ (walkPattern (Sum.inl p) e : ℕ))
      h1 h2 h3 h4 h0 Y X
  | inr l =>
    obtain ⟨h1,h2,h3,h4,h0⟩ := ln_walkJ 11 l
    exact sector_line (lineSite l.1 l.2.1 l.2.2) l.1 (fun e ↦ (walkPattern (Sum.inr l) e : ℕ))
      h1 h2 h3 h4 h0 Y X

set_option maxHeartbeats 1600000 in
-- Keep exactly the four dimension factors in the product integral.
/-- The physical projector of each of the 192 squares and 48 lines. -/
theorem physicalBlock_walk (w : WalkIdx) (X Y : Ω) :
    physicalBlock (walkPattern w) X Y = walkFam w X * walkFam w Y := by
  have hd := prod_walkPattern (fun i ↦ (i : ℝ) + 1) (by norm_num) w
  have hk (τ : Site3D Λ → SU2Group) :
      blockKernel (walkPattern w) (gauge3D τ X) Y =
        (2 : ℝ)^4 * ∏ e, spinChar (walkPattern w e) (linkArg τ Y X e) := by
    unfold blockKernel oneSpin
    rw [Finset.prod_mul_distrib, hd]
    norm_num [linkArg, gauge3D]
  unfold physicalBlock
  simp_rw [hk]
  rw [integral_const_mul, spin_walk_integral]
  ring

set_option maxHeartbeats 1600000 in
-- Evaluate both projected slots before simplifying their coefficients.
/-- Each cell retains its full Wilson mean subtraction, including an
equal or a repeated line. -/
theorem actualCell_walk (i j : WalkIdx) :
    actualCell (walkPattern i) (walkPattern j) =
      fundamental ^ 8 * (∫ X, source (walkFam i) X * walkFam j X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have ep (w : WalkIdx) :
      physicalBlock (walkPattern w) = fun X Y ↦ walkFam w X * walkFam w Y :=
    funext fun X ↦ funext fun Y ↦ physicalBlock_walk w X Y
  rw [← cell_price, ep i, ep j, assignmentWeight_walk, assignmentWeight_walk,
    feature_price (continuous_walkFam i) (continuous_walkFam j)]
  ring

def fourList : Finset Pattern :=
  Finset.univ.map ⟨walkPattern,walkPattern_injective⟩

def fourSquare : Finset (Pattern × Pattern) := fourList ×ˢ fourList

theorem fourList_card : fourList.card = 240 := by
  rw [fourList, Finset.card_map, Finset.card_univ]
  have h : Fintype.card WalkIdx = Fintype.card (Plaquette3D Λ) +
      Fintype.card (Fin 3 × ZMod (2 * 2) × ZMod (2 * 2)) := Fintype.card_sum
  rw [h, card_plaquettes_side_four, card_lines_side_four]

theorem fourSquare_card : fourSquare.card = 57600 := by
  rw [fourSquare, Finset.card_product, fourList_card]

set_option maxHeartbeats 1600000 in
-- Reindex twice by the injection on the physical assignments.
/-- The exact price of the block inside the signed budget. -/
theorem fourSquare_price :
    vacuum ^ 2 * sliceTotal ^ 4 * (∑ p ∈ fourSquare, actualCell p.1 p.2) =
      walkBlock * sliceTotal ^ 2 := by
  have he : ∑ p ∈ fourSquare, actualCell p.1 p.2 =
      fundamental ^ 8 * squareSum walkFam := by
    rw [fourSquare, Finset.sum_product, fourList, Finset.sum_map]
    simp_rw [Finset.sum_map]
    change (∑ i : WalkIdx, ∑ j : WalkIdx, actualCell (walkPattern i) (walkPattern j)) = _
    simp_rw [actualCell_walk]
    unfold squareSum
    simp_rw [Finset.mul_sum]
  rw [he, squareSum_eq continuous_walkFam, walkBlock]
  have hq := common_probability.1.ne'
  unfold sliceTotal
  field_simp

/-- No other entry is removed. In particular, both ordered rectangles
with exactly one index in the list remain. -/
def unpaidPairs : Finset (Pattern × Pattern) := Finset.univ \ fourSquare

theorem mem_unpaidPairs (m n : Pattern) :
    (m,n) ∈ unpaidPairs ↔ m ∉ fourList ∨ n ∉ fourList := by
  classical
  simp only [unpaidPairs, Finset.mem_sdiff, Finset.mem_univ, true_and, fourSquare,
    Finset.mem_product, not_and_or]

set_option maxHeartbeats 1600000 in
-- Split the complete ordered sum before removing the paid term.
/-- Equality at the original signed normalization, including the
nonnegative mismatch already credited from the full-period law. -/
theorem unpaid_exact :
    unpaid = vacuum ^ 2 * sliceTotal ^ 4 * (∑ p ∈ unpaidPairs, actualCell p.1 p.2) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  have h : (∑ p ∈ unpaidPairs, actualCell p.1 p.2) +
      (∑ p ∈ fourSquare, actualCell p.1 p.2) = ∑ p : Pattern × Pattern, actualCell p.1 p.2 :=
    Finset.sum_sdiff (Finset.subset_univ _)
  rw [unpaid, signedBudget_cells, ← h, mul_add, fourSquare_price, add_sub_cancel_right]


open private touches side_no_loop one_join cInt oriented_haar block_ct physical_invariant
  cont_pair_on from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks sqLinks lnLinks
  lineSite_add_one lineSite_add_two snd_of_mem_lnLinks fst_apply_of_mem_lnLinks
  walkJ_val_of_mem walkJ_val_of_not_mem)

local notation "ν₃" => siteHaar3D SU2Group Λ
local notation "μH" => probHaar SU2Group
local notation "Γ" => (Site3D Λ → SU2Group)

/-- Total spin index, counting a repeated link with its entire label. -/
def labelDegree (m : Pattern) : ℕ := ∑ e, (m e : ℕ)

open Aperanton.BallotMomentsOfSU2 (ballot ballot_zero_succ ballot_succ_zero ballot_succ_succ)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_add_two)

/-- Two raw fundamental occurrences have a scalar part and an index-two part. -/
theorem raw_square_channels (g : SU2Group) :
    (charPlaq SU2Group su2FundRep g) ^ 2 = 1 + spinChar 2 g := by
  have h := spinChar_add_two 0 g
  rw [spinChar_one, spinChar_zero] at h
  change spinChar 2 g = _ at h
  rw [h]
  ring

/-- The degree loss in a nonzero local Taylor coefficient is even. -/
theorem ballot_degree_drop (j k : ℕ) (h : ballot j k ≠ 0) :
    ∃ r : ℕ, j = k + 2 * r := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact (h (ballot_zero_succ k)).elim
  | succ j ih =>
    cases k with
    | zero =>
      rw [ballot_succ_zero] at h
      obtain ⟨r,hr⟩ := ih 1 h
      exact ⟨r+1, by omega⟩
    | succ k =>
      rw [ballot_succ_succ] at h
      by_cases hl : ballot j k = 0
      · rw [hl, zero_add] at h
        obtain ⟨r,hr⟩ := ih (k+2) h
        exact ⟨r+1, by omega⟩
      · obtain ⟨r,hr⟩ := ih k hl
        exact ⟨r, by omega⟩

/-- Each raw power contributes to the post-decomposition degree plus
twice a nonnegative integer. The raw total can exceed four even in
the leading block. -/
theorem projected_degree (m : Pattern) (j : Link3D Λ → ℕ)
    (h : ∀ e, ballot (j e) (m e) ≠ 0) :
    ∃ r : ℕ, (∑ e, j e) = labelDegree m + 2 * r := by
  choose r hr using fun e ↦ ballot_degree_drop _ _ (h e)
  refine ⟨∑ e, r e, ?_⟩
  rw [labelDegree, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ hr e

/-- The scalar edge has factor one in any assignment. Its polynomial
coefficient is in the vacuum and no adjacent nonzero edges are erased. -/
theorem scalar_bond (m : Pattern) (e : Link3D Λ) (he : m e = 0) (X Y : Ω) :
    assignmentWeight m = ∏ b ∈ Finset.univ.erase e, eigen (m b) ∧
    blockKernel m X Y = ∏ b ∈ Finset.univ.erase e,
      (((m b : ℝ) + 1) * spinChar (m b) (X b * (Y b)⁻¹)) := by
  constructor
  · rw [assignmentWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he, scalar_eigen,
      one_mul]
  · rw [blockKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp [oneSpin, spinChar_zero]

theorem labelDegree_walk (w : WalkIdx) : labelDegree (walkPattern w) = 4 := by
  apply (pow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  have h := prod_walkPattern (fun i ↦ (2 : ℝ) ^ (i : ℕ)) (by simp) w
  rw [Finset.prod_pow_eq_pow_sum] at h
  simpa only [Fin.val_one, pow_one, labelDegree] using h

private def atSite (z : Site3D Λ) (v : SU2Group) : Γ := fun y ↦ if z = y then v else 1

private lemma atSite_ct (z : Site3D Λ) : Continuous (atSite z) := by
  refine continuous_pi fun y ↦ ?_
  by_cases h : z = y
  · simp only [atSite, ite_eq_left h]
    exact continuous_id
  · simp only [atSite, ite_eq_right h]
    exact continuous_const

private lemma mean_oneSpin (n : ℕ) (hn : n ≠ 0) (Y : SU2Group) :
    ∫ u, oneSpin n u Y ∂μH = 0 := by
  have h := one_join 0 n 1 Y
  rw [ite_eq_right (Ne.symm hn)] at h
  simpa only [show ∀ u, oneSpin 0 1 u = 1 by simp [oneSpin, spinChar_zero], one_mul] using h

set_option maxHeartbeats 1200000 in
-- Treat a single incoming or outgoing edge with its original multiplicity.
private lemma endpoint_mean (n : ℕ) (hn : n ≠ 0) (e : Link3D Λ)
    (z : Site3D Λ) (hz : touches z e) (X Y : Ω) (τ : Γ) :
    (∫ v, oneSpin n (gauge3D τ (gauge3D (atSite z v) X) e) (Y e) ∂μH) = 0 := by
  let F := fun a ↦ oneSpin n a (Y e)
  have h := side_no_loop e.1 e.2
  rcases hz with rfl | rfl
  · have hw (v : SU2Group) :
        gauge3D τ (gauge3D (atSite e.1 v) X) e =
          orient false (τ e.1) (X e * (τ (shiftSite3D e.1 e.2))⁻¹) v := by
      simp [gauge3D, atSite, h, orient, mul_assoc]
    simp_rw [hw]
    exact (oriented_haar false _ _ F).trans (mean_oneSpin n hn _)
  · have hw (v : SU2Group) :
        gauge3D τ (gauge3D (atSite (shiftSite3D e.1 e.2) v) X) e =
          orient true (τ e.1 * X e) ((τ (shiftSite3D e.1 e.2))⁻¹) v := by
      simp [gauge3D, atSite, Ne.symm h, orient, mul_assoc]
    simp_rw [hw]
    exact (oriented_haar true _ _ F).trans (mean_oneSpin n hn _)

set_option maxHeartbeats 3000000 in
-- Freeze the gauge record and separate the only variable matrix factor.
private lemma leaf_integral (m : Pattern) (z : Site3D Λ) (e : Link3D Λ)
    (he : (m e : ℕ) ≠ 0) (hz : z = e.1 ∨ z = shiftSite3D e.1 e.2)
    (hu : ∀ b : Link3D Λ, b ≠ e → (z = b.1 ∨ z = shiftSite3D b.1 b.2) → (m b : ℕ) = 0)
    (X Y : Ω) (τ : Γ) :
    (∫ v, blockKernel m (gauge3D τ (gauge3D (atSite z v) X)) Y ∂μH) = 0 := by
  let G := fun (v : SU2Group) (τ : Γ) ↦ gauge3D τ (gauge3D (atSite z v) X)
  let C := ∏ b ∈ Finset.univ.erase e, oneSpin (m b) (gauge3D τ X b) (Y b)
  have fac (v : SU2Group) : blockKernel m (G v τ) Y =
      oneSpin (m e) (G v τ e) (Y e) * C := by
    refine (Finset.mul_prod_erase Finset.univ
      (fun b ↦ oneSpin (m b) (G v τ b) (Y b)) (Finset.mem_univ e)).symm.trans ?_
    refine congrArg (fun x : ℝ ↦ oneSpin (m e) (G v τ e) (Y e) * x) ?_
    unfold C
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    by_cases h : touches z b
    · rw [hu b (Finset.mem_erase.mp hb).1 h]
      simp [oneSpin, spinChar_zero]
    · have h₁ : z ≠ b.1 := fun h' ↦ h (Or.inl h')
      have h₂ : z ≠ shiftSite3D b.1 b.2 := fun h' ↦ h (Or.inr h')
      simp [G, gauge3D, atSite, h₁, h₂]
  have eq : (∫ v, blockKernel m (G v τ) Y ∂μH) =
      ∫ v, oneSpin (m e) (G v τ e) (Y e) * C ∂μH :=
    integral_congr_ae (Filter.Eventually.of_forall fac)
  refine eq.trans ?_
  rw [integral_mul_const]
  exact mul_eq_zero_of_left (endpoint_mean _ he e z hz X Y τ) C

private lemma leaf_swap (F : SU2Group → Γ → ℝ) (c : ℝ)
    (hc : Continuous fun p : SU2Group × Γ ↦ F p.1 p.2)
    (hv : ∀ v, (∫ τ, F v τ ∂ν₃) = c)
    (ht : ∀ τ, (∫ v, F v τ ∂μH) = 0) : c = 0 := by
  have h : (∫ v, ∫ τ, F v τ ∂ν₃ ∂μH) = ∫ τ, ∫ v, F v τ ∂μH ∂ν₃ :=
    integral_integral_swap (cInt ((μH).prod ν₃) hc)
  simpa only [hv, ht, integral_const, probReal_univ, one_smul, integral_zero] using h

set_option maxHeartbeats 3700000 in
-- Compose the two gauge maps before evaluating the kernel.
private lemma continuous_leaf_map (z : Site3D Λ) (X : Ω) :
    Continuous (fun p : SU2Group × Γ ↦ gauge3D p.2 (gauge3D (atSite z p.1) X)) := by
  let g := gauge3D (M := Λ) (H := SU2Group)
  have hg : Continuous (fun p : Γ × Ω ↦ g p.1 p.2) :=
    continuous_gauge3D_pair SU2Group (M := Λ)
  have hu : Continuous (fun p : SU2Group × Γ ↦ g (atSite z p.1) X) :=
    cont_pair_on g hg (fun p : SU2Group × Γ ↦ atSite z p.1) (fun _ ↦ X)
      ((atSite_ct z).comp continuous_fst) continuous_const
  exact cont_pair_on g hg (fun p : SU2Group × Γ ↦ p.2)
    (fun p ↦ g (atSite z p.1) X) continuous_snd hu

set_option maxHeartbeats 3700000 in
-- Use joint continuity on the actual product of the site and link variables.
private lemma continuous_leaf_kernel (m : Pattern) (z : Site3D Λ) (X Y : Ω) :
    Continuous (fun p : SU2Group × Γ ↦
      blockKernel m (gauge3D p.2 (gauge3D (atSite z p.1) X)) Y) :=
  cont_pair_on (blockKernel m) (block_ct m)
    (fun p : SU2Group × Γ ↦ gauge3D p.2 (gauge3D (atSite z p.1) X)) (fun _ ↦ Y)
    (continuous_leaf_map z X) continuous_const

set_option maxHeartbeats 3800000 in
-- Transport the vanishing one-link integral through the site projection.
/-- An edge ending at an otherwise empty site vanishes in the physical
kernel for every nonzero label, including even ones. -/
theorem physicalBlock_leaf (m : Pattern) (z : Site3D Λ) (e : Link3D Λ)
    (he : (m e : ℕ) ≠ 0) (hz : z = e.1 ∨ z = shiftSite3D e.1 e.2)
    (hu : ∀ b : Link3D Λ, b ≠ e → (z = b.1 ∨ z = shiftSite3D b.1 b.2) → (m b : ℕ) = 0)
    (X Y : Ω) : physicalBlock m X Y = 0 := by
  refine leaf_swap
    (fun v τ ↦ blockKernel m (gauge3D τ (gauge3D (atSite z v) X)) Y)
    (physicalBlock m X Y) (continuous_leaf_kernel m z X Y) ?_
    (leaf_integral m z e he hz hu X Y)
  intro v
  change physicalBlock m (gauge3D (atSite z v) X) Y = physicalBlock m X Y
  exact physical_invariant m (atSite z v) X Y

open private read_physical siteSign from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mem_center su2NegOne_mul_self)

/-- A star flip includes both the incoming and outgoing positive links.
On side four a bond cannot have the selected vertex as both endpoints. -/
theorem star_is_gauge (z : Site3D Λ) (X : Ω) :
    starFlip z * X = gauge3D (siteSign z) X := by
  have hv : su2NegOne⁻¹ = su2NegOne := inv_eq_of_mul_eq_one_right su2NegOne_mul_self
  have hc (x : SU2Group) : x * su2NegOne = su2NegOne * x :=
    Subgroup.mem_center_iff.mp su2NegOne_mem_center x
  funext e
  have h := side_no_loop e.1 e.2
  by_cases a : z = e.1
  · simp [starFlip, touches, gauge3D, siteSign, a, h]
  · by_cases b : z = shiftSite3D e.1 e.2
    · have c : shiftSite3D e.1 e.2 ≠ e.1 := h.symm
      simp [starFlip, touches, gauge3D, siteSign, b, c, hv, hc]
    · simp [starFlip, touches, gauge3D, siteSign, a, b]

/-- This is a zero of a single physical projector before multiplying
by any other column or evaluating the Wilson density. -/
theorem odd_star_vanishes (m : Pattern) (z : Site3D Λ) (X Y : Ω)
    (ho : Odd (starCount z m)) : physicalBlock m X Y = 0 := by
  have h := star_read z m (physicalBlock m Y) X
  rw [read_physical, star_is_gauge, physical_symmetric m Y (gauge3D _ _),
    physical_invariant,physical_symmetric m Y X,ho.neg_one_pow,neg_one_mul] at h
  linarith only [h]

theorem even_stars {m n : Pattern} (h : actualCell m n ≠ 0) (z : Site3D Λ) :
    Even (starCount z m) := by
  refine Nat.not_odd_iff_even.mp fun ho ↦ h ?_
  simp [actualCell, source, fun X Y ↦ odd_star_vanishes m z X Y ho]

theorem scalarCell (n : Pattern) : actualCell 0 n = 0 := by
  have ht : ∀ Z X, physicalBlock 0 Z X = 1 := by
    simp [physicalBlock, blockKernel, oneSpin, spinChar_zero]
  simp [actualCell, source, ht, common_probability.2]

private lemma zero_cell_of_leaf (m n : Pattern) (z : Site3D Λ) (e : Link3D Λ)
    (he : (m e : ℕ) ≠ 0) (hz : touches z e)
    (hu : ∀ b, b ≠ e → touches z b → (m b : ℕ) = 0) : actualCell m n = 0 := by
  simp [actualCell, source, physicalBlock_leaf m z e he hz hu]

private def active (m : Pattern) := Finset.univ.filter (fun e ↦ (m e : ℕ) ≠ 0)

private lemma active_mem {m : Pattern} {e : Link3D Λ} :
    e ∈ active m ↔ (m e : ℕ) ≠ 0 := by simp [active]

private lemma active_card (m : Pattern) : (active m).card ≤ labelDegree m := by
  calc
    _ = ∑ _e ∈ active m, 1 := by simp
    _ ≤ ∑ e ∈ active m, (m e : ℕ) :=
      Finset.sum_le_sum fun _ he ↦ Nat.one_le_iff_ne_zero.mpr (active_mem.mp he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Nat.zero_le _)

private lemma has_next {m n : Pattern} (h : actualCell m n ≠ 0)
    (z : Site3D Λ) (e : Link3D Λ) (he : e ∈ active m) (hz : touches z e) :
    ∃ f ∈ active m, f ≠ e ∧ touches z f := by
  by_contra hn
  exact h (zero_cell_of_leaf m n z e (active_mem.mp he) hz fun b hb ht ↦
    Classical.byContradiction fun h' ↦ hn ⟨b, active_mem.mpr h', hb, ht⟩)


/-! #### Four steps on the periodic slice -/

private abbrev Dir := Fin 3 × Bool

private def axisVec (i : Fin 3) : Site3D Λ := fun k ↦ if k = i then 1 else 0
private def inc (d : Dir) : Site3D Λ := if d.2 then axisVec d.1 else -axisVec d.1
private def opp (d : Dir) : Dir := (d.1, !d.2)
private def nextSite (x : Site3D Λ) (d : Dir) := x + inc d
private def bond (x : Site3D Λ) (d : Dir) : Link3D Λ :=
  (if d.2 then x else nextSite x d, d.1)

private lemma shift_plus (x : Site3D Λ) (i : Fin 3) :
    shiftSite3D x i = x + axisVec i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [shiftSite3D, axisVec]
  · simp [shiftSite3D, axisVec, h]

private lemma at_bond (x z : Site3D Λ) (d : Dir) :
    touches z (bond x d) ↔ z = x ∨ z = nextSite x d := by
  obtain ⟨i, b⟩ := d
  cases b <;> simp [touches, bond, nextSite, inc, shift_plus, or_comm]

private lemma bond_ne (x : Site3D Λ) (d : Dir) : x ≠ nextSite x d := by
  intro h
  have he : ∀ d : Dir, inc d d.1 ≠ 0 := by decide
  apply he d
  have eq : (0 : Site3D Λ) = inc d := add_left_cancel ((add_zero x).trans h)
  exact congrFun eq.symm _

private lemma face_out (x : Site3D Λ) (e : Link3D Λ) (h : touches x e) :
    ∃ d : Dir, bond x d = e := by
  obtain ⟨y,i⟩ := e
  change x = y ∨ x = shiftSite3D y i at h
  rcases h with rfl | rfl
  · exact ⟨(i,true),rfl⟩
  · exact ⟨(i,false), by simp [bond, nextSite, inc, shift_plus]⟩

private lemma along {m : Pattern}
    (h : ∀ (z : Site3D Λ) (e : Link3D Λ), e ∈ active m → touches z e →
      ∃ f ∈ active m, f ≠ e ∧ touches z f)
    (x : Site3D Λ) (d : Dir) (hd : bond x d ∈ active m) :
    ∃ b : Dir, b ≠ opp d ∧ bond (nextSite x d) b ∈ active m := by
  obtain ⟨e, he, hne, ht⟩ :=
    h _ _ hd ((at_bond x _ d).mpr (Or.inr rfl))
  obtain ⟨b, rfl⟩ := face_out _ _ ht
  refine ⟨b, ?_, he⟩
  intro hbd
  apply hne
  subst b
  obtain ⟨i, p⟩ := d
  cases p <;> simp [opp, bond, nextSite, inc]

private lemma forward {m n : Pattern} (h : actualCell m n ≠ 0)
    (x : Site3D Λ) (d : Dir) (hd : bond x d ∈ active m) :
    ∃ b : Dir, b ≠ opp d ∧ bond (nextSite x d) b ∈ active m := by
  exact along (has_next h) x d hd

private lemma two_steps (x : Site3D Λ) (a b : Dir) (h : b ≠ opp a) :
    x ≠ nextSite (nextSite x a) b := by
  have t : ∀ a b : Dir, b ≠ opp a → ¬ ∀ i, inc a i + inc b i = 0 := by decide +kernel
  intro he
  unfold nextSite at he
  rw [add_assoc] at he
  have ht : inc a + inc b = 0 := add_left_cancel (he.symm.trans (add_zero x).symm)
  exact t a b h fun i ↦ congrFun ht i

set_option maxHeartbeats 1500000 in
-- Test the three displacement coordinates in Z/4 at each direction triple.
private lemma three_steps (x : Site3D Λ) (a b c : Dir) :
    x ≠ nextSite (nextSite (nextSite x a) b) c := by
  have t : ∀ a b c : Dir, ¬ ∀ i, inc a i + inc b i + inc c i = 0 := by decide +kernel
  intro he
  unfold nextSite at he
  rw [add_assoc x, add_assoc x] at he
  have ht : inc a + inc b + inc c = 0 := add_left_cancel (he.symm.trans (add_zero x).symm)
  exact t a b c fun i ↦ congrFun ht i

set_option maxHeartbeats 4000000 in
-- Only the directions are enumerated. Positions and spin weights remain arbitrary.
private lemma four_steps (x : Site3D Λ) (i : Fin 3) (b c d : Dir)
    (hb : b ≠ opp (i, true)) (hc : c ≠ opp b) (hd : d ≠ opp c)
    (he : x = nextSite (nextSite (nextSite (nextSite x (i, true)) b) c) d) :
    (b = (i,true) ∧ c = (i,true) ∧ d = (i,true)) ∨
      (i ≠ b.1 ∧ c = (i,false) ∧ d = opp b) := by
  have t : ∀ (i : Fin 3) (b c d : Dir), b ≠ opp (i,true) → c ≠ opp b → d ≠ opp c →
      (∀ k, inc (i,true) k + inc b k + inc c k + inc d k = 0) →
      (b = (i,true) ∧ c = (i,true) ∧ d = (i,true)) ∨
      (i ≠ b.1 ∧ c = (i,false) ∧ d = opp b) := by decide +kernel
  unfold nextSite at he
  rw [add_assoc x, add_assoc x, add_assoc x] at he
  have ht : inc (i,true) + inc b + inc c + inc d = 0 :=
    add_left_cancel (he.symm.trans (add_zero x).symm)
  exact t i b c d hb hc hd fun k ↦ congrFun ht k

private lemma line_subset (x : Site3D Λ) (i : Fin 3) :
    ∃ w, walkLinks w ⊆ ({(x,i), (x + axisVec i,i), (x + axisVec i + axisVec i,i),
      (x + axisVec i + axisVec i + axisVec i,i)} : Finset (Link3D Λ)) := by
  let l := (i, x (i+1), x (i+2))
  refine ⟨Sum.inr l, ?_⟩
  intro e he
  change e ∈ lnLinks l at he
  have hk : ∀ k, k ≠ i → e.1 k = x k := by
    intro k hn
    have heq := fst_apply_of_mem_lnLinks he (c := k) hn
    rcases (show ∀ a b : Fin 3, b ≠ a → b = a+1 ∨ b = a+2 by decide) i k hn with rfl | rfl
    · exact heq.trans (lineSite_add_one _ _ _)
    · exact heq.trans (lineSite_add_two _ _ _)
  have hi : e.2 = i := snd_of_mem_lnLinks he
  have ht : ∀ u v : ZMod (2*2), u = v ∨ u = v+1 ∨ u = v+1+1 ∨ u = v+1+1+1 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases ht (e.1 i) (x i) with h | h | h | h
  · exact Or.inl (Prod.ext (funext fun k ↦ if hz : k = i then hz.symm ▸ h else hk k hz) hi)
  · refine Or.inr (Or.inl (Prod.ext ?_ hi))
    funext k
    by_cases hz : k = i
    · subst k
      simpa [axisVec] using h
    · simp [axisVec, hz, hk k hz]
  · refine Or.inr (Or.inr (Or.inl (Prod.ext ?_ hi)))
    funext k
    by_cases hz : k = i
    · subst k
      simpa [axisVec] using h
    · simp [axisVec, hz, hk k hz]
  · refine Or.inr (Or.inr (Or.inr (Prod.ext ?_ hi)))
    funext k
    by_cases hz : k = i
    · subst k
      simpa [axisVec] using h
    · simp [axisVec, hz, hk k hz]

private lemma square_subset (x : Site3D Λ) (i j : Fin 3) (hne : i ≠ j) :
    ∃ w, walkLinks w ⊆ ({(x,i), (x + axisVec i,j), (x + axisVec j,i), (x,j)} :
      Finset (Link3D Λ)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨Sum.inl (x, ⟨(i,j),h⟩), ?_⟩
    simp [walkLinks, sqLinks, shift_plus]
  · refine ⟨Sum.inl (x, ⟨(j,i),h⟩), ?_⟩
    intro e he
    change e ∈ sqLinks (x, ⟨(j,i),h⟩) at he
    simp only [sqLinks, shift_plus, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto

private lemma circuit_subset (x : Site3D Λ) (i : Fin 3) (b c d : Dir)
    (hb : b ≠ opp (i, true)) (hc : c ≠ opp b) (hd : d ≠ opp c)
    (he : x = nextSite (nextSite (nextSite (nextSite x (i, true)) b) c) d) :
    ∃ w, walkLinks w ⊆ ({(x,i), bond (nextSite x (i,true)) b,
      bond (nextSite (nextSite x (i,true)) b) c,
      bond (nextSite (nextSite (nextSite x (i,true)) b) c) d} : Finset (Link3D Λ)) := by
  rcases four_steps x i b c d hb hc hd he with ⟨rfl,rfl,rfl⟩ | ⟨h,rfl,rfl⟩
  · exact line_subset x i
  obtain ⟨j,s⟩ := b
  change i ≠ j at h
  cases s
  · obtain ⟨w, hw⟩ := square_subset (x + -axisVec j) i j h
    refine ⟨w, ?_⟩
    intro e he'
    have h' := hw he'
    have h₁ : x + axisVec i + -axisVec j = x + -axisVec j + axisVec i := by abel
    simp [bond, nextSite, opp, inc, h₁] at h' ⊢
    tauto
  · obtain ⟨w, hw⟩ := square_subset x i j h
    refine ⟨w, ?_⟩
    have h₁ : x + axisVec i + axisVec j + -axisVec i = x + axisVec j := by abel
    simpa [bond, nextSite, inc, opp, h₁] using hw


private lemma exhaust_four {α : Type} [DecidableEq α] {S : Finset α} {a b c d : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h : S.card ≤ 4) :
    ({a,b,c,d} : Finset α) = S := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)))
  · simpa [hab,hac,had,hbc,hbd,hcd] using h

private lemma different_bonds (x y : Site3D Λ) (a b : Dir)
    (h₁ : x ≠ y) (h₂ : x ≠ nextSite y b) : bond x a ≠ bond y b := by
  intro he
  have ht : touches x (bond x a) := (at_bond _ _ _).mpr (Or.inl rfl)
  rw [he, at_bond] at ht
  exact ht.elim h₁ h₂

set_option maxHeartbeats 2500000 in
-- Follow the occupied links without retracing.
private lemma forced_loop {m : Pattern}
    (h : ∀ (z : Site3D Λ) (e : Link3D Λ), e ∈ active m → touches z e →
      ∃ f ∈ active m, f ≠ e ∧ touches z f)
    (h₀ : (active m).Nonempty)
    (hsize : labelDegree m ≤ 4) : ∃ w, walkLinks w ⊆ active m := by
  obtain ⟨⟨x,i⟩,ha⟩ := h₀
  let a : Dir := (i,true)
  let y := nextSite x a
  change bond x a ∈ active m at ha
  obtain ⟨b,hba,hb⟩ := along h x a ha
  let z := nextSite y b
  obtain ⟨c,hcb,hc⟩ := along h y b hb
  let u := nextSite z c
  obtain ⟨d,hdc,hd⟩ := along h z c hc
  have hxy : x ≠ y := bond_ne x a
  have hxz : x ≠ z := two_steps x a b hba
  have hxu : x ≠ u := three_steps x a b c
  have hyz : y ≠ z := bond_ne y b
  have hyu : y ≠ u := two_steps y b c hcb
  have hzu : z ≠ u := bond_ne z c
  have he : ({bond x a,bond y b,bond z c,bond u d} : Finset (Link3D Λ)) = active m :=
    exhaust_four ha hb hc hd (different_bonds x y a b hxy hxz)
      (different_bonds x z a c hxz hxu) (different_bonds u x d a hxu.symm hyu.symm).symm
      (different_bonds y z b c hyz hyu) (different_bonds u y d b hyu.symm hzu.symm).symm
      (different_bonds z u c d hzu (two_steps z c d hdc))
      ((active_card m).trans hsize)
  obtain ⟨e,hem,hne,ht⟩ := h x _ ha ((at_bond x x a).mpr (Or.inl rfl))
  rw [← he] at hem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hem
  have hclose : x = nextSite u d := by
    rcases hem with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact False.elim (((at_bond _ _ _).mp ht).elim hxy hxz)
    · exact False.elim (((at_bond _ _ _).mp ht).elim hxz hxu)
    · exact ((at_bond _ _ _).mp ht).resolve_left hxu
  obtain ⟨w,hw⟩ := circuit_subset x i b c d hba hcb hdc hclose
  refine ⟨w, ?_⟩
  rw [← he]
  exact hw

set_option maxHeartbeats 1600000 in
-- The full label sum, and not just the number of occupied links, is bounded.
/-- Converse at degree four. A nonzero entry with a low first index
forces its entire assignment to be one of the 240 minimal words. -/
theorem low_is_walk {m n : Pattern} (h : actualCell m n ≠ 0) (hsize : labelDegree m ≤ 4) :
    ∃ w, walkPattern w = m := by
  have h₀ : (active m).Nonempty := by
    by_contra hc
    have hm : m = 0 := by
      funext e
      apply Fin.ext
      exact Classical.byContradiction fun hn ↦ hc ⟨e,active_mem.mpr hn⟩
    apply h
    rw [hm, scalarCell]
  obtain ⟨w, hw⟩ := forced_loop (has_next h) h₀ hsize
  have hl (e : Link3D Λ) : (walkPattern w e : ℕ) ≤ (m e : ℕ) := by
    by_cases he : e ∈ walkLinks w
    · exact (walkJ_val_of_mem (N := 11) he).le.trans
        (Nat.one_le_iff_ne_zero.mpr (active_mem.mp (hw he)))
    · exact (walkJ_val_of_not_mem (N := 11) he).le.trans (Nat.zero_le _)
  refine ⟨w, ?_⟩
  funext e
  apply Fin.ext
  by_contra hn
  have hlt : labelDegree (walkPattern w) < labelDegree m :=
    Finset.sum_lt_sum (fun b _ ↦ hl b) ⟨e,Finset.mem_univ _,lt_of_le_of_ne (hl e) hn⟩
  rw [labelDegree_walk] at hlt
  exact (not_lt_of_ge hsize) hlt


/-- The degree of every contributing first index is even. -/
theorem evenCell {m n : Pattern} (h : actualCell m n ≠ 0) : Even (labelDegree m) := by
  let A := fun i : Fin 3 ↦ ∑ e : Link3D Λ, if e.2 = i then (m e : ℕ) else 0
  have ha (i : Fin 3) : Even (A i) := by
    refine Nat.not_odd_iff_even.mp fun ho ↦ h ?_
    simp [actualCell, source, fun X Y ↦ odd_axis_vanishes m i X Y ho]
  have he : ∑ i, A i = labelDegree m := by
    unfold A labelDegree
    rw [Finset.sum_comm]
    simp
  rw [← he, Fin.sum_univ_three]
  exact ((ha 0).add (ha 1)).add (ha 2)

theorem degree_walk_mem {m : Pattern} (hm : m ∈ fourList) : labelDegree m = 4 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
  exact labelDegree_walk i

/-- In either order all entries outside the block, in the equivalent
membership form of `mem_unpaidPairs`, involve degree at least six. -/
theorem unpaid_degree {m n : Pattern} (hp : m ∉ fourList ∨ n ∉ fourList)
    (h : actualCell m n ≠ 0) : 6 ≤ labelDegree m ∨ 6 ≤ labelDegree n := by
  have hi {i j : Pattern} (hne : actualCell i j ≠ 0) (hi : i ∉ fourList) :
      6 ≤ labelDegree i := by
    have hn : ¬ labelDegree i ≤ 4 := by
      intro hs
      obtain ⟨w, hw⟩ := low_is_walk hne hs
      exact hi (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
    obtain ⟨k,hk⟩ := evenCell hne
    omega
  exact Or.imp (hi h) (hi (i := n) (j := m) (by rwa [actualCell_comm])) hp

/-! #### The complete two-period sum by total index -/

/-- All unpriced first indices below the cutoff. The four-walk list
is kept separately since its cross entries are still required. -/
def middleList (N : ℕ) : Finset Pattern :=
  Finset.univ.filter fun m ↦ 6 ≤ labelDegree m ∧ Even (labelDegree m) ∧ labelDegree m < N

def upperList (N : ℕ) : Finset Pattern :=
  Finset.univ.filter fun m ↦ N ≤ labelDegree m ∧ Even (labelDegree m)

def pairAmount (A B : Finset Pattern) : ℝ := ∑ m ∈ A, ∑ n ∈ B, actualCell m n

/-- Both indices pass their own vertex test, including when they
have the same set of odd stars. -/
theorem pair_even_stars (A B : Finset Pattern) :
    pairAmount A B =
    pairAmount (A.filter fun m ↦ ∀ z, Even (starCount z m))
      (B.filter fun n ↦ ∀ z, Even (starCount z n)) := by
  classical
  unfold pairAmount
  symm
  calc
    _ = ∑ m ∈ A.filter (fun m ↦ ∀ z, Even (starCount z m)), ∑ n ∈ B, actualCell m n := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn he
      rw [actualCell_comm]
      exact Classical.byContradiction fun h ↦ he (Finset.mem_filter.mpr ⟨hn,even_stars h⟩)
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm he ↦ ?_
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      exact Classical.byContradiction fun h ↦ he (Finset.mem_filter.mpr ⟨hm,even_stars h⟩)

private lemma pair_swap (A B : Finset Pattern) : pairAmount A B = pairAmount B A := by
  unfold pairAmount
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ actualCell_comm m n

private lemma partition_row (N : ℕ) (hN : 6 ≤ N) (n : Pattern) :
    ∑ m, actualCell m n = (∑ m ∈ fourList, actualCell m n) +
      (∑ m ∈ middleList N, actualCell m n) + ∑ m ∈ upperList N, actualCell m n := by
  have hd : Disjoint fourList (middleList N) := by
    refine Finset.disjoint_left.mpr fun m hm ht ↦ ?_
    have hs := degree_walk_mem hm
    have hx := (Finset.mem_filter.mp ht).2.1
    omega
  have hu : Disjoint (fourList ∪ middleList N) (upperList N) := by
    refine Finset.disjoint_left.mpr fun m hm ht ↦ ?_
    have hx := (Finset.mem_filter.mp ht).2.1
    rcases Finset.mem_union.mp hm with h₁ | h₂
    · have := degree_walk_mem h₁
      omega
    · exact (not_lt_of_ge hx) (Finset.mem_filter.mp h₂).2.2.2
  rw [← Finset.sum_union hd, ← Finset.sum_union hu]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  by_contra h
  apply hm
  have he := evenCell h
  by_cases h₀ : m ∈ fourList
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h₀)
  have hs : 6 ≤ labelDegree m := by
    by_contra hn
    obtain ⟨k,hk⟩ := he
    obtain ⟨w,hw⟩ := low_is_walk h (by omega)
    exact h₀ (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
  rcases lt_or_ge (labelDegree m) N with hl | hl
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, he, hl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, he⟩)

private lemma split_amount (N : ℕ) (hN : 6 ≤ N) (A : Finset Pattern) :
    pairAmount Finset.univ A = pairAmount fourList A +
      pairAmount (middleList N) A + pairAmount (upperList N) A := by
  unfold pairAmount
  rw [Finset.sum_comm, Finset.sum_comm (s := fourList),
    Finset.sum_comm (s := middleList N), Finset.sum_comm (s := upperList N)]
  simp_rw [partition_row N hN, Finset.sum_add_distrib]

/-- Low entries still owed, including both orders against the 240 walks. -/
def middleCharge (N : ℕ) : ℝ :=
  2 * pairAmount fourList (middleList N) + pairAmount (middleList N) (middleList N)

/-- Each high-high ordered pair appears once. The two other rectangles
each occur twice by symmetry of the centered covariance. -/
def upperCharge (N : ℕ) : ℝ :=
  2 * pairAmount fourList (upperList N) + 2 * pairAmount (middleList N) (upperList N) +
    pairAmount (upperList N) (upperList N)

set_option maxHeartbeats 1500000 in
-- Use the disjoint three-way split in both slots, then remove the paid square.
theorem unpaid_pairs_split (N : ℕ) (hN : 6 ≤ N) :
    ∑ p ∈ unpaidPairs, actualCell p.1 p.2 = middleCharge N + upperCharge N := by
  have h : (∑ p ∈ unpaidPairs, actualCell p.1 p.2) + pairAmount fourList fourList =
      pairAmount Finset.univ Finset.univ := by
    have h₀ : (∑ p ∈ unpaidPairs, actualCell p.1 p.2) +
        (∑ p ∈ fourSquare, actualCell p.1 p.2) = ∑ p : Pattern × Pattern, actualCell p.1 p.2 :=
      Finset.sum_sdiff (Finset.subset_univ _)
    rw [fourSquare, Finset.sum_product, Fintype.sum_prod_type] at h₀
    exact h₀
  rw [split_amount N hN, pair_swap fourList Finset.univ, pair_swap (middleList N) Finset.univ,
    pair_swap (upperList N) Finset.univ, split_amount N hN, split_amount N hN, split_amount N hN,
    pair_swap (middleList N) fourList, pair_swap (upperList N) fourList,
    pair_swap (upperList N) (middleList N)] at h
  unfold middleCharge upperCharge
  linarith only [h]

/-- Exact remaining signed quantity with the mismatch credit used once. -/
theorem unpaid_split (N : ℕ) (hN : 6 ≤ N) :
    unpaid = vacuum ^ 2 * sliceTotal ^ 4 * (middleCharge N + upperCharge N) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  rw [unpaid_exact, unpaid_pairs_split N hN]

/-- Row costs use the mask of the centered density, before the square. -/
def liftedCost (A : Finset Pattern) : ℝ :=
  ∑ m ∈ A, assignmentWeight m * ∫ Z, subsetCost (source (physicalBlock m Z)) ∂μ₃

def maskBill (N : ℕ) : ℝ :=
  (0.23527 / (13 / 20)) ^ N * (2 * liftedCost fourList + 2 * liftedCost (middleList N) +
    liftedCost (upperList N))

private lemma rows_le (A : Finset Pattern) (N : ℕ) :
    pairAmount A (upperList N) ≤ (0.23527 / (13 / 20)) ^ N * liftedCost A := by
  unfold pairAmount liftedCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [mul_left_comm ((0.23527 / (13 / 20) : ℝ) ^ N)]
  exact actual_mixed_tail m N (upperList N) (fun _ hn ↦ (Finset.mem_filter.mp hn).2.1)

theorem upperCharge_le (N : ℕ) : upperCharge N ≤ maskBill N := by
  unfold upperCharge maskBill
  linarith only [rows_le fourList N, rows_le (middleList N) N, rows_le (upperList N) N]


open private physical_col projected_source_ct read_eq mixed_row_ct projected_mask_ct
  assignmentWeight_nn from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9400000 in
-- Preserve the extra factor from the degree-forty axis cover through both integrals.
private lemma first_forty (m : Pattern) :
    (1.166 : ℝ) * (∑ n ∈ upperList 40, actualCell m n) ≤
      assignmentWeight m * ((0.23527 / (13 / 20)) ^ 40 *
        ∫ Z, subsetCost (source (physicalBlock m Z)) ∂μ₃) := by
  have h (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm (1.166 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ h n), ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ (fun n _ ↦ h n)).const_mul _)
    ((cInt μ₃ (projected_mask_ct m)).const_mul _) (fun Z ↦ ?_)
  have hz : Continuous (source (physicalBlock m Z)) :=
    cont_pair_on (fun Y X ↦ source (physicalBlock m Y) X) (projected_source_ct m)
      (fun _ : Ω ↦ Z) (fun X ↦ X) continuous_const continuous_id
  have he (n : Pattern) : mixedRow (physicalBlock m Z) n =
      ∫ X, readBlock (source (physicalBlock m Z)) n X ^ 2 ∂μ₃ := by
    exact read_eq (physical_col m Z) n
  simp_rw [he]
  exact projection_forty hz (upperList 40) (fun _ hn ↦ (Finset.mem_filter.mp hn).2.1)

private lemma rows_forty (A : Finset Pattern) :
    1.166 * pairAmount A (upperList 40) ≤ (0.23527 / (13 / 20)) ^ 40 * liftedCost A := by
  unfold pairAmount liftedCost
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [mul_left_comm ((0.23527 / (13 / 20) : ℝ) ^ 40)]
  exact first_forty m

/-- The bound at forty covers both mixed orders and every high-high
entry, with no unpriced multiplicity in the spectral sum. -/
theorem upperCharge_forty : 1.166 * upperCharge 40 ≤ maskBill 40 := by
  unfold upperCharge maskBill
  linarith only [rows_forty fourList, rows_forty (middleList 40), rows_forty (upperList 40)]

def fortyNorm : ℝ :=
  2 * liftedCost fourList + 2 * liftedCost (middleList 40) + liftedCost (upperList 40)

theorem upperCharge_forty_numeric :
    upperCharge 40 ≤ 0.000000000000000001903 * fortyNorm := by
  have hp : 0 ≤ upperCharge 40 := by
    have h (A : Finset Pattern) : 0 ≤ pairAmount A (upperList 40) :=
      Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ actualCell_nonneg m n
    unfold upperCharge
    linarith only [h fourList, h (middleList 40), h (upperList 40)]
  have hu : 1.166 * upperCharge 40 ≤ (0.23527 / (13 / 20)) ^ 40 * fortyNorm :=
    upperCharge_forty
  have hn := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg (by norm_num) hp) hu)
    (show (0 : ℝ) < (0.23527 / (13 / 20)) ^ 40 by norm_num)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 1.166 by norm_num)
  rw [← mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)


/-! #### Positive price in the denominator from the same four-link assignments -/

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (continuous_sqChar)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_integral_square_sub_le_second)
open private sp_ct spatial_gauge on_invariant_source read_inner expSpatial compare_sp
  vacuum_pos full_pos full_sq from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- The raw contraction against two independent samples from the interacting
slice has divisor sixteen. This formula precedes the four dimension factors.
The same group element is used on each shared bond of a sample. -/
theorem raw_sector_mean (w : WalkIdx) :
    (∫ X, ∫ Y, density X * density Y *
      (∫ τ, ∏ e, spinChar (walkPattern w e) (linkArg τ Y X e) ∂ν₃) ∂μ₃ ∂μ₃) =
      (∫ X, density X * walkFam w X ∂μ₃)^2 / 16 := by
  have he (X Y : Ω) : density X * density Y * (walkFam w Y * walkFam w X / 16) =
      density X * walkFam w X * (density Y * walkFam w Y) / 16 := by ring
  simp_rw [spin_walk_integral, he, integral_div, integral_const_mul, integral_mul_const]
  ring

set_option maxHeartbeats 1500000 in
-- The integral of the squared Haar read is evaluated against its own projection.
/-- Each gain in the trial is the square of an unnormalized spatial mean.
There is no second factor of one sixteenth. -/
theorem trialGain_walk (w : WalkIdx) :
    trialGain (walkPattern w) spatial = (∫ X, spatial X * walkFam w X ∂μ₃)^2 := by
  have h (T : Ω) : readBlock spatial (walkPattern w) T =
      walkFam w T * ∫ X, spatial X * walkFam w X ∂μ₃ := by
    rw [← on_invariant_source _ _ sp_ct.1 spatial_gauge]
    simp_rw [physicalBlock_walk, mul_left_comm (spatial _) (walkFam w T), integral_const_mul]
  have ht : (∫ U, readBlock spatial (walkPattern w) U * readBlock spatial (walkPattern w) U ∂μ₃) =
      ∫ U, spatial U * readBlock spatial (walkPattern w) U ∂μ₃ := by
    rw [read_inner sp_ct.1, ite_eq_left rfl]
  have hw : (∫ U, spatial U * readBlock spatial (walkPattern w) U ∂μ₃) =
      (∫ X, spatial X * walkFam w X ∂μ₃)^2 := by
    simp_rw [h, ← mul_assoc, integral_mul_const]
    ring
  rw [trialGain, ht, hw, two_mul, add_sub_cancel_right, max_eq_right (sq_nonneg _)]

set_option maxHeartbeats 1800000 in
-- Retain the normalizing integral on each side of the density comparison.
/-- A lower estimate on every elementary trace for the polynomial weight.
The imported estimate on the exponential slice is used only before
the two comparisons of nonnegative integrands. -/
theorem polynomial_square_lower (p : Plaquette3D Λ) :
    0.27159 * sliceTotal ≤ ∫ V, spatial V * sqChar p V ∂μ₃ := by
  have he := su2_integral_square_sub_le_second (M := Λ)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (β := (endpoint : ℝ)) (by norm_num [endpoint]) (by norm_num [endpoint])
    p (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one, abs_one, one_mul] at he
  change |∫ V, (sqChar p V - 45345 / 100000) * expSpatial V ∂μ₃| ≤
    18185 / 100000 * ∫ V, expSpatial V ∂μ₃ at he
  have hi : Integrable (fun V ↦ sqChar p V * expSpatial V) μ₃ :=
    cInt μ₃ ((continuous_sqChar p).mul sp_ct.2)
  simp_rw [sub_mul] at he
  rw [integral_sub hi ((cInt μ₃ sp_ct.2).const_mul _), integral_const_mul] at he
  have hq : sliceTotal ≤ 1.0000002 * ∫ V, expSpatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.1) (cInt μ₃ (continuous_const.mul sp_ct.2))
      (fun V ↦ (compare_sp V).2.1)
  have hcmp : (∫ V, sqChar p V * expSpatial V + 2 * expSpatial V ∂μ₃) ≤
      1.0000002 * (∫ V, spatial V * sqChar p V + 2 * spatial V ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono (hi.add ((cInt μ₃ sp_ct.2).const_mul _))
      (((cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))).add
        ((cInt μ₃ sp_ct.1).const_mul _)).const_mul _) fun V ↦ ?_
    have ha : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    have hn : 0 ≤ sqChar p V + 2 := by linarith only [(abs_le.mp ha).1]
    linarith only [mul_le_mul_of_nonneg_left (compare_sp V).2.2 hn]
  have hj : Integrable (fun V ↦ spatial V * sqChar p V) μ₃ :=
    cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))
  rw [integral_add hi ((cInt μ₃ sp_ct.2).const_mul _),
    integral_add hj ((cInt μ₃ sp_ct.1).const_mul _),
    integral_const_mul, integral_const_mul] at hcmp
  unfold sliceTotal at hq ⊢
  linarith only [hq, (abs_le.mp he).1, hcmp, common_probability.1]

/-- Insert only the elementary squares in the denominator, so the vacuum
and all 192 nonzero trials are disjoint. -/
def squareTrials : Finset Pattern :=
  Finset.univ.map ⟨fun p : Plaquette3D Λ ↦ walkPattern (Sum.inl p),
    fun _ _ h ↦ Sum.inl.inj (walkPattern_injective h)⟩

set_option maxHeartbeats 1800000 in
-- Sum the gains with the actual eigenvalue, once per unoriented face.
theorem firstForm_of_squares (b a : ℝ) (hb : 0 ≤ b)
    (ha : a ≤ 1 + 192 * (0.23526 : ℝ) ^ 4 * b ^ 2)
    (hs : ∀ p : Plaquette3D Λ, b * sliceTotal ≤ ∫ V, spatial V * sqChar p V ∂μ₃) :
    vacuum * (a * sliceTotal ^ 2) ≤ firstForm := by
  have hn : (0 : Pattern) ∉ squareTrials := by
    intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
    change walkPattern (Sum.inl p) = 0 at hp
    have hh := labelDegree_walk (Sum.inl p)
    rw [hp] at hh
    simp [labelDegree] at hh
  have h := firstForm_trials squareTrials (fun _ ↦ spatial) (fun _ ↦ sp_ct.1)
  rw [Finset.erase_eq_of_notMem hn, squareTrials, Finset.sum_map] at h
  change vacuum * (sliceTotal ^ 2 + ∑ p : Plaquette3D Λ,
    assignmentWeight (walkPattern (Sum.inl p)) * trialGain (walkPattern (Sum.inl p)) spatial)
    ≤ firstForm at h
  simp_rw [assignmentWeight_walk, trialGain_walk] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ vacuum_pos.le) h
  have hl : (∑ _p : Plaquette3D Λ, (0.23526 : ℝ)^4 * (b * sliceTotal)^2) ≤
      ∑ p : Plaquette3D Λ, fundamental^4 * (∫ X, spatial X * walkFam (Sum.inl p) X ∂μ₃)^2 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4)
      (pow_le_pow_left₀ (mul_nonneg hb common_probability.1.le)
        (hs p) 2) (sq_nonneg _) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, card_plaquettes_side_four, nsmul_eq_mul] at hl
  push_cast at hl
  linarith only [hl, mul_le_mul_of_nonneg_right ha (sq_nonneg sliceTotal)]

theorem firstForm_square_floor :
    vacuum * (1.04338 * sliceTotal ^ 2) ≤ firstForm :=
  firstForm_of_squares 0.27159 _ (by norm_num) (by norm_num) polynomial_square_lower

theorem full_of_first (a : ℝ) (ha : 0 ≤ a) (h : vacuum * (a * sliceTotal ^ 2) ≤ firstForm) :
    (vacuum * sliceTotal) ^ 2 * a ^ 2 ≤ fullRoot := by
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
  calc
    sliceTotal ^ 2 * ((vacuum * sliceTotal) ^ 2 * a ^ 2) =
        (vacuum * (a * sliceTotal ^ 2)) ^ 2 := by ring
    _ ≤ firstForm ^ 2 := pow_le_pow_left₀
      (mul_nonneg vacuum_pos.le (mul_nonneg ha (sq_nonneg _)))
      h _
    _ ≤ _ := firstForm_full

theorem denominator_square_floor :
    (vacuum * sliceTotal) ^ 2 * 1.04338 ^ 2 ≤ fullRoot :=
  full_of_first _ (by norm_num) firstForm_square_floor

/-! ### Two compatible triples in disjoint square pairs -/

section Triples

open Aperanton.SixtyOneSquaresNotFar4D
open Aperanton.ClassesOfPairsOfSquares4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.SharpCovarianceOfTwoSquares4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.BondMoveDecimation4D (Plane3 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)

local notation "χ₁" => charPlaq SU2Group su2FundRep
local notation "Z₃" => (∫ X, spatW SU2Group (wilsonP χ₁ (endpoint : ℝ)) X ∂μ₃)
local notation "Face" => Plaquette3D Λ


/-- A witness is one pair of held positions. Several witnesses for
the same ordered face pair give a single membership. -/
def twoTriples (p q : Face) : Prop :=
  noCommon p q ∧ ¬ bridgeP p q ∧
    ∃ i j : Fin 4, ∀ k : Fin 4, k ≠ j → farSomeC p i (plaqLinks3D q k)

instance (p q : Face) : Decidable (twoTriples p q) :=
  inferInstanceAs (Decidable (noCommon p q ∧ ¬ bridgeP p q ∧
    ∃ i j : Fin 4, ∀ k : Fin 4, k ≠ j → farSomeC p i (plaqLinks3D q k)))

private lemma moved_triples (v : Site3D Λ) (p q : Face) :
    twoTriples (trP v p) (trP v q) ↔ twoTriples p q := by
  simp only [twoTriples, noCommon_trP, bridgeP_trP, plaqLinks3D_trP, farSomeC_trP]

def triplePairs (p : Face) : Finset Face := (cand2 p).filter (twoTriples p)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 5000000 in
-- Check all three base planes and each witness on the actual periodic cube.
private theorem base_count : ∀ pl : Plane3, (triplePairs (0,pl)).card = 22 := by
  decide +kernel

theorem triple_count (p : Face) : (triplePairs p).card = 22 := by
  let b : Face := (0,p.2)
  have hp : trP p.1 b = p := by simp [b,trP]
  have ht : triplePairs (trP p.1 b) = (triplePairs b).image (trP p.1) := by
    rw [triplePairs, cand2_trP, Finset.filter_image]
    simp only [moved_triples, triplePairs]
  rw [hp] at ht
  rw [ht, Finset.card_image_of_injective _ (trP_injective _)]
  exact base_count _

open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaquetteHolonomy3D_eq_plaqLinks3D)
open private plane_ct plane_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxHeartbeats 1800000 in
-- Integrate over both triples and both individual means on the polynomial law.
/-- The original centered integral is the covariance of the two conditional
means. The first mean is unchanged at every replacement of a link of the
second triple. Both group denominators and the outer density are retained. -/
theorem triple_polynomial_identity {p q : Face} (h : twoTriples p q) :
    ∃ i j : Fin 4,
      let a := condList SU2Group endpointPlane (someLinks p (othersOf i)) (sqChar p)
      let b := condList SU2Group endpointPlane (someLinks q (othersOf j)) (sqChar q)
      (∀ e ∈ someLinks p (othersOf i), ∀ (V : Ω) (x : SU2Group),
        sqChar q (Function.update V e x) = sqChar q V) ∧
      (∀ e ∈ someLinks q (othersOf j), ∀ (V : Ω) (x : SU2Group),
        a (Function.update V e x) = a V) ∧
      (∫ V, source (sqChar p) V * sqChar q V ∂μ₃) = ∫ V, source a V * b V ∂μ₃ := by
  obtain ⟨hd,_,i,j,he⟩ := h
  let L := someLinks p (othersOf i)
  let R := someLinks q (othersOf j)
  let a := condList SU2Group endpointPlane L (sqChar p)
  let b := condList SU2Group endpointPlane R (sqChar q)
  have hL : ∀ e ∈ L, ∀ (V : Ω) (x : SU2Group),
      sqChar q (Function.update V e x) = sqChar q V := by
    intro e hmem V x
    obtain ⟨k,_,rfl⟩ := mem_someLinks.mp hmem
    unfold sqChar
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hd k 0), Function.update_of_ne (hd k 1),
      Function.update_of_ne (hd k 2), Function.update_of_ne (hd k 3)]
  have hR : ∀ e ∈ R, ∀ (V : Ω) (x : SU2Group),
      a (Function.update V e x) = a V := by
    intro e hmem V x
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp hmem
    exact condList_some_update_of_far (M := Λ) (fun _ ↦ by norm_num) plane_pos
      p (othersOf i) χ₁ (farFromSome_of_farSomeC (he k ((mem_othersOf k j).mp hk))) V x
  refine ⟨i,j,hL,hR,?_⟩
  have ha : Continuous a := continuous_condList SU2Group plane_ct plane_pos L (continuous_sqChar p)
  have hb : Continuous b := continuous_condList SU2Group plane_ct plane_pos R (continuous_sqChar q)
  have hp := integral_condList SU2Group plane_ct plane_pos L (continuous_sqChar p)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have hq := integral_condList SU2Group plane_ct plane_pos R (continuous_sqChar q)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at hp hq
  have hprod : (∫ V, sqChar p V * sqChar q V * spatial V ∂μ₃) =
      ∫ V, a V * b V * spatial V ∂μ₃ := by
    calc
      _ = ∫ V, a V * sqChar q V * spatial V ∂μ₃ :=
        integral_condList SU2Group plane_ct plane_pos L (continuous_sqChar p)
          (continuous_sqChar q) hL
      _ = ∫ V, sqChar q V * a V * spatial V ∂μ₃ := by simp_rw [mul_comm (a _) (sqChar q _)]
      _ = ∫ V, b V * a V * spatial V ∂μ₃ :=
        integral_condList SU2Group plane_ct plane_pos R (continuous_sqChar q) ha hR
      _ = _ := by simp_rw [mul_comm (b _) (a _)]
  change (∫ V, source (sqChar p) V * sqChar q V ∂μ₃) = ∫ V, source a V * b V ∂μ₃
  change (∫ V, sqChar p V * spatial V ∂μ₃) = ∫ V, a V * spatial V ∂μ₃ at hp
  change (∫ V, sqChar q V * spatial V ∂μ₃) = ∫ V, b V * spatial V ∂μ₃ at hq
  rw [spatial_center _ _ (continuous_sqChar p) (continuous_sqChar q), spatial_center a b ha hb,
    covariance, covariance, hprod, hp, hq]

/-- Both triples are integrated against their own normalized conditional
laws inside the same spatial expectation. The first conditional mean
is independent of updates on the second triple pointwise. -/
theorem triple_covariance {p q : Face} (h : twoTriples p q) :
    |covW (endpoint : ℝ) (sqChar p) (sqChar q)| ≤
      34145 / 100000 * (34145 / 100000) * Z₃ ^ 2 := by
  obtain ⟨h0,_,i,j,hfar⟩ := h
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num
  have hM3 : ∀ a, 3 ≤ Λ a := fun _ ↦ by norm_num
  have h₁ : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have h₂ : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  exact abs_cov_two_squares_of_some hM3 (fun r ↦ continuous_wilsonP (endpoint : ℝ) r)
    (fun _ _ ↦ Real.exp_pos _) p q (othersOf i) (othersOf j)
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (fun a _ k ↦ h0 a k)
    (fun k hk ↦ farFromSome_of_farSomeC (hfar k ((mem_othersOf k j).mp hk))) (by norm_num)
    (su2_three_links_range_second hM hM3 h₁ h₂ p i)
    (su2_three_links_range_second hM hM3 h₁ h₂ q j)

open Aperanton.CovarianceOfTwoFarSquares4D (FarLink)

variable {t u : ℝ}
  (hT : ∀ p q : Face, twoTriples p q →
    |covW (endpoint : ℝ) (sqChar p) (sqChar q)| ≤ t * Z₃ ^ 2)
  (hU : ∀ p q : Face, (∀ k, FarLink p (plaqLinks3D q k)) →
    |covW (endpoint : ℝ) (sqChar p) (sqChar q)| ≤ u * Z₃ ^ 2)

include hT in
private lemma triple_debit (p q : Face) :
    covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 +
      (if q ∈ triplePairs p then (3144306863214422500 / 10 ^ 20 - t ^ 2) * Z₃ ^ 4 else 0) ≤
      (wgt p q : ℝ) / 10 ^ 20 * Z₃ ^ 4 := by
  split
  next h =>
    have ht := (Finset.mem_filter.mp h).2
    have hn : q ≠ p := by
      intro he
      subst q
      exact ht.1 0 0 rfl
    have hw : wgt p q = 3144306863214422500 := by
      unfold wgt
      rw [ite_eq_right hn, ite_eq_left ht.1, ite_eq_right ht.2.1]
    rw [hw]
    linarith only [sq_le_of_abs_le (hT p q ht)]
  next =>
    rw [add_zero]
    exact covW_sq_le_wgt (M := Λ) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (β := (endpoint : ℝ)) (by norm_num [endpoint]) (by norm_num [endpoint]) p q

set_option maxHeartbeats 1800000 in
-- Keep the original 61 candidate prices until the 22 replacements are certified.
include hT hU in
theorem triple_row (p : Face) :
    ∑ q : Face, covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2 ≤
      (242164759162465897500 / 10 ^ 20 - 22 * (3144306863214422500 / 10 ^ 20 - t ^ 2)
        + 131 * u ^ 2) *
        Z₃ ^ 4 := by
  let v := fun q : Face ↦ covW (endpoint : ℝ) (sqChar p) (sqChar q) ^ 2
  let z := (3144306863214422500 / 10 ^ 20 - t ^ 2) * Z₃ ^ 4
  have hc : (∑ q ∈ cand2 p, v q) + 22 * z ≤
      242164759162465897500 / 10 ^ 20 * Z₃ ^ 4 := by
    have h := Finset.sum_le_sum (s := cand2 p) (fun q _ ↦ triple_debit hT p q)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h
    have ht : (cand2 p).filter (fun x ↦ x ∈ triplePairs p) = triplePairs p := by
      ext x
      simp [triplePairs]
    rw [ht, Finset.sum_const, triple_count, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.sum_div, ← Nat.cast_sum, sum_wgt_side_four] at h
    push_cast at h
    exact h
  have hf : ∑ q ∈ Finset.univ \ cand2 p, v q ≤
      131 * u ^ 2 * Z₃ ^ 4 := by
    have hcard : (Finset.univ \ cand2 p).card = 131 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_plaquettes_side_four, card_cand2_side_four]
    calc
      _ ≤ ∑ _q ∈ Finset.univ \ cand2 p, u ^ 2 * Z₃ ^ 4 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hn : q ∉ secondSet p := fun h ↦ (Finset.mem_sdiff.mp hq).2 (secondSet_subset_cand2 p h)
        exact sq_le_of_abs_le (hU p q (farLink_of_not_mem_secondSet hn))
      _ = _ := by rw [Finset.sum_const,hcard,nsmul_eq_mul]; push_cast; ring
  rw [← Finset.sum_sdiff (Finset.subset_univ (cand2 p))]
  unfold z at hc
  unfold v at hc hf
  linarith only [hc,hf]

set_option maxHeartbeats 1400000 in
-- The two changes of density each apply to the entire paired charge.
include hT hU in
private theorem at_prices {x : ℝ}
    (hx : 0.23527 ^ 8 * 1.0000002 ^ 8 *
      (192 * (242164759162465897500 / 10 ^ 20 -
        22 * (3144306863214422500 / 10 ^ 20 - t ^ 2) + 131 * u ^ 2) +
        48 * ((10376 / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)) ≤ x) :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤ x * (∫ V, spatial V ∂μ₃) ^ 4 := by
  have hd := charge_le μ₃ sp_ct.1 sp_ct.2 (fun V ↦ (compare_sp V).1.le)
    (fun V ↦ (compare_sp V).2.1) continuous_walkFam
  have hq : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hq0 : 0 ≤ ∫ V, expSpatial V ∂μ₃ :=
    integral_nonneg fun V ↦ by
      change 0 ≤ expSpatial V
      unfold expSpatial spatW wilsonP
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  let k : ℝ := 192 * (242164759162465897500 / 10 ^ 20 -
    22 * (3144306863214422500 / 10 ^ 20 - t ^ 2) + 131 * u ^ 2) +
    48 * ((10376 / 10000) ^ 2 + 15 * (36955 / 100000) ^ 2)
  have h₁ : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have h₂ : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  have hc : charge μ₃ expSpatial walkFam ≤ k * (∫ V, expSpatial V ∂μ₃) ^ 4 := by
    exact sum_covW_walkFam_le_of_rows h₁ h₂ (triple_row hT hU)
  have h₃ : 0 ≤ fundamental := by linarith [fundamental_window.1]
  have hs : 0 ≤ charge μ₃ spatial walkFam :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ k := by
    unfold k
    linarith only [sq_nonneg t, sq_nonneg u]
  calc
    _ ≤ 0.23527 ^ 8 * charge μ₃ spatial walkFam :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ fundamental_window.2 _) hs
    _ ≤ 0.23527 ^ 8 * (1.0000002 ^ 4 * (k * (1.0000002 * ∫ V, spatial V ∂μ₃) ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hd.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (by norm_num))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 4) hp
    _ = (0.23527 ^ 8 * 1.0000002 ^ 8 * k) * (∫ V, spatial V ∂μ₃) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

theorem four_walks_with_triples :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.00532315 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  refine at_prices (t := 34145 / 100000 * (34145 / 100000))
      (u := 18185 / 100000 * (18185 / 100000))
      (fun _ _ h ↦ triple_covariance h) ?_ (by norm_num)
  exact fun p q ↦ su2_abs_cov_far_squares_sharp_second (M := Λ)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (β := (endpoint : ℝ))
    (by norm_num [endpoint]) (by norm_num [endpoint]) p q

end Triples

private theorem price_from_charge {x : ℝ}
    (hx : fundamental ^ 8 * charge μ₃ spatial walkFam ≤ x * (∫ V, spatial V ∂μ₃) ^ 4)
    (a c : ℝ) (hc : 0 ≤ c) (hp : x ≤ c * a ^ 2)
    (h : (vacuum * sliceTotal) ^ 2 * a ^ 2 ≤ fullRoot) :
    walkBlock ≤ c * fullRoot := by
  rw [walkBlock, div_le_iff₀ (pow_pos common_probability.1 2)]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg vacuum)).trans ?_
  change vacuum ^ 2 * (x * sliceTotal ^ 4) ≤ c * fullRoot * sliceTotal ^ 2
  calc
    _ = x * (vacuum * sliceTotal) ^ 2 * sliceTotal ^ 2 := by ring
    _ ≤ (c * ((vacuum * sliceTotal) ^ 2 * a ^ 2)) * sliceTotal ^ 2 := by
      rw [show c * ((vacuum * sliceTotal)^2 * a^2) =
        (c * a^2) * (vacuum * sliceTotal)^2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
        (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hc) (sq_nonneg _)

theorem walkBlock_price_of_floor (a c : ℝ) (hc : 0 ≤ c) (hp : 0.00532315 ≤ c * a ^ 2)
    (h : (vacuum * sliceTotal) ^ 2 * a ^ 2 ≤ fullRoot) :
    walkBlock ≤ c * fullRoot :=
  price_from_charge four_walks_with_triples a c hc hp h

theorem walkBlock_with_square_floor : walkBlock ≤ 0.00488972 * fullRoot :=
  walkBlock_price_of_floor 1.04338 _ (by norm_num) (by norm_num) denominator_square_floor

theorem half_with_square_floor :
    (taylorTotal endpoint (boxHalf4D 2) - 1.00488972 * fullRoot) * sliceTotal ^ 2 ≤ unpaid := by
  unfold unpaid
  linarith only [signed_full_credit,
    mul_le_mul_of_nonneg_right walkBlock_with_square_floor (sq_nonneg sliceTotal)]

/-- The new sufficient allowance uses exactly the complement of fourSquare. -/
theorem credit_with_square_floor
    (h : unpaid ≤ 0.003237256129 * fullRoot * sliceTotal ^ 2) : 0 ≤ credit := by
  have hu := half_with_square_floor.trans h
  have ht := le_of_mul_le_mul_right hu (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
  have ha : taylorTotal endpoint (boxHalf4D 2) ≤ 1.008126976129 * fullRoot := by
    linarith only [ht]
  have hh := (Aperanton.RaisedWilsonPairs4D.taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  apply endpoint_sign.mp
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow, full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

set_option maxHeartbeats 1400000 in
-- The denominator enters through half_with_square_floor for the original two periods.
/-- The complete upper bound in the half-period units. The middle
sum is exact. The last term has its negative sign and appears once. -/
theorem half_with_forty :
    (taylorTotal endpoint (boxHalf4D 2) - 1.00488972 * fullRoot) * sliceTotal ^ 2 ≤
      vacuum ^ 2 * sliceTotal ^ 4 *
        (middleCharge 40 + 0.000000000000000001903 * fortyNorm) -
        (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  refine half_with_square_floor.trans ?_
  rw [unpaid_split 40 (by norm_num)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl upperCharge_forty_numeric) (by positivity)) le_rfl

end
end Aperanton.WilsonHaarContraction4D
