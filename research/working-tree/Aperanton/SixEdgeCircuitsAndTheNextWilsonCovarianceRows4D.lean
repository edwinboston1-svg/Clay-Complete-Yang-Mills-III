import Aperanton.AReflectedPlaquetteAndTheFullDenominatorOfThePolynomialWilsonTransfer4D
import Aperanton.AConditionalHaarSquareForBlocksOfWilsonSpinAssignments4D
import Aperanton.AllRepeatedSpinsOnTheFourBondRowsOfTheWilsonCovariance4D

/-!
# The degree-six contribution on the original periodic Wilson slice

The labels are the projected spin indices. A site carrying two unequal
indices kills a full physical column. At degree six the surviving support
is a circuit of the binary cycle space, with weight one on each of its
six links. The circuit test includes every winding signature. No sums
over starting points or directions are used in the covariance ledger.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero spinChar_conj spinChar_inv)
open Aperanton.WilsonHaarContraction4D.HeldWilson
open private oneSpin spin_symm one_join physical_invariant side_no_loop touches assignmentWeight_nn
  separates_bonds block_ct cInt scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private atSite atSite_ct Dir inc bond nextSite opp face_out at_bond bond_ne
  two_steps three_steps different_bonds forward has_next active active_mem shift_plus from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν₃" => siteHaar3D SU2Group Λ
local notation "μH" => probHaar SU2Group
local notation "E" => Link3D Λ
local notation "V₃" => Site3D Λ

open private leaf_away from Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D


def spinIndex : Finset E ↪ Pattern :=
  ⟨binary,Function.LeftInverse.injective binary_support⟩

open scoped Classical in
def sixList : Finset Pattern :=
  ((Finset.univ.powersetCard 6).filter circuit).map spinIndex

theorem listed {m n : Pattern} (h : actualCell m n ≠ 0) (hd : labelDegree m = 6) :
    m ∈ sixList := by
  obtain ⟨hc,hb,hv,_⟩ := sixth h hd
  refine Finset.mem_map.mpr ⟨support m, Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,hb⟩,?_⟩
  funext e
  change binary _ _ = _
  apply Fin.ext
  rw [hv]
  unfold binary
  split <;> rfl

theorem six_degree {m : Pattern} (hm : m ∈ sixList) : labelDegree m = 6 := by
  obtain ⟨S,hs,rfl⟩ := Finset.mem_map.mp hm
  exact (binary_degree S).trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2

theorem disjoint_four : Disjoint sixList fourList := by
  refine Finset.disjoint_left.mpr fun m hm hn ↦ ?_
  have h := six_degree hm
  have k := degree_walk_mem hn
  omega

open private innovation_floor from
  Aperanton.AConditionalHaarSquareForBlocksOfWilsonSpinAssignments4D

theorem beyond_six {D : Bits} {e : E} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0)
    (hu : Disjoint S (fourList ∪ sixList)) :
    (∑ n ∈ S, actualCell m n) ≤ 0.000030133 * marginalTrace (hide D e) m := by
  have hl (n : Pattern) (hn : n ∈ S) (hc : actualCell m n ≠ 0) : 8 ≤ labelDegree n := by
    rw [actualCell_comm] at hc
    by_contra! hlt
    apply Finset.disjoint_left.mp hu hn
    obtain ⟨k,hk⟩ := evenCell hc
    by_cases heq : labelDegree n = 6
    · exact Finset.mem_union_right _ (listed hc heq)
    · obtain ⟨w,hw⟩ := low_is_walk hc (by omega)
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
  refine (innovation_floor he ho S hs 8 hl).trans
    (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  exact mul_nonneg (assignmentWeight_nn m)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem beyond_six_both {D : Bits} {e : E} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0)
    (hu : Disjoint S (fourList ∪ sixList)) :
    (∑ n ∈ S, (actualCell m n + actualCell n m)) ≤
      0.000060266 * marginalTrace (hide D e) m := by
  have hw : (∑ n ∈ S, actualCell n m) = ∑ n ∈ S, actualCell m n :=
    Finset.sum_congr rfl fun n _ ↦ actualCell_comm n m
  rw [Finset.sum_add_distrib, hw]
  linarith only [beyond_six he ho S hs hu]

/-- Both orders and the six-by-six square in the exact normalization.
A support occurs once, regardless of traversal or starting vertex. -/
theorem six_debit :
    middleCharge 8 = 2 * pairAmount fourList sixList + pairAmount sixList sixList := by
  have hi : sixList ⊆ middleList 8 := by
    intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [six_degree hm]; decide⟩
  have he (n : Pattern) :
      ∑ m ∈ sixList, actualCell n m = ∑ m ∈ middleList 8, actualCell n m := by
    apply Finset.sum_subset hi
    intro m hm hm'
    rw [actualCell_comm]
    by_contra h
    obtain ⟨_,h₁,⟨k,hk⟩,h₂⟩ := Finset.mem_filter.mp hm
    exact hm' (listed h (by omega))
  have hq (n : Pattern) :
      ∑ m ∈ sixList, actualCell m n = ∑ m ∈ middleList 8, actualCell m n := by
    calc
      _ = ∑ m ∈ sixList, actualCell n m :=
        Finset.sum_congr rfl fun m _ ↦ actualCell_comm _ _
      _ = _ := (he n).trans (Finset.sum_congr rfl fun m _ ↦ actualCell_comm _ _)
  unfold middleCharge pairAmount
  simp_rw [he]
  rw [Finset.sum_comm (s := sixList), Finset.sum_comm (s := middleList 8) (t := middleList 8)]
  simp_rw [hq]

theorem signed_six :
    unpaid = vacuum ^ 2 * sliceTotal ^ 4 *
      (2 * pairAmount fourList sixList + pairAmount sixList sixList + upperCharge 8) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  rw [unpaid_split 8 (by norm_num), six_debit]

/-! ### Both orders, disjoint extra-link groups, and the four-period divisor -/

open MarkedSquare (credit_of_reflected_unpaid full_reflected half_with_reflection)
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

def band (N : ℕ) := middleList 244 \ middleList N
def low (N : ℕ) := fourList ∪ middleList N

private lemma pair_union (S T U : Finset Pattern) (h : Disjoint S T) :
    pairAmount (S ∪ T) U = pairAmount S U + pairAmount T U :=
  Finset.sum_union h

private lemma pair_union' (S T U : Finset Pattern) (h : Disjoint S T) :
    pairAmount U (S ∪ T) = pairAmount U S + pairAmount U T := by
  rw [pair_swap, pair_union S T U h, pair_swap S U, pair_swap T U]

private lemma middle_sub {N : ℕ} (hn : N ≤ 244) : middleList N ⊆ middleList 244 := by
  intro n hm
  obtain ⟨hu,hl,he,ht⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hu,hl,he,ht.trans_le hn⟩

theorem band_exact {N : ℕ} (hn : N ≤ 244) :
    middleCharge 244 = middleCharge N + 2 * pairAmount (low N) (band N) +
      pairAmount (band N) (band N) := by
  have hd : Disjoint (middleList N) (band N) :=
    Finset.disjoint_left.mpr fun _ hi hj ↦ (Finset.mem_sdiff.mp hj).2 hi
  have he : middleList 244 = middleList N ∪ band N :=
    (Finset.union_sdiff_of_subset (middle_sub hn)).symm
  have hf : Disjoint fourList (middleList N) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ by
      have := degree_walk_mem hx
      have := (Finset.mem_filter.mp hy).2.1
      omega
  unfold middleCharge low
  rw [he,pair_union' _ _ _ hd,pair_union _ _ _ hd,pair_union' _ _ _ hd,
    pair_union' _ _ _ hd,pair_union _ _ _ hf,pair_swap (band N) (middleList N)]
  ring

/-- A plan can be partial. Its omitted columns retain their exact costs.
Each covered column has one tag in its row. -/
structure Cover (N : ℕ) where
  cells : Pattern → Finset Pattern
  tag : Pattern → Pattern → E
  mask : Pattern → E → Bits
  subset : ∀ m ∈ low N, cells m ⊆ band N
  valid : ∀ m ∈ low N, ∀ n ∈ cells m,
    let e := tag m n
    let D := mask m e
    D e = false ∧ outside (hide D e) m ∧ outside D n ∧ n e ≠ 0

variable {N : ℕ}

def traceLeft (p : Cover N) : ℝ :=
  ∑ m ∈ low N, ∑ e ∈ (p.cells m).image (p.tag m),
    marginalTrace (hide (p.mask m e) e) m

def omitted (p : Cover N) : ℝ :=
  ∑ m ∈ low N, ∑ n ∈ band N \ p.cells m, actualCell m n

def fixedCharge (p : Cover N) : ℝ :=
  middleCharge N + 2 * omitted p + pairAmount (band N) (band N)

private lemma band_disjoint (S : Finset Pattern) (hs : S ⊆ band N) :
    Disjoint S fourList := by
  refine Finset.disjoint_left.mpr fun n hn h ↦ ?_
  have hl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hs hn)).1).2.1
  rw [degree_walk_mem h] at hl
  omega

private lemma band_disjoint_eight (S : Finset Pattern) (hs : S ⊆ band 8) :
    Disjoint S (fourList ∪ sixList) := by
  refine Finset.disjoint_left.mpr fun n hn h ↦ ?_
  rcases Finset.mem_union.mp h with hl | hr
  · exact Finset.disjoint_left.mp (band_disjoint S hs) hn hl
  · exact (Finset.mem_sdiff.mp (hs hn)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [six_degree hr]; decide⟩)

def rate (N : ℕ) : ℝ := if N = 8 then 0.000030133 else 0.000544383

private lemma per_tag (p : Cover N) {m : Pattern} (hm : m ∈ low N)
    {e : E} (he : e ∈ (p.cells m).image (p.tag m)) :
    (∑ n ∈ (p.cells m).filter (fun n ↦ p.tag m n = e), actualCell m n) ≤
      rate N * marginalTrace (hide (p.mask m e) e) m := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  have hv := p.valid m hm a ha
  let S := (p.cells m).filter (fun n ↦ p.tag m n = p.tag m a)
  have hsub : S ⊆ band N := (Finset.filter_subset _ _).trans (p.subset m hm)
  have hgood (n : Pattern) (hn : n ∈ S) :
      outside (p.mask m (p.tag m a)) n ∧ n (p.tag m a) ≠ 0 := by
    obtain ⟨ht,heq⟩ := Finset.mem_filter.mp hn
    rw [← heq]
    exact (p.valid m hm n ht).2.2
  by_cases hk : N = 8
  · subst N
    rw [rate, ite_eq_left rfl]
    exact beyond_six hv.1 hv.2.1 S hgood (band_disjoint_eight S hsub)
  · rw [rate,ite_eq_right hk]
    exact outside_floor hv.1 hv.2.1 S hgood (band_disjoint S hsub)

theorem covered_rectangle (p : Cover N) :
    pairAmount (low N) (band N) ≤ omitted p + rate N * traceLeft p := by
  classical
  unfold pairAmount omitted traceLeft
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hs := Finset.sum_sdiff (p.subset m hm) (f := fun n ↦ actualCell m n)
  rw [← hs]
  refine add_le_add le_rfl ?_
  rw [← Finset.sum_fiberwise_of_maps_to' (s := p.cells m)
    (t := (p.cells m).image (p.tag m)) (g := p.tag m)
    (fun _ h ↦ Finset.mem_image_of_mem _ h) (fun n ↦ actualCell m n), Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ per_tag p hm he

theorem both_rectangles (p : Cover N) (hn : N ≤ 244) :
    middleCharge 244 ≤ fixedCharge p + 2 * rate N * traceLeft p := by
  rw [band_exact hn]
  unfold fixedCharge
  linarith only [covered_rectangle p]

/-- The tail payment includes both ordered high rectangles and the high square.
Only the middle-list charge is subdivided. -/
theorem signed_budget (p : Cover N) (hn : N ≤ 244) :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 *
      (fixedCharge p + 2 * rate N * traceLeft p + 0.00000001) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 :=
  signed_tail244.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (add_le_add (both_rectangles p hn) le_rfl)
      (by positivity)) le_rfl)

/-- This is in half-period and square-root full-period units. -/
theorem transfer_budget (p : Cover N) (hn : N ≤ 244) :
    (Aperanton.RaisedWilsonPairs4D.taylorTotal endpoint (boxHalf4D 2) -
      1.00413965 * fullRoot) * sliceTotal ^ 2 +
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 ≤
    vacuum ^ 2 * sliceTotal ^ 4 *
      (fixedCharge p + 2 * rate N * traceLeft p + 0.00000001) :=
  le_sub_iff_add_le.mp (half_with_reflection.trans (signed_budget p hn))

/-- Sufficient test in normalized cell units, with the mismatch paid once.
The 244 tail has already been deducted from the displayed allowance. -/
theorem credit_of_cover (p : Cover N) (hn : N ≤ 244)
    (h : vacuum ^ 2 * sliceTotal ^ 4 *
      (fixedCharge p + 2 * rate N * traceLeft p - 0.005093299294) ≤
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2) : 0 ≤ credit := by
  apply credit_of_reflected_unpaid
  have hF := mul_le_mul_of_nonneg_right full_reflected (sq_nonneg sliceTotal)
  have hv : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  linarith only [signed_budget p hn, h, hF, hv]

theorem bare_six (p : Cover 6) :
    fixedCharge p + 2 * rate 6 * traceLeft p =
      2 * omitted p + pairAmount (band 6) (band 6) + 0.001088766 * traceLeft p := by
  have he : middleList 6 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    have := Finset.mem_filter.mp hn
    omega
  have hz : middleCharge 6 = 0 := by simp [middleCharge,he,pairAmount]
  unfold fixedCharge
  rw [hz,rate,ite_eq_right (by decide : (6 : ℕ) ≠ 8)]
  ring

theorem isolated_six (p : Cover 8) :
    fixedCharge p + 2 * rate 8 * traceLeft p =
      2 * pairAmount fourList sixList + pairAmount sixList sixList +
      2 * omitted p + pairAmount (band 8) (band 8) + 0.000060266 * traceLeft p := by
  unfold fixedCharge
  rw [six_debit,rate,ite_eq_left rfl]
  ring

/-! ### Higher spins confined to an already selected four-walk -/

local notation "μ₃" => sliceHaar3D SU2Group Λ
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx walkFam sqChar lineChar
  continuous_walkFam)
open Aperanton.BallotMomentsOfSU2 (tiltPoly_nonneg)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (continuous_update_pair)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open private spatial_gauge read_eq mixed_row_ct physical_col read_sum density_nn from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private paste_ct den_ct mass_ct source_cont energy_ct from
  Aperanton.AConditionalHaarSquareForBlocksOfWilsonSpinAssignments4D
open private active_card from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

/-- The false bits are precisely the held positive links. -/
def keep (S : Finset E) : Bits := fun e ↦ if e ∈ S then false else true

private lemma keep_erase (S : Finset E) (e : E) :
    hide (keep S) e = keep (S.erase e) := by
  funext a
  by_cases h : a = e <;> simp [hide,keep,h]

private def onTree (F : Ω → ℝ) (D : Bits) (X : Ω) := ∫ V, F (paste D X V) ∂μ₃

private lemma next_test {A : Ω → ℝ} (hcA : Continuous A) {D : Bits}
    {e : Link3D Λ} (he : D e = false) (X : Ω) :
    (∫ u, onTree A D (Function.update X e u) ∂μH) = onTree A (hide D e) X := by
  let F (V : Ω) := A (paste (hide D e) X V)
  have hc : Continuous F := hcA.comp ((paste_ct _).comp (continuous_const.prodMk continuous_id))
  have hp (V : Ω) (u : SU2Group) :
      paste (hide D e) X (Function.update V e u) = paste D (Function.update X e u) V := by
    funext a
    by_cases h : a = e
    · subst a
      simp [hide,paste,he]
    · simp [hide,paste,h]
  change _ = ∫ V, F V ∂μ₃
  rw [integral_eq_integral_integral_update μH e hc.measurable (cInt μ₃ hc),
    integral_integral_swap (cInt ((μ₃).prod μH)
      (hc.comp (continuous_update_pair SU2Group e)))]
  simp only [F,hp,onTree]

private lemma gauge_mass {F : Ω → ℝ} {r : V₃}
    (h : ∀ (g : Γ), g r = 1 → ∀ X, F (gauge3D g X) = F X)
    (D : Bits) (g : Γ) (hg : g r = 1) (X : Ω) :
    onTree F D (gauge3D g X) = onTree F D X := by
  let L := (gaugeHomeomorph3D SU2Group (M := Λ) g).toMeasurableEquiv
  have hp : MeasurePreserving L μ₃ μ₃ := measurePreserving_gauge3D SU2Group g
  unfold onTree
  rw [← hp.integral_comp' (fun V ↦ F (paste D (gauge3D g X) V))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have ha : paste D (gauge3D g X) (L V) = gauge3D g (paste D X V) := by
    change paste D (gauge3D g X) (gauge3D g V) = _
    funext e
    cases h : D e <;> simp [paste,gauge3D,h]
  rw [ha,h g hg]

private lemma leaf_mass {F : Ω → ℝ} {r : V₃} (hc : Continuous F)
    (h : ∀ (g : Γ), g r = 1 → ∀ X, F (gauge3D g X) = F X)
    {S : Finset E} {z : V₃} {e : E}
    (he : e ∈ S) (hne : z ≠ r) (hz : touches z e)
    (hl : ∀ f ∈ S, f ≠ e → ¬ touches z f) (X : Ω) :
    onTree F (keep S) X = onTree F (keep (S.erase e)) X := by
  have hi (u : SU2Group) :
      onTree F (keep S) (Function.update X e u) = onTree F (keep S) X := by
    let v := if z = e.1 then u * (X e)⁻¹ else u⁻¹ * X e
    rw [← gauge_mass h (keep S) (atSite z v) (by simp [atSite,hne]) X]
    unfold onTree
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ congrArg F ?_)
    funext f
    by_cases hf : f ∈ S
    · by_cases h : f = e
      · subst f
        have hd := side_no_loop e.1 e.2
        rcases hz with h | h
        · subst z
          simp [paste,keep,he,gauge3D,atSite,v,hd]
        · subst z
          simp [paste,keep,he,gauge3D,atSite,v,hd.symm]
      · obtain ⟨h₁,h₂⟩ := not_or.mp (hl f hf h)
        simp [paste,keep,hf,h,gauge3D,atSite,h₁,h₂]
    · simp [paste,keep,hf]
  rw [← keep_erase, ← next_test hc (show keep S e = false by simp [keep,he])]
  simp_rw [hi]
  simp

/-- Integrating the complement of a forest leaves the full integral
of every continuous test invariant under gauges based at r. -/
theorem based_three {F : Ω → ℝ} {r : V₃} (hc : Continuous F)
    (h : ∀ (g : Γ), g r = 1 → ∀ X, F (gauge3D g X) = F X)
    (S : Finset E) (hs : S.card ≤ 3) (X : Ω) :
    (∫ V, F (paste (keep S) X V) ∂μ₃) = ∫ V, F V ∂μ₃ := by
  change onTree F (keep S) X = _
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hp : S.Nonempty
    · obtain ⟨e,he,z,hz,ht,hl⟩ := leaf_away r hp hs
      rw [leaf_mass hc h he hz ht hl]
      exact ih (S.erase e) (Finset.erase_ssubset he)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hs)
    · have hp' (V : Ω) : paste (keep S) X V = V := by
        funext e
        simp [paste,keep,Finset.not_nonempty_iff_eq_empty.mp hp]
      simp only [onTree,hp']

/-- Every three distinct bonds form a forest on this periodic side.
The joint density on these bonds is 1, even with all exterior factors. -/
theorem three_haar (S : Finset E) (hs : S.card ≤ 3) (X : Ω) :
    heldMass (keep S) X = 1 := by
  refine (based_three (r := 0) den_ct ?_ S hs X).trans common_probability.2
  intro g _ V
  simp only [density,spatial_gauge]

/-- Only the fourth edge can cost an L² factor. The other links have
been integrated against the polynomial Wilson weight and the same Z. -/
theorem four_density (S : Finset E) (hs : S.card ≤ 4) :
    (∫ X, heldMass (keep S) X ^ 2 ∂μ₃) ≤ 4.21 := by
  by_cases h : S.Nonempty
  · obtain ⟨e,he⟩ := h
    have hc := (mass_ct (keep S)).pow 2
    have hlt : (S.erase e).card ≤ 3 := by
      have := Finset.card_lt_card (Finset.erase_ssubset he)
      omega
    rw [integral_eq_integral_integral_update μH e hc.measurable (cInt μ₃ hc)]
    refine le_trans (b := (∫ _ : Ω, (4.21:ℝ) ∂μ₃)) ?_ (by simp)
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (integrable_const _) (Filter.Eventually.of_forall
        fun X ↦ ?_)
    simpa only [keep_erase,three_haar _ hlt,one_pow,mul_one] using
      marginal_link (show keep S e = false by simp [keep,he]) X
  · have hs' : S.card ≤ 3 := by simp [Finset.not_nonempty_iff_eq_empty.mp h]
    simp_rw [three_haar _ hs']
    norm_num

open Aperanton.SectorsOfTheFourLinkWalks4D (shift_four)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (walkVal_gauge3D Chained stepSrc stepDst)

def basePoint : WalkIdx → V₃ :=
  Sum.elim Prod.fst (fun l ↦ lineSite l.1 l.2.1 l.2.2)

def basedWord : WalkIdx → Ω → SU2Group :=
  Sum.elim (fun p X ↦ plaquetteHolonomy3D X p)
    (fun l X ↦ walkVal (lineWalk (lineSite l.1 l.2.1 l.2.2) l.1 4) X)

theorem based_character (w : WalkIdx) (X : Ω) :
    charPlaq SU2Group su2FundRep (basedWord w X) = walkFam w X := by
  cases w <;> rfl

private lemma word_ct (w : WalkIdx) : Continuous (basedWord w) := by
  cases w with
  | inl p => exact continuous_plaquetteHolonomy3D SU2Group p
  | inr l => exact continuous_walkVal (lineWalk (lineSite l.1 l.2.1 l.2.2) l.1 4)

theorem based_gauge (w : WalkIdx) (g : Γ) (X : Ω) :
    basedWord w (gauge3D g X) =
      g (basePoint w) * basedWord w X * (g (basePoint w))⁻¹ := by
  cases w with
  | inl p => exact plaquetteHolonomy3D_gauge3D g X p
  | inr l =>
    let x := lineSite l.1 l.2.1 l.2.2
    have hc : Chained x (lineWalk x l.1 4) x := by
      simp [Chained,lineWalk,stepSrc,stepDst,shift_four]
    exact walkVal_gauge3D g X _ x x hc

/-- The integral on the right retains the actual holonomy distribution.
This holds pointwise at every assignment of the three held links. -/
theorem based_holonomy (w : WalkIdx) {f : SU2Group → ℝ} (hf : Continuous f)
    (S : Finset E) (hs : S.card ≤ 3) (X : Ω) :
    (∫ V, density (paste (keep S) X V) *
      f (basedWord w (paste (keep S) X V)) ∂μ₃) =
      ∫ V, density V * f (basedWord w V) ∂μ₃ := by
  refine based_three (r := basePoint w) (den_ct.mul (hf.comp (word_ct w))) ?_ S hs X
  intro g hg V
  simp only [Function.comp_apply,density,spatial_gauge,based_gauge,hg,one_mul,inv_one,mul_one]

theorem based_central (w : WalkIdx) (f : SU2Group → ℝ) (a : SU2Group) :
    (∫ X, density X * f (a * basedWord w X * a⁻¹) ∂μ₃) =
      ∫ X, density X * f (basedWord w X) ∂μ₃ := by
  let g : Γ := fun _ ↦ a
  let L := (gaugeHomeomorph3D SU2Group (M := Λ) g).toMeasurableEquiv
  have hp : MeasurePreserving L μ₃ μ₃ := measurePreserving_gauge3D SU2Group g
  rw [← hp.integral_comp' (fun X ↦ density X * f (basedWord w X))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  change _ = density (gauge3D g X) * f (basedWord w (gauge3D g X))
  rw [based_gauge]
  simp only [g,density,spatial_gauge]

set_option maxHeartbeats 1700000 in
-- Apply the projected covariance estimate with the exact held density.
/-- One common held set, with the spatial mean already subtracted.
Each feature index supplies a projection, including higher indices on
links read by the first slot. -/
theorem held_row {D : Bits} {m : Pattern} (ho : outside D m)
    (S : Finset Pattern) (hs : ∀ n ∈ S, outside D n)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    (∑ n ∈ S, actualCell m n) ≤ r * marginalTrace D m := by
  have hi (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [marginalTrace,mul_left_comm r]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ hi n)]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ hi n))
    ((cInt μ₃ (energy_ct D m)).const_mul _) fun Z ↦ ?_
  have hf := physical_col m Z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_sum (source_cont hf D) S) hr)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  simp only [read_eq hf,marginal_read hf (outer_projected ho Z) (hs n hn)]
  exact mul_le_mul_of_nonneg_right (hw n hn) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma walk_abs (w : WalkIdx) (X : Ω) : |walkFam w X| ≤ 2 := by
  rw [← based_character]
  simpa using abs_charPlaq_le_dim SU2Group su2FundRep (basedWord w X)

private lemma walk_unit (w : WalkIdx) :
    (∫ X, walkFam w X ^ 2 ∂μ₃) ≤ 1 := by
  by_cases hh : ∃ Y, walkFam w Y ≠ 0
  · obtain ⟨Y,hY⟩ := hh
    have h := physical_reproduces (walkPattern w) Y Y
    simp only [physicalBlock_walk, ← sq, mul_pow, integral_mul_const] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h.le)
      (sq_pos_of_ne_zero hY)
  · push Not at hh
    simp [hh]

open Aperanton.CentreFlipOfTheSlice4D (cutSign cutSign_square cutSign_mem_center
  hol_mul_central integral_line_mul_even_eq_zero cutCount_side_four)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)

/-- Insert the entire spatial polynomial as the even test. The auxiliary
exponential factor is one. This is a single traversal. -/
theorem polynomial_line_mean (l : Fin 3 × ZMod (2*2) × ZMod (2*2)) :
    (∫ X, density X * lineChar l X ∂μ₃) = 0 := by
  have hi (V : Ω) : density (fun e ↦ V e * cutSign l.1 0 e) = density V := by
    unfold density spatial
    apply congrArg (fun x : ℝ ↦ x / (∫ X, spatial X ∂μ₃))
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have h := cutSign_square (M := Λ) l.1 0 p
    simp only [sqChar, hol_mul_central _ (cutSign_mem_center _ _) p h.1 h.2]
  have h := integral_line_mul_even_eq_zero (M := Λ) l.1 0 4
    (lineSite l.1 l.2.1 l.2.2) (cutCount_side_four _ _) den_ct hi 0
  simp only [Aperanton.BondMoveDecimation4D.spatW, Aperanton.LayerBlockSplit4D.wilsonP,
    zero_mul,Real.exp_zero,Finset.prod_const_one,mul_one] at h
  simp_rw [mul_comm (density _)]
  exact h

private lemma abs_walk_mean (w : WalkIdx) :
    |∫ V, density V * walkFam w V ∂μ₃| ≤ 0.635302 := by
  cases w with
  | inl p =>
    change |MarkedSquare.meanTrace p| ≤ _
    obtain ⟨hl,hu⟩ := MarkedSquare.mean_window p
    exact (abs_of_nonneg (by linarith only [hl,MarkedSquare.isolated_floor])).le.trans hu
  | inr l =>
    change |∫ V, density V * lineChar l V ∂μ₃| ≤ _
    rw [polynomial_line_mean]
    norm_num

private lemma centered_walk (w : WalkIdx) (Z X : Ω) :
    centered (physicalBlock (walkPattern w) Z) X ^ 2 ≤ walkFam w Z ^ 2 * 6.9449 := by
  have hm := abs_walk_mean w
  have ht := (abs_sub (walkFam w X) (∫ V, density V * walkFam w V ∂μ₃)).trans
    (add_le_add (walk_abs w X) hm)
  simp_rw [centered, physicalBlock_walk, mul_left_comm (density _) (walkFam w Z),
    integral_const_mul, ← mul_sub, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp ht]) (sq_nonneg _)

/-- Price of a retained row on at most four bonds, under the same
normalized density as in actualCell. -/
theorem walk_marginal (w : WalkIdx) (S : Finset E) (hs : S.card ≤ 4) :
    marginalTrace (keep S) (walkPattern w) ≤ 0.23527^4 * (6.9449 * 4.21) := by
  rw [marginalTrace, assignmentWeight_walk]
  have he (Z : Ω) : marginalEnergy (keep S) (physicalBlock (walkPattern w) Z) ≤
      walkFam w Z ^ 2 * (6.9449 * 4.21) := by
    have hi := cInt μ₃ ((source_cont (physical_col (walkPattern w) Z) (keep S)).pow 2)
    refine le_trans (b := walkFam w Z ^ 2 * 6.9449 * ∫ X, heldMass (keep S) X ^ 2 ∂μ₃) ?_ ?_
    · rw [← integral_const_mul]
      refine integral_mono hi ((cInt μ₃ ((mass_ct _).pow 2)).const_mul _) fun X ↦ ?_
      rw [marginalSource, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (centered_walk w Z X) (sq_nonneg _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (four_density S hs) (by positivity)
  refine mul_le_mul (pow_le_pow_left₀ (by linarith [fundamental_window.1])
    fundamental_window.2 4) ?_ (integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  refine (integral_mono (cInt μ₃ (energy_ct _ _))
    ((cInt μ₃ ((continuous_walkFam w).pow 2)).mul_const _) he).trans ?_
  rw [integral_mul_const]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (walk_unit w) (by norm_num : (0:ℝ) ≤ 6.9449 * 4.21)

private lemma supported_here {m n : Pattern} (h : support n ⊆ support m) :
    outside (keep (support m)) n := by
  intro e he
  apply Fin.ext
  by_contra hn
  have hem := h (show e ∈ support n from active_mem.mpr hn)
  simp [keep,hem] at he

private lemma many_repeats {n : Pattern} (h : (support n).card ≤ 4)
    (hl : 8 ≤ labelDegree n) :
    assignmentWeight n ≤ 0.23527^8 * (17/25)^4 := by
  have he : 4 ≤ ∑ e, ((n e : ℕ) - 1) := by
    have hx : labelDegree n = (∑ e, ((n e : ℕ) - 1)) + (support n).card := by
      have hy (e : E) : (n e : ℕ) = (n e : ℕ) - 1 + (if (n e : ℕ) ≠ 0 then 1 else 0) := by
        split <;> omega
      calc
        _ = ∑ e, ((n e : ℕ) - 1 + (if (n e : ℕ) ≠ 0 then 1 else 0)) :=
          Finset.sum_congr rfl fun e _ ↦ hy e
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [support]
    omega
  have hp (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  refine (Finset.prod_le_prod₀ (fun e _ ↦ hp (n e)) (fun e _ ↦ eigen_repeated (n e))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity) (by positivity)

set_option maxHeartbeats 1900000 in
-- Use the same held support for all repeated assignments in this row.
/-- No condition of equal spins. Every higher assignment using only
the selected links is included, even when it rereads a bond. -/
theorem repeated_row {m : Pattern} (hm : m ∈ fourList) (S : Finset Pattern)
    (hs : ∀ n ∈ S, 6 ≤ labelDegree n ∧ support n ⊆ support m) :
    (∑ n ∈ S, actualCell m n) ≤
      (0.23527^8 * (17/25)^4) * (0.23527^4 * (6.9449 * 4.21)) := by
  classical
  have hc : (support m).card ≤ 4 := (active_card m).trans (degree_walk_mem hm).le
  let A := S.filter (fun n ↦ actualCell m n ≠ 0)
  have he : (∑ n ∈ A, actualCell m n) = ∑ n ∈ S, actualCell m n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn h ↦ ?_
    exact Classical.byContradiction fun h' ↦ h (Finset.mem_filter.mpr ⟨hn,h'⟩)
  rw [← he]
  have hw' (n : Pattern) (hn : n ∈ A) : assignmentWeight n ≤ 0.23527^8 * (17/25)^4 := by
    obtain ⟨hsn,hnz⟩ := Finset.mem_filter.mp hn
    rw [actualCell_comm] at hnz
    obtain ⟨hl,hsub⟩ := hs n hsn
    have hcard := (Finset.card_le_card hsub).trans hc
    refine many_repeats hcard ?_
    obtain ⟨k,hk⟩ := evenCell hnz
    by_contra! h
    have := (sixth hnz (by omega)).1
    omega
  refine (held_row (supported_here (m := m) (n := m) (fun _ h ↦ h))
    A (fun n hn ↦ supported_here (hs n (Finset.mem_filter.mp hn).1).2)
    (r := (0.23527^8 * (17/25)^4)) (by positivity) hw').trans ?_
  obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hm
  change walkPattern w = m at hw
  rw [← hw] at hc ⊢
  exact mul_le_mul_of_nonneg_left (walk_marginal w _ hc) (by positivity)

def confined (N : ℕ) (m : Pattern) : Finset Pattern :=
  if m ∈ fourList then (band N).filter (fun n ↦ support n ⊆ support m) else ∅

def confinedCharge (N : ℕ) := ∑ m ∈ low N, ∑ n ∈ confined N m, actualCell m n

theorem confined_both (N : ℕ) :
    2 * confinedCharge N ≤ 0.00001339165 := by
  have he : (∑ m ∈ fourList, ∑ n ∈ confined N m, actualCell m n) = confinedCharge N := by
    refine Finset.sum_subset (Finset.subset_union_left) fun m _ h ↦ ?_
    simp [confined,h]
  have ht : (∑ m ∈ fourList, ∑ n ∈ confined N m, actualCell n m) =
      ∑ m ∈ fourList, ∑ n ∈ confined N m, actualCell m n :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ actualCell_comm _ _
  have hs : ∀ m ∈ fourList, ∀ n ∈ confined N m,
      6 ≤ labelDegree n ∧ support n ⊆ support m := by
    intro m hm n hn
    rw [confined,ite_eq_left hm] at hn
    obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2.1,hr⟩
  have h := FourBondSpins.both_orders (confined N) hs
  rwa [ht,he,← two_mul] at h

theorem confined_omitted (p : Cover N) {m : Pattern} (hm : m ∈ low N) :
    confined N m ⊆ band N \ p.cells m := by
  intro n hn
  by_cases hf : m ∈ fourList
  · rw [confined,ite_eq_left hf] at hn
    obtain ⟨hb,hs⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_sdiff.mpr ⟨hb, fun h ↦ ?_⟩
    have hv := p.valid m hm n h
    have hne := hv.2.2.2
    have ha : p.tag m n ∈ support n :=
      active_mem.mpr (fun h₀ ↦ hne (Fin.ext h₀))
    exact active_mem.mp (hs ha) (congrArg Fin.val
      (hv.2.1 _ (by simp [hide])))
  · simp [confined,hf] at hn

def other (p : Cover N) :=
  ∑ m ∈ low N, ∑ n ∈ ((band N \ p.cells m) \ confined N m), actualCell m n

theorem omitted_exact (p : Cover N) :
    omitted p = other p + confinedCharge N := by
  unfold omitted other confinedCharge
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hm ↦ (Finset.sum_sdiff (confined_omitted p hm)).symm

/-- Both orders of the confined rows have been paid. The other omitted
entries and the entire upper square still have their original weights. -/
theorem paid_confined (p : Cover N) (hn : N ≤ 244) :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 *
      (middleCharge N + 2 * other p + pairAmount (band N) (band N) +
        2 * rate N * traceLeft p + 0.00001340165) -
        (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  refine (signed_budget p hn).trans (sub_le_sub (mul_le_mul_of_nonneg_left ?_
    (by positivity)) le_rfl)
  rw [fixedCharge,omitted_exact]
  linarith only [confined_both N]

theorem credit_of_remaining (p : Cover N) (hn : N ≤ 244)
    (h : vacuum ^ 2 * sliceTotal ^ 4 *
      (middleCharge N + 2 * other p + pairAmount (band N) (band N) +
        2 * rate N * traceLeft p - 0.005079907644) ≤
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2) : 0 ≤ credit := by
  apply credit_of_reflected_unpaid
  have hF := mul_le_mul_of_nonneg_right full_reflected (sq_nonneg sliceTotal)
  have hv : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  linarith only [paid_confined p hn, h, hF, hv]

/-! ### A block of 64 by 64 two-square trials across one reflection -/

open MarkedSquare (slabMean oppositeFace west zero_east zero_west slab_sum opposite_twice
  isolated_floor square_lower)
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks walkJ_val_of_not_mem)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (continuous_sqChar card_plaquettes_side_four)
open private sp_ct read_inner on_invariant_source vacuum_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

local notation "R₄" => ZMod (2*2)
local notation "Face₄" => Plaquette3D Λ
private abbrev Panel := (Bool × Bool) × R₄ × R₄

private def normalPlane : Bool × Bool → {d : Fin 3 × Fin 3 // d.1 < d.2}
  | (false,false) => ⟨(0,1),by decide⟩
  | (false,true) => ⟨(0,2),by decide⟩
  | _ => ⟨(1,2),by decide⟩

private def layerNumber (j : Bool × Bool) : R₄ := if j.1 && j.2 then 0 else 3

private def leftFace (u : Panel) : Face₄ :=
  (fun i ↦ if i = 0 then layerNumber u.1 else if i = 1 then u.2.1 else u.2.2, normalPlane u.1)

private def rightFace (u : Panel) : Face₄ := oppositeFace 0 0 (leftFace u)

private lemma left_inj : Function.Injective leftFace := by
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩ h
  have ht : ∀ a b : Bool × Bool, normalPlane a = normalPlane b →
      layerNumber a = layerNumber b → a = b := by decide
  have hi := ht i j (congrArg Prod.snd h) (congrArg (fun p : Face₄ ↦ p.1 0) h)
  have hx : x = u := congrArg (fun p : Face₄ ↦ p.1 1) h
  have hy : y = v := congrArg (fun p : Face₄ ↦ p.1 2) h
  rw [hi,hx,hy]

private lemma left_ok (u : Panel) : west 0 0 (leftFace u) := by
  rw [zero_west]
  exact (show ∀ j : Bool × Bool, layerNumber j = 3 ∨
    ((normalPlane j).1.1 ≠ 0 ∧ (normalPlane j).1.2 ≠ 0) ∧ layerNumber j = 0 by decide) u.1

private def westSite (x : V₃) : Bool := decide (x 0 = 3 ∨ x 0 = 0)
private def rightMask : Bits := fun e ↦ !(westSite e.1)

def squareIndex (p : Face₄) := walkPattern (Sum.inl p)

private lemma west_edge (p : Face₄) (e : E) (he : squareIndex p e ≠ 0)
    (k : Bool)
    (hp : (p.1 0 = (if k then 3 else 1) ∨
      (p.2.1.1 ≠ 0 ∧ p.2.1.2 ≠ 0) ∧ p.1 0 = (if k then 0 else 2))) :
    westSite e.1 = k ∧ westSite (shiftSite3D e.1 e.2) = k := by
  have ha : e ∈ sqLinks p := by
    by_contra hn
    exact he (Fin.ext (walkJ_val_of_not_mem (N := 11) (w := Sum.inl p) hn))
  have ht (x : V₃) (i : Fin 3) :
      shiftSite3D x i 0 = if i = 0 then x 0 + 1 else x 0 := by
    by_cases h : i = 0
    · simp [shiftSite3D,h]
    · simp [shiftSite3D,h,Ne.symm h]
  have hs (i : Fin 3) (hi : i = p.2.1.1 ∨ i = p.2.1.2) :
      westSite (shiftSite3D p.1 i) = k := by
    unfold westSite
    rw [ht]
    rcases hp with h | ⟨⟨h₁,h₂⟩,h⟩
    · rw [h]
      split <;> cases k <;> decide
    · rw [ite_eq_right (hi.elim (fun a ↦ a.symm ▸ h₁) (fun a ↦ a.symm ▸ h₂)),h]
      cases k <;> decide
  have hbase : westSite p.1 = k := by
    unfold westSite
    rcases hp with h | ⟨_,h⟩ <;> rw [h] <;> cases k <;> decide
  have hh (i j : Fin 3) (hij : i ≠ j) (hi : i = p.2.1.1 ∨ i = p.2.1.2)
      (hj : j = p.2.1.1 ∨ j = p.2.1.2) :
      westSite (shiftSite3D (shiftSite3D p.1 i) j) = k := by
    by_cases h : j = 0
    · have hn : i ≠ 0 := h ▸ hij
      simpa only [westSite,ht,ite_eq_right hn] using hs j hj
    · simpa only [westSite,ht,ite_eq_right h] using hs i hi
  have hd := ne_of_lt p.2.2
  rcases mem_sqLinks.mp ha with rfl | rfl | rfl | rfl
  · exact ⟨hbase,hs _ (Or.inl rfl)⟩
  · exact ⟨hs _ (Or.inl rfl),hh _ _ hd (Or.inl rfl) (Or.inr rfl)⟩
  · exact ⟨hs _ (Or.inr rfl),hh _ _ hd.symm (Or.inr rfl) (Or.inl rfl)⟩
  · exact ⟨hbase,hs _ (Or.inr rfl)⟩

private lemma sides (a b : Panel) :
    outside rightMask (squareIndex (leftFace a)) ∧
    inside rightMask (squareIndex (rightFace b)) ∧
    separate (squareIndex (leftFace a)) (squareIndex (rightFace b)) := by
  have l := fun e h ↦ west_edge (leftFace a) e h true ((zero_west _).mp (left_ok a))
  have r := fun e h ↦ west_edge (rightFace b) e h false (zero_east _ (left_ok b))
  refine ⟨?_,?_,westSite,l,r⟩
  · intro e he
    by_contra h
    simp [rightMask,(l e h).1] at he
  · intro e he
    by_contra h
    simp [rightMask,(r e h).1] at he

private def twin (u : Panel × Panel) : Pattern :=
  joinIndex rightMask (squareIndex (leftFace u.1)) (squareIndex (rightFace u.2))

private lemma twin_injective : Function.Injective twin := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨ha,hb,_⟩ := sides a b
  obtain ⟨hc,hd,_⟩ := sides c d
  have hl : squareIndex (leftFace a) = squareIndex (leftFace c) := by
    funext e
    cases he : rightMask e
    · simpa [twin,joinIndex,he] using congrFun h e
    · rw [ha e he,hc e he]
  have hr : squareIndex (rightFace b) = squareIndex (rightFace d) := by
    funext e
    cases he : rightMask e
    · rw [hb e he,hd e he]
    · simpa [twin,joinIndex,he] using congrFun h e
  exact Prod.ext (left_inj (Sum.inl.inj (walkPattern_injective hl)))
    (left_inj ((opposite_twice 0 0).injective (Sum.inl.inj (walkPattern_injective hr))))

private lemma twin_degree (u : Panel × Panel) : labelDegree (twin u) = 8 := by
  obtain ⟨ha,hb,_⟩ := sides u.1 u.2
  have h (e : E) : (twin u e : ℕ) = (squareIndex (leftFace u.1) e : ℕ) +
      (squareIndex (rightFace u.2) e : ℕ) := by
    cases he : rightMask e
    · simp [twin,joinIndex,he,hb e he]
    · simp [twin,joinIndex,he,ha e he]
  unfold labelDegree
  simp_rw [h,Finset.sum_add_distrib]
  exact congrArg₂ Nat.add (labelDegree_walk _) (labelDegree_walk _)

def slabPairs := Finset.univ.map (⟨twin,twin_injective⟩ : (Panel × Panel) ↪ Pattern)

theorem slab_card : slabPairs.card = 4096 := by
  rw [slabPairs,Finset.card_map,Finset.card_univ]
  simp [Panel,Fintype.card_prod,ZMod.card]

set_option maxHeartbeats 2000000 in
-- Factor the projected two-face trial and integrate both copies of its character.
theorem two_face_trial {D : Bits} (p q : Face₄) (ho : outside D (squareIndex p))
    (hi : inside D (squareIndex q)) (hv : separate (squareIndex p) (squareIndex q)) :
    let m := joinIndex D (squareIndex p) (squareIndex q)
    assignmentWeight m * trialGain m spatial = fundamental ^ 8 * slabMean p q ^ 2 := by
  let m := joinIndex D (squareIndex p) (squareIndex q)
  have hw : assignmentWeight m = fundamental ^ 8 := by
    rw [show m = joinIndex D (squareIndex p) (squareIndex q) from rfl,
      joined_weight ho hi,squareIndex,squareIndex,assignmentWeight_walk,assignmentWeight_walk]
    ring
  have h (T : Ω) : readBlock spatial m T = sqChar p T * sqChar q T * slabMean p q := by
    have hs := separated_projection ho hi hv sp_ct.1 spatial_gauge T T
    have ht : paste D T T = T := by
      funext e
      cases he : D e <;> simp [paste,he]
    rw [ht] at hs
    have hI (τ : Γ) (X : Ω) :
        spatial (gauge3D τ X) * physicalBlock (squareIndex p) T (gauge3D τ X) =
          spatial X * physicalBlock (squareIndex p) T X := by
      rw [spatial_gauge,physical_symmetric,physical_invariant,physical_symmetric]
    refine hs.trans ?_
    rw [← on_invariant_source _ _ (sp_ct.1.mul (physical_col _ _)) hI]
    have he (X : Ω) : spatial X * physicalBlock (squareIndex p) T X *
        physicalBlock (squareIndex q) T X =
        sqChar p T * sqChar q T * (spatial X * (sqChar p X * sqChar q X)) := by
      rw [squareIndex,squareIndex,physicalBlock_walk,physicalBlock_walk]
      change spatial X * (sqChar p T * sqChar p X) * (sqChar q T * sqChar q X) = _
      ring
    change (∫ X, spatial X * physicalBlock (squareIndex p) T X *
      physicalBlock (squareIndex q) T X ∂μ₃) = _
    simp_rw [he,integral_const_mul,slabMean]
  have hz : (∫ X, spatial X * readBlock spatial m X ∂μ₃) = slabMean p q ^ 2 := by
    simp_rw [h, ← mul_assoc (spatial _) (_ * _) _,integral_mul_const]
    exact (sq _).symm
  have ht : (∫ X, readBlock spatial m X * readBlock spatial m X ∂μ₃) =
      ∫ X, spatial X * readBlock spatial m X ∂μ₃ := by
    rw [read_inner sp_ct.1,ite_eq_left rfl]
  change assignmentWeight m * trialGain m spatial = fundamental ^ 8 * slabMean p q ^ 2
  rw [hw,trialGain,ht,hz,two_mul,add_sub_cancel_right,max_eq_right (sq_nonneg _)]

private lemma twin_trial (a b : Panel) :
    assignmentWeight (twin (a,b)) * trialGain (twin (a,b)) spatial =
      fundamental ^ 8 * slabMean (leftFace a) (rightFace b) ^ 2 :=
  two_face_trial _ _ (sides a b).1 (sides a b).2.1 (sides a b).2.2

private lemma square_card : squareTrials.card = 192 := by
  rw [squareTrials,Finset.card_map,Finset.card_univ,card_plaquettes_side_four]

private lemma square_value {m : Pattern} (hm : m ∈ squareTrials) :
    labelDegree m = 4 ∧ 0.23526^4 * (0.47053 * sliceTotal)^2 ≤
      assignmentWeight m * trialGain m spatial := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hm
  refine ⟨labelDegree_walk (Sum.inl p),?_⟩
  change _ ≤ assignmentWeight (walkPattern (Sum.inl p)) *
    trialGain (walkPattern (Sum.inl p)) spatial
  rw [assignmentWeight_walk,trialGain_walk]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 4)
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) common_probability.1.le)
      ((mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans
        (square_lower p)) 2) (sq_nonneg _) (by positivity)

theorem slab_disjoint : Disjoint squareTrials slabPairs := by
  refine Finset.disjoint_left.mpr fun m hm hn ↦ ?_
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hn
  change twin u = m at hu
  have ht := twin_degree u
  rw [hu,(square_value hm).1] at ht
  contradiction

/-- This uses one 64-by-64 block once. The sign comparison is taken
before squaring, on the sum over the entire rectangle. -/
theorem slab_credit :
    4096 * (0.23526:ℝ)^8 * (0.47053^2 * sliceTotal)^2 ≤
      ∑ m ∈ slabPairs, assignmentWeight m * trialGain m spatial := by
  let y := fun a b ↦ slabMean (leftFace a) (rightFace b)
  let z : ℝ := 0.47053^2 * sliceTotal
  have hc : Fintype.card Panel = 64 := by simp [Panel,Fintype.card_prod,ZMod.card]
  have h : (∑ _a : Panel, ∑ _b : Panel, z) ≤ ∑ a, ∑ b, y a b :=
    slab_sum _ _ leftFace left_ok
  have hz : 0 ≤ z := mul_nonneg (sq_nonneg _) common_probability.1.le
  have hi : (∑ _a : Panel, ∑ _b : Panel, z^2) ≤ ∑ a, ∑ b, (y a b)^2 := by
    have hh : (∑ _a : Panel, ∑ _b : Panel, z^2) +
        2*z*((∑ a, ∑ b, y a b) - ∑ _a : Panel, ∑ _b : Panel, z) ≤
        ∑ a, ∑ b, (y a b)^2 := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib,Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ ↦ by nlinarith only [sq_nonneg (y a b - z)]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))).trans hh
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_ofNat] at hi
  rw [slabPairs,Finset.sum_map]
  change _ ≤ ∑ u : Panel × Panel, assignmentWeight (twin u) * trialGain (twin u) spatial
  rw [Fintype.sum_prod_type]
  simp_rw [twin_trial,← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 8)
    hi (by positivity) (by positivity))
  unfold z
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
-- Add the positive trial contributions over the half-slab injection.
theorem firstForm_slab :
    vacuum * (1.1321 * sliceTotal ^ 2) ≤ firstForm := by
  have hn : (0 : Pattern) ∉ squareTrials ∪ slabPairs := by
    intro h
    rcases Finset.mem_union.mp h with ht | ht
    · have := (square_value ht).1
      simp [labelDegree] at this
    · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp ht
      change twin u = 0 at hu
      have hd := twin_degree u
      simp [hu,labelDegree] at hd
  have h := firstForm_trials (squareTrials ∪ slabPairs) (fun _ ↦ spatial) (fun _ ↦ sp_ct.1)
  rw [Finset.erase_eq_of_notMem hn,Finset.sum_union slab_disjoint] at h
  have hl := Finset.sum_le_sum (s := squareTrials) (fun _ hm ↦ (square_value hm).2)
  rw [Finset.sum_const,square_card,nsmul_eq_mul] at hl
  push_cast at hl
  refine le_trans (mul_le_mul_of_nonneg_left ?_ vacuum_pos.le) h
  linarith only [hl,slab_credit,sq_nonneg sliceTotal]

theorem full_slab : (vacuum * sliceTotal)^2 * 1.1321^2 ≤ fullRoot :=
  full_of_first _ (by norm_num) firstForm_slab

open private full_pos full_sq from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.RaisedWilsonPairs4D (taylorTotal)

private lemma walk_amount :
    walkBlock * sliceTotal ^ 2 ≤ vacuum ^ 2 * (0.00528788 * sliceTotal ^ 4) := by
  have hq := pow_ne_zero 2 common_probability.1.ne'
  unfold walkBlock
  rw [div_mul_cancel₀ _ hq]
  exact mul_le_mul_of_nonneg_left MarkedSquare.prices_with_means (sq_nonneg _)

/-- In the same normalized cell units, retain every unpaid mixed
column and the full upper square. -/
def remaining (p : Cover N) : ℝ :=
  middleCharge N + 2 * other p + pairAmount (band N) (band N) + 2 * rate N * traceLeft p

/-- The numerical allowance here contains the selected square, both
orders of the confined cells, and the degree-244 tail, once each. -/
theorem half_slab (p : Cover N) (hn : N ≤ 244) :
    taylorTotal endpoint (boxHalf4D 2) * sliceTotal ^ 2 +
        (secondForm * sliceTotal / firstForm - firstForm)^2 ≤
      fullRoot * sliceTotal ^ 2 + vacuum ^ 2 * sliceTotal ^ 4 *
        (remaining p + 0.00530128165) := by
  have h := paid_confined p hn
  unfold unpaid at h
  unfold remaining
  linarith only [signed_full_credit,h,walk_amount]

set_option maxHeartbeats 1200000 in
-- Keep both periods and the signed credit while clearing the normalizers.
theorem endpoint_of_remaining (p : Cover N) (hn : N ≤ 244)
    (h : vacuum ^ 2 * sliceTotal ^ 4 * (remaining p - 0.005114660637) ≤
      (secondForm * sliceTotal / firstForm - firstForm)^2) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hf := mul_le_mul_of_nonneg_right full_slab (sq_nonneg sliceTotal)
  have hv : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  have ha : taylorTotal endpoint (boxHalf4D 2) ≤ 1.008126976129 * fullRoot := by
    apply le_of_mul_le_mul_right _ (pow_pos (show 0 < sliceTotal from common_probability.1) 2)
    linarith only [h,half_slab p hn,hf,hv]
  have hh := (Aperanton.RaisedWilsonPairs4D.taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

end
end Aperanton.WilsonHaarContraction4D.SixRows
