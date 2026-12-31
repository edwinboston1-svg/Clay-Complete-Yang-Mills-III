/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D

/-!
# Subtract the common bond in both conditional three-link integrals

On the planar rectangle the two triples are apart. The first
difference defines one signed SU(2) matrix for every test on the second
triple. Its polar radius is at most 0.204. Keeping the second difference
inside the same normalized integral squares the small factor before
returning the two shorter square observables to the centered kernel.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.PlanarDifference
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.SomeLinksOfASquare4D (someLinks tupOf mem_someLinks)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.RunsOfAWalk4D (condList_congr_on)
open Aperanton.SquareOfTheSlice4D (listInt_mono listInt listInt_const_mul listInt_add
  listInt_pos condList continuous_condList)
open Aperanton.SixLinksRoundTwoSquares4D (eq_of_free_of_eqOff)
open Aperanton.ChoiceWithASectorOfRankOne4D (condList_const_mul)
open Aperanton.Su2OneLinkSharpRow4D
  (exists_polar pr pr_add pr_rho pr_smul qShape_rho qShape_add qShape_smul)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_one)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LevelOfTheThreeSidesOfASquare4D
  (sideMember continuous_sideMember chi_hol_update)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open private plane_ct plane_pos fluctuation_cost sp_ct compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private ct_remainder read_linear from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D
open private replace_mean from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private variance_range from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private transport residual exp_ct even4 fix_links add_back integral_add_back from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "av" => condList SU2Group endpointPlane

private lemma expand_res (p : P) (i : Fin 4) (y : Ω → SU2Group) (U : Ω) :
    residual p i y U = condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i y) U -
      0.2 * shorter p i y U := rfl

private lemma comm (x y : SU2Group) : χ (x * y) = χ (y * x) :=
  Aperanton.LinkOfSU2OnTheSlice4D.class_comm' (fun a b ↦
    charPlaq_conj SU2Group su2FundRep a b) _ _

set_option maxHeartbeats 1300000 in
-- The two coefficients and the test are on the same fixed fiber.
theorem pole (p : P) (i : Fin 4) (V : Ω) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ≤ 0.204 ∧
      ∀ x : SU2Group, residual p i (fun _ ↦ x) V = r * χ (u * x) := by
  obtain ⟨a,w,_,_,ha⟩ := fixed_exterior_completion p i V
  let g := (V (plaqLinks3D p i))⁻¹
  obtain ⟨r,u,hr,_,h⟩ := exists_polar (qShape_add (qShape_smul (qShape_rho w) a)
    (qShape_smul (qShape_rho g) (-0.2)))
  have htest (x : SU2Group) : residual p i (fun _ ↦ x) V = r * χ (u * x) := by
    have hx := congrArg (fun A ↦ pr A x) h
    simp only [pr_add,pr_smul,pr_rho] at hx
    rw [expand_res,ha (fun _ ↦ x) (fun _ _ _ ↦ rfl),shorter,comm x]
    unfold g at hx
    linarith only [hx]
  refine ⟨r,u,hr,?_,htest⟩
  have h0 : |residual p i (fun _ ↦ u⁻¹) V| ≤ 0.408 := shifted_exp p i V _
  rw [htest,mul_inv_cancel,charPlaq_one] at h0
  linarith only [(abs_le.mp h0).2]

private lemma moves {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (hd : ∀ X, f X - g X ≤ c) (l : List E) (V : Ω) :
    condList SU2Group endpointPlane l f V - condList SU2Group endpointPlane l g V ≤ c := by
  have hz := listInt_pos SU2Group l sp_ct.1 (fun X ↦ (compare_sp X).1) V
  change listInt SU2Group l (fun U ↦ f U * spatial U) V / listInt SU2Group l spatial V -
    listInt SU2Group l (fun U ↦ g U * spatial U) V / listInt SU2Group l spatial V ≤ c
  rw [← sub_div,div_le_iff₀ hz, sub_le_iff_le_add, ← listInt_const_mul]
  erw [← listInt_add SU2Group l ((continuous_const (y := c)).mul sp_ct.1) (hg.mul sp_ct.1)]
  exact listInt_mono SU2Group l (hf.mul sp_ct.1)
    (((continuous_const (y := c)).mul sp_ct.1).add (hg.mul sp_ct.1))
    (fun U ↦ by
      simp only [Pi.mul_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (hd U)) (compare_sp U).1.le) V

private lemma transferred (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (l : List E) (V : Ω) :
    |av l (remainder p i y) V - av l (residual p i y) V| ≤ 0.000000552 := by
  have he (U) : |remainder p i y U - residual p i y U| ≤ 0.000000552 := by
    rw [remainder,expand_res,sub_sub_sub_cancel_right]
    exact (completion_transfer p i hy hg U).2
  have hb := exp_ct p i hc hg
  have hr := ct_remainder p i hc hg
  rw [abs_le]
  constructor
  · have h := moves hb hr (c := 0.000000552)
      (fun U ↦ (le_abs_self _).trans (by rw [abs_sub_comm]; exact he U)) l V
    linarith only [h]
  · exact moves hr hb (fun U ↦ (le_abs_self _).trans (he U)) l V

local notation "triple" => (fun (p : P) (i : Fin 4) ↦ someLinks p (othersOf i))

private lemma same_pole (p : P) (i : Fin 4) (l : List E)
    (hfar : ∀ e ∈ l, FarFromSome p (othersOf i) e)
    {y : Ω → SU2Group} (hy : heldAt (triple p i) y)
    (U V : Ω) (he : ∀ a, a ∉ l → U a = V a) :
    residual p i y U = residual p i (fun _ ↦ y U) V := by
  let g := y U
  let b := condList SU2Group W₀ (triple p i) (completion p i (fun _ ↦ g))
  have hh : b U = b V := eq_of_free_of_eqOff l (c := b)
    (fun e h W x ↦ fixed_test (hfar e h) (w := W₀) (fun _ _ ↦ Real.exp_pos _) W x g)
    U V he
  have hv : plaqLinks3D p i ∉ l := fun hi ↦ (hfar _ hi).1 i rfl
  have ht : condList SU2Group W₀ (triple p i) (completion p i y) U = b U := by
    refine condList_congr_on W₀ _ U fun W hW ↦ ?_
    simp only [completion,g,hy W U hW]
  rw [expand_res,expand_res,ht,hh,shorter,shorter,he _ hv]

private lemma fixed_hol (q : P) (j : Fin 4) (x : SU2Group) (V : Ω) :
    completion q j (fun _ ↦ x) V = χ (x⁻¹ * transport q j V) := by
  rw [completion,sqChar,chi_hol_update even4,transport,← mul_inv_rev,
      charPlaq_inv SU2Group su2FundRep]

/-- The correction contains the old face at its actual held link, with
the same conditional normalizer as in the first three-link response. -/
def adjusted (p q : P) (i j : Fin 4) (V : Ω) :=
  av (triple q j) (remainder p i (transport q j)) V -
    0.2 * av (triple p i) (sqChar p) V

private lemma old_read (p : P) (i : Fin 4) (V : Ω) :
    |av (triple p i) (sqChar p) V - 0.4 -
      residual p i (fun _ ↦ V (plaqLinks3D p i)) V| ≤ 0.000000552 := by
  let e := plaqLinks3D p i
  have hq : heldAt (triple p i) (fun X ↦ X e) := by
    intro U W hu
    refine hu _ (fun hh ↦ ?_)
    obtain ⟨a,ha,he⟩ := mem_someLinks.mp hh
    exact Aperanton.SquareOfTheSlice4D.plaqLinks3D_ne even4 p
      ((mem_othersOf a i).mp ha) he
  have hh : completion p i (fun X ↦ X e) = sqChar p := by
    funext X
    simp only [completion,e,Function.update_eq_self]
  have h := (completion_transfer p i hq (by rw [hh]; exact continuous_sqChar _) V).2
  have h' : condList SU2Group W₀ (triple p i) (completion p i (fun _ ↦ V e)) V =
      condList SU2Group W₀ (triple p i) (sqChar p) V := by
    rw [← hh]
    refine condList_congr_on W₀ _ V fun U hu ↦ ?_
    have hv : U e = V e := hq U V hu
    simp only [completion,hv]
  rw [expand_res,h',shorter,mul_inv_cancel,charPlaq_one]
  rw [hh] at h
  convert h using 2
  ring

set_option maxHeartbeats 2100000 in
-- The second rotation is common to every point of its three-link integral.
theorem double_bound (p q : P) (i j : Fin 4)
    (hc : plaqLinks3D p i = plaqLinks3D q j)
    (hf : ∀ e ∈ triple q j, FarFromSome p (othersOf i) e)
    (hy : heldAt (triple p i) (transport q j))
    (hg : Continuous (completion p i (transport q j))) (V : Ω) :
    |adjusted p q i j V - (-0.08)| ≤ 0.083233 := by
  let y := transport q j
  let l := triple q j
  let e := plaqLinks3D p i
  obtain ⟨r,u,hr,hb,ht⟩ := pole p i V
  let g := fun _ : Ω ↦ u⁻¹
  have heq : av l (residual p i y) V = r * av l (completion q j g) V := by
    rw [← condList_const_mul]
    refine condList_congr_on endpointPlane l V fun U hU ↦ ?_
    rw [same_pole p i l hf hy U V hU,ht]
    simp only [g,fixed_hol,inv_inv]
  have hshort : shorter q j g V = χ (u * V e) := by
    rw [shorter,← hc]
    change χ (u⁻¹ * (V e)⁻¹) = _
    rw [← mul_inv_rev,charPlaq_inv SU2Group su2FundRep,comm]
  have hcq : Continuous (completion q j g) := by
    simp only [g,show completion q j (fun _ ↦ u⁻¹) =
        (fun U ↦ χ ((u⁻¹)⁻¹ * transport q j U)) from funext (fixed_hol q j u⁻¹)]
    exact (continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_const.mul (continuous_sideMember q j).inv)
  have hq := shifted_polynomial q j (y := g) (fun _ _ _ ↦ rfl) hcq V
  rw [hshort] at hq
  have hmain : |av l (residual p i y) V -
      0.2 * residual p i (fun _ ↦ V e) V| ≤ 0.204 * 0.408000552 := by
    rw [heq,ht,mul_left_comm (0.2:ℝ),← mul_sub,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul hb hq (abs_nonneg _) (by norm_num)
  have h₁ := transferred p i hy (continuous_sideMember q j).inv hg l V
  have h₂ := old_read p i V
  change |av l (remainder p i y) V - 0.2 * av (triple p i) (sqChar p) V - (-0.08)| ≤ _
  simp only [e,y,l] at hmain h₁ ⊢
  rw [abs_le] at h₁ h₂ hmain ⊢
  constructor <;> linarith only [h₁,h₂,hmain]

open Aperanton.WilsonHaarContraction4D.OffWalk (kernelPart square_all)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_sum_left cenForm_const_mul_left)
open private cInt physical_ct physical_col assignmentWeight_nn cell_price
  fluctuation fluctuation_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private centered_cs rr rr_ct mass_identity off_links replace_on_held from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

set_option maxHeartbeats 1600000 in
-- The cross term belongs to the same probability as both variances.
private lemma young {b d : Ω → ℝ} (hb : Continuous b) (hd : Continuous d) {A B : ℝ}
    (cost : ∀ x y : ℝ, (x + 0.2 * y)^2 ≤ A*x^2 + B*y^2) :
    sliceVariance (add_back b d) ≤ A * sliceVariance b + B * sliceVariance d := by
  have ht : Continuous density := sp_ct.1.div_const _
  have hc : Continuous (add_back b d) := hb.add (continuous_const.mul hd)
  have hm : (∫ X, density X * add_back b d X ∂μ₃) =
      (∫ X, density X * b X ∂μ₃) + 0.2 * ∫ X, density X * d X ∂μ₃ := by
    rw [← integral_const_mul]
    erw [← integral_add (cInt μ₃ (ht.mul hb)) ((cInt μ₃ (ht.mul hd)).const_mul (0.2:ℝ))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
      simp only [add_back,Pi.mul_apply]
      ring)
  have he (X) : fluctuation (add_back b d) X = fluctuation b X + 0.2 * fluctuation d X := by
    unfold fluctuation
    rw [hm,add_back]
    ring
  have h₁ := fluctuation_ct hb
  have h₂ := fluctuation_ct hd
  have h₃ := fluctuation_ct hc
  rw [← fluctuation_cost hc,← fluctuation_cost hb,← fluctuation_cost hd,
    ← integral_const_mul,← integral_const_mul]
  erw [← integral_add ((cInt μ₃ (h₁.mul h₁)).const_mul (A:ℝ))
    ((cInt μ₃ (h₂.mul h₂)).const_mul (B:ℝ))]
  refine integral_mono (cInt _ (h₃.mul h₃)) (cInt _
    ((continuous_const.mul (h₁.mul h₁)).add (continuous_const.mul (h₂.mul h₂)))) fun X ↦ ?_
  simp only [Pi.mul_apply,he]
  simpa only [sq] using cost (fluctuation b X) (fluctuation d X)

private def proj (p : P) := av (someLinks p [0,1,2,3]) (sqChar p)

private lemma proj_ct (p : P) : Continuous (proj p) :=
  continuous_condList SU2Group plane_ct plane_pos _ (continuous_sqChar p)

def surrogate (p q : P) (i j : Fin 4) :=
  add_back (add_back (adjusted p q i j) (proj p)) (proj q)

private lemma adj_ct (p q : P) (i j : Fin 4)
    (hg : Continuous (completion p i (transport q j))) : Continuous (adjusted p q i j) :=
  (continuous_condList SU2Group plane_ct plane_pos (triple q j)
    (ct_remainder p i (continuous_sideMember q j).inv hg)).sub
      (continuous_const.mul (continuous_condList SU2Group plane_ct plane_pos (triple p i)
        (continuous_sqChar p)))

/-- Both restored square marginals are under the original normalized
polynomial law. The constant term is retained until the variance. -/
theorem energy (p q : P) (i j : Fin 4)
    (hc : plaqLinks3D p i = plaqLinks3D q j)
    (hf : ∀ e ∈ triple q j, FarFromSome p (othersOf i) e)
    (hy : heldAt (triple p i) (transport q j))
    (hg : Continuous (completion p i (transport q j))) :
    sliceVariance (surrogate p q i j) ≤ 0.02433 := by
  have hb := adj_ct p q i j hg
  have hv := variance_range hb (-0.08) 0.083233 (double_bound p q i j hc hf hy hg)
  have h₁ := young hb (proj_ct p) (A := 13/9) (B := 0.13)
    (fun x y ↦ by linarith only [sq_nonneg ((2:ℝ)/3*x - 0.3*y)])
  have h₂ := young (b := add_back (adjusted p q i j) (proj p))
    (hb.add (continuous_const.mul (proj_ct p))) (proj_ct q)
    (A := 1.3025) (B := 0.04+16/121)
    (fun x y ↦ by linarith only [sq_nonneg (0.55*x - (4:ℝ)/11*y)])
  have hp : sliceVariance (proj p) ≤ 0.03307 := square_all p
  have hq : sliceVariance (proj q) ≤ 0.03307 := square_all q
  unfold surrogate
  linarith only [hv,h₁,h₂,hp,hq]

private lemma miss {n : Pattern} {p : P} (h : ∀ k, (n (plaqLinks3D p k) : ℕ) = 0)
    (is : List (Fin 4)) : ∀ e ∈ someLinks p is, (n e : ℕ) = 0 := by
  intro e he
  obtain ⟨k,_,rfl⟩ := mem_someLinks.mp he
  exact h k

set_option maxHeartbeats 2400000 in
-- The subtracted old read and both restorations use one spatial center.
theorem pairing (p q : P) (i j : Fin 4)
    (hg : Continuous (completion p i (transport q j)))
    (hs : shorter p i (transport q j) = sqChar q) (n : Pattern)
    (hp : ∀ k, (n (plaqLinks3D p k) : ℕ) = 0)
    (hq : ∀ k, (n (plaqLinks3D q k) : ℕ) = 0) (Z : Ω) :
    (∫ X, source (physicalBlock n Z) X * surrogate p q i j X ∂μ₃) =
      ∫ X, source (physicalBlock n Z) X * completion p i (transport q j) X ∂μ₃ := by
  let f := physicalBlock n Z
  have hf := physical_col n Z
  have ha := adj_ct p q i j hg
  have hb := ct_remainder p i (y := transport q j) (continuous_sideMember q j).inv hg
  have hd := continuous_condList SU2Group plane_ct plane_pos (triple q j) hb
  have he := continuous_condList SU2Group plane_ct plane_pos (triple p i) (continuous_sqChar p)
  have h₁ := covariance_difference p i (y := transport q j) (continuous_sideMember q j).inv hg hf
    (fix_links _ n (miss hp _) Z)
  rw [hs,replace_mean _ hb hf (fix_links _ n (miss hq (othersOf j)) Z)] at h₁
  have h₂ := replace_mean _ (continuous_sqChar p) hf (fix_links _ n (miss hp (othersOf i)) Z)
  have h₃ : (∫ X, source f X * proj p X ∂μ₃) = ∫ X, source f X * sqChar p X ∂μ₃ :=
    (replace_on_held _ (continuous_sqChar p) hf (off_links _ n (miss hp _) Z)).symm
  have h₄ : (∫ X, source f X * proj q X ∂μ₃) = ∫ X, source f X * sqChar q X ∂μ₃ :=
    (replace_on_held _ (continuous_sqChar q) hf (off_links _ n (miss hq _) Z)).symm
  have hadd : Continuous (add_back (adjusted p q i j) (proj p)) :=
    ha.add (continuous_const.mul (proj_ct p))
  rw [surrogate,integral_add_back hadd (proj_ct q) hf,integral_add_back ha (proj_ct p) hf]
  have h₅ : (∫ X, source f X * adjusted p q i j X ∂μ₃) =
      (∫ X, source f X * av (triple q j) (remainder p i (transport q j)) X ∂μ₃) -
      0.2 * ∫ X, source f X * av (triple p i) (sqChar p) X ∂μ₃ :=
    read_linear hf hd he
  unfold f at h₃ h₄ h₅
  rw [h₅,h₃,h₄,h₂]
  rw [sub_add_cancel, ← h₁, sub_add_cancel]

set_option maxHeartbeats 2000000 in
-- Use the exact two-field kernel, cancelling the fourth slice power once.
private lemma aggregate (p q : P) (i j : Fin 4)
    (hc : plaqLinks3D p i = plaqLinks3D q j)
    (hf : ∀ e ∈ triple q j, FarFromSome p (othersOf i) e)
    (hy : heldAt (triple p i) (transport q j))
    (hg : Continuous (completion p i (transport q j)))
    (hs : shorter p i (transport q j) = sqChar q) (m : Pattern)
    (hm : ∀ X Y, physicalBlock m X Y =
      completion p i (transport q j) X * completion p i (transport q j) Y)
    (S : Finset Pattern)
    (hp : ∀ n ∈ S, ∀ k, (n (plaqLinks3D p k) : ℕ) = 0)
    (hq : ∀ n ∈ S, ∀ k, (n (plaqLinks3D q k) : ℕ) = 0) :
    (∑ n ∈ S, (actualCell n m + actualCell m n)) ≤
      2 * assignmentWeight m * Real.sqrt (pairAmount S S) * 0.02433 := by
  let y := transport q j
  let g := surrogate p q i j
  have ha := adj_ct p q i j hg
  have hb : Continuous (add_back (adjusted p q i j) (proj p)) :=
    ha.add (continuous_const.mul (proj_ct p))
  have ht : Continuous g := hb.add (continuous_const.mul (proj_ct q))
  have hv : sliceVariance g ≤ 0.02433 := energy p q i j hc hf hy hg
  have sub (n) (hn : n ∈ S) := pairing p q i j hg hs n (hp n hn) (hq n hn)
  let k (n : Pattern) (X Y : Ω) := assignmentWeight n * physicalBlock n X Y
  have hk (n) : Continuous fun p : Ω × Ω ↦ k n p.1 p.2 :=
    continuous_const.mul (physical_ct n)
  have heq : sliceTotal ^ 4 * (∑ n ∈ S, (actualCell n m + actualCell m n)) =
      cenForm μ₃ spatial (kernelPart S) (rr g) * (2 * assignmentWeight m) := by
    rw [show kernelPart S = fun X Y ↦ ∑ n ∈ S, k n X Y from rfl,
      cenForm_sum_left μ₃ sp_ct.1 S k hk _ (rr_ct ht),Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have ha : cenForm μ₃ spatial (physicalBlock n) (rr g) =
        cenForm μ₃ spatial (physicalBlock n) (physicalBlock m) := by
      rw [show physicalBlock m = rr (completion p i y) from funext fun X ↦ funext (hm X),
        mass_identity ht,mass_identity hg]
      exact congrArg (sliceTotal ^ 4 * ·) (integral_congr_ae
        (Filter.Eventually.of_forall fun Z ↦ congrArg (· ^ 2 : ℝ → ℝ) (sub n hn Z)))
    unfold k
    rw [actualCell_comm m n,cenForm_const_mul_left,ha,mul_add,← cell_price]
    ring
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  rw [heq]
  have h := (centered_cs S ht).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  refine (mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num) (assignmentWeight_nn m))).trans_eq ?_
  ring

open Aperanton.SixLinksRoundTwoSquares4D
  (sixWalk walkVal_sixWalk nodup_someLinks sideWalk walkVal_sideWalk sideMember_congr)
open Aperanton.WalkRoundTwoSquares4D
  (sideOrder sideOrder_props chained_sixWalk nodup_map_fst_sixWalk length_sixWalk map_fst_sideWalk)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (exists_walkVal_update)
open Aperanton.ChoiceWithASectorOfRankOne4D (prod_eq_pow_length_of_nodup
  walkChoice walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal dirVal)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.PairsOfTwoPlanes4D
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open private oneSpin scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

open private far_other from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open Aperanton.PairsOfOnePlane4D (plc plc' fwd rectChoice common_link far_sides nodup_sites)

set_option maxHeartbeats 2200000 in
-- Match both orientations to the projected two-field kernel.
private lemma six (p q : P) (i j : Fin 4)
    (hcommon : plaqLinks3D p i = plaqLinks3D q j)
    (hfar : ∀ k, k ≠ j → FarFromSome p (sideOrder i) (plaqLinks3D q k))
    (hs : ((sixWalk p i q j).map stepSrc).Nodup)
    (S : Finset Pattern) (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D p k) : ℕ) = 0)
    (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D q k) : ℕ) = 0) :
    let m := walkChoice 11 (sixWalk p i q j)
    (∑ n ∈ S, (actualCell n m + actualCell m n)) ≤
      2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.02433 := by
  have hdis : ∀ j' : Fin 4, j' ≠ j → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D q j' :=
    fun k hk ↦ (hfar k hk).1
  let y := transport q j
  let w := sixWalk p i q j
  let m := walkChoice 11 w
  have hnd : (w.map Prod.fst).Nodup := nodup_map_fst_sixWalk even4 hdis
  have hn : w.length = 6 := length_sixWalk p q i j
  have hh : heldAt (someLinks p (othersOf i)) y := by
    intro U V hu
    apply congrArg Inv.inv
    apply sideMember_congr
    intro k hk
    refine hu (plaqLinks3D q k) ?_
    intro hmem
    obtain ⟨a,_,ha⟩ := mem_someLinks.mp hmem
    exact hdis k hk a ha
  have hv (U : Ω) : completion p i y U = χ (walkVal w U) := by
    unfold w
    rw [completion,sqChar,chi_hol_update even4,walkVal_sixWalk]
    rfl
  have hg : Continuous (completion p i y) := by
    rw [show completion p i y = fun U ↦ χ (walkVal w U) from funext hv]
    exact (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal w)
  have hshort : shorter p i y = sqChar q := by
    funext U
    have hcq := chi_hol_update even4 q U j (U (plaqLinks3D q j))
    rw [Function.update_eq_self] at hcq
    rw [shorter,hcommon,sqChar,hcq]
    change χ ((sideMember (tupOf q U) j)⁻¹ * (U (plaqLinks3D q j))⁻¹) = _
    rw [← mul_inv_rev,charPlaq_inv SU2Group su2FundRep]
    exact Aperanton.LinkOfSU2OnTheSlice4D.class_comm' (fun a b ↦
      charPlaq_conj SU2Group su2FundRep a b) _ _
  have hd (f : Fin 13 → ℝ) (hf : f 0 = 1) : (∏ a, f (m a)) = f 1 ^ 6 := by
    have h := prod_eq_pow_length_of_nodup hnd (fun a ↦ f (m a)) (f 1)
      (fun a ha ↦ congrArg f (Fin.ext (walkChoice_val_of_mem ha)))
      (fun a ha ↦ (congrArg f (Fin.ext (walkChoice_val_of_not_mem ha))).trans hf)
    rwa [List.length_map,hn] at h
  have hm (X Y : Ω) : physicalBlock m X Y = completion p i y X * completion p i y Y := by
    have hs₁ := sector_closed_walk (g := w) (by intro h; rw [h] at hn; cases hn)
      (chained_sixWalk hcommon) hs hnd (fun e ↦ (m e : ℕ))
      (fun _ he ↦ walkChoice_val_of_mem he) (fun _ he ↦ walkChoice_val_of_not_mem he) Y X
    have he (τ : Site3D Λ → SU2Group) :
        blockKernel m (gauge3D τ X) Y =
          (2:ℝ)^w.length * ∏ a, spinChar (m a) (linkArg τ Y X a) := by
      unfold blockKernel oneSpin
      rw [Finset.prod_mul_distrib,hd (fun z ↦ (z:ℝ)+1) (by norm_num),hn]
      norm_num [linkArg,gauge3D]
    unfold physicalBlock
    simp_rw [he]
    rw [integral_const_mul,hs₁,mul_div_cancel₀ _ (by positivity : (2:ℝ)^w.length ≠ 0),hv,hv]
    exact mul_comm _ _
  have hwgt : assignmentWeight m = fundamental^6 := by
    rw [assignmentWeight,hd eigen scalar_eigen,eigen_one_poly]
  have ht : ∀ a ∈ triple q j, FarFromSome p (othersOf i) a := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp he
    exact far_other (hfar k ((mem_othersOf k j).mp hk))
  have h := aggregate p q i j hcommon ht hh hg hshort m hm S h₁ h₂
  rw [hwgt] at h
  exact h

/-- All periodic 1-by-2 rectangles, through the source assignment. -/
theorem rectangle (x : P × Bool) (S : Finset Pattern)
    (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D x.1 k) : ℕ) = 0)
    (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (fwd x.1 x.2) k) : ℕ) = 0) :
    (∑ n ∈ S, (actualCell n (rectChoice 11 x) + actualCell (rectChoice 11 x) n)) ≤
      2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.02433 :=
  six _ _ _ _ (common_link x.1 x.2) (far_sides x.1 x.2) (nodup_sites x.1 x.2) S h₁ h₂

open Aperanton.WilsonHaarContraction4D.StripCover
  (account first second index partners covered paid)
open Aperanton.WilsonHaarContraction4D.PrivateBond (strip improved_exchange)
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (corner)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (rest restCharge split_price)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open private chooseTag band_eq from
  Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
open private subset_price from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

local notation "Tag" => ((P × Bool) ⊕ Corner)
private def factor : Tag → ℝ
  | .inl _ => 0.02433
  | .inr _ => 0.0695797

private lemma factor_nn (z : Tag) : 0 ≤ factor z := by
  cases z <;> norm_num [factor]

private theorem count_factor :
    ∑ m ∈ strip, factor (chooseTag m) ≤ 384 * 0.02433 + 768 * 0.0695797 := by
  classical
  have hx : ∀ m ∈ strip, m = index (chooseTag m) := by
    intro m hm
    rw [chooseTag,dite_eq_left hm]
    exact Classical.choose_spec (covered hm)
  have hi : Set.InjOn chooseTag (↑strip : Set Pattern) := by
    intro m hm n hn h
    exact (hx m hm).trans ((congrArg index h).trans (hx n hn).symm)
  rw [← Finset.sum_image (f := factor) hi]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ ↦
    factor_nn z)).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [factor,Finset.sum_const,Finset.card_univ,Aperanton.PairsOfOnePlane4D.card_pairs,
    card_corners,nsmul_eq_mul]
  norm_num

private lemma one_way (m : Pattern) (hm : m ∈ strip) (T : Finset Pattern) :
    (∑ n ∈ partners m T, actualCell m n) ≤
      fundamental ^ 6 * Real.sqrt (pairAmount T T) * factor (chooseTag m) := by
  classical
  have hchoose : m = index (chooseTag m) := by
    rw [chooseTag,dite_eq_left hm]
    exact Classical.choose_spec (covered hm)
  let S := partners m T
  have h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (first (chooseTag m)) k) : ℕ) = 0 :=
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.2.1
  have h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (second (chooseTag m)) k) : ℕ) = 0 :=
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.2.2
  have h (z : Tag) (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (first z) k) : ℕ) = 0)
      (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (second z) k) : ℕ) = 0) :
      (∑ n ∈ S, (actualCell n (index z) + actualCell (index z) n)) ≤
        2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * factor z := by
    cases z with
    | inl x => exact rectangle x S h₁ h₂
    | inr x => exact corner x S h₁ h₂
  have he := h (chooseTag m) h₁ h₂
  rw [← hchoose] at he
  simp only [fun n ↦ actualCell_comm n m, Finset.sum_add_distrib] at he
  have hsub : S ⊆ T := Finset.filter_subset _ _
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (subset_price hsub)) (by positivity : 0 ≤ fundamental ^ 6))
      (factor_nn (chooseTag m))
  change (∑ n ∈ S, actualCell m n) ≤ _
  exact le_trans (by linarith only [he]) ht

/-- The tag assignment is injective. Charge each ordered entry once, at
the cheaper price for planar rectangles, retaining the corner price. -/
theorem strip_price (T : Finset Pattern) :
    (∑ p ∈ paid T, actualCell p.1 p.2) ≤ 0.01064683 * Real.sqrt (pairAmount T T) := by
  classical
  have eq : (∑ p ∈ paid T, actualCell p.1 p.2) =
      ∑ m ∈ strip, ∑ n ∈ partners m T, actualCell m n := by
    rw [paid,Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have he : T.filter (fun n ↦ n ∈ partners m T) = partners m T := by
      ext n
      simp [partners]
    rw [← Finset.sum_filter,he]
  rw [eq]
  refine (Finset.sum_le_sum (fun m hm ↦ one_way m hm T)).trans ?_
  rw [← Finset.mul_sum]
  have hcount := mul_le_mul_of_nonneg_left count_factor
    (by positivity : 0 ≤ fundamental ^ 6 * Real.sqrt (pairAmount T T))
  have h := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1)
    fundamental_window.2 6
  have hx := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (pairAmount T T))
  linarith only [hx,hcount,Real.sqrt_nonneg (pairAmount T T)]

theorem remaining :
    restCharge ≤ StripCover.unpaid + 0.01064683 * Real.sqrt (restCharge + 0.000440711458) := by
  have hband : bandPrice ≤ restCharge + 0.000440711458 := by
    rw [split_square,split_rest]
    linarith only [diagonal_bound,improved_exchange,split_price]
  rw [band_eq] at hband
  exact le_trans (le_of_eq account.symm) (add_le_add le_rfl
    ((strip_price _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hband) (by norm_num))))

private lemma budget :
    0.04769317 * (restCharge - 0.000410195620) ≤ 0.05834 * (StripCover.unpaid - 0.00009962427) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hv := Real.sq_sqrt (show 0 ≤ restCharge + 0.000440711458 by linarith)
  linarith only [remaining, hv, sq_nonneg (Real.sqrt (restCharge + 0.000440711458) - 0.02917)]

set_option maxHeartbeats 1600000 in
-- Carry the mismatch, the four-period credit and the signed loss through the square-root bound.
theorem signed_residual :
    0.04769317 * (0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401) ≤
      0.05834 * 1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (StripCover.unpaid - 0.00009962427) := by
  refine (mul_le_mul_of_nonneg_left PrivateBond.joint_after_private (by norm_num :
    (0 : ℝ) ≤ 0.04769317)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left budget
    (by positivity : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4)]

/-- A sufficient residual in the original units, without dropping the
high tail or debiting the exchange estimate a second time. -/
theorem endpoint_of_unpaid (hu : StripCover.unpaid ≤ 0.00009962427) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply PrivateBond.endpoint_of_price
  linarith only [budget,hu]

end
end Aperanton.WilsonHaarContraction4D.PlanarDifference
