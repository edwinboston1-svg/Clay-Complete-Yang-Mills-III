/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D

/-!
# The signed difference on a fourth separated link

Integrate the two reads at one common polar coordinate. The target
transport may be inverted. The centered response uses the original
polynomial measure both on the triple and on the separated link.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory

namespace Aperanton.WilsonHaarContraction4D.SeparatedDifference
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.LatticeGaugeModel4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.RunsOfAWalk4D (condList_congr_on abs_condList_le_of_subset)
open Aperanton.PairsOfTwoPlanes4D (integral_linkLev_sq_le)
open Aperanton.SquareOfTheSlice4D (listInt_mono)
open private plane_ct plane_pos fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private polynomial_drift from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private ct_shorter ct_remainder from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D
open private replace_mean transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
open Aperanton.WilsonHaarContraction4D.EndpointCycles (readsOnce)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (su2_link_tilt_staples)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (stapleSize stapleSize_eq_of_polar integral_stars_eq linkLev)
open private cInt sp_ct expSpatial compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private unroll positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
open Aperanton.SquareOfTheSlice4D (listInt listInt_const_mul listInt_add
  listInt_pos integral_listInt continuous_listInt)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starW starSet restW spatW_update_eq)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.SomeLinksOfASquare4D (word4 word4_tilted)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "μH" => probHaar SU2Group

open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D (continuous_linkLev linkLev_nonneg)
open Aperanton.LevelAtMostHalfTheTilt4D (integral_square_le_second)

private lemma moments (e : E) (V : Ω) :
    ∃ u : SU2Group, ∀ (X : Fin 4 → SU2Group) (i : Fin 4),
      (∫ x, expSpatial (Function.update V e x) * χ (word4 (Function.update X i x)) ∂μH) =
        listInt SU2Group [e] expSpatial V *
          (linkLev endpoint e V * χ (word4 (Function.update X i u))) := by
  obtain ⟨r,u,hr,hr4,hp,ht⟩ := su2_link_tilt_staples (M := Λ) (fun _ ↦ by norm_num)
    (endpoint : ℝ) e V
  let t := (endpoint : ℝ) * r
  have hw (x : SU2Group) : expSpatial (Function.update V e x) =
      restW W₀ {e} V * Real.exp (t * χ (x * u)) := by
    unfold expSpatial
    rw [spatW_update_eq SU2Group (fun _ ↦ by norm_num),ht x]
  refine ⟨u⁻¹,fun X i ↦ ?_⟩
  have hm (k : ℕ) : (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
      restW W₀ {e} V * (spinLevel k t * tiltZ χ t *
        spinChar k (word4 (Function.update X i u⁻¹))) := by
    simp only [hw,mul_assoc]
    rw [integral_const_mul,word4_tilted]
    ring
  have h0 := hm 0
  simp only [spinChar_zero,spinLevel_zero,mul_one,one_mul] at h0
  change listInt SU2Group [e] expSpatial V = _ at h0
  have hc := hm 1
  simp only [spinChar_one] at hc
  rw [hc,h0,linkLev,stapleSize_eq_of_polar hr hp]
  unfold t
  ring

private def residual (p : P) (i : Fin 4) (y : Ω → SU2Group) (V : Ω) :=
  condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i y) V -
    0.2 * shorter p i y V

private lemma exp_ct (p : P) (i : Fin 4) {y : Ω → SU2Group} (hc : Continuous y)
    (hg : Continuous (completion p i y)) : Continuous (residual p i y) :=
  (continuous_condList SU2Group
    (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
    (fun _ _ ↦ Real.exp_pos _) _ hg).sub (continuous_const.mul (ct_shorter p i hc))

private lemma sup_residual (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (V : Ω) :
    |residual p i y V| ≤ 0.408 := by
  obtain ⟨a,u,_,_,hu⟩ := fixed_exterior_completion p i V
  have hz := shifted_exp p i V (y V)
  rw [hu _ (show heldAt (someLinks p (othersOf i)) (fun _ : Ω ↦ y V) from fun _ _ _ ↦ rfl),
    ← hu y hy] at hz
  exact hz

set_option maxHeartbeats 1800000 in
-- The inserted transporter is frozen before each normalized triple update.
private lemma two_reads (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) (V : Ω) :
    ∃ (a : ℝ) (X Y : Fin 4 → SU2Group) (j k : Fin 4), ∀ x : SU2Group,
      residual p i y (Function.update V e x) =
        a * χ (word4 (Function.update X j x)) - 0.2 * χ (word4 (Function.update Y k x)) := by
  let l := someLinks p (othersOf i)
  let b := condList SU2Group W₀ l (completion p i y)
  obtain ⟨a,u,_,_,h⟩ := fixed_exterior_completion p i V
  obtain ⟨A,B,d,hA⟩ := ho V
  obtain ⟨X,j,hX⟩ := unroll (u * A) B d
  obtain ⟨Y,k,hY⟩ := unroll A (B * (V (plaqLinks3D p i))⁻¹) d
  refine ⟨a,X,Y,j,k,fun x ↦ ?_⟩
  let g := y (Function.update V e x)
  have h' := h (fun _ ↦ g) (fun _ _ _ ↦ rfl)
  have hu' : b (Function.update V e x) =
      condList SU2Group W₀ l (completion p i (fun _ ↦ g)) (Function.update V e x) := by
    refine condList_congr_on W₀ l _ fun U hU ↦ ?_
    simp only [completion,hy U _ hU,g]
  have hv : condList SU2Group W₀ l (completion p i (fun _ ↦ g)) (Function.update V e x) =
      condList SU2Group W₀ l (completion p i (fun _ ↦ g)) V :=
    fixed_test hfar (w := W₀) (fun _ _ ↦ Real.exp_pos _) V x g
  change b (Function.update V e x) - 0.2 * shorter p i y (Function.update V e x) = _
  rw [hu',hv,h',← hX,← hY,shorter,Function.update_of_ne (hfar.1 i)]
  simp only [g,hA,mul_assoc]

private lemma updating {ι : Type} [DecidableEq ι] (V : ι → SU2Group) (e : ι) :
    Continuous fun x : SU2Group ↦ Function.update V e x := by
  apply continuous_pi
  intro i
  by_cases h : i = e
  · subst i
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

set_option maxHeartbeats 1700000 in
-- The two tilted characters see the same member and the same mass.
private lemma exact_fourth (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) (V : Ω) :
    ∃ u, condList SU2Group W₀ [e] (residual p i y) V =
        linkLev endpoint e V * residual p i y (Function.update V e u) := by
  obtain ⟨u,hu⟩ := moments e V
  obtain ⟨a,X,Y,j,k,h⟩ := two_reads p i hy e hfar ho V
  let Z := listInt SU2Group [e] expSpatial V
  have hz : 0 < Z := listInt_pos SU2Group [e] sp_ct.2 positive_exp V
  have hi (T : Fin 4 → SU2Group) (l : Fin 4) :
      Integrable (fun x ↦ expSpatial (Function.update V e x) *
        χ (word4 (Function.update T l x))) μH := by
    have ht := updating T l
    refine cInt μH ((sp_ct.2.comp (updating V e)).mul
      ((continuous_charPlaq SU2Group su2FundRep).comp ?_))
    exact ((((continuous_apply 0).comp ht).mul ((continuous_apply 1).comp ht)).mul
      ((continuous_apply 2).comp ht).inv).mul ((continuous_apply 3).comp ht).inv
  refine ⟨u,?_⟩
  change (∫ x, residual p i y (Function.update V e x) *
      expSpatial (Function.update V e x) ∂μH) / Z = _
  rw [div_eq_iff hz.ne',h]
  calc
    _ = ∫ x, a * (expSpatial (Function.update V e x) * χ (word4 (Function.update X j x))) -
        0.2 * (expSpatial (Function.update V e x) * χ (word4 (Function.update Y k x))) ∂μH := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [h]
      ring
    _ = _ := by
      rw [integral_sub ((hi X j).const_mul a) ((hi Y k).const_mul _),
        integral_const_mul,integral_const_mul,hu X j,hu Y k]
      unfold Z
      ring

private lemma abs_fourth (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) (V : Ω) :
    |condList SU2Group W₀ [e] (residual p i y) V| ≤
      0.408 * linkLev endpoint e V := by
  obtain ⟨u,hu⟩ := exact_fourth p i hy e hfar ho V
  have hl := linkLev_nonneg (show (0:ℝ) ≤ endpoint by norm_num [endpoint]) e V
  rw [hu,abs_mul,abs_of_nonneg hl,mul_comm]
  exact mul_le_mul_of_nonneg_right (sup_residual p i hy _) hl

private lemma hw (q : Aperanton.BondMoveDecimation4D.Plane4) : Continuous (W₀ q) :=
  continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) _ q

private lemma hp (q : Aperanton.BondMoveDecimation4D.Plane4) (x : SU2Group) : 0 < W₀ q x :=
  Real.exp_pos _

set_option maxHeartbeats 1500000 in
-- The fourth-link level is squared before integrating over the full spatial law.
private lemma exp_energy (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    let b := condList SU2Group W₀ [e] (residual p i y)
    (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤
      0.051705529 * ∫ U, expSpatial U ∂μ₃ := by
  let b := condList SU2Group W₀ [e] (residual p i y)
  have hb : Continuous b := continuous_condList SU2Group hw hp [e] (exp_ct p i hc hg)
  have ht : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have he : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num
  have hm := integral_linkLev_sq_le he ht e (π := 6353 / 10000) (by norm_num)
    (fun q ↦ integral_square_le_second he (fun _ ↦ by norm_num)
      (by norm_num [endpoint]) (by norm_num [endpoint]) q)
  have hl := continuous_linkLev he ht e
  change (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤ _
  calc
    _ ≤ 0.408 ^ 2 * ∫ U, linkLev endpoint e U ^ 2 * expSpatial U ∂μ₃ := by
      rw [← integral_const_mul]
      refine integral_mono (cInt _ ((hb.pow 2).mul sp_ct.2))
        (cInt _ (continuous_const.mul ((hl.pow 2).mul sp_ct.2))) fun V ↦ ?_
      rw [← mul_assoc (0.408^2 : ℝ),← mul_pow]
      have ht' : |b V| ≤ 0.408 * linkLev endpoint e V :=
        abs_fourth p i hy e hfar ho V
      have hs := pow_le_pow_left₀ (abs_nonneg _) ht' 2
      rw [sq_abs] at hs
      exact mul_le_mul_of_nonneg_right hs (positive_exp V).le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.408^2)).trans ?_
      change 0.408 ^ 2 * ((endpoint : ℝ) * (6353/10000) * ∫ U, expSpatial U ∂μ₃) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [endpoint])
        (integral_nonneg fun X ↦ (positive_exp X).le)

private lemma moves {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {c : ℝ} (hd : ∀ X, f X - g X ≤ c) (e : E) (V : Ω) :
    condList SU2Group endpointPlane [e] f V - condList SU2Group endpointPlane [e] g V ≤ c := by
  have hz := listInt_pos SU2Group [e] sp_ct.1 (fun X ↦ (compare_sp X).1) V
  change listInt SU2Group [e] (fun U ↦ f U * spatial U) V / listInt SU2Group [e] spatial V -
    listInt SU2Group [e] (fun U ↦ g U * spatial U) V / listInt SU2Group [e] spatial V ≤ c
  rw [← sub_div,div_le_iff₀ hz, sub_le_iff_le_add, ← listInt_const_mul]
  erw [← listInt_add SU2Group [e] ((continuous_const (y := c)).mul sp_ct.1) (hg.mul sp_ct.1)]
  exact listInt_mono SU2Group [e] (hf.mul sp_ct.1)
    (((continuous_const (y := c)).mul sp_ct.1).add (hg.mul sp_ct.1))
    (fun U ↦ by
      simp only [Pi.mul_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (hd U)) (compare_sp U).1.le) V

set_option maxHeartbeats 1500000 in
-- The two moves separately compare the denominators of the triple and the old link.
private lemma transfer (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E) (V : Ω) :
    let b := condList SU2Group W₀ [e] (residual p i y) V
    let d := condList SU2Group endpointPlane [e] (remainder p i y) V
    |b| ≤ 2 ∧ |d - b| ≤ 0.000002208 := by
  let b := condList SU2Group W₀ [e] (residual p i y) V
  let c := condList SU2Group endpointPlane [e] (residual p i y) V
  let d := condList SU2Group endpointPlane [e] (remainder p i y) V
  have hb := exp_ct p i hc hg
  have hr := ct_remainder p i hc hg
  have hs : |b| ≤ 0.408 := by
    refine abs_condList_le_of_subset hw hp (l := []) (by simp) (by simp : [e].Nodup)
      (by simp) hb (fun U ↦ ?_) V
    change |residual p i y U * expSpatial U / expSpatial U| ≤ _
    rw [mul_div_cancel_right₀ _ (positive_exp U).ne']
    exact sup_residual p i hy U
  have hc₁ : |c - b| ≤ 0.000000552 := polynomial_drift [e] V hb
    (fun U ↦ (sup_residual p i hy U).trans (by norm_num)) (hs.trans (by norm_num))
  have he (U) : |remainder p i y U - residual p i y U| ≤ 0.000000552 := by
    rw [remainder,residual,sub_sub_sub_cancel_right]
    exact (completion_transfer p i hy hg U).2
  have hc₂ : |d - c| ≤ 0.000000552 := by
    rw [abs_le]
    constructor
    · have h := moves hb hr (c := 0.000000552)
        (fun U ↦ (le_abs_self _).trans (by rw [abs_sub_comm]; exact he U)) e V
      change c - d ≤ _ at h
      linarith
    · exact moves hr hb (fun U ↦ (le_abs_self _).trans (he U)) e V
  exact ⟨hs.trans (by norm_num),(abs_sub_le d c b).trans
    ((add_le_add hc₂ hc₁).trans (by norm_num))⟩

def response (p : P) (i : Fin 4) (e : E) (y : Ω → SU2Group) :=
  condList SU2Group endpointPlane [e] (remainder p i y)

theorem fourth_energy (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    sliceVariance (response p i e y) ≤ 0.051715 := by
  have hb := continuous_condList SU2Group hw hp [e] (exp_ct p i hc hg)
  have hd := continuous_condList SU2Group plane_ct plane_pos [e] (ct_remainder p i hc hg)
  exact (transfer_bound (by norm_num : (0 : ℝ) ≤ 0.051705529) hb hd (transfer p i hy hc hg e)
    (exp_energy p i hy hc hg e hfar ho)).trans (by norm_num)

/-- A covariance with the full interacting outer mean. No independence of
the held function from the residual under that law is required. -/
theorem fourth_deviation (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y)
    {f : Ω → ℝ} (hf : Continuous f) (hh : held (someLinks p (othersOf i)) f)
    (he : held [e] f) :
    ((∫ X, source f X * completion p i y X ∂μ₃) -
      0.2 * (∫ X, source f X * shorter p i y X ∂μ₃)) ^ 2 ≤
      sliceVariance f * 0.051715 := by
  rw [covariance_difference p i hc hg hf hh,replace_mean [e] (ct_remainder p i hc hg) hf he]
  have hd := continuous_condList SU2Group plane_ct plane_pos [e] (ct_remainder p i hc hg)
  refine (signed_spatial_cauchy hf hd).trans
    (mul_le_mul_of_nonneg_left (fourth_energy p i hy hc hg e hfar ho) ?_)
  rw [← fluctuation_cost hf]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

open Aperanton.WilsonHaarContraction4D.OffWalk (kernelPart square_all)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_sum_left cenForm_const_mul_left)
open private physical_ct physical_col assignmentWeight_nn cell_price fluctuation fluctuation_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private centered_cs rr rr_ct mass_identity off_links replace_on_held from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

private def add_back (b d : Ω → ℝ) (X : Ω) := b X + 0.2 * d X

set_option maxHeartbeats 1600000 in
-- The cross term belongs to the same probability as both variances.
private lemma add_back_price {b d : Ω → ℝ} (hb : Continuous b) (hd : Continuous d) :
    sliceVariance (add_back b d) ≤ 1.16 * sliceVariance b + 0.29 * sliceVariance d := by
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
  erw [← integral_add ((cInt μ₃ (h₁.mul h₁)).const_mul (1.16:ℝ))
    ((cInt μ₃ (h₂.mul h₂)).const_mul (0.29:ℝ))]
  refine integral_mono (cInt _ (h₃.mul h₃)) (cInt _
    ((continuous_const.mul (h₁.mul h₁)).add (continuous_const.mul (h₂.mul h₂)))) fun X ↦ ?_
  simp only [Pi.mul_apply,he]
  linarith only [sq_nonneg (0.4 * fluctuation b X - 0.5 * fluctuation d X)]

private lemma fix_links (l : List E) (n : Pattern) (h : ∀ e ∈ l, (n e : ℕ) = 0) (Z : Ω) :
    held l (physicalBlock n Z) := by
  intro e he V x
  apply off_links l n h Z
  exact fun a ha ↦ Function.update_of_ne (show a ≠ e from fun h ↦ ha (h.symm ▸ he)) _ _

private lemma integral_add_back {b d f : Ω → ℝ} (hb : Continuous b) (hd : Continuous d)
    (hf : Continuous f) :
    (∫ X, source f X * add_back b d X ∂μ₃) = (∫ X, source f X * b X ∂μ₃) +
      0.2 * ∫ X, source f X * d X ∂μ₃ := by
  have hs : Continuous (source f) :=
    (show Continuous density from sp_ct.1.div_const _).mul (hf.sub continuous_const)
  rw [← integral_const_mul]
  erw [← integral_add (cInt μ₃ (hs.mul hb)) ((cInt μ₃ (hs.mul hd)).const_mul (0.2:ℝ))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
      simp only [add_back,Pi.mul_apply]
      ring)

set_option maxHeartbeats 2000000 in
-- The row price requires a projected rank-one identity on the first assignment only.
/-- All assignments on the partner side may have repeated labels.
The rank-one kernel, the reduction to a square, and the private links
must hold on the given geometry. The factor of two prices both orders. -/
theorem aggregate (p q : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y)
    (hs : shorter p i y = sqChar q) (m : Pattern)
    (hm : ∀ X Y, physicalBlock m X Y = completion p i y X * completion p i y Y)
    (S : Finset Pattern)
    (hl : ∀ n ∈ S, ∀ a ∈ someLinks p (othersOf i), (n a : ℕ) = 0)
    (he : ∀ n ∈ S, (n e : ℕ) = 0)
    (hq : ∀ n ∈ S, ∀ a ∈ someLinks q [0, 1, 2, 3], (n a : ℕ) = 0) :
    (∑ n ∈ S, (actualCell n m + actualCell m n)) ≤
      2 * assignmentWeight m * Real.sqrt (pairAmount S S) * 0.0695797 := by
  let b := response p i e y
  let d := condList SU2Group endpointPlane (someLinks q [0, 1, 2, 3]) (sqChar q)
  let g := add_back b d
  have hb : Continuous b :=
    continuous_condList SU2Group plane_ct plane_pos [e] (ct_remainder p i hc hg)
  have hd : Continuous d := continuous_condList SU2Group plane_ct plane_pos _ (continuous_sqChar q)
  have ht : Continuous g := hb.add (continuous_const.mul hd)
  have hv : sliceVariance g ≤ 0.0695797 :=
    (add_back_price hb hd).trans (by
      linarith only [fourth_energy p i hy hc hg e hfar ho,square_all q])
  have sub (n) (hn : n ∈ S) (Z : Ω) :
      (∫ X, source (physicalBlock n Z) X * g X ∂μ₃) =
      ∫ X, source (physicalBlock n Z) X * completion p i y X ∂μ₃ := by
    have h₁ := covariance_difference p i hc hg (physical_col n Z)
      (fix_links _ n (hl n hn) Z)
    have h₂ : ∀ a ∈ [e], (n a : ℕ) = 0 := by simpa using he n hn
    rw [hs,replace_on_held _ (continuous_sqChar q) (physical_col n Z)
      (off_links _ n (hq n hn) Z),replace_mean _ (ct_remainder p i hc hg) (physical_col n Z)
      (fix_links _ n h₂ Z)] at h₁
    unfold g
    rw [integral_add_back hb hd (physical_col n Z)]
    exact (sub_eq_iff_eq_add.mp h₁).symm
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

open Aperanton.ThreeAndTwoLinksOfASquare4D (mem_othersOf)
open Aperanton.SixLinksRoundTwoSquares4D
  (sixWalk walkVal_sixWalk nodup_someLinks sideWalk walkVal_sideWalk sideMember_congr)
open Aperanton.LevelOfTheThreeSidesOfASquare4D
  (sideMember continuous_sideMember chi_hol_update)
open Aperanton.SomeLinksOfASquare4D (tupOf mem_someLinks)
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
open private oneSpin scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

private def transport (q : P) (j : Fin 4) (U : Ω) :=
  (sideMember (tupOf q U) j)⁻¹

private lemma transport_read (q : P) {j l : Fin 4} (hl : l ≠ j) :
    readsOnce (plaqLinks3D q l) (transport q j) := by
  have hnd : ((sideWalk q j).map Prod.fst).Nodup := by
    rw [map_fst_sideWalk]
    exact nodup_someLinks (fun _ ↦ by norm_num) q (sideOrder_props j).1
  have he : plaqLinks3D q l ∈ (sideWalk q j).map Prod.fst := by
    rw [map_fst_sideWalk]
    exact mem_someLinks.mpr ⟨l,mem_sideOrder j l hl,rfl⟩
  obtain ⟨b,A,B,h⟩ := exists_walkVal_update (G := SU2Group) _ hnd he
  intro V
  refine ⟨(walkVal B V)⁻¹,(walkVal A V)⁻¹,!b,fun x ↦ ?_⟩
  rw [transport,← walkVal_sideWalk,h]
  cases b <;> simp [dirVal,mul_assoc]

private lemma even4 : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num
private lemma far_other {p : P} {i : Fin 4} {e : E}
    (hf : FarFromSome p (sideOrder i) e) : FarFromSome p (othersOf i) e :=
  ⟨hf.1,fun j hj ↦ hf.2 j (mem_sideOrder i j ((mem_othersOf j i).mp hj))⟩

set_option maxHeartbeats 2200000 in
-- This is the actual binary assignment of the torus walk, without a multiplicity factor.
private lemma six (p q : P) (i j l : Fin 4)
    (hcommon : plaqLinks3D p i = plaqLinks3D q j)
    (hdis : ∀ j' : Fin 4, j' ≠ j → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D q j')
    (hs : ((sixWalk p i q j).map stepSrc).Nodup)
    (hfar : FarFromSome p (sideOrder i) (plaqLinks3D q l)) (hl : l ≠ j)
    (S : Finset Pattern) (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D p k) : ℕ) = 0)
    (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D q k) : ℕ) = 0) :
    let m := walkChoice 11 (sixWalk p i q j)
    (∑ n ∈ S, (actualCell n m + actualCell m n)) ≤
      2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.0695797 := by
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
  have hc : Continuous y := (continuous_sideMember q j).inv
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
  have h := aggregate p q i hh hc hg (plaqLinks3D q l) (far_other hfar)
    (transport_read q hl) hshort m hm S
    (fun n hn a ha ↦ by
      obtain ⟨k,_,rfl⟩ := mem_someLinks.mp ha
      exact h₁ n hn k)
    (fun n hn ↦ h₂ n hn l)
    (fun n hn a ha ↦ by
      obtain ⟨k,_,rfl⟩ := mem_someLinks.mp ha
      exact h₂ n hn k)
  rw [hwgt] at h
  exact h

open Aperanton.PairsOfOnePlane4D (plc plc' fwd rectChoice common_link far_sides nodup_sites)

/-- All periodic 1-by-2 rectangles, through the source assignment. -/
theorem rectangle (x : P × Bool) (S : Finset Pattern)
    (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D x.1 k) : ℕ) = 0)
    (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (fwd x.1 x.2) k) : ℕ) = 0) :
    (∑ n ∈ S, (actualCell n (rectChoice 11 x) + actualCell (rectChoice 11 x) n)) ≤
      2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.0695797 :=
  six _ _ _ _ _ (common_link x.1 x.2)
    (fun j hj ↦ (far_sides x.1 x.2 j hj).1) (nodup_sites x.1 x.2)
    (far_sides x.1 x.2 _ (across_ne (plc' x.2))) (across_ne _) S h₁ h₂

/-- All perpendicular two-plaquette walks, including those across the seam. -/
theorem corner (x : Corner) (S : Finset Pattern)
    (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (cornerP x) k) : ℕ) = 0)
    (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (cornerS x) k) : ℕ) = 0) :
    (∑ n ∈ S, (actualCell n (cornerChoice 11 x) + actualCell (cornerChoice 11 x) n)) ≤
      2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.0695797 :=
  six _ _ _ _ _ (corner_common x) (corner_disjoint x) (corner_sites x)
    (corner_far x) (across_ne _) S h₁ h₂

end
end Aperanton.WilsonHaarContraction4D.SeparatedDifference
