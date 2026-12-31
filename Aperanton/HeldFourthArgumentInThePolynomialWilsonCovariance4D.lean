import Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
import Aperanton.MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D
import Aperanton.MeanOverSeparatedRunsOfAWalkOfTheSliceIsAProductOfLevelsTimesAMember4D
import Aperanton.MeanOverSixLinksOfTheWalkRoundTwoSquaresOfSU2WithFarSidesAtTheSecondWindow4D
import Aperanton.SliceRulesOfTheWalksAndOfTheSquaresOfSU2OnTheWindowOfTheSecondRung4D

/-!
# Testing the three refreshed sides against an exterior transport

The fourth argument is substituted in the observable. The held field
in the weight and in the two conditional normalizers stays unchanged.
The covariance uses the original spatial probability, with one density.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory

namespace Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open private cInt sp_ct expSpatial compare_sp fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ

open Aperanton.SquareOfTheSlice4D (listInt listInt_const_mul listInt_add listInt_mono
  listInt_pos condList continuous_condList integral_condList)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.RunsOfAWalk4D (condList_congr_on)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (su2_three_links_mean_eq_level_mul_member)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
open Aperanton.LayerBlockSplit4D (wilsonP)
open private plane_ct plane_pos density_nn from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

local notation "χ₁" => charPlaq SU2Group su2FundRep

private lemma weighted_shift (l : List E) (V : Ω) {g : Ω → ℝ} (hg : Continuous g)
    (hb : ∀ X, |g X| ≤ 2) :
    listInt SU2Group l (fun X ↦ g X * spatial X) V ≤
      listInt SU2Group l (fun X ↦ g X * expSpatial X) V +
        0.0000004 * listInt SU2Group l spatial V := by
  have hf : Continuous (fun X ↦ g X * expSpatial X) := hg.mul sp_ct.2
  have hj : Continuous (fun X ↦ 0.0000004 * spatial X) := continuous_const.mul sp_ct.1
  rw [← listInt_const_mul, ← listInt_add SU2Group l hf hj]
  refine listInt_mono SU2Group l (F := fun X ↦ g X * spatial X)
    (F' := fun X ↦ g X * expSpatial X + 0.0000004 * spatial X)
    (hg.mul sp_ct.1) (hf.add hj) (fun X ↦ ?_) V
  obtain ⟨hp,ha,hc⟩ := compare_sp X
  have hd : |spatial X - expSpatial X| ≤ 0.0000002 * spatial X := by
    rw [abs_le]
    constructor <;> linarith only [hp,ha,hc]
  have hh := mul_le_mul (hb X) hd (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hh
  linarith only [(le_abs_self _).trans hh]

private lemma ratio_drift {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : p ≤ 1.0000002 * q) (hb : q ≤ 1.0000002 * p)
    (hxy : |x - y| ≤ 0.0000004 * p) (hy : |y / q| ≤ 0.76) :
    |x / p - y / q| ≤ 0.000000552 := by
  have hs : |q - p| ≤ 0.0000002 * p := by
    rw [abs_le]
    constructor <;> linarith
  have hd := mul_le_mul hy hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hd
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [show p * |x / p - y / q| = |p * (x / p - y / q)| by rw [abs_mul,abs_of_pos hp]]
  rw [show p * (x / p - y / q) = x - y + y / q * (q - p) by field_simp; ring]
  refine (abs_add_le _ _).trans ((add_le_add hxy hd).trans ?_)
  linarith

private lemma polynomial_drift (l : List E) (V : Ω) {g : Ω → ℝ} (hg : Continuous g)
    (hb : ∀ X, |g X| ≤ 2)
    (he : |condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) l g V| ≤ 0.76) :
    |condList SU2Group endpointPlane l g V -
      condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) l g V| ≤ 0.000000552 := by
  have hp := listInt_pos SU2Group l sp_ct.1 (fun X ↦ (compare_sp X).1) V
  have hepos := listInt_pos SU2Group l sp_ct.2
    (fun X ↦ pos_of_mul_pos_right ((compare_sp X).1.trans_le (compare_sp X).2.1)
      (by norm_num)) V
  have hm : listInt SU2Group l expSpatial V ≤ 1.0000002 * listInt SU2Group l spatial V := by
    rw [← listInt_const_mul]
    exact listInt_mono SU2Group l sp_ct.2 (continuous_const.mul sp_ct.1)
      (fun X ↦ (compare_sp X).2.2) V
  have hm' : listInt SU2Group l spatial V ≤ 1.0000002 * listInt SU2Group l expSpatial V := by
    rw [← listInt_const_mul]
    exact listInt_mono SU2Group l sp_ct.1 (continuous_const.mul sp_ct.2)
      (fun X ↦ (compare_sp X).2.1) V
  refine ratio_drift (p := listInt SU2Group l spatial V) (q := listInt SU2Group l expSpatial V)
    (x := listInt SU2Group l (fun X ↦ g X * spatial X) V)
    (y := listInt SU2Group l (fun X ↦ g X * expSpatial X) V) hp hepos hm' hm ?_ he
  have hl := weighted_shift l V (g := fun X ↦ (-1:ℝ) * g X) (continuous_const.mul hg)
    (fun X ↦ by simpa only [abs_mul,abs_neg,abs_one,one_mul] using hb X)
  simp only [mul_assoc,listInt_const_mul] at hl
  rw [abs_le]
  constructor
  · linarith only [hl]
  · linarith only [weighted_shift l V hg hb]

/-- The tested completion may depend on the entire exterior, but is frozen
during the integration of the three new bonds. -/
def completion (p : P) (i : Fin 4) (y : Ω → SU2Group) (U : Ω) :=
  sqChar p (Function.update U (plaqLinks3D p i) (y U))

def heldAt (l : List E) {α : Type*} (f : Ω → α) : Prop :=
  ∀ U V, (∀ e, e ∉ l → U e = V e) → f U = f V

set_option maxHeartbeats 1200000 in
-- One pair of coefficients for all choices of the observable, at fixed V.
/-- Only the fourth argument of the read changes. Both the conditional
weight and its normalizer continue to use the original exterior. -/
theorem fixed_exterior_completion (p : P) (i : Fin 4) (V : Ω) :
    ∃ (c : ℝ) (u : SU2Group), 0 ≤ c ∧ c ≤ 38 / 100 ∧
      ∀ y : Ω → SU2Group, heldAt (someLinks p (othersOf i)) y →
        condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) (someLinks p (othersOf i))
          (completion p i y) V = c * χ₁ (u * y V) := by
  have hb : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  obtain ⟨c,u,hc0,hc1,h⟩ := su2_three_links_mean_eq_level_mul_member
    (M := Λ) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hb hu p V
    (othersOf_spec i).1 (othersOf_spec i).2 (i0 := i) (fun he ↦ (mem_othersOf i i).mp he rfl)
  refine ⟨c,u,hc0,hc1,fun y hy ↦ ?_⟩
  refine Eq.trans ?_ (h (y V))
  refine condList_congr_on (wilsonP χ₁ (endpoint : ℝ)) (someLinks p (othersOf i)) V fun U hU ↦ ?_
  simp only [completion,sqChar,hy U V hU]

set_option maxHeartbeats 1500000 in
-- Use the level times a member theorem with the actual fourth edge omitted.
/-- Uniform displacement including both conditional partition functions. -/
theorem completion_transfer (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous (completion p i y)) (V : Ω) :
    let l := someLinks p (othersOf i)
    let g := completion p i y
    |condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) l g V| ≤ 0.76 ∧
    |condList SU2Group endpointPlane l g V -
      condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) l g V| ≤ 0.000000552 := by
  have ht (g : SU2Group) : |χ₁ g| ≤ 2 := by
    simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
  have h' : |condList SU2Group (wilsonP χ₁ (endpoint : ℝ)) (someLinks p (othersOf i))
      (completion p i y) V| ≤ 0.76 := by
    obtain ⟨c,u,hc0,hc1,h⟩ := fixed_exterior_completion p i V
    rw [h y hy,abs_mul,abs_of_nonneg hc0]
    exact (mul_le_mul hc1 (ht _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨h',polynomial_drift _ V hc (fun _ ↦ ht _) h'⟩

theorem completion_bound (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous (completion p i y)) (V : Ω) :
    |condList SU2Group endpointPlane (someLinks p (othersOf i)) (completion p i y) V| ≤
      0.760000552 := by
  obtain ⟨he,hp⟩ := completion_transfer p i hy hc V
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,(abs_le.mp hp).1],
    by linarith only [(abs_le.mp he).2,(abs_le.mp hp).2]⟩

set_option maxHeartbeats 1700000 in
-- Keep the exterior covariance of the conditional means. The centering
-- below always uses the original normalized Wilson measure.
theorem held_covariance (l : List E) {g f : Ω → ℝ} (hc : Continuous g) (hf : Continuous f)
    (hh : heldAt l f) :
    (∫ X, source f X * g X ∂μ₃)^2 ≤
      sliceVariance (condList SU2Group endpointPlane l g) * sliceVariance f := by
  let b := condList SU2Group endpointPlane l g
  have hbc : Continuous b := continuous_condList SU2Group plane_ct plane_pos l hc
  have hu : ∀ e ∈ l, ∀ (V : Ω) (x : SU2Group), f (Function.update V e x) = f V := by
    intro e he V x
    apply hh
    exact fun a ha ↦ Function.update_of_ne (show a ≠ e from fun h ↦ ha (h.symm ▸ he)) _ _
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
  rw [eq]
  exact (signed_spatial_cauchy hf hbc).trans_eq (mul_comm _ _)

theorem completion_covariance (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous (completion p i y)) {f : Ω → ℝ} (hf : Continuous f)
    (hh : heldAt (someLinks p (othersOf i)) f) :
    (∫ X, source f X * completion p i y X ∂μ₃)^2 ≤
      0.57760084 * sliceVariance f := by
  let l := someLinks p (othersOf i)
  let g := completion p i y
  let b := condList SU2Group endpointPlane l g
  have hbc : Continuous b := continuous_condList SU2Group plane_ct plane_pos l hc
  have hv : 0 ≤ sliceVariance f := by
    rw [← fluctuation_cost hf]
    exact integral_nonneg fun X ↦ mul_self_nonneg _
  have hvar : sliceVariance b ≤ 0.57760084 := by
    have hd : Continuous density := sp_ct.1.div_const _
    unfold sliceVariance
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    calc
      _ ≤ ∫ X, density X * 0.57760084 ∂μ₃ := by
        refine integral_mono (cInt μ₃ (hd.mul (hbc.pow 2))) ((cInt μ₃ hd).mul_const _)
          fun X ↦ mul_le_mul_of_nonneg_left ?_ (density_nn X)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (completion_bound p i hy hc X) 2).trans
          (by norm_num)
      _ = _ := by rw [integral_mul_const,common_probability.2,one_mul]
  exact (held_covariance l hc hf hh).trans (mul_le_mul_of_nonneg_right hvar hv)

/-! ### Retaining the second moment on a fourth, separated link -/

open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starW starSet mem_starSet
  restW spatW_update_eq)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_add_two spinChar_one spinChar_zero
  spinLevel)
open Aperanton.SpinCharactersOfASquare4D (su2_exists_tilt_of_squares)
open Aperanton.BallotMomentsOfSU2 (abs_spinChar_le spinLevel_zero)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open Aperanton.SomeLinksOfASquare4D (word4 word4_update1 word4_update2 word4_tilted)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.SquareOfTheSlice4D (integral_listInt continuous_listInt)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal)
local notation "W₀" => wilsonP χ₁ (endpoint : ℝ)
local notation "μH" => probHaar SU2Group

open Aperanton.SixLinksRoundTwoSquares4D (listInt_append hol_update_of_not_link)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart nearRatio
  nearRatio_update_of_apart listInt_spatW_eq_ratio)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.SquareOfTheSlice4D (mem_outerSet)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)

private lemma separated {p : P} {i : Fin 4} {e : E}
    (h : FarFromSome p (othersOf i) e) : Apart (someLinks p (othersOf i)) [e] := by
  constructor
  · intro a ha he
    obtain ⟨j,_,hj⟩ := mem_someLinks.mp ha
    exact h.1 j (hj.trans (List.mem_singleton.mp he))
  · intro q k k' hk hk'
    obtain ⟨j,hj,he⟩ := mem_someLinks.mp hk
    have he' := List.mem_singleton.mp hk'
    by_cases hq : q = p
    · subst q
      exact h.1 k' he'
    have hm := mem_outerSet.mpr ⟨hq,mem_starSet.mpr ⟨k,he.symm⟩⟩
    exact h.2 j hj q hm k' he'

/-- Absolute conditional masses share one exterior factor. This is why
the left hand side contains one copy of the original field weight. -/
theorem joint_normalizer {p : P} {i : Fin 4} {e : E}
    (h : FarFromSome p (othersOf i) e)
    {w : Plane4 → SU2Group → ℝ} (hp : ∀ q x, 0 < w q x) (V : Ω) :
    let l := someLinks p (othersOf i)
    let ρ : Ω → ℝ := spatW SU2Group w
    listInt SU2Group ([e] ++ l) ρ V * ρ V =
      listInt SU2Group [e] ρ V * listInt SU2Group l ρ V := by
  let l := someLinks p (othersOf i)
  let ρ : Ω → ℝ := spatW SU2Group w
  have hr (x : SU2Group) : listInt SU2Group l ρ (Function.update V e x) =
      nearRatio w l V * ρ (Function.update V e x) := by
    change listInt SU2Group l (fun U : Ω ↦ spatW SU2Group w U) (Function.update V e x) = _
    rw [listInt_spatW_eq_ratio hp,nearRatio_update_of_apart w (separated h)
      (List.mem_singleton.mpr rfl)]
  have hu : listInt SU2Group ([e] ++ l) ρ V =
      nearRatio w l V * listInt SU2Group [e] ρ V := by
    rw [listInt_append]
    change (∫ x, listInt SU2Group l ρ (Function.update V e x) ∂μH) = _
    simp only [hr]
    change (∫ x, nearRatio w l V * ρ (Function.update V e x) ∂μH) =
      nearRatio w l V * ∫ x, ρ (Function.update V e x) ∂μH
    rw [integral_const_mul]
  change listInt SU2Group ([e] ++ l) ρ V * ρ V =
    listInt SU2Group [e] ρ V * listInt SU2Group l ρ V
  have hl : listInt SU2Group l ρ V = nearRatio w l V * ρ V :=
    listInt_spatW_eq_ratio hp l V
  rw [hu,hl]
  ring

/-- Fixing the test transport before changing the old link leaves the
entire normalized expectation invariant, even for the polynomial law. -/
theorem fixed_test {p : P} {i : Fin 4} {e : E}
    (h : FarFromSome p (othersOf i) e)
    {w : Plane4 → SU2Group → ℝ} (hp : ∀ q x, 0 < w q x) (V : Ω) (x g : SU2Group) :
    let l := someLinks p (othersOf i)
    let F := completion p i (fun _ ↦ g)
    condList SU2Group w l F (Function.update V e x) =
      condList SU2Group w l F V := by
  refine condList_update_of_apart hp (separated h) (completion p i (fun _ ↦ g))
    (List.mem_singleton.mpr rfl) ?_ V x
  intro U z
  unfold completion sqChar
  rw [Function.update_comm (h.1 i).symm,hol_update_of_not_link p h.1]

private lemma one_read (e : E) (V : Ω) (X : Fin 4 → SU2Group) (i : Fin 4) :
    ∃ (t : ℝ) (u : SU2Group), 0 ≤ t ∧ t ≤ 1.95568 ∧ ∀ k : ℕ,
      (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
        listInt SU2Group [e] expSpatial V *
          (spinLevel k t * spinChar k (word4 (Function.update X i u))) := by
  obtain ⟨r,u,hr,hr',ht⟩ := su2_exists_tilt_of_squares (M := Λ) (fun _ ↦ by norm_num)
    (endpoint : ℝ) e (starSet e) (fun q hq ↦ mem_starSet.mp hq) V
  have hr4 : r ≤ 4 := hr'.trans (by exact_mod_cast card_starSet_le e)
  let t := (endpoint : ℝ) * r
  have hw (x : SU2Group) : expSpatial (Function.update V e x) =
      restW W₀ {e} V * Real.exp (t * χ₁ (x * u)) := by
    unfold expSpatial
    rw [spatW_update_eq SU2Group (fun _ ↦ by norm_num),starW,ht x]
  have hm (k : ℕ) : (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
      restW W₀ {e} V * (spinLevel k t * tiltZ χ₁ t *
        spinChar k (word4 (Function.update X i u⁻¹))) := by
    simp only [hw,mul_assoc]
    rw [integral_const_mul,word4_tilted]
    ring
  have h0 := hm 0
  simp only [spinChar_zero,spinLevel_zero,mul_one,one_mul] at h0
  change listInt SU2Group [e] expSpatial V = _ at h0
  refine ⟨t,u⁻¹,mul_nonneg (by norm_num [endpoint]) hr,?_,?_⟩
  · unfold t
    exact (mul_le_mul_of_nonneg_left hr4 (by norm_num [endpoint] :
      (0:ℝ) ≤ endpoint)).trans (by norm_num [endpoint])
  intro k
  rw [hm,h0]
  ring

private lemma positive_exp (X : Ω) : 0 < expSpatial X :=
  pos_of_mul_pos_right ((compare_sp X).1.trans_le (compare_sp X).2.1) (by norm_num)

set_option maxHeartbeats 1200000 in
-- One residual read of either orientation, with the literal four-face tilt.
private lemma local_square (e : E) (V : Ω) {b : Ω → ℝ} (hb : Continuous b)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.38) (X : Fin 4 → SU2Group) (i : Fin 4)
    (h : ∀ x, b (Function.update V e x) = a * χ₁ (word4 (Function.update X i x))) :
    listInt SU2Group [e] (fun U ↦ b U ^ 2 * expSpatial U) V ≤
      0.2893054 * listInt SU2Group [e] expSpatial V := by
  obtain ⟨t,u,ht,hu',he⟩ := one_read e V X i
  let S := word4 (Function.update X i u)
  let k := spinLevel 2 t * spinChar 2 S
  have hk : k ≤ 0.3345 * 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((level_four_second_le ht (hu'.trans (by norm_num))).2.trans (by norm_num))
      ((abs_spinChar_le 2 S).trans (by norm_num)) (abs_nonneg _) (by norm_num)
  let Z := listInt SU2Group [e] expSpatial V
  have hz : 0 < Z := listInt_pos SU2Group [e] sp_ct.2 positive_exp V
  let L (U : Ω) := b U ^ 2 * expSpatial U
  have hsq (g : SU2Group) : spinChar 2 g = χ₁ g ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 g
  have hid : listInt SU2Group [e] L V + -(a^2) * Z = a^2 * (Z * k) := by
    unfold Z k S
    have hL : Continuous L := (hb.pow 2).mul sp_ct.2
    have hE : Continuous (fun X ↦ -(a^2) * expSpatial X) := continuous_const.mul sp_ct.2
    rw [← listInt_const_mul,← listInt_add SU2Group [e] hL hE,← he 2,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change L (Function.update V e x) + -(a^2) * expSpatial (Function.update V e x) = _
      simp only [L,h,hsq]
      ring
  have hupp : a^2 * k + a^2 ≤ 0.2893054 := by
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg a),pow_le_pow_left₀ ha hu 2]
  change listInt SU2Group [e] L V ≤ 0.2893054 * Z
  linarith only [hid,mul_le_mul_of_nonneg_right hupp hz.le]


/-- The two flanking transports are fixed for all updates to e. -/
def readsOnce (e : E) (y : Ω → SU2Group) : Prop :=
  ∀ V : Ω, ∃ (A B : SU2Group) (rev : Bool),
    ∀ x, y (Function.update V e x) = A * dirVal rev x * B

private lemma unroll (A B : SU2Group) (rev : Bool) :
    ∃ (X : Fin 4 → SU2Group) (i : Fin 4), ∀ x : SU2Group,
      A * dirVal rev x * B = word4 (Function.update X i x) := by
  cases rev
  · refine ⟨![A,1,B⁻¹,1],1,fun x ↦ ?_⟩
    simp [word4_update1,dirVal]
  · refine ⟨![A,1,1,B⁻¹],2,fun x ↦ ?_⟩
    simp [word4_update2,dirVal]

set_option maxHeartbeats 1700000 in
-- Apply the pairing identity at fixed V for every update of the far link.
private lemma measured_middle (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y)
    (hc : Continuous (completion p i y)) :
    let b := condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i y)
    (∫ V, b V ^ 2 * expSpatial V ∂μ₃) ≤ 0.2893054 * (∫ V, expSpatial V ∂μ₃) := by
  let l := someLinks p (othersOf i)
  let b := condList SU2Group W₀ l (completion p i y)
  have hb : Continuous b := continuous_condList SU2Group
    (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
    (fun _ _ ↦ Real.exp_pos _) l hc
  have hL : Continuous (fun V ↦ b V ^ 2 * expSpatial V) := (hb.pow 2).mul sp_ct.2
  change (∫ V, b V ^ 2 * expSpatial V ∂μ₃) ≤ _
  rw [← integral_listInt SU2Group [e] hL,← integral_listInt SU2Group [e] sp_ct.2,
    ← integral_const_mul]
  refine integral_mono (cInt _ (continuous_listInt SU2Group [e] hL))
    ((cInt _ (continuous_listInt SU2Group [e] sp_ct.2)).const_mul _) fun V ↦ ?_
  obtain ⟨a,u,ha,hu,h⟩ := fixed_exterior_completion p i V
  obtain ⟨A,B,d,hA⟩ := ho V
  obtain ⟨X,j,hX⟩ := unroll (u * A) B d
  apply local_square e V hb ha (hu.trans (by norm_num)) X j
  intro x
  let g := y (Function.update V e x)
  have h' := h (fun _ ↦ g) (fun _ _ _ ↦ rfl)
  have hu' : b (Function.update V e x) =
      condList SU2Group W₀ l (completion p i (fun _ ↦ g)) (Function.update V e x) := by
    refine condList_congr_on W₀ l _ fun U hU ↦ ?_
    simp only [completion,hy U _ hU,g]
  have hv : condList SU2Group W₀ l (completion p i (fun _ ↦ g)) (Function.update V e x) =
      condList SU2Group W₀ l (completion p i (fun _ ↦ g)) V :=
    fixed_test hfar (w := W₀) (fun _ _ ↦ Real.exp_pos _) V x g
  rw [hu',hv,h',← hX]
  simp only [g,hA,mul_assoc]


private lemma moved_square {b d : ℝ} (hb : |b| ≤ 0.76)
    (hd : |d - b| ≤ 0.000000552) :
    d ^ 2 ≤ b ^ 2 + 0.00000084 := by
  have hsum : |d+b| ≤ 1.520000552 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    obtain ⟨hx,hy⟩ := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith
  have hh := mul_le_mul hd hsum (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hh
  linarith only [(le_abs_self _).trans hh]

set_option maxHeartbeats 1500000 in
-- Normalize only after integrating the moved square over the full slice.
private lemma moved_energy {b d : Ω → ℝ} (hb : Continuous b) (hd : Continuous d)
    (h : ∀ V, |b V| ≤ 0.76 ∧ |d V - b V| ≤ 0.000000552)
    (he : (∫ V, b V ^ 2 * expSpatial V ∂μ₃) ≤
      0.2893054 * (∫ V, expSpatial V ∂μ₃)) :
    sliceVariance d ≤ 0.2893065 := by
  have hs : (∫ X, expSpatial X ∂μ₃) ≤ 1.0000002 * (∫ X, spatial X ∂μ₃) := by
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) ((cInt _ sp_ct.1).const_mul _) fun X ↦ (compare_sp X).2.2
  have hl : (∫ V, d V ^ 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, b V ^ 2 * expSpatial V ∂μ₃) +
        0.00000084 * (∫ V, spatial V ∂μ₃) := by
    have hL : Continuous (fun V ↦ b V ^ 2 * expSpatial V) := (hb.pow 2).mul sp_ct.2
    have hi := (cInt μ₃ hL).const_mul (1.0000002:ℝ)
    have hj := (cInt μ₃ sp_ct.1).const_mul (0.00000084:ℝ)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
    refine integral_mono (cInt _ (show Continuous (fun V ↦ d V ^ 2 * spatial V)
      from (hd.pow 2).mul sp_ct.1)) (hi.add hj) fun V ↦ ?_
    have hh := mul_le_mul_of_nonneg_right (moved_square (h V).1 (h V).2) (compare_sp V).1.le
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
  linarith only [hl,he,hs,common_probability.1]

/-- After the three new bonds, use one separated link on the old path.
Its orientation may be reversed. All expectations still use the original
spatial polynomial, including both occurrences of the centered mean. -/
theorem middle_covariance (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous (completion p i y)) {f : Ω → ℝ} (hf : Continuous f)
    (hh : heldAt (someLinks p (othersOf i)) f)
    (e : E) (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    (∫ X, source f X * completion p i y X ∂μ₃)^2 ≤
      0.2893065 * sliceVariance f := by
  have hb := continuous_condList SU2Group
    (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
    (fun _ _ ↦ Real.exp_pos _) (someLinks p (othersOf i)) hc
  have hd := continuous_condList SU2Group plane_ct plane_pos (someLinks p (othersOf i)) hc
  have hv : 0 ≤ sliceVariance f := by
    rw [← fluctuation_cost hf]
    exact integral_nonneg fun X ↦ mul_self_nonneg _
  have h := moved_energy hb hd (completion_transfer p i hy hc)
    (measured_middle p i hy e hfar ho hc)
  exact (held_covariance _ hc hf hh).trans (mul_le_mul_of_nonneg_right h hv)

end
end Aperanton.WilsonHaarContraction4D.EndpointCycles
