import Aperanton.ThreeNewEdgesAndOneSeparatedReturnOnWilsonDetours4D
import Aperanton.AllRepeatedSpinsOnTheFourBondRowsOfTheWilsonCovariance4D
import Aperanton.LevelOfTheSpinOneHalfOfSU2IsAtMostHalfTheTiltAndTheWalksThroughFreeLinks4D

/-!
# The complete rows off the positive bonds of each Wilson four-walk

Each projected feature supported off a walk reads only the held field.
Replace the walk by its conditional mean before summing the squares.
Cauchy on the resulting centered kernels charges the square of the
higher pattern family only once. Its trace retains both mean integrals.
-/

set_option autoImplicit false
open scoped Finset
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OffWalk
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks)
open Aperanton.WilsonHaarContraction4D.EndpointCycles (heldAt)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open private oneSpin sp_ct physical_ct physical_col assignmentWeight_nn feature_price
  centered_projection fluctuation_cost fluctuation_pair compare_sp cInt plane_ct plane_pos
  density_nn expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private polynomial_drift from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "E" => Link3D Λ
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W" => wilsonP χ (endpoint : ℝ)

open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_sum_left cenForm_const_mul_left cenForm_comm
    cenForm_add_const_mul_self cenForm_self_nonneg cenForm_self_le dblInt
    wint rowMean wint_sq_le continuous_rowMean)
open private sq_le_mul_of_forall_nonneg from
  Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open private cell_price from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- The weights are in the kernels, before forming the inner product. -/
def kernelPart (S : Finset Pattern) (X Y : Ω) : ℝ :=
  ∑ m ∈ S, assignmentWeight m * physicalBlock m X Y

private lemma part_ct (S : Finset Pattern) :
    Continuous (fun p : Ω × Ω ↦ kernelPart S p.1 p.2) :=
  continuous_finsetSum _ fun m _ ↦ continuous_const.mul (physical_ct m)

private lemma part_symm (S : Finset Pattern) (X Y : Ω) :
    kernelPart S X Y = kernelPart S Y X :=
  Finset.sum_congr rfl fun m _ ↦ congrArg (fun y ↦ assignmentWeight m * y)
    (physical_symmetric m X Y)

set_option maxHeartbeats 1800000 in
-- Distribute both finite kernel sums through the four-field centered form.
theorem pair_kernel (S T : Finset Pattern) :
    cenForm μ₃ spatial (kernelPart S) (kernelPart T) =
      sliceTotal ^ 4 * pairAmount S T := by
  let k (m : Pattern) (X Y : Ω) := assignmentWeight m * physicalBlock m X Y
  have hk (m) : Continuous fun p : Ω × Ω ↦ k m p.1 p.2 :=
    continuous_const.mul (physical_ct m)
  rw [show kernelPart S = fun X Y ↦ ∑ m ∈ S, k m X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 S k hk _ (part_ct T),pairAmount,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cenForm_comm, show kernelPart T = fun X Y ↦ ∑ n ∈ T, k n X Y from rfl,
    cenForm_sum_left μ₃ sp_ct.1 T k hk _ (hk m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold k
  rw [cenForm_const_mul_left,cenForm_comm,cenForm_const_mul_left,← cell_price]
  ring

private def rr (g : Ω → ℝ) (X Y : Ω) : ℝ := g X * g Y

private lemma rr_ct {g : Ω → ℝ} (hg : Continuous g) :
    Continuous (fun p : Ω × Ω ↦ rr g p.1 p.2) :=
  (hg.comp continuous_fst).mul (hg.comp continuous_snd)

private lemma mass_identity {g : Ω → ℝ} (hg : Continuous g) (n : Pattern) :
    cenForm μ₃ spatial (physicalBlock n) (rr g) =
      sliceTotal ^ 4 * ∫ Z, (∫ X, source (physicalBlock n Z) X * g X ∂μ₃)^2 ∂μ₃ := by
  rw [centered_projection n _ (rr_ct hg),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ feature_price (physical_col n Z) hg)

set_option maxHeartbeats 1500000 in
-- Apply the averaging formula to the original centered integrand.
private lemma replace_on_held (l : List E) {g f : Ω → ℝ} (hc : Continuous g) (hf : Continuous f)
    (hh : heldAt l f) :
    (∫ X, source f X * g X ∂μ₃) =
      ∫ X, source f X * condList SU2Group endpointPlane l g X ∂μ₃ := by
  let b := condList SU2Group endpointPlane l g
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
  exact eq

/-- One held field per assignment, regardless of the other positive labels. -/
private lemma off_links (l : List E) (n : Pattern) (h : ∀ e ∈ l, (n e : ℕ) = 0) (Z : Ω) :
    heldAt l (physicalBlock n Z) := by
  intro U V hUV
  unfold physicalBlock
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  unfold blockKernel
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ l
  · simp only [h e he,oneSpin,spinChar_zero]
  rw [hUV e he]

set_option maxHeartbeats 1500000 in
-- Change a single column of the projected two-field integral.
private lemma replace_kernel (w : WalkIdx) (l : List E) (n : Pattern)
    (h : ∀ e ∈ l, (n e : ℕ) = 0) :
    assignmentWeight n * cenForm μ₃ spatial (physicalBlock n)
      (rr (condList SU2Group endpointPlane l (walkFam w))) *
      fundamental ^ 4 = sliceTotal ^ 4 * actualCell n (walkPattern w) := by
  have hg := continuous_walkFam w
  have he : cenForm μ₃ spatial (physicalBlock n)
      (rr (condList SU2Group endpointPlane l (walkFam w))) =
      cenForm μ₃ spatial (physicalBlock n) (physicalBlock (walkPattern w)) := by
    rw [show physicalBlock (walkPattern w) = rr (walkFam w) from
      funext fun X ↦ funext fun Y ↦ physicalBlock_walk w X Y,
      mass_identity (continuous_condList SU2Group plane_ct plane_pos l hg),mass_identity hg]
    refine congrArg (sliceTotal ^ 4 * ·) (integral_congr_ae
      (Filter.Eventually.of_forall fun Z ↦ ?_))
    exact congrArg (fun v : ℝ ↦ v ^ 2)
      (replace_on_held l hg (physical_col n Z) (off_links l n h Z)).symm
  rw [he,← cell_price,assignmentWeight_walk]
  ring

private lemma positive_variance {g : Ω → ℝ} (hg : Continuous g) : 0 ≤ sliceVariance g := by
  rw [← fluctuation_cost hg]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

set_option maxHeartbeats 1500000 in
-- Use positivity on every real linear combination of the kernels.
private lemma centered_cs (S : Finset Pattern) {g : Ω → ℝ} (hg : Continuous g) :
    cenForm μ₃ spatial (kernelPart S) (rr g) ≤
      sliceTotal ^ 4 * Real.sqrt (pairAmount S S) * sliceVariance g := by
  have h := sq_le_mul_of_forall_nonneg (a := cenForm μ₃ spatial (kernelPart S) (kernelPart S))
    (b := cenForm μ₃ spatial (kernelPart S) (rr g))
    (c := cenForm μ₃ spatial (rr g) (rr g)) (by
      intro t
      have ht := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
        (fun X Y ↦ kernelPart S X Y + t * rr g X Y)
        ((part_ct S).add (continuous_const.mul (rr_ct hg)))
        (fun X Y ↦ by rw [part_symm S X Y]; simp only [rr,mul_comm (g X)])
      rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (part_ct S) (rr_ct hg)] at ht
      exact ht)
  have ha : 0 ≤ pairAmount S S := Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun n _ ↦ actualCell_nonneg m n
  have hf : cenForm μ₃ spatial (rr g) (rr g) = sliceTotal ^ 4 * sliceVariance g ^ 2 := by
    rw [← fluctuation_cost hg, fluctuation_pair hg hg]
    exact feature_price hg hg
  rw [pair_kernel,hf] at h
  have hp := positive_variance hg
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt ha]
  ring

set_option maxHeartbeats 1500000 in
-- Sum the inner products before bounding the full row.
/-- Cauchy once on the entire row. Only the support of a projected
column is used. No truncation on the labels of its other links. -/
theorem off_row (w : WalkIdx) (S : Finset Pattern) (l : List E)
    (hs : ∀ n ∈ S, ∀ e ∈ l, (n e : ℕ) = 0) :
    (∑ n ∈ S, actualCell n (walkPattern w)) ≤
      fundamental ^ 4 * Real.sqrt (pairAmount S S) *
        sliceVariance (condList SU2Group endpointPlane l (walkFam w)) := by
  let g := condList SU2Group endpointPlane l (walkFam w)
  have hg : Continuous g :=
    continuous_condList SU2Group plane_ct plane_pos l (continuous_walkFam w)
  let k (m : Pattern) (X Y : Ω) := assignmentWeight m * physicalBlock m X Y
  have hk (m) : Continuous fun p : Ω × Ω ↦ k m p.1 p.2 :=
    continuous_const.mul (physical_ct m)
  have he : sliceTotal ^ 4 * (∑ n ∈ S, actualCell n (walkPattern w)) =
      cenForm μ₃ spatial (kernelPart S) (rr g) * fundamental ^ 4 := by
    rw [show kernelPart S = fun X Y ↦ ∑ m ∈ S, k m X Y from rfl,
      cenForm_sum_left μ₃ sp_ct.1 S k hk _ (rr_ct hg),Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    unfold k
    rw [cenForm_const_mul_left]
    exact (replace_kernel w l n (hs n hn)).symm
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < sliceTotal from common_probability.1) 4)
  rw [he]
  refine (mul_le_mul_of_nonneg_right (centered_cs S hg)
    (by positivity : 0 ≤ fundamental ^ 4)).trans_eq ?_
  unfold g
  ring

set_option maxHeartbeats 1500000 in
-- Compare both spatial moments under the same probability.
private lemma variance_range {g : Ω → ℝ} (hg : Continuous g) (c r : ℝ)
    (h : ∀ V, |g V - c| ≤ r) : sliceVariance g ≤ r ^ 2 := by
  have hd : Continuous density := sp_ct.1.div_const _
  have hi := cInt μ₃ hd
  have h₁ : Integrable (fun V ↦ density V * g V) μ₃ := cInt μ₃ (hd.mul hg)
  have h₂ : Integrable (fun V ↦ density V * g V ^ 2) μ₃ := cInt μ₃ (hd.mul (hg.pow 2))
  have h₃ : Integrable (fun V ↦ density V * g V ^ 2 - 2*c*(density V * g V)) μ₃ :=
    h₂.sub (h₁.const_mul _)
  have hp : (∫ V, density V * g V ^ 2 - 2*c*(density V * g V) + density V * c^2 ∂μ₃) ≤
      ∫ V, density V * r ^ 2 ∂μ₃ := by
    refine integral_mono (h₃.add (hi.mul_const _))
      (hi.mul_const _) fun V ↦ ?_
    have hu := mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((h V).trans (le_abs_self _))) (density_nn V)
    linarith only [hu]
  rw [integral_add h₃ (hi.mul_const _),integral_sub h₂ (h₁.const_mul _),
    integral_const_mul,integral_mul_const,integral_mul_const,common_probability.2] at hp
  unfold sliceVariance
  have ht := sq_nonneg ((∫ X, density X * g X ∂μ₃) - c)
  linarith only [hp,ht]

open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.SharpCovarianceOfTwoSquares4D (su2_four_links_range_second
  su2_three_links_range_second)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)

private lemma lo : (48890/100000:ℝ) ≤ endpoint := by norm_num [endpoint]
private lemma hi : (endpoint:ℝ) ≤ 48892/100000 := by norm_num [endpoint]

private lemma square_price (p : Plaquette3D Λ) (I : List (Fin 4)) {a r : ℝ}
    (h : ∀ V, |condList SU2Group W (someLinks p I) (sqChar p) V - a| ≤ r)
    (hr : |a| + r ≤ 0.76) :
    sliceVariance (condList SU2Group endpointPlane (someLinks p I) (sqChar p)) ≤
      (r + 0.000000552)^2 := by
  let l := someLinks p I
  have hc := continuous_sqChar p
  refine variance_range (continuous_condList SU2Group plane_ct plane_pos l hc) a _ fun V ↦ ?_
  have hu : |condList SU2Group W l (sqChar p) V| ≤ 0.76 := by
    have h' := abs_sub_abs_le_abs_sub (condList SU2Group W l (sqChar p) V) a
    have hv : |condList SU2Group W l (sqChar p) V - a| ≤ r := h V
    linarith only [hr,h',hv]
  have hb (U : Ω) : |sqChar p U| ≤ 2 := by
    simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D U p)
  exact (abs_sub_le _ (condList SU2Group W l (sqChar p) V) _).trans
    ((add_le_add (polynomial_drift l V hc hb hu) (h V)).trans_eq (add_comm _ _))

theorem square_all (p : Plaquette3D Λ) :
    sliceVariance (condList SU2Group endpointPlane (someLinks p [0,1,2,3]) (sqChar p)) ≤
      0.03307 := by
  exact (square_price p _ (su2_four_links_range_second (M := Λ)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) lo hi p) (by norm_num)).trans (by norm_num)

theorem square_three (p : Plaquette3D Λ) (i : Fin 4) :
    sliceVariance (condList SU2Group endpointPlane (someLinks p (othersOf i)) (sqChar p)) ≤
      0.11659 := by
  exact (square_price p _ (su2_three_links_range_second (M := Λ)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) lo hi p i) (by norm_num)).trans (by norm_num)

open Aperanton.SquareOfTheSlice4D (listInt)
open Aperanton.ChoiceWithASectorOfRankOne4D (condList_const_mul)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.RunsOfAWalk4D (abs_condList_le_of_subset)
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D

private lemma link_transfer (l : List E) (hl : l.Nodup) {g : Ω → ℝ}
    (hg : Continuous g) (hx : ∀ U, |g U| ≤ 2) (V : Ω) :
    |condList SU2Group W l g V| ≤ 2 ∧
    |condList SU2Group endpointPlane l g V - condList SU2Group W l g V| ≤
      0.000002208 := by
  have hb : |condList SU2Group W l g V| ≤ 2 := by
    refine abs_condList_le_of_subset
      (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
      (fun _ _ ↦ Real.exp_pos _) (l := []) (by simp) hl (by simp) hg (fun U ↦ ?_) V
    change |g U * expSpatial U / expSpatial U| ≤ 2
    rw [mul_div_cancel_right₀ _ (positive_exp U).ne']
    exact hx U
  refine ⟨hb,?_⟩
  have hu := polynomial_drift l V (g := fun X ↦ 1/4 * g X)
    (continuous_const.mul hg) (fun X ↦ by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      linarith only [hx X]) (by
        rw [condList_const_mul, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
        linarith only [hb])
  rw [condList_const_mul,condList_const_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at hu
  linarith only [hu]

private lemma line_square {b d : ℝ} (hb : |b| ≤ 2) (hd : |d - b| ≤ 0.000002208) :
    d^2 ≤ b^2 + 0.000009 := by
  have hs : |d+b| ≤ 4.000002208 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    obtain ⟨hx,hy⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

set_option maxHeartbeats 1600000 in
-- Use both normalization comparisons for the winding energy.
private lemma line_energy {b d : Ω → ℝ} (hb : Continuous b) (hd : Continuous d)
    (h : ∀ V, |b V| ≤ 2 ∧ |d V - b V| ≤ 0.000002208)
    (he : (∫ V, b V ^ 2 * expSpatial V ∂μ₃) ≤
      0.09721721 * (∫ V, expSpatial V ∂μ₃)) :
    sliceVariance d ≤ 0.09723 := by
  have hs : (∫ X, expSpatial X ∂μ₃) ≤ 1.0000002 * (∫ X, spatial X ∂μ₃) := by
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) ((cInt _ sp_ct.1).const_mul _) fun X ↦ (compare_sp X).2.2
  have hl : (∫ V, d V ^ 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, b V ^ 2 * expSpatial V ∂μ₃) +
        0.000009 * (∫ V, spatial V ∂μ₃) := by
    have hL : Continuous (fun V ↦ b V ^ 2 * expSpatial V) := (hb.pow 2).mul sp_ct.2
    have hi := (cInt μ₃ hL).const_mul (1.0000002:ℝ)
    have hj := (cInt μ₃ sp_ct.1).const_mul (0.000009:ℝ)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
    refine integral_mono (cInt _ (show Continuous (fun V ↦ d V ^ 2 * spatial V)
      from (hd.pow 2).mul sp_ct.1)) (hi.add hj) fun V ↦ ?_
    have hh := mul_le_mul_of_nonneg_right (line_square (h V).1 (h V).2) (compare_sp V).1.le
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

open Aperanton.WindingLinesAtTheSecondWindow4D (lineLinks mutuallyFree_lineLinks
  nodup_lineWalk_side_four length_lineWalk)
open Aperanton.CentreFlipOfTheSlice4D (lineWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (su2_integral_condList_walk_sq_le_of_square_mean)
open Aperanton.LevelAtMostHalfTheTilt4D (level_line_second integral_square_le_second)

set_option maxHeartbeats 1500000 in
-- Apply the free-link moment at exactly four links.
/-- A straight line uses four free parallel bonds. No square was substituted
for it. Both the inner comparison and the outer integral keep the held record. -/
theorem line_all (s : Site3D Λ) (a : Fin 3) :
    sliceVariance (condList SU2Group endpointPlane ((lineWalk s a 4).map Prod.fst)
      (fun U ↦ χ (walkVal (lineWalk s a 4) U))) ≤ 0.09723 := by
  let g := lineWalk s a 4
  let l := g.map Prod.fst
  let T := lineLinks s a 4
  have hc : Continuous (fun U ↦ χ (walkVal g U)) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hl : l.Nodup := nodup_lineWalk_side_four _ _
  apply line_energy
    (continuous_condList SU2Group
      (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
      (fun _ _ ↦ Real.exp_pos _) l hc)
    (continuous_condList SU2Group plane_ct plane_pos l hc)
    (link_transfer l hl hc (fun U ↦ by
      simpa using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g U)))
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ ⟨2,rfl⟩
  have ht : T.card = 4 := by
    change l.toFinset.card = 4
    rw [List.toFinset_card_of_nodup hl]
    simp only [l,g,List.length_map,length_lineWalk]
  have hf : 1 ≤ T.card := by omega
  have hiL : ∀ e ∈ T, e ∈ l := fun _ he ↦ List.mem_toFinset.mp he
  have htμ := su2_integral_condList_walk_sq_le_of_square_mean (M := Λ) hM
    (show (0:ℝ) ≤ endpoint by norm_num [endpoint])
    (mutuallyFree_lineLinks (fun _ ↦ by norm_num) s a 4)
    (Finset.card_pos.mp hf) (g := g) hl hiL l hiL
    (a := 0) (b := (654/1000) ^ (2*T.card-2) / 2) (π := 6353/10000)
    (by positivity) (by norm_num) (level_line_second hf hi)
    (fun p ↦ integral_square_le_second hM (fun _ ↦ by norm_num) lo hi p)
  refine htμ.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun V ↦ (positive_exp V).le)))
  rw [ht]
  norm_num [endpoint]

open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks lnLinks mem_sqLinks mem_lnLinks)

private lemma subset_price {S T : Finset Pattern} (hs : S ⊆ T) :
    pairAmount S S ≤ pairAmount T T := by
  refine (Finset.sum_le_sum (s := S) (fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun n ↦ actualCell m n) hs (fun n _ _ ↦ actualCell_nonneg m n))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun m _ _ ↦
    Finset.sum_nonneg fun n _ ↦ actualCell_nonneg m n

private def rate : WalkIdx → ℝ := Sum.elim (fun _ ↦ 0.03307) (fun _ ↦ 0.09723)

private lemma row_transfer (w : WalkIdx) (S : Finset Pattern)
    (hs : ∀ n ∈ S, ∀ e ∈ walkLinks w, (n e : ℕ) = 0) :
    (∑ n ∈ S, actualCell n (walkPattern w)) ≤
      fundamental ^ 4 * Real.sqrt (pairAmount S S) * rate w := by
  cases w with
  | inl p =>
    refine (off_row (.inl p) S (someLinks p [0,1,2,3]) ?_).trans
      (mul_le_mul_of_nonneg_left (square_all p) (by positivity))
    intro n hn e he
    apply hs n hn
    obtain ⟨i,_,rfl⟩ := mem_someLinks.mp he
    change plaqLinks3D p i ∈ sqLinks p
    fin_cases i <;> simp [plaqLinks3D,mem_sqLinks]
  | inr u =>
    let s := lineSite u.1 u.2.1 u.2.2
    refine (off_row (.inr u) S ((lineWalk s u.1 4).map Prod.fst) ?_).trans
      (mul_le_mul_of_nonneg_left (line_all s u.1) (by positivity))
    intro n hn e he
    apply hs n hn
    change e ∈ lnLinks u
    simpa only [s,lineWalk,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,mem_lnLinks] using he

set_option maxHeartbeats 1500000 in
-- Split the sum by the two geometries before inserting the bounds.
/-- Both orders for arbitrary row-wise subsets of one common pool.
For a literal partition of unpaid cells the pool excludes the four-walk list.
No uniformity of a link conditional given additional pins is used. -/
theorem disjoint_orders (T : Finset Pattern) (S : WalkIdx → Finset Pattern)
    (hs : ∀ w, S w ⊆ T)
    (h : ∀ w, ∀ n ∈ S w, ∀ e ∈ walkLinks w, (n e : ℕ) = 0) :
    (∑ w : WalkIdx, ∑ n ∈ S w, (actualCell (walkPattern w) n + actualCell n (walkPattern w))) ≤
      0.06751 * Real.sqrt (pairAmount T T) := by
  have hr : ∀ w, 0 ≤ rate w := by intro w; cases w <;> norm_num [rate]
  have hb (w : WalkIdx) :
      (∑ n ∈ S w, (actualCell (walkPattern w) n + actualCell n (walkPattern w))) ≤
        2 * (0.23527 ^ 4 * Real.sqrt (pairAmount T T) * rate w) := by
    simp_rw [actualCell_comm (walkPattern w),← two_mul]
    rw [← Finset.mul_sum]
    have hw : 0 ≤ fundamental := by linarith only [fundamental_window.1]
    refine mul_le_mul_of_nonneg_left ((row_transfer w (S w) (h w)).trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hw fundamental_window.2 4)
        (Real.sqrt_le_sqrt (subset_price (hs w))) (by positivity) (by norm_num)) (hr w)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun w _ ↦ hb w)).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [rate,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    card_plaquettes_side_four,card_lines_side_four]
  linarith only [Real.sqrt_nonneg (pairAmount T T)]

open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.SixEightExchange (reduced retained_exact)
open Aperanton.WilsonHaarContraction4D.DetourRows (detour_total)

/-- Includes all labels through twelve per edge. -/
def outside : Finset Pattern := Finset.univ \ fourList

def away (w : WalkIdx) : Finset Pattern :=
  outside.filter fun n ↦ ∀ e ∈ walkLinks w, (n e : ℕ) = 0

def turn (w : WalkIdx) : Finset Pattern :=
  (outside \ away w).filter fun n ↦
    labelDegree n = 6 ∧ (support n ∩ walkLinks w).card = 3

def contact (w : WalkIdx) : Finset Pattern := (outside \ away w) \ turn w

def both (w : WalkIdx) (n : Pattern) :=
  actualCell (walkPattern w) n + actualCell n (walkPattern w)

def otherSquare : ℝ :=
  ∑ p ∈ reduced (outside ×ˢ outside), actualCell p.1 p.2

theorem otherSquare_eq : otherSquare = pairAmount outside outside := by
  unfold otherSquare
  rw [← retained_exact,Finset.sum_product]
  rfl

private lemma partition_price {α : Type} (A B : Finset α)
    (U : Finset (α × α)) (f : α → α → ℝ)
    (hb : ∀ m, m ∈ B ↔ m ∉ A) (hu : ∀ m n, (m, n) ∈ U ↔ m ∉ A ∨ n ∉ A) :
    (∑ p ∈ U, f p.1 p.2) =
      (∑ m ∈ B, ∑ n ∈ B, f m n) +
        ∑ m ∈ A, ∑ n ∈ B, (f m n + f n m) := by
  classical
  have h : U = ((B ×ˢ B) ∪ (A ×ˢ B)) ∪ (B ×ˢ A) := by
    ext ⟨m,n⟩
    simp only [hu,Finset.mem_union,Finset.mem_product,hb]
    tauto
  have hs : Disjoint (B ×ˢ B) (A ×ˢ B) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨m,n⟩ ha hn
    simp only [Finset.mem_product,hb] at ha hn
    exact ha.1 hn.1
  have ht : Disjoint ((B ×ˢ B) ∪ (A ×ˢ B)) (B ×ˢ A) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨m,n⟩ ha hn
    simp only [Finset.mem_union,Finset.mem_product,hb] at ha hn
    rcases ha with hq|hq <;> exact hq.2 hn.2
  rw [h,Finset.sum_union ht,Finset.sum_union hs,Finset.sum_product,
    Finset.sum_product,Finset.sum_product,add_assoc]
  refine congrArg ((∑ m ∈ B, ∑ n ∈ B, f m n) + ·) ?_
  rw [Finset.sum_comm (s := B),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm

set_option maxHeartbeats 1500000 in
-- Regroup the finite complement and both orders of its rectangles.
theorem orders_exact :
    (∑ p ∈ unpaidPairs, actualCell p.1 p.2) =
    otherSquare + (∑ w : WalkIdx, ∑ n ∈ away w, both w n) +
      (∑ w : WalkIdx, ∑ n ∈ turn w, both w n) +
      ∑ w : WalkIdx, ∑ n ∈ contact w, both w n := by
  have h₀ : ∀ m, m ∈ outside ↔ m ∉ fourList := by simp [outside]
  have hp := partition_price fourList outside unpaidPairs actualCell h₀ mem_unpaidPairs
  have hw (w : WalkIdx) :
      (∑ n ∈ outside, both w n) = (∑ n ∈ away w, both w n) +
        (∑ n ∈ turn w, both w n) + ∑ n ∈ contact w, both w n := by
    have ha : away w ⊆ outside := Finset.filter_subset _ _
    have hb : turn w ⊆ outside \ away w := Finset.filter_subset _ _
    unfold contact
    rw [add_assoc,add_comm (∑ n ∈ turn w, both w n),
      Finset.sum_sdiff hb,add_comm,Finset.sum_sdiff ha]
  rw [hp,otherSquare_eq]
  have hs : (∑ m ∈ fourList, ∑ n ∈ outside, (actualCell m n + actualCell n m)) =
      ∑ w : WalkIdx, ∑ n ∈ outside, both w n := by
    rw [fourList,Finset.sum_map]
    rfl
  rw [hs]
  simp_rw [hw]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  unfold pairAmount
  ring

def leftContacts : ℝ := ∑ w : WalkIdx, ∑ n ∈ contact w, both w n

/-- No implicit cut on the degree of the other slot and no second debit
for the reversed order. The root-image mismatch is still signed. -/
theorem after_disjoint :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 *
      (otherSquare + 0.06751 * Real.sqrt otherSquare + 0.000898093054 + leftContacts) -
      (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  have h := disjoint_orders outside away (fun _ ↦ Finset.filter_subset _ _)
    (fun _ _ hn ↦ (Finset.mem_filter.mp hn).2)
  rw [← otherSquare_eq] at h
  have ht := detour_total turn (fun _ _ hn ↦ (Finset.mem_filter.mp hn).2)
  rw [unpaid_exact,orders_exact]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl h) ht) le_rfl) (by positivity)) le_rfl


open Aperanton.WilsonHaarContraction4D.FourBondSpins (both_orders)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)

def innerBonds (m : Pattern) : Finset Pattern :=
  outside.filter fun n ↦ 6 ≤ labelDegree n ∧ support n ⊆ support m

/-- All off-support returns on which an old link and a new link both
occur, after removing the three-edge detour and zero entries. -/
def contactsLeft (w : WalkIdx) : Finset Pattern :=
  ((contact w \ innerBonds (walkPattern w)).filter fun n ↦ actualCell (walkPattern w) n ≠ 0)

def returnCost : ℝ := ∑ w : WalkIdx, ∑ n ∈ contactsLeft w, both w n

theorem returns_have_both {w : WalkIdx} {n : Pattern} (h : n ∈ contactsLeft w) :
    6 ≤ labelDegree n ∧ (∃ e ∈ walkLinks w, (n e : ℕ) ≠ 0) ∧
      (∃ a ∈ support n, a ∉ support (walkPattern w)) ∧
      ¬ (labelDegree n = 6 ∧ (support n ∩ walkLinks w).card = 3) := by
  have hh := Finset.mem_filter.mp h
  have hm := Finset.mem_sdiff.mp hh.1
  have hx := Finset.mem_sdiff.mp hm.1
  have hv := Finset.mem_sdiff.mp hx.1
  have hd : 6 ≤ labelDegree n := by
    have hu := unpaid_degree (Or.inr (Finset.mem_sdiff.mp hv.1).2) hh.2
    rw [labelDegree_walk] at hu
    omega
  refine ⟨hd,?_,?_,fun he ↦ hx.2 (Finset.mem_filter.mpr ⟨hx.1,he⟩)⟩
  · by_contra! hnone
    exact hv.2 (Finset.mem_filter.mpr ⟨hv.1,hnone⟩)
  · by_contra! hnone
    exact hm.2 (Finset.mem_filter.mpr ⟨hv.1,hd,fun _ he ↦ hnone _ he⟩)

private lemma both_nonneg (w : WalkIdx) (n : Pattern) : 0 ≤ both w n :=
  add_nonneg (actualCell_nonneg _ _) (actualCell_nonneg _ _)

set_option maxHeartbeats 1800000 in
-- Split at the literal transmitted support and then remove only zero cells.
theorem contacts_bound : leftContacts ≤ 0.00001339165 + returnCost := by
  have h := both_orders innerBonds (fun _ _ _ hn ↦ (Finset.mem_filter.mp hn).2)
  rw [← Finset.sum_add_distrib,fourList,Finset.sum_map] at h
  have hi : (∑ w : WalkIdx, ∑ n ∈ innerBonds (walkPattern w), both w n) ≤ 0.00001339165 := by
    simp_rw [← Finset.sum_add_distrib] at h
    exact h
  refine le_trans ?_ (add_le_add hi (le_refl returnCost))
  unfold leftContacts returnCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  let T := innerBonds (walkPattern w)
  have he : (∑ n ∈ contactsLeft w, both w n) = ∑ n ∈ contact w \ T, both w n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hx
    have hzero : actualCell (walkPattern w) n = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨hn,hne⟩)
    rw [both,actualCell_comm n _,hzero,add_zero]
  rw [he]
  have hsub : contact w ⊆ T ∪ (contact w \ T) := by
    intro n hn
    by_cases ht : n ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn,ht⟩)
  have hd : Disjoint T (contact w \ T) :=
    Finset.disjoint_left.mpr fun _ hh hu ↦ (Finset.mem_sdiff.mp hu).2 hh
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ ↦ both_nonneg w n)).trans_eq (Finset.sum_union hd)

theorem signed_price :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 *
      (otherSquare + 0.06751 * Real.sqrt otherSquare + returnCost + 0.000911484704) -
      (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  refine after_disjoint.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  linarith only [contacts_bound]

/-- Signed difference, with the original full four-period partition
function under the square root. No assumption on the unpaid sum. -/
theorem signed_difference :
    (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 ≤
      vacuum ^ 2 * sliceTotal ^ 4 *
        (otherSquare + 0.06751 * Real.sqrt otherSquare + returnCost - 0.002612727714) -
        (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  have hf := mul_le_mul_of_nonneg_right denominator_square_floor (sq_nonneg sliceTotal)
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  linarith only [half_with_square_floor,signed_price,hf,hn]

end
end Aperanton.WilsonHaarContraction4D.OffWalk
