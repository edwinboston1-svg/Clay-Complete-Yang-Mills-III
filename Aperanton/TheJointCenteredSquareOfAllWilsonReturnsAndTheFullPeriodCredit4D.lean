import Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D
import Aperanton.BondOfSU2FollowedThroughTheGaugeMembersOfTheSitesOfTheSliceOneSiteAtATime4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
import Aperanton.TheReflectedWilsonMeanAndTheJointPriceOfBothTransferRectangles4D

/-!
# The mixed contribution and the price of all the returns

The complement contains both orders of a rectangle and one square.
Keep the norm of the difference between the outside and selected
centered kernels. This pays the entire rectangle from the outside
square without adding a contact estimate to a second estimate of
the same cells. The signed inequality also keeps the unused part of
the four-period denominator and the root-image mismatch.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RaisedWilsonPairs4D (taylorTotal taylorTotal_error)
open Aperanton.WilsonHaarContraction4D.OffWalk
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_add_const_mul_self cenForm_self_nonneg cenForm_comm)
open private sp_ct compare_sp vacuum_pos full_sq full_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private part_ct part_symm partition_price both_nonneg from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

/-- Contains all 240 by 240 terms, with both ordered cross terms. -/
def selected : ℝ := pairAmount fourList fourList

section Savings

local notation "χ" => charPlaq SU2Group su2FundRep
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open private cInt expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaquetteHolonomy3D_eq_plaqLinks3D)
open Aperanton.CovarianceOfTwoFarSquares4D (wint_sub_mul_sub abs_wint_le)
open Aperanton.SharpCovarianceOfTwoSquares4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.ClassesOfPairsOfSquares4D (farFromSome_of_farSomeC)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam)
open private at_prices from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

local notation "Zₑ" => (∫ V, expSpatial V ∂μ₃)
local notation "Wₑ" => (wilsonP χ (endpoint : ℝ))
local notation "Lnk" => (fun (p : Plaquette3D Λ) I ↦
  condList SU2Group Wₑ (someLinks p I) (sqChar p))

private lemma posE (V : Ω) : 0 ≤ expSpatial V :=
  nonneg_of_mul_nonneg_right ((compare_sp V).1.le.trans (compare_sp V).2.1) (by norm_num)

set_option maxHeartbeats 1600000 in
-- Transfer the mean floor with the positive trace shifted by two.
/-- The two positive partition functions are compared as well as the numerators. -/
private theorem exponential_mean_floor (p : Plaquette3D Λ) :
    0.470528 * Zₑ ≤ ∫ V, sqChar p V * expSpatial V ∂μ₃ := by
  have hi := cInt μ₃ ((continuous_sqChar p).mul sp_ct.2)
  have hq : Zₑ ≤ 1.0000002 * ∫ V, spatial V ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ sp_ct.2) (cInt μ₃ (continuous_const.mul sp_ct.1))
      fun V ↦ (compare_sp V).2.2
  have hcmp : (∫ V, spatial V * sqChar p V + 2 * spatial V ∂μ₃) ≤
      1.0000002 * (∫ V, sqChar p V * expSpatial V + 2 * expSpatial V ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono ((cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))).add
      ((cInt μ₃ sp_ct.1).const_mul _)) ((hi.add ((cInt μ₃ sp_ct.2).const_mul _)).const_mul _)
      fun V ↦ ?_
    have ha : |sqChar p V| ≤ 2 := by
      simpa [sqChar] using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy3D V p)
    have hn : 0 ≤ sqChar p V + 2 := by linarith only [(abs_le.mp ha).1]
    linarith only [mul_le_mul_of_nonneg_left (compare_sp V).2.1 hn]
  rw [integral_add (f := fun V ↦ spatial V * sqChar p V) (g := fun V ↦ 2 * spatial V)
    (cInt μ₃ (sp_ct.1.mul (continuous_sqChar p))) ((cInt μ₃ sp_ct.1).const_mul 2),
    integral_add (f := fun V ↦ sqChar p V * expSpatial V) (g := fun V ↦ 2 * expSpatial V)
      hi ((cInt μ₃ sp_ct.2).const_mul 2), integral_const_mul, integral_const_mul] at hcmp
  have hlo := (mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans
    (square_lower p)
  linarith only [hq, hcmp, hlo, common_probability.1]

set_option maxHeartbeats 1300000 in
-- Deal with both signs separately. r is the half range and d the minimum displacement.
private lemma upper_lower {x y z c r d Q : ℝ} (hQ : 0 ≤ Q) (hd : 0 ≤ d) (hr : d ≤ r)
    (hx : (c + d) * Q ≤ x) (hy : (c + d) * Q ≤ y) (hy' : y ≤ (c + r) * Q)
    (hplus : z - c * x - c * y + c * c * Q ≤ r ^ 2 * Q)
    (hminus : 0 ≤ z - (c + r) * x - (c + r) * y + (c + r) * (c + r) * Q) :
    |Q * z - x * y| ≤ (r ^ 2 - d ^ 2) * Q ^ 2 := by
  have hdQ := mul_nonneg hd hQ
  have ht : (c + r) * Q - x ≤ (r - d) * Q := by linarith only [hx]
  have hu : (c + r) * Q - y ≤ (r - d) * Q := by linarith only [hy]
  have hb := mul_le_mul ht hu (sub_nonneg.mpr hy') (mul_nonneg (sub_nonneg.mpr hr) hQ)
  have hm := mul_le_mul (show d * Q ≤ x - c * Q by linarith only [hx])
    (show d * Q ≤ y - c * Q by linarith only [hy]) hdQ
    (show 0 ≤ x - c * Q by linarith only [hx,hdQ])
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hb, mul_nonneg hQ hminus,
      mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hr)) (sq_nonneg Q)]
  · linarith only [hm, mul_le_mul_of_nonneg_left hplus hQ]

set_option maxHeartbeats 2000000 in
-- Center shifts apply after the two conditional expectations.
private lemma exterior_cov {a b : Ω → ℝ} (ha : Continuous a) (hb : Continuous b)
    {c r : ℝ} (hcr : c ≤ 0.470528) (hr : 0.470528 - c ≤ r)
    (ha₀ : ∀ V, |a V - c| ≤ r) (hb₀ : ∀ V, |b V - c| ≤ r)
    (hA : 0.470528 * Zₑ ≤ ∫ V, a V * expSpatial V ∂μ₃)
    (hB : 0.470528 * Zₑ ≤ ∫ V, b V * expSpatial V ∂μ₃) :
    |covariance μ₃ expSpatial a b| ≤ (r ^ 2 - (0.470528 - c) ^ 2) * Zₑ ^ 2 := by
  have hQ : 0 ≤ Zₑ := integral_nonneg posE
  have hu {f : Ω → ℝ} (hf : Continuous f) (h : ∀ V, |f V - c| ≤ r) :
      (∫ V, f V * expSpatial V ∂μ₃) ≤ (c + r) * Zₑ := by
    rw [← integral_const_mul]
    exact integral_mono (cInt μ₃ (hf.mul sp_ct.2)) (cInt μ₃ (continuous_const.mul sp_ct.2))
      fun V ↦ mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (h V)).2]) (posE V)
  unfold covariance
  refine upper_lower hQ (sub_nonneg.mpr hcr) hr (by linarith only [hA]) (by linarith only [hB])
    (hu hb hb₀) ?_ ?_
  · rw [← wint_sub_mul_sub sp_ct.2 ha hb c c]
    refine (le_abs_self _).trans (abs_wint_le sp_ct.2 posE
      ((ha.sub continuous_const).mul (hb.sub continuous_const)) ?_)
    intro V
    change |(a V - c) * (b V - c)| ≤ r ^ 2
    rw [abs_mul, sq]
    exact mul_le_mul (ha₀ V) (hb₀ V) (abs_nonneg _) ((abs_nonneg _).trans (ha₀ V))
  · rw [← wint_sub_mul_sub sp_ct.2 ha hb (c + r) (c + r)]
    apply integral_nonneg
    intro V
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (by linarith only [(abs_le.mp (ha₀ V)).2])
      (by linarith only [(abs_le.mp (hb₀ V)).2])) (posE V)

set_option maxHeartbeats 2100000 in
-- All replacements range over the original four positions, even on inverted links.
private lemma sharp_range (p q : Plaquette3D Λ) (I J : List (Fin 4))
    (h1 : ∀ i ∈ I, ∀ k, plaqLinks3D q k ≠ plaqLinks3D p i)
    (h2 : ∀ j ∈ J, FarFromSome p I (plaqLinks3D q j))
    {c r : ℝ} (hcr : c ≤ 0.470528) (hr : 0.470528 - c ≤ r)
    (hp : ∀ V, |Lnk p I V - c| ≤ r) (hq : ∀ V, |Lnk q J V - c| ≤ r) :
    |covariance μ₃ expSpatial (sqChar p) (sqChar q)| ≤ (r^2 - (0.470528-c)^2) * Zₑ ^ 2 := by
  let L := someLinks p I
  let R := someLinks q J
  let a := Lnk p I
  let b := Lnk q J
  have hw : ∀ g, Continuous (Wₑ g) := continuous_wilsonP (endpoint : ℝ)
  have hpos : ∀ l V, Wₑ l V > 0 := fun _ _ ↦ Real.exp_pos _
  have ha : Continuous a := continuous_condList SU2Group hw hpos L (continuous_sqChar p)
  have hb : Continuous b := continuous_condList SU2Group hw hpos R (continuous_sqChar q)
  have hL : ∀ e ∈ L, ∀ (V : Ω) (x : SU2Group),
      sqChar q (Function.update V e x) = sqChar q V := by
    intro e hmem V x
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp hmem
    unfold sqChar
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (h1 k hk 0), Function.update_of_ne (h1 k hk 1),
      Function.update_of_ne (h1 k hk 2), Function.update_of_ne (h1 k hk 3)]
  have hR : ∀ e ∈ R, ∀ (V : Ω) (x : SU2Group), a (Function.update V e x) = a V := by
    intro e hmem V x
    obtain ⟨k,hk,rfl⟩ := mem_someLinks.mp hmem
    exact condList_some_update_of_far (M := Λ) (fun _ ↦ by norm_num) hpos p I χ (h2 k hk) V x
  have tx := integral_condList SU2Group hw hpos L (continuous_sqChar p)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have ty := integral_condList SU2Group hw hpos R (continuous_sqChar q)
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at tx ty
  change (∫ V, sqChar p V * expSpatial V ∂μ₃) = ∫ V, a V * expSpatial V ∂μ₃ at tx
  change (∫ V, sqChar q V * expSpatial V ∂μ₃) = ∫ V, b V * expSpatial V ∂μ₃ at ty
  have hprod : (∫ V, sqChar p V * sqChar q V * expSpatial V ∂μ₃) =
      ∫ V, a V * b V * expSpatial V ∂μ₃ := by
    calc
      _ = ∫ V, a V * sqChar q V * expSpatial V ∂μ₃ :=
        integral_condList SU2Group hw hpos L (continuous_sqChar p) (continuous_sqChar q) hL
      _ = ∫ V, sqChar q V * a V * expSpatial V ∂μ₃ := by simp_rw [mul_comm (a _) (sqChar q _)]
      _ = ∫ V, b V * a V * expSpatial V ∂μ₃ :=
        integral_condList SU2Group hw hpos R (continuous_sqChar q) ha hR
      _ = _ := by simp_rw [mul_comm (b _) (a _)]
  rw [covariance, hprod, tx, ty]
  exact exterior_cov ha hb hcr hr hp hq ((exponential_mean_floor p).trans_eq tx)
    ((exponential_mean_floor q).trans_eq ty)

/-- The same 22 entries and the 131 far entries have sharper prices once
the reflection estimate is available. Both are substitutions in the row. -/
private theorem prices_with_means :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.00528788 * (∫ V, spatial V ∂μ₃) ^ 4 := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hM : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  refine at_prices (t := 0.11321505) (u := 0.03277777) ?_ ?_ (by norm_num)
  · intro p q h
    obtain ⟨hd,_,i,j,hk⟩ := h
    have hs := sharp_range p q (othersOf i) (othersOf j) (fun k _ l ↦ hd k l)
      (fun k h ↦ farFromSome_of_farSomeC (hk k ((mem_othersOf k j).mp h)))
      (c := 41245 / 100000) (r := 34145 / 100000) (by norm_num) (by norm_num)
      (su2_three_links_range_second he hM hl hu p i)
      (su2_three_links_range_second he hM hl hu q j)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro p q h
    have hs := sharp_range p q [0,1,2,3] [0,1,2,3] (fun i _ k ↦ ((h k).ne_link i).symm)
      (fun k _ ↦ farFromSome_of_farLink (h k) _)
      (c := 45345 / 100000) (r := 18185 / 100000) (by norm_num) (by norm_num)
      (su2_four_links_range_second he hM hl hu p)
      (su2_four_links_range_second he hM hl hu q)
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Savings

theorem selected_price :
    vacuum ^ 2 * sliceTotal ^ 4 * selected = walkBlock * sliceTotal ^ 2 := by
  rw [← fourSquare_price,fourSquare,Finset.sum_product]
  rfl

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
theorem selected_bound : selected ≤ 0.00528788 := by
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos vacuum_pos 2)
    (pow_pos (show 0 < sliceTotal from common_probability.1) 4))
  rw [selected_price,walkBlock,sliceTotal,
    div_mul_cancel₀ _ (pow_ne_zero 2 common_probability.1.ne')]
  refine (mul_le_mul_of_nonneg_left prices_with_means (sq_nonneg vacuum)).trans ?_
  exact le_of_eq (by ring)

def mixed : ℝ := pairAmount outside fourList

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
theorem partition :
    (∑ p ∈ unpaidPairs, actualCell p.1 p.2) = otherSquare + 2 * mixed := by
  rw [partition_price fourList outside unpaidPairs actualCell
    (by simp [outside]) mem_unpaidPairs, otherSquare_eq]
  have hs : (∑ m ∈ fourList, ∑ n ∈ outside, (actualCell m n + actualCell n m)) =
      pairAmount fourList outside + pairAmount outside fourList := by
    simp_rw [Finset.sum_add_distrib]
    unfold pairAmount
    exact congrArg (fun y ↦ (∑ m ∈ fourList, ∑ n ∈ outside, actualCell m n) + y)
      (Finset.sum_comm (s := fourList) (t := outside) (f := fun m n ↦ actualCell n m))
  rw [hs]
  change pairAmount outside outside +
    (pairAmount fourList outside + pairAmount outside fourList) = _
  rw [pair_swap fourList,two_mul]
  rfl

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
theorem return_in_mixed : returnCost ≤ 2 * mixed := by
  have h := partition
  rw [orders_exact] at h
  have hh (A : WalkIdx → Finset Pattern) : 0 ≤ ∑ w, ∑ n ∈ A w, both w n :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ both_nonneg _ _
  have hc : returnCost ≤ ∑ w, ∑ n ∈ contact w, both w n := by
    refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun n _ _ ↦ both_nonneg w n)
    exact fun n hn ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1
  linarith only [hh away,hh turn,h,hc]

def residualKernel (t : ℝ) (X Y : Ω) : ℝ :=
  kernelPart outside X Y + (-t) * kernelPart fourList X Y

def loss (t : ℝ) : ℝ :=
  cenForm μ₃ spatial (residualKernel t) (residualKernel t)

theorem loss_nonneg (t : ℝ) : 0 ≤ loss t := by
  unfold loss residualKernel
  refine cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
    (fun X Y ↦ kernelPart outside X Y + (-t) * kernelPart fourList X Y)
    ((part_ct outside).add (continuous_const.mul (part_ct fourList))) ?_
  intro X Y
  rw [part_symm outside X Y,part_symm fourList X Y]

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
theorem loss_eq (t : ℝ) :
    loss t = sliceTotal ^ 4 * (otherSquare - 2 * t * mixed + t ^ 2 * selected) := by
  unfold loss residualKernel
  rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (part_ct outside) (part_ct fourList),
    pair_kernel,pair_kernel,pair_kernel,otherSquare_eq]
  unfold mixed selected
  ring

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
/-- Both mixed orders, with nothing removed by a magnitude estimate. -/
theorem joint_exact (t : ℝ) :
    t * unpaid + vacuum ^ 2 * loss t +
        t * (secondForm * sliceTotal / firstForm - firstForm) ^ 2 =
      vacuum ^ 2 * sliceTotal ^ 4 * ((1+t) * otherSquare + t^2 * selected) := by
  rw [unpaid_exact,partition,loss_eq]
  ring

/-- What the lower trial did not use. This is in squared-slice units. -/
def denominatorSurplus : ℝ :=
  fullRoot * sliceTotal ^ 2 - 1.13021 ^ 2 * (vacuum ^ 2 * sliceTotal ^ 4)

theorem surplus_nonneg : 0 ≤ denominatorSurplus := by
  unfold denominatorSurplus
  linarith only [mul_le_mul_of_nonneg_right denominator (sq_nonneg sliceTotal)]

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
/-- Recover the sign for the *original* difference, keeping the
four-period surplus and both nonnegative squares on the left. -/
theorem joint_signed :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (otherSquare - 0.000850908078) := by
  have h := joint_exact 0.401
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  unfold unpaid at h
  rw [← selected_price] at h
  unfold denominatorSurplus
  linarith only [h,hn,signed_full_credit,mul_le_mul_of_nonneg_left selected_bound hn]

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
/-- The separate return estimate on the same normalization. The mixed
rectangle in joint_signed and this route are alternatives. -/
theorem contact_signed :
    (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus ≤
      vacuum ^ 2 * sliceTotal ^ 4 *
        (otherSquare + 0.06751 * Real.sqrt otherSquare + returnCost - 0.004181828536) := by
  have h := signed_price
  have hn : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4 := by positivity
  unfold unpaid at h
  rw [← selected_price] at h
  unfold denominatorSurplus
  linarith only [h,hn,signed_full_credit,mul_le_mul_of_nonneg_left selected_bound hn]

set_option maxHeartbeats 1600000 in
-- Normalize the two period factors and finite weighted sums.
theorem endpoint_of_square (h : otherSquare ≤ 0.000850908078) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  have hq := joint_signed.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
  have hs := mul_nonneg (sq_nonneg vacuum) (loss_nonneg 0.401)
  have hr : (taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) *
      sliceTotal ^ 2 ≤ 0 := by
    linarith only [hq,hs,surplus_nonneg,sq_nonneg (secondForm * sliceTotal / firstForm - firstForm)]
  have ha := sub_nonpos.mp (nonpos_of_mul_nonpos_left hr
    (pow_pos (show 0 < sliceTotal from common_probability.1) 2))
  have hh := (taylorTotal_error
    (show |(endpoint : ℝ)| ≤ 1/2 by norm_num [endpoint]) (boxHalf4D 2)).1
  rw [show (12223/25000 : ℝ) = (endpoint : ℝ) by norm_num [endpoint]]
  refine (pow_le_pow_left₀ hh.le ha 2).trans ?_
  rw [mul_pow,full_sq]
  exact mul_le_mul_of_nonneg_right (by norm_num) full_pos.le

open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open private cInt cont_pair_on density_nn oneSpin
  assignmentWeight_nn physical_col continuous_variance read_eq mixed_row_ct
  read_sum fluctuation_cost rootDensity_sq fluctuation block_join averaged_read
  physical_ct fluctuation_ct rootDensity from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

private lemma den_ct : Continuous density := sp_ct.1.div_const _
private lemma constant_free {n : Pattern} (hn : n ≠ 0) (X : Ω) :
    readBlock (fun _ ↦ 1) n X = 0 := by
  have h := block_join n 0 X 1
  have hz (U : Ω) : blockKernel 0 U 1 = 1 := by simp [blockKernel,oneSpin,spinChar_zero]
  simpa only [Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D.joinSlabs,
    hz,ite_eq_right hn,readBlock] using h

/-- The raw reference mean of a nonzero projected assignment is zero.
There is no assertion here about its interacting mean. -/
theorem physical_haar_zero {n : Pattern} (hn : n ≠ 0) (Y : Ω) :
    (∫ V, physicalBlock n Y V ∂μ₃) = 0 := by
  have h := averaged_read n Y (f := fun _ ↦ 1) continuous_const
  simpa only [mul_one, constant_free hn, integral_zero] using h

/-! ### The unrestricted tail, with the actual common density -/

open private expSpatial plane_pos level_zero from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private split_amount from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (sqChar continuous_sqChar card_plaquettes_side_four walkFam)
open Aperanton.BallotMomentsOfSU2 (tiltPoly tiltPoly_nonneg)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.BondMoveDecimation4D (tempW tempPlane)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf)
local notation "χ₁" => charPlaq SU2Group su2FundRep

private lemma raw_zero (p : Plaquette3D Λ) : (∫ X, sqChar p X ∂μ₃) = 0 := by
  have hn : walkPattern (Sum.inl p) ≠ 0 := by
    intro h
    have hl := labelDegree_walk (Sum.inl p)
    rw [h] at hl
    simp [labelDegree] at hl
  change (∫ X, walkFam (Sum.inl p) X ∂μ₃) = 0
  by_contra ha
  apply ha
  refine Eq.trans ?_ (show (∫ _X : Ω, (0:ℝ) ∂μ₃) = 0 by simp)
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  have h := physical_haar_zero hn X
  simp_rw [physicalBlock_walk, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_right ha

set_option maxHeartbeats 2000000 in
-- Compare the spatial partition to its exponential with its absolute error.
theorem spatial_lower : (1 : ℝ) ≤ 1.0000002 * sliceTotal := by
  let a : Plaquette3D Λ → Ω → ℝ := fun p X ↦ endpoint * sqChar p X
  have ha (p : Plaquette3D Λ) : Continuous (a p) := continuous_const.mul (continuous_sqChar p)
  have hz : (∫ X, (∑ p, a p X) + 1 ∂μ₃) = (1 : ℝ) := by
    rw [integral_add (integrable_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))) (integrable_const _),
      integral_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))]
    simp [a, integral_const_mul, raw_zero]
  rw [← hz, sliceTotal, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))).add
    (integrable_const _)) ((cInt μ₃ sp_ct.1).const_mul _) fun X ↦ ?_
  refine (Real.add_one_le_exp _).trans ?_
  rw [Real.exp_sum]
  exact (compare_sp X).2.2

set_option maxHeartbeats 1200000 in
-- Collect the rational bounds for all thirteen spin coefficients.
private lemma factor_cap (g : SU2Group) :
    faceTwelve (endpoint * χ₁ g) ≤ (2.66 : ℝ) := by
  have ht : |χ₁ g| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
  have hb : |(endpoint : ℝ) * χ₁ g| ≤ 0.97784 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num [endpoint])
  refine le_trans (b := faceTwelve 0.97784) ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
    exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb _)
  · norm_num [faceTwelve, Finset.sum_range_succ, Nat.factorial]

theorem spatial_density_cap (X : Ω) : density X ≤ 1.0000002 * 2.66 ^ 192 := by
  have h : spatial X ≤ 2.66 ^ 192 := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun p : Plaquette3D Λ ↦ faceTwelve (endpoint * sqChar p X))
      (g := fun _ ↦ (2.66 : ℝ)) (fun p _ ↦ (plane_pos (tempPlane 0)
        (plaquetteHolonomy3D X p)).le) (fun p _ ↦ factor_cap (plaquetteHolonomy3D X p))).trans ?_
    rw [Finset.prod_const, Finset.card_univ, card_plaquettes_side_four]
  apply (div_le_iff₀ common_probability.1).mpr
  refine h.trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (by positivity) spatial_lower

private lemma nlinks : Fintype.card (Link3D Λ) = 192 := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp [ZMod.card]

open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (far far_ne_of_two_le atS card_atS_le)
open Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D (abs_integral_prod_le)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
open Aperanton.BallotMomentsOfSU2 (tiltB abs_tiltB_le ballot)

local notation "μ₀" => probHaar SU2Group

set_option maxHeartbeats 2600000 in
-- Integrate a sixth power of the unshifted polynomial on one Haar link.
private lemma sixth_price :
    (∫ g, |faceTwelve (endpoint * χ₁ g)| ^ 6 ∂μ₀) ≤ (18.7 : ℝ) := by
  have hb := abs_tiltB_le 0 (K := 16) (κ := 6 * (endpoint : ℝ))
    (κ' := 6 * (endpoint : ℝ)) (by norm_num [endpoint]) le_rfl (by norm_num [endpoint])
  have h₀ : tiltB 0 (6 * (endpoint : ℝ)) ≤ 18.68 := by
    refine (le_abs_self _).trans (hb.trans ?_)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, show ballot 14 0 = 429 by decide,
      show ballot 15 0 = 0 by decide, Nat.factorial]
  simp only [tiltB,spinChar_zero,mul_one] at h₀
  have he : Real.exp (6 * (1/1000000000)) ≤ 1.00001 := by
    have h := (abs_le.mp (Real.exp_bound
      (by norm_num : |(6 : ℝ) * (1/1000000000)| ≤ 1) (by decide : 0 < 1))).2
    norm_num at h
    linarith
  have hc : Continuous (fun g ↦ Real.exp (6 * (endpoint : ℝ) * χ₁ g)) :=
    (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)).rexp
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    ((cInt μ₀ hc).const_mul (1.00001 : ℝ)) (Filter.Eventually.of_forall fun g ↦ ?_)).trans ?_
  · have ht : |χ₁ g| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
    have h := faceTwelve_bound (x := endpoint * χ₁ g) (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num [endpoint]))
    rw [abs_of_pos h.1]
    refine (pow_le_pow_left₀ h.1.le h.2.2 6).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      ← mul_assoc (6 : ℝ) (endpoint : ℝ)]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  · rw [integral_const_mul]
    linarith only [h₀]

set_option maxHeartbeats 2000000 in
-- The six incidences are at gauge sites, even for a bond across the seam.
private lemma gauge_price (X : Ω) :
    layerOf SU2Group Λ endpointPlane X X ≤ 18.7^32 := by
  let F (e : Link3D Λ) (g : Site3D Λ → SU2Group) :=
    faceTwelve (endpoint * χ₁ (g e.1 * X e * (g (far e))⁻¹ * (X e)⁻¹))
  let S (e : Link3D Λ) : Finset (Site3D Λ) := {e.1,far e}
  have hc (e : Link3D Λ) : Continuous (F e) := by
    have h : Continuous (fun g : Site3D Λ → SU2Group ↦
        χ₁ (g e.1 * X e * (g (far e))⁻¹ * (X e)⁻¹)) :=
      (continuous_charPlaq SU2Group su2FundRep).comp
        ((((continuous_apply e.1).mul continuous_const).mul
          (continuous_apply (far e)).inv).mul continuous_const)
    unfold F faceTwelve
    exact continuous_finsetSum _ fun _ _ ↦ ((continuous_const.mul h).pow _).div_const _
  have hd (e : Link3D Λ) (g h : Site3D Λ → SU2Group) (he : ∀ i ∈ S e, g i = h i) :
      F e g = F e h := by
    simp only [F, he e.1 (by simp [S]), he (far e) (by simp [S])]
  have hk (i : Site3D Λ) : (Finset.univ.filter (fun e ↦ i ∈ S e)).card ≤ 6 := by
    simpa only [atS, S, Finset.mem_insert, Finset.mem_singleton, eq_comm] using
      card_atS_le Finset.univ i
  let J := ∫ g, |faceTwelve (endpoint * χ₁ g)| ^ 6 ∂μ₀
  have hi (e : Link3D Λ) :
      (∫ g, |F e g| ^ 6 ∂(Measure.pi fun _ : Site3D Λ ↦ μ₀)) = J := by
    have hh : Continuous (fun g ↦ |F e g| ^ 6) := (hc e).abs.pow 6
    rw [integral_eq_integral_integral_update μ₀ e.1 hh.measurable (cInt _ hh)]
    have hz (g : Site3D Λ → SU2Group) :
        (∫ z, |F e (Function.update g e.1 z)| ^ 6 ∂μ₀) = J := by
      unfold J
      rw [← integral_mul_right_eq_self (μ := μ₀)
        (fun z ↦ |faceTwelve (endpoint * χ₁ z)| ^ 6) (X e * (g (far e))⁻¹ * (X e)⁻¹)]
      simp only [F, Function.update_self, Function.update_of_ne
        (far_ne_of_two_le (show ∀ a, 2 ≤ (Λ : Fin 3 → ℕ) a by intro a; norm_num) e),
        mul_assoc]
    simp_rw [hz]
    simp
  have h := abs_integral_prod_le μ₀ Finset.univ S (f := F) (fun e _ ↦ (hc e).measurable)
    (fun e _ ↦ hd e) (m := 6) (by decide) hk (fun e _ ↦ cInt _ ((hc e).abs.pow 6))
  simp_rw [hi, Finset.prod_const, Finset.card_univ, nlinks, one_div] at h
  have hn : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  rw [show 192 = 6 * 32 by decide,pow_mul,Real.rpow_inv_natCast_pow hn (by decide)] at h
  exact ((le_abs_self _).trans h).trans (pow_le_pow_left₀ hn sixth_price 32)

set_option maxHeartbeats 1900000 in
-- Normalize the integrated temporal diagonal by its true vacuum value.
theorem diagonal_cap (X : Ω) :
    (∑ m : Pattern, assignmentWeight m * physicalBlock m X X) ≤
      (18.7 : ℝ)^32 / 1.12^192 := by
  have hv : 1.12^192 ≤ vacuum := by
    rw [vacuum, ← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, Nat.factorial]
  have h := gauge_price X
  rw [all_physical_spins] at h
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hv ?_).trans h
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (assignmentWeight_nn m) ?_
  rw [← physical_reproduces]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
private lemma trace_le (m : Pattern) :
    actualTrace m ≤ ∫ X, density X * (assignmentWeight m * physicalBlock m X X) ∂μ₃ := by
  have hc : Continuous (fun p : Ω × Ω ↦ density p.2 * physicalBlock m p.1 p.2 ^ 2) :=
    (den_ct.comp continuous_snd).mul ((physical_ct m).pow 2)
  have hv : (∫ Z, sliceVariance (physicalBlock m Z) ∂μ₃) ≤
      ∫ Z, ∫ X, density X * physicalBlock m Z X ^ 2 ∂μ₃ ∂μ₃ :=
    integral_mono (cInt μ₃ (continuous_variance m))
      (cInt μ₃ (continuous_integral_compact μ₃
        (fun Z X ↦ density X * physicalBlock m Z X ^ 2) hc))
      (fun _ ↦ sub_le_self _ (sq_nonneg _))
  rw [integral_integral_swap (f := fun Z X ↦ density X * physicalBlock m Z X ^ 2)
    (cInt ((μ₃).prod μ₃) hc)] at hv
  refine (mul_le_mul_of_nonneg_left hv (assignmentWeight_nn m)).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  change assignmentWeight m * (∫ Z, density X * physicalBlock m Z X ^ 2 ∂μ₃) =
    density X * (assignmentWeight m * physicalBlock m X X)
  rw [integral_const_mul]
  simp_rw [sq]
  rw [physical_reproduces,mul_left_comm]

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
theorem trace_cap :
    (∑ m : Pattern, actualTrace m) ≤ (18.7 : ℝ)^32 / 1.12^192 := by
  refine (Finset.sum_le_sum fun m _ ↦ trace_le m).trans ?_
  have hp (m : Pattern) : Continuous (fun X : Ω ↦ physicalBlock m X X) := by
    exact cont_pair_on (physicalBlock m) (physical_ct m) (fun X : Ω ↦ X) (fun X ↦ X)
      continuous_id continuous_id
  have hc (m : Pattern) : Continuous (fun X ↦ density X *
      (assignmentWeight m * physicalBlock m X X)) := by
    exact den_ct.mul (continuous_const.mul (hp m))
  rw [← integral_finsetSum _ (fun m _ ↦ cInt μ₃ (hc m))]
  refine (integral_mono (integrable_finsetSum _ (fun m _ ↦ cInt μ₃ (hc m)))
    ((cInt μ₃ den_ct).mul_const ((18.7 : ℝ)^32 / 1.12^192)) (fun X ↦ ?_)).trans ?_
  · change (∑ m : Pattern, density X * (assignmentWeight m * physicalBlock m X X)) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (diagonal_cap X) (density_nn X)
  · rw [integral_mul_const,common_probability.2,one_mul]

set_option maxHeartbeats 1400000 in
-- Bring the unweighted projection estimate back to the interacting source.
private lemma density_bessel {f : Ω → ℝ} (hf : Continuous f) (S : Finset Pattern)
    {d : ℝ} (hd : ∀ X, density X ≤ d) :
    ∑ n ∈ S, mixedRow f n ≤ sliceVariance f * d := by
  have hg : Continuous (source f) := den_ct.mul (hf.sub continuous_const)
  simp_rw [read_eq hf]
  refine (read_sum hg S).trans ?_
  rw [← fluctuation_cost hf, ← integral_mul_const]
  refine integral_mono (cInt μ₃ (hg.pow 2))
    ((cInt μ₃ ((fluctuation_ct hf).mul (fluctuation_ct hf))).mul_const _) fun X ↦ ?_
  have he : source f X ^ 2 = fluctuation f X * fluctuation f X * density X := by
    rw [← sq (fluctuation f X)]
    unfold source fluctuation
    rw [mul_comm (∫ V, density V * f V ∂μ₃) (rootDensity X), ← mul_sub,
      mul_pow (rootDensity X), rootDensity_sq]
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_left (hd X) (mul_self_nonneg _))

set_option maxHeartbeats 1400000 in
-- Use the density square only after integrating the feature diagonal.
/-- The first sector carries its centered trace. In the second slot the
Bessel inequality acts on the entire centered density times the test. -/
theorem density_row (m : Pattern) (S : Finset Pattern)
    {d r : ℝ} (hd : ∀ X, density X ≤ d) (hr : 0 ≤ r)
    (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    ∑ n ∈ S, actualCell m n ≤ actualTrace m * (r * d) := by
  have h (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [actualTrace, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ h n), ← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ h n))
    ((cInt μ₃ (continuous_variance m)).mul_const _) fun Z ↦ ?_
  have hf := physical_col m Z
  calc
    _ ≤ ∑ n ∈ S, r * mixedRow (physicalBlock m Z) n := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hw n hn) ?_
      rw [read_eq hf]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    _ = r * (∑ n ∈ S, mixedRow (physicalBlock m Z) n) := (Finset.mul_sum _ _ _).symm
    _ ≤ r * (sliceVariance (physicalBlock m Z) * d) :=
      mul_le_mul_of_nonneg_left (density_bessel hf S hd) hr
    _ = _ := by ring

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
theorem repeat_cap (N : ℕ) (n : Pattern) (hn : N ≤ labelDegree n) :
    assignmentWeight n ≤ 0.23527^N * (17/25)^ (N - 192) := by
  have h (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  have he : N - 192 ≤ ∑ e, ((n e : ℕ) - 1) := by
    have h₁ : labelDegree n ≤ ∑ e, ((n e : ℕ) - 1 + 1) :=
      Finset.sum_le_sum fun e _ ↦ by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nlinks, smul_eq_mul,
      mul_one] at h₁
    omega
  refine (Finset.prod_le_prod₀ (fun e _ ↦ h (n e)) (fun e _ ↦ eigen_repeated (n e))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity) (by positivity)

set_option maxHeartbeats 2200000 in
-- Combine the two ordered rectangles at a common degree threshold.
/-- Both mixed orders and the high-high square on the complete interacting law. -/
theorem both_high (N : ℕ) (hN : 6 ≤ N) :
    upperCharge N ≤ 2 * ((18.7^32 / 1.12^192) *
      ((0.23527^N * (17/25)^(N - 192)) * (1.0000002 * 2.66^192))) := by
  have h : pairAmount Finset.univ (upperList N) ≤
      (∑ m : Pattern, actualTrace m) *
        ((0.23527^N * (17/25)^(N - 192)) * (1.0000002 * 2.66^192)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ density_row m (upperList N) spatial_density_cap
      (by positivity) (fun n hn ↦ repeat_cap N n (Finset.mem_filter.mp hn).2.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right trace_cap (by positivity))) (by norm_num))
  rw [split_amount N hN, upperCharge]
  have hp : 0 ≤ pairAmount (upperList N) (upperList N) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  linarith only [hp]

set_option maxHeartbeats 2200000 in
-- The degree and link-count powers are evaluated as exact rational numbers.
theorem tail194 : upperCharge 194 ≤ 0.000000001 := by
  refine (both_high 194 (by norm_num)).trans ?_
  norm_num



set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
/-- The square outside the four-walk list splits without a second copy of its diagonal. -/
theorem outside_cut (N : ℕ) (hN : 6 ≤ N) :
    otherSquare = pairAmount (middleList N) (middleList N) +
        2 * pairAmount (middleList N) (upperList N) + pairAmount (upperList N) (upperList N) := by
  have hu := unpaid_pairs_split N hN
  rw [partition,middleCharge,upperCharge] at hu
  have hs : mixed + pairAmount fourList fourList = pairAmount Finset.univ fourList := by
    unfold mixed outside pairAmount
    exact Finset.sum_sdiff (Finset.subset_univ _)
  rw [split_amount N hN, pair_swap (middleList N) fourList, pair_swap (upperList N) fourList] at hs
  linarith only [hu,hs]

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
theorem outside_from_cut (N : ℕ) (hN : 6 ≤ N) :
    otherSquare ≤ pairAmount (middleList N) (middleList N) + upperCharge N := by
  rw [outside_cut N hN,upperCharge]
  have hn : 0 ≤ pairAmount fourList (upperList N) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  linarith only [hn]

open Aperanton.WilsonHaarContraction4D.SixEightExchange (reduced retained_exact)

def band : Finset (Pattern × Pattern) := reduced (middleList 194 ×ˢ middleList 194)

def bandPrice : ℝ := ∑ p ∈ band, actualCell p.1 p.2

theorem outside_high_paid : otherSquare ≤ bandPrice + 0.000000001 := by
  unfold bandPrice band
  rw [← retained_exact,Finset.sum_product]
  exact (outside_from_cut 194 (by norm_num)).trans (add_le_add le_rfl tail194)

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
theorem joint_after_tail :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (bandPrice - 0.000850907078) := by
  refine joint_signed.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [outside_high_paid]

set_option maxHeartbeats 1900000 in
-- Keep all 192 labels and the full slice normalization through the finite sums.
theorem endpoint_of_band (h : bandPrice ≤ 0.000850907078) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) :=
  endpoint_of_square (by linarith only [h,outside_high_paid])

end
end Aperanton.WilsonHaarContraction4D.JointTransfer
