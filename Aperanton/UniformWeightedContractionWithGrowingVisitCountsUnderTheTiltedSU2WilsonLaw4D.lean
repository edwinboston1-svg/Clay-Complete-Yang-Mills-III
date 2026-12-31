/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.RepeatedVisitsInTheSignedDerivativeOfTheSU2WilsonMove4D
import Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D
import Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D
import Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D
import Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D

/-!
# Weighted conditional derivatives at arbitrary Wilson tilts

The coupling of a face is β(1 + t q), with q = 3 on the coarse planes
and q = -1 elsewhere. For a trace closed by a continuous field, the
derivative is taken with that field held fixed. The factor (1 - t)^2
multiplies each derivative. At t = 1 this product is zero.

The one-link estimate uses the tilted staple and the same tilt at half
coupling. Closed unit tiles preserve the charges. The chessboard estimate
therefore applies to the actual tilted measure, including t = 1. The
configuration-independent normalization is canceled in avg_gibbs.

The large-coupling threshold in gibbs_product_rate precedes the visit
bound D. The condition is D + 1 ≤ allowance β, where allowance tends to
infinity. Each visit counts in the exponent. The last two results sum
products on test paths. No path representation of a propagated hit is
assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonTiltedResponse

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (ymExpect4D_sum ymExpect4D_const)
open Aperanton.BondMoveDecimation4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul ymExpect4D_add)
open Filter
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy)
open Aperanton.WilsonTraceDerivative
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
  (offPlaneSet OffPlane)
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D
open Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.PlaquetteChessboard4D Aperanton.WeakCouplingFloor4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.Klitys
local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] {β t : ℝ}
local notation "X" => (Link4D N → G)

open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.LinkForceSchwingerDyson4D (mem_linkStaplePlaquettes_iff)
open Aperanton.LatticeStressSliceAndWard4D (linkStaplePlaquettes)
open Aperanton.OneLinkDobrushinColdWindow4D (plaquetteHolonomy4D_update_of_not_mem)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.WilsonTraceDerivative
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy)

/-- The quaternion sum of the staples allows arbitrary real plaquette weights,
including weights that vanish or change sign. -/
theorem weighted_pole (hN : ∀ i, 2 ≤ N i) (e : Link4D N) (U : X) (a : Plaquette4D N → ℝ) :
    ∃ (r : ℝ) (v : G), 0 ≤ r ∧ ∀ g : G,
      (∑ p ∈ linkStaplePlaquettes N e,
        a p * χ (plaquetteHolonomy4D (Function.update U e g) p)) = r * χ (v * g) := by
  have hex : ∀ p ∈ linkStaplePlaquettes N e, ∃ u : G, ∀ g : G,
      χ (plaquetteHolonomy4D (Function.update U e g) p) = χ (u * g) :=
    fun p hp ↦ exists_staple_member hN chi_conj_all chi_inv_all
      ((mem_linkStaplePlaquettes_iff e p).mp hp) U
  choose! u hu using hex
  have hQ : QShape (∑ p ∈ linkStaplePlaquettes N e, (a p : ℂ) • su2FundRep.ρ (u p)) :=
    qShape_sum _ _ fun p _ ↦ qShape_smul (qShape_rho _) _
  obtain ⟨r,v,hr,_,hM⟩ := exists_polar hQ
  refine ⟨r,v,hr,fun g ↦ ?_⟩
  rw [← pr_rho, ← pr_smul, ← hM, pr_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hu p hp g, pr_smul, pr_rho]

/-- For fixed tilt the weighted incident energy and the actual normalized
conditional density have the same pole at every coupling, even at radius zero. -/
theorem tilted_pole (hn : ∀ i, N i = 2 * M i) (e : Link4D N) (U : X) (t : ℝ) :
    ∃ (r : ℝ) (v : G), 0 ≤ r ∧
      (∀ g : G, (∑ p ∈ linkStaplePlaquettes N e,
        (1 + t * charge p) * χ (plaquetteHolonomy4D (Function.update U e g) p)) =
          r * χ (v * g)) ∧
      ∀ β : ℝ, moving β e U (moveEnergy M χ β) t = shifted (β * r) v := by
  have hN (i : Fin 4) : 2 ≤ N i := by
    rw [hn i]
    have := NeZero.pos (M i)
    omega
  obtain ⟨r,v,hr,hp⟩ := weighted_pole hN e U (fun p ↦ 1 + t * charge p)
  refine ⟨r,v,hr,hp,fun β ↦ ?_⟩
  let f (V : X) (p : Plaquette4D N) := (1 + t * charge p) * χ (plaquetteHolonomy4D V p)
  let R := ∑ p ∈ univ \ linkStaplePlaquettes N e, f U p
  have hsplit (g : G) : (∑ p, f (Function.update U e g) p) = R + r * χ (v * g) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (linkStaplePlaquettes N e))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p h ↦ ?_) (hp g)
    have h₀ := mt (mem_linkStaplePlaquettes_iff e p).mpr (mem_sdiff.mp h).2
    unfold f
    rw [plaquetteHolonomy4D_update_of_not_mem U h₀]
  have hfull (V : X) : Real.exp (t * moveEnergy M χ β V) * wilsonBoltzmann4D χ β V =
      Real.exp (β * ∑ p, f V p) := by
    rw [move_sum hn, Aperanton.Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add]
    congr 1
    unfold Aperanton.Klitys.plaqSum
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold f face; ring
  have hw (g : G) : Real.exp (t * moveEnergy M χ β (Function.update U e g)) *
      wilsonBoltzmann4D χ β (Function.update U e g) =
        Real.exp (β * R) * weight (β * r) (v * g) := by
    rw [hfull, hsplit, mul_add, Real.exp_add, ← mul_assoc, weight]
  funext g
  unfold moving Aperanton.Measure.cond Aperanton.Measure.zsite
  simp_rw [hw]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne', integral_mul_left_eq_self]
  rfl

open Aperanton.Klitys (continuous_plaqSum)
open Aperanton.BondMoveDecimation4D
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.LatticeStressSliceAndWard4D (card_linkStaplePlaquettes)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D (Density)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (continuous_moveEnergy)
open Aperanton.WilsonConditionalResponse (centered)
open private moving_eq law_density from
  Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D
open private half_total from
  Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D

/-- The plaquette deficit multiplied by its actual tilted coupling. -/
def price (β t : ℝ) (p : Plaquette4D N) (U : X) : ℝ :=
  β * (1 + t * charge p) * (2 - χ (plaquetteHolonomy4D U p))

def linkCost (β t : ℝ) (e : Link4D N) (U : X) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e, price β t p U

theorem weight_floor (ht : 0 ≤ t) (p : Plaquette4D N) : 1 - t ≤ 1 + t * charge p := by
  unfold charge
  split <;> linarith

theorem price_nonneg (ht : t ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) (p : Plaquette4D N) (U : X) :
    0 ≤ price β t p U :=
  mul_nonneg (mul_nonneg hβ ((sub_nonneg.mpr ht.2).trans (weight_floor ht.1 p)))
    (sub_nonneg.mpr ((le_abs_self _).trans (su2_abs_charPlaq_le_two _)))

theorem linkCost_nonneg (ht : t ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) (e : Link4D N) (U : X) :
    0 ≤ linkCost β t e U :=
  Finset.sum_nonneg fun p _ ↦ price_nonneg ht hβ p U

theorem price_cont (β t : ℝ) (p : Plaquette4D N) : Continuous (price β t p) :=
  continuous_const.mul (continuous_const.sub
    (continuous_chi.comp (continuous_plaquetteHolonomy4D G p)))

theorem linkCost_cont (β t : ℝ) (e : Link4D N) : Continuous (linkCost β t e) :=
  continuous_finsetSum _ fun p _ ↦ price_cont β t p

private lemma cost_split (β t : ℝ) (e : Link4D N) (U : X) :
    linkCost β t e U = β * ((∑ p ∈ linkStaplePlaquettes N e, (1 + t * charge p) * 2) -
      ∑ p ∈ linkStaplePlaquettes N e, (1 + t * charge p) * χ (plaquetteHolonomy4D U p)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by unfold price; ring

theorem tilted_density (_hn : ∀ i, N i = 2 * M i) (β t : ℝ) (e : Link4D N) (U : X) :
    Density (moving β e U (moveEnergy M χ β) t) := by
  have hc : Continuous (moveEnergy M χ β : X → ℝ) := continuous_moveEnergy continuous_chi β
  have hu : Continuous (fun g : G ↦ Function.update U e g) :=
    continuous_const.update e continuous_id
  rw [moving_eq]
  exact law_density (continuous_const.mul ((continuous_plaqSum continuous_chi).comp hu))
    (hc.comp hu) t

/-- Half the change in the incident cost can be put in the exponential
by halving the coupling with the tilt held fixed. -/
theorem half_tilt (hn : ∀ i, N i = 2 * M i) (_ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 0 ≤ β) (e : Link4D N) (U : X) (g : G) :
    moving β e U (moveEnergy M χ β) t g *
      Real.exp ((linkCost β t e (Function.update U e g) - linkCost β t e U) / 2) ≤
        4 * moving (β / 2) e U (moveEnergy M χ (β / 2)) t g := by
  obtain ⟨r,v,hr,hp,he⟩ := tilted_pole hn e U t
  let x := β * r
  have hx : 0 ≤ x := mul_nonneg hβ hr
  have hc : x * χ (v * U e) / 2 ≤ x := by
    linarith only [mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (su2_abs_charPlaq_le_two (v * U e))) hx]
  have hd (y : G) : linkCost β t e (Function.update U e y) =
      β * ((∑ p ∈ linkStaplePlaquettes N e, (1 + t * charge p) * 2) - r * χ (v * y)) := by
    rw [cost_split, hp]
  have hd' := hd (U e)
  rw [Function.update_eq_self] at hd'
  rw [hd g, hd', he, he, show β / 2 * r = x / 2 by unfold x; ring]
  unfold shifted weight
  rw [div_mul_eq_mul_div, ← Real.exp_add, ← mul_div_assoc,
    show β * r * χ (v * g) +
      (β * ((∑ p ∈ linkStaplePlaquettes N e, (1 + t * charge p) * 2) - r * χ (v * g)) -
      β * ((∑ p ∈ linkStaplePlaquettes N e, (1 + t * charge p) * 2) - r * χ (v * U e))) / 2 =
        x / 2 * χ (v * g) + x * χ (v * U e) / 2 by unfold x; ring,
    Real.exp_add, div_le_div_iff₀ (total_pos _) (total_pos _)]
  have ht := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc)
    (total_pos (x/2)).le).trans (half_total x hx)
  change _ ≤ _ * total x
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (x / 2 * χ (v * g))).le]

private lemma variance_eq {f : G → ℝ} (hf : Density f) (w : G) :
    (∫ g, f g * centered f w g ^ 2 ∂μH) = 1 + second f w - first f w ^ 2 := by
  let a := first f w
  have ha : Integrable (fun g ↦ f g * adj (w * g)) μH :=
    integrable_haar (hf.cont.mul (adj_cont.comp (continuous_const_mul w)))
  have hb : Integrable (fun g ↦ f g * χ (w * g)) μH :=
    integrable_haar (hf.cont.mul (continuous_chi.comp (continuous_const_mul w)))
  have hc := (integrable_haar hf.cont).const_mul (1 + a ^ 2)
  have h (g : G) : f g * centered f w g ^ 2 =
      f g * adj (w * g) - (2 * a) * (f g * χ (w * g)) + (1 + a ^ 2) * f g := by
    unfold centered adj a
    ring
  simp_rw [h]
  have hab : Integrable (fun g ↦ f g * adj (w * g) -
      (2 * a) * (f g * χ (w * g))) μH := ha.sub (hb.const_mul (2 * a))
  rw [integral_add hab hc, integral_sub ha (hb.const_mul (2 * a)),
    integral_const_mul, integral_const_mul, hf.one]
  change second f w - 2 * a * a + (1 + a ^ 2) * 1 = 1 + second f w - a ^ 2
  ring

private lemma shifted_estimate {f : G → ℝ} (hf : Density f) {r : ℝ} {v : G}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (he : f = shifted (β * r) v) (w : G) :
    let R := β / 2 * (∫ g, f g * centered f w g ^ 2 ∂μH)
    0 ≤ R ∧ R ≤ β / 2 ∧ 2 * r * R ≤ 2 := by
  intro R
  let z := 2 * (β * r)
  have hz : 0 ≤ z := by unfold z; positivity
  have hq := vq_pos z
  obtain ⟨h1, _, h2, _⟩ := normalised_bounds hz
  have hm : vm z ≤ 1 := by nlinarith only [h1, hq, sq_nonneg (vm z - 1)]
  have hv : R =
      β / 2 * (4 * vq z + (1 - 4 * vq z - vm z ^ 2) * χ (w * v⁻¹) ^ 2) := by
    have h := shifted_pair (β * r) v
    rw [show R = β / 2 * (∫ g, f g * centered f w g ^ 2 ∂μH) from rfl,
      variance_eq hf, he, h.one, h.two, spin_one_exact, spin_two_exact, adj]
    unfold vm vq z
    ring
  have hh := sq_le_sq.mpr ((su2_abs_charPlaq_le_two (w * v⁻¹)).trans (le_abs_self _))
  have h0 : 0 ≤ R := by
    rw [hv]
    apply mul_nonneg (by positivity)
    linarith only [h1, mul_le_mul_of_nonpos_left hh h2]
  have hx : R ≤ β / 2 * (4 * vq z) := by
    rw [hv]
    exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _))) (by positivity)
  have hxr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * r by positivity)
  rw [vm_eq] at hm
  unfold z at hxr hm
  have hu : 2 * r * R ≤ 2 := by linarith only [hm, hxr]
  exact ⟨h0, hx.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [vq_le z])), hu⟩

private lemma response_scalar {D r R a k : ℝ} (hk : 1 ≤ k) (hb : β = k ^ 4)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ D) (hc : 12 * a * β ≤ 2 * r * β + D)
    (hr : 0 ≤ R) (hx : R ≤ β / 2) (hu : 2 * r * R ≤ 2) :
    a ^ 2 * R ≤ Real.exp (D / k) := by
  have hk₀ : 0 < k := by linarith
  have hβ : 0 < β := by rw [hb]; positivity
  by_cases hh : 6 * a ≤ 2 * r
  · refine le_trans (b := 1) ?_ (Real.one_le_exp (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hh hr, hu,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha ha') hr]
  · have hh' : a * k ^ 2 ≤ D / k := by
      apply (le_div_iff₀ hk₀).mpr
      have hi := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hk (by decide : 3 ≤ 4)) ha
      rw [← hb] at hi
      linarith only [hi, hc, mul_le_mul_of_nonneg_right (not_le.mp hh).le hβ.le,
        mul_nonneg ha hβ.le]
    have hu' := Real.pow_div_factorial_le_exp (D / k) (by positivity) 2
    norm_num at hu'
    have hx' := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
    rw [hb] at hx'
    linarith only [hu', hx', pow_le_pow_left₀ (by positivity) hh' 2]

/-- The square of the minimum weight controls the conditional variance
uniformly over the full segment, including its degenerate endpoint. -/
theorem tilt_response (hn : ∀ i, N i = 2 * M i) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {k : ℝ} (hk : 1 ≤ k) (hb : β = k ^ 4) (e : Link4D N) (U : X) (w : G) :
    (1 - t) ^ 2 * (β / 2 * ∫ g, moving β e U (moveEnergy M χ β) t g *
      centered (moving β e U (moveEnergy M χ β) t) w g ^ 2 ∂μH) ≤
        Real.exp (linkCost β t e U / k) := by
  have hβ : 0 ≤ β := by rw [hb]; positivity
  have hN (i : Fin 4) : 2 ≤ N i := by
    rw [hn i]
    have := NeZero.pos (M i)
    omega
  obtain ⟨r,v,hr,hp,he⟩ := tilted_pole hn e U t
  obtain ⟨h₀,hx,hu⟩ := shifted_estimate (tilted_density hn β t e U) hβ hr (he β) w
  refine response_scalar hk hb (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
    (linkCost_nonneg ht hβ e U) ?_ h₀ hx hu
  have hf := Finset.sum_le_sum (s := linkStaplePlaquettes N e) fun p _ ↦
    mul_le_mul_of_nonneg_right (weight_floor ht.1 p) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Finset.sum_const, card_linkStaplePlaquettes hN e, nsmul_eq_mul, Nat.cast_ofNat] at hf
  have hs := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (su2_abs_charPlaq_le_two (v * U e))) hr
  have he' := hp (U e)
  rw [Function.update_eq_self] at he'
  rw [cost_split, he']
  linarith only [mul_le_mul_of_nonneg_left hf hβ, mul_le_mul_of_nonneg_left hs hβ]

open private centered_zero law_pos from
  Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D
open private second_price from
  Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D

set_option maxHeartbeats 800000 in
-- The integral comparison expands the two conditional densities and both tilt factors.
/-- The floor of the plaquette coefficients is used twice. It scales the
centered trace in the variance estimate and the ordinary plaquette deficit
in the exponential estimate. Both steps allow a zero floor. -/
theorem tilt_impact (hn : ∀ i, N i = 2 * M i) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {k : ℝ} (hk : 1 ≤ k) (hb : β = k ^ 4) (e : Link4D N) (U : X) (w : G)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) :
    k * |(1 - t) ^ 2 * drift (moving β e U (moveEnergy M χ β) t) w
        (fun g ↦ face β p (Function.update U e g))| ≤
      18 * Real.exp (linkCost β t e U / k) := by
  have hk₀ : 0 < k := by linarith
  have hβ : 0 ≤ β := by rw [hb]; positivity
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  let f := moving β e U (moveEnergy M χ β) t
  let q := moving (β / 2) e U (moveEnergy M χ (β / 2)) t
  let z (g : G) := β * (1 - t) * (2 - χ (plaquetteHolonomy4D (Function.update U e g) p))
  let c (g : G) := (1 - t) * centered f w g
  let A := Real.exp (linkCost β t e U / k)
  have hf : Density f := tilted_density hn β t e U
  have hq : Density q := tilted_density hn _ t e U
  have hc₀ : Continuous (centered f w) :=
    (continuous_chi.comp (continuous_const_mul w)).sub continuous_const
  have hc : Continuous c := continuous_const.mul hc₀
  have hz : Continuous z := continuous_const.mul (continuous_const.sub
    (continuous_chi.comp ((continuous_plaquetteHolonomy4D G p).comp
      (continuous_const.update e continuous_id))))
  have hd := linkCost_nonneg ht hβ e U
  have hpt (g : G) : k * |f g * c g * z g| ≤
      (β / 2) * (f g * c g ^ 2) + 2 * A * f g + 32 * q g := by
    let V := Function.update U e g
    have h₀ : 0 ≤ 2 - χ (plaquetteHolonomy4D V p) :=
      sub_nonneg.mpr ((le_abs_self _).trans (su2_abs_charPlaq_le_two _))
    have hi : z g ≤ linkCost β t e V :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (weight_floor ht.1 p) hβ) h₀).trans (Finset.single_le_sum
          (f := fun a ↦ price β t a V) (fun a _ ↦ price_nonneg ht hβ a V) hp)
    have hh := second_price hd (show 0 ≤ z g from mul_nonneg (mul_nonneg hβ ha) h₀)
      hi (hf.nn g) (hq.nn g) hk (half_tilt hn ht hβ e U g) (c g)
    rw [← hb] at hh
    exact hh
  have hi₁ : Integrable (fun g ↦ f g * c g ^ 2) μH :=
    integrable_haar (hf.cont.mul (hc.pow 2))
  have hi₂ : Integrable f μH := integrable_haar hf.cont
  have hi₃ : Integrable q μH := integrable_haar hq.cont
  have hi₄ : Integrable (fun g ↦ f g * c g * z g) μH :=
    integrable_haar ((hf.cont.mul hc).mul hz)
  have hs := integral_mono (hi₄.abs.const_mul k)
    (((hi₁.const_mul (β / 2)).add (hi₂.const_mul (2 * A))).add (hi₃.const_mul 32)) hpt
  rw [integral_const_mul, integral_add' ((hi₁.const_mul _).add (hi₂.const_mul _))
    (hi₃.const_mul _), integral_add' (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hf.one, hq.one] at hs
  have he : (1 - t) ^ 2 * drift f w (fun g ↦ face β p (Function.update U e g)) =
      -(∫ g, f g * c g * z g ∂μH) / 2 := by
    have hs' (g : G) : (1 - t) ^ 2 * (f g * centered f w g *
          face β p (Function.update U e g)) =
        ((1 - t) ^ 2 * (2 * β)) * (f g * centered f w g) - f g * c g * z g := by
      unfold c z face
      ring
    rw [drift, ← mul_div_assoc, ← integral_const_mul]
    simp_rw [hs']
    have ib : Integrable (fun g ↦ f g * centered f w g) μH := integrable_haar (hf.cont.mul hc₀)
    rw [integral_sub (ib.const_mul _) hi₄, integral_const_mul, centered_zero hf w]
    ring
  have hr : β / 2 * (∫ g, f g * c g ^ 2 ∂μH) ≤ A := by
    have h (g : G) : f g * c g ^ 2 = (1 - t) ^ 2 * (f g * centered f w g ^ 2) := by
      unfold c
      ring
    simp_rw [h]
    rw [integral_const_mul, mul_left_comm]
    exact tilt_response hn ht hk hb e U w
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  change k * |(1 - t) ^ 2 * drift f w (fun g ↦ face β p (Function.update U e g))| ≤ 18 * A
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hs, hr, hA, mul_le_mul_of_nonneg_left
    (abs_integral_le_integral_abs (μ := μH) (f := fun g ↦ f g * c g * z g)) hk₀.le]

/-- The derivative is taken before multiplication by the squared floor. -/
def weightedDerivative (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β t : ℝ)
    (e : Link4D N) (U : X) (w : G) :=
  (1 - t) ^ 2 * deriv (fun u ↦ first (moving β e U (moveEnergy M χ β) u) w / 2) t

theorem weightedDerivative_cont (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (e : Link4D N)
    {w : X → G} (hw : Continuous w) :
    Continuous (fun U ↦ weightedDerivative M β t e U (w U)) := by
  let f (U : X) := moving β e U (moveEnergy M χ β) t
  let h : X → ℝ := moveEnergy M χ β
  let b (U : X) := β * Aperanton.Klitys.plaqSum χ U
  have hh : Continuous h := continuous_moveEnergy continuous_chi β
  have hb : Continuous b := continuous_const.mul (continuous_plaqSum continuous_chi)
  have hu : Continuous (fun p : X × G ↦ Function.update p.1 e p.2) :=
    continuous_fst.update e continuous_snd
  have hf : Continuous (fun p : X × G ↦ f p.1 p.2) := by
    let W (U : X) (g : G) := Real.exp (b (Function.update U e g) + t * h (Function.update U e g))
    have hW : Continuous (fun p : X × G ↦ W p.1 p.2) :=
      ((hb.comp hu).add (continuous_const.mul (hh.comp hu))).rexp
    have hZ := continuous_integral_compact μH W hW
    have hpos (U : X) : 0 < ∫ g, W U g ∂μH := by
      have hv : Continuous (fun g : G ↦ Function.update U e g) :=
        continuous_const.update e continuous_id
      exact law_pos (hb.comp hv) (hh.comp hv) t
    simp only [f, moving_eq]
    exact hW.div (hZ.comp continuous_fst) (fun p ↦ (hpos p.1).ne')
  have hχ : Continuous (fun p : X × G ↦ χ (w p.1 * p.2)) :=
    continuous_chi.comp ((hw.comp continuous_fst).mul continuous_snd)
  have hd : Continuous (fun U ↦ first (f U) (w U)) :=
    continuous_integral_compact μH _ (hf.mul hχ)
  have hc : Continuous (fun p : X × G ↦ centered (f p.1) (w p.1) p.2) :=
    hχ.sub (hd.comp continuous_fst)
  unfold weightedDerivative
  simp_rw [fun U ↦ (derivative_move hn β e U (w U) t).deriv]
  refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ continuous_const.mul ?_)
  exact (continuous_integral_compact μH
    (fun U g ↦ f U g * centered (f U) (w U) g * face β p (Function.update U e g))
    ((hf.mul hc).mul ((face_cont β p).comp hu))).div_const 2

/-- The signed sum is differentiated at the prescribed tilt under the
corresponding conditional density. -/
theorem weightedDerivative_bound (hn : ∀ i, N i = 2 * M i) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {k : ℝ} (hk : 1 ≤ k) (hb : β = k ^ 4) (e : Link4D N) (U : X) (w : G) :
    k * |weightedDerivative M β t e U w| ≤ 324 * Real.exp (linkCost β t e U / k) := by
  have hN (i : Fin 4) : 2 ≤ N i := by
    rw [hn i]
    have := NeZero.pos (M i)
    omega
  let A := Real.exp (linkCost β t e U / k)
  rw [weightedDerivative, (derivative_move hn β e U w t).deriv, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (by linarith : 0 ≤ k)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ 54 * A) ?_).trans_eq ?_
  · intro p hp
    rw [mul_left_comm ((1 - t) ^ 2) (charge p), abs_mul, mul_left_comm k]
    have hc : |charge p| ≤ 3 := by unfold charge; split <;> norm_num
    exact (mul_le_mul hc (tilt_impact hn ht hk hb e U w hp)
      (mul_nonneg (by linarith) (abs_nonneg _)) (by norm_num)).trans_eq (by unfold A; ring)
  · rw [sum_const, card_linkStaplePlaquettes hN e, nsmul_eq_mul]
    unfold A
    norm_num
    ring

theorem tilt_star_point (hn : ∀ i, N i = 2 * M i) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : 1 ≤ s) (hb : β = (2304 * s) ^ 4) (e : Link4D N) (U : X) (w : G) :
    weightedDerivative M β t e U w ^ 2 ≤ (1 / s) ^ 2 *
      Real.exp (linkCost β t e U / (1152 * s)) := by
  let k := 2304 * s
  have hk : 1 ≤ k := by unfold k; linarith
  have hs' : 0 < s := by linarith
  let y := linkCost β t e U / k
  have h₀ := weightedDerivative_bound hn ht hk hb e U w
  have hm : |weightedDerivative M β t e U w| ≤ 1 / s * Real.exp y := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hs']
    change k * |weightedDerivative M β t e U w| ≤ 324 * Real.exp y at h₀
    unfold k at h₀
    linarith only [h₀, Real.exp_pos y]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add] at hh
  have he : y + y = linkCost β t e U / (1152 * s) := by unfold y k; field_simp; ring
  rwa [he] at hh

def blockCost (β t : ℝ) (U : X) :=
  ∑ p : Plaquette4D N, tileWgt 1 p * price β t p U

def totalCost (β t : ℝ) (U : X) :=
  ∑ p : Plaquette4D N, price β t p U

theorem block_cont (β t : ℝ) : Continuous (blockCost (N := N) β t) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (price_cont β t p)

theorem total_cont (β t : ℝ) : Continuous (totalCost (N := N) β t) :=
  continuous_finsetSum _ fun p _ ↦ price_cont β t p

omit [∀ i, NeZero (N i)] in
private lemma tile_nonneg (p : Plaquette4D N) : 0 ≤ tileWgt 1 p := by
  unfold tileWgt
  refine prod_nonneg fun i _ ↦ ?_
  unfold axisWgt crossWgt
  split_ifs <;> norm_num

theorem block_nonneg (hβ : 0 ≤ β) (ht : t ∈ Set.Icc (0 : ℝ) 1) (U : X) :
    0 ≤ blockCost β t U :=
  sum_nonneg fun p _ ↦ mul_nonneg (tile_nonneg p) (price_nonneg ht hβ p U)

private lemma two (hn : ∀ i, N i = 2 * M i) (i : Fin 4) : 2 ≤ N i := by
  have := hn i
  have := NeZero.pos (M i)
  have := NeZero.pos (N i)
  omega

private lemma tile_one {Q : ℕ} [NeZero Q] (j : ZMod Q) : tileOff Q 1 j = j := by
  simp [tileOff]

private lemma transverse {Q : ℕ} [NeZero Q] (hQ : 2 ∣ Q) (v j : ZMod Q) :
    ((if j.val % 2 = 1 then j + 1 - v else j + v) : ZMod Q).val % 2 = v.val % 2 := by
  have : Fact (1 < Q) := ⟨lt_of_lt_of_le (by decide : 1 < 2)
    (Nat.le_of_dvd (NeZero.pos _) hQ)⟩
  split
  · rw [sub_eq_add_neg, ZMod.val_add, Nat.mod_mod_of_dvd _ hQ, Nat.add_mod,
      ZMod.val_add, Nat.mod_mod_of_dvd _ hQ, ZMod.val_one]
    by_cases hv : v = 0
    · simp only [hv, neg_zero, ZMod.val_zero]
      omega
    · have : NeZero v := ⟨hv⟩
      rw [ZMod.val_neg_of_ne_zero v]
      have := Nat.mod_eq_zero_of_dvd hQ
      have := ZMod.val_lt v
      omega
  · rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hQ]
    omega

private lemma charge_pull (hn : ∀ i, N i = 2 * M i) (j x : Site4D N)
    (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    charge (pullSite 1 j ab x, ab) = charge (x, ab) := by
  have _h := two hn
  have hx (i : Fin 4) (ha : i ≠ ab.1.1) (hb : i ≠ ab.1.2) :
      (pullSite 1 j ab x i).val % 2 = (x i).val % 2 := by
    simp only [pullSite, ha, hb, or_self, false_and, ite_false, sub_zero,
      tileSite, tile_one, Nat.cast_one]
    exact transverse ⟨M i, hn i⟩ _ _
  have he : OffPlane (pullSite 1 j ab x, ab) ↔ OffPlane (x, ab) := by
    constructor
    · rintro ⟨i,ha,hb,h⟩
      exact ⟨i, ha, hb, (hx i ha hb).symm.trans h⟩
    · rintro ⟨i,ha,hb,h⟩
      exact ⟨i, ha, hb, (hx i ha hb).trans h⟩
  simp only [charge, offPlaneSet, mem_filter, mem_univ, true_and, he]

private lemma price_pull (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (U : X)
    (j x : Site4D N) (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    price β t (x, ab) (tilePull 1 j U) = price β t (pullSite 1 j ab x, ab) U := by
  unfold price
  rw [s_holonomy_tilePull chi_conj_all chi_inv_all, charge_pull hn]

theorem price_sum (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (U : X) :
    tileSum G N 1 (blockCost β t) U = totalCost β t U := by
  unfold tileSum blockCost totalCost
  let g (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (x : Site4D N) := price β t (x, ab) U
  calc
    _ = ∑ j : Site4D N, ∑ ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ x : Site4D N,
        tileWgt 1 (x, ab) * g ab (pullSite 1 j ab x) := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact sum_congr rfl fun ab _ ↦ sum_congr rfl fun x _ ↦
        congrArg (tileWgt 1 (x,ab) * ·) (price_pull hn β t U j x ab)
    _ = _ := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm (s := (univ : Finset (Site4D N)))]
      exact sum_congr rfl fun ab _ ↦
        sum_pull_eq (L := 1) (fun i ↦ (Nat.mul_one (N i)).symm) (two hn) ab (g ab)

private lemma block_local (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (U V : X)
    (h : ∀ e, closedTileLink 1 e → U e = V e) : blockCost β t U = blockCost β t V := by
  have hLN := two hn
  unfold blockCost
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h0 : tileWgt 1 p = 0
  · simp only [h0, zero_mul]
  · obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
    have hab' : a < b := hab
    have hne : a ≠ b := ne_of_lt hab'
    have hx : ∀ κ, (x κ).val ≤ 1 := fun κ ↦ (le_of_tileWgt_ne_zero h0 κ).1
    have hxa : (x a).val < 1 := (le_of_tileWgt_ne_zero h0 a).2 (Or.inl rfl)
    have hxb : (x b).val < 1 := (le_of_tileWgt_ne_zero h0 b).2 (Or.inr rfl)
    have hlta : (x a).val + 1 < N a := by
      have := hLN a
      omega
    have hltb : (x b).val + 1 < N b := by
      have := hLN b
      omega
    have hsa : ∀ κ, (shiftSite4D x a κ).val ≤ 1 := by
      intro κ
      unfold shiftSite4D
      by_cases hκ : κ = a
      · rw [hκ, Function.update_self, val_add_one_of_lt hlta]
        omega
      · rw [Function.update_of_ne hκ]
        exact hx κ
    have hsb : ∀ κ, (shiftSite4D x b κ).val ≤ 1 := by
      intro κ
      unfold shiftSite4D
      by_cases hκ : κ = b
      · rw [hκ, Function.update_self, val_add_one_of_lt hltb]
        omega
      · rw [Function.update_of_ne hκ]
        exact hx κ
    have e1 : U (x, a) = V (x, a) := h _ (And.intro hx hxa)
    have e2 : U (shiftSite4D x a, b) = V (shiftSite4D x a, b) := by
      refine h _ (And.intro hsa ?_)
      change (shiftSite4D x a b).val < 1
      unfold shiftSite4D
      rw [Function.update_of_ne hne.symm]
      exact hxb
    have e3 : U (shiftSite4D x b, a) = V (shiftSite4D x b, a) := by
      refine h _ (And.intro hsb ?_)
      change (shiftSite4D x b a).val < 1
      unfold shiftSite4D
      rw [Function.update_of_ne hne]
      exact hxa
    have e4 : U (x, b) = V (x, b) := h _ (And.intro hx hxb)
    unfold price
    rw [plaquetteHolonomy4D_mk U x hab', plaquetteHolonomy4D_mk V x hab', e1, e2, e3, e4]

def mass (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β t : ℝ) : ℝ :=
  ∫ U : Link4D N → G, Real.exp (-totalCost β t U) ∂(linkHaar4D G N)

theorem mass_pos (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β t : ℝ) : 0 < mass N β t :=
  Aperanton.FineFibreGaussianShift4D.integral_linkHaar4D_pos
    (total_cont β t).neg.rexp (fun _ ↦ Real.exp_pos _)

private lemma mass_control (hβ : 0 ≤ β) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mass N β t)⁻¹ * wilsonPartition4D G χ (4 * β) N ≤
      Real.exp (4 * β * (2 * (Fintype.card (Plaquette4D N) : ℝ))) := by
  rw [inv_mul_le_iff₀ (mass_pos N β t), mul_comm (mass N β t), mass,
    ← integral_const_mul]
  apply integral_mono (integrable_continuous_linkHaar4D G
    (continuous_wilsonBoltzmann4D G continuous_chi _))
    ((integrable_continuous_linkHaar4D G (total_cont β t).neg.rexp).const_mul _)
  intro U
  dsimp only [Pi.neg_apply]
  rw [wilsonBoltzmann4D, ← Real.exp_add, Real.exp_le_exp]
  have h : totalCost β t U ≤ ∑ p : Plaquette4D N, 4 * β *
      (2 - χ (plaquetteHolonomy4D U p)) := by
    refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr ((le_abs_self _).trans (su2_abs_charPlaq_le_two _)))
    have hc : 1 + t * charge p ≤ 4 := by unfold charge; split <;> linarith [ht.1, ht.2]
    exact (mul_le_mul_of_nonneg_left hc hβ).trans_eq (mul_comm _ _)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  unfold wilsonAction4D
  linarith

theorem price_per_site (hn : ∀ i, N i = 2 * M i) (hβ : 1 ≤ β) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mass N β t)⁻¹ ^ ((Fintype.card (Site4D N) : ℝ)⁻¹) ≤
      carrierRateConst 2 * (4 * β) ^ 64 := by
  let V := N 0 * N 1 * M 2 * M 3
  have hV : 0 < V := by
    unfold V
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _))
      (NeZero.pos _)) (NeZero.pos _)
  have hc : Fintype.card (Site4D N) = 4 * V := by
    rw [card_site4D, Fin.prod_univ_four, hn 2, hn 3]; unfold V; ring
  have hL : Fintype.card (Link4D N) = 16 * V := by
    rw [card_link4D, ← card_site4D, hc]; ring
  have hP : (Fintype.card (Plaquette4D N) : ℝ) = 24 * (V : ℝ) := by
    rw [card_plaquette4D, ← card_site4D, hc]; push_cast; ring
  have hm := mass_pos N β t
  have hm1 : mass N β t ≤ 1 := by
    exact (integral_mono (integrable_continuous_linkHaar4D G (total_cont β t).neg.rexp)
      (integrable_const (1 : ℝ)) (fun U ↦ Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (sum_nonneg fun p _ ↦ price_nonneg ht (by linarith) p U)))).trans_eq
      (by simp)
  have hw : (mass N β t)⁻¹ ^ ((Fintype.card (Site4D N) : ℝ)⁻¹) ≤
      (mass N β t)⁻¹ ^ ((V : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hm).mpr hm1)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [hc]; push_cast; linarith)
  refine hw.trans ?_
  have hβ' : 1 ≤ 4 * β := by linarith
  apply carrier_rate_of_ballMoment su2FundRep (by norm_num) hβ'
  intro ε hε
  let W := {g : G | (2 : ℝ) - χ g < ε}
  have hW : IsOpen W := isOpen_lt (continuous_const.sub continuous_chi) continuous_const
  have h1 : (1 : G) ∈ W := by
    change (2 : ℝ) - χ 1 < ε
    rw [charPlaq_one_dim su2FundRep]
    simpa using hε
  have hv := ENNReal.toReal_pos (hW.measure_pos μH ⟨1, h1⟩).ne' (measure_ne_top _ _)
  have hlow := wilsonPartition4D_ge_smallBall continuous_chi hW
    (m := (2 : ℝ) - 16 * ε) (fun a ha b hb c hC d hd ↦ by
      simpa using carrier_plaquette_floor su2FundRep (ε := ε)
        (a := a) (b := b) (c := c) (e := d) (by simpa [W] using ha)
          (by simpa [W] using hb) (by simpa [W] using hC) (by simpa [W] using hd))
    (by linarith : 0 ≤ 4 * β) N
  have hu := mass_control (N := N) (by linarith : 0 ≤ β) ht
  rw [hP] at hu
  rw [hL, hP] at hlow
  simpa only [Nat.cast_ofNat] using chess_arith hV.ne' (by positivity) hv
    (Real.rpow_inv_natCast_pow (inv_nonneg.mpr hm.le) hV.ne').le hu hlow

def avg (β t : ℝ) (f : X → ℝ) :=
  (∫ U, Real.exp (-totalCost β t U) * f U ∂linkHaar4D G N) / mass N β t

theorem avg_mono {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ U, f U ≤ g U) :
    avg β t f ≤ avg β t g := by
  unfold avg
  refine div_le_div_of_nonneg_right (integral_mono ?_ ?_ ?_) (mass_pos _ _ _).le
  · exact integrable_continuous_linkHaar4D G ((total_cont β t).neg.rexp.mul hf)
  · exact integrable_continuous_linkHaar4D G ((total_cont β t).neg.rexp.mul hg)
  · exact fun U ↦ mul_le_mul_of_nonneg_left (h U) (Real.exp_pos _).le

theorem avg_mul (β t c : ℝ) (f : X → ℝ) :
    avg β t (fun U ↦ c * f U) = c * avg β t f := by
  unfold avg
  simp_rw [mul_left_comm (Real.exp _) c]
  rw [integral_const_mul, mul_div_assoc]

theorem avg_one (β t : ℝ) : avg (N := N) β t (fun _ ↦ 1) = 1 := by
  simp only [avg, mul_one]
  exact div_self (mass_pos N β t).ne'

private lemma avg_tile (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (f : X → ℝ) :
    torusTiltMean G χ 0 (tileSum G N 1 (blockCost β t)) (-1) f = avg β t f := by
  have he (g : X → ℝ) : ymExpect4D G χ 0 N g = ∫ U, g U ∂linkHaar4D G N := by
    simp [ymExpect4D, wilsonBoltzmann4D, wilsonAction4D, wilsonPartition4D]
  unfold torusTiltMean avg mass
  simp_rw [he, price_sum hn, neg_one_mul, mul_comm (f _)]

/-- Both integrals acquire precisely the same configuration-independent factor. -/
theorem avg_gibbs (hn : ∀ i, N i = 2 * M i) (β t : ℝ) (F : X → ℝ) :
    avg β t F = Aperanton.Measure.gibbs μH
      (WilsonPropagation.tilted χ β (moveEnergy M χ β) t) F := by
  let c := ∑ p : Plaquette4D N, β * (1 + t * charge p) * 2
  have hw (U : X) : WilsonPropagation.tilted χ β (moveEnergy M χ β) t U =
      Real.exp c * Real.exp (-totalCost β t U) := by
    rw [WilsonPropagation.tilted, move_sum hn, wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]
    congr 1
    unfold c totalCost plaqSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold price face; ring
  unfold Aperanton.Measure.gibbs avg mass
  simp_rw [hw, mul_assoc (Real.exp c)]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem tile_exponential (hn : ∀ i, N i = 2 * M i) (hβ : 1 ≤ β)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (J : Finset (Site4D N)) :
    avg β t (fun U : X ↦ Real.exp (∑ j ∈ J, blockCost β t (tilePull 1 j U))) ≤
      (carrierRateConst 2 * (4 * β) ^ 64) ^ J.card := by
  let g (j : Site4D N) (U : X) := if j ∈ J then Real.exp (blockCost β t U) else 1
  have hg (j : Site4D N) : Continuous (g j) := by
    unfold g
    by_cases hj : j ∈ J
    · simp only [ite_eq_left hj]; exact (block_cont (N := N) β t).rexp
    · simp only [ite_eq_right hj]; exact continuous_const
  have h₀ (j : Site4D N) (U : X) : 0 ≤ g j U := by unfold g; split <;> positivity
  have hloc (j : Site4D N) (U V : X) (he : ∀ e, closedTileLink 1 e → U e = V e) :
      g j U = g j V := by unfold g; rw [block_local hn β t U V he]
  have hh := torusTiltMean_closed_tile_chessboard
    (N := N) (m := N) (L := 1) (fun i ↦ (Nat.mul_one (N i)).symm) hn
    continuous_chi chi_conj_all chi_inv_all
    0 (block_cont β t) (block_local hn β t) (-1) g hg h₀ hloc
  have htone (U : X) : (∏ j : Site4D N, g j (tilePull 1 j U)) =
      Real.exp (∑ j ∈ J, blockCost β t (tilePull 1 j U)) := by
    simp only [g, ← Finset.prod_filter, Finset.filter_mem_eq_of_subset (subset_univ _),
      Real.exp_sum]
  have hp (j : Site4D N) : avg β t (fun U : X ↦ ∏ x : Site4D N, g j (tilePull 1 x U)) =
      if j ∈ J then (mass N β t)⁻¹ else 1 := by
    by_cases hj : j ∈ J
    · have he (U : X) : (∏ x : Site4D N, g j (tilePull 1 x U)) =
          Real.exp (totalCost β t U) := by
        simp only [g, ite_eq_left hj, ← Real.exp_sum, ← price_sum hn β t U]
        rfl
      simp_rw [he, ite_eq_left hj]
      simp [avg, ← Real.exp_add]
    · simp only [g, ite_eq_right hj, prod_const_one, avg_one]
  simp_rw [avg_tile hn, htone, hp] at hh
  have hprod : ∀ j : Site4D N,
      (if j ∈ J then (mass N β t)⁻¹ else 1) ^ ((Fintype.card (Site4D N) : ℝ)⁻¹) =
        if j ∈ J then (mass N β t)⁻¹ ^ ((Fintype.card (Site4D N) : ℝ)⁻¹) else 1 := by
    intro j
    split <;> simp
  simp_rw [hprod] at hh
  rw [← prod_filter, filter_mem_eq_of_subset (subset_univ J), prod_const] at hh
  exact hh.trans (pow_le_pow_left₀ (Real.rpow_nonneg (inv_nonneg.mpr (mass_pos _ _ _).le) _)
    (price_per_site hn hβ ht) _)

private def basePull (p : Plaquette4D N) : Plaquette4D N :=
  (fun i ↦ if i = p.2.1.1 ∨ i = p.2.1.2 then 0 else if (p.1 i).val % 2 = 1 then 1 else 0,
   p.2)

private lemma base_cost (hn : ∀ i, N i = 2 * M i) (hβ : 0 ≤ β)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (U : X) (p : Plaquette4D N) :
    price β t p U ≤ 16 * (tileWgt 1 (basePull p) *
      price β t (basePull p) (tilePull 1 p.1 U)) := by
  obtain ⟨x,ab⟩ := p
  let y := (basePull (x,ab)).1
  have he : pullSite 1 x ab y = x := by
    funext i
    by_cases hi : i = ab.1.1 ∨ i = ab.1.2 <;> by_cases hj : (x i).val % 2 = 1 <;>
      simp [pullSite, tileSite, tile_one, y, basePull, hi, hj]
  have hw : 1 / 16 ≤ tileWgt 1 (y,ab) := by
    have h0 : (1 / 16 : ℝ) = ∏ _i : Fin 4, (1 / 2 : ℝ) := by norm_num
    rw [h0, tileWgt]
    refine Finset.prod_le_prod₀ ?_ ?_
    · exact fun i _ ↦ by norm_num
    · intro i _
      have : Fact (1 < N i) := ⟨two hn i⟩
      by_cases hi : i = ab.1.1 ∨ i = ab.1.2 <;> by_cases hj : (x i).val % 2 = 1 <;>
        norm_num [y, basePull, axisWgt, crossWgt, hi, hj, ZMod.val_one]
  change price β t (x,ab) U ≤ 16 * (tileWgt 1 (y,ab) * price β t (y,ab) (tilePull 1 x U))
  rw [price_pull hn, he]
  linarith only [mul_le_mul_of_nonneg_right hw (price_nonneg ht hβ (x,ab) U)]

open private faces six sum_uses useCount from
  Aperanton.ProductsOfConditionalTraceResponsesAcrossAnInteractingSU2WilsonCut4D
open private scaleCost split_price cluster from
  Aperanton.MeanSquareContractionOfProductsOnArbitrarySetsOfWilsonLinksAtLargeCoupling4D

private lemma cover_price (hn : ∀ i, N i = 2 * M i) (hβ : 0 ≤ β)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (T : Finset (Link4D N)) (U : X) :
    (∑ e ∈ T, linkCost β t e U) / 96 ≤
      ∑ j ∈ (cluster T).image Prod.fst, blockCost β t (tilePull 1 j U) := by
  classical
  have hf (e : Link4D N) : linkStaplePlaquettes N e = faces e := by
    ext p
    simp only [faces, mem_filter, mem_univ, true_and, mem_linkStaplePlaquettes_iff]
  have he : ∑ e ∈ T, linkCost β t e U ≤ 4 * ∑ p ∈ cluster T, price β t p U := by
    have hout (p : Plaquette4D N) (_ : p ∈ univ) (hp : p ∉ cluster T) :
        (useCount T p : ℝ) * price β t p U = 0 := by
      have hz : T.filter (fun e ↦ e ∈ plaqBoundary p) = ∅ :=
        eq_empty_of_forall_notMem fun e he ↦ hp (mem_biUnion.mpr
          ⟨e, (mem_filter.mp he).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩⟩)
      simp [useCount, hz]
    simp only [linkCost, hf]
    rw [← sum_uses T (fun p ↦ price β t p U), ← sum_subset (subset_univ (cluster T))
      hout, Finset.mul_sum]
    · refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · have hi : useCount T p ≤ 4 := by
          apply (Finset.card_le_card (show T.filter (fun e ↦ e ∈ plaqBoundary p) ⊆
            plaqBoundary p from fun e he ↦ (mem_filter.mp he).2)).trans
          unfold plaqBoundary
          exact (card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ
              ((card_insert_le _ _).trans (by simp)))))
        exact_mod_cast hi
      · exact price_nonneg ht hβ p U
  have hu : ∑ p ∈ cluster T, price β t p U ≤
      16 * ∑ j ∈ (cluster T).image Prod.fst, blockCost β t (tilePull 1 j U) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem Prod.fst :
      ∀ p ∈ cluster T, p.1 ∈ (cluster T).image Prod.fst), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let S := (cluster T).filter fun p ↦ p.1 = j
    have hi : Set.InjOn basePull (S : Set (Plaquette4D N)) := by
      intro p hp q hq h
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
        (show (basePull p).2 = (basePull q).2 from congrArg Prod.snd h)
    let g (p : Plaquette4D N) := tileWgt 1 p * price β t p (tilePull 1 j U)
    have hm : ∑ p ∈ S.image basePull, g p ≤ blockCost β t (tilePull 1 j U) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦
        mul_nonneg (tile_nonneg _) (price_nonneg ht hβ _ _)
    rw [sum_image hi] at hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 16))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp' := base_cost hn hβ ht U p
    rw [(mem_filter.mp hp).2] at hp'
    exact hp'
  have hv := sum_nonneg (s := (cluster T).image Prod.fst)
    (fun j _ ↦ block_nonneg hβ ht (tilePull 1 j U))
  linarith only [he, hu, hv]

theorem exp_stars (hn : ∀ i, N i = 2 * M i) (hβ : 1 ≤ β) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset (Link4D N)) :
    avg β t (fun U ↦ Real.exp ((∑ e ∈ T, linkCost β t e U) / 96)) ≤
      (((1 + |carrierRateConst 2|) * (4 * β) ^ 64) ^ 6) ^ T.card := by
  let J := (cluster T).image Prod.fst
  have hj : J.card ≤ 6 * T.card := by
    refine card_image_le.trans ((Finset.card_biUnion_le (s := T) (t := faces)).trans ?_)
    simp [six (two hn), Nat.mul_comm]
  have hm : 1 ≤ (1 + |carrierRateConst 2|) * (4 * β) ^ 64 :=
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg (carrierRateConst 2)])
      (one_le_pow₀ (by linarith))
  have hu := avg_mono (β := β) (t := t)
    (f := fun U ↦ Real.exp ((∑ e ∈ T, linkCost β t e U) / 96))
    (g := fun U : X ↦ Real.exp (∑ j ∈ J, blockCost β t (tilePull 1 j U)))
    ((continuous_finsetSum _ fun e _ ↦ linkCost_cont β t e).div_const _).rexp
    (continuous_finsetSum _ fun j _ ↦ (block_cont β t).comp
      (continuous_tilePull 1 j)).rexp
    (fun U ↦ Real.exp_le_exp.mpr (cover_price hn (zero_le_one.trans hβ) ht T U))
  rw [← pow_mul]
  refine (hu.trans (tile_exponential hn hβ ht J)).trans
    ((pow_le_pow_left₀ ?_ ?_ J.card).trans (pow_le_pow_right₀ hm hj))
  · unfold carrierRateConst
    positivity
  · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (carrierRateConst 2)])
      (by positivity : 0 ≤ (4 * β) ^ 64)

theorem avg_sum {ι : Type} (β t : ℝ) (T : Finset ι) (g : ι → X → ℝ)
    (hg : ∀ i ∈ T, Continuous (g i)) :
    avg β t (fun U ↦ ∑ i ∈ T, g i U) = ∑ i ∈ T, avg β t (g i) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum, Finset.sum_div]
  exact fun i hi ↦ integrable_continuous_linkHaar4D G ((total_cont β t).neg.rexp.mul (hg i hi))

theorem avg_add_const (β t c : ℝ) {g : X → ℝ} (hg : Continuous g) :
    avg β t (fun U ↦ c + g U) = c + avg β t g := by
  have h : avg (N := N) β t (fun _ ↦ c) = c := by
    simpa only [mul_one, avg_one] using avg_mul (N := N) β t c (fun _ ↦ 1)
  unfold avg at *
  simp_rw [mul_add]
  rw [integral_add, add_div, h]
  · exact integrable_continuous_linkHaar4D G ((total_cont β t).neg.rexp.mul continuous_const)
  · exact integrable_continuous_linkHaar4D G ((total_cont β t).neg.rexp.mul hg)

private lemma tilted_discount (hn : ∀ i, N i = 2 * M i) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : 1 ≤ β) (T : Finset (Link4D N))
    {s : ℝ} (hs : 1 ≤ s) (hp : Real.exp (-s) * scaleCost (4 * β) ≤ 1 / 5) :
    avg β t (fun U ↦ Real.exp ((∑ e ∈ T, linkCost β t e U) / (1152 * s))) ≤ (7 / 5) ^ T.card := by
  by_cases hT : T = ∅
  · subst T
    simp only [sum_empty, zero_div, Real.exp_zero, card_empty, pow_zero]
    exact (avg_one (N := N) β t).le
  have hk : 1 ≤ T.card := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
  let F := fun U ↦ ∑ e ∈ T, linkCost β t e U
  have hf : Continuous F := continuous_finsetSum _ fun e _ ↦ linkCost_cont β t e
  have hc : Continuous (fun U ↦ Real.exp (-s) ^ T.card * Real.exp (F U / 96)) :=
    continuous_const.mul (hf.div_const _).rexp
  have hv := avg_mono (β := β) (t := t)
    (f := fun U ↦ Real.exp (F U / (1152 * s)))
    (g := fun U ↦ (6 / 5 : ℝ) ^ T.card + Real.exp (-s) ^ T.card * Real.exp (F U / 96))
    (hf.div_const _).rexp (continuous_const.add hc) (fun U ↦ split_price hs T.card)
  rw [avg_add_const β t _ hc, avg_mul] at hv
  have ht' := (exp_stars hn hβ ht T).trans (pow_le_pow_left₀ (by positivity)
    (show ((1 + |carrierRateConst 2|) * (4 * β) ^ 64) ^ 6 ≤ scaleCost (4 * β) from
      le_mul_of_one_le_left (by positivity) (by norm_num)) _)
  have hu := mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ Real.exp (-s) ^ T.card)
  rw [← mul_pow] at hu
  refine hv.trans ((add_le_add le_rfl (hu.trans
    (pow_le_pow_left₀ (by unfold scaleCost; positivity) hp _))).trans ?_)
  obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero (show T.card ≠ 0 by omega)
  rw [he, pow_succ, pow_succ, pow_succ]
  linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (by norm_num : (6 : ℝ) / 5 ≤ 7 / 5) k, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 : ℝ) / 5 ≤ 7 / 5) k]

open Aperanton.WilsonRepeatedResponse (Visits)
open private count_energy from
  Aperanton.RepeatedVisitsInTheSignedDerivativeOfTheSU2WilsonMove4D

/-- A coupling-dependent allowance for repeated visits. -/
def allowance (β : ℝ) := Real.sqrt (Real.sqrt (Real.sqrt β) / 2304)

theorem allowance_tendsto : Tendsto allowance atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_sqrt_atTop.comp
    Real.tendsto_sqrt_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2304))

private lemma allowance_cost :
    ∀ᶠ β : ℝ in atTop, 1 ≤ allowance β ∧ β = (2304 * (allowance β) ^ 2) ^ 4 ∧
      Real.exp (-allowance β) * scaleCost (4 * β) ≤ 1 / 5 := by
  let K := 24 * ((1 + |carrierRateConst 2|) * (4 * 2304 ^ 4) ^ 64) ^ 6
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * 64 * 6)).comp
    allowance_tendsto).const_mul K
  filter_upwards [eventually_ge_atTop 0, allowance_tendsto.eventually (eventually_ge_atTop 1),
    hu.eventually (gt_mem_nhds (by norm_num : K * 0 < (1 : ℝ) / 5))] with β hb hs hv
  let s := allowance β
  have he : β = (2304 * s ^ 2) ^ 4 := by
    unfold s allowance
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by norm_num : (2304 : ℝ) ≠ 0),
      show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg β), Real.sq_sqrt hb]
  refine ⟨hs, he, ?_⟩
  change K * (s ^ (8 * 64 * 6) * Real.exp (-s)) < 1 / 5 at hv
  refine le_trans (le_of_eq ?_) hv.le
  have he' : 4 * β = (4 * 2304 ^ 4) * s ^ 8 := by
    conv_lhs => rw [he, mul_pow, ← pow_mul, ← mul_assoc]
  rw [he']
  unfold scaleCost K
  rw [mul_pow (4 * 2304 ^ 4 : ℝ), ← mul_assoc (1 + |carrierRateConst 2|),
    mul_pow ((1 + |carrierRateConst 2|) * _), pow_mul s, pow_mul s]
  change Real.exp (-s) * _ = _
  ac_rfl

theorem weighted_product_rate :
    ∀ᶠ β : ℝ in atTop, ∀ D : ℕ, (D : ℝ) + 1 ≤ allowance β →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
      (n : Fin 4 → ℕ) [∀ i, NeZero (n i)],
      (∀ i, N i = 2 * n i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      avg β t (fun U ↦ (∏ i ∈ T, weightedDerivative n β t (e i) U (w i U)) ^ 2) ≤
        ((7 / 5) * 2304 ^ 2 / Real.sqrt β) ^ T.card := by
  filter_upwards [allowance_cost, eventually_ge_atTop 1] with β hcost hβ
  obtain ⟨hs, hb, hp⟩ := hcost
  intro D hD t ht N _ n _ hn ι T e he w hw
  let s := allowance β
  let r := s ^ 2
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hr : 1 ≤ r := one_le_pow₀ hs
  have hr' : 0 < r := zero_lt_one.trans_le hr
  let A := T.image e
  have hf : Continuous (fun U ↦ (∏ i ∈ T, weightedDerivative n β t (e i) U (w i U)) ^ 2) :=
    (continuous_finsetProd _ fun i _ ↦ weightedDerivative_cont hn β t (e i) (hw i)).pow 2
  have hg : Continuous (fun U ↦ Real.exp ((∑ a ∈ A, linkCost β t a U) / (1152 * s))) :=
    ((continuous_finsetSum _ fun a _ ↦ linkCost_cont β t a).div_const _).rexp
  have hpt (U : Link4D N → G) :
      (∏ i ∈ T, weightedDerivative n β t (e i) U (w i U)) ^ 2 ≤
      ((1 / r) ^ 2) ^ T.card * Real.exp ((∑ a ∈ A, linkCost β t a U) / (1152 * s)) := by
    have hc : ∑ i ∈ T, linkCost β t (e i) U ≤ s * ∑ a ∈ A, linkCost β t a U :=
      (count_energy he (fun a ↦ linkCost β t a U)
        (fun a ↦ linkCost_nonneg ht (zero_le_one.trans hβ) a U)).trans
        (mul_le_mul_of_nonneg_right hD (sum_nonneg fun a _ ↦
          linkCost_nonneg ht (zero_le_one.trans hβ) a U))
    refine le_trans (b := ((1 / r) ^ 2) ^ T.card *
      Real.exp ((∑ i ∈ T, linkCost β t (e i) U) / (1152 * r))) ?_ ?_
    · rw [← prod_pow, sum_div, Real.exp_sum, ← Finset.prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ tilt_star_point hn ht hr hb (e i) U _)
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [show 1152 * r = s * (1152 * s) by unfold r; ring, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hs').mpr (hc.trans_eq (mul_comm _ _)))
        (by positivity)
  have hu := avg_mono (β := β) (t := t)
    (g := fun U ↦ ((1 / r) ^ 2) ^ T.card * Real.exp ((∑ a ∈ A, linkCost β t a U) / (1152 * s)))
    hf (continuous_const.mul hg) hpt
  rw [avg_mul] at hu
  have hm := (tilted_discount hn ht hβ A hs hp).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7 / 5) (show A.card ≤ T.card from card_image_le))
  refine hu.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ((1 / r) ^ 2) ^ T.card)).trans ?_)
  rw [← mul_pow]
  have hsq : Real.sqrt β = (2304 * r) ^ 2 := by
    rw [show β = (2304 * r) ^ 4 from hb, show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
  rw [hsq]
  apply le_of_eq
  congr 1
  field_simp

theorem gibbs_product_rate :
    ∀ᶠ β : ℝ in atTop, ∀ D : ℕ, (D : ℝ) + 1 ≤ allowance β →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
      (n : Fin 4 → ℕ) [∀ i, NeZero (n i)],
      (∀ i, N i = 2 * n i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      Aperanton.Measure.gibbs μH (WilsonPropagation.tilted χ β (moveEnergy n χ β) t)
        (fun U ↦ (∏ i ∈ T, weightedDerivative n β t (e i) U (w i U)) ^ 2) ≤
        ((7 / 5) * 2304 ^ 2 / Real.sqrt β) ^ T.card := by
  filter_upwards [weighted_product_rate] with β h
  intro D hD t ht N _ n _ hn ι T e he w hw
  rw [← avg_gibbs hn]
  exact h D hD t ht n hn T e he w hw

theorem weighted_product {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ D : ℕ, (D : ℝ) + 1 ≤ allowance β →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
      (n : Fin 4 → ℕ) [∀ i, NeZero (n i)],
      (∀ i, N i = 2 * n i) → ∀ {ι : Type} (T : Finset ι) (e : ι → Link4D N),
      Visits D T e → ∀ (w : ι → (Link4D N → G) → G), (∀ i, Continuous (w i)) →
      avg β t (fun U ↦ (∏ i ∈ T, weightedDerivative n β t (e i) U (w i U)) ^ 2) ≤
        ε ^ T.card := by
  have ht : Tendsto (fun β : ℝ ↦ (7 / 5) * 2304 ^ 2 / Real.sqrt β) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  filter_upwards [weighted_product_rate, ht.eventually (gt_mem_nhds hε)] with β h hlt
  intro D hD t ht' N _ n _ hn ι T e he w hw
  exact (h D hD t ht' n hn T e he w hw).trans (pow_le_pow_left₀ (by positivity) hlt.le _)

/-- Sum the absolute products over the indicated length-k test paths.
All paths are evaluated on the same interacting field. -/
def pathCost {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β t : ℝ) {k m : ℕ}
    (e : Fin m → Fin k → Link4D N) (w : Fin m → Fin k → (Link4D N → G) → G)
    (U : Link4D N → G) : ℝ :=
  ∑ j, |∏ i, weightedDerivative M β t (e j i) U (w j i U)|

/-- Any fixed exponential growth of the number of test paths is allowed. -/
theorem tilt_path_bound (B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ β : ℝ in atTop, ∀ D : ℕ, (D : ℝ) + 1 ≤ allowance β →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)],
      (∀ i, N i = 2 * M i) → ∀ {k m : ℕ}, m ≤ B ^ k →
      ∀ (e : Fin m → Fin k → Link4D N), (∀ j, Visits D univ (e j)) →
      ∀ (w : Fin m → Fin k → (Link4D N → G) → G), (∀ j i, Continuous (w j i)) →
      Real.sqrt (avg β t (fun U ↦ pathCost M β t e w U ^ 2)) ≤ q ^ k := by
  let b := (B : ℝ) + 1
  have hb : 0 < b := by unfold b; positivity
  let c := (q / b) ^ 2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [weighted_product hc] with β hp
  intro D hD t ht N M _ _ hn k m hm e he w hw
  let F (j : Fin m) (U : Link4D N → G) := |∏ i, weightedDerivative M β t (e j i) U (w j i U)|
  have hf (j) : Continuous (F j) :=
    (continuous_finsetProd _ fun i _ ↦ weightedDerivative_cont hn β t (e j i) (hw j i)).abs
  have hF (j) : avg β t (fun U ↦ F j U ^ 2) ≤ c ^ k := by
    simpa only [F, sq_abs, card_univ, Fintype.card_fin] using
      hp D hD t ht M hn univ (e j) (he j) (w j) (hw j)
  have hu := avg_mono (β := β) (t := t)
    (f := fun U ↦ (∑ j, F j U) ^ 2)
    (g := fun U ↦ (m : ℝ) * ∑ j, F j U ^ 2)
    ((continuous_finsetSum _ fun j _ ↦ hf j).pow 2)
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hf j).pow 2)) (fun U ↦ by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) (fun j ↦ F j U))
  rw [avg_mul, avg_sum β t _ (fun j U ↦ F j U ^ 2)
    (fun j _ ↦ (hf j).pow 2)] at hu
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold pathCost
  refine hu.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ ↦ hF j)
    (Nat.cast_nonneg m)).trans ?_)
  have hm' : (m : ℝ) ≤ b ^ k := by
    refine le_trans (b := (B : ℝ) ^ k) (by exact_mod_cast hm) ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg B) (le_add_of_nonneg_right zero_le_one) _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2)
    (by positivity : (0 : ℝ) ≤ c ^ k)).trans_eq ?_
  unfold c
  rw [← pow_mul, Nat.mul_comm k, pow_mul, ← mul_pow, ← mul_pow,
    mul_div_cancel₀ _ hb.ne', ← pow_mul, Nat.mul_comm 2, pow_mul]

/-- The sum over lengths converges for paths on any sequence of even tori. -/
theorem tilt_path_summable (D B : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ {N M : ℕ → Fin 4 → ℕ}
      [∀ k i, NeZero (N k i)] [∀ k i, NeZero (M k i)],
      (∀ k i, N k i = 2 * M k i) → ∀ t : ℕ → ℝ,
      (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) → ∀ (m : ℕ → ℕ), (∀ k, m k ≤ B ^ k) →
      ∀ (e : ∀ k, Fin (m k) → Fin k → Link4D (N k)), (∀ k j, Visits D univ (e k j)) →
      ∀ (w : ∀ k, Fin (m k) → Fin k → (Link4D (N k) → G) → G),
      (∀ k j i, Continuous (w k j i)) →
      Summable (fun k ↦ Real.sqrt (avg β (t k)
        (fun U ↦ pathCost (M k) β (t k) (e k) (w k) U ^ 2))) := by
  filter_upwards [allowance_tendsto.eventually (eventually_ge_atTop ((D : ℝ) + 1)),
    tilt_path_bound B (by norm_num : (0 : ℝ) < 1 / 2)] with β hD h
  intro N M _ _ hn t ht m hm e he w hw
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
    (fun k ↦ h D hD (t k) (ht k) (hn k) (hm k) (e k) (he k) (w k) (hw k))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

end Aperanton.WilsonTiltedResponse
