/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedConditionalTraceDerivativesOfTheSU2WilsonMove4D
import Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
import Aperanton.TraceOfOneStepOfTheLayerOfSU2SplitIntoTheSpinOneHalfPartAndThePartWithASpinFromOne4D

/-!
# Conditional trace derivative at the moved end

For any link with two odd transverse coordinates, every incident square is
off the coarse planes. At the moved end the conditional law is Haar. Closing
by the inverse of the original link gives the full signed slope as −β/4
times the incident trace sum. Its mean square under the moved weight is
3β²/8. This concerns the unscaled derivative, without a tilt weight.
-/
set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonTiltEndpoint
open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KillingBasisForceIdentity4D (class_shape linkMul_one_eq)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D (first)
open Aperanton.WilsonConditionalResponse (centered)
open Aperanton.WilsonTraceDerivative
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy continuous_coarsePlaneSum)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (coarsePlaneSum)
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
  (integral_charPlaq_mul_two)
open Aperanton.SplitOfTheTraceOfOneStep4D (integral_chi integral_chi_sq)
open Aperanton.OneStep4D (NoFeel)

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

private lemma trace_unit : χ (1 : G) = 2 := by
  rw [Aperanton.SU2HotWitness.charPlaq_eq]
  simp

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "μX" => linkHaar4D G N

omit [∀ i, NeZero (N i)] in
private lemma sides (hn : ∀ i, N i = 2 * M i) : ∀ i, 2 ≤ N i := by
  intro i
  have := NeZero.pos (M i)
  rw [hn i]
  omega

omit [∀ i, NeZero (N i)] in
theorem odd_site (hn : ∀ i, N i = 2 * M i) :
    TwoOddLink (((fun _ ↦ 1), (0 : Fin 4)) : Link4D N) := by
  have ho (i : Fin 4) : (1 : ZMod (N i)).val % 2 = 1 := by
    have : Fact (1 < N i) := ⟨sides hn i⟩
    exact congrArg (fun n : ℕ ↦ n % 2) (ZMod.val_one (n := N i))
  exact ⟨1, 2, by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, ho 1, ho 2⟩

theorem incident_off (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) : OffPlane p := by
  by_contra h
  obtain ⟨V, -, hv⟩ := class_shape (sides hn) e hp chi_conj_all chi_inv_all
  have hc (g : G) : χ (V 1 * g) = 2 := by
    rw [← hv 1 g, hol_linkMul_of_twoOdd h he]
    simp [plaquetteHolonomy4D, trace_unit]
  have hz := integral_mul_left_eq_self (μ := μH) χ (V 1)
  simp only [hc, integral_const, probReal_univ, one_smul, integral_chi] at hz
  norm_num at hz

/-- The actual, unnormalized tilted Wilson weight at one. -/
def weight (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β : ℝ) (U : X) :=
  Real.exp (1 * moveEnergy M χ β U) * wilsonBoltzmann4D χ β U

theorem weight_eq (β : ℝ) (U : X) :
    weight M β U = Real.exp (4 * β * coarsePlaneSum M χ U) := by
  rw [weight, Aperanton.Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, moveEnergy]
  congr 1
  ring

private lemma weight_free (hn : ∀ i, N i = 2 * M i) (β : ℝ) (e : Link4D N)
    (he : TwoOddLink e) : NoFeel e (weight M β) := by
  intro c U
  rw [weight_eq, weight_eq, coarsePlaneSum_linkMul_of_twoOdd hn χ he]

theorem moving_one (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    (β : ℝ) (U : X) : moving β e U (moveEnergy M χ β) 1 = fun _ ↦ 1 := by
  have hw (g : G) : weight M β (Function.update U e g) = weight M β U := by
    rw [update_eq_linkMul, weight_free hn β e he]
  funext g
  change weight M β (Function.update U e g) /
    (∫ y, weight M β (Function.update U e y) ∂μH) = 1
  simp only [hw, integral_const, probReal_univ, one_smul]
  rw [weight_eq, div_self (Real.exp_pos _).ne']

private lemma haar_drift (v w : G) (β : ℝ) :
    drift (fun _ ↦ 1) w (fun g ↦ β * χ (v * g)) = β / 4 * χ (w⁻¹ * v) := by
  have hz : first (fun _ ↦ 1) w = 0 := by
    simp only [first, one_mul, integral_mul_left_eq_self, integral_chi]
  have hi (g : G) :
      χ (w * g) * (β * χ (v * g)) = β * (χ (g * v) * χ (g * w)) := by
    rw [class_comm chi_conj_all w g, class_comm chi_conj_all v g]
    ring
  simp only [drift, centered, hz, sub_zero, one_mul, hi]
  rw [integral_const_mul, integral_charPlaq_mul_two]
  ring

theorem slope (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    (β : ℝ) (U : X) :
    HasDerivAt (fun t ↦ first (moving β e U (moveEnergy M χ β) t) (U e)⁻¹ / 2)
      (-β / 4 * ∑ p ∈ linkStaplePlaquettes N e, χ (plaquetteHolonomy4D U p)) 1 := by
  refine (derivative_move hn β e U (U e)⁻¹ 1).congr_deriv ?_
  rw [moving_one hn he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hm : p ∈ offPlaneSet N := mem_filter.mpr ⟨mem_univ _, incident_off hn he hp⟩
  obtain ⟨V, -, hv⟩ := class_shape (sides hn) e hp chi_conj_all chi_inv_all
  have ht (g : G) : face β p (Function.update U e g) = β * χ ((U e)⁻¹ * V U * g) := by
    rw [face, update_eq_linkMul, hv, ← mul_assoc, class_comm chi_conj_all (V U * g) (U e)⁻¹,
      ← mul_assoc]
  have hV := hv U 1
  rw [linkMul_one_eq, mul_one] at hV
  simp only [charge, ite_eq_left hm, ht, haar_drift, inv_inv, mul_inv_cancel_left, hV]
  ring

theorem slope_identity (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    (β : ℝ) :
    HasDerivAt (fun t ↦ first (moving β e 1 (moveEnergy M χ β) t) 1 / 2) (-3 * β) 1 := by
  have h := slope hn he β 1
  simp only [Pi.one_apply, inv_one, plaquetteHolonomy4D, one_mul, trace_unit, sum_const,
    card_linkStaplePlaquettes (sides hn), nsmul_eq_mul] at h
  exact h.congr_deriv (by push_cast; ring)

private lemma incident_square (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) (β : ℝ) :
    (∫ U : X, (∑ p ∈ linkStaplePlaquettes N e, χ (plaquetteHolonomy4D U p)) ^ 2 *
      weight M β U ∂μX) = 6 * ∫ U : X, weight M β U ∂μX := by
  let S := linkStaplePlaquettes N e
  let F := fun (p : Plaquette4D N) (U : X) ↦ χ (plaquetteHolonomy4D U p)
  let W : X → ℝ := weight M β
  have hw : Continuous W := by
    have heq : W = fun U : X ↦ Real.exp (4 * β * coarsePlaneSum M χ U) :=
      funext fun U ↦ weight_eq β U
    rw [heq]
    exact (continuous_const.mul (continuous_coarsePlaneSum continuous_chi)).rexp
  have hf (p : Plaquette4D N) : Continuous (F p) :=
    continuous_chi.comp (continuous_plaquetteHolonomy4D G p)
  have hq (p q : Plaquette4D N) :
      Continuous (fun U ↦ F p U * (F q U * W U)) := (hf p).mul ((hf q).mul hw)
  have hr (p : Plaquette4D N) (hp : p ∈ S) :
      (∑ q ∈ S, ∫ U, F p U * (F q U * W U) ∂μX) = ∫ U, W U ∂μX := by
    rw [Finset.sum_eq_single_of_mem p hp]
    · have hi := integral_hol_mul_of_offPlane hn (f := fun g : G ↦ χ g ^ 2)
        (continuous_chi.pow 2) hw
        (weight_free hn β) (incident_off hn he hp)
      rw [integral_chi_sq, one_mul] at hi
      simpa only [F, sq, mul_assoc] using hi
    · intro q hq' hne
      have hi := integral_hol_mul_hol_mul_of_offPlane hn continuous_chi continuous_chi hw
        (weight_free hn β) (incident_off hn he hp) (incident_off hn he hq') hne.symm
      simpa only [F, integral_chi, zero_mul] using hi
  have hx (U : X) : (∑ p ∈ S, F p U) ^ 2 * W U =
      ∑ p ∈ S, ∑ q ∈ S, F p U * (F q U * W U) := by
    rw [sq, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  change (∫ U : X, (∑ p ∈ S, F p U) ^ 2 * W U ∂μX) = 6 * ∫ U, W U ∂μX
  simp_rw [hx]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_continuous_linkHaar4D G
    (continuous_finsetSum _ (fun q _ ↦ hq p q)))]
  calc
    _ = ∑ _p ∈ S, ∫ U, W U ∂μX := Finset.sum_congr rfl fun p hp ↦
      (integral_finsetSum _ (fun q _ ↦ integrable_continuous_linkHaar4D G (hq p q))).trans (hr p hp)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul,
        show S.card = 6 from card_linkStaplePlaquettes (sides hn) e]
      norm_num

/-- The full signed derivative grows in mean square under the moved Wilson law,
even for a single link and the continuous closing direction U ↦ (U e)⁻¹. -/
theorem mean_square (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    (β : ℝ) :
    (∫ U : X, (deriv (fun t ↦ first (moving β e U (moveEnergy M χ β) t) (U e)⁻¹ / 2) 1) ^ 2 *
      weight M β U ∂μX) / (∫ U : X, weight M β U ∂μX) = 3 * β ^ 2 / 8 := by
  have hz : 0 < ∫ U : X, weight M β U ∂μX := by
    simp_rw [weight_eq]
    exact integral_exp_pos (integrable_continuous_linkHaar4D G
      ((continuous_const.mul (continuous_coarsePlaneSum continuous_chi)).rexp))
  simp_rw [fun U ↦ (slope hn he β U).deriv, mul_pow, mul_assoc]
  rw [integral_const_mul, incident_square hn he, ← mul_assoc, mul_div_cancel_right₀ _ hz.ne']
  ring

end Aperanton.WilsonTiltEndpoint
