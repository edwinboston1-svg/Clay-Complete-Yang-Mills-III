/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
import Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
import Aperanton.ReflectionEstimateForMovingWilsonDirections4D
import Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

/-!
# Pauli currents and conditional Wilson cube energy

The identity for the three Pauli coordinates relates a plaquette deficit
to a sum of squares in any spatial frame. A separate integration by parts
at a link gives a quadratic formula for the conditional mean with no
remainder. It holds with every exterior fixed.

For two different outgoing links at a vertex there is just one common
plaquette. The mixed derivative gives its character with a minus sign.
At positive coupling the conditional mean of each force vanishes. Hence
the plaquette mean is minus β times the conditional covariance of those
forces. Disjoint staples give zero, and the diagonal gives the staple sum.

We sum over the 24 faces at their actual base points, subtract the full
mean and take the shell energy. The resulting identity of the running
rows preserves every term in the sum of relative gains. The comparison
with a restricted law uses the probability of the removed event.
-/

namespace Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D

open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D (current reverse_current)

open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.PlaquetteSliceCumulant4D
  (plaquetteHolonomy4D_linkMul_fourth plaquetteHolonomy4D_linkMul_first)
open Aperanton.PlaquetteLargeFieldRate4D Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (raw raw_full raw_excision shell shell_eq)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Pauli coordinates in any transported frame -/

def axis (i : Fin 3) := su2PauliRot i (Real.pi / 2)

def coordinate (i : Fin 3) (u : G₂) := current χ (axis i) u⁻¹

theorem coordinate_matrix (i : Fin 3) (u : G₂) :
    coordinate i u = -(Matrix.trace ((Complex.I • su2PauliMat i) * u.1.1)).re := by
  rw [coordinate,reverse_current,current,axis,su2PauliRot_inv]
  change -(((Matrix.trace ((su2PauliRot i (Real.pi / 2)).1.1 * u.1.1)).re -
    (Matrix.trace ((su2PauliRot i (-(Real.pi / 2))).1.1 * u.1.1)).re) / 2) = _
  rw [su2PauliRot_mat,su2PauliRot_mat,Real.cos_neg,Real.sin_neg,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp
  ring1

theorem coordinate_pair (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    coordinate 0 (su2OfPair a b h) = 2 * b.im ∧
    coordinate 1 (su2OfPair a b h) = -2 * b.re ∧
    coordinate 2 (su2OfPair a b h) = 2 * a.im := by
  simp only [coordinate_matrix,su2OfPair_val,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  norm_num [su2PauliMat,su2PauliDot,su2PauliVec,Complex.mul_re,Complex.mul_im]
  repeat' first | constructor | ring1

theorem pauli_square (u : G₂) :
    ∑ i, coordinate i u ^ 2 = 4 - (χ u) ^ 2 := by
  rw [su2_eq_su2OfPair u]
  let a := u.1.1 0 0
  let b := u.1.1 1 0
  have h : Complex.normSq a + Complex.normSq b = 1 := su2_col0_normSq_sum u
  change ∑ i, coordinate i (su2OfPair a b h) ^ 2 = 4 - (χ (su2OfPair a b h)) ^ 2
  obtain ⟨h₁,h₂,h₃⟩ := coordinate_pair a b h
  have he : χ (su2OfPair a b h) = 2 * a.re := by
    change (Matrix.trace (su2OfPair a b h).1.1).re = _
    simp [Matrix.trace,Fin.sum_univ_two,two_mul]
  rw [Fin.sum_univ_three,h₁,h₂,h₃,he]
  simp only [Complex.normSq_apply] at h
  linarith only [h]

def reading (g : G₂) (i : Fin 3) (u : G₂) :=
  current χ (g⁻¹ * axis i * g) u⁻¹

theorem reading_eq (g : G₂) (i : Fin 3) (u : G₂) :
    reading g i u = coordinate i (g * u * g⁻¹) := by
  have h (x : G₂) : χ (g⁻¹ * x * g * u⁻¹) = χ (x * (g * u * g⁻¹)⁻¹) := by
    rw [← charPlaq_conj G₂ su2FundRep g (g⁻¹ * x * g * u⁻¹)]
    congr 1
    group
  unfold reading coordinate current
  rw [show (g⁻¹ * axis i * g)⁻¹ = g⁻¹ * (axis i)⁻¹ * g by group,h,h]

def power (g u : G₂) := ∑ i, reading g i u ^ 2

theorem power_eq (g u : G₂) : power g u = 4 - (χ u) ^ 2 := by
  unfold power
  simp_rw [reading_eq]
  rw [pauli_square,charPlaq_conj]

theorem power_nonneg (g u : G₂) : 0 ≤ power g u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem split (g u : G₂) :
    2 - χ u = (power g u + (2 - χ u) ^ 2) / 4 := by
  rw [power_eq]
  ring

/-! ## Differentiating a single interior link with the exterior fixed -/

section Ball

variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

def turn (e : L) (t : ℝ) (U : Ω) := linkMul e (su2DiagRot t) U

omit [NeZero M] in
theorem turn_zero (e : L) (U : Ω) : turn e 0 U = U := by
  funext i
  simp [turn,su2DiagRot_zero,linkMul]

omit [NeZero M] in
theorem continuous_turn (e : L) (t : ℝ) : Continuous (turn e t) :=
  continuous_linkMul_config e _

def cost (β : ℝ) (e : L) (t : ℝ) (U : Ω) := linkMulDeltaAction χ β e (su2DiagRot t) U

theorem cost_formula (β : ℝ) (e : L) (t : ℝ) (U : Ω) :
    cost β e t U = β * (stapleSum e (turn e t U) - stapleSum e U) := by
  unfold cost linkMulDeltaAction stapleSum turn
  rw [Finset.sum_sub_distrib]

theorem cost_deriv (hm : 2 ≤ M) (β : ℝ) (e : L) (t : ℝ) (U : Ω) :
    HasDerivAt (fun τ ↦ cost β e τ U) (-β * linkForce e (turn e t U)) t := by
  have hN : ∀ i, 2 ≤ N i := fun _ ↦ hm
  simp_rw [cost_formula,turn,stapleSum_rot hN,linkForce_rot hN]
  have h := ((((Real.hasDerivAt_cos t).mul_const (stapleSum e U)).sub
    ((Real.hasDerivAt_sin t).mul_const (linkForce e U))).sub_const (stapleSum e U)).const_mul β
  exact h.congr_deriv (by ring)

theorem finite_ward (β : ℝ) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    (W : Ω) {f : Ω → ℝ} (hf : Continuous f) (t : ℝ) :
    ∫ U, f (turn e t U) * Real.exp (cost β e t U) - f U
      ∂ballCondGibbsMeasure G₂ χ β M r z W = 0 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hq : Continuous (fun U ↦ f (turn e t U) * Real.exp (cost β e t U) - f U) :=
    ((hf.comp (continuous_turn e t)).mul
      (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hc β e _))).sub hf
  rw [(ballCondExpect_eq_integral_gibbs G₂ hc β M r z W).2 _ hq]
  have h := (ballCondExpect_linkVar_schwingerDyson_eq_zero hc β z he (su2DiagRot t) hf).1 W
  refine Eq.trans ?_ h
  congr 1
  funext U
  unfold turn cost
  ring

/-- Differentiation against the normalized Gibbs law on the ball.
The derivative hypothesis is along one circle. -/
theorem interior_ward (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {f df : Ω → ℝ}
    (hf : Continuous f) (hd : Continuous df)
    (hdiff : ∀ U t, HasDerivAt (fun τ ↦ f (turn e τ U)) (df (turn e t U)) t) :
    ballCondExpect G₂ χ β M r z (fun U ↦ df U - β * f U * linkForce e U) W = 0 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  let D (U : Ω) := df U - β * f U * linkForce e U
  let F (t : ℝ) (U : Ω) := f (turn e t U) * Real.exp (cost β e t U) - f U
  let dF (t : ℝ) (U : Ω) := D (turn e t U) * Real.exp (cost β e t U)
  have hc := continuous_charPlaq G₂ su2FundRep
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂ hc β M r z W
  have : IsProbabilityMeasure μ := hμ
  have hD : Continuous D :=
    hd.sub ((continuous_const.mul hf).mul (continuous_linkForce e))
  have hF (t) : Continuous (F t) :=
    ((hf.comp (continuous_turn e t)).mul
      (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hc β e _))).sub hf
  have hdF (t) : Continuous (dF t) :=
    (hD.comp (continuous_turn e t)).mul
      (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hc β e _))
  let H (p : Ω × Ω) :=
    D p.1 * Real.exp (β * (stapleSum e p.1 - stapleSum e p.2))
  have hH : Continuous H := (hD.comp continuous_fst).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_stapleSum e).comp continuous_fst).sub
        ((continuous_stapleSum e).comp continuous_snd))))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hb (U) (t) : ‖dF t U‖ ≤ C := by
    unfold dF
    rw [cost_formula]
    exact hC (turn e t U,U) (Set.mem_univ _)
  have h' (U) (t) : HasDerivAt (fun τ ↦ F τ U) (dF t U) t := by
    have h := ((hdiff U t).mul (cost_deriv hm β e t U).exp).sub_const (f U)
    exact h.congr_deriv (by dsimp only [D,dF]; ring)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := dF) (x₀ := (0 : ℝ)) (bound := fun _ ↦ C)
    (s := Set.univ) univ_mem
    (Eventually.of_forall fun t ↦ (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hdF 0).aestronglyMeasurable
    (Eventually.of_forall fun U t _ ↦ hb U t)
    (integrable_const _) (Eventually.of_forall fun U t _ ↦ h' U t)).2
  have hz : HasDerivAt (fun t ↦ ∫ U, F t U ∂μ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall (finite_ward β z he W hf))
  have heq : dF 0 = D := by
    funext U
    simp [dF,cost_formula,turn_zero]
  have hv := hder.unique hz
  rw [heq] at hv
  exact (hi D hD).symm.trans hv

/-- Minus the character at the quarter turn. For an incident plaquette
this is the derivative of the plaquette deficit along the link. -/
def pulse (e : L) (p : P) (U : Ω) := -χ (plaquetteHolonomy4D (turn e (Real.pi / 2) U) p)

omit [NeZero M] in
theorem continuous_pulse (e : L) (p : P) : Continuous (pulse e p) :=
  ((continuous_charPlaq G₂ su2FundRep).comp
    ((continuous_plaquetteHolonomy4D G₂ p).comp (continuous_turn e _))).neg

theorem sum_pulse (e : L) (U : Ω) :
    ∑ p ∈ linkStaplePlaquettes N e, pulse e p U = linkForce e U := by
  unfold pulse
  rw [Finset.sum_neg_distrib]
  rfl

theorem pulse_rot (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    (U : Ω) (t : ℝ) :
    pulse e p (turn e t U) =
      Real.sin t * χ (plaquetteHolonomy4D U p) + Real.cos t * pulse e p U := by
  have h := su2_plaq_rotation («N» := N) (fun _ ↦ hm) e U hp (Real.pi / 2 + t)
  rw [Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two] at h
  unfold pulse turn
  rw [linkMul_linkMul,su2DiagRot_mul,h]
  ring

theorem pulse_deriv (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ pulse e p (turn e τ U)) (χ (plaquetteHolonomy4D (turn e t U) p)) t := by
  simp_rw [pulse_rot hm hp]
  have h := ((Real.hasDerivAt_sin t).mul_const (χ (plaquetteHolonomy4D U p))).add
    ((Real.hasDerivAt_cos t).mul_const (pulse e p U))
  exact h.congr_deriv (by
    unfold pulse turn
    rw [su2_plaq_rotation («N» := N) (fun _ ↦ hm) e U hp t]
    ring)

def product (β : ℝ) (e : L) (p : P) (U : Ω) := β * pulse e p U * linkForce e U

theorem continuous_product (β : ℝ) (e : L) (p : P) : Continuous (product β e p) :=
  (continuous_const.mul (continuous_pulse e p)).mul (continuous_linkForce e)

theorem conditional_product (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) {p : P} (hp : p ∈ linkStaplePlaquettes N e) (W : Ω) :
    ballCondExpect G₂ χ β M r z (fun U ↦ χ (plaquetteHolonomy4D U p)) W =
      ballCondExpect G₂ χ β M r z (product β e p) W := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have h₁ : Continuous (fun U : Ω ↦ χ (plaquetteHolonomy4D U p)) :=
    hc.comp (continuous_plaquetteHolonomy4D G₂ p)
  have h := interior_ward hm β z he W (continuous_pulse e p) h₁ (pulse_deriv hm hp)
  have h₂ := continuous_product β e p
  apply sub_eq_zero.mp
  rw [← ballCondExpect_sub G₂ hc β (r := r) z h₁ h₂ W]
  exact h

/-! ## Two distinct outgoing links at a vertex -/

def first (p : P) : L := (p.1,p.2.1.1)

theorem first_incident (p : P) : p ∈ linkStaplePlaquettes N (first p) := by
  rw [mem_linkStaplePlaquettes_iff]
  exact Finset.mem_insert_self _ _

omit [NeZero M] in
theorem first_image (hm : 2 ≤ M) (p : P) (U : Ω) (t : ℝ) :
    plaquetteHolonomy4D (turn (first p) t U) p = su2DiagRot t * plaquetteHolonomy4D U p :=
  plaquetteHolonomy4D_linkMul_first p hm _ U

omit [NeZero M] in
theorem first_pulse (hm : 2 ≤ M) (p : P) (U : Ω) :
    pulse (first p) p U = coordinate 2 (plaquetteHolonomy4D U p) := by
  rw [pulse,first_image hm,su2_charPlaq_diagRot_mul,Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  let u := plaquetteHolonomy4D U p
  have h := (coordinate_pair _ _ (su2_col0_normSq_sum u)).2.2
  rw [← su2_eq_su2OfPair u] at h
  change -(0 * χ u - 2 * 1 * (u.1.1 0 0).im) = coordinate 2 u
  rw [h]
  ring

omit [NeZero M] in
theorem pulse_sq (hm : 2 ≤ M) (p : P) (U : Ω) :
    pulse (first p) p U ^ 2 ≤ 4 * (2 - χ (plaquetteHolonomy4D U p)) := by
  let u := plaquetteHolonomy4D U p
  rw [first_pulse hm]
  have hh := Finset.single_le_sum (f := fun i ↦ coordinate i u ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  rw [pauli_square] at hh
  change coordinate 2 u ^ 2 ≤ 4 * (2 - χ u)
  linarith only [hh,sq_nonneg (2 - χ u)]

def fourth (p : P) : L := (p.1,p.2.1.2)

theorem fourth_incident (p : P) : p ∈ linkStaplePlaquettes N (fourth p) := by
  simp [linkStaplePlaquettes,fourth]

omit [NeZero M] in
theorem fourth_pulse (hm : 2 ≤ M) (p : P) (U : Ω) :
    pulse (fourth p) p U = -pulse (first p) p U := by
  unfold pulse
  rw [first_image hm]
  unfold turn fourth
  rw [plaquetteHolonomy4D_linkMul_fourth p hm,su2_charPlaq_comm,
    su2_charPlaq_diagRot_inv_mul,su2_charPlaq_diagRot_mul,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

omit [NeZero M] in
theorem distinct_steps (hm : 2 ≤ M) (x : Site4D N) {i j : Fin 4} (hi : i < j) :
    shiftSite4D x i ≠ shiftSite4D x j := by
  intro he
  have h := congrFun he i
  rw [shiftSite4D,shiftSite4D,Function.update_self,Function.update_of_ne hi.ne] at h
  exact (Aperanton.ClaySpecCellReflection4D.zmod_one_ne_zero (show 2 ≤ N i from hm))
    (by linear_combination h)

/-- These two links have exactly one plaquette in common, even at side two. -/
theorem common_face (hm : 2 ≤ M) {p q : P}
    (h : q ∈ linkStaplePlaquettes N (first p))
    (h' : q ∈ linkStaplePlaquettes N (fourth p)) : q = p := by
  rcases p with ⟨x,⟨⟨μ,ν⟩,hlt⟩⟩
  rcases q with ⟨y,⟨⟨i,j⟩,hij⟩⟩
  change i < j at hij
  change μ < ν at hlt
  simp only [linkStaplePlaquettes,first,fourth,Finset.mem_filter,Finset.mem_univ,true_and,
    Prod.mk.injEq] at h h'
  have hi : i = μ ∨ j = μ := by tauto
  have hj : i = ν ∨ j = ν := by tauto
  obtain ⟨rfl,rfl⟩ : i = μ ∧ j = ν := by omega
  have hxy : y = x := by
    by_contra hx
    have hn := distinct_steps hm y hij
    have hij' := hij.ne
    have hji := hij.ne'
    simp only [hx,hij',hji,or_false,false_or,and_false,and_true] at h h'
    exact hn (h'.trans h.symm)
  subst y
  rfl

omit [NeZero M] in
theorem turn_comm {e f : L} (h : e ≠ f) (t u : ℝ) (U : Ω) :
    turn f t (turn e u U) = turn e u (turn f t U) := by
  funext i
  unfold turn linkMul
  by_cases hi : i = e
  · subst i
    simp [h]
  simp [hi]

theorem pulse_off {e f : L} (h : e ≠ f) {p : P} (hp : p ∉ linkStaplePlaquettes N e)
    (U : Ω) (t : ℝ) : pulse f p (turn e t U) = pulse f p U := by
  unfold pulse
  rw [turn_comm h]
  exact congrArg (fun u ↦ -χ u)
    (plaquetteHolonomy4D_linkMul_of_not_mem_staple e _ _ hp)

theorem force_turn (hm : 2 ≤ M) (p : P) (U : Ω) (t : ℝ) :
    linkForce (fourth p) (turn (first p) t U) =
      linkForce (fourth p) U + pulse (first p) p U - pulse (first p) p (turn (first p) t U) := by
  have hn : first p ≠ fourth p := fun h ↦ (ne_of_lt p.2.2) (congrArg Prod.snd h)
  have h (V : Ω) : linkForce (fourth p) V =
      ∑ q ∈ (linkStaplePlaquettes N (fourth p)).erase p, pulse (fourth p) q V -
        pulse (first p) p V := by
    rw [← sum_pulse,← Finset.sum_erase_add _ _ (fourth_incident p),fourth_pulse hm,sub_eq_add_neg]
  have he :
      ∑ q ∈ (linkStaplePlaquettes N (fourth p)).erase p, pulse (fourth p) q (turn (first p) t U) =
      ∑ q ∈ (linkStaplePlaquettes N (fourth p)).erase p, pulse (fourth p) q U := by
    refine Finset.sum_congr rfl fun q hq ↦ pulse_off hn (fun h' ↦ ?_) U t
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hq
    exact hne (common_face hm h' hin)
  rw [h,h U,he]
  ring

/-- The negative product of the outgoing forces at the corner, scaled by β. -/
def corner (β : ℝ) (p : P) (U : Ω) :=
  β * (-linkForce (fourth p) U) * linkForce (first p) U

theorem continuous_corner (β : ℝ) (p : P) : Continuous (corner β p) :=
  (continuous_const.mul (continuous_linkForce _).neg).mul (continuous_linkForce _)

theorem corner_deriv (hm : 2 ≤ M) (p : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ -linkForce (fourth p) (turn (first p) τ U))
      (χ (plaquetteHolonomy4D (turn (first p) t U) p)) t := by
  have h := (pulse_deriv hm (first_incident p) U t).sub_const
    (linkForce (fourth p) U + pulse (first p) p U)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [force_turn hm]
  ring

/-- The two outgoing links have the same base point and both belong to the ball. -/
theorem conditional_corner (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {p : P}
    (he : ballLinkPred M r z (first p)) (W : Ω) :
    ballCondExpect G₂ χ β M r z (fun U ↦ χ (plaquetteHolonomy4D U p)) W =
      ballCondExpect G₂ χ β M r z (corner β p) W := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hf : Continuous (fun U : Ω ↦ -linkForce (fourth p) U) := (continuous_linkForce _).neg
  have hd : Continuous (fun U : Ω ↦ χ (plaquetteHolonomy4D U p)) :=
    hc.comp (continuous_plaquetteHolonomy4D G₂ p)
  apply sub_eq_zero.mp
  rw [← ballCondExpect_sub G₂ hc β (r := r) z hd (continuous_corner β p) W]
  exact interior_ward hm β z he W hf hd (corner_deriv hm p)

theorem force_centred (hm : 2 ≤ M) {β : ℝ} (hb : 0 < β) (z : Site4D N)
    {e : L} (he : ballLinkPred M r z e) (W : Ω) :
    ballCondExpect G₂ χ β M r z (linkForce e) W = 0 := by
  have h := interior_ward hm β z he W (f := fun _ ↦ -(β⁻¹)) (df := fun _ ↦ 0)
    continuous_const continuous_const (fun _ t ↦ hasDerivAt_const t _)
  have heq : (fun U : Ω ↦ (0 : ℝ) - β * -β⁻¹ * linkForce e U) = linkForce e := by
    funext U
    rw [mul_neg,mul_inv_cancel₀ hb.ne']
    ring
  rwa [heq] at h

/-- Conditional orthogonality for an arbitrary observable invariant under
the diagonal rotation of the chosen link. -/
theorem force_invariant (hm : 2 ≤ M) {β : ℝ} (hb : 0 < β) (z : Site4D N)
    {e : L} (he : ballLinkPred M r z e) (W : Ω) {f : Ω → ℝ} (hf : Continuous f)
    (hin : ∀ U t, f (turn e t U) = f U) :
    ballCondExpect G₂ χ β M r z (fun U ↦ f U * linkForce e U) W = 0 := by
  have h := interior_ward hm β z he W (f := fun U ↦ -β⁻¹ * f U) (df := fun _ ↦ 0)
    (continuous_const.mul hf) continuous_const (fun U t ↦ by
      simp_rw [hin]
      exact hasDerivAt_const t _)
  have heq : (fun U : Ω ↦ (0 : ℝ) - β * (-β⁻¹ * f U) * linkForce e U) =
      fun U ↦ f U * linkForce e U := by
    funext U
    rw [← mul_assoc β,mul_neg,mul_inv_cancel₀ hb.ne']
    ring
  rwa [heq] at h

theorem force_disjoint (hm : 2 ≤ M) {β : ℝ} (hb : 0 < β) (z : Site4D N)
    {e f : L} (he : ballLinkPred M r z e) (hne : e ≠ f)
    (h : Disjoint (linkStaplePlaquettes N e) (linkStaplePlaquettes N f)) (W : Ω) :
    ballCondExpect G₂ χ β M r z (fun U ↦ linkForce f U * linkForce e U) W = 0 := by
  refine force_invariant hm hb z he W (continuous_linkForce f) fun U t ↦ ?_
  rw [← sum_pulse,← sum_pulse]
  exact Finset.sum_congr rfl fun p hp ↦
    pulse_off hne (fun h' ↦ Finset.disjoint_left.mp h h' hp) U t

theorem conditional_diagonal (hm : 2 ≤ M) (β : ℝ) (z : Site4D N)
    {e : L} (he : ballLinkPred M r z e) (W : Ω) :
    ballCondExpect G₂ χ β M r z (stapleSum e) W =
      ballCondExpect G₂ χ β M r z (fun U ↦ β * linkForce e U * linkForce e U) W := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hd (U : Ω) (t : ℝ) :
      HasDerivAt (fun τ ↦ linkForce e (turn e τ U)) (stapleSum e (turn e t U)) t := by
    have hN : ∀ i, 2 ≤ N i := fun _ ↦ hm
    simp_rw [turn,linkForce_rot hN,stapleSum_rot hN]
    have h := ((Real.hasDerivAt_sin t).mul_const (stapleSum e U)).add
      ((Real.hasDerivAt_cos t).mul_const (linkForce e U))
    exact h.congr_deriv (by ring)
  have hf := continuous_linkForce e
  have hg : Continuous (fun U ↦ β * linkForce e U * linkForce e U) :=
    (continuous_const.mul hf).mul hf
  apply sub_eq_zero.mp
  rw [← ballCondExpect_sub G₂ hc β (r := r) z (continuous_stapleSum e) hg W]
  exact interior_ward hm β z he W hf (continuous_stapleSum e) hd

/-! ## The insertion on the 24 faces of the cube -/

def tile (z : Site4D N) (a : CubeFace4D) : P := (cubeShiftSite z a.1.1,a.1.2)

omit [NeZero M] in
theorem tile_inside (hm : 2 ≤ M) (hr : 1 ≤ r) (z : Site4D N) (a : CubeFace4D) :
    ballLinkPred M r z (first (tile z a)) := by
  have : Fact (1 < M) := ⟨hm⟩
  unfold ballLinkPred torusInfDist
  refine Finset.sup_le fun i _ ↦ ?_
  let x : ZMod M := z i
  change torusCoordDist M x (x + if a.1.1 i then 1 else 0) ≤ r
  unfold torusCoordDist
  refine (min_le_right _ _).trans ?_
  cases a.1.1 i <;> simp [ZMod.val_one,hr]

def source (β : ℝ) (z : Site4D N) (U : Ω) :=
  (∑ a, corner β (tile z a) U) / 48

theorem continuous_source (β : ℝ) (z : Site4D N) : Continuous (source β z) :=
  (continuous_finsetSum _ fun a _ ↦ continuous_corner β (tile z a)).div_const _

theorem conditional_cube (hm : 2 ≤ M) (β : ℝ) (hr : 1 ≤ r) (z : Site4D N) (W : Ω) :
    ballCondExpect G₂ χ β M r z (plaqCubeCellField χ z) W =
      ballCondExpect G₂ χ β M r z (source β z) W := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  have hc := continuous_charPlaq G₂ su2FundRep
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂ hc β M r z W
  have : IsProbabilityMeasure μ := hμ
  let f (a : CubeFace4D) (U : Ω) := χ (plaquetteHolonomy4D U (tile z a))
  let g (a : CubeFace4D) := corner β (tile z a)
  have hf (a) : Continuous (f a) := hc.comp (continuous_plaquetteHolonomy4D G₂ _)
  have hg (a) : Continuous (g a) := continuous_corner _ _
  have ht (a) : (∫ U, f a U ∂μ) = ∫ U, g a U ∂μ :=
    (hi _ (hf a)).trans ((conditional_corner hm β z (tile_inside hm hr z a)
      W).trans (hi _ (hg a)).symm)
  have h₁ : χ 1 = 2 := by simpa using charPlaq_one_dim su2FundRep
  have he : plaqCubeCellField χ z = fun U ↦ (∑ a, f a U) / 48 := by
    funext U
    unfold plaqCubeCellField
    rw [h₁,show (24 : ℝ) * 2 = 48 by norm_num]
    rfl
  rw [← hi _ (continuous_plaqCubeCellField hc z),← hi _ (continuous_source β z),he]
  change (∫ U, (∑ a, f a U) / 48 ∂μ) = ∫ U, (∑ a, g a U) / 48 ∂μ
  have hint {v : Ω → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_div,integral_div,integral_finsetSum _ (fun a _ ↦ hint (hf a)),
    integral_finsetSum _ (fun a _ ↦ hint (hg a))]
  simp_rw [ht]

theorem mean_cube (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) :
    ymExpect4D G₂ χ β N (plaqCubeCellField χ z) = ymExpect4D G₂ χ β N (source β z) := by
  have hc := continuous_charPlaq G₂ su2FundRep
  rw [← ymExpect4D_ballCondExpect_eq G₂ hc β (r := 1) z (continuous_plaqCubeCellField hc z),
    ← ymExpect4D_ballCondExpect_eq G₂ hc β (r := 1) z (continuous_source β z)]
  exact congrArg _ (funext (conditional_cube hm β (le_refl 1) z))

/-- A signed quadratic insertion with the exact shell projection of the cube. -/
def response (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (W : Link4D (cube4 M) → G₂) :=
  ballCondExpect G₂ χ β M r 0 (source β 0) W -
    ymExpect4D G₂ χ β (cube4 M) (source β 0)

theorem shell_response (hm : 2 ≤ M) (β : ℝ) (hr : 1 ≤ r) :
    shell M β r = response M β r := by
  funext W
  rw [shell_eq]
  change ballCondExpect G₂ χ β M r 0 (plaqCubeCellField χ 0) W -
    ymExpect4D G₂ χ β N (plaqCubeCellField χ 0) = _
  rw [conditional_cube hm β hr,mean_cube hm]
  rfl

theorem response_energy (hm : 2 ≤ M) (β : ℝ) (hr : 1 ≤ r) :
    raw β (Set.univ : Set Ω) r =
      ymExpect4D G₂ χ β N (fun W ↦ response M β r W ^ 2) := by
  rw [← raw_full,shell_response hm β hr]

theorem sparse_energy (hm : 2 ≤ M) (β : ℝ) (hr : 1 ≤ r) {S : Set Ω}
    (hS : IsOpen S) (hp : 0 < prob χ β S) :
    |ymExpect4D G₂ χ β N (fun W ↦ response M β r W ^ 2) - prob χ β S * raw β S r| ≤
      4 * prob χ β Sᶜ := by
  rw [← response_energy hm β hr]
  exact raw_excision β hS hp hr

end Ball

/-! ## The running sum in the full law -/

open Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D (fullRow)

def forceRow (M : ℕ) [NeZero M] (b : ℕ → ℝ) (j k : ℕ) :=
  b (j - k) ^ 2 * (((2 ^ k : ℕ) : ℝ) ^ 8 *
    ymExpect4D G₂ χ (b j) (box M j)
      (fun W ↦ response (twoLoopTorusSide M (fun i ↦ i) j) (b j) (2 ^ k) W ^ 2))

theorem full_force (M : ℕ) [NeZero M] (b : ℕ → ℝ) (j : ℕ) :
    fullRow M b j = forceRow M b j := by
  funext k
  have hm : 2 ≤ twoLoopTorusSide M (fun i ↦ i) j := by
    change 2 ≤ 2 * (2 ^ j * dyadicConfBase M j)
    exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by positivity) (dyadicConfBase_pos (NeZero.pos M) j))
  have h := response_energy hm (b j) (r := 2 ^ k)
    (pow_pos (by decide : (0 : ℕ) < 2) k)
  unfold fullRow running forceRow
  rw [signal_factor (show Continuous F₂.wilsonPlaq from continuous_charPlaq G₂ su2FundRep)]
  exact congrArg (fun x ↦ b (j - k) ^ 2 * (((2 ^ k : ℕ) : ℝ) ^ 8 * x)) h

/-- Equality also covers vanishing prediction energies. -/
theorem loss_sum_force (M : ℕ) [NeZero M] (b : ℕ → ℝ) (j n : ℕ) :
    ∑ k ∈ Finset.range n, loss (fullRow M b j) k =
      ∑ k ∈ Finset.range n, loss (forceRow M b j) k := by
  rw [full_force]

end
end Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
