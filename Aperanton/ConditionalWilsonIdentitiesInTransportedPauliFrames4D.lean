/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneStepLinkAverage4D
import Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
import Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D

/-!
# Conditional Wilson identities in transported Pauli frames

Remove the staple weight of one interior link. Its remaining conditional
law is invariant under multipliers that depend on all the other links.
Differentiate the three rotations in such a frame. The resulting force
is a signed sum of transported plaquette components. A face touching
the chosen link uses the frame at that link transported back along the
adjoining edge, if necessary. Every other face may choose its own frame
without reading the varied link.

The identities below hold at every exterior and every power of a signed
linear combination of these components. In the second moment the contact
term is the boundary incidence times the conditional character. The
correction to twice the incidence admits an exponential moment at the
full coupling on even tori of side at least four.
-/

namespace Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

/-! ## Conditional integration along a single link -/

def Fixed {X : Type*} (e : L) (g : Ω → X) : Prop :=
  ∀ (v : G₂) U, g (linkMul e v U) = g U

omit [NeZero M] in
theorem link_cont (e : L) {g : Ω → G₂} (hg : Continuous g) :
    Continuous (fun U ↦ linkMul e (g U) U) :=
  (OneStep4D.continuous_linkMul_joint e).comp (hg.prodMk continuous_id)

def weight (β : ℝ) (e : L) (U : Ω) := Real.exp (-(β * stapleSum e U))

theorem weight_cont (β : ℝ) (e : L) : Continuous (weight β e) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_stapleSum e)).neg

theorem weight_move (β : ℝ) (e : L) (v : G₂) (U : Ω) :
    weight β e (linkMul e v U) * Real.exp (linkMulDeltaAction χ β e v U) =
      weight β e U := by
  unfold weight linkMulDeltaAction stapleSum
  rw [← Real.exp_add,Finset.sum_sub_distrib]
  congr 1
  ring

local notation "law" => ballCondGibbsMeasure G₂ χ

theorem fixed_move (β : ℝ) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    (W : Ω) {f : Ω → ℝ} (hf : Continuous f) (v : G₂) :
    (∫ U, f (linkMul e v U) * weight β e U ∂law β M r z W) =
      ∫ U, f U * weight β e U ∂law β M r z W := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have hw := weight_cont β e
  have h₁ : Continuous (fun U ↦ f (linkMul e v U) * weight β e U) :=
    (hf.comp (continuous_linkMul_config e v)).mul hw
  have h₂ : Continuous (fun U ↦ f U * weight β e U) := hf.mul hw
  obtain ⟨hp,hi⟩ := ballCondExpect_eq_integral_gibbs G₂ hc β M r z W
  have h := (ballCondExpect_linkVar_schwingerDyson_eq_zero hc β z he v h₂).1 W
  apply sub_eq_zero.mp
  rw [← integral_sub (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hi _ (show Continuous (fun U ↦ f (linkMul e v U) * weight β e U - f U * weight β e U)
      from h₁.sub h₂)]
  refine Eq.trans ?_ h
  congr 1
  funext U
  have hh := congrArg (f (linkMul e v U) * ·) (weight_move β e v U)
  linarith only [hh]

theorem average_move (β : ℝ) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    (W : Ω) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, f U * weight β e U ∂law β M r z W) =
      ∫ U, (∫ v, f (linkMul e v U) * weight β e U ∂probHaar G₂) ∂law β M r z W := by
  have hp := (ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W).1
  have hc : Continuous (fun p : G₂ × Ω ↦ f (linkMul e p.1 p.2) * weight β e p.2) :=
    (hf.comp (OneStep4D.continuous_linkMul_joint e)).mul ((weight_cont β e).comp continuous_snd)
  have hi : Integrable (Function.uncurry fun (v : G₂) (U : Ω) ↦ f (linkMul e v U) * weight β e U)
      ((probHaar G₂).prod (law β M r z W)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_integral_swap hi]
  simp_rw [fixed_move β z he W hf]
  rw [integral_const,probReal_univ,one_smul]

/-- The multiplier at the chosen link can be read from all the other
links of the configuration, with every exterior held fixed. -/
theorem skew_move (β : ℝ) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    (W : Ω) {g : Ω → G₂} (hg : Continuous g) (hge : Fixed e g)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, f (linkMul e (g U) U) * weight β e U ∂law β M r z W) =
      ∫ U, f U * weight β e U ∂law β M r z W := by
  have h : Continuous (fun U ↦ f (linkMul e (g U) U)) := hf.comp (link_cont e hg)
  rw [average_move β z he W h,average_move β z he W hf]
  apply integral_congr_ae
  filter_upwards with U
  simp_rw [hge _,linkMul_linkMul]
  exact integral_mul_left_eq_self (μ := probHaar G₂)
    (fun v ↦ f (linkMul e v U) * weight β e U) (g U)

theorem skew_ward (β : ℝ) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    (W : Ω) {g : Ω → G₂} (hg : Continuous g) (hge : Fixed e g)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, f (linkMul e (g U) U) *
      Real.exp (β * (stapleSum e (linkMul e (g U) U) - stapleSum e U)) ∂law β M r z W) =
        ∫ U, f U ∂law β M r z W := by
  have h := skew_move β z he W hg hge
    (show Continuous (fun U ↦ f U * Real.exp (β * stapleSum e U)) from
      hf.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_stapleSum e))))
  have hj (U V : Ω) : f V * Real.exp (β * stapleSum e V) * weight β e U =
      f V * Real.exp (β * (stapleSum e V - stapleSum e U)) := by
    rw [weight,mul_assoc,← Real.exp_add,mul_sub,sub_eq_add_neg]
  simp_rw [hj,sub_self,mul_zero,Real.exp_zero,mul_one] at h
  exact h

/-! ## Three rotations in the frame at the link -/

theorem pauli_add (i : Fin 3) (s t : ℝ) :
    su2PauliRot i s * su2PauliRot i t = su2PauliRot i (s + t) := by
  have hP : su2PauliMat i ^ 2 = 1 :=
    (su2AxisTwist_at_pi_eq_neg_one_and_periodic (su2PauliVec_unit i)).1
  have h : (Complex.I • su2PauliMat i) * (Complex.I • su2PauliMat i) =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sq] at hP
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hP, neg_one_smul]
  apply Subtype.ext
  apply Subtype.ext
  change (su2PauliRot i s).1.1 * (su2PauliRot i t).1.1 = (su2PauliRot i (s + t)).1.1
  rw [su2PauliRot_mat,su2PauliRot_mat,su2PauliRot_mat]
  let A := Complex.I • su2PauliMat i
  have hh : A * A = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := h
  change ((Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s : ℂ) • A) *
      ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • A) =
      (Real.cos (s + t) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin (s + t) : ℂ) • A
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,hh,Real.cos_add,
    Real.sin_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,sub_smul,add_smul,
    smul_smul,smul_neg,mul_comm]
  abel

def rotation (g : G₂) (i : Fin 3) (t : ℝ) :=
  g⁻¹ * su2PauliRot i t * g

theorem rotation_zero (g : G₂) (i : Fin 3) : rotation g i 0 = 1 := by
  simp [rotation,su2PauliRot_zero]

theorem rotation_add (g : G₂) (i : Fin 3) (s t : ℝ) :
    rotation g i s * rotation g i t = rotation g i (s + t) := by
  unfold rotation
  rw [← pauli_add]
  group

theorem rotation_inv (g : G₂) (i : Fin 3) (t : ℝ) :
    (rotation g i t)⁻¹ = rotation g i (-t) := by
  simp [rotation,su2PauliRot_inv,mul_assoc]

theorem char_pauli (i : Fin 3) (t : ℝ) (u : G₂) :
    χ (su2PauliRot i t * u) = Real.cos t * χ u - Real.sin t * coordinate i u := by
  rw [coordinate_matrix]
  have h := charPlaq_su2AxisGroup_mul (su2PauliVec_unit i) t u
  change χ (su2PauliRot i t * u) =
    Real.cos t * χ u + Real.sin t * (Matrix.trace ((Complex.I • su2PauliMat i) * u.1.1)).re at h
  rw [h]
  ring

theorem char_rotation (g : G₂) (i : Fin 3) (t : ℝ) (u : G₂) :
    χ (rotation g i t * u) = Real.cos t * χ u - Real.sin t * reading g i u := by
  have h : χ (g * u * g⁻¹) = χ u := by
    rw [su2_charPlaq_comm,← mul_assoc,inv_mul_cancel,one_mul]
  unfold rotation
  rw [mul_assoc (g⁻¹ * _) g u,su2_charPlaq_cyclic,char_pauli,reading_eq]
  simp only [h]

theorem char_between (a b g : G₂) (i : Fin 3) (t : ℝ) :
    χ (a * rotation g i t * b) =
      Real.cos t * χ (a * b) - Real.sin t * reading g i (b * a) := by
  rw [su2_charPlaq_cyclic,char_rotation,su2_charPlaq_comm a b]

def move (e : L) (g : Ω → G₂) (i : Fin 3) (t : ℝ) (U : Ω) :=
  linkMul e (rotation (g U) i t) U

omit [NeZero M] in
theorem move_cont (e : L) {g : Ω → G₂} (hg : Continuous g) (i : Fin 3) (t : ℝ) :
    Continuous (move e g i t) :=
  link_cont e ((hg.inv.mul continuous_const).mul hg)

omit [NeZero M] in
theorem move_zero (e : L) (g : Ω → G₂) (i : Fin 3) (U : Ω) :
    move e g i 0 U = U := by
  funext f
  simp [move,rotation_zero,linkMul]

omit [NeZero M] in
theorem move_add {e : L} {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (s t : ℝ) (U : Ω) :
    move e g i s (move e g i t U) = move e g i (s + t) U := by
  unfold move
  rw [hge,linkMul_linkMul,rotation_add]

def face (p : P) (U : Ω) := χ (plaquetteHolonomy4D U p)

omit [NeZero M] in
theorem face_cont (p : P) : Continuous (face p) :=
  (continuous_charPlaq G₂ su2FundRep).comp (continuous_plaquetteHolonomy4D G₂ p)

def kick (e : L) (g : Ω → G₂) (i : Fin 3) (p : P) (U : Ω) :=
  -face p (move e g i (Real.pi / 2) U)

omit [NeZero M] in
theorem kick_cont (e : L) {g : Ω → G₂} (hg : Continuous g) (i : Fin 3) (p : P) :
    Continuous (kick e g i p) := ((face_cont p).comp (move_cont e hg i _)).neg

theorem incident_move (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    (g : Ω → G₂) (i : Fin 3) (t : ℝ) (U : Ω) :
    face p (move e g i t U) = Real.cos t * face p U - Real.sin t * kick e g i p U := by
  unfold kick face move
  rcases plaquetteHolonomy4D_linkMul_shape («N» := N) (fun _ ↦ hm) e U hp with
    ⟨a,b,hab,h⟩ | ⟨a,b,hab,h⟩
  · rw [h,h,← hab,char_between,char_between,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  rw [h,h,← hab,rotation_inv,rotation_inv,char_between,char_between,
    Real.sin_neg,Real.cos_neg,Real.sin_neg,Real.cos_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem kick_move (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (t : ℝ) (U : Ω) :
    kick e g i p (move e g i t U) = Real.sin t * face p U + Real.cos t * kick e g i p U := by
  rw [kick,move_add hge,incident_move hm hp,Real.cos_add,Real.sin_add,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

def force (e : L) (g : Ω → G₂) (i : Fin 3) (U : Ω) :=
  ∑ p ∈ linkStaplePlaquettes N e, kick e g i p U

theorem force_cont (e : L) {g : Ω → G₂} (hg : Continuous g) (i : Fin 3) :
    Continuous (force e g i) :=
  continuous_finsetSum _ fun _ _ ↦ kick_cont e hg i _

theorem kick_deriv (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ kick e g i p (move e g i τ U)) (face p (move e g i t U)) t := by
  simp_rw [kick_move hm hp hge]
  have h := ((Real.hasDerivAt_sin t).mul_const (face p U)).add
    ((Real.hasDerivAt_cos t).mul_const (kick e g i p U))
  exact h.congr_deriv (by rw [incident_move hm hp]; ring)

theorem face_deriv (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ face p (move e g i τ U)) (-kick e g i p (move e g i t U)) t := by
  simp_rw [incident_move hm hp]
  have h := ((Real.hasDerivAt_cos t).mul_const (face p U)).sub
    ((Real.hasDerivAt_sin t).mul_const (kick e g i p U))
  exact h.congr_deriv (by rw [kick_move hm hp hge]; ring)

def changeCost (β : ℝ) (e : L) (g : Ω → G₂) (i : Fin 3) (t : ℝ) (U : Ω) :=
  β * (stapleSum e (move e g i t U) - stapleSum e U)

theorem cost_cont (β : ℝ) (e : L) {g : Ω → G₂} (hg : Continuous g) (i : Fin 3) (t : ℝ) :
    Continuous (changeCost β e g i t) :=
  continuous_const.mul (((continuous_stapleSum e).comp (move_cont e hg i t)).sub
    (continuous_stapleSum e))

theorem changeCost_deriv (hm : 2 ≤ M) (β : ℝ) {e : L} {g : Ω → G₂} (hge : Fixed e g)
    (i : Fin 3) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ changeCost β e g i τ U) (-β * force e g i (move e g i t U)) t := by
  have h := HasDerivAt.fun_sum (u := linkStaplePlaquettes N e)
    fun _ hp ↦ face_deriv hm hp hge i U t
  exact ((h.sub_const (stapleSum e U)).const_mul β).congr_deriv (by
    rw [Finset.sum_neg_distrib,mul_neg,neg_mul]
    rfl)

/-- Differentiation against the normalized Gibbs law on the ball.
The frame may depend on all links other than the one being varied. -/
theorem moving_ward (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {g : Ω → G₂}
    (hg : Continuous g) (hge : Fixed e g) (i : Fin 3) {f df : Ω → ℝ}
    (hf : Continuous f) (hd : Continuous df)
    (hdiff : ∀ U t, HasDerivAt (fun τ ↦ f (move e g i τ U)) (df (move e g i t U)) t) :
    ballCondExpect G₂ χ β M r z (fun U ↦ df U - β * f U * force e g i U) W = 0 := by
  let μ := ballCondGibbsMeasure G₂ χ β M r z W
  let D (U : Ω) := df U - β * f U * force e g i U
  let F (t : ℝ) (U : Ω) := f (move e g i t U) * Real.exp (changeCost β e g i t U) - f U
  let dF (t : ℝ) (U : Ω) := D (move e g i t U) * Real.exp (changeCost β e g i t U)
  have hc := continuous_charPlaq G₂ su2FundRep
  obtain ⟨hμ,hi⟩ := ballCondExpect_eq_integral_gibbs G₂ hc β M r z W
  have : IsProbabilityMeasure μ := hμ
  have hD : Continuous D :=
    hd.sub ((continuous_const.mul hf).mul (force_cont e hg i))
  have hF (t) : Continuous (F t) :=
    ((hf.comp (move_cont e hg i t)).mul
      (Real.continuous_exp.comp (cost_cont β e hg i t))).sub hf
  have hdF (t) : Continuous (dF t) :=
    (hD.comp (move_cont e hg i t)).mul
      (Real.continuous_exp.comp (cost_cont β e hg i t))
  let H (p : Ω × Ω) :=
    D p.1 * Real.exp (β * (stapleSum e p.1 - stapleSum e p.2))
  have hH : Continuous H := (hD.comp continuous_fst).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_stapleSum e).comp continuous_fst).sub
        ((continuous_stapleSum e).comp continuous_snd))))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hb (U) (t) : ‖dF t U‖ ≤ C := by
    unfold dF
    unfold changeCost
    exact hC (move e g i t U,U) (Set.mem_univ _)
  have h' (U) (t) : HasDerivAt (fun τ ↦ F τ U) (dF t U) t := by
    have h := ((hdiff U t).mul (changeCost_deriv hm β hge i U t).exp).sub_const (f U)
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
      (Eventually.of_forall fun t ↦ by
        have hc' : Continuous (fun U ↦ rotation (g U) i t) :=
          (hg.inv.mul continuous_const).mul hg
        have hfix : Fixed e (fun U ↦ rotation (g U) i t) := fun v U ↦ by simp only [hge v U]
        have hmove := skew_ward β z he W hc' hfix hf
        have hi' : Integrable (fun U ↦ f (move e g i t U) *
            Real.exp (changeCost β e g i t U)) μ :=
          (show Continuous (fun U ↦ f (move e g i t U) *
            Real.exp (changeCost β e g i t U)) from (hf.comp (move_cont e hg i t)).mul
              (Real.continuous_exp.comp (cost_cont β e hg i t))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        dsimp only [F]
        rw [integral_sub hi'
          (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact sub_eq_zero.mpr hmove)
  have heq : dF 0 = D := by
    funext U
    simp [dF,changeCost,move_zero]
  have hv := hder.unique hz
  rw [heq] at hv
  exact (hi D hD).symm.trans hv

/-! ## The incidence signs of the four sides -/

def sideB (p : P) : L := (shiftSite4D p.1 p.2.1.1,p.2.1.2)

def sideC (p : P) : L := (shiftSite4D p.1 p.2.1.2,p.2.1.1)

def incidence (e : L) (p : P) : ℝ :=
  if p ∈ linkStaplePlaquettes N e then
    if e = first p ∨ e = sideB p then 1 else -1
  else 0

/-- For an incident face move its frame back to the base of the face
using the one adjoining link if needed. -/
def baseFrame (e : L) (g : Ω → G₂) (v : P → Ω → G₂) (p : P) (U : Ω) :=
  if p ∈ linkStaplePlaquettes N e then
    if e = sideB p then g U * (U (first p))⁻¹
    else if e = sideC p then g U * (U (fourth p))⁻¹
    else g U
  else v p U

theorem baseFrame_cont (e : L) {g : Ω → G₂} {v : P → Ω → G₂}
    (hg : Continuous g) (hv : ∀ p, Continuous (v p)) (p : P) :
    Continuous (baseFrame e g v p) := by
  unfold baseFrame
  split_ifs
  · exact hg.mul (continuous_apply _).inv
  · exact hg.mul (continuous_apply _).inv
  · exact hg
  exact hv p

def field (b : P → Ω → G₂) (i : Fin 3) (p : P) (U : Ω) :=
  reading (b p U) i (plaquetteHolonomy4D U p)

theorem reading_char (g : G₂) (i : Fin 3) (u : G₂) :
    reading g i u = -χ (rotation g i (Real.pi / 2) * u) := by
  rw [char_rotation,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

omit [NeZero M] in
theorem field_cont {b : P → Ω → G₂} (hb : ∀ p, Continuous (b p)) (i : Fin 3) (p : P) :
    Continuous (field b i p) := by
  unfold field
  simp_rw [reading_char]
  exact ((continuous_charPlaq G₂ su2FundRep).comp
    ((((hb p).inv.mul continuous_const).mul (hb p)).mul
      (continuous_plaquetteHolonomy4D G₂ p))).neg

omit [NeZero M] in
theorem sides_distinct (hm : 2 ≤ M) (p : P) :
    first p ≠ sideB p ∧ first p ≠ sideC p ∧ first p ≠ fourth p ∧
    sideB p ≠ sideC p ∧ sideB p ≠ fourth p ∧ sideC p ≠ fourth p := by
  have h := ne_of_lt p.2.2
  have h₁ := shiftSite4D_ne_self p.1 p.2.1.1 hm
  have h₂ := shiftSite4D_ne_self p.1 p.2.1.2 hm
  exact ⟨fun h' ↦ h (congrArg Prod.snd h'),fun h' ↦ h₂ (congrArg Prod.fst h'.symm),
    fun h' ↦ h (congrArg Prod.snd h'),fun h' ↦ h (congrArg Prod.snd h'.symm),
    fun h' ↦ h₁ (congrArg Prod.fst h'),fun h' ↦ h (congrArg Prod.snd h')⟩

omit [NeZero M] in
theorem sideB_image (hm : 2 ≤ M) (p : P) (a : G₂) (U : Ω) :
    plaquetteHolonomy4D (linkMul (sideB p) a U) p =
      (U (first p) * a * (U (first p))⁻¹) * plaquetteHolonomy4D U p := by
  obtain ⟨h₁,_,_,h₂,h₃,_⟩ := sides_distinct hm p
  have heq (V : Ω) : plaquetteHolonomy4D V p =
      V (first p) * V (sideB p) * (V (sideC p))⁻¹ * (V (fourth p))⁻¹ := rfl
  rw [heq,heq]
  simp only [linkMul,h₁,Ne.symm h₂,Ne.symm h₃,↓reduceIte]
  group

omit [NeZero M] in
theorem sideC_image (hm : 2 ≤ M) (p : P) (a : G₂) (U : Ω) :
    plaquetteHolonomy4D (linkMul (sideC p) a U) p =
      plaquetteHolonomy4D U p * (U (fourth p) * a⁻¹ * (U (fourth p))⁻¹) := by
  obtain ⟨_,h₁,_,h₂,_,h₃⟩ := sides_distinct hm p
  have heq (V : Ω) : plaquetteHolonomy4D V p =
      V (first p) * V (sideB p) * (V (sideC p))⁻¹ * (V (fourth p))⁻¹ := rfl
  rw [heq,heq]
  simp only [linkMul,h₁,h₂,Ne.symm h₃,↓reduceIte]
  group

theorem incidence_sq {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e) :
    incidence e p ^ 2 = 1 := by
  rw [incidence,ite_eq_left hp]
  split_ifs <;> norm_num

theorem rotation_conj (g b : G₂) (i : Fin 3) (t : ℝ) :
    b * rotation g i t * b⁻¹ = rotation (g * b⁻¹) i t := by
  unfold rotation
  group

theorem kick_field (hm : 2 ≤ M) {e : L} {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    (g : Ω → G₂) (v : P → Ω → G₂) (i : Fin 3) (U : Ω) :
    kick e g i p U = incidence e p * field (baseFrame e g v) i p U := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := sides_distinct hm p
  have hh : e = first p ∨ e = sideB p ∨ e = sideC p ∨ e = fourth p := by
    rw [mem_linkStaplePlaquettes_iff] at hp
    simp only [plaqBoundary,Finset.mem_insert,Finset.mem_singleton] at hp
    exact hp
  unfold kick face move field baseFrame incidence
  simp only [ite_eq_left hp]
  rcases hh with rfl | rfl | rfl | rfl
  · simp only [hab,hac,true_or,↓reduceIte,one_mul]
    unfold first
    rw [Aperanton.PlaquetteSliceCumulant4D.plaquetteHolonomy4D_linkMul_first p hm,reading_char]
  · simp only [or_true,↓reduceIte,one_mul]
    rw [sideB_image hm,rotation_conj,reading_char]
  · simp only [hac.symm,hbc.symm,false_or,↓reduceIte]
    rw [sideC_image hm,su2_charPlaq_comm,rotation_inv,rotation_conj,char_rotation,
      Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  · simp only [had.symm,hbd.symm,hcd.symm,false_or,↓reduceIte]
    unfold fourth
    rw [Aperanton.PlaquetteSliceCumulant4D.plaquetteHolonomy4D_linkMul_fourth p hm,
      su2_charPlaq_comm,rotation_inv,char_rotation,
      Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring

def divergence (e : L) (w : P → ℝ) := ∑ p, incidence e p * w p

theorem force_divergence (hm : 2 ≤ M) (e : L) (g : Ω → G₂) (v : P → Ω → G₂)
    (i : Fin 3) (U : Ω) :
    force e g i U = divergence e (fun p ↦ field (baseFrame e g v) i p U) := by
  unfold force divergence
  refine Eq.trans (Finset.sum_congr rfl fun p hp ↦ kick_field hm hp g v i U) ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  simp only [incidence,ite_eq_right hp,zero_mul]

theorem field_deriv (hm : 2 ≤ M) {e : L} {g : Ω → G₂} (hge : Fixed e g)
    {v : P → Ω → G₂} (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p))
    (i : Fin 3) (p : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ field (baseFrame e g v) i p (move e g i τ U))
      (incidence e p * face p (move e g i t U)) t := by
  by_cases hp : p ∈ linkStaplePlaquettes N e
  · have hf (V : Ω) : field (baseFrame e g v) i p V = incidence e p * kick e g i p V := by
      rw [kick_field hm hp g v,← mul_assoc,← sq,incidence_sq hp,one_mul]
    simp_rw [hf]
    exact (kick_deriv hm hp hge i U t).const_mul _
  have h (τ : ℝ) : field (baseFrame e g v) i p (move e g i τ U) =
      reading (v p U) i (plaquetteHolonomy4D U p) := by
    unfold field baseFrame move
    rw [ite_eq_right hp,hve p hp,plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ hp]
  simp_rw [h,incidence,ite_eq_right hp,zero_mul]
  exact hasDerivAt_const _ _

/-! ## Exact identities for linear combinations and their powers -/

def linear (b : P → Ω → G₂) (i : Fin 3) (w : P → ℝ) (U : Ω) :=
  ∑ p, w p * field b i p U

def contact (e : L) (w : P → ℝ) (U : Ω) :=
  ∑ p, w p * (incidence e p * face p U)

theorem linear_cont {b : P → Ω → G₂} (hb : ∀ p, Continuous (b p)) (i : Fin 3)
    (w : P → ℝ) : Continuous (linear b i w) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (field_cont hb i p)

theorem contact_cont (e : L) (w : P → ℝ) : Continuous (contact e w) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_const.mul (face_cont p))

def row (e : L) (b : P → Ω → G₂) (i : Fin 3) (U : Ω) :=
  divergence e (fun p ↦ field b i p U)

theorem linear_deriv (hm : 2 ≤ M) {e : L} {g : Ω → G₂} (hge : Fixed e g)
    {v : P → Ω → G₂} (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p))
    (i : Fin 3) (w : P → ℝ) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ linear (baseFrame e g v) i w (move e g i τ U))
      (contact e w (move e g i t U)) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    (field_deriv hm hge hve i p U t).const_mul (w p)

theorem moments (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {g : Ω → G₂}
    (hg : Continuous g) (hge : Fixed e g) {v : P → Ω → G₂} (hv : ∀ p, Continuous (v p))
    (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p))
    (i : Fin 3) (w : P → ℝ) (k : ℕ) :
    let b := baseFrame e g v
    β * (∫ U, linear b i w U ^ (k+1) * row e b i U ∂law β M r z W) =
      ((k:ℝ)+1) * ∫ U, linear b i w U ^ k * contact e w U ∂law β M r z W := by
  intro b
  let X := linear b i w
  have hx : Continuous X := linear_cont (baseFrame_cont e hg hv) _ _
  let f (U : Ω) := X U ^ (k+1)
  let df (U : Ω) := ((k:ℝ)+1) * (X U ^ k * contact e w U)
  have hf : Continuous f := hx.pow _
  have hd : Continuous df := continuous_const.mul ((hx.pow _).mul (contact_cont e w))
  have hdif (U t) : HasDerivAt (fun τ ↦ f (move e g i τ U)) (df (move e g i t U)) t := by
    exact ((linear_deriv hm hge hve i w U t).pow (k+1)).congr_deriv (by
      unfold df X b
      rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_assoc])
  have h := moving_ward hm β z he W hg hge i hf hd hdif
  let μ := law β M r z W
  obtain ⟨hp,hh⟩ := ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W
  have ht : Continuous (fun U ↦ β * f U * force e g i U) :=
    (continuous_const.mul hf).mul (force_cont e hg i)
  have hv' : Continuous (fun U ↦ df U - β * f U * force e g i U) := hd.sub ht
  have ha := (hh _ hv').trans h
  rw [integral_sub
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at ha
  rw [← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (sub_eq_zero.mp ha).symm
  apply integral_congr_ae
  filter_upwards with U
  rw [force_divergence hm e g v]
  exact (mul_assoc _ _ _).symm

theorem row_mean (hm : 2 ≤ M) {β : ℝ} (hb : 0 < β) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {g : Ω → G₂} (hg : Continuous g)
    (hge : Fixed e g) (v : P → Ω → G₂) (i : Fin 3) :
    ballCondExpect G₂ χ β M r z (row e (baseFrame e g v) i) W = 0 := by
  have h := moving_ward hm β z he W hg hge i (f := fun _ ↦ -β⁻¹) (df := fun _ ↦ 0)
    continuous_const continuous_const (fun _ t ↦ hasDerivAt_const t _)
  have hx : (fun U ↦ 0 - β * -β⁻¹ * force e g i U) = row e (baseFrame e g v) i := by
    funext U
    rw [force_divergence hm e g v,mul_neg,mul_inv_cancel₀ hb.ne']
    simp only [row,zero_sub,neg_mul,one_mul,neg_neg]
  rwa [hx] at h

/-- Each entry of the conditional field covariance satisfies the
discrete divergence equation with its actual plaquette character. -/
theorem contact_identity (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {g : Ω → G₂}
    (hg : Continuous g) (hge : Fixed e g) {v : P → Ω → G₂} (hv : ∀ p, Continuous (v p))
    (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p)) (i : Fin 3) (p : P) :
    let b := baseFrame e g v
    β * (∫ U, field b i p U * row e b i U ∂law β M r z W) =
      incidence e p * ballCondExpect G₂ χ β M r z (face p) W := by
  intro b
  have h := moments hm β z he W hg hge hv hve i (fun q ↦ if q = p then 1 else 0) 0
  have ht := (ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M r z W).2 _ (face_cont p)
  rw [← ht]
  simpa [b,linear,contact,integral_const_mul] using h

/-! ## Uniform control of the correction to the flat contact -/

open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

def discrepancy (β : ℝ) (r : ℕ) (z : Site4D N) (e : L)
    (b : P → Ω → G₂) (i : Fin 3) (p : P) (W : Ω) :=
  β * (∫ U, field b i p U * row e b i U ∂law β M r z W) - 2 * incidence e p

theorem discrepancy_abs (hm : 2 ≤ M) (β : ℝ) (z : Site4D N) {e : L}
    (he : ballLinkPred M r z e) (W : Ω) {g : Ω → G₂}
    (hg : Continuous g) (hge : Fixed e g) {v : P → Ω → G₂} (hv : ∀ p, Continuous (v p))
    (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p)) (i : Fin 3) (p : P) :
    |discrepancy β r z e (baseFrame e g v) i p W| =
      |incidence e p| * (2 - ballCondExpect G₂ χ β M r z (face p) W) := by
  have hh := contact_identity hm β z he W hg hge hv hve i p
  have h := abs_ballCondExpect_le G₂ (continuous_charPlaq G₂ su2FundRep) β M r z
    (face_cont p) (fun U ↦ su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p)) W
  rw [discrepancy,hh,mul_comm 2,← mul_sub,abs_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans h))]

/-- Each entry is exact off the six staples. On a staple the error
from the flat contact has an exponential bound at the full coupling,
independent of the radius and of the choice of frame. -/
theorem discrepancy_exponential {m : ℕ} (hM : M = 2 * m) (hm : 2 ≤ m)
    {β : ℝ} (hb : 0 < β) (z : Site4D N) {e : L} (he : ballLinkPred M r z e)
    {g : Ω → G₂} (hg : Continuous g) (hge : Fixed e g)
    {v : P → Ω → G₂} (hv : ∀ p, Continuous (v p))
    (hve : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (v p)) (i : Fin 3) (p : P) :
    ymExpect4D G₂ χ β N
      (fun W ↦ Real.exp (β * |discrepancy β r z e (baseFrame e g v) i p W|)) ≤
        Real.exp 50 := by
  have h₂ : 2 ≤ M := by omega
  have hc := continuous_charPlaq G₂ su2FundRep
  simp_rw [fun W ↦ discrepancy_abs h₂ β z he W hg hge hv hve i p]
  by_cases hp : p ∈ linkStaplePlaquettes N e
  · have hs : |incidence e p| = 1 := by
      rw [incidence,ite_eq_left hp]
      split_ifs <;> norm_num
    simp only [hs,one_mul]
    have h (x : ℝ) : β * (2 - x) = -β * (x - 2) := by ring
    simp_rw [h]
    refine (ymExpect4D_exp_ballCondExpect_sub_const_le G₂ hc β z (face_cont p)
      (R := r) 2 (-β)).trans ?_
    simp_rw [← h]
    obtain ⟨ρ,h₁,h₃⟩ := (show ∀ a b : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ b by decide)
      p.2.1.1 p.2.1.2
    exact su2_exp_plaquette_deficit_le_exp50_4D («N» := N) p hM hm hM hm ρ h₁ h₃ h₂
      hb hb.le le_rfl
  simp only [incidence,ite_eq_right hp,abs_zero,zero_mul,mul_zero,Real.exp_zero]
  rw [WilsonTimeSymmetries4D.ymExpect4D_const G₂ hc]
  exact Real.one_le_exp (by norm_num)

end
end Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
