/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
import Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D

/-!
# The second Wilson blocking and the curvature error on expanding cubes

For the SU(2) Wilson weight with linear sharpness in the bare coupling κ,
carry the full first interaction through the next normalized staple kernel.
The incoming and outgoing angular costs share the same fluctuating middle
field. Work in axial coordinates on finite periodic boxes.

* `one_block_expansion` and `second_block_expansion` give an error M/κ²
  after the connected constant and inverse-coupling shifts. The finite
  cube estimate holds for 1 ≤ R ≤ δ√κ. The infinite-radius coefficients
  have exponentially small truncation errors and give a common expansion
  for d√κ ≤ R ≤ δ√κ at any fixed positive d ≤ δ. The constants may depend
  on the sides, source and sharpnesses.
* `retained_curl` transports the linear curvature estimate through an
  arbitrary retained gauge field. `wave_floors` gives positive lower
  bounds relative to the classical cosine normalization independent of
  the side lengths.
* `cosine_matches` gives two comparisons with unique matched couplings.
  The coefficients are differences of the normalized limiting contractions.
  `Matches.limits` recovers them by consecutive scale differences.
-/

namespace Aperanton.SecondBlockingAndUniformRemaindersOfTheWilsonCurvature4D

open Finset hiding slice
open Filter Topology Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Frobenius ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
open Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D (Tangent motion tangent)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D (configRightMul)
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
  (coarseBlockBg coarseBlockBg_stapledPathHolonomy_eq)
open Aperanton.TwoLevelTowerJointMidpointConvexityAndSchurMarginalMGF4D
  (canonicalEuclLift twoLevel_linear_plaq_stapled_coercive)
open Aperanton.ClayYangMillsDefs (su2IsCompactConnectedSimpleLieGroup)
open Aperanton.SU2StapledNormalizer4D (chi pathRadius radius_nonneg align)
open Aperanton.SimpleLieMatrixReduction4D
  (frobNorm frobNorm_eq_frob frobInner frobInner_self_eq_frobNorm_sq frobInner_self_eq_norm_sq
    frobInner_add_left frobInner_add_right frobInner_sub_left frobInner_sub_right
    frobInner_smul_left frobInner_smul_right frobInner_zero_left frobInner_zero_right
    frobInner_sum_right_general frobInner_sum_left_general frobInner_symm)
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D (boxIterIntegral_eq_setIntegral boxSet)
open Aperanton.BoxMarginalFirstAndSecondVariation4D (isCompact_boxSet)
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
  (boxProbExpect_const_mul boxProbExpect_const boxPartition_pos)

set_option autoImplicit false
noncomputable section

/-! ## The velocities of the actual link paths -/

section Tangents

variable {N M : Fin 4 → ℕ}

def curve (X : Link4D N → Tangent) (r : ℝ) (e : Link4D N) := motion (X e) r

def asMatrix (X : Link4D N → Tangent) (e : Link4D N) := (X e).1

theorem curve_unit (X : Link4D N → Tangent) : curve X 0 = 1 := by
  funext e
  exact motion_origin _

theorem curve_exp (X : Link4D N → Tangent) (r : ℝ) (e : Link4D N) :
    su2FundRep.ρ (curve X r e) = NormedSpace.exp (r • asMatrix X e) := rfl

theorem sample_curve [∀ i, NeZero (N i)] (S : Finset (Link4D N)) (x : Point (dim S)) (r : ℝ) :
    sample S 0 (r, 0, x) = curve (generator S x) r := by
  funext e
  simp [sample, field, perturbed, angle, curve, generator,
    MonopoleFreeOpenCylinder4D.su2DiagRot_zero]

theorem curl_velocity (X : Link4D N → Tangent) (p : Plaquette4D N) :
    plaqVel (asMatrix X) p = (linPlaqCurl X p).1 := by
  have h (e : Link4D N) : (asMatrix X e)ᴴ = -asMatrix X e := (X e).2.1
  simp only [plaqVel, h, linPlaqCurl, Submodule.coe_add, sub_eq_add_neg]
  rfl

theorem forward_velocity (X : Link4D N → Tangent) (z : Site4D N) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    fwdVel (asMatrix X) z η σ = (linFwdTrans X z η σ).1 := by
  have h (y : Site4D N) (ν : Fin 4) (d : Bool) :
      condVel (asMatrix X) y ν d = (linCondStep X y ν d).1 := by cases d <;> rfl
  simp only [fwdVel, linFwdTrans, h, Submodule.coe_add]

theorem staple_velocity (X : Link4D N → Tangent) (l : Link4D M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    pathVel (asMatrix X) l η σ = (linStapledPath X l η σ).1 := by
  have h (z : Site4D N) :
      ((linFwdTrans X z η σ).1)ᴴ = -(linFwdTrans X z η σ).1 := (linFwdTrans X z η σ).2.1
  simp only [pathVel, forward_velocity, h, linStapledPath, linLongTwoStep,
    Submodule.coe_add, sub_eq_add_neg]
  rfl

theorem right_from_unit (U : Link4D N → SU2Group) :
    configRightMul U (fun _ ↦ (1 : SU2Group)) = U := by
  funext e
  simp [configRightMul]

theorem tangent_norm (Y : Tangent) : frobNorm Y.1 = ‖Y‖ :=
  frobNorm_eq_frob _

theorem wilson_jet [∀ i, NeZero (N i)] (X : Link4D N → Tangent) :
    iteratedDeriv 2 (fun r ↦ wilsonAction4D chi 1 (curve X r)) 0 =
      -(∑ p : Plaquette4D N, ‖linPlaqCurl X p‖ ^ 2) := by
  have hd := (hasJet2At_wilsonAction4D_unit su2FundRep 1 (curve X)
    (asMatrix X) (curve_exp X)).deriv_deriv_zero
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  simpa only [right_from_unit, chi, one_mul, curl_velocity, tangent_norm,
    Finset.sum_neg_distrib] using hd

theorem staple_jet (X : Link4D N → Tangent) (l : Link4D M) (Y : Tangent) :
    iteratedDeriv 2 (fun r ↦ stapledLinkAct chi 1 (curve X r) l (motion Y r)) 0 =
      -(1 / 192 * ∑ η ∈ faceOffsets4D l.2, ∑ σ : Equiv.Perm (Fin 4),
        ‖Y - linStapledPath X l η σ‖ ^ 2) := by
  have h (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
      (pathVel (asMatrix X) l η σ)ᴴ + Y.1 = (Y - linStapledPath X l η σ).1 := by
    rw [staple_velocity, (linStapledPath X l η σ).2.1, add_comm, ← sub_eq_add_neg]
    rfl
  have hd := (hasJet2At_stapledLinkAct_unit su2FundRep 1 (curve X)
    (asMatrix X) (curve_exp X) l (motion Y) Y.1 (fun _ ↦ rfl)).deriv_deriv_zero
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  simpa only [right_from_unit, chi, one_mul, h, tangent_norm, Finset.sum_neg_distrib,
    mul_neg] using hd

end Tangents

/-! ## The cost of moving away from the mean path velocity -/

def pairing (a b : Tangent) := frobInner a.1 b.1

theorem pairing_sq (a b c : Tangent) :
    ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 = ‖b - a‖ ^ 2 + 2 * pairing (b - a) (a - c) := by
  have h (x : Tangent) : ‖x‖ ^ 2 = frobInner x.1 x.1 :=
    (frobInner_self_eq_norm_sq _).symm
  simp only [h, pairing, Submodule.coe_sub, frobInner_sub_left, frobInner_sub_right,
    frobInner_symm a.1 b.1, frobInner_symm c.1 a.1, frobInner_symm c.1 b.1]
  ring

theorem pairing_sum {ι : Type} (s : Finset ι) (a : Tangent) (x : ι → Tangent) :
    pairing a (∑ i ∈ s, x i) = ∑ i ∈ s, pairing a (x i) := by
  unfold pairing
  rw [Submodule.coe_sum, frobInner_sum_right_general]

theorem pairing_smul (a b : Tangent) (r : ℝ) : pairing a (r • b) = r * pairing a b :=
  frobInner_smul_right _ _ _

theorem pairing_sub (a b c : Tangent) : pairing a (b - c) = pairing a b - pairing a c :=
  frobInner_sub_right _ _ _

section Comparison

variable {N M : Fin 4 → ℕ} (X : Link4D N → Tangent) (l : Link4D M)

def pathCost (Y : Tangent) :=
  1 / 192 * ∑ η ∈ faceOffsets4D l.2, ∑ σ : Equiv.Perm (Fin 4),
    ‖Y - linStapledPath X l η σ‖ ^ 2

theorem path_count (l : Link4D M) (r : ℝ) :
    (∑ _η ∈ faceOffsets4D l.2, ∑ _σ : Equiv.Perm (Fin 4), r) = 192 * r := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_faceOffsets4D, nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem centered_pairing (u : Tangent) :
    (∑ η ∈ faceOffsets4D l.2, ∑ σ : Equiv.Perm (Fin 4),
      pairing u (linStapledAvg X l - linStapledPath X l η σ)) = 0 := by
  simp only [pairing_sub, Finset.sum_sub_distrib]
  rw [path_count, linStapledAvg, pairing_smul]
  simp only [pairing_sum]
  ring

theorem pathCost_sub (Y : Tangent) :
    pathCost X l Y - pathCost X l (linStapledAvg X l) = ‖Y - linStapledAvg X l‖ ^ 2 := by
  unfold pathCost
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, pairing_sq (linStapledAvg X l) Y]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, path_count, centered_pairing]
  ring

theorem one_motion_smooth (Y : Tangent) : SmoothGroup (motion Y) :=
  smooth_exp.comp (contDiff_id.smul (contDiff_const (c := Y.1)))

theorem curve_smooth (e : Link4D N) : SmoothGroup (fun r ↦ curve X r e) :=
  one_motion_smooth _

def wire (Y : Tangent) (r : ℝ) :=
  2 * smoothRadius (curve X r) l - stapledLinkAct chi 1 (curve X r) l (motion Y r)

theorem wire_smooth (Y : Tangent) : ContDiff ℝ ∞ (wire X l Y) :=
  (contDiff_const.mul (radius_smooth (curve_smooth X) l)).sub
    (act_smooth (curve_smooth X) l (one_motion_smooth Y))

theorem wire_min (Y : Tangent) : IsLocalMin (wire X l Y) 0 := by
  have hd : Continuous (fun r ↦ SU2StapledNormalizer4D.dispersion (curve X r) l) :=
    (dispersion_smooth (curve_smooth X) l).continuous
  have hreg : (1 / 2 : ℝ) ≤ pathRadius (1 : Link4D N → SU2Group) l ^ 2 := by
    rw [radius_at_one]
    norm_num
  have h₀ : wire X l Y 0 = 0 := by
    rw [wire, curve_unit, smoothRadius_eq _ _ hreg, radius_at_one, motion_origin, unit_action,
      chi_one_eq]
    ring
  have hz : SU2StapledNormalizer4D.dispersion (curve X 0) l < 1 / 2 := by
    rw [curve_unit, SU2StapledNormalizer4D.dispersion_eq, radius_at_one]
    norm_num
  filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hz)] with r hr
  change SU2StapledNormalizer4D.dispersion (curve X r) l < 1 / 2 at hr
  rw [SU2StapledNormalizer4D.dispersion_eq] at hr
  have hp : 1 / 2 ≤ pathRadius (curve X r) l ^ 2 := by linarith
  have hu : 0 < pathRadius (curve X r) l := by nlinarith [radius_nonneg (curve X r) l]
  obtain ⟨g, hg⟩ := align (curve X r) l hu
  change wire X l Y 0 ≤ wire X l Y r
  rw [h₀, wire, smoothRadius_eq _ _ hp, hg, one_mul, mul_comm (2 : ℝ)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (chi_upper _) hu.le)

theorem wire_lower (Y : Tangent) :
    ‖Y - linStapledAvg X l‖ ^ 2 ≤ iteratedDeriv 2 (wire X l Y) 0 := by
  let a := linStapledAvg X l
  have hn := minimum_second (wire_smooth X l a) (wire_min X l a)
  have he (w : Tangent) :
      iteratedDeriv 2 (wire X l w) 0 =
        iteratedDeriv 2 (fun r ↦ 2 * smoothRadius (curve X r) l) 0 + pathCost X l w := by
    have hr : ContDiff ℝ ∞ (fun r ↦ 2 * smoothRadius (curve X r) l) :=
      contDiff_const.mul (radius_smooth (curve_smooth X) l)
    have hw := act_smooth (curve_smooth X) l (one_motion_smooth w)
    unfold wire
    rw [iteratedDeriv_fun_sub (contDiff_infty.mp hr 2).contDiffAt
      (contDiff_infty.mp hw 2).contDiffAt, staple_jet, sub_neg_eq_add]
    rfl
  rw [he] at hn
  rw [he, ← pathCost_sub]
  unfold a at hn
  linarith only [hn]

end Comparison

/-! ## The linear lift in the axial gauge

Read the exact path identity in the group associated to the additive
space. Each path, including its two transverse transports, then reads
the prescribed link before averaging.
-/

section Lift

variable {E : Type*} [AddCommGroup E] {N M : Fin 4 → ℕ}

theorem path_additive (U : Link4D N → Multiplicative E) (l : Link4D M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (stapledPathHolonomy U l η σ).toAdd =
      linStapledPath (fun e ↦ (U e).toAdd) l η σ := by
  have he (z : Site4D N) (ν : Fin 4) (b : Bool) :
      (condStepHol U z ν b).toAdd = linCondStep (fun e ↦ (U e).toAdd) z ν b := by
    cases b <;> rfl
  have hm (a b : Multiplicative E) : (a * b).toAdd = a.toAdd + b.toAdd := rfl
  have hi (a : Multiplicative E) : (a⁻¹).toAdd = -a.toAdd := rfl
  simp only [stapledPathHolonomy, linStapledPath, linLongTwoStep, linFwdTrans, longTwoStep,
    fwdTransPath, hm, hi, he, sub_eq_add_neg]

theorem path_sub (X Y : Link4D N → E) (l : Link4D M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (X - Y) l η σ = linStapledPath X l η σ - linStapledPath Y l η σ := by
  have he (z : Site4D N) (ν : Fin 4) (b : Bool) :
      linCondStep (X - Y) z ν b = linCondStep X z ν b - linCondStep Y z ν b := by
    cases b <;> simp [linCondStep]
  simp only [linStapledPath, linFwdTrans, he, linLongTwoStep, Pi.sub_apply]
  abel

variable [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (h : ∀ i, N i = 2 * M i)

theorem lift_paths (Y : Link4D M → E) (l : Link4D M)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D l.2) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (extendTreeZero (canonicalEuclLift h Y)) l η σ = Y l := by
  let V := fun e ↦ Multiplicative.ofAdd (Y e)
  let U := extendTreeOne (coarseBlockBg h V)
  have he : (fun e ↦ (U e).toAdd) = extendTreeZero (canonicalEuclLift h Y) := by
    funext e
    dsimp only [U, extendTreeOne, extendTreeZero]
    split
    · dsimp only [coarseBlockBg, canonicalEuclLift, V]
      cases hp : ((blockSiteEquiv h).symm e.1).2 e.2 <;> simp
    · rfl
  have hc : stapledPathHolonomy U l η σ = V l :=
    (coarseBlockBg_stapledPathHolonomy_eq h V l).2 η hη σ
  rw [← he, ← path_additive, hc]
  rfl

variable [Module ℝ E]

theorem lift_reads (Y : Link4D M → E) (l : Link4D M) :
    linStapledAvg (extendTreeZero (canonicalEuclLift h Y)) l = Y l := by
  have he :
      (∑ η ∈ faceOffsets4D l.2, ∑ σ : Equiv.Perm (Fin 4),
        linStapledPath (extendTreeZero (canonicalEuclLift h Y)) l η σ) =
      ∑ _η ∈ faceOffsets4D l.2, ∑ _σ : Equiv.Perm (Fin 4), Y l :=
    Finset.sum_congr rfl fun _ hη ↦ Finset.sum_congr rfl fun σ _ ↦ lift_paths h Y l hη σ
  rw [linStapledAvg, he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_faceOffsets4D, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num [Nat.factorial]

theorem subtract_lift (X : NonTreeLink4D M N → E) (Y : Link4D M → E) (l : Link4D M) :
    linStapledAvg (extendTreeZero (X - canonicalEuclLift h Y)) l =
      linStapledAvg (extendTreeZero X) l - Y l := by
  have he : extendTreeZero (X - canonicalEuclLift h Y) =
      extendTreeZero X - extendTreeZero (canonicalEuclLift h Y) := by
    funext e
    simp only [extendTreeZero, Pi.sub_apply]
    split <;> simp
  rw [he, ← lift_reads h Y l]
  simp only [linStapledAvg, path_sub, Finset.sum_sub_distrib, smul_sub]

end Lift

/-! ## Two coupled axial fields in their original coordinates -/

section Coercivity

variable {E : Type*} [SeminormedAddCommGroup E]
    {N M P : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)]

def total {ι : Type*} [Fintype ι] (X : ι → E) := ∑ i, ‖X i‖ ^ 2

theorem total_nonneg {ι : Type*} [Fintype ι] (X : ι → E) : 0 ≤ total X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem total_difference {ι : Type*} [Fintype ι] (X Y : ι → E) :
    total X ≤ 2 * total (X - Y) + 2 * total Y := by
  unfold total
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply]
  have h : ‖X i‖ ≤ ‖X i - Y i‖ + ‖Y i‖ := by
    simpa only [sub_add_cancel] using norm_add_le (X i - Y i) (Y i)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖X i - Y i‖ - ‖Y i‖)]

theorem total_tree (W : NonTreeLink4D M N → E) : total (extendTreeZero W) = total W := by
  unfold total
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun e : Link4D N ↦ e ∉ treeLinkFinset (Nc := M) (Nf := N))]
  have he (e : {e : Link4D N // ¬e ∉ treeLinkFinset (Nc := M) (Nf := N)}) :
      extendTreeZero W e.1 = 0 := extendTreeZero_mem_tree W (not_not.mp e.2)
  simp only [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
    add_zero]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [extendTreeZero, dite_eq_left e.2]

theorem coupled_floor [NormedSpace ℝ E] (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (X : NonTreeLink4D M N → E) (Y : NonTreeLink4D P M → E) :
    let U := extendTreeZero X
    let V := extendTreeZero Y
    total X + total Y ≤
      436431248 * total (linPlaqCurl U) +
      1703584 * total (linStapledAvg U - V) +
      4160 * total (fun l : Link4D P ↦ linStapledAvg V l) := by
  intro U V
  let W := canonicalEuclLift h₁ V
  let A : Link4D M → E := linStapledAvg U
  let B : Link4D P → E := linStapledAvg V
  have he : linStapledAvg (extendTreeZero (X - W)) = A - V :=
    funext (subtract_lift h₁ X V)
  have hh := (twoLevel_linear_plaq_stapled_coercive h₂ h₁ (X - W) Y).2.2
  change total Y ≤ 64 * total B +
    26208 * total (fun l : Link4D M ↦ linStapledAvg (extendTreeZero (X - W)) l) +
    6713616 * total (linPlaqCurl (extendTreeZero (X - W + W))) at hh
  rw [sub_add_cancel, he] at hh
  have hx : total X ≤ 32 * total A + 46208 * total (linPlaqCurl U) :=
    nonTree_plaq_stapled_sum_le h₁ X
  have hy : total A ≤ 2 * total (A - V) + 2 * total Y := by
    rw [← total_tree Y]
    exact total_difference _ _
  change total X + total Y ≤ 436431248 * total (linPlaqCurl U) +
    1703584 * total (A - V) + 4160 * total B
  change total Y ≤ 64 * total B + 26208 * total (A - V) +
    6713616 * total (linPlaqCurl U) at hh
  linarith only [hx, hy, hh]

end Coercivity

section AxialCoordinates

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]

def freeField (S : Finset (Link4D N)) (x : Point (dim S)) (e : Free S) :=
  generator S x e.1

theorem generator_total (S : Finset (Link4D N)) (x : Point (dim S)) :
    total (freeField S x) = 2 * ∑ i, x i ^ 2 := by
  have h (e : Free S) : ‖freeField S x e‖ ^ 2 = 2 * ∑ j : Fin 3, x (index S (e, j)) ^ 2 := by
    change ‖(tangent (charge S x e.1) (cartan S x e.1)).1‖ ^ 2 = _
    rw [← frobNorm_eq_frob, tangent_length]
    simp [lengthSq, charge, cartan, Complex.normSq_apply, coord_at, Fin.sum_univ_succ]
    ring
  unfold total
  simp_rw [h]
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type' (fun e j ↦ x (index S (e, j)) ^ 2)]
  exact congrArg (2 * ·) ((index S).sum_comp fun i ↦ x i ^ 2)

theorem generate_tree (x : Point (dim (tree M N))) :
    extendTreeZero (Nc := M) (Nf := N) (freeField (tree M N) x) = generator (tree M N) x := by
  funext e
  rw [extendTreeZero]
  split
  · rfl
  · rename_i h
    simp [generator, charge, cartan, coord, tree, h, tangent_zero]

end AxialCoordinates

/-! ## Growth under simultaneous rescaling

Put the fluctuation size in the inverse variable t. A polynomial bound of
degree n follows if multiplying by tⁿ gives a smooth function of the
normalized coordinates all the way to t = 0. Differentiating in the scale
costs one power. Products add degrees.
-/

section Scaling

variable {D : ℕ} {F G : Family D} {m n : ℕ}

def Scales (n : ℕ) (F : Family D) : Prop :=
  ContDiff ℝ ∞ F ∧ ∃ P : Profile D → ℝ, ContDiff ℝ ∞ P ∧
    ∀ r t : ℝ, 0 < t → ∀ x, t ^ n * F (t * r, t⁻¹ • x) = P (r, t, x)

theorem Scales.smooth (h : Scales n F) : ContDiff ℝ ∞ F := h.1

theorem Scales.mul (hf : Scales m F) (hg : Scales n G) : Scales (m + n) (F * G) := by
  obtain ⟨h₁, P, hp, he⟩ := hf
  obtain ⟨h₂, Q, hq, hh⟩ := hg
  refine ⟨h₁.mul h₂, P * Q, hp.mul hq, fun r t ht x ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, pow_add, mul_mul_mul_comm, he r t ht, hh r t ht]

theorem Scales.raise (hf : Scales m F) (hm : m ≤ n) : Scales n F := by
  obtain ⟨h₁, P, hp, he⟩ := hf
  refine ⟨h₁, fun p ↦ p.2.1 ^ (n - m) * P p,
    ((contDiff_fst.comp contDiff_snd).pow _).mul hp, fun r t ht x ↦ ?_⟩
  dsimp only
  rw [← he r t ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem Scales.sub (hf : Scales m F) (hg : Scales n G) : Scales (max m n) (F - G) := by
  obtain ⟨h₁, P, hp, he⟩ := hf.raise (le_max_left m n)
  obtain ⟨h₂, Q, hq, hh⟩ := hg.raise (le_max_right m n)
  refine ⟨h₁.sub h₂, P - Q, hp.sub hq, fun r t ht x ↦ ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, mul_sub, he r t ht, hh r t ht]

theorem Scales.diff (hf : Scales n F) : Scales (n + 1) (rate F) := by
  obtain ⟨h₁, P, hp, he⟩ := hf
  refine ⟨rate_smooth h₁, rate P, rate_smooth hp, fun r t ht x ↦ ?_⟩
  have hd := ((rate_deriv h₁ (t * r) (t⁻¹ • x)).comp r
    ((hasDerivAt_id' r).const_mul t)).const_mul (t ^ n)
  have h : HasDerivAt (fun u ↦ t ^ n * F (t * u, t⁻¹ • x)) (rate P (r, t, x)) r := by
    simp only [he _ t ht]
    exact rate_deriv hp r (t, x)
  rw [← hd.unique h, pow_succ]
  ring

theorem scales_one (D : ℕ) : Scales 0 (1 : Family D) :=
  ⟨contDiff_const, 1, contDiff_const, fun _ _ _ _ ↦ by simp⟩

def height (x : Point D) := max 1 ‖x‖
def mass (x : Point D) := ∑ i, x i ^ 2

theorem mass_nonneg (x : Point D) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem height_one (x : Point D) : 1 ≤ height x := le_max_left _ _

theorem height_pos (x : Point D) : 0 < height x := zero_lt_one.trans_le (height_one _)

theorem norm_le_height (x : Point D) : ‖x‖ ≤ height x := le_max_right _ _

theorem norm_sq_le_mass (x : Point D) : ‖x‖ ^ 2 ≤ mass x := by
  have hn : ‖x‖ ≤ Real.sqrt (mass x) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt (mass_nonneg _))

theorem height_sq (x : Point D) : height x ^ 2 ≤ 1 + mass x := by
  unfold height
  rcases le_total 1 ‖x‖ with h | h
  · rw [max_eq_right h]
    linarith only [norm_sq_le_mass x]
  · rw [max_eq_left h]
    linarith only [mass_nonneg x]

theorem height_le {R : ℝ} (hr : 1 ≤ R) {x : Point D} (hx : x ∈ boxSet D (-R) R) :
    height x ≤ R := by
  refine max_le hr ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hr)).mpr fun i ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact hx i (Set.mem_univ _)

theorem Scales.bound (hf : Scales n F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r x, |r| * height x ≤ 1 →
      |F (r, x)| ≤ K * height x ^ n := by
  obtain ⟨_, P, hp, he⟩ := hf
  have hc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Point D) 1))
  obtain ⟨K, hk⟩ := hc.exists_bound_of_continuousOn hp.continuous.continuousOn
  refine ⟨max K 1, le_max_right _ _, fun r x hr ↦ ?_⟩
  let s := height x
  have hs : 0 < s := height_pos x
  have hu : ‖s⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
      div_le_one hs]
    exact norm_le_height x
  have h := hk (s * r, s⁻¹, s⁻¹ • x) ⟨abs_le.mp (by
    rw [abs_mul, abs_of_pos hs, mul_comm]; exact hr), ⟨(inv_pos.mpr hs).le,
      inv_le_one_of_one_le₀ (height_one x)⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hu⟩
  rw [Real.norm_eq_abs, ← he _ _ (inv_pos.mpr hs), inv_inv, smul_inv_smul₀ hs.ne',
    inv_mul_cancel_left₀ hs.ne', abs_mul, abs_of_pos (by positivity : 0 < (s⁻¹) ^ n),
    inv_pow, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (by positivity : 0 < s ^ n)).mp (h.trans (le_max_left _ _))

theorem Scales.add (hf : Scales m F) (hg : Scales n G) : Scales (max m n) (F + G) := by
  obtain ⟨h₁, P, hp, he⟩ := hf.raise (le_max_left m n)
  obtain ⟨h₂, Q, hq, hh⟩ := hg.raise (le_max_right m n)
  refine ⟨h₁.add h₂, P + Q, hp.add hq, fun r t ht x ↦ ?_⟩
  rw [Pi.add_apply, Pi.add_apply, mul_add, he r t ht, hh r t ht]

variable {E : Family D} {δ b : ℝ}

/-- Uniform quadratic lower bound up to fixed physical amplitude. -/
def Damped (E : Family D) (δ b : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ 0 < b ∧ ∃ L : ℝ, ∀ r x, |r| * height x ≤ δ →
    3 * b * mass x - L ≤ E (r, x)

theorem damped_of_floor (he : Scales 2 E) (hb : 0 < b) {A : ℝ}
    (hfloor : ∀ x, 6 * b * mass x - A ≤ E (0, x)) :
    ∃ δ, Damped E δ b := by
  obtain ⟨M, hM, hm⟩ := he.diff.bound
  have hm' : 0 < M := zero_lt_one.trans_le hM
  refine ⟨min 1 (3 * b / M), by positivity, min_le_left _ _, hb, A + 3 * b, ?_⟩
  intro r x hr
  have hs := height_pos x
  have h := (convex_Icc (-|r|) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ E (t, x)) (f' := fun t ↦ rate E (t, x))
    (C := M * height x ^ 3)
    (fun t _ ↦ (rate_deriv he.smooth t x).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact hm t x ((mul_le_mul_of_nonneg_right (abs_le.mpr ht) hs.le).trans
        (le_min_iff.mp hr).1))
    (x := 0) (y := r) (by simp) (abs_le.mp le_rfl)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
  have h₁ : M * height x ^ 3 * |r| ≤ 3 * b * (1 + mass x) := calc
    _ = (|r| * height x * M) * height x ^ 2 := by ring
    _ ≤ 3 * b * (1 + mass x) :=
      mul_le_mul ((le_div_iff₀ hm').mp (le_min_iff.mp hr).2) (height_sq x)
        (sq_nonneg _) (by positivity)
  linarith only [(abs_le.mp (h.trans h₁)).1, hfloor x]

theorem gaussian_integrable (D : ℕ) (hb : 0 < b) :
    Integrable (fun x : Point D ↦ Real.exp (-b * mass x)) := by
  simp only [mass, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (μ := fun _ ↦ volume)
    (f := fun (_ : Fin D) (t : ℝ) ↦ Real.exp (-b * t ^ 2)) fun _ ↦
      integrable_exp_neg_mul_sq hb

def weighted (E F : Family D) : Family D := fun p ↦ F p * Real.exp (-E p)

theorem weighted_smooth (he : ContDiff ℝ ∞ E) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (weighted E F) := hf.mul he.neg.exp

/-- Spend one third of the quadratic margin on any fixed polynomial. -/
theorem weighted_bound (hd : Damped E δ b) (hf : Scales n F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r x, |r| * height x ≤ δ →
      |weighted E F (r, x)| ≤ C * Real.exp (-2 * b * mass x) := by
  obtain ⟨_, hδ, hb, L, hl⟩ := hd
  obtain ⟨K, hK, hk⟩ := hf.bound
  have hk' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K * ((n.factorial : ℝ) / b ^ n) * Real.exp (b + L), by positivity, ?_⟩
  intro r x hr
  have hs := height_pos x
  have hp : height x ^ n ≤ (n.factorial : ℝ) / b ^ n * Real.exp (b * height x) := by
    have h := Real.pow_div_factorial_le_exp (b * height x) (by positivity) n
    rw [mul_pow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < b ^ n)]
    rwa [mul_comm, mul_comm (n.factorial : ℝ)]
  have hx : height x ≤ 1 + mass x :=
    (show height x ≤ height x ^ 2 by nlinarith only [height_one x]).trans (height_sq x)
  unfold weighted
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ K * ((n.factorial : ℝ) / b ^ n * Real.exp (b * height x)) *
        Real.exp (-E (r, x)) :=
      mul_le_mul_of_nonneg_right ((hk _ _ (hr.trans hδ)).trans
        (mul_le_mul_of_nonneg_left hp hk'.le)) (Real.exp_pos _).le
    _ = K * ((n.factorial : ℝ) / b ^ n) * Real.exp (b * height x - E (r, x)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
      rw [mul_assoc _ (Real.exp (b + L)), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hx hb.le, hl _ _ hr]

end Scaling

/-! ## Uniform control before and after normalization

The same estimate controls both the value on a cube and the cost of
adding its exterior. The latter is exponentially small in the square of
the smaller radius. Both comparisons keep the bare coupling fixed.
-/

section Control

variable {b δ P R r : ℝ} {f g : ℝ → ℝ → ℝ}

def Inside (δ R r : ℝ) : Prop := 1 ≤ R ∧ |r| * R ≤ δ

theorem Inside.pos (h : Inside δ R r) : 0 < R := zero_lt_one.trans_le h.1

theorem Inside.down (h : Inside δ P r) (hr : 1 ≤ R) (hrp : R ≤ P) :
    Inside δ R r := ⟨hr, (mul_le_mul_of_nonneg_left hrp (abs_nonneg r)).trans h.2⟩

theorem Inside.small (h : Inside δ R r) : |r| ≤ δ :=
  (le_mul_of_one_le_right (abs_nonneg r) h.1).trans h.2

def Controlled (δ b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ R r, Inside δ R r → |f R r| ≤ C) ∧
    ∀ P R r, Inside δ P r → 1 ≤ R → R ≤ P →
      |f P r - f R r| ≤ C * Real.exp (-b * R ^ 2)

theorem Controlled.congr (hf : Controlled δ b f)
    (h : ∀ R r, Inside δ R r → f R r = g R r) : Controlled δ b g := by
  obtain ⟨C, hc, h₁, h₂⟩ := hf
  refine ⟨C, hc, fun R r hr ↦ (h R r hr) ▸ h₁ R r hr, fun P R r hp hr hrp ↦ ?_⟩
  rw [← h P r hp, ← h R r (hp.down hr hrp)]
  exact h₂ P R r hp hr hrp

theorem controlled_const (c : ℝ) : Controlled δ b (fun _ _ ↦ c) := by
  refine ⟨|c|, abs_nonneg _, fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ ?_⟩
  rw [sub_self, abs_zero]
  positivity

theorem Controlled.add (hf : Controlled δ b f) (hg : Controlled δ b g) :
    Controlled δ b (fun R r ↦ f R r + g R r) := by
  obtain ⟨C, hc, h₁, h₂⟩ := hf
  obtain ⟨K, hk, k₁, k₂⟩ := hg
  refine ⟨C + K, by positivity, fun R r hr ↦ (abs_add_le _ _).trans
    (add_le_add (h₁ R r hr) (k₁ R r hr)), fun P R r hp hr hrp ↦ ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₂ _ _ _ hp hr hrp) (k₂ _ _ _ hp hr hrp))

theorem Controlled.sub (hf : Controlled δ b f) (hg : Controlled δ b g) :
    Controlled δ b (fun R r ↦ f R r - g R r) := by
  obtain ⟨C, hc, h₁, h₂⟩ := hf
  obtain ⟨K, hk, k₁, k₂⟩ := hg
  refine ⟨C + K, by positivity, fun R r hr ↦ (abs_sub _ _).trans
    (add_le_add (h₁ R r hr) (k₁ R r hr)), fun P R r hp hr hrp ↦ ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (h₂ _ _ _ hp hr hrp) (k₂ _ _ _ hp hr hrp))

theorem Controlled.mul (hf : Controlled δ b f) (hg : Controlled δ b g) :
    Controlled δ b (fun R r ↦ f R r * g R r) := by
  obtain ⟨C, hc, h₁, h₂⟩ := hf
  obtain ⟨K, hk, k₁, k₂⟩ := hg
  refine ⟨C * K + C * K, by positivity, fun R r hr ↦ ?_, fun P R r hp hr hrp ↦ ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h₁ R r hr) (k₁ R r hr) (abs_nonneg _) hc).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [show f P r * g P r - f R r * g R r =
        (f P r - f R r) * g P r + f R r * (g P r - g R r) from by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    conv_rhs => lhs; rw [mul_right_comm]
    conv_rhs => rhs; rw [mul_assoc]
    exact add_le_add
      (mul_le_mul (h₂ P R r hp hr hrp) (k₁ P r hp) (abs_nonneg _) (by positivity))
      (mul_le_mul (h₁ R r (hp.down hr hrp)) (k₂ P R r hp hr hrp) (abs_nonneg _) hc)

theorem Controlled.inv (hf : Controlled δ b f) {η : ℝ} (hη : 0 < η)
    (hl : ∀ R r, Inside δ R r → η ≤ f R r) :
    Controlled δ b (fun R r ↦ (f R r)⁻¹) := by
  obtain ⟨C, hc, h₁, h₂⟩ := hf
  refine ⟨η⁻¹ + C / (η * η), by positivity, fun R r hr ↦ ?_, fun P R r hp hr hrp ↦ ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hη.trans_le (hl R r hr)))]
    apply le_add_of_le_of_nonneg _ (by positivity)
    simpa only [one_div] using one_div_le_one_div_of_le hη (hl R r hr)
  · have hp' := hl P r hp
    have hr' := hl R r (hp.down hr hrp)
    have hpp := hη.trans_le hp'
    have hrr := hη.trans_le hr'
    rw [show (f P r)⁻¹ - (f R r)⁻¹ = (f R r - f P r) / (f P r * f R r) by
          field_simp, abs_div, abs_sub_comm, abs_of_pos (mul_pos hpp hrr)]
    calc
      _ ≤ (C * Real.exp (-b * R ^ 2)) / (η * η) :=
        div_le_div₀ (by positivity) (h₂ P R r hp hr hrp) (by positivity)
          (mul_le_mul hp' hr' hη.le hpp.le)
      _ ≤ _ := by
        rw [add_mul, div_mul_eq_mul_div]
        exact le_add_of_nonneg_left (by positivity)

theorem controlled_sum {ι : Type*} {φ : ι → ℝ → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Controlled δ b (φ i)) :
    Controlled δ b (fun R r ↦ ∑ i ∈ s, φ i R r) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using controlled_const (δ := δ) (b := b) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- The rescaled Taylor coefficients have definite infinite-radius values. -/
theorem Controlled.limit (hf : Controlled δ b f) (hδ : 0 < δ) (hb : 0 < b) :
    ∃ L C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → |f R 0 - L| ≤ C * Real.exp (-b * R ^ 2) := by
  obtain ⟨C, hc, _, h⟩ := hf
  have hz {R : ℝ} (hr : 1 ≤ R) : Inside δ R 0 := ⟨hr, by simpa using hδ.le⟩
  have ht : Tendsto (fun R : ℝ ↦ C * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun R : ℝ ↦ -b * R ^ 2) atTop atBot := by
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp ht').const_mul C
  have hseq : CauchySeq (fun n : ℕ ↦ f n 0) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn, hlt⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (1 : ℝ))).and ((ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε))).exists
    refine ⟨n, fun m hm ↦ ?_⟩
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
    rw [Real.dist_eq]
    exact (h _ _ _ (hz (hn.trans hnm)) hn hnm).trans_lt hlt
  obtain ⟨L, hl⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨L, C, hc, fun R hr ↦ ?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto ((hl.sub_const (f R 0)).abs)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  exact h _ _ _ (hz (hr.trans hn)) hr hn

end Control

section Expectations

variable {D n : ℕ} {E F : Family D} {δ b r R P : ℝ}

theorem box_subset (D : ℕ) (h : R ≤ P) : boxSet D (-R) R ⊆ boxSet D (-P) P :=
  fun _ hx i hi ↦ Set.Icc_subset_Icc (neg_le_neg h) h (hx i hi)

theorem exterior_mass {x : Point D} (hr : 0 ≤ R) (hx : x ∉ boxSet D (-R) R) :
    R ^ 2 ≤ mass x := by
  have hh : R ≤ ‖x‖ := by
    by_contra! h
    apply hx
    intro i _
    have ht := (pi_norm_le_iff_of_nonneg hr).mp h.le i
    rw [Real.norm_eq_abs] at ht
    exact abs_le.mp ht
  exact (pow_le_pow_left₀ hr hh 2).trans (norm_sq_le_mass x)

theorem gaussian_tail {u : Point D → ℝ} {s : Set (Point D)} {C : ℝ}
    (hb : 0 < b) (hc : 0 ≤ C) (hs : MeasurableSet s) (hu : IntegrableOn u s)
    (ht : ∀ x ∈ s, |u x| ≤ C * Real.exp (-2 * b * mass x))
    (hm : ∀ x ∈ s, R ^ 2 ≤ mass x) :
    |∫ x in s, u x| ≤ C * (∫ x : Point D, Real.exp (-b * mass x)) *
      Real.exp (-b * R ^ 2) := by
  let v := fun x : Point D ↦ (C * Real.exp (-b * R ^ 2)) * Real.exp (-b * mass x)
  have hv : Integrable v := (gaussian_integrable D hb).const_mul _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in s, ‖u x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, v x := by
      refine setIntegral_mono_on hu.norm hv.integrableOn hs fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      apply (ht x hx).trans
      unfold v
      rw [mul_assoc C, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hc
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hm x hx) hb.le]
    _ ≤ ∫ x, v x := setIntegral_le_integral hv (Eventually.of_forall fun x ↦ by
      dsimp [v]; positivity)
    _ = _ := by unfold v; rw [integral_const_mul]; ring

theorem controlled_integral (hd : Damped E δ b) (he : ContDiff ℝ ∞ E)
    (hf : Scales n F) : Controlled δ b (fun R ↦ boxIntegral R (weighted E F)) := by
  obtain ⟨C, hc, h⟩ := weighted_bound hd hf
  have hb := hd.2.2.1
  have hw (r : ℝ) : Continuous (fun x ↦ weighted E F (r, x)) :=
    (smooth_slice (weighted_smooth he hf.smooth) r).continuous
  have hi (R r : ℝ) : IntegrableOn (fun x ↦ weighted E F (r, x)) (boxSet D (-R) R) :=
    (hw r).continuousOn.integrableOn_compact (isCompact_boxSet _ _ _)
  have hu {P r : ℝ} (hp : Inside δ P r) (x : Point D) (hx : x ∈ boxSet D (-P) P) :
      |weighted E F (r, x)| ≤ C * Real.exp (-2 * b * mass x) :=
    h r x ((mul_le_mul_of_nonneg_left (height_le hp.1 hx) (abs_nonneg r)).trans hp.2)
  refine ⟨C * (∫ x : Point D, Real.exp (-b * mass x)),
    mul_nonneg hc (integral_nonneg fun _ ↦ (Real.exp_pos _).le), fun R r hr ↦ ?_,
    fun P R r hp hr hrp ↦ ?_⟩
  · have hR : -R ≤ R := neg_le_self hr.pos.le
    simp only [boxIntegral]
    rw [boxIterIntegral_eq_setIntegral hR D (hw r)]
    simpa using gaussian_tail (R := 0) hb hc (isCompact_boxSet _ _ _).measurableSet
      (hi R r) (hu hr) (fun x _ ↦ by simpa using mass_nonneg x)
  · have hR : 0 ≤ R := zero_le_one.trans hr
    have hs := (isCompact_boxSet D (-R) R).measurableSet
    simp only [boxIntegral]
    rw [boxIterIntegral_eq_setIntegral (neg_le_self hp.pos.le) D (hw r),
      boxIterIntegral_eq_setIntegral (neg_le_self hR) D (hw r),
      ← setIntegral_sdiff hs (hi P r) (box_subset D hrp)]
    exact gaussian_tail hb hc ((isCompact_boxSet _ _ _).measurableSet.diff hs)
      ((hi P r).mono_set Set.sdiff_subset) (fun x hx ↦ hu hp x hx.1)
      (fun _ hx ↦ exterior_mass hR hx.2)

def partition (E : Family D) (R : ℝ) := boxIntegral R (weighted E 1)

theorem partition_eq (E : Family D) (R r : ℝ) :
    partition E R r = boxIterIntegral D (-R) R (fun x ↦ Real.exp (-E (r, x))) := by
  simp [partition, boxIntegral, weighted]

theorem partition_floor (he : ContDiff ℝ ∞ E) (hδ : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ R r, Inside δ R r → η ≤ partition E R r := by
  have hc := (box_smooth (weighted_smooth he (scales_one D).smooth) zero_lt_one).continuous
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, by norm_num⟩ hc.continuousOn
  refine ⟨partition E 1 s, ?_, fun R r hr ↦ ?_⟩
  · rw [partition_eq]
    exact boxPartition_pos (by norm_num) (smooth_slice he s).continuous
  · have hm : partition E 1 s ≤ partition E 1 r := hs (abs_le.mp (hr.small.trans hδ))
    apply hm.trans
    have h : Continuous (fun x ↦ Real.exp (-E (r, x))) :=
      (smooth_slice he r).continuous.neg.rexp
    rw [partition_eq, partition_eq, boxIterIntegral_eq_setIntegral (by norm_num : (-1 : ℝ) ≤ 1) D h,
      boxIterIntegral_eq_setIntegral (neg_le_self hr.pos.le) D h]
    exact setIntegral_mono_set (h.continuousOn.integrableOn_compact (isCompact_boxSet _ _ _))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ box_subset D hr.1 hx)

theorem controlled_mean (hd : Damped E δ b) (he : ContDiff ℝ ∞ E)
    (hf : Scales n F) : Controlled δ b (fun R ↦ mean R E F) := by
  obtain ⟨η, hη, h⟩ := partition_floor he hd.2.1
  have hZ : Controlled δ b (partition E) := controlled_integral hd he (scales_one D)
  apply ((controlled_integral hd he hf).mul (hZ.inv hη h)).congr
  intro R r _
  rw [partition_eq, ← div_eq_mul_inv]
  rfl

/-- All orders, with the truncation error for the normalized response. -/
theorem controlled_derivative (hd : Damped E δ b) (he : Scales 2 E) (hf : Scales n F)
    (k : ℕ) : Controlled δ b (fun R ↦ iteratedDeriv k (mean R E F)) := by
  induction k using Nat.strong_induction_on generalizing F n with
  | h k ih =>
    cases k with
    | zero => simpa only [iteratedDeriv_zero] using controlled_mean hd he.smooth hf
    | succ k =>
      have h₁ := he.diff
      have h₂ := hf.diff
      have h₃ := hf.mul h₁
      have h₄ := (ih k (by omega) h₂).sub (ih k (by omega) h₃)
      have h₅ := controlled_sum (φ := fun i : ℕ ↦ fun R r ↦
          (k.choose i : ℝ) * iteratedDeriv i (mean R E F) r *
            iteratedDeriv (k - i) (mean R E (rate E)) r)
        (Finset.range (k + 1)) (δ := δ) (b := b) (fun i hi ↦
          ((controlled_const _).mul (ih i (mem_range.mp hi) hf)).mul
            (ih (k - i) (by omega) h₁))
      refine (h₄.add h₅).congr fun R r hr ↦ ?_
      have hs := mean_smooth he.smooth h₂.smooth hr.pos
      have ht := mean_smooth he.smooth h₃.smooth hr.pos
      have hu := mean_smooth he.smooth hf.smooth hr.pos
      have hv := mean_smooth he.smooth h₁.smooth hr.pos
      have h : deriv (mean R E F) =
          fun t ↦ mean R E (rate F) t - mean R E (F * rate E) t +
            mean R E F t * mean R E (rate E) t := by
        funext t
        rw [(mean_deriv he.smooth hf.smooth hr.pos t).deriv, response]
        ring
      rw [iteratedDeriv_succ', h,
        iteratedDeriv_fun_add (contDiff_infty.mp (hs.sub ht) k).contDiffAt
          (contDiff_infty.mp (hu.mul hv) k).contDiffAt,
        iteratedDeriv_fun_sub (contDiff_infty.mp hs k).contDiffAt
          (contDiff_infty.mp ht k).contDiffAt,
        iteratedDeriv_fun_mul (contDiff_infty.mp hu k).contDiffAt
          (contDiff_infty.mp hv k).contDiffAt]

variable {A : Profile D → ℝ}

theorem controlled_stiffness (hd : Damped E δ b) (he : Scales 2 E)
    (hj : Scales 1 (current A)) (ht : Scales 0 (tiltJet A 2)) (k : ℕ) :
    Controlled δ b (fun R ↦ iteratedDeriv k (stiffness R E A)) := by
  have h := controlled_derivative hd he hj
  have hcc := hj.mul hj
  have h₁ := (controlled_derivative hd he ht k).sub (controlled_derivative hd he hcc k)
  have h₂ := controlled_sum (φ := fun i : ℕ ↦ fun R r ↦
      (k.choose i : ℝ) * iteratedDeriv i (mean R E (current A)) r *
        iteratedDeriv (k - i) (mean R E (current A)) r)
    (Finset.range (k + 1)) (δ := δ) (b := b) (fun i _ ↦
      ((controlled_const _).mul (h i)).mul (h (k - i)))
  refine (h₁.add h₂).congr fun R r hr ↦ ?_
  have hs := mean_smooth he.smooth ht.smooth hr.pos
  have hu := mean_smooth he.smooth hcc.smooth hr.pos
  have hv := mean_smooth he.smooth hj.smooth hr.pos
  unfold stiffness
  rw [iteratedDeriv_fun_add (contDiff_infty.mp (hs.sub hu) k).contDiffAt
        (contDiff_infty.mp (hv.mul hv) k).contDiffAt,
      iteratedDeriv_fun_sub (contDiff_infty.mp hs k).contDiffAt
        (contDiff_infty.mp hu k).contDiffAt,
      iteratedDeriv_fun_mul (contDiff_infty.mp hv k).contDiffAt
        (contDiff_infty.mp hv k).contDiffAt]

theorem contraction_limit (hd : Damped E δ b) (he : Scales 2 E)
    (ha : ContDiff ℝ ∞ A) (hj : Scales 1 (current A)) (ht : Scales 0 (tiltJet A 2))
    (k : ℕ) :
    ∃ L C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |loopContraction R E A k - L| ≤ C * Real.exp (-b * R ^ 2) := by
  have h := (controlled_stiffness hd he hj ht k).mul (controlled_const (k.factorial : ℝ)⁻¹)
  obtain ⟨L, C, hc, hl⟩ := h.limit hd.1 hd.2.2.1
  refine ⟨L, C, hc, fun R hr ↦ ?_⟩
  rw [← stiffness_contraction (zero_lt_one.trans_le hr) he.smooth ha, div_eq_mul_inv]
  exact hl R hr

end Expectations

/-! ## The even expansion with a common sixth derivative bound -/

section Expansion

variable {D : ℕ} {E : Family D} {A : Profile D → ℝ} {δ b : ℝ}

theorem sixth_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ t, f (-t) = f t)
    {M t : ℝ} (hb : ∀ x : ℝ, |x| ≤ |t| → |iteratedDeriv 6 f x| ≤ M) :
    |f t - (iteratedDeriv 0 f 0 / (0 : ℕ).factorial +
      t ^ 2 * (iteratedDeriv 2 f 0 / (2 : ℕ).factorial) +
      t ^ 4 * (iteratedDeriv 4 f 0 / (4 : ℕ).factorial))| ≤ M / 720 * t ^ 6 := by
  by_cases h : 0 = t
  · subst t
    simp
  have h₁ := odd_derivative_zero he (by decide : Odd 1)
  have h₃ := odd_derivative_zero he (by decide : Odd 3)
  have h₅ := odd_derivative_zero he (by decide : Odd 5)
  have hh (j : ℕ) : iteratedDerivWithin j f (Set.uIcc 0 t) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
      ((contDiff_infty.mp hf j).contDiffAt) Set.left_mem_uIcc
  obtain ⟨x, hx, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5)
    h ((contDiff_infty.mp hf 6).contDiffOn)
  have hxt : |x| ≤ |t| := abs_le.mpr
    ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hx.1.le,
      hx.2.le.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  have htay : taylorWithinEval f 5 (Set.uIcc 0 t) 0 t =
      iteratedDeriv 0 f 0 / (0 : ℕ).factorial +
        t ^ 2 * (iteratedDeriv 2 f 0 / (2 : ℕ).factorial) +
        t ^ 4 * (iteratedDeriv 4 f 0 / (4 : ℕ).factorial) := by
    rw [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, taylorWithinEval_succ,
      taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylorWithinEval_succ, taylor_within_zero_eval, hh, hh, hh, hh, hh]
    norm_num [h₁, h₃, h₅, Nat.factorial, smul_eq_mul]
    ring
  rw [htay, sub_zero] at hr
  rw [hr, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 6)]
  norm_num [Nat.factorial]
  linarith only [mul_le_mul_of_nonneg_right (hb x hxt) (by positivity : 0 ≤ t ^ 6)]

/-- Properties of the rescaled energy and the last-link source. -/
structure Regular (E : Family D) (A : Profile D → ℝ) (δ b : ℝ) : Prop where
  energy : Scales 2 E
  damped : Damped E δ b
  tilt : ContDiff ℝ ∞ A
  current_scale : Scales 1 (current A)
  contact_scale : Scales 0 (tiltJet A 2)
  energy_parity : ∀ r x, E (r, -x) = E (-r, x)
  tilt_parity : ∀ r t x, A (r, t, -x) = A (-r, t, x)
  tilt_zero : ∀ r x, A (r, 0, x) = 0
  centred : ∀ x, tiltJet A 1 (0, x) = 0

theorem Regular.uniform (h : Regular E A δ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R κ : ℝ, 0 < κ → Inside δ R (stepSize κ) →
      |κ * stiffness R E A (stepSize κ) - κ * loopContraction R E A 0 -
        loopContraction R E A 2 - loopContraction R E A 4 / κ| ≤ M / κ ^ 2 := by
  obtain ⟨M, hm, hu, _⟩ := controlled_stiffness h.damped h.energy
    h.current_scale h.contact_scale 6
  refine ⟨M / 720, by positivity, fun R κ hk hi ↦ ?_⟩
  have he := h.energy.smooth
  have ha := h.tilt
  have hb := sixth_bound (stiffness_smooth hi.pos he ha)
    (stiffness_even he ha h.energy_parity h.tilt_parity)
    (t := stepSize κ) (M := M) (fun x hx ↦ hu R x
      ⟨hi.1, (mul_le_mul_of_nonneg_right hx hi.pos.le).trans hi.2⟩)
  rw [stiffness_contraction hi.pos he ha, stiffness_contraction hi.pos he ha,
    stiffness_contraction hi.pos he ha] at hb
  have h₁ := mul_le_mul_of_nonneg_left hb hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk,
    show stepSize κ ^ 6 = stepSize κ ^ 4 * stepSize κ ^ 2 by ring,
    size_sq hk, size_four hk] at h₁
  convert h₁ using 1
  · congr 1
    field_simp
    ring
  · field_simp

/-- Fixed physical radius as the rescaled radius goes to infinity. -/
def window (d κ : ℝ) := d * Real.sqrt κ

theorem window_inside {d κ : ℝ} (hd : 0 < d) (h : d ≤ δ) (hk : d⁻¹ ^ 2 ≤ κ) :
    Inside δ (window d κ) (stepSize κ) := by
  have hs := Real.le_sqrt_of_sq_le hk
  have hp := (inv_pos.mpr hd).trans_le hs
  unfold window stepSize
  constructor
  · exact (mul_inv_cancel₀ hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left hs hd.le)
  · rw [abs_of_pos (inv_pos.mpr hp), mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one]
    exact h

theorem window_square {κ : ℝ} (hk : 0 < κ) (d : ℝ) : window d κ ^ 2 = d ^ 2 * κ := by
  rw [window, mul_pow, Real.sq_sqrt hk.le]

theorem weighted_tail {κ d R : ℝ} (hb : 0 < b) (hk : 0 < κ) (hd : 0 < d)
    (hr : window d κ ≤ R) :
    κ * Real.exp (-b * R ^ 2) ≤ (6 / (b * d ^ 2) ^ 3) / κ ^ 2 := by
  have hm : 0 < window d κ := by unfold window; positivity
  have hs := pow_le_pow_left₀ hm.le hr 2
  rw [window_square hk] at hs
  let t := b * d ^ 2 * κ
  have ht : 0 < t := by unfold t; positivity
  have h := Real.pow_div_factorial_le_exp t ht.le 3
  norm_num [Nat.factorial] at h
  calc
    _ ≤ κ * Real.exp (-t) := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
      unfold t
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs hb.le
    _ ≤ κ * (t ^ 3 / 6)⁻¹ := by
      rw [Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) hk.le
    _ = _ := by unfold t; field_simp

theorem transport_three {κ M u a₀ a₂ a₄ L₀ L₂ L₄ C₀ C₂ C₄ : ℝ} (hk : 1 ≤ κ)
    (h : |u - κ * a₀ - a₂ - a₄ / κ| ≤ M / κ ^ 2)
    (ha : κ * |a₀ - L₀| ≤ C₀ / κ ^ 2)
    (hb : |a₂ - L₂| ≤ C₂ / κ ^ 2)
    (hc : |a₄ - L₄| ≤ C₄ / κ ^ 2) :
    |u - κ * L₀ - L₂ - L₄ / κ| ≤ (M + C₀ + C₂ + C₄) / κ ^ 2 := by
  have hk' := zero_lt_one.trans_le hk
  have h₁ : |κ * (a₀ - L₀)| ≤ C₀ / κ ^ 2 := by
    rw [abs_mul, abs_of_pos hk']
    exact ha
  have h₄ : |(a₄ - L₄) / κ| ≤ C₄ / κ ^ 2 := by
    rw [abs_div, abs_of_pos hk']
    exact (div_le_self (abs_nonneg _) hk).trans hc
  rw [show u - κ * L₀ - L₂ - L₄ / κ =
        (u - κ * a₀ - a₂ - a₄ / κ) + κ * (a₀ - L₀) + (a₂ - L₂) + (a₄ - L₄) / κ by ring,
    add_div, add_div, add_div]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h h₁)) hb)) h₄)

def whole (E : Family D) (A : Profile D → ℝ) (k : ℕ) :=
  limUnder atTop (fun R ↦ loopContraction R E A k)

theorem Regular.coefficient (h : Regular E A δ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |loopContraction R E A k - whole E A k| ≤ C * Real.exp (-b * R ^ 2) := by
  obtain ⟨L, C, hc, hl⟩ := contraction_limit h.damped h.energy h.tilt
    h.current_scale h.contact_scale k
  have ht : Tendsto (fun R : ℝ ↦ C * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun R : ℝ ↦ -b * R ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr h.damped.2.2.1)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp ht').const_mul C
  have hL : Tendsto (fun R ↦ loopContraction R E A k) atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds hε)]
      with R hr he
    rw [Real.dist_eq]
    exact (hl R hr).trans_lt he
  rw [whole, hL.limUnder_eq]
  exact ⟨C, hc, hl⟩

theorem Regular.weighted_coefficient (h : Regular E A δ b) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R κ : ℝ, 0 < κ → 1 ≤ R → window d κ ≤ R →
      κ * |loopContraction R E A k - whole E A k| ≤ C / κ ^ 2 := by
  obtain ⟨C, hc, hl⟩ := h.coefficient k
  have hb := h.damped.2.2.1
  refine ⟨C * (6 / (b * d ^ 2) ^ 3), by positivity, fun R κ hk hr hw ↦ ?_⟩
  apply (mul_le_mul_of_nonneg_left (hl R hr) hk.le).trans
  rw [mul_left_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_tail hb hk hd hw) hc

/-- The three coefficients are independent of the chart in the full interval
of physical radii [d,δ]. The error is uniform over this interval. -/
theorem Regular.expansion (h : Regular E A δ b) {d : ℝ} (hd : 0 < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R κ : ℝ, 1 ≤ κ → Inside δ R (stepSize κ) → window d κ ≤ R →
      |κ * stiffness R E A (stepSize κ) - κ * whole E A 0 -
        whole E A 2 - whole E A 4 / κ| ≤ M / κ ^ 2 := by
  obtain ⟨M, hm, hu⟩ := h.uniform
  obtain ⟨C₀, hc₀, h₀⟩ := h.weighted_coefficient hd 0
  obtain ⟨C₂, hc₂, h₂⟩ := h.weighted_coefficient hd 2
  obtain ⟨C₄, hc₄, h₄⟩ := h.weighted_coefficient hd 4
  refine ⟨M + C₀ + C₂ + C₄, by positivity, fun R κ hk hi hw ↦ ?_⟩
  have hk' := zero_lt_one.trans_le hk
  exact transport_three hk (hu _ _ hk' hi) (h₀ _ _ hk' hi.1 hw)
    ((le_mul_of_one_le_left (abs_nonneg _) hk).trans (h₂ _ _ hk' hi.1 hw))
    ((le_mul_of_one_le_left (abs_nonneg _) hk).trans (h₄ _ _ hk' hi.1 hw))

end Expansion

/-! ## Scaling identities for the Wilson interaction -/

section Pullback

variable {D d n : ℕ} {F : Family D} {A : Profile D → ℝ}

theorem scales_radial (hf : ContDiff ℝ ∞ F)
    (he : ∀ r t : ℝ, 0 < t → ∀ x, F (t * r, t⁻¹ • x) = F (r, x)) :
    Scales 0 F := by
  refine ⟨hf, fun p ↦ F (p.1, p.2.2),
    hf.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)), fun r t ht x ↦ ?_⟩
  rw [pow_zero, one_mul, he r t ht]

theorem Scales.pull (hf : Scales n F) (L : Point d →ₗ[ℝ] Point D) :
    Scales n (fun p : ℝ × Point d ↦ F (p.1, L p.2)) := by
  obtain ⟨hs, P, hp, he⟩ := hf
  have hl := L.continuous_of_finiteDimensional
  have h : ContDiff ℝ ∞ L := (⟨L, hl⟩ : Point d →L[ℝ] Point D).contDiff
  refine ⟨hs.comp (contDiff_fst.prodMk (h.comp contDiff_snd)),
    fun p ↦ P (p.1, p.2.1, L p.2.2),
    hp.comp (contDiff_fst.prodMk (((contDiff_fst).prodMk
      (h.comp contDiff_snd)).comp contDiff_snd)), fun r t ht x ↦ ?_⟩
  dsimp only
  rw [map_smul, he r t ht]

theorem Scales.slope (hf : Scales n F) : Scales (n + 1) (slopeAtZero F) := by
  obtain ⟨hs, P, hp, he⟩ := hf
  refine ⟨slope_smooth hs, slopeAtZero P, slope_smooth hp, fun r t ht x ↦ ?_⟩
  rw [slopeAtZero, slopeAtZero, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  have hd := ((rate_deriv hs (t * (s * r)) (t⁻¹ • x)).comp (s * r)
    ((hasDerivAt_id' (s * r)).const_mul t)).const_mul (t ^ n)
  have h : HasDerivAt (fun u ↦ t ^ n * F (t * u, t⁻¹ • x)) (rate P (s * r, t, x))
      (s * r) := by
    simp only [he _ t ht]
    exact rate_deriv hp (s * r) (t, x)
  rw [← hd.unique h, pow_succ, mul_left_comm s t r]
  ring

theorem slice_slope (ha : ContDiff ℝ ∞ A) (s : ℝ) :
    slice (slopeAtZero A) s = slopeAtZero (slice A s) := by
  funext ⟨r, x⟩
  unfold slice slopeAtZero
  apply intervalIntegral.integral_congr
  intro t _
  exact (rate_deriv ha (t * r) (s, x)).unique
    (rate_deriv (profile_slice ha s) (t * r) x)

theorem scales_tilt (ha : ContDiff ℝ ∞ A)
    (he : ∀ r t : ℝ, 0 < t → ∀ s x, A (t * r, s, t⁻¹ • x) = A (r, s, x)) (j : ℕ) :
    Scales 0 (tiltJet A j) := by
  refine scales_radial (tiltJet_smooth ha _) fun r t ht x ↦ ?_
  simp only [tiltJet, he _ _ ht]

end Pullback

section Vacuum

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    (S : Finset (Link4D N)) (w : Link4D M → ℝ) (α : ℝ)

theorem sample_rescale (r s t : ℝ) (ht : t ≠ 0) (x : Point (dim S)) :
    sample S 0 (t * r, s, t⁻¹ • x) = sample S 0 (r, s, x) := by
  rw [← scale_sample, ← scale_sample S r s, mul_comm t, mul_smul, smul_inv_smul₀ ht]

theorem density_rescale (r t : ℝ) (ht : t ≠ 0) (x : Point (dim S)) :
    density S (t * r) (t⁻¹ • x) = density S r x := by
  simp only [density, generator_scale, mul_comm t r, mul_smul, smul_inv_smul₀ ht]

theorem tilt_rescale (r t : ℝ) (ht : 0 < t) (s : ℝ) (x : Point (dim S)) :
    angularTilt S w α (t * r, s, t⁻¹ • x) = angularTilt S w α (r, s, x) := by
  simp only [angularTilt, angularAction, radius, sample_rescale S r _ t ht.ne']

theorem scales_main : Scales 0 (slice (scaledWilson S 0 w α) 0) := by
  refine scales_radial (profile_slice (scaledWilson_smooth S 0 w α) _) fun r t ht x ↦ ?_
  simp only [slice, ← joint_scale, mul_comm t r, mul_smul, smul_inv_smul₀ ht.ne']

variable (M) in
theorem scales_log_radius : Scales 0 (slice (radialAction S 0 M) 0) := by
  refine scales_radial (profile_slice (radial_smooth S 0) _) fun r t ht x ↦ ?_
  simp only [slice, radialAction, radius, sample_rescale S r _ t ht.ne']

variable (M) in
theorem scales_change {α : ℝ} (ha : 0 < α) :
    Scales 0 (slice (radialChange S 0 M α) 0) := by
  let P : Profile (dim S) → ℝ := fun p ↦
    radialRemainder S 0 M α (p.2.1 * p.1) (p.1, 0, p.2.2) -
      radialRemainder S 0 M α (p.2.1 * p.1) (0, 0, p.2.2)
  have hs : ContDiff ℝ ∞ P := by
    apply ContDiff.sub
    · exact radialRemainder_smooth S 0 ha (by fun_prop) (by fun_prop)
    · exact radialRemainder_smooth S 0 ha (by fun_prop) (by fun_prop)
  refine ⟨profile_slice (radialChange_smooth S 0 ha) _, P, hs, fun r t ht x ↦ ?_⟩
  simp only [P, pow_zero, one_mul, slice, radialChange, radialRemainder, radius,
    sample_flat, sample_rescale S r _ t ht.ne']

theorem scales_volume : Scales 0 (slice (volumeAction S) 0) := by
  refine scales_radial (profile_slice (volume_smooth S) _) fun r t ht x ↦ ?_
  simp only [slice, volumeAction, density_rescale S r t ht.ne']

theorem scales_vacuum {α : ℝ} (ha : 0 < α) : Scales 2 (vacuum S w α) := by
  let A := scaledWilson S 0 w α
  let B := radialAction S 0 M
  let C := radialChange S 0 M α
  let L : Family (dim S) := fun p ↦ p.1
  let F : Family (dim S) := fun p ↦ B (0, 0, p.2)
  have hs : ContDiff ℝ ∞ A := scaledWilson_smooth S 0 w α
  have h₁ : Scales 0 L := by
    refine ⟨contDiff_fst, fun p ↦ p.2.1 * p.1, by fun_prop, fun r t _ _ ↦ ?_⟩
    simp [L]
  have h₂ : Scales 0 F := by
    refine scales_radial ((radial_smooth S 0).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))) fun r t _ x ↦ ?_
    simp only [F, B, radialAction, radius, sample_flat]
  have h₃ : Scales 2 (slice (slopeAtZero (slopeAtZero A)) 0) := by
    rw [slice_slope (slope_smooth hs), slice_slope hs]
    exact (scales_main S w α).slope.slope
  have he : vacuum S w α = slice (slopeAtZero (slopeAtZero A)) 0 +
      (slice B 0 - F) + L * (L * slice C 0) + slice (volumeAction S) 0 := rfl
  rw [he]
  exact ((h₃.add ((scales_log_radius (M := M) S).sub h₂)).add
    (h₁.mul (h₁.mul (scales_change (M := M) S ha)))).add (scales_volume S)

theorem scales_current : Scales 1 (current (angularTilt S w α)) :=
  (scales_tilt (angularTilt_smooth S w α) (tilt_rescale S w α) 1).slope

theorem scales_contact : Scales 0 (tiltJet (angularTilt S w α) 2) :=
  scales_tilt (angularTilt_smooth S w α) (tilt_rescale S w α) 2

end Vacuum

/-! ## The quadratic form on the joint chart

Both costs in the block kernels are differentiated along the same
curve. In the middle field the incoming cost measures the mismatch
with the fine paths. The outgoing cost measures the average visible
to the final external field.
-/

section Costs

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    (S : Finset (Link4D N)) (x : Point (dim S))

def bare (r : ℝ) := actionProfile S 0 (r, 0, x)

theorem bare_smooth : ContDiff ℝ ∞ (bare S x) :=
  (sample_action_smooth S 0).comp (contDiff_id.prodMk contDiff_const)

theorem bare_min : IsLocalMin (bare S x) 0 := by
  refine Eventually.of_forall fun r ↦ ?_
  change actionProfile S 0 (0, 0, x) ≤ actionProfile S 0 (r, 0, x)
  rw [action_at_flat]
  exact action_nonneg _ _ _

theorem bare_eq (r : ℝ) :
    bare S x r = 2 * Fintype.card (Plaquette4D N) -
      wilsonAction4D chi 1 (curve (generator S x) r) := by
  rw [← sample_curve, wilsonAction4D, one_mul]
  unfold bare actionProfile action
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rfl

theorem bare_second :
    iteratedDeriv 2 (bare S x) 0 = total (linPlaqCurl (generator S x)) := by
  let c := 2 * (Fintype.card (Plaquette4D N) : ℝ)
  have he : bare S x = fun r ↦ c + -wilsonAction4D chi 1 (curve (generator S x) r) :=
    funext (bare_eq S x)
  rw [he, iteratedDeriv_const_add (by decide : 0 < 2), iteratedDeriv_fun_neg,
    wilson_jet, neg_neg]
  rfl

section
omit [∀ i, NeZero (N i)]

variable (X : Link4D N → Tangent) (Y : Link4D M → Tangent) (α : ℝ)

def penalty (r : ℝ) := α * ∑ l : Link4D M, wire X l (Y l) r

theorem penalty_smooth : ContDiff ℝ ∞ (penalty X Y α) :=
  contDiff_const.mul (ContDiff.sum fun l _ ↦ wire_smooth X l (Y l))

theorem penalty_zero : penalty X Y α 0 = 0 := by
  have hf (l : Link4D M) : 1 / 2 ≤ pathRadius (1 : Link4D N → SU2Group) l ^ 2 := by
    rw [radius_at_one]; norm_num
  unfold penalty
  rw [show (∑ l : Link4D M, wire X l (Y l) 0) = 0 from Finset.sum_eq_zero
    (fun l _ ↦ by
      rw [wire, curve_unit, smoothRadius_eq _ _ (hf l), radius_at_one, motion_origin,
        unit_action, chi_one_eq]
      ring), mul_zero]

theorem penalty_min {α : ℝ} (ha : 0 ≤ α) : IsLocalMin (penalty X Y α) 0 := by
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ l : Link4D M, wire X l (Y l) 0 ≤ wire X l (Y l) r :=
    eventually_all.mpr fun l ↦ wire_min X l (Y l)
  filter_upwards [hh] with r hr
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hr l) ha

theorem penalty_second {α : ℝ} (ha : 0 ≤ α) :
    α * total (linStapledAvg X - Y) ≤ iteratedDeriv 2 (penalty X Y α) 0 := by
  unfold penalty
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum
    (f := fun l : Link4D M ↦ wire X l (Y l))
    (fun l _ ↦ (contDiff_infty.mp (wire_smooth X l _) 2).contDiffAt)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) ha
  rw [Pi.sub_apply, norm_sub_rev]
  exact wire_lower X l (Y l)

theorem motion_null (r : ℝ) : motion 0 r = 1 := by
  rw [← tangent_zero, motion_fixed]

end

variable (α : ℝ)

theorem penalty_unit (w : Link4D M → ℝ) (r : ℝ) :
    angularAction S 0 w α (r, 0, x) =
      penalty (generator S x) (0 : Link4D M → Tangent) α r := by
  rw [angularAction, penalty, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [wire, radius, sample_curve, target, zero_mul, Pi.zero_apply,
    motion_null, MonopoleFreeOpenCylinder4D.su2DiagRot_zero]

end Costs

section Reduction

variable {D : ℕ} {F : Family D}

def reduced (F : Family D) := slopeAtZero (slopeAtZero F)

theorem reduced_zero (hf : ContDiff ℝ ∞ F) (x : Point D) :
    reduced F (0, x) = iteratedDeriv 2 (fun r ↦ F (r, x)) 0 / 2 := by
  have h := coefficient_slope hf 1 x
  rw [← coefficient_slope (slope_smooth hf) 0, coefficient_zero] at h
  simpa [coefficient, Nat.factorial, reduced] using h

theorem reduced_value (hf : ContDiff ℝ ∞ F) (x : Point D)
    (hz : F (0, x) = 0) (hm : IsLocalMin (fun r ↦ F (r, x)) 0)
    {κ : ℝ} (hk : 0 < κ) :
    reduced F (stepSize κ, x) = κ * F (stepSize κ, x) := by
  have hh : rate F (0, x) = 0 := (rate_deriv hf 0 x).deriv.symm.trans hm.deriv_eq_zero
  have h : 0 < stepSize κ := by unfold stepSize; positivity
  rw [reduced, double_slope hf h.ne', hh, hz, mul_zero, sub_zero, sub_zero, size_sq hk,
    div_inv_eq_mul, mul_comm]

theorem reduced_parity (hf : ContDiff ℝ ∞ F) (hp : ∀ r x, F (r, -x) = F (-r, x))
    (r : ℝ) (x : Point D) : reduced F (r, -x) = reduced F (-r, x) := by
  let A : Profile D → ℝ := fun p ↦ F (p.1, p.2.2)
  have ha : ContDiff ℝ ∞ A := hf.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have he : reduced F = slice (slopeAtZero (slopeAtZero A)) 0 := by
    rw [slice_slope (slope_smooth ha), slice_slope ha]
    rfl
  rw [he]
  exact leading_reverse ha (fun v _ y ↦ hp v y) r 0 x

end Reduction

section OneBlock

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    (S : Finset (Link4D N)) (w : Link4D M → ℝ) (α : ℝ)

def leading := slice (scaledWilson S 0 w α) 0

def correction := vacuum S w α - reduced (leading S w α)

theorem leading_eq (x : Point (dim S)) :
    (fun r ↦ leading S w α (r, x)) = fun r ↦ bare S x r +
      penalty (generator S x) (0 : Link4D M → Tangent) α r := by
  funext r
  rw [leading, slice, scaledWilson, Pi.add_apply, penalty_unit]
  rfl

theorem leading_zero (x : Point (dim S)) : leading S w α (0, x) = 0 := by
  rw [leading, slice, scaledWilson, Pi.add_apply, action_at_flat, angular_zero, zero_add]

theorem leading_min {α : ℝ} (ha : 0 ≤ α) (x : Point (dim S)) :
    IsLocalMin (fun r ↦ leading S w α (r, x)) 0 := by
  rw [leading_eq]
  exact (bare_min S x).add (penalty_min _ _ ha)

theorem leading_smooth : ContDiff ℝ ∞ (leading S w α) := (scales_main S w α).smooth

theorem scales_correction {α : ℝ} (ha : 0 < α) : Scales 2 (correction S w α) :=
  (scales_vacuum S w ha).sub (scales_main S w α).slope.slope

theorem vacuum_zero (x : Point (dim S)) :
    vacuum S w α (0, x) = iteratedDeriv 2 (fun r ↦ leading S w α (r, x)) 0 / 2 := by
  have h := centeredProfile_zero (scaledWilson_smooth S 0 w α)
    (radialAction S 0 M) (radialChange S 0 M α) (0, x)
  rw [coefficient_zero] at h
  change sharpProfile S 0 w α (0, 0, x) = _
  rw [sharpProfile, Pi.add_apply, volume_zero, add_zero, h]
  norm_num [leading, slice, coefficient, Nat.factorial]

theorem correction_zero (x : Point (dim S)) : correction S w α (0, x) = 0 := by
  rw [correction, Pi.sub_apply, reduced_zero (leading_smooth S w α), vacuum_zero, sub_self]

theorem correction_parity (r : ℝ) (x : Point (dim S)) :
    correction S w α (r, -x) = correction S w α (-r, x) := by
  have hp : ∀ r x, leading S w α (r, -x) = leading S w α (-r, x) :=
    fun v y ↦ scaledWilson_reverse S 0 w α v 0 y
  rw [correction, Pi.sub_apply, Pi.sub_apply, reduced_parity (leading_smooth S w α) hp]
  exact congrArg (· - _) (sharp_reverse S 0 w α r 0 x)

theorem vacuum_decomposition {κ α : ℝ} (ha : 0 < α) (hk : 0 < κ)
    (x : Point (dim S)) :
    vacuum S w α (stepSize κ, x) =
      κ * leading S w α (stepSize κ, x) + correction S w α (stepSize κ, x) := by
  rw [correction, Pi.sub_apply, reduced_value (leading_smooth S w α) x
    (leading_zero S w α x) (leading_min S w ha.le x) hk]
  ring

theorem vacuum_lower {α : ℝ} (ha : 0 ≤ α) (x : Point (dim S)) :
    total (linPlaqCurl (generator S x)) +
      α * total (fun l : Link4D M ↦ linStapledAvg (generator S x) l) ≤
        2 * vacuum S w α (0, x) := by
  rw [vacuum_zero, leading_eq, iteratedDeriv_fun_add
    (contDiff_infty.mp (bare_smooth S x) 2).contDiffAt
    (contDiff_infty.mp (penalty_smooth _ _ _) 2).contDiffAt, bare_second]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h := penalty_second (generator S x) (0 : Link4D M → Tangent) ha
  rw [sub_zero] at h
  exact add_le_add le_rfl h

def oneMargin (α : ℝ) := min 1 α / (6 * 46208)

variable {α : ℝ}

theorem vacuum_floor (h : ∀ i, N i = 2 * M i) (ha : 0 < α)
    (x : Point (dim (tree M N))) :
    6 * oneMargin α * mass x ≤ vacuum (tree M N) w α (0, x) := by
  let X := generator (tree M N) x
  let U : Link4D M → Tangent := linStapledAvg X
  have h₀ : 2 * mass x ≤ 32 * total U + 46208 * total (linPlaqCurl X) := by
    have hx := nonTree_plaq_stapled_sum_le h (freeField (tree M N) x)
    rw [generate_tree] at hx
    exact (generator_total (tree M N) x).symm.le.trans hx
  have hp : 0 < min 1 α := lt_min zero_lt_one ha
  have hc := mul_le_mul_of_nonneg_left h₀ hp.le
  have h₁ : min 1 α * total U ≤ α * total U :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (total_nonneg _)
  have h₂ : min 1 α * total (linPlaqCurl X) ≤ 1 * total (linPlaqCurl X) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (total_nonneg _)
  have hl : total (linPlaqCurl X) + α * total U ≤
      2 * vacuum (tree M N) w α (0, x) := vacuum_lower _ _ ha.le _
  unfold oneMargin
  linarith only [hc, h₁, h₂, hl, mul_nonneg ha.le (total_nonneg U)]

theorem one_regular (h : ∀ i, N i = 2 * M i) (ha : 0 < α) :
    ∃ δ, Regular (vacuum (tree M N) w α) (angularTilt (tree M N) w α) δ (oneMargin α) := by
  have hb : 0 < oneMargin α := by unfold oneMargin; positivity
  have he := scales_vacuum (tree M N) w ha
  obtain ⟨δ, hd⟩ := damped_of_floor he hb (A := 0) (fun x ↦ by
    rw [sub_zero]; exact vacuum_floor w h ha x)
  exact ⟨δ, he, hd, angularTilt_smooth _ _ _, scales_current _ _ _, scales_contact _ _ _,
    fun r x ↦ sharp_reverse _ _ _ _ r 0 x, fun r t x ↦ angularTilt_reverse _ _ _ t x r,
    angularTilt_zero _ _ _, flat_current _ _ ha.le⟩

end OneBlock

/-! ## Splitting the coordinates and the product measure -/

section Paired

variable {m n : ℕ}

def middle (m n : ℕ) : Point (m + n) →ₗ[ℝ] Point m where
  toFun z i := z (Fin.castAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fine (m n : ℕ) : Point (m + n) →ₗ[ℝ] Point n where
  toFun z i := z (Fin.natAdd m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mass_split (z : Point (m + n)) :
    mass z = mass (middle m n z) + mass (fine m n z) :=
  Fin.sum_univ_add (fun i ↦ z i ^ 2)

theorem middle_smooth : ContDiff ℝ ∞ (middle m n) :=
  (⟨middle m n, (middle m n).continuous_of_finiteDimensional⟩ :
    Point (m + n) →L[ℝ] Point m).contDiff

theorem fine_smooth : ContDiff ℝ ∞ (fine m n) :=
  (⟨fine m n, (fine m n).continuous_of_finiteDimensional⟩ :
    Point (m + n) →L[ℝ] Point n).contDiff

def splitFields (m n : ℕ) : Point (m + n) ≃ᵐ Point m × Point n :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))

theorem splitFields_preserving (m n : ℕ) :
    MeasurePreserving (splitFields m n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv).symm

theorem splitFields_apply (z : Point (m + n)) :
    splitFields m n z = (middle m n z, fine m n z) := rfl

theorem join_fields (y : Point m) (x : Point n) :
    (splitFields m n).symm (y, x) = Fin.append y x := by
  apply (splitFields m n).injective
  rw [MeasurableEquiv.apply_symm_apply, splitFields_apply]
  exact Prod.ext (funext fun i ↦ (Fin.append_left y x i).symm)
    (funext fun i ↦ (Fin.append_right y x i).symm)

theorem append_continuous (m n : ℕ) :
    Continuous (fun z : Point m × Point n ↦ Fin.append z.1 z.2) := by
  apply continuous_pi
  intro i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective i
  cases j with
  | inl a =>
    change Continuous (fun z : Point m × Point n ↦ Fin.append z.1 z.2 (Fin.castAdd n a))
    simp only [Fin.append_left]
    exact (continuous_apply _).comp continuous_fst
  | inr a =>
    change Continuous (fun z : Point m × Point n ↦ Fin.append z.1 z.2 (Fin.natAdd m a))
    simp only [Fin.append_right]
    exact (continuous_apply _).comp continuous_snd

theorem append_box {R : ℝ} {y : Point m} {x : Point n} :
    Fin.append y x ∈ boxSet (m + n) (-R) R ↔
      y ∈ boxSet m (-R) R ∧ x ∈ boxSet n (-R) R := by
  constructor
  · intro h
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · simpa only [Fin.append_left] using h (Fin.castAdd n i) (Set.mem_univ _)
    · simpa only [Fin.append_right] using h (Fin.natAdd m i) (Set.mem_univ _)
  · rintro ⟨hy, hx⟩ i _
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).surjective i
    cases j with
    | inl a =>
      change Fin.append y x (Fin.castAdd n a) ∈ Set.Icc (-R) R
      rw [Fin.append_left]
      exact hy a (Set.mem_univ _)
    | inr a =>
      change Fin.append y x (Fin.natAdd m a) ∈ Set.Icc (-R) R
      rw [Fin.append_right]
      exact hx a (Set.mem_univ _)

theorem split_integral {f : Point (m + n) → ℝ} (hf : Continuous f) (R : ℝ) :
    (∫ z in boxSet (m + n) (-R) R, f z) =
      ∫ y in boxSet m (-R) R, ∫ x in boxSet n (-R) R, f (Fin.append y x) := by
  have hs : (splitFields m n).symm ⁻¹' boxSet (m + n) (-R) R =
      boxSet m (-R) R ×ˢ boxSet n (-R) R := by
    ext ⟨y, x⟩
    rw [Set.mem_preimage, join_fields]
    exact append_box
  have h := (splitFields_preserving m n).symm.setIntegral_preimage_emb
    (splitFields m n).symm.measurableEmbedding f (boxSet (m + n) (-R) R)
  rw [hs] at h
  have hj : (fun p ↦ f ((splitFields m n).symm p)) =
      (fun z : Point m × Point n ↦ f (Fin.append z.1 z.2)) := by
    funext ⟨y, x⟩; rw [join_fields]
  rw [← h, hj]
  exact setIntegral_prod _ ((hf.comp (append_continuous m n)).continuousOn.integrableOn_compact
    ((isCompact_boxSet _ _ _).prod (isCompact_boxSet _ _ _)))

end Paired

/-! ## The fluctuating middle links -/

section Double

variable {N M P : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)]
    (S : Finset (Link4D N)) (T : Finset (Link4D M))
    (w : Link4D P → ℝ) (α β : ℝ)

/-- The incoming angular penalty at a possibly nontrivial retained field. -/
def incoming (p : ℝ × Point (dim T + dim S)) :=
  let x := fine (dim T) (dim S) p.2
  let y := middle (dim T) (dim S) p.2
  let U := sample S 0 (p.1, 0, x)
  let V := sample T 0 (p.1, 0, y)
  α * ∑ l : Link4D M, (2 * smoothRadius U l - stapledLinkAct chi 1 U l (V l))

theorem incoming_smooth : ContDiff ℝ ∞ (incoming S T α) := by
  let d := dim T + dim S
  let U (p : ℝ × Point d) := sample S 0 (p.1, 0, fine (dim T) (dim S) p.2)
  let V (p : ℝ × Point d) := sample T 0 (p.1, 0, middle (dim T) (dim S) p.2)
  have hu (e : Link4D N) : SmoothGroup (fun p ↦ U p e) := by
    have h := sample_smooth S 0 e
    unfold SmoothGroup at h
    exact h.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk (fine_smooth.comp contDiff_snd)))
  have hv (l : Link4D M) : SmoothGroup (fun p ↦ V p l) := by
    have h := sample_smooth T 0 l
    unfold SmoothGroup at h
    exact h.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk (middle_smooth.comp contDiff_snd)))
  exact contDiff_const.mul (ContDiff.sum fun l _ ↦
    (contDiff_const.mul (radius_smooth hu l)).sub (act_smooth hu l (hv l)))

def pairLeading (p : ℝ × Point (dim T + dim S)) :=
  actionProfile S 0 (p.1, 0, fine (dim T) (dim S) p.2) + incoming S T α p +
    angularAction T 0 w β (p.1, 0, middle (dim T) (dim S) p.2)

theorem pairLeading_smooth : ContDiff ℝ ∞ (pairLeading S T w α β) :=
  (((sample_action_smooth S 0).comp (contDiff_fst.prodMk
    (contDiff_const.prodMk (fine_smooth.comp contDiff_snd)))).add
      (incoming_smooth S T α)).add
    ((angular_smooth T 0 w β).comp (contDiff_fst.prodMk
      (contDiff_const.prodMk (middle_smooth.comp contDiff_snd))))

theorem pairLeading_scales : Scales 0 (pairLeading S T w α β) := by
  refine scales_radial (pairLeading_smooth S T w α β) fun r t ht z ↦ ?_
  have hu (x : Point (dim S)) :
      field S 0 0 (t⁻¹ • x) (t * r) = field S 0 0 x r :=
    sample_rescale S r 0 t ht.ne' x
  simp only [pairLeading, incoming, angularAction, radius, actionProfile, action,
    map_smul, sample_rescale S r 0 t ht.ne', sample_rescale T r 0 t ht.ne', hu]

theorem pairLeading_parity (r : ℝ) (z : Point (dim T + dim S)) :
    pairLeading S T w α β (r, -z) = pairLeading S T w α β (-r, z) := by
  simp only [pairLeading, incoming, map_neg, angular_reverse, actionProfile, action,
    sample, field_reverse]

theorem pairLeading_curve (z : Point (dim T + dim S)) :
    let x := fine (dim T) (dim S) z
    let y := middle (dim T) (dim S) z
    let X := generator S x
    let Y := generator T y
    (fun r ↦ pairLeading S T w α β (r, z)) =
      fun r ↦ bare S x r + penalty X Y α r + penalty Y (0 : Link4D P → Tangent) β r := by
  intro x y X Y
  funext r
  rw [pairLeading, penalty_unit]
  simp only [incoming, sample_curve, bare, penalty, wire, curve, X, Y, x, y]

theorem pairLeading_zero (z : Point (dim T + dim S)) :
    pairLeading S T w α β (0, z) = 0 := by
  have he := congrFun (pairLeading_curve S T w α β z) 0
  simpa only [bare, action_at_flat, penalty_zero, zero_add] using he

variable {α β : ℝ}

theorem pairLeading_min (ha : 0 < α) (hb : 0 < β) (z : Point (dim T + dim S)) :
    IsLocalMin (fun r ↦ pairLeading S T w α β (r, z)) 0 := by
  rw [pairLeading_curve]
  exact ((bare_min S _).add (penalty_min _ _ ha.le)).add (penalty_min _ _ hb.le)

def pairEnergy (α β : ℝ) (p : ℝ × Point (dim T + dim S)) :=
  reduced (pairLeading S T w α β) p +
    correction S (0 : Link4D M → ℝ) α (p.1, fine (dim T) (dim S) p.2) +
    correction T w β (p.1, middle (dim T) (dim S) p.2)

theorem pairEnergy_scales (ha : 0 < α) (hb : 0 < β) :
    Scales 2 (pairEnergy S T w α β) :=
  (((pairLeading_scales S T w α β).slope.slope.add
    ((scales_correction S (0 : Link4D M → ℝ) ha).pull (fine (dim T) (dim S)))).add
      ((scales_correction T w hb).pull (middle (dim T) (dim S))))

theorem pairEnergy_parity (α β r : ℝ) (z : Point (dim T + dim S)) :
    pairEnergy S T w α β (r, -z) = pairEnergy S T w α β (-r, z) := by
  simp only [pairEnergy, map_neg, correction_parity,
    reduced_parity (pairLeading_smooth S T w α β) (pairLeading_parity S T w α β)]

theorem pairEnergy_zero (α β : ℝ) (z : Point (dim T + dim S)) :
    pairEnergy S T w α β (0, z) =
      iteratedDeriv 2 (fun r ↦ pairLeading S T w α β (r, z)) 0 / 2 := by
  rw [pairEnergy, reduced_zero (pairLeading_smooth S T w α β),
    correction_zero, correction_zero, add_zero, add_zero]

theorem pairEnergy_lower (ha : 0 < α) (hb : 0 < β) (z : Point (dim T + dim S)) :
    let X := generator S (fine (dim T) (dim S) z)
    let Y := generator T (middle (dim T) (dim S) z)
    total (linPlaqCurl X) + α * total (linStapledAvg X - Y) +
      β * total (fun l : Link4D P ↦ linStapledAvg Y l) ≤ 2 * pairEnergy S T w α β (0, z) := by
  intro X Y
  have h₁ := bare_smooth S (fine (dim T) (dim S) z)
  have h₂ := penalty_smooth X Y α
  have h₃ := penalty_smooth Y (0 : Link4D P → Tangent) β
  rw [pairEnergy_zero, pairLeading_curve, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    iteratedDeriv_fun_add (contDiff_infty.mp (h₁.add h₂) 2).contDiffAt
      (contDiff_infty.mp h₃ 2).contDiffAt,
    iteratedDeriv_fun_add (contDiff_infty.mp h₁ 2).contDiffAt
      (contDiff_infty.mp h₂ 2).contDiffAt, bare_second]
  have h := penalty_second Y (0 : Link4D P → Tangent) hb.le
  rw [sub_zero] at h
  exact add_le_add (add_le_add le_rfl (penalty_second X Y ha.le)) h

def pairMargin (α β : ℝ) := min 1 (min α β) / (6 * 436431248)

theorem pairEnergy_floor (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (ha : 0 < α) (hb : 0 < β) (z : Point (dim (tree P M) + dim (tree M N))) :
    6 * pairMargin α β * mass z ≤ pairEnergy (tree M N) (tree P M) w α β (0, z) := by
  let x := fine (dim (tree P M)) (dim (tree M N)) z
  let y := middle (dim (tree P M)) (dim (tree M N)) z
  let X := generator (tree M N) x
  let Y := generator (tree P M) y
  let U : Link4D P → Tangent := linStapledAvg Y
  let a := min 1 (min α β)
  have hp : 0 < a := lt_min zero_lt_one (lt_min ha hb)
  have hm : 2 * mass x + 2 * mass y ≤ 436431248 * total (linPlaqCurl X) +
      1703584 * total (linStapledAvg X - Y) + 4160 * total U := by
    have h := coupled_floor h₁ h₂ (freeField (tree M N) x) (freeField (tree P M) y)
    dsimp only at h
    rw [generate_tree, generate_tree, generator_total, generator_total] at h
    exact h
  have he : 2 * mass z = 2 * mass x + 2 * mass y := by
    rw [mass_split, mul_add, add_comm]
  rw [← he] at hm
  have h : total (linPlaqCurl X) + α * total (linStapledAvg X - Y) + β * total U ≤
      2 * pairEnergy (tree M N) (tree P M) w α β (0, z) := pairEnergy_lower _ _ w ha hb z
  have hc : a * total (linPlaqCurl X) ≤ 1 * total (linPlaqCurl X) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (total_nonneg _)
  have hs : a * total (linStapledAvg X - Y) ≤ α * total (linStapledAvg X - Y) :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (total_nonneg _)
  have ht : a * total U ≤ β * total U :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (total_nonneg _)
  change 6 * (a / (6 * 436431248)) * mass z ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hm hp.le, hc, hs, ht,
    mul_nonneg ha.le (total_nonneg (linStapledAvg X - Y)), mul_nonneg hb.le (total_nonneg U)]

def pairTilt (β : ℝ) (p : Profile (dim T + dim S)) :=
  angularTilt T w β (p.1, p.2.1, middle (dim T) (dim S) p.2.2)

theorem pairTilt_smooth (β : ℝ) : ContDiff ℝ ∞ (pairTilt S T w β) :=
  (angularTilt_smooth T w β).comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (middle_smooth.comp (contDiff_snd.comp contDiff_snd))))

theorem pairTilt_scales (β : ℝ) (k : ℕ) : Scales 0 (tiltJet (pairTilt S T w β) k) := by
  refine scales_tilt (pairTilt_smooth S T w β) (fun r t ht u z ↦ ?_) k
  simp only [pairTilt, map_smul, tilt_rescale T w β r t ht]

theorem pairTilt_zero (β r : ℝ) (z : Point (dim T + dim S)) :
    pairTilt S T w β (r, 0, z) = 0 := angularTilt_zero T w β r (middle (dim T) (dim S) z)

theorem pairTilt_centred (hb : 0 < β) (z : Point (dim T + dim S)) :
    tiltJet (pairTilt S T w β) 1 (0, z) = 0 :=
  flat_current T w hb.le (middle (dim T) (dim S) z)

theorem pair_regular (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (ha : 0 < α) (hb : 0 < β) :
    ∃ δ, Regular (pairEnergy (tree M N) (tree P M) w α β)
      (pairTilt (tree M N) (tree P M) w β) δ (pairMargin α β) := by
  have hc : 0 < pairMargin α β := by unfold pairMargin; positivity
  have he := pairEnergy_scales (tree M N) (tree P M) w ha hb
  obtain ⟨δ, hd⟩ := damped_of_floor he hc (A := 0)
    (fun z ↦ by rw [sub_zero]; exact pairEnergy_floor w h₁ h₂ ha hb z)
  refine ⟨δ, he, hd, pairTilt_smooth (tree M N) (tree P M) w β,
    (pairTilt_scales (tree M N) (tree P M) w β 1).slope,
    pairTilt_scales (tree M N) (tree P M) w β 2,
    pairEnergy_parity (tree M N) (tree P M) w α β, fun r t z ↦ ?_,
    pairTilt_zero (tree M N) (tree P M) w β, pairTilt_centred (tree M N) (tree P M) w hb⟩
  simp only [pairTilt, map_neg, angularTilt_reverse]

end Double

/-! ## Exact densities on the expanding chart

The bounded-coordinate domain lemmas can be used at radius one by
putting the entire factor R into the scale. No lower cutoff on R
beyond one is needed.
-/

section Physical

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    {R r δ κ α : ℝ} {S : Finset (Link4D N)}

def Fits (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (S : Finset (Link4D N)) (R r : ℝ) : Prop :=
  ∀ x ∈ boxSet (dim S) (-R) R, regular S 0 M (r, 0, x) ∧ 1 / 2 ≤ density S r x

variable (M S) in
theorem fits_domain : ∃ δ > 0, ∀ R r, Inside δ R r → Fits M S R r := by
  obtain ⟨d, hd, h⟩ := regular_domain S 0 M 1
  obtain ⟨a, ha, g⟩ := density_domain S 1
  refine ⟨min d a, lt_min hd ha, fun R r hr x hx ↦ ?_⟩
  have hi : |R * r| ≤ min d a := by
    rw [abs_mul, abs_of_pos hr.pos, mul_comm]; exact hr.2
  have hu (i : Fin (dim S)) : (R⁻¹ • x) i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hr.pos), ← div_eq_inv_mul, div_le_one hr.pos]
    exact abs_le.mpr (hx i (Set.mem_univ _))
  have hreg := h (R * r) (le_min_iff.mp hi).1 0 (by simpa using hd.le) _ hu
  have hden := g (R * r) (le_min_iff.mp hi).2 _ hu
  unfold regular at hreg
  rw [sample_rescale S r 0 R hr.pos.ne'] at hreg
  rw [density_rescale S r R hr.pos.ne'] at hden
  exact ⟨hreg, hden⟩

theorem Fits.point (h : Fits M S R (stepSize κ)) (w : Link4D M → ℝ)
    (ha : 0 < α) (hk : 0 < κ) (t : ℝ) {x : Point (dim S)}
    (hx : x ∈ boxSet (dim S) (-R) R) :
    blockWeight S 0 w α κ (stepSize κ, t, x) * density S (stepSize κ) x =
      blockWeight S 0 w α κ (0, 0, 0) * Real.exp (-biased S w α κ (stepSize κ) (t, x)) := by
  have hz : regular S 0 M (0, 0, x) := by
    intro l
    rw [sample_flat, radius_at_one]
    norm_num
  have he := centeredRatio_exact S 0 w ha hk 0 x (h x hx).1 hz (h x hx).2
  have h₀ : blockWeight S 0 w α κ (0, 0, x) = blockWeight S 0 w α κ (0, 0, 0) := by
    simp only [blockWeight, sample_flat]
  rw [centeredRatio, source_zero S 0 w ha.le, mul_zero, Real.exp_zero, mul_one, h₀] at he
  rw [blockWeight_tilt S w α κ (stepSize κ) t, biased, neg_add, Real.exp_add]
  change _ = _ * (Real.exp (-sharpProfile S 0 w α (stepSize κ, 0, x)) * _)
  rw [← he, neg_mul]
  have hne := (blockWeight_pos S 0 w α κ (0, 0, 0)).ne'
  field_simp

theorem Fits.weight (h : Fits M S R (stepSize κ)) (w : Link4D M → ℝ)
    (ha : 0 < α) (hk : 0 < κ) (hr : 0 < R) (t : ℝ) :
    chartWeight S w α R κ t = blockWeight S 0 w α κ (0, 0, 0) *
      boxIntegral R (fun p ↦ Real.exp (-biased S w α κ (stepSize κ) p)) t := by
  have hc := (smooth_slice (biased_smooth S w ha κ (stepSize κ)).neg.exp t).continuous
  rw [chartWeight, boxIntegral, boxIterIntegral_eq_setIntegral (neg_le_self hr.le) _ hc,
    ← integral_const_mul]
  exact setIntegral_congr_fun (isCompact_boxSet _ _ _).measurableSet
    fun _ hx ↦ h.point w ha hk t hx

end Physical

section Retained

variable {N M P : Fin 4 → ℕ}

def angularCost [∀ i, NeZero (M i)] (α : ℝ) (U : Link4D N → SU2Group)
    (V : Link4D M → SU2Group) :=
  α * ∑ l : Link4D M, (2 * smoothRadius U l - stapledLinkAct chi 1 U l (V l))

theorem kernel_change [∀ i, NeZero (M i)] (α κ : ℝ) (U : Link4D N → SU2Group)
    (V W : Link4D M → SU2Group) :
    stapledBlockKer SU2Group chi (α * κ) U V =
      stapledBlockKer SU2Group chi (α * κ) U W *
        Real.exp (-κ * (angularCost α U V - angularCost α U W)) := by
  unfold stapledBlockKer angularCost
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [stapledLinkKer, stapledLinkKer, div_mul_eq_mul_div, ← Real.exp_add,
    linkAct_scale _ _ _ (α * κ), linkAct_scale _ _ _ (α * κ)]
  congr 2
  ring

variable [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    {S : Finset (Link4D N)} {R κ α : ℝ}

theorem angularCost_eq (S : Finset (Link4D N)) (w : Link4D M → ℝ) (α r t : ℝ)
    (x : Point (dim S)) :
    angularCost α (sample S 0 (r, 0, x)) (target w t) = angularAction S 0 w α (r, t, x) := by
  rw [angularCost, Finset.mul_sum, angularAction]
  simp only [radius, frozen_sample S r t x]

theorem Fits.arbitrary (h : Fits M S R (stepSize κ)) (w : Link4D M → ℝ)
    (ha : 0 < α) (hk : 0 < κ) (V : Link4D M → SU2Group) {x : Point (dim S)}
    (hx : x ∈ boxSet (dim S) (-R) R) :
    let r := stepSize κ
    let U := sample S 0 (r, 0, x)
    stapledBlockKer SU2Group chi (α * κ) U V * wilsonBoltzmann4D chi κ U *
        density S r x =
      blockWeight S 0 w α κ (0, 0, 0) *
        Real.exp (-(κ * (bare S x r + angularCost α U V) + correction S w α (r, x))) := by
  intro r U
  have he := h.point w ha hk 0 hx
  rw [biased_zero, vacuum_decomposition S w ha hk x] at he
  rw [kernel_change α κ U V (target w 0)]
  have hp : leading S w α (r, x) = bare S x r + angularCost α U (target w 0) := by
    rw [show U = sample S 0 (r, 0, x) from rfl, angularCost_eq]
    rfl
  calc
    _ = (blockWeight S 0 w α κ (r, 0, x) * density S r x) *
        Real.exp (-κ * (angularCost α U V - angularCost α U (target w 0))) := by
      rw [blockWeight]
      unfold U
      ring
    _ = _ := by
      rw [he, mul_assoc (blockWeight S 0 w α κ (0, 0, 0)), ← Real.exp_add]
      change _ * Real.exp (-(κ * leading S w α (r, x) + correction S w α (r, x)) + _) = _
      rw [hp]
      congr 2
      ring

def topFactor (S : Finset (Link4D N)) (w : Link4D M → ℝ) (α κ : ℝ) :=
  blockWeight S 0 w α κ (0, 0, 0) / Real.exp (κ * (2 * Fintype.card (Plaquette4D N)))

theorem topFactor_pos (S : Finset (Link4D N)) (w : Link4D M → ℝ) (α κ : ℝ) :
    0 < topFactor S w α κ := div_pos (blockWeight_pos _ _ _ _ _ _) (Real.exp_pos _)

theorem bare_boltzmann (S : Finset (Link4D N)) (x : Point (dim S)) (r κ : ℝ) :
    wilsonBoltzmann4D chi κ (sample S 0 (r, 0, x)) =
      Real.exp (κ * (2 * Fintype.card (Plaquette4D N) - bare S x r)) := by
  rw [sample_curve, bare_eq, sub_sub_cancel, wilsonBoltzmann4D, wilsonAction4D,
    wilsonAction4D, one_mul]

theorem Fits.kernel (h : Fits M S R (stepSize κ)) (w : Link4D M → ℝ)
    (ha : 0 < α) (hk : 0 < κ) (t : ℝ) {x : Point (dim S)}
    (hx : x ∈ boxSet (dim S) (-R) R) :
    let r := stepSize κ
    let U := sample S 0 (r, 0, x)
    stapledBlockKer SU2Group chi (α * κ) U (target w t) * density S r x =
      topFactor S w α κ * Real.exp (-(κ * angularAction S 0 w α (r, t, x) +
        correction S w α (r, x))) := by
  intro r U
  have he := h.arbitrary w ha hk (target w t) hx
  dsimp only at he
  rw [angularCost_eq] at he
  have hne : wilsonBoltzmann4D chi κ U ≠ 0 := (Real.exp_pos _).ne'
  apply mul_right_cancel₀ hne
  rw [mul_right_comm, he, topFactor]
  unfold U
  rw [bare_boltzmann, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_assoc (blockWeight S 0 w α κ (0, 0, 0)), ← Real.exp_add, mul_div_assoc,
    ← Real.exp_sub]
  congr 2
  unfold r
  ring

end Retained

/-! ## The actual two successive integrations

The first result is a function of the entire middle configuration V.
Multiply it by the next normalized kernel and integrate it with the
middle Haar density. The Wilson Boltzmann factor occurs once, on the
finest field. Constants from the coordinate changes independent of the
background cancel in the ratio.
-/

section Successive

variable {N M P : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)]
    (S : Finset (Link4D N)) (T : Finset (Link4D M))
    (w : Link4D P → ℝ) (α β R κ : ℝ)

def firstIntegrand (V : Link4D M → SU2Group) (x : Point (dim S)) :=
  let r := stepSize κ
  let U := sample S 0 (r, 0, x)
  stapledBlockKer SU2Group chi (α * κ) U V * wilsonBoltzmann4D chi κ U * density S r x

def firstWeight (V : Link4D M → SU2Group) :=
  ∫ x in boxSet (dim S) (-R) R, firstIntegrand S α κ V x

theorem firstWeight_target (b : Link4D M → ℝ) (t : ℝ) :
    firstWeight S α R κ (target b t) = chartWeight S b α R κ t := by
  simp only [firstWeight, firstIntegrand, chartWeight, blockWeight,
    frozen_sample S (stepSize κ) t]

def lastKernel (t : ℝ) (y : Point (dim T)) :=
  let r := stepSize κ
  stapledBlockKer SU2Group chi (β * κ) (sample T 0 (r, 0, y)) (target w t) * density T r y

def secondWeight (t : ℝ) :=
  ∫ y in boxSet (dim T) (-R) R,
    firstWeight S α R κ (sample T 0 (stepSize κ, 0, y)) * lastKernel T w β κ t y

def secondAction (t : ℝ) :=
  -Real.log (secondWeight S T w α β R κ t / secondWeight S T w α β R κ 0)

def pairFactor :=
  blockWeight S 0 (0 : Link4D M → ℝ) α κ (0, 0, 0) * topFactor T w β κ

theorem pairFactor_pos : 0 < pairFactor S T w α β κ :=
  mul_pos (blockWeight_pos _ _ _ _ _ _) (topFactor_pos _ _ _ _)

def pairBiased (p : ℝ × Point (dim T + dim S)) :=
  pairEnergy S T w α β (stepSize κ, p.2) + κ * pairTilt S T w β (stepSize κ, p)

variable {α β R κ}

theorem pairBiased_smooth (ha : 0 < α) (hb : 0 < β) (κ : ℝ) :
    ContDiff ℝ ∞ (pairBiased S T w α β κ) :=
  ((pairEnergy_scales S T w ha hb).smooth.comp (contDiff_const.prodMk contDiff_snd)).add
    (contDiff_const.mul ((pairTilt_smooth S T w β).comp (contDiff_const.prodMk contDiff_id)))

theorem split_append {m n : ℕ} (y : Point m) (x : Point n) :
    middle m n (Fin.append y x) = y ∧ fine m n (Fin.append y x) = x :=
  ⟨funext (Fin.append_left y x), funext (Fin.append_right y x)⟩

theorem pairBiased_split (ha : 0 < α) (hb : 0 < β) (hk : 0 < κ) (t : ℝ)
    (y : Point (dim T)) (x : Point (dim S)) :
    let r := stepSize κ
    let U := sample S 0 (r, 0, x)
    let V := sample T 0 (r, 0, y)
    pairBiased S T w α β κ (t, Fin.append y x) =
      κ * (bare S x r + angularCost α U V) + correction S (0 : Link4D M → ℝ) α (r, x) +
      (κ * angularAction T 0 w β (r, t, y) + correction T w β (r, y)) := by
  dsimp only [pairBiased, pairEnergy]
  rw [reduced_value (pairLeading_smooth S T w α β) _
    (pairLeading_zero S T w α β _) (pairLeading_min S T w ha hb _) hk]
  simp only [pairLeading, pairTilt, (split_append y x).1, (split_append y x).2,
    incoming, angularCost, bare, angularTilt]
  ring

theorem pair_integrand (h₁ : Fits M S R (stepSize κ)) (h₂ : Fits P T R (stepSize κ))
    (ha : 0 < α) (hb : 0 < β) (hk : 0 < κ) (t : ℝ)
    {y : Point (dim T)} (hy : y ∈ boxSet (dim T) (-R) R)
    {x : Point (dim S)} (hx : x ∈ boxSet (dim S) (-R) R) :
    firstIntegrand S α κ (sample T 0 (stepSize κ, 0, y)) x * lastKernel T w β κ t y =
      pairFactor S T w α β κ * Real.exp (-pairBiased S T w α β κ (t, Fin.append y x)) := by
  have h := h₁.arbitrary (0 : Link4D M → ℝ) ha hk (sample T 0 (stepSize κ, 0, y)) hx
  have g := h₂.kernel w hb hk t hy
  dsimp only [firstIntegrand, lastKernel, pairFactor]
  rw [h, g, pairBiased_split S T w ha hb hk t y x]
  conv_rhs => rhs; rw [neg_add, Real.exp_add]
  rw [mul_mul_mul_comm]

theorem secondWeight_eq (h₁ : Fits M S R (stepSize κ)) (h₂ : Fits P T R (stepSize κ))
    (ha : 0 < α) (hb : 0 < β) (hk : 0 < κ) (hr : 0 < R) (t : ℝ) :
    secondWeight S T w α β R κ t = pairFactor S T w α β κ *
      boxIntegral R (fun p ↦ Real.exp (-pairBiased S T w α β κ p)) t := by
  have hc := (smooth_slice (pairBiased_smooth S T w ha hb κ).neg.exp t).continuous
  rw [secondWeight, boxIntegral, boxIterIntegral_eq_setIntegral (neg_le_self hr.le) _ hc,
    split_integral (m := dim T) (n := dim S) hc, ← integral_const_mul]
  refine setIntegral_congr_fun (isCompact_boxSet _ _ _).measurableSet fun y hy ↦ ?_
  rw [firstWeight, ← integral_mul_const, ← integral_const_mul]
  exact setIntegral_congr_fun (isCompact_boxSet _ _ _).measurableSet
    fun _ hx ↦ pair_integrand S T w h₁ h₂ ha hb hk t hy hx

end Successive

section Transfer

variable {D : ℕ} {E : Family D} {A : Profile D → ℝ} {R κ δ b : ℝ}

theorem ratio_curvature {B : Family D} {W : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : 0 < R) (he : ContDiff ℝ ∞ E) (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hk : 0 < κ) (hw : ∀ t, W t = c * boxIntegral R (fun p ↦ Real.exp (-B p)) t)
    (h : ∀ t x, B (t, x) = E (stepSize κ, x) + κ * A (stepSize κ, t, x))
    (hz : ∀ x, A (stepSize κ, 0, x) = 0) (h₀ : ∀ x, tiltJet A 1 (0, x) = 0) :
    iteratedDeriv 2 (fun t ↦ -Real.log (W t / W 0)) 0 =
      κ * stiffness R E A (stepSize κ) := by
  have hp (t : ℝ) : 0 < boxIntegral R (fun p ↦ Real.exp (-B p)) t :=
    boxPartition_pos (by linarith : -R < R) (smooth_slice hb t).continuous
  have heq : (fun t ↦ -Real.log (W t / W 0)) =
      fun t ↦ -logIntegral R B 0 + logIntegral R B t := by
    funext t
    rw [hw, hw, mul_div_mul_left _ _ hc.ne', Real.log_div (hp t).ne' (hp 0).ne',
      logIntegral, logIntegral]
    ring
  rw [heq, iteratedDeriv_const_add (by decide : 0 < 2)]
  exact exact_stiffness hr he ha hb h hz h₀ (by rw [size_sq hk, mul_inv_cancel₀ hk.ne'])

/-- Expansion with the actual curvature on the left, on both ranges of radii. -/
def Expands (E : Family D) (A : Profile D → ℝ) (b : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      |loopContraction R E A k - whole E A k| ≤ C * Real.exp (-b * R ^ 2)) ∧
  ∃ δ > 0, (∃ M : ℝ, 0 ≤ M ∧ ∀ R κ : ℝ, 0 < κ → Inside δ R (stepSize κ) →
      |iteratedDeriv 2 (Φ R κ) 0 - κ * loopContraction R E A 0 -
        loopContraction R E A 2 - loopContraction R E A 4 / κ| ≤ M / κ ^ 2) ∧
    ∀ d : ℝ, 0 < d → d ≤ δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ R κ : ℝ, 1 ≤ κ →
      window d κ ≤ R → R ≤ window δ κ → 1 ≤ R →
        |iteratedDeriv 2 (Φ R κ) 0 - κ * whole E A 0 -
          whole E A 2 - whole E A 4 / κ| ≤ M / κ ^ 2

theorem Inside.mono {ρ r : ℝ} (h : Inside δ R r) (hd : δ ≤ ρ) :
    Inside ρ R r := ⟨h.1, h.2.trans hd⟩

theorem Regular.transfer (h : Regular E A δ b) {Φ : ℝ → ℝ → ℝ → ℝ}
    {ρ : ℝ} (hp : 0 < ρ)
    (hw : ∀ R κ, 0 < κ → Inside ρ R (stepSize κ) →
      iteratedDeriv 2 (Φ R κ) 0 = κ * stiffness R E A (stepSize κ)) :
    Expands E A b Φ := by
  refine ⟨h.coefficient, min δ ρ, lt_min h.damped.1 hp, ?_, ?_⟩
  · obtain ⟨M, hm, hf⟩ := h.uniform
    refine ⟨M, hm, fun R κ hk hi ↦ ?_⟩
    rw [hw R κ hk (hi.mono (min_le_right _ _))]
    exact hf R κ hk (hi.mono (min_le_left _ _))
  · intro d hd _
    obtain ⟨M, hm, hf⟩ := h.expansion hd
    refine ⟨M, hm, fun R κ hk hl hu hr ↦ ?_⟩
    have hk' := zero_lt_one.trans_le hk
    have hi : Inside (min δ ρ) R (stepSize κ) := by
      refine ⟨hr, (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_⟩
      have hs := Real.sqrt_pos.mpr hk'
      rw [window, stepSize, abs_of_pos (inv_pos.mpr hs), mul_left_comm,
        inv_mul_cancel₀ hs.ne', mul_one]
    rw [hw R κ hk' (hi.mono (min_le_right _ _))]
    exact hf R κ hk (hi.mono (min_le_left _ _)) hl

end Transfer

section ChartBounds

variable {N M P : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)]
    {α β : ℝ}

theorem Fits.curvature {S : Finset (Link4D N)} {R κ : ℝ} (h : Fits M S R (stepSize κ))
    (w : Link4D M → ℝ) (ha : 0 < α) (hk : 0 < κ) (hr : 0 < R) :
    iteratedDeriv 2 (chartAction S w α R κ) 0 =
      κ * stiffness R (vacuum S w α) (angularTilt S w α) (stepSize κ) :=
  ratio_curvature (blockWeight_pos S 0 w α κ (0, 0, 0)) hr (sharpVacuum_smooth S w ha)
    (angularTilt_smooth S w α) (biased_smooth S w ha κ (stepSize κ)) hk
    (h.weight w ha hk hr) (fun _ _ ↦ rfl) (angularTilt_zero S w α _) (flat_current S w ha.le)

theorem Fits.pair_curvature {S : Finset (Link4D N)} {T : Finset (Link4D M)}
    {R κ : ℝ} (hu : Fits M S R (stepSize κ)) (hv : Fits P T R (stepSize κ))
    (w : Link4D P → ℝ) (ha : 0 < α) (hb : 0 < β) (hk : 0 < κ) (hr : 0 < R) :
    iteratedDeriv 2 (secondAction S T w α β R κ) 0 =
      κ * stiffness R (pairEnergy S T w α β) (pairTilt S T w β) (stepSize κ) :=
  ratio_curvature (pairFactor_pos S T w α β κ) hr (pairEnergy_scales S T w ha hb).smooth
    (pairTilt_smooth S T w β) (pairBiased_smooth S T w ha hb κ) hk
    (secondWeight_eq S T w hu hv ha hb hk hr) (fun _ _ ↦ rfl) (pairTilt_zero S T w β _)
    (pairTilt_centred S T w hb)

theorem one_block_expansion (w : Link4D M → ℝ)
    (h : ∀ i, N i = 2 * M i) (ha : 0 < α) :
    Expands (vacuum (tree M N) w α) (angularTilt (tree M N) w α)
      (oneMargin α) (chartAction (tree M N) w α) := by
  let S := tree M N
  obtain ⟨δ, hd⟩ := one_regular w h ha
  obtain ⟨ρ, hp, hg⟩ := fits_domain M S
  refine hd.transfer hp fun R κ hk hi ↦ ?_
  exact (hg R _ hi).curvature w ha hk hi.pos

theorem second_block_expansion (w : Link4D P → ℝ)
    (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (ha : 0 < α) (hb : 0 < β) :
    Expands (pairEnergy (tree M N) (tree P M) w α β) (pairTilt (tree M N) (tree P M) w β)
      (pairMargin α β) (secondAction (tree M N) (tree P M) w α β) := by
  let S := tree M N
  let T := tree P M
  obtain ⟨δ, hd⟩ := pair_regular w h₁ h₂ ha hb
  obtain ⟨ρ, hp, hg⟩ := fits_domain M S
  obtain ⟨σ, hq, hf⟩ := fits_domain P T
  refine hd.transfer (lt_min hp hq) fun R κ hk hi ↦ ?_
  have hu := hg R _ (hi.mono (min_le_left _ _))
  have hv := hf R _ (hi.mono (min_le_right _ _))
  exact hu.pair_curvature hv w ha hb hk hi.pos

end ChartBounds

/-! ## Passing curvature through the two axial gauges

A lower bound on the outgoing curvature is needed to normalize the
limit of the leading coefficient. The field at the top need not
vanish on a tree. Apply its axial gauge, lift this gauge to the
finer lattice, and restore the fine tree. The second gauge is the
identity at all coarse vertices. Both curls and the mismatch seen by
the normalized kernel are preserved. -/

section Gauge

variable {N M P : Fin 4 → ℕ} {E : Type*} [AddCommGroup E]

def encode (X : Link4D N → E) (e : Link4D N) := Multiplicative.ofAdd (X e)

def gauge (g : Site4D N → Multiplicative E) (X : Link4D N → E) (e : Link4D N) :=
  (gaugeTransform4D g (encode X) e).toAdd

theorem gauge_apply (g : Site4D N → Multiplicative E) (X : Link4D N → E) (e : Link4D N) :
    gauge g X e = (g e.1).toAdd + X e - (g (shiftSite4D e.1 e.2)).toAdd := by
  rw [sub_eq_add_neg]
  rfl

theorem gauge_curl (g : Site4D N → Multiplicative E) (X : Link4D N → E) :
    linPlaqCurl (gauge g X) = linPlaqCurl X := by
  funext p
  simp only [linPlaqCurl, gauge_apply]
  rw [shiftSite4D_comm p.1 (ne_of_lt p.2.2)]
  abel

variable [∀ i, NeZero (M i)] (h : ∀ i, N i = 2 * M i)

include h in
theorem gauge_path (g : Site4D N → Multiplicative E) (X : Link4D N → E)
    (l : Link4D M) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath (gauge g X) l η σ =
      (coarseGaugeOf g l.1).toAdd + linStapledPath X l η σ -
        (coarseGaugeOf g (shiftSite4D l.1 l.2)).toAdd := by
  have e := congrArg Multiplicative.toAdd
    (stapledPathHolonomy_gaugeTransform h g (encode X) l η σ)
  rw [path_additive] at e
  rw [← show (stapledPathHolonomy (encode X) l η σ).toAdd = linStapledPath X l η σ from
    path_additive _ _ _ _, sub_eq_add_neg]
  exact e

include h in
theorem fix_tree (X : Link4D N → E) :
    ∃ W : NonTreeLink4D M N → E,
      extendTreeZero W = gauge (intraBlockTreeGauge h (encode X)) X := by
  let g := intraBlockTreeGauge h (encode X)
  refine ⟨fun i ↦ gauge g X i.1, ?_⟩
  funext e
  by_cases he : e ∉ treeLinkFinset (Nc := M) (Nf := N)
  · exact extendTreeZero_nonTree _ ⟨e, he⟩
  rw [extendTreeZero_mem_tree _ (not_not.mp he)]
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (not_not.mp he)
  rw [gauge, intraBlockTreeGauge_fixes_tree]
  rfl

end Gauge

section Average

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (M i)] {E : Type*}
    [AddCommGroup E] [Module ℝ E]

theorem gauge_average (h : ∀ i, N i = 2 * M i) (g : Site4D N → Multiplicative E)
    (X : Link4D N → E) :
    (linStapledAvg (gauge g X) : Link4D M → E) =
      gauge (coarseGaugeOf g) (linStapledAvg X) := by
  funext l
  let a := ((coarseGaugeOf g : Site4D M → Multiplicative E) l.1).toAdd -
    ((coarseGaugeOf g : Site4D M → Multiplicative E) (shiftSite4D l.1 l.2)).toAdd
  have he (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
      linStapledPath (gauge g X) l η σ = linStapledPath X l η σ + a := by
    rw [gauge_path h]
    unfold a
    abel
  have hc : (1 / 192 : ℝ) •
      (∑ _η ∈ faceOffsets4D l.2, ∑ _σ : Equiv.Perm (Fin 4), a) = a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_faceOffsets4D, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num [Nat.factorial]
  rw [gauge_apply]
  simp only [linStapledAvg, he, Finset.sum_add_distrib, smul_add, hc]
  unfold a
  abel

theorem gauge_mismatch (h : ∀ i, N i = 2 * M i) (g : Site4D N → Multiplicative E)
    (X : Link4D N → E) (Y : Link4D M → E) :
    linStapledAvg (gauge g X) - gauge (coarseGaugeOf g) Y = linStapledAvg X - Y := by
  rw [gauge_average h]
  funext l
  simp only [Pi.sub_apply, gauge_apply]
  abel

end Average

section Curl

variable {N M P : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
    [∀ i, NeZero (P i)] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem curl_axial (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (X : NonTreeLink4D M N → E) (Y : NonTreeLink4D P M → E) :
    total (linPlaqCurl (extendTreeZero Y)) ≤
      18444 * total (linPlaqCurl (extendTreeZero X)) +
        72 * total (linStapledAvg (extendTreeZero X) - extendTreeZero Y) := by
  let W := canonicalEuclLift h₁ (extendTreeZero Y)
  have he : linStapledAvg (extendTreeZero (X - W)) =
      linStapledAvg (extendTreeZero X) - extendTreeZero Y :=
    funext (subtract_lift h₁ X (extendTreeZero Y))
  have hh := (twoLevel_linear_plaq_stapled_coercive h₂ h₁ (X - W) Y).1
  change total (linPlaqCurl (extendTreeZero Y)) ≤
    18444 * total (linPlaqCurl (extendTreeZero (X - W + W))) +
      72 * total (fun l : Link4D M ↦ linStapledAvg (extendTreeZero (X - W)) l) at hh
  rw [sub_add_cancel, he] at hh
  exact hh

theorem retained_curl (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (X : Link4D N → E) (Y : Link4D M → E) :
    total (linPlaqCurl Y) ≤
      18444 * total (linPlaqCurl X) + 72 * total (linStapledAvg X - Y) := by
  let g := intraBlockTreeGauge h₂ (encode Y)
  let u : Site4D N → Multiplicative E := fineLiftGauge g
  let Z := gauge u X
  let v := intraBlockTreeGauge h₁ (encode Z)
  obtain ⟨Y', hy⟩ := fix_tree h₂ Y
  obtain ⟨X', hx⟩ := fix_tree h₁ Z
  have hm : linStapledAvg (extendTreeZero X') - extendTreeZero Y' = linStapledAvg X - Y := by
    have h := gauge_mismatch h₁ v Z (gauge g Y)
    rw [show coarseGaugeOf (Nc := M) v = 1 from coarseGaugeOf_intraBlockTreeGauge h₁ _] at h
    have hid : gauge 1 (gauge g Y) = gauge g Y := by
      funext l; rw [gauge, gaugeTransform4D_one]; rfl
    rw [hid] at h
    rw [hx, hy]
    apply h.trans
    have hu := gauge_mismatch h₁ u X Y
    rw [show coarseGaugeOf (Nc := M) u = g from coarseGaugeOf_fineLiftGauge h₁ g] at hu
    exact hu
  have hh := curl_axial h₁ h₂ X' Y'
  rw [hm, hy, hx, gauge_curl, gauge_curl] at hh
  unfold Z at hh
  rw [gauge_curl] at hh
  exact hh

end Curl

/-! ## The external cosine mode -/

open Aperanton.OneLoopCurvatureMatchingOfTheCentredWilsonStep4D
  (algebra linkAngle field_flux slope_sq_sites slope active normalization dispersion_pos)
open Aperanton.MonopoleFreeOpenCylinder4D (su2DiagRot)

theorem neutral_motion (a t : ℝ) : motion (tangent 0 a) t = su2DiagRot (t * a) := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp (t • algebra 0 a) = _
  have he : t • algebra 0 a = Matrix.diagonal ![((t * a : ℝ) : ℂ) * Complex.I,
      ((-(t * a) : ℝ) : ℂ) * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [algebra, Matrix.smul_apply, Complex.real_smul] <;> ring
  rw [he, Matrix.exp_diagonal]
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, su2DiagRot, Complex.exp_re, Complex.exp_im]

theorem neutral_smul (a t : ℝ) : t • tangent 0 a = tangent 0 (t * a) := by
  apply Subtype.ext
  change t • algebra 0 a = algebra 0 (t * a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [algebra, Matrix.smul_apply, Complex.real_smul] <;> ring

section Cosine

variable {N : Fin 4 → ℕ}

def neutral (w : Link4D N → ℝ) (e : Link4D N) := tangent 0 (w e)

theorem target_curve (w : Link4D N → ℝ) (s r : ℝ) :
    target w (r * s) = curve (s • neutral w) r := by
  funext l
  rw [curve, Pi.smul_apply, neutral, neutral_smul, neutral_motion, target, mul_assoc]

theorem neutral_curl (w : Link4D N → ℝ) (p : Plaquette4D N) :
    linPlaqCurl (neutral w) p = tangent 0 (linPlaqCurl w p) := by
  apply Subtype.ext
  simp only [linPlaqCurl, neutral, Submodule.coe_add, Submodule.coe_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangent, algebra] <;> ring

variable [∀ i, NeZero (N i)]

theorem neutral_norm (w : Link4D N → ℝ) :
    total (linPlaqCurl (neutral w)) = 2 * total (linPlaqCurl w) := by
  rw [total, total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [neutral_curl]
  change ‖(tangent 0 (linPlaqCurl w p)).1‖ ^ 2 = _
  rw [← frobNorm_eq_frob, tangent_length]
  simp [lengthSq]

theorem curl_scale (w : Link4D N → ℝ) (s : ℝ) :
    total (linPlaqCurl (s • neutral w)) = 2 * total (linPlaqCurl w) * s ^ 2 := by
  have he (p : Plaquette4D N) :
      linPlaqCurl (s • neutral w) p = s • linPlaqCurl (neutral w) p := by
    simp only [linPlaqCurl, Pi.smul_apply, smul_sub, smul_add]
  rw [← neutral_norm, mul_comm]
  simp only [total, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem wave_curl (hn : 3 ≤ N 0) :
    total (linPlaqCurl (linkAngle N 1)) = normalization N := by
  have h (x : Site4D N) (p : OneLoopCurvatureMatchingOfTheCentredWilsonStep4D.Plane) :
      linPlaqCurl (linkAngle N 1) (x, p) =
        if p = active then 1 * slope (N 0) (x 0).val else 0 :=
    field_flux (by omega) 1 x p
  rw [total, Fintype.sum_prod_type]
  simp only [h, apply_ite norm, norm_zero, one_mul, Real.norm_eq_abs, ite_pow, sq_abs]
  simpa [normalization] using slope_sq_sites (N := N) hn

theorem normalization_positive (hn : 2 ≤ N 0) : 0 < normalization N := by
  have h := dispersion_pos hn
  unfold normalization
  positivity

end Cosine

def transmission (α : ℝ) := min 1 α / 18444

theorem transmission_pos {α : ℝ} (ha : 0 < α) : 0 < transmission α := by
  unfold transmission; positivity

theorem transmit {u v z α : ℝ} (ha : 0 < α) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : z ≤ 18444 * u + 72 * v) : transmission α * z ≤ u + α * v := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) α) hu
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) α) hv
  have h₃ := mul_le_mul_of_nonneg_left hz (lt_min zero_lt_one ha).le
  unfold transmission
  linarith only [h₁, h₂, h₃, mul_nonneg ha.le hv]

theorem transmission_le_one (α : ℝ) : transmission α ≤ 1 := by
  unfold transmission
  linarith only [min_le_left (1 : ℝ) α]

/-! ## A positive normalization after removing the chart cutoff

The Schur complement in the source direction keeps a fixed fraction
of the quadratic lower bound. Apply the strict variance inequality to
the reduced coefficient. This gives a common positive lower bound
before passing to the limit in the radius.
-/

section StrictFloor

variable {D : ℕ} {H J : Point D → ℝ} {C m : ℝ} {f E : Family D}
    {A : Profile D → ℝ}

theorem reduced_lower (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x, H x = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, J x = hess f (0, x) (1, 0))
    (hc : C + m = hess f (1, 0) (1, 0))
    (hm : ∀ s x, m * s ^ 2 ≤ hess f (s, x) (s, x)) (hp : 0 < C) (x : Point D) :
    0 ≤ H x - J x ^ 2 / (2 * C) := by
  let u := ((0 : ℝ), x) - (J x / C) • ((1 : ℝ), (0 : Point D))
  have he : H x - J x ^ 2 / (2 * C) =
      (hess f u u - m * (J x / C) ^ 2) / 2 := by
    rw [hh]
    dsimp only [u]
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      hess_symmetric hf (1, 0) (0, x), ← hj, ← hc]
    field_simp
    ring
  have hu : u = (-(J x / C), x) := by simp [u]
  rw [he, hu]
  have h := hm (-(J x / C)) x
  rw [neg_sq] at h
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

theorem adjusted_midpoint (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x, H x = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, J x = hess f (0, x) (1, 0))
    (hc : C + m = hess f (1, 0) (1, 0))
    (hm : ∀ s x, m * s ^ 2 ≤ hess f (s, x) (s, x))
    (hp : 0 < C) (x y : Point D) :
    let v := fun u ↦ H u - J u ^ 2 / (2 * C)
    v (pointMid x y) ≤ (v x + v y) / 2 := by
  intro v
  have hv : 0 ≤ v (x - y) := reduced_lower hf hh hj hc hm hp _
  have hv₂ : v (pointMid x y) = (v x + v y) / 2 - v (x - y) / 4 := by
    have hxy : ((0 : ℝ), x - y) = ((0 : ℝ), x) - ((0 : ℝ), y) := by
      simp [Prod.mk_sub_mk]
    unfold v
    simp only [hh, hj, hxy, mid_lift, map_sub, map_smul, map_add,
      _root_.sub_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  rw [hv₂]
  exact sub_le_self _ (by positivity)

theorem finite_floor {R : ℝ} (hr : 0 < R) (he : ContDiff ℝ ∞ E)
    (ha : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hh : ∀ x, E (0, x) = hess f (0, x) (0, x) / 2)
    (hj : ∀ x, current A (0, x) = hess f (0, x) (1, 0))
    (hd : ∀ x, tiltJet A 2 (0, x) = C)
    (hc : C = hess f (1, 0) (1, 0))
    (hm : ∀ s x, m * s ^ 2 ≤ hess f (s, x) (s, x)) :
    m ≤ loopContraction R E A 0 := by
  by_contra! h
  obtain ⟨a, hlt, ham⟩ := exists_between h
  have hb : a < C := ham.trans_le (by
    rw [hc]; simpa using hm 1 0)
  have hu (s : ℝ) (x : Point D) : a * s ^ 2 ≤ hess f (s, x) (s, x) :=
    (mul_le_mul_of_nonneg_right ham.le (sq_nonneg _)).trans (hm s x)
  have hs := smooth_slice he 0
  have ht := smooth_slice (current_smooth ha) 0
  have hneg (x : Point D) : ((0 : ℝ), -x) = -((0 : ℝ), x) := by simp
  have hv := StrictVariance.square_lt (sub_pos.mpr hb) hr hs ht
    (fun x ↦ by rw [hh, hh x, hneg, map_neg, map_neg, _root_.neg_apply, neg_neg])
    (fun x ↦ by rw [hj, hj x, hneg, map_neg, _root_.neg_apply])
    (adjusted_midpoint hf hh hj ((sub_add_cancel C a).trans hc) hu (sub_pos.mpr hb))
    (mixed_mid hj)
  have h₁ : mean R E (current A * current A) 0 < C - a := by
    simpa only [mean, Pi.mul_apply, sq] using hv
  have h₂ : mean R E (tiltJet A 2) 0 = C := by
    rw [mean, funext hd]
    exact boxProbExpect_const (by linarith) hs.continuous _
  rw [first_loop hr he ha, stiffness, h₂] at hlt
  linarith only [hlt, h₁, mul_self_nonneg (mean R E (current A) 0)]

theorem Regular.whole_floor {δ b : ℝ} (h : Regular E A δ b)
    (hl : ∀ R : ℝ, 0 < R → m ≤ loopContraction R E A 0) :
    m ≤ whole E A 0 := by
  obtain ⟨K, _, hk⟩ := h.coefficient 0
  have ht : Tendsto (fun R : ℝ ↦ K * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun R : ℝ ↦ -b * R ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr h.damped.2.2.1)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp ht').const_mul K
  apply sub_nonpos.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hr
  exact (sub_le_sub (hl _ (zero_lt_one.trans_le hr)) le_rfl).trans
    ((le_abs_self _).trans (hk R hr))

end StrictFloor

section JointFloor

variable {N M P Q : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)] [∀ i, NeZero (Q i)]
    (S : Finset (Link4D N)) (T : Finset (Link4D M)) (w : Link4D P → ℝ) (α β : ℝ)

theorem penalty_external (s r : ℝ) (y : Point (dim T)) :
    angularAction T 0 w β (r, r * s, y) =
      penalty (generator T y) (s • neutral w) β r := by
  rw [angularAction, penalty, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [wire, radius, frozen_sample T r (r * s) y, sample_curve, target_curve, curve]

theorem one_line (s : ℝ) (y : Point (dim T)) :
    (fun r : ℝ ↦ jointAction T w β (r • (s, y))) =
      fun r ↦ bare T y r + penalty (generator T y) (s • neutral w) β r := by
  funext r
  change jointAction T w β (r * s, r • y) = _
  rw [joint_scale, scaledWilson, Pi.add_apply, penalty_external]
  have h : field T 0 (r * s) y r = field T 0 0 y r := frozen_sample _ _ _ _
  simp only [actionProfile, action, h, bare]

theorem one_hess_floor (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i)
    {β : ℝ} (hb : 0 < β) (s : ℝ) (y : Point (dim T)) :
    transmission β * (2 * total (linPlaqCurl w)) * s ^ 2 ≤
      hess (jointAction T w β) (s, y) (s, y) := by
  let Y := generator T y
  let W := s • neutral w
  have hh := retained_curl h₂ h₃ Y W
  have h := transmit hb (total_nonneg _) (total_nonneg _) hh
  have ht := penalty_second Y W hb.le
  unfold W at h
  rw [curl_scale, ← mul_assoc] at h
  rw [← hess_diagonal (joint_smooth T w β), one_line,
    iteratedDeriv_fun_add (contDiff_infty.mp (bare_smooth T y) 2).contDiffAt
      (contDiff_infty.mp (penalty_smooth Y W β) 2).contDiffAt, bare_second]
  exact h.trans (add_le_add le_rfl ht)

def jointPair (p : ℝ × Point (dim T + dim S)) :=
  pairLeading S T w α β (1, p.2) + pairTilt S T w β (1, p)

theorem jointPair_smooth : ContDiff ℝ ∞ (jointPair S T w α β) :=
  ((pairLeading_smooth S T w α β).comp (contDiff_const.prodMk contDiff_snd)).add
    ((pairTilt_smooth S T w β).comp (contDiff_const.prodMk contDiff_id))

theorem jointPair_scale (r t : ℝ) (z : Point (dim T + dim S)) :
    jointPair S T w α β (t, r • z) =
      pairLeading S T w α β (r, z) + pairTilt S T w β (r, t, z) := by
  have h₁ (x : Point (dim S)) :
      field S 0 0 (r • x) 1 = field S 0 0 x r := scale_sample S r 0 x
  simp only [jointPair, pairLeading, pairTilt, incoming, angularTilt, radius,
    angularAction, actionProfile, action, map_smul, h₁, scale_sample]

theorem jointPair_fine (z : Point (dim T + dim S)) :
    pairEnergy S T w α β (0, z) = hess (jointPair S T w α β) (0, z) (0, z) / 2 := by
  have he : (fun r : ℝ ↦ jointPair S T w α β (r • ((0 : ℝ), z))) =
      fun r ↦ pairLeading S T w α β (r, z) := by
    funext r
    change jointPair S T w α β (r • (0 : ℝ), r • z) = _
    rw [smul_zero, jointPair_scale, pairTilt_zero, add_zero]
  rw [pairEnergy_zero, ← hess_diagonal (jointPair_smooth S T w α β), he]

theorem jointPair_mixed (z : Point (dim T + dim S)) :
    current (pairTilt S T w β) (0, z) = hess (jointPair S T w α β) (0, z) (1, 0) := by
  have hs := jointPair_smooth S T w α β
  have he : (fun r : ℝ ↦ tiltJet (pairTilt S T w β) 1 (r, z)) =
      fun r : ℝ ↦ fderiv ℝ (jointPair S T w α β) (r • ((0 : ℝ), z)) (1, 0) := by
    funext r
    have hx : r • ((0 : ℝ), z) = ((0 : ℝ), r • z) := by simp
    have hd := (rate_deriv hs 0 (r • z)).deriv
    have h : (fun t ↦ pairTilt S T w β (r, t, z)) =
        fun t ↦ -pairLeading S T w α β (r, z) + jointPair S T w α β (t, r • z) := by
      funext t
      rw [jointPair_scale]
      ring
    rw [hx, tiltJet, h, iteratedDeriv_const_add (by decide : 0 < 1), iteratedDeriv_one, hd]
    rfl
  rw [current, slope_zero, ← (rate_deriv (pairTilt_scales S T w β 1).smooth 0 z).deriv,
    he, (hess_line hs (0, z) (1, 0)).deriv]

theorem pair_contact (z : Point (dim T + dim S)) :
    tiltJet (pairTilt S T w β) 2 (0, z) = 2 * β * ∑ l, w l ^ 2 :=
  diamagnetic_flat T w β (middle (dim T) (dim S) z)

theorem jointPair_coarse :
    2 * β * ∑ l, w l ^ 2 = hess (jointPair S T w α β) (1, 0) (1, 0) := by
  have he : (fun r : ℝ ↦ jointPair S T w α β
      (r • ((1 : ℝ), (0 : Point (dim T + dim S))))) =
      fun r ↦ pairTilt S T w β (0, r, 0) := by
    funext r
    have hh := jointPair_scale S T w α β 0 r 0
    rw [zero_smul, pairLeading_zero, zero_add] at hh
    simpa using hh
  rw [← hess_diagonal (jointPair_smooth S T w α β), he]
  exact (pair_contact S T w β 0).symm

theorem pair_line (s : ℝ) (z : Point (dim T + dim S)) :
    let x := fine (dim T) (dim S) z
    let y := middle (dim T) (dim S) z
    let X := generator S x
    let Y := generator T y
    (fun r : ℝ ↦ jointPair S T w α β (r • (s, z))) =
      fun r ↦ bare S x r + penalty X Y α r + penalty Y (s • neutral w) β r := by
  intro x y X Y
  funext r
  change jointPair S T w α β (r * s, r • z) = _
  rw [jointPair_scale, congrFun (pairLeading_curve S T w α β z) r, pairTilt, angularTilt]
  dsimp only [x, y, X, Y]
  rw [penalty_external, penalty_unit]
  ring

theorem pair_hess_floor (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (h₃ : ∀ i, P i = 2 * Q i) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (s : ℝ) (z : Point (dim T + dim S)) :
    transmission α * (transmission β * (2 * total (linPlaqCurl w))) * s ^ 2 ≤
      hess (jointPair S T w α β) (s, z) (s, z) := by
  let x := fine (dim T) (dim S) z
  let y := middle (dim T) (dim S) z
  let X := generator S x
  let Y := generator T y
  let W := s • neutral w
  have h₄ := bare_smooth S x
  have h₅ := penalty_smooth X Y α
  have h₆ := penalty_smooth Y W β
  have h := transmit ha (total_nonneg _) (total_nonneg _) (retained_curl h₁ h₂ X Y)
  have g := transmit hb (total_nonneg _) (total_nonneg _) (retained_curl h₂ h₃ Y W)
  have ht := penalty_second X Y ha.le
  have hu := penalty_second Y W hb.le
  have hf := mul_le_mul_of_nonneg_right (transmission_le_one α)
    (mul_nonneg hb.le (total_nonneg (linStapledAvg Y - W)))
  have hk := mul_le_mul_of_nonneg_left g (transmission_pos ha).le
  have he : total (linPlaqCurl W) = 2 * total (linPlaqCurl w) * s ^ 2 := curl_scale w s
  rw [he] at hk
  rw [← hess_diagonal (jointPair_smooth S T w α β), pair_line,
    iteratedDeriv_fun_add (contDiff_infty.mp (h₄.add h₅) 2).contDiffAt
      (contDiff_infty.mp h₆ 2).contDiffAt,
    iteratedDeriv_fun_add (contDiff_infty.mp h₄ 2).contDiffAt
      (contDiff_infty.mp h₅ 2).contDiffAt, bare_second]
  change _ ≤ total (linPlaqCurl X) + iteratedDeriv 2 (penalty X Y α) 0 +
    iteratedDeriv 2 (penalty Y W β) 0
  linarith only [hk, hf, h, ht, hu]

end JointFloor

section Normalization

variable {N M P Q : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)] [∀ i, NeZero (Q i)]
    (w : Link4D P → ℝ) {α β : ℝ}

theorem one_window_floor (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i)
    (hb : 0 < β) (R : ℝ) (hr : 0 < R) :
    transmission β * (2 * total (linPlaqCurl w)) ≤
      loopContraction R (vacuum (tree P M) w β) (angularTilt (tree P M) w β) 0 := by
  obtain ⟨_, h⟩ := one_regular w h₂ hb
  let T := tree P M
  exact finite_floor hr h.energy.smooth h.tilt (joint_smooth T w β) (joint_fine T w β)
    (joint_mixed T w β) (diamagnetic_flat T w β) (joint_coarse T w β)
    (one_hess_floor T w h₂ h₃ hb)

theorem one_coefficient_floor (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i)
    (hb : 0 < β) :
    transmission β * (2 * total (linPlaqCurl w)) ≤
      whole (vacuum (tree P M) w β) (angularTilt (tree P M) w β) 0 := by
  obtain ⟨_, h⟩ := one_regular w h₂ hb
  exact h.whole_floor (one_window_floor w h₂ h₃ hb)

theorem pair_window_floor (h₁ : ∀ i, N i = 2 * M i)
    (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i) (ha : 0 < α) (hb : 0 < β)
    (R : ℝ) (hr : 0 < R) :
    transmission α * (transmission β * (2 * total (linPlaqCurl w))) ≤
      loopContraction R (pairEnergy (tree M N) (tree P M) w α β)
        (pairTilt (tree M N) (tree P M) w β) 0 := by
  obtain ⟨_, h⟩ := pair_regular w h₁ h₂ ha hb
  let S := tree M N
  let T := tree P M
  exact finite_floor hr h.energy.smooth h.tilt (jointPair_smooth S T w α β)
    (jointPair_fine S T w α β) (jointPair_mixed S T w α β) (pair_contact S T w β)
    (jointPair_coarse S T w α β) (pair_hess_floor S T w h₁ h₂ h₃ ha hb)

theorem pair_coefficient_floor (h₁ : ∀ i, N i = 2 * M i)
    (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i) (ha : 0 < α) (hb : 0 < β) :
    transmission α * (transmission β * (2 * total (linPlaqCurl w))) ≤
      whole (pairEnergy (tree M N) (tree P M) w α β) (pairTilt (tree M N) (tree P M) w β) 0 := by
  obtain ⟨_, h⟩ := pair_regular w h₁ h₂ ha hb
  exact h.whole_floor (pair_window_floor w h₁ h₂ h₃ ha hb)

theorem wave_floors (h₁ : ∀ i, N i = 2 * M i)
    (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i) (hp : 3 ≤ P 0)
    (ha : 0 < α) (hb : 0 < β) :
    let v := linkAngle P 1
    let T := tree P M
    let S := tree M N
    0 < normalization P ∧
    transmission β ≤ whole (vacuum T v β) (angularTilt T v β) 0 / (2 * normalization P) ∧
    transmission α * transmission β ≤
      whole (pairEnergy S T v α β) (pairTilt S T v β) 0 / (2 * normalization P) := by
  intro v T S
  have hm := normalization_positive (N := P) (by omega)
  have hu := one_coefficient_floor (linkAngle P 1) h₂ h₃ hb
  have hv := pair_coefficient_floor (linkAngle P 1) h₁ h₂ h₃ ha hb
  rw [wave_curl hp] at hu hv
  rw [← mul_assoc] at hv
  refine ⟨hm, (le_div_iff₀ (by positivity)).mpr hu, (le_div_iff₀ (by positivity)).mpr hv⟩

end Normalization

/-! ## Comparing the couplings on a common growing cube

Choose the rescaled radius using the reference coupling y. Throughout
the search for the matched coupling z, in [y/2,2y], both physical chart
radii then lie in a fixed compact subinterval of the region of validity.
This also keeps the integration domain fixed when differentiating in z.
-/

section ComparisonBounds

variable {D : ℕ} {E : Family D} {A : Profile D → ℝ} {Φ : ℝ → ℝ → ℝ → ℝ}
    {b δ : ℝ}

def readChart (E : Family D) (A : Profile D → ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) (R y : ℝ) :=
  iteratedDeriv 2 (Φ R y) 0 / whole E A 0

def unitCoefficient (E : Family D) (A : Profile D → ℝ) (j : ℕ) :=
  whole E A (2 * j) / whole E A 0

def UniformReading (F : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ δ > 0, ∀ d : ℝ, 0 < d → d ≤ δ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ y in atTop, ∀ z ∈ Set.Icc (y / 2) (2 * y),
      |F (window d y) z - z - a - b / z| ≤ M / z ^ 2

theorem nested_windows {d y z : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hz : z ∈ Set.Icc (y / 2) (2 * y)) :
    window (d / 2) z ≤ window d y ∧ window d y ≤ window (2 * d) z := by
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  have hu : Real.sqrt z ≤ 2 * Real.sqrt y :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt hy.le]; linarith only [hy, hz.2]⟩)
  have hl : Real.sqrt y ≤ 2 * Real.sqrt z :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt hz'.le]; linarith only [hz', hz.1]⟩)
  unfold window
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu hd.le]
  · linarith only [mul_le_mul_of_nonneg_left hl hd.le]

theorem Expands.reads (he : Expands E A b Φ) (hp : 0 < whole E A 0) :
    UniformReading (readChart E A Φ) (unitCoefficient E A 1) (unitCoefficient E A 2) := by
  obtain ⟨_, δ, hδ, _, h⟩ := he
  refine ⟨δ / 2, by positivity, fun d hd hle ↦ ?_⟩
  obtain ⟨M, hm, hh⟩ := h (d / 2) (by positivity) (by linarith)
  refine ⟨M / whole E A 0, div_nonneg hm hp.le, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (d⁻¹ ^ 2)]
    with y hy hy'
  intro z hz
  have hz' : 1 ≤ z := by linarith only [hy, hz.1]
  obtain ⟨hl, hu⟩ := nested_windows hd (by linarith : 0 < y) hz
  have hr := (window_inside hd le_rfl hy').1
  have hu' : window d y ≤ window δ z := hu.trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 * d ≤ δ) (Real.sqrt_nonneg _))
  have hi := div_le_div_of_nonneg_right (hh _ _ hz' hl hu' hr) hp.le
  rw [← abs_of_pos hp, ← abs_div, abs_of_pos hp] at hi
  unfold readChart unitCoefficient
  convert hi using 1
  · congr 1
    rw [sub_div, sub_div, sub_div, mul_div_cancel_right₀ _ hp.ne', div_right_comm]
  · rw [div_right_comm]

theorem Regular.derivative_lower (h : Regular E A δ b) {m : ℝ} (hm : 0 < m)
    (hl : ∀ R : ℝ, 0 < R → m ≤ loopContraction R E A 0) :
    ∀ᶠ z in atTop, ∀ R, Inside δ R (stepSize z) →
      0 < deriv (fun y ↦ y * stiffness R E A (stepSize y)) z := by
  obtain ⟨C, hc, hh, _⟩ := controlled_stiffness h.damped h.energy
    h.current_scale h.contact_scale 1
  have ht : Tendsto (fun y ↦ 2 * C * stepSize y) atTop (𝓝 0) := by
    simpa using stepSize_limit.const_mul (2 * C)
  filter_upwards [ht.eventually (gt_mem_nhds hm), eventually_gt_atTop (0 : ℝ)]
    with z hz hz'
  intro R hi
  let f := stiffness R E A
  have hf : ContDiff ℝ ∞ f := stiffness_smooth hi.pos h.energy.smooth h.tilt
  have hf' := hf.differentiable (by simp)
  have hr : 0 < stepSize z := by unfold stepSize; positivity
  have h₀ : m ≤ f 0 := by
    unfold f
    rw [← first_loop hi.pos h.energy.smooth h.tilt]
    exact hl R hi.pos
  have h₁ (t : ℝ) (hₜ : t ∈ Set.Icc 0 (stepSize z)) : ‖deriv f t‖ ≤ C := by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    exact hh R t ⟨hi.1, by
      rw [abs_of_nonneg hₜ.1]
      exact (mul_le_mul_of_nonneg_right (hₜ.2.trans (le_abs_self _)) hi.pos.le).trans hi.2⟩
  have h₂ := (convex_Icc 0 (stepSize z)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hf' t) h₁ (Set.left_mem_Icc.mpr hr.le) (Set.right_mem_Icc.mpr hr.le)
  have h₃ := h₁ (stepSize z) (Set.right_mem_Icc.mpr hr.le)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_pos hr] at h₂
  rw [Real.norm_eq_abs] at h₃
  have hd : HasDerivAt (fun y ↦ y * f (stepSize y))
      (f (stepSize z) - stepSize z / 2 * deriv f (stepSize z)) z := by
    have he := (hasDerivAt_id' z).mul (((hf' _).hasDerivAt).comp z (stepSize_deriv hz'))
    refine he.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp
    ring
  rw [hd.deriv]
  linarith only [h₀, (abs_le.mp h₂).1, hz, mul_nonneg hc hr.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 hr.le]

def IncreasingReading (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ d : ℝ, 0 < d → d ≤ δ → ∀ᶠ y in atTop,
    StrictMonoOn (F (window d y)) (Set.Icc (y / 2) (2 * y)) ∧
    ContinuousOn (F (window d y)) (Set.Icc (y / 2) (2 * y))

theorem Regular.increasing (h : Regular E A δ b) {m : ℝ} (hm : 0 < m)
    (hl : ∀ R : ℝ, 0 < R → m ≤ loopContraction R E A 0)
    {ρ : ℝ} (hp : 0 < ρ)
    (hw : ∀ R κ, 0 < κ → Inside ρ R (stepSize κ) →
      iteratedDeriv 2 (Φ R κ) 0 = κ * stiffness R E A (stepSize κ)) :
    IncreasingReading (readChart E A Φ) := by
  have hu := hm.trans_le (h.whole_floor hl)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (h.derivative_lower hm hl)
  refine ⟨min δ ρ / 2, div_pos (lt_min h.damped.1 hp) (by norm_num), fun d hd hle ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (d⁻¹ ^ 2), eventually_ge_atTop (2 * L),
    eventually_gt_atTop (0 : ℝ)] with y h₁ h₂ h₃
  let R := window d y
  let I := Set.Icc (y / 2) (2 * y)
  have hr : 1 ≤ R := (window_inside hd le_rfl h₁).1
  have hz (z : ℝ) (hzi : z ∈ I) : 0 < z := (half_pos h₃).trans_le hzi.1
  have hi (z : ℝ) (hzi : z ∈ I) : Inside (min δ ρ) R (stepSize z) := by
    have hw' : R ≤ window (min δ ρ) z :=
      (nested_windows hd h₃ hzi).2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [hle] : 2 * d ≤ min δ ρ) (Real.sqrt_nonneg _))
    refine ⟨hr, (mul_le_mul_of_nonneg_left hw' (abs_nonneg _)).trans ?_⟩
    have hs := Real.sqrt_pos.mpr (hz z hzi)
    rw [window, stepSize, abs_of_pos (inv_pos.mpr hs), mul_left_comm,
      inv_mul_cancel₀ hs.ne', mul_one]
  let g (z : ℝ) := z * stiffness R E A (stepSize z)
  have hs := (stiffness_smooth (zero_lt_one.trans_le hr) h.energy.smooth h.tilt).continuous
  have hc : ContinuousOn g I := fun z hzi ↦
    (continuousAt_id.mul (hs.continuousAt.comp
      (stepSize_deriv (hz z hzi)).continuousAt)).continuousWithinAt
  have hg : StrictMonoOn g I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro z hzi
    have hz' := interior_subset hzi
    exact hL z (by linarith only [h₂, hz'.1]) R ((hi z hz').mono (min_le_left _ _))
  have he (z : ℝ) (hzi : z ∈ I) : readChart E A Φ R z = g z / whole E A 0 := by
    rw [readChart, hw R z (hz z hzi) ((hi z hzi).mono (min_le_right _ _))]
  refine ⟨?_, (hc.div_const _).congr he⟩
  intro z hz' u hu' hzu
  rw [he z hz', he u hu']
  exact div_lt_div_of_pos_right (hg hz' hu' hzu) hu

end ComparisonBounds

section Matching

/-- Existence, uniqueness and the two-loop error for the coupling change. -/
def Matches (F G : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ δ > 0, ∀ d : ℝ, 0 < d → d ≤ δ → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y in atTop,
    (∃! z, z ∈ Set.Icc (y / 2) (2 * y) ∧ G (window d y) z = F (window d y) y) ∧
      ∀ z ∈ Set.Icc (y / 2) (2 * y), G (window d y) z = F (window d y) y →
        |z - y - a - b / y| ≤ D / y ^ 2

theorem UniformReading.matching {F G : ℝ → ℝ → ℝ} {a b c e : ℝ}
    (hf : UniformReading F a b) (hg : UniformReading G c e) (hs : IncreasingReading G) :
    Matches F G (a - c) (b - e) := by
  obtain ⟨δ₁, h₁, f⟩ := hf
  obtain ⟨δ₂, h₂, g⟩ := hg
  obtain ⟨δ₃, h₃, h⟩ := hs
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min h₁ (lt_min h₂ h₃), fun d hd hle ↦ ?_⟩
  obtain ⟨hd₁, hd'⟩ := le_min_iff.mp hle
  obtain ⟨hd₂, hd₃⟩ := le_min_iff.mp hd'
  obtain ⟨M, hm, hm'⟩ := f d hd hd₁
  obtain ⟨N, hn, hn'⟩ := g d hd hd₂
  let A := M + |a| + |b|
  let B := N + |c| + |e|
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨M + 4 * N + 2 * |e| * (A + B), by positivity, ?_⟩
  filter_upwards [hm', hn', h d hd hd₃, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (2 * (A + B))] with y hy hg' hs' hy₁ hy₂
  let R := window d y
  have hyy : y ∈ Set.Icc (y / 2) (2 * y) := ⟨by linarith, by linarith⟩
  have hupp := hyy.1.trans hyy.2
  have hlow := Set.left_mem_Icc.mpr hupp
  have hhigh := Set.right_mem_Icc.mpr hupp
  have h₀ : |F R y - y| ≤ A := controlled_offset (by linarith : 1 ≤ y) hm (hy y hyy)
  have h₄ (z : ℝ) (hz : z ∈ Set.Icc (y / 2) (2 * y)) : |G R z - z| ≤ B :=
    controlled_offset (by linarith only [hy₁, hz.1]) hn (hg' z hz)
  have ht : F R y ∈ Set.Icc (G R (y / 2)) (G R (2 * y)) := by
    constructor
    · linarith only [(abs_le.mp h₀).1, (abs_le.mp (h₄ _ hlow)).2, hy₂]
    · linarith only [(abs_le.mp h₀).2, (abs_le.mp (h₄ _ hhigh)).1, hy₂, hy₁]
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hupp hs'.2 ht
  refine ⟨⟨z, ⟨hz, hz'⟩, fun u hu ↦ hs'.1.injOn hu.1 hz (hu.2.trans hz'.symm)⟩, ?_⟩
  intro u hu he
  have hδ : |u - y| ≤ A + B := by
    rw [← sub_sub_sub_cancel_left y u (F R y)]
    exact (abs_sub _ _).trans (add_le_add h₀ (by rw [← he]; exact h₄ u hu))
  exact matching_error (by linarith : 0 < y) hu.1 hn (hy y hyy)
    (by rw [← he]; exact hg' u hu) hδ

/-- Both limits, with their common matching radius. -/
theorem Matches.limits {F G : ℝ → ℝ → ℝ} {a b : ℝ} (h : Matches F G a b) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d ≤ δ → ∃ z : ℝ → ℝ,
      (∀ᶠ y in atTop, z y ∈ Set.Icc (y / 2) (2 * y) ∧ G (window d y) (z y) = F (window d y) y) ∧
      Tendsto (fun y ↦ z y - y) atTop (𝓝 a) ∧
      Tendsto (fun y ↦ y * (z y - y - a)) atTop (𝓝 b) := by
  classical
  obtain ⟨δ, hδ, hh⟩ := h
  refine ⟨δ, hδ, fun d hd hle ↦ ?_⟩
  obtain ⟨D, _, hu⟩ := hh d hd hle
  let P := fun y z ↦ z ∈ Set.Icc (y / 2) (2 * y) ∧ G (window d y) z = F (window d y) y
  let z := fun y ↦ if e : ∃ u, P y u then e.choose else y
  have hz : ∀ᶠ y in atTop, P y (z y) := by
    filter_upwards [hu] with y hy
    have he : ∃ u, P y u := hy.1.exists
    rw [show z y = he.choose from dite_eq_left he]
    exact he.choose_spec
  have hb : Tendsto (fun y ↦ y * (z y - y - a)) atTop (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu, hz, eventually_gt_atTop (D / ε), eventually_gt_atTop (0 : ℝ)]
      with y hy hp hD hy₀
    have he : |z y - y - a - b / y| ≤ D / y ^ 2 := hy.2 (z y) hp.1 hp.2
    rw [Real.dist_eq, show y * (z y - y - a) - b = y * (z y - y - a - b / y) by
      rw [mul_sub y _ (b / y), mul_div_cancel₀ _ hy₀.ne'], abs_mul, abs_of_pos hy₀]
    refine (mul_le_mul_of_nonneg_left he hy₀.le).trans_lt ?_
    rw [show y * (D / y ^ 2) = D / y by field_simp]
    exact (div_lt_iff₀ hy₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hD)
  refine ⟨z, hz, ?_, hb⟩
  have ht := (tendsto_inv_atTop_zero.mul hb).add_const a
  simp only [zero_mul, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [inv_mul_cancel_left₀ hy.ne', sub_add_cancel]

end Matching

section WilsonMatching

variable {N M P Q : Fin 4 → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] [∀ i, NeZero (P i)] [∀ i, NeZero (Q i)]
    (w : Link4D P → ℝ) {α β : ℝ}

/-- Curvature of the chart cut from M to P in units of its own leading term. -/
def oneReading (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β : ℝ) :=
  readChart (vacuum (tree P M) w β) (angularTilt (tree P M) w β) (chartAction (tree P M) w β)

def oneCoefficient (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (β : ℝ) :=
  unitCoefficient (vacuum (tree P M) w β) (angularTilt (tree P M) w β)

/-- Curvature of the two actual cuts N to M and M to P. -/
def pairReading (N M : Fin 4 → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (α β : ℝ) :=
  readChart (pairEnergy (tree M N) (tree P M) w α β) (pairTilt (tree M N) (tree P M) w β)
    (secondAction (tree M N) (tree P M) w α β)

def pairCoefficient (N M : Fin 4 → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (M i)] (α β : ℝ) :=
  unitCoefficient (pairEnergy (tree M N) (tree P M) w α β) (pairTilt (tree M N) (tree P M) w β)

theorem one_reading (h₂ : ∀ i, M i = 2 * P i) (h₃ : ∀ i, P i = 2 * Q i)
    (hb : 0 < β) (hw : 0 < total (linPlaqCurl w)) :
    UniformReading (oneReading w M β) (oneCoefficient w M β 1) (oneCoefficient w M β 2) ∧
      IncreasingReading (oneReading w M β) := by
  let T := tree P M
  have hm := mul_pos (transmission_pos hb) (mul_pos (by norm_num : (0 : ℝ) < 2) hw)
  have hp := hm.trans_le (one_coefficient_floor w h₂ h₃ hb)
  obtain ⟨_, h⟩ := one_regular w h₂ hb
  obtain ⟨ρ, hρ, hg⟩ := fits_domain P T
  refine ⟨(one_block_expansion w h₂ hb).reads hp, ?_⟩
  exact h.increasing hm (one_window_floor w h₂ h₃ hb) hρ
    (fun R κ hk hi ↦ (hg R _ hi).curvature w hb hk hi.pos)

theorem pair_reading (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (h₃ : ∀ i, P i = 2 * Q i) (ha : 0 < α) (hb : 0 < β) (hw : 0 < total (linPlaqCurl w)) :
    UniformReading (pairReading w N M α β) (pairCoefficient w N M α β 1)
      (pairCoefficient w N M α β 2) ∧
      IncreasingReading (pairReading w N M α β) := by
  let S := tree M N
  let T := tree P M
  have hm := mul_pos (transmission_pos ha)
    (mul_pos (transmission_pos hb) (mul_pos (by norm_num : (0 : ℝ) < 2) hw))
  have hp := hm.trans_le (pair_coefficient_floor w h₁ h₂ h₃ ha hb)
  obtain ⟨_, h⟩ := pair_regular w h₁ h₂ ha hb
  obtain ⟨ρ, hρ, hg⟩ := fits_domain M S
  obtain ⟨σ, hσ, hf⟩ := fits_domain P T
  refine ⟨(second_block_expansion w h₁ h₂ ha hb).reads hp, ?_⟩
  refine h.increasing hm (pair_window_floor w h₁ h₂ h₃ ha hb) (lt_min hρ hσ) ?_
  intro R κ hk hi
  exact (hg R _ (hi.mono (min_le_left _ _))).pair_curvature
    (hf R _ (hi.mono (min_le_right _ _))) w ha hb hk hi.pos

/-- Compare the incoming interacting step to a single step with the
same coarse field and last kernel. -/
theorem two_to_one (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (h₃ : ∀ i, P i = 2 * Q i) (ha : 0 < α) (hb : 0 < β) (hw : 0 < total (linPlaqCurl w)) :
    Matches (pairReading w N M α β) (oneReading w M β)
      (pairCoefficient w N M α β 1 - oneCoefficient w M β 1)
      (pairCoefficient w N M α β 2 - oneCoefficient w M β 2) := by
  obtain ⟨hu, hv⟩ := one_reading w h₂ h₃ hb hw
  exact (pair_reading w h₁ h₂ h₃ ha hb hw).1.matching hu hv

theorem positive_wave (hp : 3 ≤ P 0) : 0 < total (linPlaqCurl (linkAngle P 1)) := by
  rw [wave_curl hp]
  exact normalization_positive (by omega)

/-- Finite shifts and uniform errors for two comparisons of the cosine
curvature. The first comparison changes the lattice on a single block.
The second inserts a full preceding block while leaving the last lattice
and the last smearing parameter fixed. -/
theorem cosine_matches (h₁ : ∀ i, N i = 2 * M i) (h₂ : ∀ i, M i = 2 * P i)
    (h₃ : ∀ i, P i = 2 * Q i) (hp : 3 ≤ P 0) (ha : 0 < α) (hb : 0 < β) :
    let v := linkAngle P 1
    let u := linkAngle M 1
    Matches (oneReading v M β) (oneReading u N β)
      (oneCoefficient v M β 1 - oneCoefficient u N β 1)
      (oneCoefficient v M β 2 - oneCoefficient u N β 2) ∧
    Matches (pairReading v N M α β) (oneReading v M β)
      (pairCoefficient v N M α β 1 - oneCoefficient v M β 1)
      (pairCoefficient v N M α β 2 - oneCoefficient v M β 2) := by
  intro v u
  have hm : 3 ≤ M 0 := by rw [h₂]; omega
  obtain ⟨hu, hv⟩ := one_reading u h₁ h₂ hb (positive_wave hm)
  exact ⟨(one_reading v h₂ h₃ hb (positive_wave hp)).1.matching hu hv,
    two_to_one v h₁ h₂ h₃ ha hb (positive_wave hp)⟩

end WilsonMatching

end
end Aperanton.SecondBlockingAndUniformRemaindersOfTheWilsonCurvature4D
