/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D
import Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D

/-!
# A lower bound on a whole terminal interval of the Wilson tilt

Fix a doubled box and a link with two odd transverse coordinates. Close
the trace by the inverse of the original link. Its unweighted derivative
at t is β times a continuous response at z = β(1-t). The tilted law is
the endpoint law reweighted by exp(-z H), H the unit-coupling move energy.

Under the endpoint law the square of the rescaled response at zero has
mean 3/8. A strict comparison with 1/4 persists for small z uniformly
in the configuration by compactness of this fixed torus. The comparison
keeps the partition function inside the same integral throughout.

Consequently one Taylor factor on this second moment leaves a positive
integrated floor. The constant a may depend on the torus and the link.
This observable is one conditional trace response. The signed difference
of the two box variances involves the whole propagation series.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonTiltLayer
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
  (moveEnergy continuous_moveEnergy continuous_coarsePlaneSum)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (coarsePlaneSum)
open Aperanton.WilsonTiltEndpoint
open Aperanton.WilsonPropagation (tilted)
open private weight_free from
  Aperanton.FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "μX" => linkHaar4D G N

private lemma cint {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    [LocallyCompactSpace A] (F : A → G → ℝ) (hf : Continuous (fun p : A × G ↦ F p.1 p.2)) :
    Continuous (fun a ↦ ∫ g, F a g ∂μH) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μH) (f := F) hf isCompact_univ

local notation "H" => moveEnergy M (Nf := N) χ 1

private def law (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (e : Link4D N)
    (z : ℝ) (U : X) (g : G) :=
  Real.exp (-z * moveEnergy M χ 1 (Function.update U e g)) /
    ∫ a, Real.exp (-z * moveEnergy M χ 1 (Function.update U e a)) ∂μH

private lemma factor (β t : ℝ) (U : X) :
    tilted χ β (moveEnergy M χ β) t U =
      weight M β U * Real.exp (-(β * (1 - t)) * H U) := by
  rw [tilted, weight, mul_right_comm (Real.exp (1 * _)), ← Real.exp_add]
  congr 2
  unfold moveEnergy
  ring

private lemma law_eq (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) (β t : ℝ) (U : X) :
    moving β e U (moveEnergy M χ β) t = law M e (β * (1 - t)) U := by
  have hw (g : G) : tilted χ β (moveEnergy M χ β) t (Function.update U e g) =
      weight M β U * Real.exp (-(β * (1 - t)) * H (Function.update U e g)) := by
    rw [factor]
    rw [show weight M β (Function.update U e g) = weight M β U by
      rw [update_eq_linkMul, weight_free hn β e he]]
  have hp : 0 < weight M β U := by rw [weight_eq]; exact Real.exp_pos _
  funext g
  change Aperanton.Measure.cond μH (tilted χ β (moveEnergy M χ β) t) e U g = _
  unfold Aperanton.Measure.cond Aperanton.Measure.zsite
  simp_rw [hw]
  rw [integral_const_mul, mul_div_mul_left _ _ hp.ne']
  rfl

def slopeAt (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (e : Link4D N) (β t : ℝ) (U : X) :=
  deriv (fun u ↦ first (moving β e U (moveEnergy M χ β) u) (U e)⁻¹ / 2) t

private def R (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (e : Link4D N) (z : ℝ) (U : X) :=
  ∑ p ∈ linkStaplePlaquettes N e, charge p * drift (law M e z U) (U e)⁻¹
    (fun g ↦ face 1 p (Function.update U e g))

private lemma scaled (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) (β t : ℝ) (U : X) :
    slopeAt M e β t U = β * R M e (β * (1 - t)) U := by
  rw [slopeAt, (derivative_move hn β e U (U e)⁻¹ t).deriv, law_eq hn he, R, Finset.mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_left_comm β]
  congr 1
  unfold drift
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g ↦ by unfold face; ring

private lemma R_cont (e : Link4D N) :
    Continuous (fun p : ℝ × X ↦ R M e p.1 p.2) := by
  let f (x : ℝ × X) := law M e x.1 x.2
  let W (x : ℝ × X) (g : G) := Real.exp (-x.1 * H (Function.update x.2 e g))
  have hu : Continuous (fun p : (ℝ × X) × G ↦ Function.update p.1.2 e p.2) :=
    (continuous_snd.comp continuous_fst).update e continuous_snd
  have hH : Continuous H := continuous_moveEnergy continuous_chi _
  have hW : Continuous (fun p : (ℝ × X) × G ↦ W p.1 p.2) :=
    ((continuous_fst.comp continuous_fst).neg.mul (hH.comp hu)).rexp
  have hp (x) : 0 < ∫ g, W x g ∂μH :=
    integral_exp_pos (integrable_haar
      (hW.comp (continuous_const.prodMk continuous_id)))
  have hf : Continuous (fun p : (ℝ × X) × G ↦ f p.1 p.2) :=
    hW.div ((cint W hW).comp continuous_fst) (fun p ↦ (hp p.1).ne')
  have hw : Continuous (fun x : ℝ × X ↦ (x.2 e)⁻¹) :=
    ((continuous_apply e).comp continuous_snd).inv
  have hχ : Continuous (fun p : (ℝ × X) × G ↦ χ ((p.1.2 e)⁻¹ * p.2)) :=
    continuous_chi.comp ((hw.comp continuous_fst).mul continuous_snd)
  have hd : Continuous (fun x : ℝ × X ↦ first (f x) (x.2 e)⁻¹) :=
    cint _ (hf.mul hχ)
  have hc : Continuous (fun p : (ℝ × X) × G ↦ centered (f p.1) (p.1.2 e)⁻¹ p.2) :=
    hχ.sub (hd.comp continuous_fst)
  refine continuous_finsetSum _ fun p _ ↦ continuous_const.mul ?_
  exact (cint (fun x g ↦ f x g * centered (f x) (x.2 e)⁻¹ g *
    face 1 p (Function.update x.2 e g)) ((hf.mul hc).mul ((face_cont 1 p).comp hu))).div_const 2

private lemma tube (e : Link4D N) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Set.Icc 0 a, ∀ U : X,
      R M e 0 U ^ 2 - 3 / 8 ≤ Real.exp (-z * H U) * (R M e z U ^ 2 - 1 / 4) := by
  let F (x : ℝ × X) := Real.exp (-x.1 * H x.2) * (R M e x.1 x.2 ^ 2 - 1 / 4)
  let D (x : ℝ × X) := R M e 0 x.2 ^ 2 - 3 / 8
  have hH : Continuous H := continuous_moveEnergy continuous_chi _
  have hf : Continuous F := ((continuous_fst.neg.mul (hH.comp continuous_snd)).rexp).mul
    (((R_cont e).pow 2).sub continuous_const)
  have hd : Continuous D :=
    (((R_cont e).comp (continuous_const.prodMk continuous_snd)).pow 2).sub continuous_const
  have hc := isClosedMap_fst_of_compactSpace _ (isClosed_le hf hd)
  have hz : (0 : ℝ) ∈ (Prod.fst '' {x | F x ≤ D x})ᶜ := by
    rintro ⟨⟨z,U⟩,hz,he⟩
    change z = 0 at he
    subst z
    change Real.exp (-0 * H U) * (R M e 0 U ^ 2 - 1 / 4) ≤ R M e 0 U ^ 2 - 3 / 8 at hz
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
    linarith
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hc.isOpen_compl 0 hz
  refine ⟨r/2, by linarith, fun z hz U ↦ le_of_not_gt fun hf' ↦ ?_⟩
  have hb : z ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
    linarith [hz.2]
  exact h hb ⟨(z,U), hf'.le, rfl⟩

/-- The true second moment at the given tilt, for inverse-link closure. -/
def moment (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (e : Link4D N) (β t : ℝ) :=
  Aperanton.Measure.gibbs μH (tilted χ β (moveEnergy M χ β) t)
    (fun U ↦ slopeAt M e β t U ^ 2)

theorem moment_one (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) (β : ℝ) : moment M e β 1 = 3 * β ^ 2 / 8 := by
  unfold moment Aperanton.Measure.gibbs
  simp_rw [mul_comm (tilted _ _ _ _ _)]
  exact mean_square hn he β

set_option maxHeartbeats 800000 in
-- The comparison includes the tilted normalization and both finite integrals.
theorem terminal_layer (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) :
    ∃ a : ℝ, 0 < a ∧ ∀ β t : ℝ, β * (1 - t) ∈ Set.Icc 0 a →
      β ^ 2 / 4 ≤ moment M e β t := by
  obtain ⟨a,ha,h⟩ := tube (M := M) e
  refine ⟨a,ha,fun β t ht ↦ ?_⟩
  have hv (u : ℝ) : Continuous (tilted χ β (moveEnergy M (Nf := N) χ β) u) :=
    (continuous_const.mul (continuous_moveEnergy continuous_chi β)).rexp.mul
      (continuous_wilsonBoltzmann4D G continuous_chi _)
  have hp (u : ℝ) (U : X) : 0 < tilted χ β (moveEnergy M χ β) u U :=
    mul_pos (Real.exp_pos _) (wilsonBoltzmann4D_pos _ _ _)
  have hμ : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hm (u : ℝ) : 0 < ∫ U : X, tilted χ β (moveEnergy M χ β) u U ∂μX := by
    exact integral_pos_of_integrable_nonneg_nonzero (x := 1) (hv u)
      (integrable_continuous_linkHaar4D G (hv u)) (fun U ↦ (hp u U).le) (hp u 1).ne'
  have hc (u : ℝ) : Continuous (slopeAt M e β u) := by
    rw [show slopeAt M e β u = fun U ↦ β * R M e (β * (1 - u)) U from
      funext (scaled hn he β u)]
    exact continuous_const.mul ((R_cont (M := M) e).comp
      ((continuous_const (y := β * (1 - u))).prodMk continuous_id))
  let W (u : ℝ) : X → ℝ := tilted χ β (moveEnergy M χ β) u
  let F (u c : ℝ) (U : X) := W u U * slopeAt M e β u U ^ 2 - c * W u U
  have hi (u : ℝ) : Integrable (fun U ↦ W u U * slopeAt M e β u U ^ 2) μX :=
    integrable_continuous_linkHaar4D G ((hv u).mul ((hc u).pow 2))
  have hj (u c : ℝ) : Integrable (fun U ↦ c * W u U) μX :=
    (integrable_continuous_linkHaar4D G (hv u)).const_mul c
  have hI (u c : ℝ) : Integrable (F u c) μX := (hi u).sub (hj u c)
  have lint (u c : ℝ) :
      (∫ U, F u c U ∂μX) =
        (∫ U, W u U * slopeAt M e β u U ^ 2 ∂μX) - c * ∫ U, W u U ∂μX := by
    unfold F
    rw [integral_sub (hi u) (hj u c), integral_const_mul]
  have hle : ∫ U, F 1 (3 * β ^ 2 / 8) U ∂μX ≤ ∫ U, F t (β ^ 2 / 4) U ∂μX := by
    refine integral_mono (hI _ _) (hI _ _) fun U ↦ ?_
    have hu := mul_le_mul_of_nonneg_left (h _ ht U)
      (mul_nonneg (show 0 ≤ weight M β U from (hp 1 U).le) (sq_nonneg β))
    unfold F W
    rw [scaled hn he, scaled hn he, sub_self, mul_zero, factor β t]
    change weight M β U * _ - _ * weight M β U ≤ _
    linarith only [hu]
  rw [lint, lint] at hle
  have h1 : (∫ U, W 1 U * slopeAt M e β 1 U ^ 2 ∂μX) / (∫ U, W 1 U ∂μX) =
      3 * β ^ 2 / 8 := moment_one hn he β
  rw [(div_eq_iff (hm 1).ne').mp h1, sub_self] at hle
  exact (le_div_iff₀ (hm t)).mpr (sub_nonneg.mp hle)

set_option maxHeartbeats 600000 in
-- Joint continuity passes under the two Gibbs integrals.
private lemma moment_cont (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) (β : ℝ) : Continuous (moment M e β) := by
  let W (u : ℝ) (U : X) := tilted χ β (moveEnergy M χ β) u U
  let D (u : ℝ) (U : X) := W u U * slopeAt M e β u U ^ 2
  have hw : Continuous W.uncurry :=
    (continuous_fst.mul ((continuous_moveEnergy continuous_chi β).comp continuous_snd)).rexp.mul
      ((continuous_wilsonBoltzmann4D G continuous_chi β).comp continuous_snd)
  have hs : Continuous (fun p : ℝ × X ↦ slopeAt M e β p.1 p.2) := by
    simp_rw [scaled hn he]
    have hz : Continuous (fun p : ℝ × X ↦ (β * (1 - p.1), p.2)) := by fun_prop
    have hr := (R_cont (M := M) e).comp hz
    simp only [Function.comp_def] at hr
    exact continuous_const.mul hr
  have hd : Continuous D.uncurry := by
    have heq : D.uncurry = W.uncurry * (fun p : ℝ × X ↦ slopeAt M e β p.1 p.2) ^ 2 := by
      funext p
      rfl
    rw [heq]
    exact hw.mul (hs.pow 2)
  have hμ : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hp (u : ℝ) : 0 < ∫ U : X, W u U ∂μX := by
    have hv : Continuous (W u) := hw.comp ((continuous_const (y := u)).prodMk continuous_id)
    have h (U : X) : 0 < W u U := mul_pos (Real.exp_pos _) (wilsonBoltzmann4D_pos _ _ _)
    exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hv
      (integrable_continuous_linkHaar4D G hv) (fun U ↦ (h U).le) (h 1).ne'
  have h := continuous_parametric_integral_of_continuous (μ := μX) (f := D) hd isCompact_univ
  have h' := continuous_parametric_integral_of_continuous (μ := μX) (f := W) hw isCompact_univ
  simp only [MeasureTheory.Measure.restrict_univ] at h h'
  exact h.div h' fun u ↦ (hp u).ne'

/-- Even on the final interval of width a / β, a single Taylor weight
does not make the integrated second moment vanish at large coupling. -/
theorem integrated_floor (hn : ∀ i, N i = 2 * M i) {e : Link4D N}
    (he : TwoOddLink e) :
    ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ, a ≤ β →
      a ^ 2 / 8 ≤ ∫ t in (1 - a / β)..1, (1 - t) * moment M e β t := by
  obtain ⟨a,ha,h⟩ := terminal_layer hn he
  refine ⟨a,ha,fun β hb ↦ ?_⟩
  have hp := ha.trans_le hb
  have ho : 1 - a / β ≤ 1 := sub_le_self _ (by positivity)
  have hm : Continuous (fun t ↦ (1 - t) * moment M e β t) :=
    (continuous_const.sub continuous_id).mul (moment_cont hn he β)
  have hc : Continuous (fun t : ℝ ↦ (1 - t) * (β ^ 2 / 4)) := by fun_prop
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on ho
    (hc.intervalIntegrable _ _) (hm.intervalIntegrable _ _) ?_)
  · rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ ↦ x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro t ht
    refine mul_le_mul_of_nonneg_left (h β t ⟨mul_nonneg hp.le (sub_nonneg.mpr ht.2), ?_⟩)
      (sub_nonneg.mpr ht.2)
    rw [mul_comm, ← le_div_iff₀ hp]
    linarith [ht.1]

end Aperanton.WilsonTiltLayer
