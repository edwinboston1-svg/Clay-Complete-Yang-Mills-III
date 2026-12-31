import Aperanton.DiffusiveReturnBoundForTheProjectedWilsonForce4D
import Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D

/-!
# A second signed correction with no inverse overlap

Move along the single simultaneous source. Differentiating
(t-1) Cov_t(F,X) - E_t F yields one covariance against the same force.
The term with t-1 transports the ordinary site back to the initial end.
There is no tilted site left at the endpoint and no ratio between two
different trial conditionals anywhere in the price.
-/

namespace Aperanton.AnInteriorCorrectionAlongTheJointWilsonTilt4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.FiniteMeasureResponseAndSharpWilsonSourceWindow4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D (score score_cont)

set_option autoImplicit false
noncomputable section

section Path

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ] {A F X S : Y → ℝ}

def action (A S : Y → ℝ) (t : ℝ) (y : Y) := A y + t * S y

def corrected (A S X : Y → ℝ) (t : ℝ) (y : Y) :=
  X y - S y - (1-t) * (X y * S y -
    finiteMean μ (action A S t) X * S y - finiteMean μ (action A S t) S * X y)

theorem mean_sub (ha : Continuous A) (hx : Continuous X) (hs : Continuous S) :
    finiteMean μ A (fun y ↦ X y - S y) = finiteMean μ A X - finiteMean μ A S := by
  have he := Real.continuous_exp.comp ha
  unfold finiteMean
  simp only [mul_sub]
  erw [integral_sub (intC (he.mul hx)) (intC (he.mul hs)), sub_div]
  rfl

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
theorem mean_scale (A X : Y → ℝ) (c : ℝ) :
    finiteMean μ A (fun y ↦ c * X y) = c * finiteMean μ A X := by
  unfold finiteMean
  simp_rw [mul_left_comm (Real.exp _) c, integral_const_mul, mul_div_assoc]

theorem cov_sub (ha : Continuous A) (hf : Continuous F) (hx : Continuous X)
    (hs : Continuous S) :
    finiteCov μ A F (fun y ↦ X y - S y) = finiteCov μ A F X - finiteCov μ A F S := by
  unfold finiteCov
  simp only [mul_sub]
  erw [mean_sub μ ha (hf.mul hx) (hf.mul hs), mean_sub μ ha hx hs]
  simp only [show F * X = (fun y ↦ F y * X y) from rfl,
    show F * S = (fun y ↦ F y * S y) from rfl]
  ring

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
theorem cov_scale (A F X : Y → ℝ) (c : ℝ) :
    finiteCov μ A F (fun y ↦ c * X y) = c * finiteCov μ A F X := by
  unfold finiteCov
  simp_rw [mul_left_comm (F _) c, mean_scale]
  ring

theorem transport (ha : Continuous A) (hf : Continuous F) (hx : Continuous X)
    (hs : Continuous S) (t : ℝ) :
    HasDerivAt (fun u ↦ (u-1)*finiteCov μ (action A S u) F X -
      finiteMean μ (action A S u) F)
      (finiteCov μ (action A S t) F (corrected μ A S X t)) t := by
  have ht : Continuous (action A S t) := ha.add (continuous_const.mul hs)
  have h := (finite_mean_deriv μ ha hs (hf.mul hx) t).sub
    ((finite_mean_deriv μ ha hs hf t).mul (finite_mean_deriv μ ha hs hx t))
  have hd := (((hasDerivAt_id' t).sub_const 1).mul h).sub (finite_mean_deriv μ ha hs hf t)
  refine hd.congr_deriv ?_
  unfold corrected
  erw [cov_sub μ ht hf (hx.sub hs) (continuous_const.mul
    (((hx.mul hs).sub (continuous_const.mul hs)).sub (continuous_const.mul hx))),
    cov_sub μ ht hf hx hs, cov_scale, cov_sub μ ht hf
    ((hx.mul hs).sub (continuous_const.mul hs)) (continuous_const.mul hx),
    cov_sub μ ht hf (hx.mul hs) (continuous_const.mul hs), cov_scale, cov_scale]
  unfold finiteCov action
  simp only [Pi.sub_apply, Pi.mul_apply, mul_assoc, show F * X = (fun y ↦ F y * X y) from rfl,
    show X * S = (fun y ↦ X y * S y) from rfl]
  ring

theorem cov_cont (ha : Continuous A) (hf : Continuous F) (hx : Continuous X)
    (hs : Continuous S) : Continuous (fun t ↦ finiteCov μ (action A S t) F X) := by
  have hm {g : Y → ℝ} (hg : Continuous g) :
      Continuous (fun t ↦ finiteMean μ (action A S t) g) :=
    continuous_iff_continuousAt.2 fun t ↦ (finite_mean_deriv μ ha hs hg t).continuousAt
  exact (hm (hf.mul hx)).sub ((hm hf).mul (hm hx))

/-- Direct endpoint equality, with the mixed term inside each covariance. -/
theorem joint_path (ha : Continuous A) (hf : Continuous F) (hx : Continuous X)
    (hs : Continuous S) :
    (∫ t in (0:ℝ)..1, finiteCov μ (action A S t) F S) =
      finiteMean μ (action A S 1) F - finiteMean μ A F ∧
    (∫ t in (0:ℝ)..1, finiteCov μ (action A S t) F (corrected μ A S X t)) =
      finiteCov μ A F X - (finiteMean μ (action A S 1) F - finiteMean μ A F) := by
  have hz : action A S 0 = A := by funext y; simp [action]
  have hm {g : Y → ℝ} (hg : Continuous g) :
      Continuous (fun t ↦ finiteMean μ (action A S t) g) :=
    continuous_iff_continuousAt.2 fun t ↦ (finite_mean_deriv μ ha hs hg t).continuousAt
  have hc : Continuous (fun t ↦ finiteCov μ (action A S t) F (corrected μ A S X t)) := by
    have he (t : ℝ) : finiteCov μ (action A S t) F (corrected μ A S X t) =
        finiteCov μ (action A S t) F (fun y ↦ X y - S y) -
        (1-t)*(finiteCov μ (action A S t) F (fun y ↦ X y * S y) -
          finiteMean μ (action A S t) X * finiteCov μ (action A S t) F S -
          finiteMean μ (action A S t) S * finiteCov μ (action A S t) F X) := by
      have ht : Continuous (action A S t) := ha.add (continuous_const.mul hs)
      unfold corrected
      erw [cov_sub μ ht hf (hx.sub hs) (continuous_const.mul
        (((hx.mul hs).sub (continuous_const.mul hs)).sub (continuous_const.mul hx))),
        cov_scale, cov_sub μ ht hf ((hx.mul hs).sub (continuous_const.mul hs))
        (continuous_const.mul hx), cov_sub μ ht hf (hx.mul hs) (continuous_const.mul hs),
        cov_scale, cov_scale]
      rfl
    simp_rw [he]
    exact (cov_cont μ ha hf (hx.sub hs) hs).sub ((continuous_const.sub continuous_id).mul
      (((cov_cont μ ha hf (hx.mul hs) hs).sub ((hm hx).mul (cov_cont μ ha hf hs hs))).sub
        ((hm hs).mul (cov_cont μ ha hf hx hs))))
  constructor
  · erw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ finiteMean μ (action A S u) F)
      (fun t _ ↦ finite_mean_deriv μ ha hs hf t)
      ((cov_cont μ ha hf hs hs).intervalIntegrable _ _), hz]
  erw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ transport μ ha hf hx hs t) (hc.intervalIntegrable _ _), hz]
  ring

end Path

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "π₀" => linkHaar4D G₂ N

set_option maxHeartbeats 1200000 in
-- The two endpoint identifications use the full pinned integral in each expression.
/-- Apply the path to the pinned Wilson integrands of CG418 (10).
The usual site and source are continuous by site_cont and source_cont. -/
theorem pinned_path (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂) (i : Fin 3)
    {X S : Ω → ℝ} (hx : Continuous X) (hs : Continuous S) :
    let A := fun U ↦ wilsonAction4D χ β (pin h e z U)
    let F := score β h e z i
    let s := fun U ↦ S (pin h e z U)
    let g := fun U ↦ X (pin h e z U)
    let T := fun U ↦ Real.exp (S U)
    let a := mass β h e (fun _ ↦ 1) z
    let b := mass β h e T z
    let x := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z i
    let db := flux β h e T z i
    let dx := flux β h e X z i
    (∫ t in (0:ℝ)..1, finiteCov π₀ (action A s t) F s) =
      likeCurrent a b da db / (a^2*b) ∧
    (∫ t in (0:ℝ)..1, finiteCov π₀ (action A s t) F (corrected π₀ A s g t)) =
      signedCurrent a b x da db dx / (a^2*b) := by
  intro A F s g T a b x da db dx
  have cp := pin_cont h e z
  have ca : Continuous A := by
    unfold A wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_charPlaq G₂ su2FundRep).comp ((continuous_plaquetteHolonomy4D G₂ p).comp cp))
  have ha : 0 < a := mass_pos β h e continuous_const (fun _ ↦ one_pos) z
  have hb : 0 < b := mass_pos β h e (Real.continuous_exp.comp hs) (fun _ ↦ Real.exp_pos _) z
  have h₀ : finiteMean π₀ A F = da/a := by
    simp only [finiteMean, finiteMass, da, a, flux, mass, mul_one, wilsonBoltzmann4D, A, F, score]
  have h₁ : finiteMean π₀ (action A s 1) F = db/b := by
    simp only [finiteMean, finiteMass, db, b, flux, mass, wilsonBoltzmann4D, action, one_mul,
      Real.exp_add, A, s, F, score, T, mul_assoc, mul_comm, mul_left_comm]
  have hg : finiteMean π₀ A g = x/a := by
    simp only [finiteMean, finiteMass, x, a, mass, mul_one, wilsonBoltzmann4D, A, g]
  have hd : finiteMean π₀ A (fun U ↦ F U * g U) = dx/a := by
    simp only [finiteMean, finiteMass, dx, a, flux, mass, mul_one, wilsonBoltzmann4D,
      A, F, score, g]
  have hj := joint_path π₀ ca (score_cont β h e z i) (hx.comp cp) (hs.comp cp)
  change (_ = finiteMean π₀ (action A s 1) F - finiteMean π₀ A F) ∧
    (_ = finiteCov π₀ A F g - (finiteMean π₀ (action A s 1) F - finiteMean π₀ A F)) at hj
  unfold finiteCov at hj
  rw [h₀,h₁,hg,hd] at hj
  constructor
  · refine hj.1.trans ?_
    unfold likeCurrent
    field_simp
  refine hj.2.trans ?_
  unfold signedCurrent likeCurrent
  field_simp

end
end Aperanton.AnInteriorCorrectionAlongTheJointWilsonTilt4D
