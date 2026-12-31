/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OrdinaryTerminalExcessForTheTwoWilsonCurrents4D
import Aperanton.AUniformTrialDensityComparisonForTheWilsonStar4D
import Aperanton.OneFixedJointWallPredictionAtEveryWilsonRecord4D
import Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D

/-!
# An ordinary incoming excess controls both Wilson currents at every trial

For a joint belt surrounding the complete tuple use one fixed prediction
of the site and of the full tilt. The ordinary child is a probability on
the pinned field. The other child is normalized separately at the same
trial. We use the six-face density comparison before testing either
current. The incoming excess is a quantitative input, whose tail is open.
-/

namespace Aperanton.BothWilsonCurrentsFromOneOrdinaryIncomingExcess4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D
open Aperanton.OneFixedJointWallPredictionAtEveryWilsonRecord4D
open Aperanton.OrdinaryTerminalExcessForTheTwoWilsonCurrents4D
open Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D (current likelihood)
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

section Scalar
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]

theorem undo {f X T : Y → ℝ} (cf : Continuous f) (cx : Continuous X)
    {t : ℝ} (ht : 0 < t) (m : ℝ) :
    let U := fun y ↦ T y / t - 1
    let H := fun y ↦ X y - m - U y
    likelihood μ f (fun y ↦ 1 + U y) =
      (∫ y, f y * T y ∂μ) / (∫ y, T y ∂μ) - (∫ y, f y ∂μ) ∧
    current μ f (fun y ↦ U y + H y) = current μ f X := by
  intro U H
  have hu : (fun y ↦ 1 + U y) = fun y ↦ T y / t := by funext y; unfold U; ring
  have hh : (fun y ↦ U y + H y) = fun y ↦ X y - m := by funext y; unfold H; ring
  rw [hu, hh]
  constructor
  · unfold likelihood
    simp_rw [← mul_div_assoc, integral_div, div_div_div_cancel_right₀ ht.ne']
  unfold current
  simp only [mul_sub]
  erw [integral_sub (intC (cf.mul cx)) (intC (cf.mul continuous_const)),
    integral_sub (intC cx) (integrable_const m), integral_mul_const, integral_const,
    probReal_univ, one_smul]
  simp only [Pi.mul_apply]
  ring

theorem restore {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x da db dx : ℝ) :
    db/a / (b/a) - da/a = likeCurrent a b da db / (a^2*b) ∧
    dx/a - da/a*(x/a) - likeCurrent a b da db / (a^2*b) =
      signedCurrent a b x da db dx / (a^2*b) := by
  unfold signedCurrent likeCurrent
  constructor <;> field_simp

end Scalar

variable {M n : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N
local notation "π₀" => linkHaar4D G₂ N


def child (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂) : Measure Ω :=
  (π₀).withDensity (fun U ↦ ENNReal.ofReal
  (W β h e z U / mass β h e (fun _ ↦ 1) z))

theorem child_probability (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    : IsProbabilityMeasure (child β h e z) := by
  let a := mass β h e (fun _ ↦ 1) z
  have ha : 0 < a := mass_pos β h e continuous_const (fun _ ↦ one_pos) z
  have he : (∫ U, W β h e z U ∂π₀) = a := by simp only [a, mass, mul_one, W]
  constructor
  rw [child, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hn : 0 ≤ᵐ[π₀] (fun U ↦ W β h e z U / a) :=
    ae_of_all _ fun U ↦ (div_pos (W_pos β h e z U) ha).le
  rw [← ofReal_integral_eq_lintegral_ofReal (intC ((W_cont β h e z).div_const a)) hn,
    integral_div, he, div_self ha.ne', ENNReal.ofReal_one]

theorem child_integral (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (f : Ω → ℝ) :
    (∫ U, f (pin h e z U) ∂child β h e z) =
      mass β h e f z / mass β h e (fun _ ↦ 1) z := by
  let a := mass β h e (fun _ ↦ 1) z
  have ha : 0 < a := mass_pos β h e continuous_const (fun _ ↦ one_pos) z
  rw [child, integral_withDensity_eq_integral_toReal_smul
    ((W_cont β h e z).div_const a).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  change _ = (∫ U, W β h e z U * f (pin h e z U) ∂π₀) / a
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  change (ENNReal.ofReal (W β h e z U / a)).toReal • f (pin h e z U) = _
  rw [ENNReal.toReal_ofReal (div_pos (W_pos β h e z U) ha).le, smul_eq_mul, div_mul_eq_mul_div]

theorem child_score (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (i : Fin 3) (f : Ω → ℝ) :
    (∫ U, score β h e z i U * f (pin h e z U) ∂child β h e z) =
      flux β h e f z i / mass β h e (fun _ ↦ 1) z :=
  child_integral β h e z (fun U ↦
    Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D.su2WilsonScore β e i U * f U)

def payment (τ t m : ℝ) (X T : Ω → ℝ) (U : Ω) :=
  excess τ (T U / t - 1) (X U - m - (T U / t - 1))

set_option maxHeartbeats 1000000 in
-- Compare the pinned density, three mass quotients and all their score integrals.
theorem both_scores (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    {τ t m : ℝ} {X T Z : Ω → ℝ} (hb : 0 ≤ β)
    (ht : 0 < τ) (hs : τ ≤ 1 / 32) (hn : 0 < t)
    (cx : Continuous X) (ct : Continuous T) (pt : ∀ U, 0 < T U)
    (cz : Continuous Z) (hz : ∀ U, payment τ t m X T U ≤ Z U)
    (hk : mass β h e Z z / mass β h e (fun _ ↦ 1) z ≤ τ ^ 2) (i : Fin 3) :
    let a := mass β h e (fun _ ↦ 1) z
    let b := mass β h e T z
    let x := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z i
    let db := flux β h e T z i
    let dx := flux β h e X z i
    |likeCurrent a b da db / (a^2*b)| ≤ 96*β*τ ∧
    |signedCurrent a b x da db dx / (a^2*b)| ≤ 96*β*τ := by
  intro a b x da db dx
  let ν := child β h e z
  let _ : IsProbabilityMeasure ν := child_probability β h e z
  let P := pin h e z
  let F := score β h e z i
  let U := fun y ↦ T (P y) / t - 1
  let H := fun y ↦ X (P y) - m - U y
  have cP : Continuous P := pin_cont h e z
  have cF : Continuous F := score_cont β h e z i
  have cu : Continuous U := ((ct.comp cP).div_const t).sub continuous_const
  have ch : Continuous H := ((cx.comp cP).sub continuous_const).sub cu
  have hu (y) : -1 ≤ U y := by unfold U; linarith only [div_pos (pt (P y)) hn]
  have hf (y) : |F y| ≤ 12*β :=
    Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D.force_bound hb e i (P y)
  have hi : (∫ y, Z (P y) ∂ν) ≤ τ ^ 2 := (child_integral β h e z Z).le.trans hk
  have ha : 0 < a := mass_pos β h e continuous_const (fun _ ↦ one_pos) z
  have hb' : 0 < b := mass_pos β h e ct pt z
  have h₁ := (at_trial ν cu ch (cz.comp cP) cF hu ht hs (fun y ↦ hz (P y)) hi hb hf).2.2
  have hr := undo ν (T := T ∘ P) cF (cx.comp cP) hn m
  have fm : (∫ y, F y ∂ν) = da / a := by
    simpa only [mul_one] using child_score β h e z i (fun _ ↦ 1)
  have hL : likelihood ν F (fun y ↦ 1 + U y) = likeCurrent a b da db / (a^2*b) := by
    refine hr.1.trans ?_
    rw [fm]
    change (∫ y, F y * T (P y) ∂ν) / (∫ y, T (P y) ∂ν) - da/a = _
    exact (congrArg₂ (fun v w ↦ v/w - da/a) (child_score β h e z i T)
      (child_integral β h e z T)).trans (restore ha hb' x da db dx).1
  have hX : current ν F (fun y ↦ U y + H y) = dx/a - da/a*(x/a) := by
    refine hr.2.trans ?_
    unfold current
    rw [fm]
    exact congrArg₂ (fun v w ↦ v - da/a*w) (child_score β h e z i X) (child_integral β h e z X)
  change |likelihood ν F (fun y ↦ 1 + U y)| ≤ _ ∧
    |current ν F (fun y ↦ U y + H y) - likelihood ν F (fun y ↦ 1 + U y)| ≤ _ at h₁
  rw [hL, hX, (restore ha hb' x da db dx).2] at h₁
  exact h₁

set_option maxHeartbeats 1600000 in
-- Instantiate the common belt substitution for the two nonlinear observables.
/-- The ordinary forecast is at the incoming record. Neither wall signal
is required to be small at every wall. The same positive divisor t and
ordinary center m may be used for every record and every trial. -/
theorem incoming (β : ℝ) (h : L → Option G₂) (e : L) (z : G₂)
    (hM : 2 ≤ M) (hb : 0 ≤ β) (hf : h e = none)
    (x : Fin n → Λ) (r R : ℕ) (hr : R / 2 + 2 ≤ r)
    (hc : clearBelt x r h) (he : ¬near x (r+2) e.1)
    (c : Bool → ℝ) (b ε : Fin n → Bool)
    {τ t m : ℝ} (ht : 0 < τ) (hs : τ ≤ 1 / 32) (hn : 0 < t)
    {Z : Ω → ℝ} (cz : Continuous Z) (pz : ∀ U, 0 ≤ Z U) (bz : onBelt x r Z)
    (hz : ∀ U, payment τ t m (predict x r β (site β R c b ε x))
      (predict x r β (fun V ↦ Real.exp (source β R c b ε x V))) U ≤ Z U)
    (hk : parent β h Z / parent β h (fun _ ↦ 1) ≤ τ ^ 2 / Real.exp (24 * β)) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let a := mass β h e (fun _ ↦ 1) z
    let d := mass β h e T z
    let g := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z
    let dd := flux β h e T z
    let dg := flux β h e X z
    (∑ i, (likeCurrent a d (da i) (dd i) / (a^2*d))^2) ≤ 3*(96*β*τ)^2 ∧
    (∑ i, (signedCurrent a d g (da i) (dd i) (dg i) / (a^2*d))^2) ≤ 3*(96*β*τ)^2 := by
  intro X T a d g da dd dg
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have cp := predict_cont x r β ct
  have pp := predict_pos x r β ct (fun _ ↦ Real.exp_pos _)
  have cx := predict_cont x r β (site_cont β R c b ε x)
  have hz' : mass β h e Z z / a ≤ τ ^ 2 := by
    have hu := Aperanton.AUniformTrialDensityComparisonForTheWilsonStar4D.trial_forecast
      hM hb h e hf z (d := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos)
      (fun _ _ ↦ rfl) cz pz (belt_misses x r bz e he)
    simp only [one_mul] at hu
    exact hu.trans (by rw [mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).mp hk)
  obtain ⟨mx,fx,mt,ft⟩ := (both x r β R hr c b ε h hc e he hf).2.2 z
  have hi (i : Fin 3) :
      |likeCurrent a d (da i) (dd i) / (a^2*d)| ≤ 96*β*τ ∧
      |signedCurrent a d g (da i) (dd i) (dg i) / (a^2*d)| ≤ 96*β*τ := by
    have hl := both_scores β h e z hb ht hs hn cx cp pp cz hz hz' i
    dsimp only at hl
    rw [mx, fx, mt, ft] at hl
    exact hl
  have es (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 96*β*τ) :
      (∑ i, v i ^ 2) ≤ 3*(96*β*τ)^2 :=
    (three_directions (B := v) hv (fun i ↦ by rw [sub_self, abs_zero]; positivity)).1
  exact ⟨es _ (fun i ↦ (hi i).1), es _ (fun i ↦ (hi i).2)⟩

section Terminal
local notation "χ" => charPlaq G₂ su2FundRep
local notation "P₀" => ymExpect4D G₂ χ



def oneSign (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) (ε : Fin n → Bool) :=
  let X := site β R c b ε x
  let T := fun U ↦ Real.exp (source β R c b ε x U)
  payment τ (P₀ β N T) (P₀ β N X) (predict x r β X) (predict x r β T)

def terminal (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) (U : Ω) :=
  Finset.univ.sup' Finset.univ_nonempty (fun ε ↦ oneSign β x r R c b τ ε U)

theorem dominates (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) (ε : Fin n → Bool) (U : Ω) :
    oneSign β x r R c b τ ε U ≤ terminal β x r R c b τ U :=
  Finset.le_sup' (fun a ↦ oneSign β x r R c b τ a U) (Finset.mem_univ ε)

theorem terminal_nonneg (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) (U : Ω) : 0 ≤ terminal β x r R c b τ U :=
  le_trans (show 0 ≤ oneSign β x r R c b τ (fun _ ↦ false) U from excess_nonneg _ _ _)
    (dominates β x r R c b τ _ U)

theorem ordinary_pos (β : ℝ) {T : Ω → ℝ} (ct : Continuous T) (pt : ∀ U, 0 < T U) :
    0 < P₀ β N T := by
  have cw := continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β («N» := N)
  exact div_pos (positive_mean (cw.mul ct) (fun U ↦ mul_pos (wilsonBoltzmann4D_pos χ β U) (pt U)))
    (wilsonPartition4D_pos G₂ (continuous_charPlaq G₂ su2FundRep) β N)

theorem terminal_cont (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) : Continuous (terminal β x r R c b τ) := by
  refine Continuous.finset_sup'_apply (f := oneSign β x r R c b τ) Finset.univ_nonempty ?_
  intro ε _
  let T := fun U ↦ Real.exp (source β R c b ε x U)
  let X := site β R c b ε x
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have hp : ∀ U, 0 < T U := fun _ ↦ Real.exp_pos _
  let u := fun U ↦ predict x r β T U / P₀ β N T - 1
  let v := fun U ↦ predict x r β X U - P₀ β N X - u U
  have cu : Continuous u := ((predict_cont x r β ct).div_const _).sub continuous_const
  have cv : Continuous v :=
    ((predict_cont x r β (site_cont β R c b ε x)).sub continuous_const).sub cu
  have hn (U) : 2 + u U ≠ 0 := by
    unfold u
    linarith only [div_pos (predict_pos x r β ct hp U) (ordinary_pos β ct hp)]
  exact ((((cu.pow 2).add (cv.pow 2)).div (continuous_const.add cu) hn).sub
    continuous_const).max continuous_const

theorem terminal_belt (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) : onBelt x r (terminal β x r R c b τ) := by
  intro U V ha
  have he (f : Ω → ℝ) : predict x r β f U = predict x r β f V :=
    predict_belt x r β f U V ha
  simp only [terminal, oneSign, payment, he]

set_option maxHeartbeats 1600000 in
-- Expand the finite sign maximum and both physical currents in the stopped estimate.
/-- All signs use one event for a stopped filtration. The identification
of the incoming kernel with the ordinary conditional forecast is explicit.
The conclusion quantifies over all trials, including Haar-null arguments. -/
theorem one_event (β : ℝ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ)
    (b : Fin n → Bool) (τ : ℝ) (hM : 2 ≤ M) (hb : 0 ≤ β) (hr : R / 2 + 2 ≤ r)
    (ht : 0 < τ) (hs : τ ≤ 1 / 32)
    {A : Type*} [m₀ : MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (read : A → Ω) (hi : Integrable (terminal β x r R c b τ ∘ read) μ)
    {F : ℕ → MeasurableSpace A} (hF : Monotone F) (hm : ∀ i, F i ≤ m₀) (k : ℕ) :
    let Z := terminal β x r R c b τ
    ∃ E : Set A, μ.real E ≤ Real.exp (24 * β) * (∫ a, Z (read a) ∂μ) / τ ^ 2 ∧
    ∀ a ∉ E, ∀ i < k, ∀ (h' : L → Option G₂) (e' : L), h' e' = none →
      clearBelt x r h' → ¬near x (r+2) e'.1 →
      parent β h' Z / parent β h' (fun _ ↦ 1) = (μ[Z ∘ read | F i]) a →
      ∀ (ε : Fin n → Bool) (z' : G₂),
      let X := site β R c b ε x
      let T := fun U ↦ Real.exp (source β R c b ε x U)
      let u := mass β h' e' (fun _ ↦ 1) z'
      let v := mass β h' e' T z'
      let g := mass β h' e' X z'
      let du := flux β h' e' (fun _ ↦ 1) z'
      let dv := flux β h' e' T z'
      let dg := flux β h' e' X z'
      (∑ j, (likeCurrent u v (du j) (dv j) / (u^2*v))^2) ≤ 3*(96*β*τ)^2 ∧
      (∑ j, (signedCurrent u v g (du j) (dv j) (dg j) / (u^2*v))^2) ≤ 3*(96*β*τ)^2 := by
  intro Z
  let t := τ ^ 2 / Real.exp (24 * β)
  have tp : 0 < t := by unfold t; positivity
  have nn : ∀ a, 0 ≤ (Z ∘ read) a := fun a ↦ terminal_nonneg β x r R c b τ (read a)
  have hu := Aperanton.LocalSignedEvidenceInTheNormalizedWilsonChild4D.ordinary_max
    μ hi nn hF hm tp k
  refine ⟨_, hu.trans_eq ?_, ?_⟩
  · change (∫ a, Z (read a) ∂μ) / t = _
    unfold t
    field_simp
  intro a ha i hk h' e' hf hc he hq ε z'
  have hm' : parent β h' Z / parent β h' (fun _ ↦ 1) ≤ t := by
    rw [hq]
    exact le_of_not_gt fun hh ↦ ha ⟨i,hk,hh.le⟩
  have ct := Real.continuous_exp.comp (source_cont β R c b ε x)
  exact incoming β h' e' z' hM hb hf x r R hr hc he c b ε
    (m := P₀ β N (site β R c b ε x)) ht hs (ordinary_pos β ct (fun _ ↦ Real.exp_pos _))
    (terminal_cont β x r R c b τ) (terminal_nonneg β x r R c b τ)
    (terminal_belt β x r R c b τ) (dominates β x r R c b τ ε) hm'

end Terminal

end
end Aperanton.BothWilsonCurrentsFromOneOrdinaryIncomingExcess4D
