import Aperanton.TheSignedExteriorResponseAtTheInnerWilsonWallWithBothAssignments4D

/-!
# Full tilt interval for the length of the fifth signed clean Wilson pass

We estimate the entropy integral with its time weight before taking a
square root. Each pass retains its initial centre, its latent mask and
the original predictive density at every pin. The unweighted integral
of the square on the short initial interval remains a separate problem.
-/

namespace Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
open Aperanton.WilsonRingLoss4D
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)

/-- Relative entropy against the ordinary first assignment at the same pin. -/
def relative (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (t : ℝ) :=
  t * average β t Y u Y - Real.log (parent β u (PinnedHeadTest4D.tilt Y t))
    + Real.log (∫ V, base β u V ∂π₀)

theorem entropy_deriv (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (t : ℝ) : HasDerivAt (relative β Y u) (t * remaining β t Y u) t := by
  have hp := ((partition_deriv β u hc t).log (denominator_pos β t hc u).ne')
  have ht := (((hasDerivAt_id' t).mul (mean_deriv β u hc t)).sub hp).add_const
    (Real.log (∫ V, base β u V ∂π₀))
  convert ht using 1
  · rfl
  unfold average meanAt
  ring

theorem entropy_integral (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) :
    (∫ t in (0:ℝ)..1, t * remaining β t Y u) = relative β Y u 1 := by
  have hi := (continuous_id'.mul (remaining_cont β hc u)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ entropy_deriv β hc u t) hi]
  have he : parent β u (PinnedHeadTest4D.tilt Y 0) = ∫ V, base β u V ∂π₀ := by
    simp only [parent,PinnedHeadTest4D.tilt,zero_mul,Real.exp_zero,mul_one]
    rfl
  simp [relative,he]

theorem full_entropy {β : ℝ} (hb : 1 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) (hM : R / 2 < M) (hr : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    (∫ t in (0:ℝ)..1, t * remaining β t Y u) ≤ cost c * β * (R:ℝ)^4 := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  rw [entropy_integral β hc u]
  obtain ⟨U,_,hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc.comp (pin_field u)).continuousOn
  have hp : average β 1 Y u Y ≤ Y (fill u U) := by
    have hz := denominator_pos β 1 hc u
    unfold average meanAt
    rw [div_le_iff₀ hz]
    let P := fill u
    have cp : Continuous P := pin_field u
    let w := fun V ↦ wilsonBoltzmann4D χ β (P V) * PinnedHeadTest4D.tilt Y 1 (P V)
    have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (PinnedHeadTest4D.tilt_cont 1 hc)).comp cp
    have hh : parent β u (fun V ↦ PinnedHeadTest4D.tilt Y 1 V * Y V) = ∫ V, w V * Y (P V) ∂π₀ := by
      simp only [w, P, parent, mul_assoc]
      rfl
    rw [hh]
    change _ ≤ Y (fill u U) * ∫ V, w V ∂π₀
    rw [← integral_const_mul]
    refine integral_mono (integrable_cont (cw.mul (hc.comp cp)))
      ((integrable_cont cw).const_mul _) fun V ↦ ?_
    rw [mul_comm (Y (fill u U))]
    exact mul_le_mul_of_nonneg_left (hmax (Set.mem_univ _))
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le)
  let H := 4608 * |(c b)⁻¹| * (R:ℝ)^4 + 48*β*(free x R).card
  let w := fun V ↦ base β u V * PinnedHeadTest4D.tilt Y 1 (fill u V)
  have hw : Integrable w π₀ :=
    integrable_cont ((base_cont β u).mul ((PinnedHeadTest4D.tilt_cont 1 hc).comp (pin_field u)))
  have hh := (tilted_tube_lower hb zero_le_one hu hc U (H := H) (fun _ hv' ↦
    origin_change (zero_le_one.trans hb) hR hM c b σ x hu hv (Real.exp_pos _) hr hv')).trans
    (setIntegral_le_integral hw (ae_of_all _ fun V ↦
      (mul_pos (wilsonBoltzmann4D_pos χ β (fill u V)) (Real.exp_pos (1 * Y (fill u V)))).le))
  have hz := Real.log_le_log (mul_pos (base_pos β u) (Real.exp_pos _)) hh
  rw [Real.log_mul (base_pos β u).ne' (Real.exp_pos _).ne',Real.log_exp] at hz
  have h₁ : relative β Y u 1 ≤ 442*β*(free x R).card + H := by
    unfold relative
    change 1 * _ - Real.log (∫ V, w V ∂π₀) + _ ≤ _
    linarith only [hz,hp]
  have h₂ : ((free x R).card:ℝ) ≤ 10368 * (R:ℝ)^4 := by exact_mod_cast free_card x hR
  have h₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by
    cases b <;> simp
  have h₄ := mul_le_mul_of_nonneg_right
    (h₃.trans (le_mul_of_one_le_right (by positivity) hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  refine h₁.trans ?_
  unfold H cost
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb)]

def floorTime (β : ℝ) := Real.exp (-6 * β)

theorem early_budget {β : ℝ} (hb : 1 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) (hr : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) :
    floorTime β * scalePrice β R c ≤ cost c * β * (R:ℝ)^4 := by
  let A := |(c false)⁻¹| + |(c true)⁻¹|
  have h : 0 ≤ A := by unfold A; positivity
  have h₀ := zero_le_one.trans hb
  have hd : floorTime β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha : (R:ℝ) * floorTime β ≤ β := hr.trans hb
  have hb' : floorTime β ≤ (R:ℝ) := hd.trans (by exact_mod_cast hR)
  unfold scalePrice cost
  rw [abs_of_nonneg h₀]
  change _ * (1024 * A * _ + _) ≤ (4608 * A + _) * _ * _
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ A * (R:ℝ)^4),
    mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ β * (R:ℝ)^3),
    show 0 ≤ A * β * (R:ℝ)^4 by positivity, show 0 ≤ β * (R:ℝ)^4 by positivity]

theorem weighted_budget {β : ℝ} (hb : 1 ≤ β)
    {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M) (hd : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    (∫ t in (0:ℝ)..1, (t + floorTime β) * remaining β t Y u) ≤
      2 * cost c * β * (R:ℝ)^4 := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hi := remaining_cont β hc u
  have hh := held_pressure β hc u (one_range β hr hM c b σ x hu hv)
  have hf := (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ floorTime β from (Real.exp_pos _).le)).trans (early_budget hb (by omega) hd c)
  have hi₁ : IntervalIntegrable (fun t ↦ t * remaining β t Y u) MeasureTheory.volume 0 1 :=
    (continuous_id'.mul hi).intervalIntegrable 0 1
  have hi₂ := (hi.intervalIntegrable (μ := MeasureTheory.volume) 0 1).const_mul (floorTime β)
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul]
  have he := full_entropy hb (by omega) hM hd c b σ x hu hv
  change (∫ t in (0:ℝ)..1, t * remaining β t Y u) ≤ _ at he
  linarith only [he,hf]

theorem log_budget {β : ℝ} (hb : 1 ≤ β) :
    IntervalIntegrable (fun t ↦ 1 / (t + floorTime β)) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, 1 / (t + floorTime β)) ≤ 7 * β := by
  have hd : 0 < floorTime β := Real.exp_pos _
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : 0 < t + floorTime β := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact add_pos_of_nonneg_of_pos ht.1 hd
  have hi : ContinuousOn (fun t ↦ 1 / (t + floorTime β)) (Set.uIcc (0:ℝ) 1) :=
    continuousOn_const.div (continuous_id'.add continuous_const).continuousOn
      (fun t ht ↦ (hp t ht).ne')
  have hj := hi.intervalIntegrable (μ := MeasureTheory.volume)
  refine ⟨hj,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ ((hasDerivAt_id' t).add_const (floorTime β)).log (hp t ht).ne') hj,zero_add]
  have ht : Real.log (floorTime β) = -6 * β := Real.log_exp _
  have he : floorTime β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith only [ht,he,hb,Real.log_le_sub_one_of_pos (show 0 < 1 + floorTime β by positivity)]

theorem speed_bound {A V s r : ℝ} (hv : 0 ≤ V) (ha : A ≤ 4 * V)
    (hs : 0 < s) (hr : 0 < r) :
    Real.sqrt A ≤ s * V / r^2 + r^2 * (1 / s) := by
  refine (Real.sqrt_le_sqrt ha).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  field_simp
  nlinarith only [sq_nonneg (s * Real.sqrt V - r^2),
    congrArg (fun x ↦ s^2 * x) (Real.sq_sqrt hv)]

/-- Three prices on the same interpolation. The unweighted square starts
at start β squared. The forward weighted square and the norm both start
at zero. -/
def charges (β q : ℝ) (F : ℝ → ℝ) (ε : ℝ) : Prop :=
  q^4 * (∫ s in (0:ℝ)..1, (1-s) * F (1-s)) ≤ ε ∧
  q^2 * (∫ s in (0:ℝ)..1, Real.sqrt (F (1-s))) ≤ ε ∧
  q^4 * (∫ t in start β ^ 2..1, F t) ≤ ε

theorem speed_integral {β r C : ℝ} (hb : 1 ≤ β) (hr : 0 < r)
    {V F : ℝ → ℝ} (hc : Continuous V) (hv : ∀ t, 0 ≤ V t)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1) (h : ∀ t, F t ≤ 4 * V t)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * V t) ≤ 2 * C * β * r ^ 4) :
    (∫ t in (0:ℝ)..1, Real.sqrt (F t)) ≤ (2*C + 7)*β*r^2 := by
  have hi : IntervalIntegrable (fun t ↦ Real.sqrt (F t)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff] at hf ⊢
    have hj := ((continuous_const (y := (4:ℝ))).mul hc).sqrt.intervalIntegrable
      (μ := MeasureTheory.volume) 0 1
    rw [intervalIntegrable_iff] at hj
    exact hj.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (h t))
  have hj := ((continuous_id'.add (continuous_const (y := floorTime β))).mul hc).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have hk := (log_budget hb).1
  have hh := intervalIntegral.integral_mono_on zero_le_one hi
    ((hj.div_const (r^2)).add (hk.const_mul (r^2)))
    (fun t ht ↦ speed_bound (hv t) (h t)
      (add_pos_of_nonneg_of_pos ht.1 (show 0 < floorTime β from Real.exp_pos _)) hr)
  rw [intervalIntegral.integral_add (hj.div_const _) (hk.const_mul _),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at hh
  refine hh.trans ((add_le_add (div_le_div_of_nonneg_right hw (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (log_budget hb).2 (sq_nonneg _))).trans_eq ?_)
  field_simp

theorem weighted_integral {F V : ℝ → ℝ} {β : ℝ} (hc : Continuous V) (hv : ∀ t, 0 ≤ V t)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1) (h : ∀ t, F t ≤ 4 * V t) :
    (∫ t in (0:ℝ)..1, t * F t) ≤ 4 * ∫ t in (0:ℝ)..1, (t + floorTime β) * V t := by
  have hj := ((continuous_id'.add (continuous_const (y := floorTime β))).mul hc).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (hf.continuousOn_mul continuous_id'.continuousOn) (hj.const_mul _) ?_
  intro t ht
  have hd : 0 ≤ floorTime β := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (h t) ht.1,mul_nonneg hd (hv t)]

theorem shortened {β q r : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) (hr : 0 < r)
    (hp : q * r ≤ start β) (c : Bool → ℝ)
    {V F : ℝ → ℝ} (hc : Continuous V) (hv : ∀ t, 0 ≤ V t)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1) (h : ∀ t, F t ≤ 4 * V t)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * V t) ≤ 2 * cost c * β * r ^ 4) :
    q^4 * (∫ t in start β ^ 2..1, F t) ≤ 1000 * (8 * cost c + 7) * start β := by
  have hb₀ := zero_le_one.trans hb
  obtain ⟨hs,hs'⟩ := start_mem hb₀
  have hk : start β ^ 2 ≤ 1 := pow_le_one₀ hs.le hs'
  have hi : IntervalIntegrable (fun t ↦ (t + floorTime β) * V t) MeasureTheory.volume 0 1 :=
    ((continuous_id'.add (continuous_const (y := floorTime β))).mul hc).intervalIntegrable 0 1
  have hz : 0 < floorTime β := Real.exp_pos _
  have hsub := intervalIntegral.integral_mono_interval (sq_nonneg (start β)) hk le_rfl
    (f := fun t ↦ (t + floorTime β) * V t)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht ↦
      mul_nonneg (add_nonneg ht.1.le hz.le) (hv t))) hi
  have hm := intervalIntegral.integral_mono_on hk
    ((late_mono hf (sq_nonneg _) hk).const_mul (start β ^ 2))
    ((late_mono hi (sq_nonneg _) hk).const_mul 4) (fun t ht ↦
      (mul_le_mul_of_nonneg_left (h t) (sq_nonneg (start β))).trans
        (by
          have hh : start β ^ 2 ≤ t + floorTime β := by linarith only [ht.1,hz]
          linarith only [mul_le_mul_of_nonneg_right hh (hv t)]))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  have hc₀ := cost_pos c
  have he : β * start β ≤ 1000 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β/1000)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_left (hsub.trans hw) (by norm_num))) (pow_nonneg hq 4)).trans ?_
  calc
    _ = 8 * cost c * β * (q*r)^4 := by ring
    _ ≤ 8 * cost c * β * (start β)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hq hr.le) hp _) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left he
        (show 0 ≤ cost c * start β ^ 3 by positivity), show 0 ≤ start β ^ 3 by positivity]

def chargeCost (c : Bool → ℝ) := 1000 * (8 * cost c + 7)

theorem scaled {β q r : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) (hr : 0 < r)
    (hp : q * r ≤ start β) (c : Bool → ℝ)
    {V F : ℝ → ℝ} (hc : Continuous V) (hv : ∀ t, 0 ≤ V t)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1) (h : ∀ t, F t ≤ 4 * V t)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * V t) ≤ 2 * cost c * β * r ^ 4) :
    charges β q F (chargeCost c * start β) := by
  have hb₀ := zero_le_one.trans hb
  obtain ⟨ht,ht'⟩ := start_mem hb₀
  have hc₀ := cost_pos c
  have he : β * start β ≤ 1000 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β/1000)]
  have hd : (q*r)^2 ≤ start β ^ 2 := pow_le_pow_left₀ (by positivity) hp _
  have hp' : β * (q*r)^2 ≤ 1000 * start β := by
    refine (mul_le_mul_of_nonneg_left hd hb₀).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he ht.le
  have hm : β * (q*r)^4 ≤ 1000 * start β :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (hp.trans ht')
      (show (2:ℕ) ≤ 4 by decide)) hb₀).trans hp'
  have hl := speed_integral hb hr hc hv hf h hw
  have hw' := (weighted_integral hc hv hf h).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  unfold charges chargeCost
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ t * F t),
    intervalIntegral.integral_comp_sub_left (f := fun t ↦ Real.sqrt (F t)),sub_self,sub_zero]
  constructor
  · refine (mul_le_mul_of_nonneg_left hw' (pow_nonneg hq 4)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hm hc₀.le, ht.le]
  constructor
  · refine (mul_le_mul_of_nonneg_left hl (pow_nonneg hq 2)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2 * cost c + 7 by positivity),
      mul_nonneg hc₀.le ht.le]
  exact shortened hb hq hr hp c hc hv hf h hw


/-- Keep the pointwise signed comparison from the order proof, before
integrating the separate passes. There is no change of centre at a read. -/
theorem pointwise (r : ℝ) (hr : 0 < r) :
    ∃ (D : ℕ) (K : ℝ), 0 < D ∧ 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * D < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), 128 ≤ R → R / 2 < m →
    ∀ (z : Site4D (cube4 m)) (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G),
    throughRadius z (4 * R / 5) u → throughRadius z (4 * R / 5) v →
    (∀ j, x j = z ∨ 4 * R < torusInfDist m (x j) z) →
    ∀ (k : ℕ), k * D ≤ R / 32 →
    ∀ (E : ℕ → List (Link4D (cube4 m))),
    (∀ i ≤ k, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair z R D i) →
    let Y := mixed β (source β R c b σ x) u v
    let q := K * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    (∀ i ≤ k, admissibleOrder (E i) u (nearPair z R D i)) ∧
    ∀ i < k, ∀ t : ℝ,
      |wallEnergy β t Y u (nearPair z R D i) - runCost β Y u (1/10) true (E i) u t| ≤
        r * runCost β Y u (1/10) true (E i) u t +
        r * q * wallEnergy β t Y u (nearPair z R D (i+1)) := by
  obtain ⟨d,K,hK,ht⟩ := paired_costs
  let D := d + 1
  refine ⟨D, (1 + 1/r) * 10368 * K / r, Nat.succ_pos _, by positivity,?_⟩
  intro m _ hm hd β hβ R hR₀ hR z n c b σ x u v hu hv hx k hk E he Y q
  let P := skin z (4 * R / 5) ∪ skin z (4 * R / 5 + 1)
  have hmul (i) (hi : i ≤ k) := (Nat.mul_le_mul_right D hi).trans hk
  have hf (i) (hi : i ≤ k) :
      admissibleOrder (E i) u (nearPair z R D i) ∧
      ∀ l ∈ nearPair z R D i, l ∈ E i := by
    obtain ⟨hn,h⟩ := he i hi
    refine ⟨⟨hn,?_⟩, fun l ↦ (h l).mpr⟩
    intro l hl
    have he' := (h l).mp hl
    have hm' := (Finset.mem_filter.mp he').2
    unfold radius Nat.dist at hm'
    have := hmul i hi
    exact ⟨(hu l).mpr (by omega), he'⟩
  have hq : 0 ≤ q := by unfold q; positivity
  have hb := ht m hm (by unfold D at hd; omega) β hβ R hR n c b σ x u v P
    (outer_cover hu hv) k E (nearPair z R D) (insidePair z R D) (throughPair z R D)
    r q hr hq hf
  have hs (i) (hi : i < k) : (nearPair z R D i).card ≤ 10368 * R^3 := by
    refine (pair_count z R D i (hmul i hi.le)).trans ?_
    calc
      _ ≤ 384 * (3 * R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have hj := fun i (hi : i < k) ↦ pair_buffer hR₀ (hmul (i + 1) hi) hu hv
  have hi (i) (hi : i < k) : nearPair z R D i ⊆ insidePair z R D i := by
    intro e he'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(Finset.mem_filter.mp he').2,Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hh (i) (hi : i < k) (e) (he' : e ∈ nearPair z R D i) (l)
      (hl : BallLink e.1 d l) : l ∈ insidePair z R D i ∧ u l = none := by
    have hm' := patch_in_pair (show d < D from Nat.lt_succ_self _) z he' hl
    exact ⟨hm',((hj i hi).2 l hm').1⟩
  have hprice (i) (hi : i < k) :
      (1 + 1 / r) * ((nearPair z R D i).card * (K * Real.exp (-(β * (53899 / 2500))))) ≤ r * q := by
    have hcast : ((nearPair z R D i).card : ℝ) ≤ 10368 * (R:ℝ)^3 := by exact_mod_cast hs i hi
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ K * Real.exp (-(β * (53899 / 2500)))))
      (by positivity : 0 ≤ 1 + 1 / r)).trans_eq ?_
    unfold q
    field_simp
  refine ⟨fun i h ↦ (hf i h).1,?_⟩
  intro j hj' t
  have hw := (hb fun i h ↦ ⟨(pair_screen z R D i).1, hi i h, (pair_screen z R D i).2,
    (hj i h).1, fun l hl j ↦ ((hj i h).2 l hl).2 _ (hx j), hh i h, hprice i h⟩).1 j hj' (1-t)
  simpa only [sub_sub_cancel] using hw

theorem four_steps {q V : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hv : 0 ≤ V)
    {W F : ℕ → ℝ} (hw : ∀ i ≤ 5, 0 ≤ W i ∧ W i ≤ V)
    (hs : ∀ i < 5, |W i - F i| ≤ 1 / 5 * F i + 1 / 5 * q * W (i + 1)) :
    F 4 ≤ 4 * V ∧
      W 0 ≤ (∑ i ∈ Finset.range 4, q^i * (6/5 * F i)) + q^4 * V := by
  have hm : q * W 5 ≤ V :=
    (mul_le_of_le_one_left (hw 5 le_rfl).1 hq₁).trans (hw 5 le_rfl).2
  have hh (i) (hi : i < 5) : W i ≤ 6/5 * F i + q * W (i+1) := by
    linarith only [(abs_le.mp (hs i hi)).2, mul_nonneg hq (hw (i+1) hi).1]
  have hpre (j : ℕ) (hj : j ≤ 4) :
      W 0 ≤ (∑ i ∈ Finset.range j, q^i * (6/5 * F i)) + q^j * W j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,pow_succ]
      exact (ih (by omega)).trans (by
        linarith only [mul_le_mul_of_nonneg_left (hh j (by omega)) (pow_nonneg hq j)])
  refine ⟨?_, (hpre 4 le_rfl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hw 4 (by decide)).2 (pow_nonneg hq _)))⟩
  have h₁ := (abs_le.mp (hs 4 (by decide))).1
  norm_num at h₁
  linarith only [h₁,hm,hv,(hw 4 (by decide)).2]

def firstFour (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (E : ℕ → List L) (t : ℝ) :=
  ∑ i ∈ Finset.range 4, q^i * (6/5 * runCost β Y u (1/10) true (E i) u t)

def shortfall (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (E : ℕ → List L)
    (T : Finset L) (t : ℝ) :=
  max 0 (wallEnergy β t Y u T - firstFour β q Y u E t)

theorem wall_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) {es : List L} {T : Finset L}
    (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es) :
    IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume 0 1 := by
  have he := funext (fun t ↦ pass_energy β t hc u (1/10) ho hv ht)
  rw [← he]
  exact (time_integrable β hc u (1/10) ho hv true).add (time_integrable β hc u (1/10) ho hv false)

theorem shortfall_time (β q : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) {E : ℕ → List L} {T : ℕ → Finset L}
    (hv : ∀ i ≤ 5, admissibleOrder (E i) u (T i)) (ht : ∀ l ∈ T 0, l ∈ E 0) :
    IntervalIntegrable (shortfall β q Y u E (T 0)) MeasureTheory.volume 0 1 := by
  have hm : IntervalIntegrable (firstFour β q Y u E) MeasureTheory.volume 0 1 := by
    let F := fun (i : ℕ) (t : ℝ) ↦ q^i * (6/5 * runCost β Y u (1/10) true (E i) u t)
    rw [show firstFour β q Y u E = ∑ i ∈ Finset.range 4, F i by ext; simp [firstFour,F]]
    refine IntervalIntegrable.sum _ (fun i hi ↦ ?_)
    have h₁ := Finset.mem_range.mp hi
    exact ((time_integrable β hc u (1/10) ho (hv i (by omega)) true).const_mul _).const_mul _
  have hw := wall_time β hc u ho (hv 0 (by decide)) ht
  have hj := hw.sub hm
  rw [intervalIntegrable_iff] at hj ⊢
  exact Integrable.sup (integrableOn_const measure_Ioc_lt_top.ne (C := (0:ℝ))) hj

theorem scaled_residual {β q r : ℝ} (hb : 1 ≤ β) (hq : 0 < q) (hr : 0 < r)
    (hp : q * r ≤ start β) (c : Bool → ℝ)
    {V F : ℝ → ℝ} (hc : Continuous V) (hv : ∀ t, 0 ≤ V t)
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1) (h : ∀ t, F t ≤ q ^ 4 * V t)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * V t) ≤ 2 * cost c * β * r ^ 4) :
    charges β 1 F (chargeCost c * start β) := by
  have hn (t) := mul_nonneg (pow_nonneg hq.le 4) (hv t)
  refine scaled hb zero_le_one (mul_pos hq hr) (by rw [one_mul]; exact hp) c
    (V := fun t ↦ q^4 * V t) (continuous_const.mul hc) hn hf
    (fun t ↦ (h t).trans (le_mul_of_one_le_left (hn t) (by norm_num))) ?_
  simp_rw [mul_left_comm (_ + _) (q^4)]
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hw (pow_nonneg hq.le 4)).trans_eq ?_
  ring

set_option maxHeartbeats 900000 in
-- Apply the estimate to the original retained pass and the positive
-- shortfall simultaneously. The common curvature budget is used as a
-- majorant, with no orthogonality assumption between passes.
theorem one_center {β q : ℝ} (hb : 1 ≤ β) (hq : 0 < q)
    {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M) (hd : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (hp : q * R ≤ start β) (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} (hc : Continuous Y)
    {A : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) A)
    {E : ℕ → List L} {T : ℕ → Finset L}
    (ho : ∀ i ≤ 5, admissibleOrder (E i) u (T i)) (he : ∀ i ≤ 5, ∀ l ∈ T i, l ∈ E i)
    (hs : ∀ i < 5, ∀ t : ℝ,
      |wallEnergy β t Y u (T i) - runCost β Y u (1/10) true (E i) u t| ≤
        1/5 * runCost β Y u (1/10) true (E i) u t + 1/5 * q * wallEnergy β t Y u (T (i+1))) :
    let a := chargeCost c * start β
    charges β q (runCost β Y u (1/10) true (E 4) u) a ∧
    charges β q (fun t ↦ wallEnergy β t Y u (T 4)) a ∧
    charges β 1 (shortfall β q Y u E (T 0)) a := by
  intro a
  have h₀ : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have h₁ := zero_lt_one.trans_le h₀
  have hq₁ : q ≤ 1 := (le_mul_of_one_le_right hq.le h₀).trans
    (hp.trans (start_mem (zero_le_one.trans hb)).2)
  let V := fun t ↦ remaining β t Y u
  have nn (t : ℝ) : 0 ≤ V t := remaining_nonneg β t hc u
  have hw : (∫ t in (0:ℝ)..1, (t + floorTime β) * V t) ≤ 2 * cost c * β * (R:ℝ)^4 := by
    have hz : Continuous (origin β R c b σ x u v) :=
      mixed_cont β (source_cont _ _ _ _ _ _) u v
    simp_rw [V,hh.variance β _ hc hz]
    exact weighted_budget hb hr hM hd c b σ x hu hv
  have cv : Continuous V := remaining_cont β hc u
  obtain ⟨H,hH⟩ := isCompact_range hc |>.isBounded.exists_norm_le
  have hy (U W : Ω) : |Y U - Y W| ≤ H + H := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hH _ (Set.mem_range_self U))
      (hH _ (Set.mem_range_self W)))
  have hW (t : ℝ) (i : ℕ) (hi : i ≤ 5) :
      0 ≤ wallEnergy β t Y u (T i) ∧ wallEnergy β t Y u (T i) ≤ V t :=
    ⟨wall_nonneg β t hc u _,wall_le β t hc u (1/10) hy (ho i hi) (he i hi)⟩
  have ht (t : ℝ) := four_steps hq.le hq₁ (nn t) (hW t)
    (F := fun i ↦ runCost β Y u (1/10) true (E i) u t) (fun i hi ↦ hs i hi t)
  have hf := time_integrable β hc u (1/10) hy (ho 4 (by decide)) true
  have hj := wall_time β hc u hy (ho 4 (by decide)) (he 4 (by decide))
  have hk := shortfall_time β q hc u hy ho (he 0 (by decide))
  refine ⟨scaled hb hq.le h₁ hp c cv nn hf (fun t ↦ (ht t).1) hw,
    scaled hb hq.le h₁ hp c cv nn hj (fun t ↦
      (hW t 4 (by decide)).2.trans (le_mul_of_one_le_left (nn t) (by norm_num))) hw,
    scaled_residual hb hq h₁ hp c cv nn hk (fun t ↦ ?_) hw⟩
  exact max_le (mul_nonneg (pow_nonneg hq.le _) (nn t))
    (sub_le_iff_le_add'.mpr (ht t).2)

/-- Compare the candidate time split with the cost of using the entire
pressure. This is a lower bound on these particular upper estimates
for every positive cut, including a cut clipped to a shorter interval.
It gives no lower bound on the projected response. -/
theorem split_floor {β q a : ℝ} (hb : 1 ≤ β) (ha : 0 < a)
    {R : ℕ} (hr : 1 ≤ R) (c : Bool → ℝ) :
    let H := scalePrice β R c
    let B := cost c * β * (R:ℝ)^4
    4 * q^4 * H ≤ 8 * q^4 * H * (R:ℝ)^2 ∧
    8 * q^4 * H * (R:ℝ)^2 ≤ a * (4 * q^4 * H^2) + (4 * q^4 * B) / a := by
  intro H B
  have h₀ : 0 ≤ H := by unfold H scalePrice; positivity
  have hc : 1 ≤ cost c := by
    unfold cost
    linarith only [abs_nonneg (c false)⁻¹,abs_nonneg (c true)⁻¹]
  have h₁ : (R:ℝ)^4 ≤ B :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc hb)
  have h₂ : 1 ≤ (R:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ q^4 * H by positivity), show 0 ≤ q^4 * H by positivity]
  rw [← sub_le_iff_le_add',le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ q^4 by positivity),
    mul_nonneg (show 0 ≤ q^4 by positivity) (sq_nonneg (a * H - (R:ℝ)^2))]

theorem last_power {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) {R : ℕ}
    (hr : 128 ≤ R) (hp : q * R ≤ start β) (c : Bool → ℝ) :
    q^5 * scalePrice β R c ≤ chargeCost c * start β := by
  have h₀ := zero_le_one.trans hb
  have ha : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  obtain ⟨hs,hs'⟩ := start_mem h₀
  have hq₀ : q ≤ 1 := (le_mul_of_one_le_right hq ha).trans (hp.trans hs')
  have hsβ : β * start β ≤ 1000 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β/1000)]
  let A := |(c false)⁻¹| + |(c true)⁻¹|
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : (q * R)^5 ≤ start β :=
    (pow_le_of_le_one (by positivity) (hp.trans hs') (by decide : (5:ℕ) ≠ 0)).trans hp
  have h₂ : q^2 * β * (q * R)^3 ≤ 1000 * start β := by
    calc
      _ ≤ 1 * β * (start β)^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq₀) h₀)
          (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by positivity)
      _ = (β * start β) * start β * start β := by ring
      _ ≤ 1000 * 1 * start β :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsβ hs' hs.le (by norm_num)) hs.le
      _ = _ := by ring
  unfold scalePrice chargeCost cost
  rw [abs_of_nonneg h₀]
  change q^5 * (1024 * A * _ + _) ≤ 1000 * (8 * (4608 * A + _) + 7) * _
  linarith only [mul_le_mul_of_nonneg_left h₁ hA,h₂,mul_nonneg hA hs.le,hs.le]

/-- The mask can use any of the latent links. The centre stays at u
even when the trial is made at a descendant pin. -/
theorem pinned_bound (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} {A : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) A)
    (h : L → Option G) (hs : shiftOn h Y (origin β R c b σ x u v) A) (B : Set Ω) :
    |average β t Y h (B.indicator (fun U ↦ Y U - average β t Y u Y))| ≤ scalePrice β R c := by
  let Z := origin β R c b σ x u v
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) u v
  rw [hs.masked hh β t hz B]
  refine mean_bound β h (tilt_cont t hz) (fun _ ↦ Real.exp_pos _) ?_
  intro U
  have h₀ := held_center_cost β u (tilt_cont t hz) (fun _ ↦ Real.exp_pos _) hz
    (one_range β hr hM c b σ x hu hv) U
  by_cases hU : U ∈ B
  · rw [Set.indicator_of_mem hU]
    exact h₀
  rw [Set.indicator_of_notMem hU,abs_zero]
  exact (abs_nonneg _).trans h₀

theorem observed_bound (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} {A : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) A)
    (T : Finset L) (V : Ω) :
    |wallSignal β t Y u T (fill u V)| ≤ scalePrice β R c := by
  let k := fasten T u (fill u V)
  have hs : shiftOn k Y (origin β R c b σ x u v) A := by
    intro W
    have eq : fill u (fill k W) = fill k W := by
      funext l
      by_cases hl : l ∈ T <;> cases he : u l <;> simp [fill,k,fasten,he,hl]
    simpa only [eq] using hh (fill k W)
  simpa only [wallSignal,redraw,k,Set.indicator_univ] using
    pinned_bound β t hr hM c b σ x hu hv hh k hs Set.univ

/-- The time interval is chosen from a deterministic square bound.
Its price uses its length, with no additional power of that length. -/
def initial (β p H : ℝ) := min (start β ^ 2) (start β / (1 + p * H^2))

theorem initial_mem (β H : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    0 < initial β p H ∧ initial β p H ≤ start β ^ 2 := by
  have h : 0 < start β := Real.exp_pos _
  exact ⟨lt_min (by positivity) (by positivity),min_le_left _ _⟩

theorem pay_initial {β p H : ℝ} (hb : 0 ≤ β) (hp : 0 ≤ p) {F : ℝ → ℝ}
    (hi : IntervalIntegrable F MeasureTheory.volume 0 1)
    (h : ∀ t, F t ≤ H ^ 2) :
    p * (∫ t in (0:ℝ)..initial β p H, F t) ≤ start β := by
  obtain ⟨hk,hk'⟩ := initial_mem β H hp
  obtain ⟨hs,hs'⟩ := start_mem hb
  have hj : IntervalIntegrable F MeasureTheory.volume 0 (initial β p H) := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hk.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (hk'.trans (pow_le_one₀ hs.le hs'))
  have hh := intervalIntegral.integral_mono_on hk.le hj
    (intervalIntegrable_const (c := H^2)) (fun t _ ↦ h t)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
  have hd : initial β p H * (1 + p * H^2) ≤ start β :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [hk,hd]

open Aperanton.WilsonInnerRecord4D (localHead innerEnergy shell inner_integrable edge_cont
  inner_bound integrated_cross edge_range)
def middleCost (β w a : ℝ) (R d : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) :=
  ∫ t in w..a,
    innerEnergy β t (localHead β R c b σ x) u v (shell x (3*R/5-d))

theorem middle_wall (β : ℝ) {w a : ℝ} (hw : 0 ≤ w) (ha : w ≤ a) (ha' : a ≤ 1)
    {R d : ℕ}
    (hr : 128 ≤ R) (hR : R / 2 < M) (hd : d ≤ R / 32) (c : Bool → ℝ) (b σ : Bool)
    (x : Λ) {u v : L → Option G} (hu : throughRadius x (4 * R / 5) u)
    (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    (∫ t in w..a, wallEnergy β t Y u (rim x R d)) ≤
      middleCost β w a R d c b σ x u v + 41472 * |β| * (R:ℝ)^3 := by
  intro Y
  let S := localHead β R c b σ x
  have hs : Continuous S := WilsonInnerRecord4D.head_cont _ _ _ _ _ _
  have hc : Continuous Y := mixed_cont β hs u v
  have ho := one_range β hr hR c b σ x hu hv
  let F := fun t ↦ wallEnergy β t Y u (rim x R d)
  have hv₀ := rim_order hr x hu hd
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    have h₁ : F = fun t ↦
        runCost β Y u (1/10) true (rim x R d).toList u t +
        runCost β Y u (1/10) false (rim x R d).toList u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv₀
        (fun _ h ↦ Finset.mem_toList.mpr h)).symm
    rw [h₁]
    exact (time_integrable β hc u _ ho hv₀ true).add (time_integrable β hc u _ ho hv₀ false)
  have hsub : Set.uIcc w a ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hw ha'
  have hj := (inner_integrable β hs u v (shell x (3*R/5-d))).mono_set hsub
  have hk := ((cov_cont β u hc (edge_cont β u v) MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) w a).const_mul 2
  have hh := intervalIntegral.integral_mono_on ha (hi.mono_set hsub) (hj.add hk)
    (fun t _ ↦ inner_bound β t hr hd c b σ x hu hv)
  rw [intervalIntegral.integral_add hj hk, intervalIntegral.integral_const_mul] at hh
  have hl := integrated_cross β hc (edge_cont β u v) u (a := w) (b := a) (edge_range β hr hR hu hv)
  refine hh.trans (add_le_add le_rfl ?_)
  linarith only [hl]

def begins (β q : ℝ) (R : ℕ) (c : Bool → ℝ) (i : ℕ) :=
  initial β (q^i) (2 * scalePrice β R c)

theorem split_time {β q : ℝ} (hb : 0 ≤ β) (hq : 0 ≤ q) (R : ℕ) (c : Bool → ℝ) (i : ℕ)
    {F : ℝ → ℝ} (hi : IntervalIntegrable F MeasureTheory.volume 0 1)
    (h : ∀ t, F t ≤ 4 * (scalePrice β R c) ^ 2) {a : ℝ} (ha : start β ^ 2 ≤ a) (ha' : a ≤ 1) :
    q^i * (∫ t in (0:ℝ)..a, F t) ≤
      q^i * (∫ t in begins β q R c i..a, F t) + start β := by
  have h₀ : 0 ≤ begins β q R c i ∧ begins β q R c i ≤ start β ^ 2 := by
    have h' := initial_mem β (2 * scalePrice β R c) (pow_nonneg hq i)
    exact ⟨h'.1.le,h'.2⟩
  have hw := h₀.2.trans ha
  have hj : IntervalIntegrable F MeasureTheory.volume 0 (begins β q R c i) := by
    apply hi.mono_set
    rw [Set.uIcc_of_le h₀.1,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (hw.trans ha')
  have hk : IntervalIntegrable F MeasureTheory.volume (begins β q R c i) a := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hw,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc h₀.1 ha'
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hk,mul_add,add_comm]
  exact add_le_add le_rfl (pay_initial (H := 2 * scalePrice β R c) hb (pow_nonneg hq i) hi
    (fun t ↦ by linarith only [h t]))

def tailClean (β q : ℝ) (R : ℕ) (c : Bool → ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (E : ℕ → List L) :=
  ∑ i ∈ Finset.range 3, q^i *
    ∫ t in begins β q R c i..1, runCost β Y u (1/10) true (E i) u t

theorem first_three {β q : ℝ} (hb : 0 ≤ β) (hq : 0 ≤ q) (R : ℕ) (c : Bool → ℝ)
    (Y : Ω → ℝ) (u : L → Option G) (E : ℕ → List L)
    (hi : ∀ i < 3, IntervalIntegrable (runCost β Y u (1 / 10) true (E i) u)
      MeasureTheory.volume 0 1)
    (h : ∀ i < 3, ∀ t, runCost β Y u (1 / 10) true (E i) u t ≤ 4 * (scalePrice β R c) ^ 2) :
    cleanPrice β q Y u 3 E ≤ tailClean β q R c Y u E + 3 * start β := by
  have hh := Finset.sum_le_sum (s := Finset.range 3) fun i hi' ↦
    split_time hb hq R c i (hi i (Finset.mem_range.mp hi')) (h i (Finset.mem_range.mp hi'))
      (pow_le_one₀ (start_mem hb).1.le (start_mem hb).2) (le_refl (1:ℝ))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  unfold cleanPrice SignedOrderWilson4D.total
  refine le_trans (b := ∑ i ∈ Finset.range 3, q^i *
    (∫ t in (0:ℝ)..1, runCost β Y u (1/10) true (E i) u t)) ?_ ?_
  · exact le_of_eq (Finset.sum_congr rfl (fun i _ ↦ by
      dsimp only
      rw [intervalIntegral.integral_comp_sub_left (f := runCost β Y u (1/10) true (E i) u),
        sub_self,sub_zero]))
  simpa only [Nat.cast_ofNat,tailClean] using hh

/-- Leave the first three clean passes on the intervals above begins. The two other
terms are normalized inner predictions with the mixed centre. -/
def due (β q : ℝ) (R D : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) (Y : Ω → ℝ) (E : ℕ → List L) :=
  tailClean β q R c Y u E +
    5/4 * q^3 * middleCost β (begins β q R c 3) 1 R (3*D) c b σ x u v +
    3/2 * q^4 * middleCost β (begins β q R c 4) (start β ^ 2) R (4*D) c b σ x u v

theorem clean_debit {q : ℝ} {F W Z : ℝ → ℝ}
    (hf : IntervalIntegrable F MeasureTheory.volume 0 1)
    (hw : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hz : IntervalIntegrable Z MeasureTheory.volume 0 1)
    (h : ∀ t, |W t - F t| ≤ 1 / 5 * F t + 1 / 5 * q * Z t) :
    (∫ t in (0:ℝ)..1, F t) ≤
      5/4 * (∫ t in (0:ℝ)..1, W t) + 1/4 * q * ∫ t in (0:ℝ)..1, Z t := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hw.const_mul _) (hz.const_mul _)]
  exact intervalIntegral.integral_mono_on zero_le_one hf
    ((hw.const_mul _).add (hz.const_mul _)) (fun t _ ↦ by linarith only [(abs_le.mp (h t)).1])

def errorCost (c : Bool → ℝ) := 2 * (82944006 + chargeCost c)

set_option maxHeartbeats 1100000 in
-- Integrate the last two retained costs on their own records, without
-- changing the mask into a predictable function.
theorem last_two {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) {R D : ℕ}
    (hr : 128 ≤ R) (hM : R / 2 < M) (hd : 4 * D ≤ R / 32)
    (hp : q * R ≤ start β) (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} (hc : Continuous Y)
    {A : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) A)
    {E : ℕ → List L}
    (ho : ∀ i ≤ 5, admissibleOrder (E i) u (nearPair x R D i))
    (he : ∀ i ≤ 5, ∀ l ∈ nearPair x R D i, l ∈ E i)
    (hs : ∀ i < 5, ∀ t : ℝ,
      |wallEnergy β t Y u (nearPair x R D i) - runCost β Y u (1/10) true (E i) u t| ≤
        1/5 * runCost β Y u (1/10) true (E i) u t +
          1/5 * q * wallEnergy β t Y u (nearPair x R D (i+1)))
    (ha : charges β q (fun t ↦ wallEnergy β t Y u (nearPair x R D 4))
      (chargeCost c * start β)) :
    cleanPrice β q Y u 5 E ≤ due β q R D c b σ x u v Y E + errorCost c * start β := by
  let W := fun i t ↦ wallEnergy β t Y u (nearPair x R D i)
  let F := fun i ↦ runCost β Y u (1/10) true (E i) u
  let Z := origin β R c b σ x u v
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) u v
  obtain ⟨H,hH⟩ := isCompact_range hc |>.isBounded.exists_norm_le
  have hy (U V : Ω) : |Y U - Y V| ≤ H + H := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hH _ (Set.mem_range_self U))
      (hH _ (Set.mem_range_self V)))
  have wi (i) (h : i ≤ 5) : IntervalIntegrable (W i) MeasureTheory.volume 0 1 :=
    wall_time β hc u hy (ho i h) (he i h)
  have hd' (i) (h : i < 5) :=
    clean_debit (F := F i) (time_integrable β hc u (1/10) hy (ho i h.le) true)
      (wi i h.le) (wi (i+1) h) (hs i h)
  have eq (i : ℕ) : W i = fun t ↦ wallEnergy β t Z u (rim x R (i*D)) := by
    funext t
    unfold W
    rw [hh.wall β t hz]
    have he' : nearPair x R D i = rim x R (i*D) := by
      ext l
      simp only [rim_mem,nearPair,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he']
  obtain ⟨ht,ht'⟩ := start_mem (zero_le_one.trans hb)
  have hk : start β ^ 2 ≤ 1 := pow_le_one₀ ht.le ht'
  have hq₁ : q ≤ 1 := (le_mul_of_one_le_right hq
    (show 1 ≤ (R:ℝ) by exact_mod_cast (show 1 ≤ R by omega))).trans (hp.trans ht')
  have wb (i) (hi : i ≤ 5) (t : ℝ) : W i t ≤ scalePrice β R c ^ 2 :=
    (wall_le β t hc u (1/10) hy (ho i hi) (he i hi)).trans
      ((hh.variance β t hc hz).le.trans (remaining_le β t hz u (one_range β hr hM c b σ x hu hv)))
  have fb (i) (hi : i < 3) (t : ℝ) : F i t ≤ 4 * scalePrice β R c ^ 2 := by
    have ha' : q * W (i+1) t ≤ scalePrice β R c ^ 2 :=
      (mul_le_of_le_one_left (wall_nonneg β t hc u _) hq₁).trans (wb (i+1) (by omega) t)
    have he' : |W i t - F i t| ≤ 1/5 * F i t + 1/5 * q * W (i+1) t := hs i (by omega) t
    linarith only [(abs_le.mp he').1,wb i (by omega) t,ha',sq_nonneg (scalePrice β R c)]
  have hfirst := first_three (zero_le_one.trans hb) hq R c Y u E
    (fun i hi ↦ time_integrable β hc u (1/10) hy (ho i (by omega)) true) fb
  have cut (i) (hi : i ≤ 5) (hid : i*D ≤ R/32) {a : ℝ}
      (ha₀ : start β ^ 2 ≤ a) (ha₁ : a ≤ 1) :
      q^i * (∫ t in (0:ℝ)..a, W i t) ≤
        q^i * (middleCost β (begins β q R c i) a R (i*D) c b σ x u v +
          41472 * |β| * (R:ℝ)^3) + start β := by
    have hcut := initial_mem β (2 * scalePrice β R c) (pow_nonneg hq i)
    refine (split_time (zero_le_one.trans hb) hq R c i (wi i hi)
      (fun t ↦ (wb i hi t).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
      ha₀ ha₁).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq i)) le_rfl)
    rw [eq i]
    exact middle_wall β hcut.1.le (hcut.2.trans ha₀) ha₁ hr hM hid c b σ x hu hv
  have h₃ := cut 3 (by decide) (by omega) hk le_rfl
  have h₄ := cut 4 (by decide) hd le_rfl hk
  have hi : IntervalIntegrable (W 4) MeasureTheory.volume 0 (start β ^ 2) := by
    apply (wi 4 (by decide)).mono_set
    rw [Set.uIcc_of_le (sq_nonneg _),Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hk
  have h₄' := intervalIntegral.integral_add_adjacent_intervals hi
    (late_mono (wi 4 (by decide)) (sq_nonneg _) hk)
  have h₅ : (∫ t in (0:ℝ)..1, W 5 t) ≤ scalePrice β R c := by
    have h₁ := intervalIntegral.integral_mono_on zero_le_one (wi 5 le_rfl)
      ((remaining_cont β hc u).intervalIntegrable _ _)
      (fun t _ ↦ wall_le β t hc u (1/10) hy (ho 5 le_rfl) (he 5 le_rfl))
    simp_rw [hh.variance β _ hc hz] at h₁
    exact h₁.trans (held_pressure β hz u (one_range β hr hM c b σ x hu hv))
  have e : cleanPrice β q Y u 5 E = cleanPrice β q Y u 3 E +
      q^3 * (∫ t in (0:ℝ)..1, F 3 t) + q^4 * (∫ t in (0:ℝ)..1, F 4 t) := by
    unfold cleanPrice SignedOrderWilson4D.total
    rw [show 5 = 4 + 1 from rfl,Finset.sum_range_succ,show 4 = 3 + 1 from rfl,
      Finset.sum_range_succ]
    simp only [F,intervalIntegral.integral_comp_sub_left
      (f := runCost β Y u (1/10) true (E 3) u),
      intervalIntegral.integral_comp_sub_left (f := runCost β Y u (1/10) true (E 4) u),
      sub_self,sub_zero]
  have h₆ : q^4 * (∫ t in start β ^ 2..1, W 4 t) ≤ chargeCost c * start β := ha.2.2
  have hpos : 0 < chargeCost c := by
    have := cost_pos c
    unfold chargeCost
    positivity
  rw [e]
  unfold due errorCost
  linarith only [mul_le_mul_of_nonneg_left (hd' 3 (by decide)) (pow_nonneg hq 3),
    mul_le_mul_of_nonneg_left (hd' 4 (by decide)) (pow_nonneg hq 4),
    hfirst,h₃,h₄,congrArg (fun y ↦ q^4*y) h₄',
    mul_le_mul_of_nonneg_left h₅ (pow_nonneg hq 5), h₆,last_power hb hq hr hp c,
    WilsonInnerRecord4D.surface_price hb (by omega) hq hp,
    mul_nonneg (pow_nonneg hq 3) (show 0 ≤ 41472 * |β| * (R:ℝ)^3 by positivity),
    mul_nonneg hpos.le ht.le,ht.le]

def combined {n : ℕ} (β q : ℝ) (F : Fin n → ℝ → ℝ) (ε : ℝ) :=
  (∑ j, q^4 * (∫ s in (0:ℝ)..1, (1-s) * F j (1-s))) ≤ ε * n ∧
  (∑ j, q^2 * (∫ s in (0:ℝ)..1, Real.sqrt (F j (1-s)))) ≤ ε * n ∧
  (∑ j, q^4 * (∫ t in start β ^ 2..1, F j t)) ≤ ε * n

theorem aggregate {n : ℕ} {β q ε a : ℝ} {F : Fin n → ℝ → ℝ} (ha : a ≤ ε)
    (h : ∀ j, charges β q (F j) a) : combined β q F ε := by
  unfold combined
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (h j).1.trans ha
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm (n:ℝ)] using hh
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (h j).2.1.trans ha
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm (n:ℝ)] using hh
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (h j).2.2.trans ha
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm (n:ℝ)] using hh

set_option maxHeartbeats 1200000 in
-- Take the onset once before choosing any sizes, signs, assignments or orders.
/-- The fifth clean pass, the fifth projected wall and the positive excess of
the first wall over the first four clean terms all have negligible length
and forward weighted energy on the complete interpolation. The ordinary
squared costs above start β squared are negligible as well. The final
inequality keeps the unresolved terms of the original clean sum in due. -/
theorem fifth_and_remainder {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    q * R ≤ start β ∧ 5 * D ≤ R / 32 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    combined β q (fun j ↦ runCost β (Y j) (u j) (1/10) true (E j 4) (u j)) ε ∧
    combined β q (fun j t ↦ wallEnergy β t (Y j) (u j) (nearPair (x j) R D 4)) ε ∧
    combined β 1 (fun j ↦ shortfall β q (Y j) (u j) (E j) (nearPair (x j) R D 0)) ε ∧
    (∑ j, cleanPrice β q (Y j) (u j) 5 (E j)) ≤
      (∑ j, due β q R D c (b j) (σ j) (x j) (u j) (v j) (Y j) (E j)) + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := pointwise (1/5) (by norm_num)
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (1000 * (errorCost c / ε))),
    eventually_ge_atTop (256 + 160 * D)] with m hz h₁ h₂ h₃ h₄ hm
  intro R β M₂ q
  have h₀ : m + R/2 ≤ R + 2 := hz.2.1
  have hM : R/2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hD' : 5 * D ≤ R / 32 := by omega
  have hb' : 1 ≤ β := h₃
  have hb₀ := zero_le_one.trans hb'
  have hp : q * R ≤ start β := pair_slack hP.le (by positivity) hb₀
    (h₁ _ (by positivity) le_rfl)
  have hcap : (R:ℝ) * Real.exp (-6*β) ≤ 1 := small_arc hb₀ (h₂ _ (by positivity) le_rfl)
  have herr : errorCost c * start β ≤ ε := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm ε,
      ← div_le_iff₀ hε]
    linarith only [show 1000 * (errorCost c / ε) ≤ β from h₄, Real.add_one_le_exp (β/1000)]
  have hε' : chargeCost c * start β ≤ ε := by
    have hcost : 0 < chargeCost c := by have := cost_pos c; unfold chargeCost; positivity
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (start_mem hb₀).1.le) herr
    unfold errorCost
    linarith only [hcost]
  refine ⟨hp,hD',?_⟩
  intro n b σ x sep u v hu hv E he Y
  have hq : 0 < q := by
    have : 0 < R := by omega
    unfold q
    positivity
  have hx (i j : Fin n) (hi : i ≠ j) : 4 * R < torusInfDist M₂ (x i) (x j) :=
    hz.2.2.2 _ _ (sep i j hi)
  have hh (j : Fin n) :
      charges β q (runCost β (Y j) (u j) (1/10) true (E j 4) (u j)) (chargeCost c * start β) ∧
      charges β q (fun t ↦ wallEnergy β t (Y j) (u j) (nearPair (x j) R D 4))
        (chargeCost c * start β) ∧
      charges β 1 (shortfall β q (Y j) (u j) (E j) (nearPair (x j) R D 0))
        (chargeCost c * start β) ∧
      cleanPrice β q (Y j) (u j) 5 (E j) ≤
        due β q R D c (b j) (σ j) (x j) (u j) (v j) (Y j) (E j) + ε := by
    have hz' (i : Fin n) : x i = x j ∨ 4 * R < torusInfDist M₂ (x i) (x j) := by
      by_cases hi : i = j
      · exact .inl (congrArg x hi)
      exact .inr (hx i j hi)
    obtain ⟨ho,hs⟩ := h M₂ (by omega) (by omega) β hb₀ R hR hM (x j) n
      c b σ x (u j) (v j) (hu j) (hv j) hz' 5 hD' (E j) (he j)
    obtain ⟨_,hshift⟩ := HeldOriginWilson4D.selected β (R := R) (by omega) c b σ x hx j (hu j) (v j)
    have hc : Continuous (Y j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have hcent := one_center hb' hq hR hM hcap hp c (b j) (σ j) (x j) (hu j) (hv j) hc hshift
      ho (fun i hi l ↦ ((he j i hi).2 l).mpr) hs
    have hl := last_two (D := D) hb' hq.le hR hM (by omega) hp c (b j) (σ j) (x j)
      (hu j) (hv j) hc hshift ho (fun i hi l ↦ ((he j i hi).2 l).mpr) hs hcent.2.1
    exact ⟨hcent.1,hcent.2.1,hcent.2.2,hl.trans (add_le_add le_rfl herr)⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hh j).2.2.2
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (n:ℝ)] at hsum
  exact ⟨aggregate hε' (fun j ↦ (hh j).1),aggregate hε' (fun j ↦ (hh j).2.1),
    aggregate hε' (fun j ↦ (hh j).2.2.1),hsum⟩

end
end Aperanton.WilsonFifthLength4D
