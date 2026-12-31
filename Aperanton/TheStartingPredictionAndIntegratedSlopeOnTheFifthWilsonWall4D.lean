import Aperanton.TheLengthAndForwardEnergyOfTheFifthSignedWilsonPassOnTheWholeTilt4D

/-!
# The initial value and slope of the signed prediction at a held Wilson wall

At zero tilt the boundary score and both conditional normalizers remain.
The split tests below concern the size of explicit upper estimates only.
-/

namespace Aperanton.WilsonTiltOriginCheck4D
open Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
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


theorem regularity (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L) (V : Ω)
    {t : ℝ} (ht : 0 ≤ t) :
    |wallSignal β t Y u T V - wallSignal β 0 Y u T V| ≤ H^2 * t := by
  rcases ht.eq_or_lt with ht'|ht'
  · rw [← ht',sub_self,abs_zero,mul_zero]
  let S := fun r ↦ wallSignal β r Y u T V
  let R := fun r ↦ remaining β r Y (fasten T u V) - remaining β r Y u
  have hS : Continuous S := continuous_iff_continuousAt.mpr fun r ↦
    (score_change β r hc u T V).continuousAt
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope S R ht' hS.continuousOn
    (fun r _ ↦ score_change β r hc u T V)
  have hb : |R z| ≤ H^2 := by
    unfold R
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (remaining_nonneg β z hc u)).trans
      (remaining_le β z hc _ ho),(sub_le_self _ (remaining_nonneg β z hc _)).trans
      (remaining_le β z hc _ ho)⟩
  change |S t - S 0| ≤ _
  rw [← (eq_div_iff (sub_pos.mpr ht').ne').mp hz,sub_zero,abs_mul,abs_of_pos ht']
  exact mul_le_mul_of_nonneg_right hb ht

theorem at_zero (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    let h := fasten T u V
    wallSignal β 0 Y u T V = 0 ↔
      parent β h Y * parent β u (fun _ ↦ 1) = parent β u Y * parent β h (fun _ ↦ 1) := by
  intro h
  have e : PinnedHeadTest4D.tilt Y 0 = fun _ ↦ 1 := by
    funext W
    simp [PinnedHeadTest4D.tilt]
  have hp (k : L → Option G) : 0 < parent β k (fun _ ↦ 1) := by
    simpa only [e] using denominator_pos β 0 hc k
  rw [CornerResponseWilson4D.center_redraw β 0 hc u T V,sub_eq_zero]
  simp only [average,meanAt,e,one_mul]
  exact div_eq_div_iff (hp h).ne' (hp u).ne'

theorem observed_slope (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} {A : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) A)
    (T : Finset L) (V : Ω) {t : ℝ} (ht : 0 ≤ t) :
    |wallSignal β t Y u T (fill u V) - wallSignal β 0 Y u T (fill u V)| ≤
      scalePrice β R c ^ 2 * t := by
  let Z := origin β R c b σ x u v
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) u v
  let k := fasten T u (fill u V)
  have hs : shiftOn k Y Z A := by
    intro W
    have eq : fill u (fill k W) = fill k W := by
      funext l
      by_cases hl : l ∈ T <;> cases he : u l <;> simp [fill,k,fasten,he,hl]
    simpa only [eq] using hh (fill k W)
  have he (r : ℝ) : wallSignal β r Y u T (fill u V) = wallSignal β r Z u T (fill u V) := by
    have hh' := hs.masked hh β r hz Set.univ
    rw [Set.indicator_univ,Set.indicator_univ] at hh'
    exact hh'
  rw [he,he]
  exact regularity β hz u (one_range β hr hM c b σ x hu hv) T _ ht


/-- The initial statistic is averaged under the actual law at t. -/
def initialEnergy (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β t Y u (fun V ↦ wallSignal β 0 Y u T V ^ 2)

theorem pointwise_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L)
    {t : ℝ} (ht : 0 ≤ t) :
    wallEnergy β t Y u T ≤ 2 * initialEnergy β t Y u T + 2 * H ^ 4 * t ^ 2 := by
  let Z := wallSignal β 0 Y u T
  have hZ : Continuous Z := wallSignal_cont β 0 hc u T
  have h := ordered_mean β t hc u (f := fun V ↦ wallSignal β t Y u T V ^ 2)
    ((wallSignal_cont β t hc u T).pow 2)
    ((continuous_const.mul (hZ.pow 2)).add (continuous_const.mul continuous_const))
    (g := fun V ↦ 2 * Z V ^ 2 + (2 * H ^ 4) * t ^ 2) (fun V ↦ by
      have he := sq_le_sq.mpr ((regularity β hc u ho T V ht).trans (le_abs_self _))
      change (wallSignal β t Y u T V - Z V)^2 ≤ _ at he
      linarith only [he, sq_nonneg (wallSignal β t Y u T V - 2 * Z V)])
  rw [mean_linear β t hc u (f := fun V ↦ Z V ^ 2) (hZ.pow 2) (continuous_const (y := t ^ 2)),
    mean_on_fiber β t hc u (fun _ ↦ t ^ 2) (t ^ 2) (fun _ ↦ rfl)] at h
  exact h

theorem initial_split {F : ℝ → ℝ} (hf : IntervalIntegrable F MeasureTheory.volume 0 1)
    (hn : ∀ t, 0 ≤ F t) {B : ℝ} (hw : (∫ t in (0 : ℝ)..1, t * F t) ≤ B)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {K D : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) a, F t ≤ K + D * t ^ 2) :
    (∫ t in (0 : ℝ)..1, F t) ≤ K * a + D * a ^ 3 / 3 + B / a := by
  have hi : IntervalIntegrable F MeasureTheory.volume 0 a := by
    refine hf.mono_set ?_
    rw [Set.uIcc_of_le ha.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  have hj := late_mono hf ha.le ha'
  have hk := hf.continuousOn_mul continuous_id'.continuousOn
  have hm := intervalIntegral.integral_mono_on ha' (hj.const_mul a)
    (late_mono hk ha.le ha') (fun t ht ↦ mul_le_mul_of_nonneg_right ht.1 (hn t))
  have hq := intervalIntegral.integral_mono_interval ha.le ha' le_rfl
    (f := fun t ↦ t * F t)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht ↦ mul_nonneg ht.1.le (hn t))) hk
  rw [intervalIntegral.integral_const_mul,mul_comm] at hm
  have hp := (le_div_iff₀ ha).mpr (hm.trans (hq.trans hw))
  have hs : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) MeasureTheory.volume 0 a :=
    (continuous_id'.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 a
  have hb := intervalIntegral.integral_mono_on ha.le hi
    ((intervalIntegrable_const (c := K)).add (hs.const_mul D)) h
  rw [intervalIntegral.integral_add intervalIntegrable_const (hs.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  exact add_le_add (hb.trans_eq (by norm_num [smul_eq_mul]; ring)) hp

theorem split_floor_derivative {β q a : ℝ} (hb : 1 ≤ β) (ha : 0 < a)
    {R : ℕ} (hr : 1 ≤ R) (c : Bool → ℝ) :
    let H := scalePrice β R c
    let B := cost c * β * (R : ℝ)^4
    q^4 * (H * (R : ℝ)^3 / 3) ≤ q^4 * (H ^ 4 * a ^ 3 / 3 + B / a) := by
  intro H B
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₀ : 0 ≤ H := by unfold H scalePrice; positivity
  have hc : 1 ≤ cost c := by
    unfold cost
    linarith only [abs_nonneg (c false)⁻¹,abs_nonneg (c true)⁻¹]
  have h₁ : (R : ℝ)^4 ≤ B :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc hb)
  have h₂ : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (R : ℝ)^4).trans h₁
  rcases le_total (a*H) (R : ℝ) with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ha).mpr ?_)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h (show 0 ≤ (R : ℝ)^3 by positivity)]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) h₀]

def drift (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (s : ℝ) (V : Ω) :=
  remaining β s Y (fasten T u V) - remaining β s Y u

theorem drift_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) : Continuous (fun s ↦ drift β Y u T s V) :=
  (remaining_cont β hc (fasten T u V)).sub (remaining_cont β hc u)

theorem drift_integral (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    (∫ s in (0 : ℝ)..t, drift β Y u T s V) =
      wallSignal β t Y u T V - wallSignal β 0 Y u T V := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ wallSignal β s Y u T V) (fun s _ ↦ score_change β s hc u T V)
    ((drift_time β hc u T V).intervalIntegrable 0 t)

theorem integral_square (f : ℝ → ℝ) (hc : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f s)^2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases ht.eq_or_lt with he|ht
  · simp [← he]
  let z := (∫ s in (0 : ℝ)..t, f s) / t
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have hj : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume 0 t :=
    (hc.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have h := intervalIntegral.integral_mono_on ht.le
    ((hi.const_mul (2*z)).sub (intervalIntegrable_const (c := z^2))) hj
    (fun s _ ↦ by linarith only [sq_nonneg (f s - z)])
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at h
  unfold z at h
  field_simp at h
  linarith only [h]

theorem integrated_drift (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L) (V : Ω)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (wallSignal β t Y u T V - wallSignal β 0 Y u T V)^2 ≤
      t * (∫ s in (0 : ℝ)..t, drift β Y u T s V ^ 2) ∧
    (∫ s in (0 : ℝ)..t, drift β Y u T s V ^ 2) ≤ 2 * H ^ 3 := by
  have hd := drift_time β hc u T V
  constructor
  · rw [← drift_integral β t hc u T V]
    exact integral_square _ hd ht
  let k := fasten T u V
  have hi (h : L → Option G) :=
    (remaining_cont β hc h).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have he (h : L → Option G) : (∫ s in (0 : ℝ)..t, remaining β s Y h) ≤ H :=
    (intervalIntegral.integral_mono_interval le_rfl ht ht'
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ ↦ remaining_nonneg β s hc h))
      ((remaining_cont β hc h).intervalIntegrable 0 1)).trans (held_pressure β hc h ho)
  have h := intervalIntegral.integral_mono_on ht (f := fun s ↦ drift β Y u T s V ^ 2)
    ((hd.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    (((hi k).add (hi u)).const_mul (H^2)) (fun s _ ↦ by
      have h₁ := remaining_nonneg β s hc k
      have h₂ := remaining_nonneg β s hc u
      change (remaining β s Y k - remaining β s Y u)^2 ≤
        H^2 * (remaining β s Y k + remaining β s Y u)
      linarith only [mul_le_mul_of_nonneg_right (remaining_le β s hc k ho) h₁,
        mul_le_mul_of_nonneg_right (remaining_le β s hc u ho) h₂, mul_nonneg h₁ h₂])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi k) (hi u)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (he k) (he u)) (sq_nonneg H)).trans_eq
    (by ring))

local notation "I₁" => Set.Icc (0 : ℝ) 1

theorem unit_finite : IsFiniteMeasure (MeasureTheory.volume : Measure I₁) := by
  constructor
  rw [← volume_image_subtype_coe measurableSet_Icc, Set.image_univ, Subtype.range_coe]
  exact measure_Icc_lt_top

theorem unit_time (f : ℝ → ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, f s) = t * ∫ r : I₁, f (t * r) := by
  rw [integral_subtype measurableSet_Icc (fun r ↦ f (t*r)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [mul_zero,mul_one,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f t).symm

def cross (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ s in (0 : ℝ)..t, drift β Y u T s V ^ 2

def costAtEnd (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β t Y u (cross β t Y u T)

theorem drift_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ drift β Y u T (t p) (Z p)) := by
  have hpin : Continuous (fun z : P × Ω ↦ fill (fasten T u (Z z.1)) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ T
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (hz.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact ((continuous_apply l).comp (pin_field u)).comp continuous_snd
  have h₁ := integrate_parameter β hc ht (h := fun p ↦ fasten T u (Z p)) hpin
    (f := fun _ ↦ Y) (hc.comp continuous_snd)
  have h₂ := integrate_parameter β hc ht (h := fun p ↦ fasten T u (Z p)) hpin
    (f := fun _ U ↦ Y U ^ 2) ((hc.pow 2).comp continuous_snd)
  exact (h₂.sub (h₁.pow 2)).sub ((remaining_cont β hc u).comp ht)

theorem cross_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ cross β (t p) Y u T (Z p)) := by
  let _ := unit_finite
  simp only [cross,unit_time]
  exact ht.mul (continuous_integral_compact MeasureTheory.volume
    (fun p (r : I₁) ↦ drift β Y u T (t p * r) (Z p) ^ 2)
    ((drift_ct β hc u T ((ht.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) (hz.comp continuous_fst)).pow 2))

theorem costAtEnd_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    IntervalIntegrable (fun t ↦ costAtEnd β t Y u T) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact fixed_parameter β hc (t := fun r : I₁ ↦ (r : ℝ)) continuous_subtype_val u
    (f := fun r ↦ cross β (r : ℝ) Y u T)
    (cross_ct β hc u T (continuous_subtype_val.comp continuous_fst) continuous_snd)

/-- The posterior in the integral on the right is held at the outer endpoint. -/
theorem same_record (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    costAtEnd β t Y u T =
      ∫ s in (0 : ℝ)..t, average β t Y u (fun V ↦ drift β Y u T s V ^ 2) := by
  let _ := unit_finite
  let w := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field u)
  let F := fun V (r : I₁) ↦ w V * drift β Y u T (t * r) (fill u V) ^ 2
  have hf : Continuous (fun z : Ω × I₁ ↦ F z.1 z.2) :=
    (hw.comp continuous_fst).mul
      ((drift_ct β hc u T (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
        ((pin_field u).comp continuous_fst)).pow 2)
  have hs := integral_integral_swap (f := F)
    (integrable_cont (ν := (π₀).prod (MeasureTheory.volume : Measure I₁)) hf)
  change (∫ V, (∫ r : I₁, F V r) ∂π₀) =
    ∫ r : I₁, ∫ V, F V r ∂π₀ at hs
  unfold costAtEnd average meanAt
  rw [unit_time,integral_div,← mul_div_assoc]
  congr 1
  unfold parent
  refine Eq.trans (b := t * ∫ V, (∫ r : I₁, F V r) ∂π₀) ?_ ?_
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun V ↦ ?_)
    change wilsonBoltzmann4D χ β (fill u V) *
      (PinnedHeadTest4D.tilt Y t (fill u V) * cross β t Y u T (fill u V)) = _
    simp only [cross,unit_time,F,w,integral_const_mul]
    ring
  rw [hs]
  congr 1
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  simp only [F,w,mul_assoc]
  rfl

theorem costs (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    costAtEnd β t Y u T ≤ 2 * H ^ 3 ∧
    wallEnergy β t Y u T ≤ 2 * initialEnergy β t Y u T + 2 * t * costAtEnd β t Y u T ∧
    ((∀ V, wallSignal β 0 Y u T V = 0) → wallEnergy β t Y u T ≤ t * costAtEnd β t Y u T) := by
  let Z := wallSignal β 0 Y u T
  let F := wallSignal β t Y u T
  let K := cross β t Y u T
  have hz : Continuous (fun V ↦ Z V ^ 2) := (wallSignal_cont β 0 hc u T).pow 2
  have hf : Continuous (fun V ↦ F V ^ 2) := (wallSignal_cont β t hc u T).pow 2
  have hk : Continuous K := cross_ct β hc u T continuous_const continuous_id'
  have hr (V : Ω) : (F V - Z V)^2 ≤ t * K V ∧ K V ≤ 2 * H ^ 3 :=
    integrated_drift β hc u ho T V ht ht'
  refine ⟨(ordered_mean β t hc u hk continuous_const (fun V ↦ (hr V).2)).trans_eq
    (mean_on_fiber β t hc u _ _ (fun _ ↦ rfl)),?_,?_⟩
  · have he : Continuous (fun V ↦ 2 * Z V ^ 2 + (2*t)*K V) :=
      (continuous_const.mul hz).add (continuous_const.mul hk)
    have h := ordered_mean β t hc u hf he (fun V ↦ by
      linarith only [(hr V).1, sq_nonneg (F V - 2*Z V)])
    rw [mean_linear β t hc u hz hk] at h
    exact h
  · intro h₀
    have he : Continuous (fun V ↦ 0 * Z V ^ 2 + t * K V) :=
      (continuous_const.mul hz).add (continuous_const.mul hk)
    have h := ordered_mean β t hc u hf he (fun V ↦ by
      have h₁ : Z V = 0 := h₀ V
      simpa only [zero_mul,zero_add,h₁,sub_zero] using (hr V).1)
    rw [mean_linear β t hc u hz hk,zero_mul,zero_add] at h
    exact h

/-- Source-specific comparison for a complete retained wall. The restriction on
the window enters only in the entropy bound. Both pins stay fixed. -/
theorem first_prices {β : ℝ} (hb : 1 ≤ β) {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M)
    (hd : (R : ℝ) * Real.exp (-6 * β) ≤ 1) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    {u v : L → Option G} (hu : throughRadius x (4 * R / 5) u)
    (hv : throughRadius x (4 * R / 5) v)
    {Y : Ω → ℝ} {C : ℝ} (hh : shiftOn u Y (origin β R c b σ x u v) C)
    {es : List L} {T : Finset L} (hT : admissibleOrder es u T) (he : ∀ l ∈ T, l ∈ es)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    let Z := origin β R c b σ x u v
    let H := scalePrice β R c
    let B := cost c * β * (R : ℝ)^4
    let F := ∫ t in (0 : ℝ)..1, wallEnergy β t Y u T
    let A := ∫ t in (0 : ℝ)..a, initialEnergy β t Z u T
    let J := ∫ t in (0 : ℝ)..a, t * costAtEnd β t Z u T
    F ≤ 2*A + 2*J + B/a ∧ J ≤ H ^ 3*a^2 ∧
      ((∀ V, wallSignal β 0 Z u T V = 0) →
        F ≤ J + B/a ∧ F ≤ H ^ 4*a ^ 3/3 + B/a) := by
  intro Z H B F A J
  have hc : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := one_range β hr hM c b σ x hu hv
  let W := fun t ↦ wallEnergy β t Z u T
  have hF : F = ∫ t in (0 : ℝ)..1, W t := by
    unfold F W
    simp_rw [hh.wall β _ hc]
    rfl
  have hn (s) : 0 ≤ W s := wall_nonneg β s hc u T
  have hi : IntervalIntegrable W MeasureTheory.volume 0 1 := wall_time β hc u ho hT he
  have hw : (∫ t in (0 : ℝ)..1, t * W t) ≤ B := by
    refine (intervalIntegral.integral_mono_on zero_le_one
      (hi.continuousOn_mul continuous_id'.continuousOn)
      ((continuous_id'.mul (remaining_cont β hc u)).intervalIntegrable 0 1)
      (fun t ht ↦ mul_le_mul_of_nonneg_left (wall_le β t hc u (1/10) ho hT he) ht.1)).trans ?_
    exact full_entropy hb (by omega) hM hd c b σ x hu hv
  have hsub : Set.uIcc 0 a ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  have hz : IntervalIntegrable (fun t ↦ initialEnergy β t Z u T) MeasureTheory.volume 0 a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha.le
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun r : Set.Icc (0 : ℝ) a ↦ (r : ℝ)) continuous_subtype_val u
      (f := fun _ V ↦ wallSignal β 0 Z u T V ^ 2)
      (((wallSignal_cont β 0 hc u T).pow 2).comp continuous_snd)
  have hj := ((costAtEnd_time β hc u T).mono_set hsub).continuousOn_mul continuous_id'.continuousOn
  have tail : F ≤ (∫ t in (0 : ℝ)..a, W t) + B/a := by
    have hk := hi.continuousOn_mul continuous_id'.continuousOn
    have hm := intervalIntegral.integral_mono_on ha' ((late_mono hi ha.le ha').const_mul a)
      (late_mono hk ha.le ha') (fun t ht ↦ mul_le_mul_of_nonneg_right ht.1 (hn t))
    have hq := intervalIntegral.integral_mono_interval ha.le ha' le_rfl
      (f := fun t ↦ t * W t)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht ↦ mul_nonneg ht.1.le (hn t))) hk
    rw [intervalIntegral.integral_const_mul,mul_comm] at hm
    rw [hF,← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub)
      (late_mono hi ha.le ha')]
    exact add_le_add le_rfl ((le_div_iff₀ ha).mpr (hm.trans (hq.trans hw)))
  have h (t) (ht : t ∈ Set.Icc (0 : ℝ) a) := costs β hc u ho T ht.1 (ht.2.trans ha')
  constructor
  · apply tail.trans
    refine add_le_add ?_ le_rfl
    have e := intervalIntegral.integral_mono_on ha.le (hi.mono_set hsub)
      ((hz.const_mul 2).add (hj.const_mul 2)) (fun t ht ↦ by
        simpa only [mul_assoc] using (h t ht).2.1)
    rw [intervalIntegral.integral_add (hz.const_mul _) (hj.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
    exact e
  constructor
  · have hj' : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 a :=
      continuous_id'.intervalIntegrable 0 a
    have e := intervalIntegral.integral_mono_on ha.le hj (hj'.mul_const (2*H ^ 3))
      (fun t ht ↦ mul_le_mul_of_nonneg_left (h t ht).1 ht.1)
    rw [intervalIntegral.integral_mul_const,integral_id] at e
    exact e.trans_eq (by ring)
  intro h₀
  refine ⟨tail.trans (add_le_add (intervalIntegral.integral_mono_on ha.le
    (hi.mono_set hsub) hj (fun t ht ↦ (h t ht).2.2 h₀)) le_rfl),?_⟩
  rw [hF]
  have hs := initial_split hi hn hw ha ha' (D := H ^ 4) (K := 0) (fun t ht ↦ by
    rw [zero_add]
    have h₁ : ∀ V, wallSignal β t Z u T V ^ 2 ≤ H ^ 4 * t ^ 2 := by
      intro V
      have h₂ := regularity β hc u ho T V ht.1
      rw [h₀,sub_zero] at h₂
      exact (sq_le_sq.mpr (h₂.trans (le_abs_self _))).trans_eq (by unfold H; ring)
    exact (ordered_mean β t hc u (f := fun V ↦ wallSignal β t Z u T V ^ 2)
      ((wallSignal_cont β t hc u T).pow 2) continuous_const h₁).trans_eq
      (mean_on_fiber β t hc u _ _ (fun _ ↦ rfl)))
  simpa only [zero_mul,zero_add] using hs

theorem split_floor_energy {β q a : ℝ} (hb : 1 ≤ β) (ha : 0 < a)
    {R : ℕ} (hr : 1 ≤ R) (c : Bool → ℝ) :
    let H := scalePrice β R c
    let B := cost c * β * (R : ℝ)^4
    q^4 * (H * (R : ℝ)^2) ≤ q^4 * (H^3 * a^2 + B / a) := by
  intro H B
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₀ : 0 ≤ H := by unfold H scalePrice; positivity
  have hc : 1 ≤ cost c := by
    unfold cost
    linarith only [abs_nonneg (c false)⁻¹,abs_nonneg (c true)⁻¹]
  have h₁ : (R : ℝ)^4 ≤ B :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc hb)
  have h₂ : 0 ≤ B := (by positivity : (0 : ℝ) ≤ (R : ℝ)^4).trans h₁
  have h₃ : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  rcases le_total (a*H) (R : ℝ) with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ha).mpr ?_)
    linarith only [h₁,mul_le_mul_of_nonneg_right h (show 0 ≤ (R : ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (R : ℝ)^3 by positivity)]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) h₀]

theorem dyadic_radius (m : ℕ) :
    uvAnnulusRadius 16 (twoLoopSpacing 1 1 m) = 2^m := by
  have hz : (16 : ℝ) / (16 * twoLoopSpacing 1 1 m) = ↑((2:ℕ)^m) := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    field_simp
  unfold uvAnnulusRadius
  rw [hz,Nat.floor_natCast]

theorem schedule_upper {m : ℕ} (hm : 3000 ≤ (m : ℝ) * Real.log 2) :
    let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup (2*l) (fun _ ↦ 0) m
    β ≤ 195 / 1000 * ((m : ℝ) * Real.log 2) := by
  intro l β
  have hp : 0 < l :=
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hl : l ≤ 19/100 := by
    unfold l
    rw [oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2,div_le_iff₀ (by positivity)]
    nlinarith only [Real.pi_gt_d2]
  let t := (m : ℝ) * Real.log 2
  change 3000 ≤ t at hm
  have ht : 0 < 2 + t := by linarith only [hm]
  have hg : Real.log (2+t) ≤ 100 + (2+t)/100 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2+t)/100 by positivity)
    rw [Real.log_div ht.ne' (by norm_num)] at h
    linarith only [h,Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)]
  change 2*l + (m : ℝ) * (l * Real.log 2) +
    l * (51 / 121 : ℝ) * Real.log (2*l/l + t) + 0 ≤ 195 / 1000 * t
  rw [mul_div_cancel_right₀ _ hp.ne',← mul_assoc, mul_comm (m : ℝ) l,mul_assoc]
  change 2*l + l*t + l*(51/121 : ℝ)*Real.log (2+t) + 0 ≤ _
  linarith only [hm,hl,mul_le_mul_of_nonneg_right hl (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left hg hp.le]

/-- Even a hypothetical zero start leaves these two explicit envelopes
unbounded at an allowed physical schedule. This is a test of the prices. -/
theorem comparison_prices (P : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup (2*l) (fun _ ↦ 0) m
    let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let H := scalePrice β R (fun _ ↦ 1)
    let B := cost (fun _ ↦ 1) * β * (R : ℝ)^4
    let Z := P^4 * (1 + ((m : ℝ) * Real.log 2)/10)
    Z ≤ q^4 * (R : ℝ)^5 ∧ ∀ a : ℝ, 0 < a →
      Z ≤ q^4 * (H^3 * a^2 + B/a) ∧ Z ≤ q^4 * (H^4 * a^3/3 + B/a) := by
  let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hp : 0 < l :=
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hb := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup (β_cross := 2*l) (δβ := fun _ ↦ 0)
      le_rfl (fun _ ↦ neg_nonpos.mpr hp.le)).2.2
  filter_upwards [hb.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 3000),eventually_ge_atTop (2:ℕ)] with m hβ hm hm'
  intro l' β R q H B Z
  have hR : R = 2^m := dyadic_radius m
  have hr : 3 ≤ R := by
    rw [hR]
    exact (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hm')
  have ht' : (R : ℝ) = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [hR,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_cast
  have hH : (R : ℝ)^5 ≤ H := by
    unfold H scalePrice
    norm_num
    linarith only [show (0 : ℝ) ≤ (R : ℝ)^5 by positivity,
      show (0 : ℝ) ≤ |β| * (R : ℝ)^3 by positivity]
  have h₀ : 0 ≤ H := (by positivity : (0 : ℝ) ≤ (R : ℝ)^5).trans hH
  have hqR : Z ≤ q^4 * (R : ℝ)^5 := by
    have h₂ : β ≤ 195 / 1000 * ((m : ℝ) * Real.log 2) := schedule_upper hm
    have hw : (m : ℝ) * Real.log 2 / 10 ≤
        17 * ((m : ℝ) * Real.log 2) + 4 * (-(β * (53899 / 2500))) := by
      linarith only [h₂,show (3000 : ℝ) ≤ (m : ℝ)*Real.log 2 from hm]
    have eh := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hw)
    rw [Real.exp_add,show (17 : ℝ) = ↑(17:ℕ) by norm_num,
      show (4 : ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,← ht',Real.exp_nat_mul] at eh
    unfold Z
    refine le_trans (b := P^4 * ((R : ℝ)^17 * (Real.exp (-(β * (53899 / 2500))))^4))
      (mul_le_mul_of_nonneg_left (by rw [add_comm];exact eh) (by positivity)) ?_
    unfold q
    exact le_of_eq (by ring)
  have h₁ := hqR.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  refine ⟨hqR,fun a ha ↦ ⟨?_,?_⟩⟩
  · refine h₁.trans (le_trans ?_ (split_floor_energy (R := R) hβ ha (by omega) (fun _ ↦ 1)))
    have h₃ : 1 ≤ (R : ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ R by omega))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h₀ h₃) (by positivity)
  · refine h₁.trans (le_trans ?_ (split_floor_derivative (R := R) hβ ha (by omega) (fun _ ↦ 1)))
    have h₃ : 3 ≤ (R : ℝ)^3 :=
      (by exact_mod_cast hr : (3 : ℝ) ≤ R).trans
        (le_self_pow₀ (by exact_mod_cast (show 1 ≤ R by omega)) (by decide : 3 ≠ (0:ℕ)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change H ≤ H * (R : ℝ)^3 / 3
    linarith only [mul_le_mul_of_nonneg_left h₃ h₀]

def price (β q a : ℝ) (R D : ℕ) (c : Bool → ℝ) (b σ : Bool)
    (x : Λ) (u v : L → Option G) :=
  let Z := origin β R c b σ x u v
  let T := nearPair x R D 4
  let A := ∫ t in (0:ℝ)..a, initialEnergy β t Z u T
  let J := ∫ t in (0:ℝ)..a, t * costAtEnd β t Z u T
  5/4 * q^4 * (2*A + 2*J + cost c * β * (R:ℝ)^4 / a)

set_option maxHeartbeats 900000 in
-- The two integrated passes and their pricing share a single tuple shift.
theorem fifth_step {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) {R D : ℕ}
    (hr : 128 ≤ R) (hM : R / 2 < M) (hd : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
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
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    cleanPrice β q Y u 5 E ≤ cleanPrice β q Y u 4 E +
        price β q a R D c b σ x u v + chargeCost c * start β := by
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
  have h₅ : (∫ t in (0:ℝ)..1, W 5 t) ≤ scalePrice β R c := by
    have h₁ := intervalIntegral.integral_mono_on zero_le_one (wi 5 le_rfl)
      ((remaining_cont β hc u).intervalIntegrable _ _)
      (fun t _ ↦ wall_le β t hc u (1/10) hy (ho 5 le_rfl) (he 5 le_rfl))
    simp_rw [hh.variance β _ hc hz] at h₁
    exact h₁.trans (held_pressure β hz u (one_range β hr hM c b σ x hu hv))
  have h₄ := (first_prices hb hr hM hd c b σ x hu hv hh
      (ho 4 (by decide)) (he 4 (by decide)) ha ha').1
  have eh : cleanPrice β q Y u 5 E = cleanPrice β q Y u 4 E +
      q^4 * (∫ t in (0:ℝ)..1, F 4 t) := by
    unfold cleanPrice SignedOrderWilson4D.total
    rw [show 5 = 4 + 1 from rfl, Finset.sum_range_succ]
    simp only [F,intervalIntegral.integral_comp_sub_left
      (f := runCost β Y u (1/10) true (E 4) u),sub_self,sub_zero]
  have h6 := (mul_le_mul_of_nonneg_left h₅ (pow_nonneg hq 5)).trans (last_power hb hq hr hp c)
  have hn : 0 ≤ chargeCost c * start β := by
    have hpos := cost_pos c
    have hs₀ := (start_mem (zero_le_one.trans hb)).1
    unfold chargeCost
    positivity
  rw [eh]
  unfold price
  dsimp only
  have h7 := hd' 4 (by decide)
  unfold W at h6 h7
  norm_num at h7
  linarith only [h6,hn,mul_le_mul_of_nonneg_left h₄ (pow_nonneg hq 4),
    mul_le_mul_of_nonneg_left h7 (pow_nonneg hq 4)]

set_option maxHeartbeats 1000000 in
-- Simultaneous specialization of the layer estimate and the physical schedule.
/-- Both heads and both growing signs, with a common onset before the tuple,
exteriors, disclosure lists and the split time. This leaves four actual
clean passes and a fifth prediction price to be controlled. -/
theorem five_and_split {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∑ j, cleanPrice β q (Y j) (u j) 5 (E j)) ≤
        (∑ j, (cleanPrice β q (Y j) (u j) 4 (E j) +
          price β q a R D c (b j) (σ j) (x j) (u j) (v j))) + ε * n := by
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
  intro n b σ x sep u v hu hv E he Y a ha ha'
  have hq : 0 < q := by
    have : 0 < R := by omega
    unfold q
    positivity
  have hx (i j : Fin n) (hi : i ≠ j) : 4 * R < torusInfDist M₂ (x i) (x j) :=
    hz.2.2.2 _ _ (sep i j hi)
  have hh (j : Fin n) : cleanPrice β q (Y j) (u j) 5 (E j) ≤
      cleanPrice β q (Y j) (u j) 4 (E j) +
        price β q a R D c (b j) (σ j) (x j) (u j) (v j) + ε := by
    have hz' (i : Fin n) : x i = x j ∨ 4 * R < torusInfDist M₂ (x i) (x j) := by
      by_cases hi : i = j
      · exact .inl (congrArg x hi)
      exact .inr (hx i j hi)
    obtain ⟨ho,hs⟩ := h M₂ (by omega) (by omega) β hb₀ R hR hM (x j) n
      c b σ x (u j) (v j) (hu j) (hv j) hz' 5 hD' (E j) (he j)
    obtain ⟨_,hshift⟩ := HeldOriginWilson4D.selected β (R := R) (by omega) c b σ x hx j (hu j) (v j)
    have hc : Continuous (Y j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    exact (fifth_step (D := D) hb' hq.le hR hM hcap hp c (b j) (σ j) (x j)
      (hu j) (hv j) hc hshift ho (fun i hi l ↦ ((he j i hi).2 l).mpr) hs ha ha').trans
        (add_le_add le_rfl hε')
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hh j
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (n:ℝ)] at hsum
  exact hsum

theorem positive_of_compatible (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (h : L → Option G) {f : Ω → ℝ} (hf : Continuous f) (hn : ∀ V, 0 ≤ f V)
    {V : Ω} (hv : 0 < f (fill h V)) : 0 < average β t Y h f := by
  let w := fun U ↦ wilsonBoltzmann4D χ β (fill h U) *
    (PinnedHeadTest4D.tilt Y t (fill h U) * f (fill h U))
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul ((tilt_cont t hc).mul hf)).comp (pin_field h)
  have hp : 0 ≤ w := fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (hn _))
  have hV : 0 < w V := mul_pos (wilsonBoltzmann4D_pos _ _ _) (mul_pos (Real.exp_pos _) hv)
  have : (π₀).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero hw (integrable_cont hw) hp hV.ne')
    (denominator_pos β t hc h)

theorem start_iff (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {T : Finset L} {es : List L} (hT : admissibleOrder es u T) (he : ∀ e ∈ T, e ∈ es) :
    initialEnergy β t Y u T = 0 ↔ ∀ V, wallSignal β 0 Y u T V = 0 := by
  constructor
  · intro h V
    have hp : fasten T u (fill u V) = fasten T u V := by
      funext e
      by_cases ht : e ∈ T
      · simp [fasten,ht,fill,(hT.2 e (he e ht)).1]
      simp [fasten,ht]
    by_contra hn
    have hh : wallSignal β 0 Y u T (fill u V) ≠ 0 := by
      unfold wallSignal redraw
      rw [hp]
      exact hn
    have hpos := positive_of_compatible β t hc u (f := fun U ↦ wallSignal β 0 Y u T U ^ 2)
      ((wallSignal_cont β 0 hc u T).pow 2) (fun _ ↦ sq_nonneg _) (V := V)
      (sq_pos_of_ne_zero hh)
    exact hpos.ne' h
  intro hz
  exact mean_on_fiber β t hc u (fun U ↦ wallSignal β 0 Y u T U ^ 2) 0
    (fun _ ↦ by rw [hz];norm_num)

open Aperanton.Su2OneLinkSharpRow4D (stapleEnergy)
open Aperanton.SchurOneLinkRow4D (card_filter_plaqBoundary)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_one charPlaq_negOne_mul)

/-- Fix the latent complement at a compatible unit configuration.
The normalized row varies at zero tilt on a set of positive weight.
No assertion on the mixed score's prediction follows from this test. -/
theorem unit_record (hM : 2 ≤ M) {β : ℝ} (hb : 0 < β) {Y : Ω → ℝ} (hc : Continuous Y)
    (h : L → Option G) (hu : ∀ l, (h l).getD 1 = 1) (e : L) (he : h e = none) :
    let W := fun U ↦ (0 : ℝ) * Y U
    let Z := fun U ↦ ∫ q, child β W h e q U ∂probHaar G
    0 < parent β h (PinnedHeadTest4D.tilt Y 0) ∧
    ∃ p q : G, child β W h e p 1 / Z 1 =
      Real.exp (24 * β) * (child β W h e q 1 / Z 1) ∧
      0 < average β 0 Y h (fun U ↦ max 0 (child β W h e p U - child β W h e q U)) := by
  intro W Z
  have hw : Continuous W := continuous_const.mul hc
  refine ⟨(partitions β hw h e he).2.2.2,?_⟩
  obtain ⟨r,v,hr,h₆,_,hv⟩ := star_value hM e 1
  have hf : stapleEnergy χ (1 : Ω) e 1 = 12 := by
    have hj : Function.update (1 : Ω) e (1 : G) = 1 := by
      funext l
      by_cases hl : l = e <;> simp [hl]
    rw [stapleEnergy, hj]
    simp only [plaquetteHolonomy4D,Pi.one_apply,inv_one,mul_one,charPlaq_one,
      Finset.sum_const,card_filter_plaqBoundary (fun a ↦ show 2 ≤ cube4 M a from hM),
      nsmul_eq_mul]
    norm_num
  have hr' : r = 6 := by
    rw [hv] at hf
    linarith only [hf,h₆,mul_le_mul_of_nonneg_left
      (abs_le.mp (su2_abs_charPlaq_le_two (v * 1))).2 hr]
  subst r
  have hu' : pin h e 1 1 = 1 := by
    funext l
    by_cases hl : l = e <;> simp [pin,hl,hu]
  have hz (g : G) : child β W h e g 1 / Z 1 =
      Real.exp (β*6 * χ (v*g)) / peakZ (β*6) := by
    have hmiss : Misses e W := by intro U a; simp [W]
    rw [show child β W h e g 1 / Z 1 = _ from realStar_pin β W h e hmiss 1 g,
      hu',star_density β hv]
  let p := v⁻¹
  let q := v⁻¹ * su2NegOne
  have hm : child β W h e p 1 / Z 1 = Real.exp (24 * β) * (child β W h e q 1 / Z 1) := by
    have hn := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one] at hn
    unfold p q
    rw [hz,hz,mul_inv_cancel,mul_inv_cancel_left,charPlaq_one,hn,← mul_div_assoc,
      ← Real.exp_add,show 24*β + β*6 * (-2) = β*6 * 2 by ring]
  have hq : 0 < child β W h e q 1 / Z 1 := by
    rw [hz]
    exact div_pos (Real.exp_pos _) (peak_pos _)
  have hZ : 0 < Z 1 := by
    by_contra! hn
    exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ child β W h e q 1 from (Real.exp_pos _).le) hn)) hq
  have hr' : child β W h e q 1 < child β W h e p 1 :=
    (div_lt_div_iff_of_pos_right hZ).mp (by
      rw [hm]
      exact lt_mul_of_one_lt_left hq (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨p,q,hm,positive_of_compatible β 0 hc h
    (continuous_const.max ((child_cont β hw h e p).sub (child_cont β hw h e q)))
    (fun _ ↦ le_max_left _ _) (V := 1) ?_⟩
  have hf₀ : fill h 1 = 1 := funext hu
  rw [hf₀]
  exact lt_max_of_lt_right (sub_pos.mpr hr')

def rise (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) :=
  average β t Y u Y - average β 0 Y u Y

theorem rise_eq (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) :
    (∫ s in (0:ℝ)..t, remaining β s Y u) = rise β t Y u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ average β s Y u Y) (fun s _ ↦ mean_deriv β u hc s)
    ((remaining_cont β hc u).intervalIntegrable 0 t)

theorem signed_rise (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    average β t Y u (fun V ↦ rise β t Y (fasten T u V) + rise β t Y u) =
      2 * rise β t Y u - average β t Y u (wallSignal β 0 Y u T) := by
  let w := wallSignal β t Y u T
  let z := wallSignal β 0 Y u T
  let d := rise β t Y u
  have e : (fun V ↦ rise β t Y (fasten T u V) + rise β t Y u) =
      fun V ↦ (1 * w V + (-1) * z V) + 2*d := by
    funext V
    unfold w z d rise
    rw [CornerResponseWilson4D.center_redraw β t hc,
      CornerResponseWilson4D.center_redraw β 0 hc]
    ring
  have hw := wallSignal_cont β t hc u T
  have hz := wallSignal_cont β 0 hc u T
  have h : Continuous (fun V ↦ 1 * w V + (-1) * z V) :=
    (continuous_const.mul hw).add (continuous_const.mul hz)
  rw [e,expectation_add β t hc u h continuous_const,
    mean_linear β t hc u hw hz,signal_zero β t hc u,
    mean_on_fiber β t hc u (fun _ ↦ 2*d) _ (fun _ ↦ rfl)]
  unfold d
  ring

theorem rise_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L)
    {t : ℝ} (ht : 0 ≤ t) :
    costAtEnd β t Y u T ≤ H^2 *
      (2 * rise β t Y u - average β t Y u (wallSignal β 0 Y u T)) := by
  have h (V) : cross β t Y u T V ≤ H^2 *
      (rise β t Y (fasten T u V) + rise β t Y u) := by
    let k := fasten T u V
    have hi (h : L → Option G) :=
      (remaining_cont β hc h).intervalIntegrable (μ := MeasureTheory.volume) 0 t
    have hd := drift_time β hc u T V
    have h := intervalIntegral.integral_mono_on ht (f := fun s ↦ drift β Y u T s V ^ 2)
      ((hd.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (((hi k).add (hi u)).const_mul (H^2)) (fun s _ ↦ by
        have h₁ := remaining_nonneg β s hc k
        have h₂ := remaining_nonneg β s hc u
        change (remaining β s Y k - remaining β s Y u)^2 ≤
          H^2 * (remaining β s Y k + remaining β s Y u)
        linarith only [mul_le_mul_of_nonneg_right (remaining_le β s hc k ho) h₁,
          mul_le_mul_of_nonneg_right (remaining_le β s hc u ho) h₂, mul_nonneg h₁ h₂])
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi k) (hi u)] at h
    rw [rise_eq β t hc k,rise_eq β t hc u] at h
    exact h
  have hk : Continuous (cross β t Y u T) := cross_ct β hc u T continuous_const continuous_id'
  have h₁ : Continuous (fun V ↦ rise β t Y (fasten T u V) + rise β t Y u) :=
    ((redraw_cont β t hc hc T u).sub (redraw_cont β 0 hc hc T u)).add continuous_const
  rw [← signed_rise β t hc u T]
  have h₂ := ordered_mean β t hc u hk (g := fun V ↦ H^2 *
    (rise β t Y (fasten T u V) + rise β t Y u) + 0 * (0:ℝ))
    ((continuous_const.mul h₁).add continuous_const) (fun V ↦ by simpa using h V)
  rw [mean_linear β t hc u h₁ (continuous_const (y := (0:ℝ))),zero_mul,add_zero] at h₂
  exact h₂

open Aperanton.CornerResponseWilson4D
  (ordinary_corner finite_turns coeff exact_change gain size_coeff)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_self)

theorem linear_rise (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G) :
    rise β 1 (fun V ↦ t * Y V) h = t * rise β t Y h := by
  have he (r : ℝ) :
      average β r (fun V ↦ t * Y V) h (fun V ↦ t * Y V) = t * average β (r*t) Y h Y := by
    have ht : PinnedHeadTest4D.tilt (fun V ↦ t * Y V) r = PinnedHeadTest4D.tilt Y (r*t) := by
      funext V
      simp [PinnedHeadTest4D.tilt,mul_assoc]
    have hw := mean_linear β (r*t) hc h hc hc t 0
    simp only [zero_mul,add_zero] at hw
    unfold average
    rw [ht]
    exact hw
  unfold rise
  rw [he,he,one_mul,zero_mul,mul_sub]

/-- Only one corner is moved. The lower bound concerns the full rise
on the fixed record, before any subtraction of hidden variation. -/
theorem corner_at_time :
    ∃ (d : ℕ) (β₀ B : ℝ), 0 < β₀ ∧
    ∀ (m : ℕ) [NeZero m], 2*d < m → ∀ (β : ℝ), β₀ ≤ β →
    ∀ (R : ℕ), 16 ≤ R → R/2 + 2 < m →
    ∀ (b σ : Bool) (x : Site4D (cube4 m)) (u v h : Link4D (cube4 m) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
      (∀ l, torusInfDist m x l.1 ≤ d → h l = none) →
      ∀ t : ℝ, 0 ≤ t →
      let Y := origin β R (fun _ ↦ 1) b σ x u v
      128 * R * t - 48*β - B ≤ t * rise β t Y h := by
  obtain ⟨d,β₀,hβ₀,ho⟩ := ordinary_corner
  obtain ⟨T,hn,ht⟩ := finite_turns
  refine ⟨d,β₀,Real.log T.card,hβ₀,?_⟩
  intro m _ hm β hb R hr hR b σ x u v h hu hv hf t ht' Y
  have hp : buffered (fun l ↦ l.1 = x) u v := by
    rintro p ⟨l,hl,he⟩ k hk
    have hd := face_dist p hl hk
    rw [he] at hd
    rw [(hu k).mpr (by omega),(hv k).mpr (by omega)]
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hx : ∀ i, h (x,i) = none :=
    fun i ↦ hf (x,i) (by simp [torusInfDist_self])
  let c : Bool → ℝ := fun _ ↦ 1
  have he (U) (g) :
      t * Y (CornerResponseWilson4D.move b x g U) - t * Y U =
        t * coeff R c b σ * (electricMagnetic b x (CornerResponseWilson4D.move b x g U) -
          electricMagnetic b x U) := by
    rw [← mul_sub,mul_assoc]
    exact congrArg (t * ·) (exact_change β hR c b σ x hp U g)
  have H := gain (hβ₀.le.trans hb) (by omega) b x hx
    (Y := fun V ↦ t * Y V) (continuous_const.mul hc) (t * coeff R c b σ)
    he hn ht (ho m hm β hb h x hf b)
  rw [rise_eq β 1 (Y := fun V ↦ t * Y V) (continuous_const.mul hc) h,
    linear_rise β t hc,abs_mul,abs_of_nonneg ht',
    mul_left_comm (4:ℝ) t, size_coeff (c := c) (by intro;exact zero_lt_one)] at H
  simpa only [c,div_one,mul_comm t] using H

def riseBudget (β a H : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in (0 : ℝ)..a,
    t * (H^2 * (2 * rise β t Y u - average β t Y u (wallSignal β 0 Y u T)))

theorem rise_integrable (β H : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (a : ℝ) :
    IntervalIntegrable (fun t ↦
      t * (H^2 * (2 * rise β t Y u - average β t Y u (wallSignal β 0 Y u T))))
      MeasureTheory.volume 0 a := by
  have hm : Continuous (fun t ↦ average β t Y u Y) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β u hc t).continuousAt
  have he : Continuous (fun t ↦ average β t Y u (wallSignal β 0 Y u T)) := by
    have h := masked_cont β u hc (wallSignal_cont β 0 hc u T) MeasurableSet.univ
    simpa only [Set.indicator_univ] using h
  exact (continuous_id'.mul (continuous_const.mul
    ((continuous_const.mul (hm.sub continuous_const)).sub he))).intervalIntegrable 0 a

theorem integrated_rise_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (T : Finset L)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ t in (0 : ℝ)..a, t * costAtEnd β t Y u T) ≤ riseBudget β a H Y u T := by
  have hsub : Set.uIcc 0 a ⊆ Set.uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  exact intervalIntegral.integral_mono_on ha
    (((costAtEnd_time β hc u T).mono_set hsub).continuousOn_mul continuous_id'.continuousOn)
    (rise_integrable β H hc u T a) (fun t ht ↦
      mul_le_mul_of_nonneg_left (rise_price β hc u ho T ht.1) ht.1)

theorem rise_lower (β H : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) {a A B : ℝ} (ha : 0 ≤ a)
    (hr : ∀ t : ℝ, 0 ≤ t → A*t - B ≤ t * rise β t Y u) :
    H^2 * (A * a^2 / 2 - B * a) ≤ riseBudget β a H Y u T := by
  have hj := (continuous_id'.intervalIntegrable (μ := MeasureTheory.volume) 0 a).const_mul A
  have hk := (hj.sub (intervalIntegrable_const (c := B))).const_mul (H^2)
  have he := intervalIntegral.integral_mono_on ha hk (rise_integrable β H hc u T a)
    (fun t ht ↦ by
      have hw : rise β t Y u ≤ 2 * rise β t Y u -
          average β t Y u (wallSignal β 0 Y u T) := by
        rw [← signed_rise β t hc u T]
        have h₁ : Continuous (fun V ↦ rise β t Y (fasten T u V) + rise β t Y u) :=
          ((redraw_cont β t hc hc T u).sub (redraw_cont β 0 hc hc T u)).add continuous_const
        refine le_trans (mean_on_fiber β t hc u (fun _ ↦ rise β t Y u) _ (fun _ ↦ rfl)).symm.le
          (ordered_mean β t hc u continuous_const h₁ (fun V ↦ ?_))
        refine le_add_of_nonneg_left ?_
        rw [← rise_eq β t hc]
        exact intervalIntegral.integral_nonneg ht.1 (fun s _ ↦ remaining_nonneg β s hc _)
      rw [mul_left_comm t]
      exact mul_le_mul_of_nonneg_left
        ((hr t ht.1).trans (mul_le_mul_of_nonneg_left hw ht.1)) (sq_nonneg H))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hj intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,
    smul_eq_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem price_floor {β R B H a I C : ℝ} (hb : 1 ≤ β) (hR : 1 ≤ R)
    (hH : R ^ 5 ≤ H) (ha : 0 < a) (hC : 1 ≤ C)
    (hi : H ^ 2 * (128 * R * a ^ 2 / 2 - (48 * β + B) * a) ≤ I) (hi' : 0 ≤ I) :
    R^5 ≤ (49 + |B|) * (I + C * β * R^4 / a) := by
  have h₀ := zero_lt_one.trans_le hR
  have h₁ := zero_lt_one.trans_le hb
  have h₂ := zero_lt_one.trans_le hC
  have h₃ : 1 ≤ 49 + |B| := by linarith only [abs_nonneg B]
  rcases le_total (R*a) ((49 + |B|)*β) with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hi')
      (show 0 ≤ 49 + |B| by positivity))
    rw [← mul_div_assoc,le_div_iff₀ ha]
    calc
      R^5 * a = (R*a) * R^4 := by ring
      _ ≤ (49 + |B|)*β * R^4 := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by
        have hd := le_mul_of_one_le_left
          (show 0 ≤ (49+|B|)*β * R^4 by positivity) hC
        linarith only [hd]
  · have h₄ : 1 ≤ R*a := (one_le_mul_of_one_le_of_one_le h₃ hb).trans h
    have h₅ : 1 ≤ R^5 * a := by
      have he := le_self_pow₀ hR (by decide : 5 ≠ (0:ℕ))
      exact h₄.trans (mul_le_mul_of_nonneg_right he ha.le)
    have h₆ : 1 ≤ 64 * R * a - (48*β + B) := by
      linarith only [hb,h,h₄,le_abs_self B, le_mul_of_one_le_right (abs_nonneg B) hb]
    have h₇ : R^5 ≤ I := by
      refine le_trans ?_ hi
      calc
        _ ≤ R^5 * (R^5*a) := le_mul_of_one_le_right (by positivity) h₅
        _ ≤ H^2 * a := by
          rw [← mul_assoc,← sq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH 2) ha.le
        _ ≤ H^2 * a * (64*R*a-(48*β+B)) := le_mul_of_one_le_right (by positivity) h₆
        _ = _ := by ring
    exact h₇.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) h₃))

set_option maxHeartbeats 900000 in
-- The cutoff is chosen before the free assignments and every split time.
/-- The ratio on the right uses the actual compensated increase, with the
unconditional and conditional increases added. This rules out a uniform
estimate of this price, even at one origin. It says nothing adverse about
the squared difference of the variances or the signed prediction itself. -/
theorem rise_obstruction (P : ℝ) (hP : 0 < P) (L₀ : ℝ)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
    let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup (2*l) (fun _ ↦ 0) m
    let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let c : Bool → ℝ := fun _ ↦ 1
    let H := scalePrice β R c
    let M₂ := twoLoopTorusSide 1 K m
    ∀ (b σ : Bool) (x : Site4D (cube4 M₂)) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius x (4*R/5) u → throughRadius x (4*R/5) v →
      ∀ (T : Finset (Link4D (cube4 M₂))) (a : ℝ), 0 < a → a ≤ 1 →
      let Y := origin β R c b σ x u v
      L₀ < q^4 * (riseBudget β a H Y u T + cost c * β * (R : ℝ)^4 / a) := by
  obtain ⟨d,β₀,B,_,hw⟩ := corner_at_time
  let l := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hp : 0 < l :=
    (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup (β_cross := 2*l) (δβ := fun _ ↦ 0)
      le_rfl (fun _ ↦ neg_nonpos.mpr hp.le)).2.2
  let K' := fun m ↦ K m - 3
  have hk' : Tendsto K' atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (n + 3))] with m hm
    unfold K'
    omega
  have hw₀ := eventually_uvAnnulusRadius (M₁ := 1)
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 16 by norm_num) hk'
  filter_upwards [hw₀,hK.eventually (eventually_ge_atTop 3),
    eventually_ge_atTop (256 + 2*d),hβ.eventually (eventually_ge_atTop (max 1 β₀)),
    comparison_prices P,ht.eventually (eventually_gt_atTop
      (10 * ((49 + |B|) * L₀ / P^4)))] with m hh hk hm hb hq ht'
  intro l' β R q c H M₂ b σ x u v hu hv T a ha ha' Y
  have hr : m + R/2 ≤ R+2 := hh.2.1
  have hi : R/2 < twoLoopTorusSide 1 K' m := hh.2.2.1
  have he : M₂ = 8 * twoLoopTorusSide 1 K' m := by
    change twoLoopTorusSide 1 K m = _
    unfold twoLoopTorusSide
    rw [show K m = K' m + 3 from (Nat.sub_add_cancel hk).symm,pow_add]
    ring
  have hR : 128 ≤ R := by omega
  have hb₁ : 1 ≤ β := (le_max_left 1 β₀).trans hb
  have h₁ := hw M₂ (by omega) β ((le_max_right 1 β₀).trans hb) R (by omega) (by omega)
    b σ x u v u hu hv (fun e h ↦ (hu e).mpr (by omega))
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have h₂ := rise_lower β H hc u T (A := 128*R) (B := 48*β+B) ha.le
    (fun t ht ↦ by linarith only [show 128*R*t - 48*β-B ≤ t*rise β t Y u from h₁ t ht])
  have h₃ : 0 ≤ riseBudget β a H Y u T := by
    refine le_trans ?_ (integrated_rise_price β hc u (one_range β hR (by omega)
      c b σ x hu hv) T ha.le ha')
    apply intervalIntegral.integral_nonneg ha.le
    intro t h
    rw [same_record β t hc]
    apply mul_nonneg h.1
    exact intervalIntegral.integral_nonneg h.1 (fun s _ ↦
      WilsonInnerRecord4D.square_pos β t hc u
        (drift_ct β hc u T continuous_const continuous_id'))
  have hH : (R : ℝ)^5 ≤ H := by
    unfold H scalePrice c
    norm_num
    linarith only [show (0:ℝ) ≤ (R : ℝ)^5 by positivity,
      show (0:ℝ) ≤ |β| * (R : ℝ)^3 by positivity]
  have hC : 1 ≤ cost c := by unfold cost c; norm_num
  have hh' := price_floor hb₁ (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R : ℝ))
    hH ha hC h₂ h₃
  have hl : (49 + |B|) * L₀ < P^4 * (1 + ((m:ℝ)*Real.log 2)/10) := by
    rw [mul_comm (P^4),← div_lt_iff₀ (by positivity : 0 < P^4)]
    linarith only [show 10 * ((49+|B|) * L₀/P^4) < (m:ℝ)*Real.log 2 from ht']
  have hu' : (49+|B|) * L₀ < q^4 * (R : ℝ)^5 := hl.trans_le hq.1
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 49 + |B|)
  refine (hu'.trans_le (mul_le_mul_of_nonneg_left hh' (by positivity))).trans_eq ?_
  ring

end
end Aperanton.WilsonTiltOriginCheck4D
