import Aperanton.TheStartingPredictionAndIntegratedSlopeOnTheFifthWilsonWall4D

/-!
# The signed change of the variance at a Wilson wall

The inner tilt can differ from the law that samples the record. We compute the
change with its own normalization and keep a signed endpoint in the energy.
-/

namespace Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D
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



def scatter (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (f : Ω → ℝ) :=
  average β t Y u (fun V ↦ f V ^ 2) - average β t Y u f ^ 2

theorem avg_sub (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) :
    average β t Y u (fun V ↦ f V - g V) = average β t Y u f - average β t Y u g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using mean_linear β t hc u hf hg 1 (-1)

theorem shifted_square (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (b : ℝ) :
    average β t Y u (fun V ↦ (f V - b)^2) =
      scatter β t Y u f + (average β t Y u f - b)^2 := by
  have h : Continuous (fun V ↦ 1 * f V ^ 2 + (-2*b) * f V) :=
    (continuous_const.mul (hf.pow 2)).add (continuous_const.mul hf)
  rw [show (fun V ↦ (f V - b)^2) = fun V ↦
    (1 * f V ^ 2 + (-2*b) * f V) + b^2 by funext; ring,
    expectation_add β t hc u h continuous_const,
    mean_linear β t hc u (f := fun V ↦ f V ^ 2) (hf.pow 2) hf,
    mean_on_fiber β t hc u (fun _ ↦ b^2) (b^2) (fun _ ↦ rfl)]
  unfold scatter
  ring

def vWall (β s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  remaining β s Y (fasten T u V)

theorem vWall_cont (β s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) : Continuous (vWall β s Y u T) :=
  (redraw_cont β s hc (hc.pow 2) T u).sub ((redraw_cont β s hc hc T u).pow 2)

/-- Center before squaring at the inner tilt. All the functions are evaluated
at the very same held field, including the second moment. -/
theorem square_change (β s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    let h := fasten T u V
    let m := average β s Y u Y
    drift β Y u T s V =
      (average β s Y h (fun X ↦ Y X ^ 2) - average β s Y u (fun X ↦ Y X ^ 2)) -
        (average β s Y h Y ^ 2 - m^2) ∧
    drift β Y u T s V =
      redraw β s Y T u (fun X ↦ (Y X - m)^2) V - remaining β s Y u -
        wallSignal β s Y u T V ^ 2 := by
  intro h m
  constructor
  · unfold drift remaining m h
    ring
  · rw [CornerResponseWilson4D.center_redraw β s hc]
    unfold redraw
    rw [shifted_square β s hc _ hc]
    change remaining β s Y h - remaining β s Y u =
      remaining β s Y h + (average β s Y h Y - m)^2 - remaining β s Y u -
        (average β s Y h Y - m)^2
    ring

theorem drift_average (β s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    average β s Y u (drift β Y u T s) = -wallEnergy β s Y u T := by
  let m := average β s Y u Y
  let f := fun V ↦ (Y V - m)^2
  have hf : Continuous f := (hc.sub continuous_const).pow 2
  have hr := redraw_mask β s hc hf T u u (fun _ _ ↦ rfl)
    MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
  rw [Set.indicator_univ,Set.indicator_univ] at hr
  have he : drift β Y u T s = fun V ↦
      redraw β s Y T u f V - remaining β s Y u - wallSignal β s Y u T V ^ 2 :=
    funext fun V ↦ (square_change β s hc u T V).2
  have h := redraw_cont β s hc hf T u
  rw [he,avg_sub β s hc u
      (f := fun V ↦ redraw β s Y T u f V - remaining β s Y u)
      (g := fun V ↦ wallSignal β s Y u T V ^ 2) (h.sub continuous_const)
      ((wallSignal_cont β s hc u T).pow 2),
    avg_sub β s hc u h continuous_const,← hr,
    mean_on_fiber β s hc u (fun _ ↦ remaining β s Y u) _ (fun _ ↦ rfl)]
  unfold f
  rw [shifted_square β s hc u hc m]
  unfold m
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  change remaining β s Y u - remaining β s Y u - wallEnergy β s Y u T = _
  rw [sub_self,zero_sub]

theorem scatter_drift (β s t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    average β t Y u (fun V ↦ drift β Y u T s V ^ 2) =
      scatter β t Y u (vWall β s Y u T) +
        (average β t Y u (drift β Y u T s))^2 := by
  have h := vWall_cont β s hc u T
  have he : drift β Y u T s = fun V ↦ vWall β s Y u T V - remaining β s Y u := rfl
  rw [he,shifted_square β t hc u h,avg_sub β t hc u h continuous_const,
    mean_on_fiber β t hc u (fun _ ↦ remaining β s Y u) _ (fun _ ↦ rfl)]

theorem diagonal (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    average β t Y u (fun V ↦ drift β Y u T t V ^ 2) =
      scatter β t Y u (vWall β t Y u T) + wallEnergy β t Y u T ^ 2 := by
  rw [scatter_drift β t t hc,drift_average β t hc,neg_sq]

theorem wall_transport (β s t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : Continuous f)
    (fixed : ∀ V W, f (fill (fasten T u V) W) = f V) :
    (∫ r in s..t, average β r Y u (fun V ↦ f V * wallSignal β r Y u T V)) =
      average β t Y u f - average β s Y u f := by
  have h : Continuous (covPath β Y u Set.univ f) := cov_cont β u hc hf MeasurableSet.univ
  have e (r) := wall_test β r hc hf u T fixed
  simp_rw [← e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ average_deriv β u hc hf MeasurableSet.univ r)
    (h.intervalIntegrable s t)]
  simp only [Set.indicator_univ]

def correction (β s t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ r in s..t, average β r Y u (fun V ↦ drift β Y u T s V * wallSignal β r Y u T V)

theorem mixed_time (β s t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    average β t Y u (fun V ↦ drift β Y u T s V ^ 2) =
      scatter β t Y u (vWall β s Y u T) +
        (correction β s t Y u T - wallEnergy β s Y u T)^2 := by
  have h : Continuous (drift β Y u T s) := (vWall_cont β s hc u T).sub continuous_const
  have hf (V W) : drift β Y u T s (fill (fasten T u V) W) = drift β Y u T s V := by
    have e : fasten T u (fill (fasten T u V) W) = fasten T u V := by
      funext l
      by_cases hl : l ∈ T <;> simp [fasten,hl,fill]
    simp only [drift,e]
  unfold correction
  rw [scatter_drift β s t hc,wall_transport β s t hc u T h hf,drift_average β s hc]
  ring

theorem mixed_cost (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    costAtEnd β t Y u T =
      ∫ s in (0:ℝ)..t, (scatter β t Y u (vWall β s Y u T) +
        (correction β s t Y u T - wallEnergy β s Y u T)^2) := by
  rw [same_record β t hc]
  exact intervalIntegral.integral_congr fun s _ ↦ mixed_time β s t hc u T



local notation "I₁" => Set.Icc (0 : ℝ) 1

def offCenter (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (s : ℝ) (V : Ω) :=
  drift β Y u T s V - average β t Y u (drift β Y u T s)

def centeredCross (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ s in (0 : ℝ)..t, offCenter β t Y u T s V ^ 2

def centeredCost (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β t Y u (centeredCross β t Y u T)

theorem offCenter_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t s : P → ℝ} (ht : Continuous t) (hs : Continuous s) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ offCenter β (t p) Y u T (s p) (Z p)) :=
  (drift_ct β hc u T hs hz).sub
    (fixed_parameter β hc ht u (f := fun p ↦ drift β Y u T (s p))
      (drift_ct β hc u T (hs.comp continuous_fst) continuous_snd))

theorem centered_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ centeredCross β (t p) Y u T (Z p)) := by
  let _ := unit_finite
  simp only [centeredCross,unit_time]
  exact ht.mul (continuous_integral_compact MeasureTheory.volume
    (fun p (r : I₁) ↦ offCenter β (t p) Y u T (t p * r) (Z p) ^ 2)
    ((offCenter_ct β hc u T (ht.comp continuous_fst) ((ht.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) (hz.comp continuous_fst)).pow 2))

theorem centered_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    IntervalIntegrable (fun t ↦ centeredCost β t Y u T) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact fixed_parameter β hc (t := fun r : I₁ ↦ (r : ℝ)) continuous_subtype_val u
    (f := fun r ↦ centeredCross β (r : ℝ) Y u T)
    (centered_ct β hc u T (continuous_subtype_val.comp continuous_fst) continuous_snd)

/-- The posterior in the integral on the right is held at the outer endpoint. -/
theorem exchange (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    centeredCost β t Y u T =
      ∫ s in (0 : ℝ)..t, average β t Y u (fun V ↦ offCenter β t Y u T s V ^ 2) := by
  let _ := unit_finite
  let w := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field u)
  let F := fun V (r : I₁) ↦ w V * offCenter β t Y u T (t * r) (fill u V) ^ 2
  have hf : Continuous (fun z : Ω × I₁ ↦ F z.1 z.2) :=
    (hw.comp continuous_fst).mul
      ((offCenter_ct β hc u T continuous_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
        ((pin_field u).comp continuous_fst)).pow 2)
  have hs := integral_integral_swap (f := F)
    (integrable_cont (ν := (π₀).prod (MeasureTheory.volume : Measure I₁)) hf)
  change (∫ V, (∫ r : I₁, F V r) ∂π₀) =
    ∫ r : I₁, ∫ V, F V r ∂π₀ at hs
  unfold centeredCost average meanAt
  rw [unit_time,integral_div,← mul_div_assoc]
  congr 1
  unfold parent
  refine Eq.trans (b := t * ∫ V, (∫ r : I₁, F V r) ∂π₀) ?_ ?_
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun V ↦ ?_)
    change wilsonBoltzmann4D χ β (fill u V) *
      (PinnedHeadTest4D.tilt Y t (fill u V) * centeredCross β t Y u T (fill u V)) = _
    simp only [centeredCross,unit_time,F,w,integral_const_mul]
    ring
  rw [hs]
  congr 1
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  simp only [F,w,mul_assoc]
  rfl

theorem variance_only (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    centeredCost β t Y u T =
      ∫ s in (0:ℝ)..t, scatter β t Y u (vWall β s Y u T) := by
  rw [exchange β t hc]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h : Continuous (drift β Y u T s) := (vWall_cont β s hc u T).sub continuous_const
  unfold offCenter
  rw [shifted_square β t hc u h,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  unfold scatter
  rw [scatter_drift β s t hc]
  exact add_sub_cancel_right _ _

theorem interval_square (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn f (Set.Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, f s)^2 ≤ t * ∫ s in (0 : ℝ)..t, f s ^ 2 := by
  rcases ht.eq_or_lt with he|ht
  · simp [← he]
  let z := (∫ s in (0 : ℝ)..t, f s) / t
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.le hc
  have hj : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.le (hc.pow 2)
  have h := intervalIntegral.integral_mono_on ht.le
    ((hi.const_mul (2*z)).sub (intervalIntegrable_const (c := z^2))) hj
    (fun s _ ↦ by linarith only [sq_nonneg (f s - z)])
  rw [intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at h
  unfold z at h
  field_simp at h
  linarith only [h]

theorem centered_price (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {t : ℝ} (ht : 0 ≤ t) :
    scatter β t Y u (fun V ↦ wallSignal β t Y u T V - wallSignal β 0 Y u T V) ≤
      t * centeredCost β t Y u T := by
  let f := fun V ↦ wallSignal β t Y u T V - wallSignal β 0 Y u T V
  let b := fun s ↦ average β t Y u (drift β Y u T s)
  let c := ∫ s in (0:ℝ)..t, b s
  have hf : Continuous f := (wallSignal_cont β t hc u T).sub (wallSignal_cont β 0 hc u T)
  have hb : ContinuousOn b (Set.Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc continuous_const u
      (f := fun s : Set.Icc (0:ℝ) t ↦ drift β Y u T s)
      (drift_ct β hc u T (continuous_subtype_val.comp continuous_fst) continuous_snd)
  have hl (V : Ω) : (f V - c)^2 ≤ t * centeredCross β t Y u T V := by
    have hd := drift_time β hc u T V
    have h := interval_square (fun s ↦ drift β Y u T s V - b s) ht (hd.continuousOn.sub hb)
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable_of_Icc ht hb),drift_integral β t hc] at h
    exact h
  have hk : Continuous (centeredCross β t Y u T) :=
    centered_ct β hc u T continuous_const continuous_id'
  have h := ordered_mean β t hc u (f := fun V ↦ (f V - c)^2)
    (g := fun V ↦ t * centeredCross β t Y u T V) ((hf.sub continuous_const).pow 2)
    (continuous_const.mul hk) hl
  rw [shifted_square β t hc u hf c,expectation_scale β t hc u hk] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h



theorem cross_square (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) :
    average β t Y u (fun V ↦ (f V - g V)^2) =
    average β t Y u (fun V ↦ f V ^ 2) + average β t Y u (fun V ↦ g V ^ 2) -
      2 * average β t Y u (fun V ↦ g V * f V) := by
  rw [show (fun V ↦ (f V - g V)^2) =
    fun V ↦ (f V ^ 2 + g V ^ 2) - 2 * (g V * f V) by funext; ring,
    avg_sub β t hc u (f := fun V ↦ f V ^ 2 + g V ^ 2) (g := fun V ↦ 2 * (g V * f V))
      ((hf.pow 2).add (hg.pow 2)) (continuous_const.mul (hg.mul hf)),
    expectation_add β t hc u (f := fun V ↦ f V ^ 2) (g := fun V ↦ g V ^ 2)
      (hf.pow 2) (hg.pow 2),expectation_scale β t hc u (f := fun V ↦ g V * f V) (hg.mul hf)]

theorem between (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    let z := wallSignal β 0 Y u T
    let g := wallSignal β t Y u T
    scatter β t Y u (fun V ↦ g V - z V) =
      wallEnergy β t Y u T + scatter β t Y u z - 2 * covPath β Y u Set.univ z t := by
  intro z g
  have hz : Continuous z := wallSignal_cont β 0 hc u T
  have hg : Continuous g := wallSignal_cont β t hc u T
  have he := wall_test β t hc hz u T (signal_fixed β 0 Y u (Finset.Subset.refl T) u)
  unfold scatter
  rw [cross_square β t hc u hg hz,avg_sub β t hc u hg hz,he]
  have h₀ : average β t Y u g = 0 := signal_zero β t hc u T
  rw [h₀]
  unfold wallEnergy g
  ring

theorem start_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (fun t ↦ scatter β t Y u (wallSignal β 0 Y u T))
      MeasureTheory.volume 0 1 := by
  let z := wallSignal β 0 Y u T
  have hz : Continuous z := wallSignal_cont β 0 hc u T
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact (fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun _ ↦ fun V ↦ z V ^ 2) ((hz.pow 2).comp continuous_snd)).sub
    ((fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun _ ↦ z) (hz.comp continuous_snd)).pow 2)

/-- The endpoint and the initial variance have opposite signs. Only the
variance across records of the conditional variance is charged here. -/
theorem retained_start (β a : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume 0 1) :
    let z := wallSignal β 0 Y u T
    (∫ t in (0:ℝ)..a, wallEnergy β t Y u T) +
      (∫ t in (0:ℝ)..a, scatter β t Y u z) ≤
      (∫ t in (0:ℝ)..a, t * centeredCost β t Y u T) + 2 * average β a Y u z := by
  intro z
  have hz : Continuous z := wallSignal_cont β 0 hc u T
  have hsub : Set.uIcc 0 a ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  have hw' := hw.mono_set hsub
  have hv := (start_time β hc u T).mono_set hsub
  have hi := ((centered_time β hc u T).mono_set hsub).continuousOn_mul continuous_id'.continuousOn
  have hc' := (cov_cont β u hc hz MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) 0 a
  have he := intervalIntegral.integral_mono_on ha (hw'.add hv) (hi.add (hc'.const_mul 2))
    (fun t ht ↦ by
      have h := centered_price β hc u T ht.1
      rw [between β t hc u T] at h
      exact sub_le_iff_le_add.mp h)
  rw [intervalIntegral.integral_add hw' hv,intervalIntegral.integral_add hi (hc'.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ average_deriv β u hc hz MeasurableSet.univ r) hc',
    Set.indicator_univ,signal_zero β 0 hc u T,sub_zero] at he
  exact he



/-- Time-dependent anchor. The derivative of the weight contributes the
linear term. Its primitive is zero at both ends by the reference center. -/
def flux (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (t : ℝ) :=
  let z := wallSignal β 0 Y u T
  2 * (1-t)^2 * covPath β Y u Set.univ z t -
    4 * (1-t) * average β t Y u z

theorem flux_integral (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (flux β Y u T) MeasureTheory.volume 0 1 ∧
      (∫ t in (0:ℝ)..1, flux β Y u T t) = 0 := by
  let z := wallSignal β 0 Y u T
  have hz : Continuous z := wallSignal_cont β 0 hc u T
  have hd (t : ℝ) : HasDerivAt (fun s ↦ average β s Y u z)
      (covPath β Y u Set.univ z t) t := by
    simpa only [Set.indicator_univ] using average_deriv β u hc hz MeasurableSet.univ t
  have ha : Continuous (fun s ↦ average β s Y u z) :=
    continuous_iff_continuousAt.2 (fun t ↦ (hd t).continuousAt)
  have hv : Continuous (flux β Y u T) :=
    ((continuous_const.mul ((continuous_const.sub continuous_id').pow 2)).mul
      (cov_cont β u hc hz MeasurableSet.univ)).sub
      ((continuous_const.mul (continuous_const.sub continuous_id')).mul ha)
  have h (t : ℝ) : HasDerivAt (fun s ↦ 2 * (1-s)^2 * average β s Y u z)
      (flux β Y u T t) t := by
    have h₁ := ((((hasDerivAt_id' t).const_sub (1:ℝ)).pow 2).const_mul (2:ℝ)).mul (hd t)
    apply h₁.congr_deriv
    unfold flux z
    norm_num
    ring
  have hi := hv.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) hi]
  unfold z
  rw [signal_zero β 0 hc u]
  ring

def refund (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β t Y u (fun V ↦ ((1-t) * wallSignal β 0 Y u T V - 2)^2)

theorem refund_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (fun t ↦ refund β t Y u T) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ ((1-(t:ℝ)) * wallSignal β 0 Y u T V - 2)^2)
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((wallSignal_cont β 0 hc u T).comp continuous_snd)).sub continuous_const).pow 2)

theorem anchor (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    let g := wallSignal β t Y u T
    let z := wallSignal β 0 Y u T
    (1-t)^2 * wallEnergy β t Y u T + refund β t Y u T =
      (1-t)^2 * average β t Y u (fun V ↦ (g V - z V)^2) + flux β Y u T t + 4 := by
  intro g z
  have hg : Continuous g := wallSignal_cont β t hc u T
  have hz : Continuous z := wallSignal_cont β 0 hc u T
  have he : refund β t Y u T =
      (1-t)^2 * initialEnergy β t Y u T - 4*(1-t)*average β t Y u z + 4 := by
    have hf : Continuous (fun V ↦ (1-t)^2 * z V ^ 2 - 4*(1-t)*z V) :=
      (continuous_const.mul (hz.pow 2)).sub (continuous_const.mul hz)
    change average β t Y u (fun V ↦ ((1-t)*z V - 2)^2) = _
    rw [show (fun V ↦ ((1-t)*z V - 2)^2) =
      fun V ↦ ((1-t)^2 * z V ^ 2 - 4*(1-t)*z V) + 4 by funext; ring,
      expectation_add β t hc u hf continuous_const,
      avg_sub β t hc u (f := fun V ↦ (1-t)^2 * z V ^ 2) (g := fun V ↦ 4*(1-t)*z V)
        (continuous_const.mul (hz.pow 2)) (continuous_const.mul hz),
      expectation_scale β t hc u (f := fun V ↦ z V ^ 2) (hz.pow 2),expectation_scale β t hc u hz,
      mean_on_fiber β t hc u (fun _ ↦ 4) 4 (fun _ ↦ rfl)]
    rfl
  have h := wall_test β t hc hz u T (signal_fixed β 0 Y u (Finset.Subset.refl T) u)
  rw [he,cross_square β t hc u hg hz]
  unfold flux
  dsimp only
  rw [h]
  unfold wallEnergy initialEnergy z g
  ring

def debit (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  (1-t)^2 * t * costAtEnd β t Y u T - refund β t Y u T

theorem debit_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (fun t ↦ debit β t Y u T) MeasureTheory.volume 0 1 :=
  ((costAtEnd_time β hc u T).continuousOn_mul
    ((((continuous_const.sub continuous_id').pow 2).mul continuous_id').continuousOn)).sub
      (refund_time β hc u T)

/-- One signed square, including the initial reading. The term with weight
two times t carries the rest of the interval. -/
theorem full_wall (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    (hw : IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume 0 1) :
    (∫ t in (0:ℝ)..1, wallEnergy β t Y u T) ≤
      (∫ t in (0:ℝ)..1, debit β t Y u T) + 4 +
        2 * ∫ t in (0:ℝ)..1, t * wallEnergy β t Y u T := by
  obtain ⟨hi,he⟩ := flux_integral β hc u T
  have hj := debit_time β hc u T
  have hk := hw.continuousOn_mul continuous_id'.continuousOn
  have hl : IntervalIntegrable (fun _ ↦ (4:ℝ)) MeasureTheory.volume (0:ℝ) 1 :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on zero_le_one hw
    (((hj.add hi).add hl).add (hk.const_mul 2)) (fun t ht ↦ by
      let g := wallSignal β t Y u T
      let z := wallSignal β 0 Y u T
      have hg : Continuous g := wallSignal_cont β t hc u T
      have hz : Continuous z := wallSignal_cont β 0 hc u T
      have hv : Continuous (cross β t Y u T) := cross_ct β hc u T continuous_const continuous_id'
      have hp := ordered_mean β t hc u (f := fun V ↦ (g V - z V)^2)
        (g := fun V ↦ t * cross β t Y u T V) ((hg.sub hz).pow 2)
        (continuous_const.mul hv) (fun V ↦ (integrated_drift β hc u ho T V ht.1 ht.2).1)
      rw [expectation_scale β t hc u hv] at hp
      have h₀ : average β t Y u (fun V ↦ (g V - z V)^2) ≤ t * costAtEnd β t Y u T := hp
      have hw' := anchor β t hc u T
      change wallEnergy β t Y u T ≤
        debit β t Y u T + flux β Y u T t + 4 + 2 * (t * wallEnergy β t Y u T)
      unfold debit
      unfold g z at h₀
      dsimp only at hw'
      linarith only [hw',mul_le_mul_of_nonneg_left h₀ (sq_nonneg (1-t)),
        mul_nonneg (sq_nonneg t) (wall_nonneg β t hc u T)])
  rw [intervalIntegral.integral_add ((hj.add hi).add hl) (hk.const_mul _),
    intervalIntegral.integral_add (hj.add hi) hl,intervalIntegral.integral_add hj hi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,he,add_zero,
    sub_zero,one_smul] at h
  exact h



theorem signal_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ wallSignal β (t p) Y u T (Z p)) := by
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
  have h₂ := fixed_parameter β hc ht u (f := fun _ ↦ Y) (hc.comp continuous_snd)
  simp_rw [CornerResponseWilson4D.center_redraw β _ hc]
  exact h₁.sub h₂

theorem energy_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    IntervalIntegrable (fun t ↦ wallEnergy β t Y u T) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ wallSignal β (t:ℝ) Y u T V ^ 2)
    ((signal_ct β hc u T (continuous_subtype_val.comp continuous_fst) continuous_snd).pow 2)

/-- Both endpoints use the same raw wall history. The integral of the
difference is taken before squaring, even for the backward interval. -/
def movement (β s t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ r in s..t, drift β Y u T r V

theorem movement_eq (β s t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    movement β s t Y u T V = wallSignal β t Y u T V - wallSignal β s Y u T V :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ wallSignal β r Y u T V) (fun r _ ↦ score_change β r hc u T V)
    ((drift_time β hc u T V).intervalIntegrable s t)

def wing (β s a b t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  (a*t+b)^2 * average β t Y u (fun V ↦ movement β s t Y u T V ^ 2) -
    average β t Y u (fun V ↦ ((a*t+b) * wallSignal β s Y u T V + 2*a)^2)

def flow (β s a b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (t : ℝ) :=
  let z := wallSignal β s Y u T
  2 * (a*t+b)^2 * covPath β Y u Set.univ z t +
    4 * a * (a*t+b) * average β t Y u z

theorem flow_integral (β s a b : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    let z := wallSignal β s Y u T
    IntervalIntegrable (flow β s a b Y u T) MeasureTheory.volume 0 1 ∧
      (∫ t in (0:ℝ)..1, flow β s a b Y u T t) =
        2 * (a+b)^2 * average β 1 Y u z - 2 * b^2 * average β 0 Y u z := by
  intro z
  have hz : Continuous z := wallSignal_cont β s hc u T
  have hd (t : ℝ) : HasDerivAt (fun r ↦ average β r Y u z)
      (covPath β Y u Set.univ z t) t := by
    simpa only [Set.indicator_univ] using average_deriv β u hc hz MeasurableSet.univ t
  have ha : Continuous (fun r ↦ average β r Y u z) :=
    continuous_iff_continuousAt.2 (fun r ↦ (hd r).continuousAt)
  have hw : Continuous (fun t : ℝ ↦ a*t+b) :=
    (continuous_const.mul continuous_id').add continuous_const
  have hv : Continuous (flow β s a b Y u T) :=
    ((continuous_const.mul (hw.pow 2)).mul (cov_cont β u hc hz MeasurableSet.univ)).add
      ((continuous_const.mul hw).mul ha)
  have h (t : ℝ) : HasDerivAt (fun r ↦ 2 * (a*r+b)^2 * average β r Y u z)
      (flow β s a b Y u T t) t := by
    have h₁ := (((((hasDerivAt_id' t).const_mul a).add_const b).pow 2).const_mul (2:ℝ)).mul (hd t)
    apply h₁.congr_deriv
    unfold flow z
    norm_num
    ring
  have hi := hv.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t) hi]
  ring

theorem wing_balance (β s a b t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    wing β s a b t Y u T + flow β s a b Y u T t + 4 * a^2 =
      (a*t+b)^2 * wallEnergy β t Y u T := by
  let z := wallSignal β s Y u T
  let g := wallSignal β t Y u T
  let w := a*t+b
  have hz : Continuous z := wallSignal_cont β s hc u T
  have hg : Continuous g := wallSignal_cont β t hc u T
  have he : average β t Y u (fun V ↦ (w*z V + 2*a)^2) =
      w^2 * average β t Y u (fun V ↦ z V ^ 2) + 4*a*w*average β t Y u z + 4*a^2 := by
    have hf : Continuous (fun V ↦ w^2 * z V ^ 2 + 4*a*w*z V) :=
      (continuous_const.mul (hz.pow 2)).add (continuous_const.mul hz)
    rw [show (fun V ↦ (w*z V + 2*a)^2) =
      fun V ↦ (w^2 * z V ^ 2 + 4*a*w*z V) + 4*a^2 by funext; ring,
      expectation_add β t hc u hf continuous_const,
      mean_linear β t hc u (f := fun V ↦ z V ^ 2) (hz.pow 2) hz,
      mean_on_fiber β t hc u (fun _ ↦ 4*a^2) (4*a^2) (fun _ ↦ rfl)]
  have h := wall_test β t hc hz u T (signal_fixed β s Y u (Finset.Subset.refl T) u)
  have hh : movement β s t Y u T = fun V ↦ g V - z V := funext (movement_eq β s t hc u T)
  unfold wing flow
  dsimp only
  rw [hh,cross_square β t hc u hg hz,he,h]
  unfold wallEnergy w z g
  ring

def twoEnds (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  8 + ∫ t in (0:ℝ)..1, (wing β 0 (-1) 1 t Y u T + wing β 1 1 0 t Y u T)

theorem ends_eq (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    twoEnds β Y u T =
      ∫ t in (0:ℝ)..1, ((1-t)^2 + t^2) * wallEnergy β t Y u T := by
  obtain ⟨il,hl⟩ := flow_integral β 0 (-1) 1 hc u T
  obtain ⟨ir,hr⟩ := flow_integral β 1 1 0 hc u T
  rw [signal_zero β 0 hc u T] at hl
  rw [signal_zero β 1 hc u T] at hr
  let W := fun t ↦ wallEnergy β t Y u T
  have hj : IntervalIntegrable (fun t : ℝ ↦ ((1-t)^2 + t^2) * W t)
      MeasureTheory.volume 0 1 :=
    (energy_time β hc u T).continuousOn_mul
      ((((continuous_const.sub continuous_id').pow 2).add (continuous_id'.pow 2)).continuousOn)
  have hk : IntervalIntegrable (fun _ ↦ (8:ℝ)) MeasureTheory.volume (0:ℝ) 1 :=
    intervalIntegrable_const
  have h : (fun t ↦ wing β 0 (-1) 1 t Y u T + wing β 1 1 0 t Y u T) =
      fun t ↦ ((1-t)^2 + t^2) * W t - flow β 0 (-1) 1 Y u T t - flow β 1 1 0 Y u T t - 8 := by
    funext t
    unfold W
    linarith only [wing_balance β 0 (-1) 1 t hc u T, wing_balance β 1 1 0 t hc u T]
  rw [twoEnds,h,intervalIntegral.integral_sub ((hj.sub il).sub ir) hk,
    intervalIntegral.integral_sub (hj.sub il) ir,intervalIntegral.integral_sub hj il,
    hl,hr,intervalIntegral.integral_const,smul_eq_mul]
  unfold W
  ring



theorem two_sides (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    let A := twoEnds β Y u T
    let W := ∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u T
    A ≤ W ∧ W ≤ 2*A := by
  intro A W
  have h := energy_time β hc u T
  have h' : IntervalIntegrable (fun t : ℝ ↦ ((1-t)^2 + t^2) * wallEnergy β t Y u T)
      MeasureTheory.volume 0 1 :=
    h.continuousOn_mul ((((continuous_const.sub continuous_id').pow 2).add
      (continuous_id'.pow 2)).continuousOn)
  unfold A W
  rw [ends_eq β hc,intervalIntegral.integral_comp_sub_left
    (f := fun t ↦ wallEnergy β t Y u T),sub_self,sub_zero]
  constructor
  · exact intervalIntegral.integral_mono_on zero_le_one h' h (fun t ht ↦
      mul_le_of_le_one_left (wall_nonneg β t hc u T)
      (by linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one h (h'.const_mul _) ?_
  intro t _
  linarith only [mul_nonneg (sq_nonneg (2*t-1)) (wall_nonneg β t hc u T)]

def allEnds (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) :=
  SignedOrderWilson4D.total 5 q fun i ↦ twoEnds β Y u (T i)

theorem five_walls (β : ℝ) {q : ℝ} (hq : 0 ≤ q) {Y : Ω → ℝ}
    (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L) :
    allEnds β q Y u T ≤ wallPrice β q Y u 5 T ∧
      wallPrice β q Y u 5 T ≤ 2 * allEnds β q Y u T := by
  unfold allEnds wallPrice SignedOrderWilson4D.total
  constructor
  · exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (two_sides β hc u (T i)).1 (pow_nonneg hq i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (two_sides β hc u (T i)).2 (pow_nonneg hq i)

set_option maxHeartbeats 900000 in
/- Two-sided transfer to the five signed costs of the variance changes.
The transfer does not bound their size uniformly in the cutoff. -/
theorem physical_ends {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    q * R ≤ 1 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let clean := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    clean ≤ 3*A + ε*n/4 ∧ A ≤ 3/2*clean + ε*n/4 := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (M₁ := M₁) (1/5) (by norm_num) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε] with m hm
  intro R β M₂ q
  refine ⟨hm.1,?_⟩
  intro n b σ x sep u v hu hv E he Y Z clean A
  have heq := hm.2 n b σ x sep u v hu hv E he
  let W := ∑ j, wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D)
  have h₁ : |W - clean| ≤ 1/5 * (clean + W + ε * n) := heq.1.trans heq.2
  have hq : 0 ≤ q := by unfold q; positivity
  have hZ (j : Fin n) : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have ha : A ≤ W := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    (five_walls β hq (hZ j) (u j) (nearPair (x j) R D)).1
  have hw : W ≤ 2*A := by
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      (five_walls β hq (hZ j) (u j) (nearPair (x j) R D)).2
  constructor
  · linarith only [(abs_le.mp h₁).1,hw]
  · linarith only [(abs_le.mp h₁).2,ha]



def rawSquare (β s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  redraw β s Y T u (fun X ↦ Y X ^ 2) V - average β s Y u (fun X ↦ Y X ^ 2)

def centralSquare (β s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  let m := average β s Y u Y
  redraw β s Y T u (fun X ↦ (Y X - m)^2) V - remaining β s Y u

theorem shifted_reading (β s : ℝ) {Y Z : Ω → ℝ} (hy : Continuous Y)
    (hz : Continuous Z) (u : L → Option G) {A : ℝ} (hh : shiftOn u Y Z A)
    (T : Finset L) (V : Ω) :
    let W := fill u V
    drift β Y u T s W = drift β Z u T s W ∧
      centralSquare β s Y u T W = centralSquare β s Z u T W ∧
      rawSquare β s Y u T W =
        rawSquare β s Z u T W + 2*A * wallSignal β s Z u T W := by
  intro W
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
  have hd : drift β Y u T s W = drift β Z u T s W := by
    unfold drift
    rw [hs.variance β s hy hz,hh.variance β s hy hz]
  refine ⟨hd,?_,?_⟩
  · have hy' := (square_change β s hy u T W).2
    have hz' := (square_change β s hz u T W).2
    rw [hd,he] at hy'
    unfold centralSquare
    linarith only [hy',hz']
  · have hy' := (square_change β s hy u T W).1
    have hz' := (square_change β s hz u T W).1
    rw [hd,hs.center β s hz,hh.center β s hz] at hy'
    rw [CornerResponseWilson4D.center_redraw β s hz]
    unfold rawSquare redraw
    linarith only [hy',hz']

/-- Every other ordered head contributes only the held offset in this
single-origin law. That offset survives in the raw second moment. -/
theorem tuple_squares (β : ℝ) {R : ℕ} (hR : 4 ≤ R) {n : ℕ} (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (j : Fin n)
    {u : L → Option G} (hu : throughRadius (x j) (4 * R / 5) u) (v : L → Option G) :
    let Y := mixed β (source β R c b σ x) u v
    let Z := origin β R c (b j) (σ j) (x j) u v
    ∃ A, shiftOn u Y Z A ∧ ∀ (T : Finset L) (s t : ℝ),
      costAtEnd β t Y u T = costAtEnd β t Z u T ∧
      ∀ V : Ω,
        let W := fill u V
        centralSquare β s Y u T W = centralSquare β s Z u T W ∧
        rawSquare β s Y u T W =
          rawSquare β s Z u T W + 2*A * wallSignal β s Z u T W := by
  intro Y Z
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  obtain ⟨A,h⟩ := HeldOriginWilson4D.selected β hR c b σ x hs j hu v
  refine ⟨A,h,?_⟩
  intro T s t
  refine ⟨?_,fun V ↦ (shifted_reading β s hy hz u h T V).2⟩
  apply h.test
  intro V
  unfold cross
  exact intervalIntegral.integral_congr fun r _ ↦
    congrArg (fun z : ℝ ↦ z^2) (shifted_reading β r hy hz u h T V).1



theorem responsive (β s r : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    HasDerivAt (fun t ↦ average β t Y u (vWall β s Y u T))
      (average β r Y u (fun V ↦ vWall β s Y u T V * wallSignal β r Y u T V)) r := by
  have hf := vWall_cont β s hc u T
  have he (V W) : vWall β s Y u T (fill (fasten T u V) W) = vWall β s Y u T V := by
    have h : fasten T u (fill (fasten T u V) W) = fasten T u V := by
      funext l
      by_cases hl : l ∈ T <;> simp [fasten,hl,fill]
    simp only [vWall,h]
  have h := average_deriv β u hc hf MeasurableSet.univ r
  rw [Set.indicator_univ,wall_test β r hc hf u T he] at h
  exact h

/-- Fix the inner variance at s. The lower endpoint of the forward
triangle is charged at its own time; the other endpoint is arbitrary. -/
theorem weighted_transport (β s e : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) {w w' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hd : Continuous w') :
    let v := vWall β s Y u T
    (∫ t in s..e, w t * average β t Y u (fun V ↦ v V * wallSignal β t Y u T V)) =
      w e * average β e Y u v - w s * (remaining β s Y u - wallEnergy β s Y u T) -
        ∫ t in s..e, w' t * average β t Y u v := by
  intro v
  let p := fun t ↦ average β t Y u v
  let k := fun t ↦ average β t Y u (fun V ↦ v V * wallSignal β t Y u T V)
  have hf : Continuous v := vWall_cont β s hc u T
  have hp (t) : HasDerivAt p (k t) t := responsive β s t hc u T
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t ↦ (hp t).continuousAt
  have hk : Continuous k := by
    have he : covPath β Y u Set.univ v = k := by
      funext t
      apply wall_test β t hc hf u T
      intro V W
      have h : fasten T u (fill (fasten T u V) W) = fasten T u V := by
        funext l
        by_cases hl : l ∈ T <;> simp [fasten,hl,fill]
      simp only [v,vWall,h]
    rw [← he]
    exact cov_cont β u hc hf MeasurableSet.univ
  have hi : IntervalIntegrable (fun r ↦ w' r * p r) MeasureTheory.volume s e :=
    (hd.mul hpc).intervalIntegrable s e
  have hj : IntervalIntegrable (fun r ↦ w r * k r) MeasureTheory.volume s e :=
    (hwc.mul hk).intervalIntegrable s e
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hw t).mul (hp t)) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj] at h₁
  have h₂ := drift_average β s hc u T
  change average β s Y u (fun V ↦ v V - remaining β s Y u) = _ at h₂
  rw [avg_sub β s hc u hf continuous_const,
    mean_on_fiber β s hc u (fun _ ↦ remaining β s Y u) _ (fun _ ↦ rfl)] at h₂
  have h₃ : remaining β s Y u - wallEnergy β s Y u T = p s := by
    unfold p
    linarith only [h₂]
  rw [h₃]
  simp only [Pi.mul_apply] at h₁
  change (∫ t in s..e, w t * k t) = w e * p e - w s * p s - ∫ t in s..e, w' t * p t
  linarith only [h₁]



open Aperanton.WilsonInnerRecord4D (localHead shell outer edge edge_cont edge_fixed mix
  inside_rim outer_screen)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle)

/-- Redraw on A first. The complementary part of the tilt is constant
on this fiber and cancels from its numerator and denominator. -/
theorem peel (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (hf : Continuous f) (u : L → Option G) {T J A : Finset L} (ha : screened J A)
    (ht : T ⊆ A) (hj : A \ J ⊆ T)
    (hfix : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → f U = f V)
    (hs : ∀ V : Ω, ∃ k, shiftOn (fasten A u V) Y f k) :
    redraw β t Y T u f = redraw β t f (A \ J) u f := by
  rw [wall_thin β t hf hf ha u (fun U V h ↦ ⟨hfix U V h,hfix U V h⟩)]
  funext U
  let k := fasten T u U
  have hk (l) (hl : l ∉ A) : k l = u l := by
    have hn : l ∉ T := fun h ↦ hl (ht h)
    simp [k,fasten,hn]
  have hw := redraw_mask β t hc hf A u k hk MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
  rw [Set.indicator_univ,Set.indicator_univ] at hw
  refine hw.trans (mean_on_fiber β t hc k _ _ ?_)
  intro V
  obtain ⟨z,hz⟩ := hs (fill k V)
  refine (hz.test β t (f := f) (g := f) (fun _ ↦ rfl)).trans ?_
  apply redraw_wall β t ha u (fun U V h ↦ ⟨hfix U V h,hfix U V h⟩)
  intro l hl hn
  have hm := hj (Finset.mem_sdiff.mpr ⟨hl,hn⟩)
  simp [fill,k,fasten,hm]

def disk (x : Λ) (k : ℕ) := Finset.univ.filter (fun l : L ↦ torusInfDist M x l.1 ≤ k)
def deep (x : Λ) (k : ℕ) := Finset.univ.filter (fun l : L ↦ torusInfDist M x l.1 < k)

theorem disk_screen (x : Λ) (k : ℕ) :
    screened (deep x k) (disk x k) ∧ disk x k \ deep x k = shell x k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_lt (Finset.mem_filter.mp hl).2⟩
  · rintro p ⟨l,hl,hl'⟩ e he
    have ha := (Finset.mem_filter.mp hl').2
    have hb := face_dist p hl he
    have h := torusInfDist_triangle x l.1 e.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  ext l
  simp only [Finset.mem_sdiff,disk,shell,deep,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem actual_shells {R d : ℕ} (hd : d ≤ R / 32) (x : Λ) :
    shell x (3*R/5-d) ⊆ rim x R d ∧ shell x (3*R/5+d) ⊆ rim x R d ∧
      rim x R d ⊆ disk x (3*R/5+d) := by
  constructor
  · intro l hl
    have h := (Finset.mem_filter.mp hl).2
    rw [rim_mem]
    unfold radius Nat.dist
    omega
  constructor
  · intro l hl
    have h := (Finset.mem_filter.mp hl).2
    rw [rim_mem]
    unfold radius Nat.dist
    omega
  intro l hl
  have h := (rim_mem x R d l).mp hl
  unfold radius Nat.dist at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem rim_mean (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (V : Ω) :
    let S := localHead β R c b σ x
    let B := edge β u v
    let Y := origin β R c b σ x u v
    let T := rim x R d
    redraw β t Y T u Y V =
      redraw β t S (shell x (3*R/5-d)) u S V +
      redraw β t B (shell x (3*R/5+d)) u B V := by
  intro S B Y T
  let i := 3*R/5-d
  let j := 3*R/5+d
  have hi : R/2+2 ≤ i := by unfold i; omega
  have hij : i ≤ j := by unfold i j; omega
  have hj : j ≤ 4 * R / 5 := by unfold j; omega
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hb : Continuous B := edge_cont β u v
  have hy : Continuous Y := mixed_cont β hs u v
  have hm (U : Ω) : Y U = S U + B U := mix β S u v U
  have miss (U W : Ω) (h : ∀ l ∉ outer x (i+1), U l = W l) : S U = S W := by
    apply outside_fixed (· ∈ outer x (i+1)) _ U W h
    intro l hl
    have h₀ := (Finset.mem_filter.mp hl).2
    exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
      (fun _ ↦ show R/2+2 < torusInfDist M x l.1 by omega)).2
  obtain ⟨hiT,hjT,hT⟩ := actual_shells hd x
  obtain ⟨ho,hoe⟩ := outer_screen x i
  obtain ⟨hp,hpe⟩ := disk_screen x j
  have he : redraw β t Y T u S = redraw β t S (shell x i) u S := by
    rw [← hoe]
    refine peel β t hy hs u ho (inside_rim x R d) (by rw [hoe]; exact hiT) miss ?_
    intro U
    refine ⟨B U,fun W ↦ ?_⟩
    rw [hm]
    exact congrArg (fun y ↦ S (fill (fasten (outer x i) u U) W) + y)
      (edge_fixed β (hij.trans hj) hu hv U W)
  have he' : redraw β t Y T u B = redraw β t B (shell x j) u B := by
    rw [← hpe]
    refine peel β t hy hb u hp hT (by rw [hpe]; exact hjT) ?_ ?_
    · intro U W h
      have eq : fasten (outer x j) u U = fasten (outer x j) u W := by
        funext l
        by_cases hl : l ∈ outer x j
        · have h₀ := (Finset.mem_filter.mp hl).2
          have hn : l ∉ deep x j := fun hf ↦ (not_lt.mpr h₀) (Finset.mem_filter.mp hf).2
          simp [fasten,hl,h l hn]
        simp [fasten,hl]
      calc
        B U = B (fill (fasten (outer x j) u U) 1) := (edge_fixed β hj hu hv U 1).symm
        _ = B (fill (fasten (outer x j) u W) 1) := by rw [eq]
        _ = B W := edge_fixed β hj hu hv W 1
    intro U
    refine ⟨S U,fun W ↦ ?_⟩
    have h : S (fill (fasten (disk x j) u U) W) = S U := by
      apply miss
      intro l hl
      have hl' : l ∈ disk x j := by
        simp only [outer,Finset.mem_filter,Finset.mem_univ,true_and] at hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      simp [fill,fasten,hl']
    rw [hm,h,add_comm]
  have h : Y = fun U ↦ S U + B U := funext hm
  change average β t Y (fasten T u V) Y = _
  exact (congrArg (average β t Y (fasten T u V)) h).trans
    ((expectation_add β t hy _ hs hb).trans
      (congrArg₂ (· + ·) (congrFun he V) (congrFun he' V)))

theorem rim_variance (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (V : Ω) :
    vWall β t (origin β R c b σ x u v) u (rim x R d) V =
      vWall β t (localHead β R c b σ x) u (shell x (3*R/5-d)) V +
      vWall β t (edge β u v) u (shell x (3*R/5+d)) V := by
  let S := localHead β R c b σ x
  let B := edge β u v
  let Y := origin β R c b σ x u v
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hs u v
  have hb : Continuous B := edge_cont β u v
  have hf : (fun s ↦ average β s Y (fasten (rim x R d) u V) Y) =
      fun s ↦ average β s S (fasten (shell x (3*R/5-d)) u V) S +
        average β s B (fasten (shell x (3*R/5+d)) u V) B :=
    funext fun s ↦ rim_mean β s hr hd c b σ x hu hv V
  have h := mean_deriv β (fasten (rim x R d) u V) hy t
  rw [hf] at h
  exact h.unique ((mean_deriv β (fasten (shell x (3*R/5-d)) u V) hs t).add
    (mean_deriv β (fasten (shell x (3*R/5+d)) u V) hb t))



theorem hidden (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    average β t Y u (vWall β t Y u T) =
      remaining β t Y u - wallEnergy β t Y u T := by
  have h := drift_average β t hc u T
  change average β t Y u (fun V ↦ vWall β t Y u T V - remaining β t Y u) = _ at h
  rw [avg_sub β t hc u (vWall_cont β t hc u T) continuous_const,
    mean_on_fiber β t hc u (fun _ ↦ remaining β t Y u) _ (fun _ ↦ rfl)] at h
  linarith only [h]

theorem outer_variance (β t : ℝ) {R k : ℕ} (hk : R / 2 + 2 ≤ k) (hk' : k ≤ 4 * R / 5)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (V : Ω) :
    vWall β t (origin β R c b σ x u v) u (outer x k) V =
      vWall β t (localHead β R c b σ x) u (shell x k) V := by
  let S := localHead β R c b σ x
  let Y := origin β R c b σ x u v
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hs u v
  have h : shiftOn (fasten (outer x k) u V) Y S (edge β u v V) := by
    intro W
    change mixed β S u v _ = _
    rw [mix,edge_fixed β hk' hu hv]
  have he : (fun r ↦ average β r S (fasten (outer x k) u V) S) =
      fun r ↦ average β r S (fasten (shell x k) u V) S :=
    funext fun r ↦ congrFun (WilsonInnerRecord4D.head_shield β r hk c b σ x u) V
  have hd := mean_deriv β (fasten (outer x k) u V) hs t
  rw [he] at hd
  exact (h.variance β t hy hs).trans (hd.unique (mean_deriv β (fasten (shell x k) u V) hs t))

/-- Exact loss in enlarging the two shells to the exterior of the inner one.
The edge variance has its own conditional law. Only its average uses the
full mixed tilt. This also applies when the two shells coincide. -/
theorem exterior_loss (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    wallEnergy β t Y u (rim x R d) +
      average β t Y u (vWall β t (edge β u v) u (shell x (3*R/5+d))) =
        wallEnergy β t Y u (outer x (3*R/5-d)) := by
  intro Y
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have he : vWall β t Y u (rim x R d) = fun V ↦
      vWall β t Y u (outer x (3*R/5-d)) V +
      vWall β t (edge β u v) u (shell x (3*R/5+d)) V := by
    funext V
    unfold Y
    rw [outer_variance β t (by omega) (by omega) c b σ x hu hv V]
    exact rim_variance β t hr hd c b σ x hu hv V
  have h := hidden β t hy u (rim x R d)
  rw [he,expectation_add β t hy u (vWall_cont β t hy u _)
    (vWall_cont β t (edge_cont β u v) u _),hidden β t hy] at h
  linarith only [h]

/-- The signed boundary covariance and both subtractions in one common law. -/
theorem signed_balance (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let S := localHead β R c b σ x
    let B := edge β u v
    let Y := origin β R c b σ x u v
    wallEnergy β t Y u (rim x R d) +
      average β t Y u (vWall β t B u (shell x (3*R/5+d))) +
      scatter β t Y u B =
        WilsonInnerRecord4D.innerEnergy β t S u v (shell x (3*R/5-d)) +
          2 * covPath β Y u Set.univ B t := by
  intro S B Y
  let k := 3*R/5-d
  have hk : R/2+2 ≤ k := by unfold k; omega
  have hk' : k ≤ 4 * R / 5 := by unfold k; omega
  have hc : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hc u v
  have hb : Continuous B := edge_cont β u v
  have he := WilsonInnerRecord4D.signed_squares β t hy hb
    (WilsonInnerRecord4D.core_cont β t hc u v (shell x k)) u (outer x k)
    (edge_fixed β hk' hu hv) (WilsonInnerRecord4D.at_record β t hk hk' c b σ x hu hv)
  dsimp only at he
  rw [shifted_square β t hy u hb, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  have hl := exterior_loss β t hr hd c b σ x hu hv
  exact (congrArg (· + scatter β t Y u B) hl).trans he



/-- Use the two spatially distinct conditional kernels inside one square.
The outer law stays mixed at t and includes both pinned assignments. -/
theorem two_radii (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let S := localHead β R c b σ x
    let B := edge β u v
    let Y := origin β R c b σ x u v
    let F := fun s V ↦ vWall β s S u (shell x (3*R/5-d)) V +
      vWall β s B u (shell x (3*R/5+d)) V
    let T := rim x R d
    costAtEnd β t Y u T =
      (∫ s in (0:ℝ)..t, average β t Y u (fun V ↦ (F s V - remaining β s Y u)^2)) ∧
    centeredCost β t Y u T = ∫ s in (0:ℝ)..t, scatter β t Y u (F s) := by
  intro S B Y F T
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have he (s) : vWall β s Y u T = F s :=
    funext (rim_variance β s hr hd c b σ x hu hv)
  constructor
  · rw [same_record β t hy]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← he s]
    rfl
  rw [variance_only β t hy]
  exact intervalIntegral.integral_congr fun s _ ↦ congrArg (scatter β t Y u) (he s)


/-- The endpoint of the boundary term is common to every admissible offset.
Both nonnegative losses remain on the left. -/
theorem integrated_balance (β : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let B := edge β u v
    let Y := origin β R c b σ x u v
    (∫ t in (0:ℝ)..a, wallEnergy β t Y u (rim x R d)) +
      (∫ t in (0:ℝ)..a, average β t Y u (vWall β t B u (shell x (3*R/5+d)))) +
      (∫ t in (0:ℝ)..a, scatter β t Y u B) =
        WilsonInnerRecord4D.innerCost β a R d c b σ x u v +
          2 * (average β a Y u B - average β 0 Y u B) := by
  intro B Y
  let S := localHead β R c b σ x
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hs u v
  have hb : Continuous B := edge_cont β u v
  have hsub : Set.uIcc 0 a ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  have hi := (energy_time β hy u (rim x R d)).mono_set hsub
  have hj := (WilsonInnerRecord4D.inner_integrable β hs u v (shell x (3*R/5-d))).mono_set hsub
  have hk := (cov_cont β u hy hb MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) 0 a
  have hv' : IntervalIntegrable (fun t ↦ scatter β t Y u B) MeasureTheory.volume 0 a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    rw [continuousOn_iff_continuous_domRestrict]
    exact (fixed_parameter β hy (t := fun t : Set.Icc (0:ℝ) a ↦ (t:ℝ))
      continuous_subtype_val u (f := fun _ V ↦ B V ^ 2) ((hb.pow 2).comp continuous_snd)).sub
      ((fixed_parameter β hy (t := fun t : Set.Icc (0:ℝ) a ↦ (t:ℝ))
        continuous_subtype_val u (f := fun _ ↦ B) (hb.comp continuous_snd)).pow 2)
  have hl : IntervalIntegrable (fun t ↦ average β t Y u
      (vWall β t B u (shell x (3*R/5+d)))) MeasureTheory.volume 0 a := by
    have e (t : ℝ) := exterior_loss β t hr hd c b σ x hu hv
    have f : (fun t ↦ average β t Y u (vWall β t B u (shell x (3*R/5+d)))) =
        fun t ↦ wallEnergy β t Y u (outer x (3*R/5-d)) - wallEnergy β t Y u (rim x R d) := by
      funext t
      exact eq_sub_of_add_eq ((add_comm _ _).trans (e t))
    rw [f]
    exact ((energy_time β hy u _).mono_set hsub).sub hi
  have he : (∫ t in (0:ℝ)..a, covPath β Y u Set.univ B t) =
      average β a Y u B - average β 0 Y u B := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ average_deriv β u hy hb MeasurableSet.univ t) hk,Set.indicator_univ]
  rw [← he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hi hl,
    ← intervalIntegral.integral_add (hi.add hl) hv']
  unfold WilsonInnerRecord4D.innerCost
  rw [← intervalIntegral.integral_add hj (hk.const_mul 2)]
  exact intervalIntegral.integral_congr fun t _ ↦ signed_balance β t hr hd c b σ x hu hv
end

end Aperanton.WilsonWallDrift4D
