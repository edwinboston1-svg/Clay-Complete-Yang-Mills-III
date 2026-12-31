import Aperanton.AnAbsoluteBudgetForWilsonExcursionsOnOneCommonFifthPassBlock4D
import Aperanton.TheChangeOfWilsonRecordLawInTheInitialFifthPass4D

/-!
# Comparing two ordered raw records on the initial fifth Wilson interval

Pair the zero-time record of the full score with an independent record at
the moving tilt. Exchange the variables only in product Haar measure, carrying
both densities. Subtract the two orders before charging a pair. The integrated
loss on pairs whose signed discrepancy fits the stated relative budget is
uniformly negligible, including on sets with large one-record losses.
The derivative of a conditional mean pays both ends of its response in
mean coordinates. This leaves only opposing order in the middle of a
response. Both the residual integral there and the four earlier passes
remain in the physical formula. A common depth block controls changes
even when different origins choose different subintervals of that block.
-/

namespace Aperanton.WilsonPairedRecords4D

open Aperanton.WilsonRecordChange4D
open Aperanton.WilsonPriceTransport4D (creditScale)
open Aperanton.WilsonCommonPredictions4D (slice slice_bounds current_mono)
open Aperanton.WilsonFifthRun4D (choose_run)
open Aperanton.WilsonFifthTime4D
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonFourShell4D (scale_uniform)
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPriceTransport4D (inward outward)
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.WilsonNextWall4D
open Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D hiding rise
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
local notation "I₁" => Set.Icc (0 : ℝ) 1

local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

variable {n : ℕ}

variable {R d : ℕ} {β q a e H : ℝ} {c : Bool → ℝ}
local notation "π₂" => Measure.prod (linkHaar4D G (cube4 M)) (linkHaar4D G (cube4 M))

/-- The time-varying density belongs to the entire tilted trial.
Only the conditional variance is evaluated on the other record. -/
def crossing (β a : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  density β 0 Y u T z.1 *
    ∫ t in (0:ℝ)..a, density β t Y u T z.2 * vWall β t F u T z.1

def sameSide (β a : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  density β 0 Y u T z.1 * received β a Y F u T z.2

def doubleRow (f : Ω × Ω → ℝ) (z : Ω × Ω) := f z + f z.swap

def balance (β a : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  doubleRow (crossing β a Y F u T) z - doubleRow (sameSide β a Y F u T) z

theorem density_path {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {V : P → Ω} (hv : Continuous V) :
    Continuous (fun z ↦ density β (t z) Y u T (V z)) := by
  simp_rw [← wave_sq]
  exact (wave_ct β hy u T ht hv).pow 2

theorem variance_path {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {F : Ω → ℝ} (hF : Continuous F) (u : L → Option G) (T : Finset L)
    {t : P → ℝ} (ht : Continuous t) {V : P → Ω} (hv : Continuous V) :
    Continuous (fun z ↦ vWall β (t z) F u T (V z)) := by
  have h := (drift_ct β hF u T ht hv).add ((remaining_cont β hF u).comp ht)
  simp only [Pi.add_def,drift,Function.comp_def,sub_add_cancel] at h
  exact h

theorem crossing_ct (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) :
    Continuous (crossing β a Y F u T) := by
  let _ : MeasureSpace (Set.Icc (0:ℝ) a) := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (MeasureTheory.volume : Measure (Set.Icc (0:ℝ) a)) := by
    constructor
    rw [← volume_image_subtype_coe measurableSet_Icc,Set.image_univ,Subtype.range_coe]
    exact measure_Icc_lt_top
  have he (f : ℝ → ℝ) : (∫ s in (0:ℝ)..a, f s) = (∫ s : Set.Icc (0:ℝ) a, f s) := by
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha]
  unfold crossing
  simp_rw [he]
  refine (density_path β hy u T continuous_const continuous_fst).mul ?_
  exact continuous_integral_compact _ _
    ((density_path β hy u T (continuous_subtype_val.comp continuous_snd)
      (continuous_snd.comp continuous_fst)).mul
      (variance_path β hF u T (continuous_subtype_val.comp continuous_snd)
        (continuous_fst.comp continuous_fst)))

theorem crossing_nonneg (β : ℝ) (ha : 0 ≤ a) (Y : Ω → ℝ) {F : Ω → ℝ}
    (hF : Continuous F) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :
    0 ≤ crossing β a Y F u T z :=
  mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ha
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (remaining_nonneg β t hF (fasten T u z.1))))

theorem crossing_row (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (V : Ω) :
    (∫ W, crossing β a Y F u T (V,W) ∂π₀) = sent β a Y F u T V := by
  have eq := (swap_time ha (fun t W ↦ density β t Y u T W * vWall β t F u T V)
    ((density_path β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).mul
      (variance_path β hF u T (continuous_subtype_val.comp continuous_fst)
        continuous_const))).2.2
  simp only [integral_mul_const,density_one β _ hy u T hf,one_mul] at eq
  unfold crossing sent onRecord
  simp only [integral_const_mul,← eq]

omit [NeZero M] in
theorem double_ct {f : Ω × Ω → ℝ} (hf : Continuous f) :
    Continuous (doubleRow f) := hf.add (hf.comp continuous_swap)

theorem double_mass {f : Ω × Ω → ℝ} (hf : Continuous f) :
    (∫ z, doubleRow f z ∂π₂) = 2 * ∫ z, f z ∂π₂ := by
  have i : Integrable f π₂ := integrable_cont hf
  have j : Integrable (fun z ↦ f z.swap) π₂ := integrable_cont (hf.comp continuous_swap)
  unfold doubleRow
  rw [integral_add i j,integral_prod_swap f,two_mul]

set_option maxHeartbeats 900000 in
-- Use the full clock in both factors even for a one-origin variance.
theorem paired_mass (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H) :
    let B := doubleRow (crossing β a Y F u T)
    let C := balance β a Y F u T
    let f := sent β a Y F u T
    let g := received β a Y F u T
    Continuous B ∧ Continuous C ∧ (∀ z, 0 ≤ B z ∧ C z ≤ B z) ∧
    (∫ z, B z ∂π₂) = 2 * ∫ V, f V ∂π₀ ∧ (∫ z, B z ∂π₂) ≤ 2 * H ∧
    (∫ z, C z ∂π₂) = 2 * ((∫ V, f V ∂π₀) - (∫ V, g V ∂π₀)) := by
  intro B C f g
  obtain ⟨cp,cf,cg,h,hp,_,_⟩ := both_profiles β ha hy hF u T hf ho
  have cb := crossing_ct β ha hy hF u T
  have cs : Continuous (sameSide β a Y F u T) :=
    (cp.comp continuous_fst).mul (cg.comp continuous_snd)
  have i : Integrable (crossing β a Y F u T) π₂ := integrable_cont cb
  have j : Integrable (sameSide β a Y F u T) π₂ := integrable_cont cs
  have be : (∫ z, B z ∂π₂) = 2 * ∫ V, f V ∂π₀ := by
    unfold B
    rw [double_mass cb,integral_prod _ i]
    simp_rw [crossing_row β ha hy hF u T hf]
    rfl
  have se : (∫ z, doubleRow (sameSide β a Y F u T) z ∂π₂) = 2 * ∫ V, g V ∂π₀ := by
    rw [double_mass cs,integral_prod _ j]
    unfold sameSide
    simp only [integral_const_mul,integral_mul_const,hp,one_mul]
    rfl
  refine ⟨double_ct cb,(double_ct cb).sub (double_ct cs),?_,be,?_,?_⟩
  · intro z
    have h₁ := crossing_nonneg β ha Y hF u T
    have h₂ (w : Ω × Ω) : 0 ≤ sameSide β a Y F u T w :=
      mul_nonneg (Real.exp_pos _).le (h w.2).2.2
    exact ⟨add_nonneg (h₁ _) (h₁ _),sub_le_self _ (add_nonneg (h₂ _) (h₂ _))⟩
  · rw [be]
    have hk := integral_mono (integrable_cont (ν := π₀) cf)
      (integrable_cont (cp.mul (continuous_const (y := H)))) (fun V ↦ (h V).2.1)
    change _ ≤ ∫ V, density β 0 Y u T V * H ∂π₀ at hk
    rw [integral_mul_const,hp,one_mul] at hk
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  change (∫ z, B z - doubleRow (sameSide β a Y F u T) z ∂π₂) = _
  rw [integral_sub (integrable_cont (double_ct cb)) (integrable_cont (double_ct cs)),be,se]
  ring

/-- Exchange the record variables with both normalizers. An order reversal
of conditional variance relative to likelihood is the only positive sign. -/
def tiltOrder (β t : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  (density β 0 Y u T z.1 * density β t Y u T z.2 -
    density β 0 Y u T z.2 * density β t Y u T z.1) *
      (vWall β t F u T z.1 - vWall β t F u T z.2)

theorem ordering (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :
    balance β a Y F u T z = ∫ t in (0:ℝ)..a, tiltOrder β t Y F u T z := by
  let b := fun V W t ↦ density β t Y u T V * vWall β t F u T W
  have ib (V W) : IntervalIntegrable (b V W) volume 0 a := by
    have hc : Continuous (fun t : Set.Icc (0:ℝ) a ↦ b V W t) :=
      (density_path β hy u T continuous_subtype_val continuous_const).mul
        (variance_path β hF u T continuous_subtype_val continuous_const)
    have ht : ContinuousOn (b V W) (Set.Icc (0:ℝ) a) :=
      continuousOn_iff_continuous_domRestrict.mpr hc
    exact ContinuousOn.intervalIntegrable_of_Icc ha ht
  let w := fun V ↦ density β 0 Y u T V
  have i (V W A) := (ib V W).const_mul (w A)
  have e : (fun t ↦ tiltOrder β t Y F u T z) =
      fun t ↦ (w z.1 * b z.2 z.1 t + w z.2 * b z.1 z.2 t) -
        (w z.1 * b z.2 z.2 t + w z.2 * b z.1 z.1 t) := by
    funext t
    unfold tiltOrder w b
    ring
  rw [e,intervalIntegral.integral_sub ((i _ _ _).add (i _ _ _)) ((i _ _ _).add (i _ _ _)),
    intervalIntegral.integral_add (i _ _ _) (i _ _ _),
    intervalIntegral.integral_add (i _ _ _) (i _ _ _)]
  simp only [intervalIntegral.integral_const_mul]
  rfl

/-- This strict product test uses unnormalized differences of the two
*normalized* row weights. No division by a vanishing variance is needed. -/
def opposed (R : ℕ) (p r v w : ℝ) : Prop :=
  r < p ∧ w < v ∧ (p * v + r * w) / R < (p - r) * (v - w)

theorem strict_order (R : ℕ) {p r v w : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : (p * v + r * w) / R < (p - r) * (v - w)) :
    opposed R p r v w ∨ opposed R r p w v := by
  have m : 0 < (p - r) * (v - w) := lt_of_le_of_lt (by positivity) h
  rcases (mul_pos_iff.mp m) with hh|hh
  · exact Or.inl ⟨sub_pos.mp hh.1,sub_pos.mp hh.2,h⟩
  right
  refine ⟨sub_neg.mp hh.1,sub_neg.mp hh.2,?_⟩
  rw [add_comm,show (r-p)*(w-v) = (p - r)*(v - w) by ring]
  exact h

def weightAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  density β 0 Y u T z.1 * density β t Y u T z.2

def active (β t : ℝ) (R : ℕ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :=
  opposed R (weightAt β t Y u T z) (weightAt β t Y u T z.swap)
    (vWall β t F u T z.1) (vWall β t F u T z.2)

theorem weight_time (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :
    let b := fun t ↦ weightAt β t Y u T z * vWall β t F u T z.1
    IntervalIntegrable b volume 0 a ∧
      crossing β a Y F u T z = ∫ t in (0:ℝ)..a, b t := by
  intro b
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc ha
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_const.mul
      (density_path β hy u T continuous_subtype_val continuous_const)).mul
        (variance_path β hF u T continuous_subtype_val continuous_const)
  · unfold crossing b weightAt
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul]

set_option maxHeartbeats 800000 in
-- Obtain a simultaneous time from the strict integrated imbalance.
theorem active_at (β : ℝ) (ha : 0 ≤ a) (R : ℕ) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) (z : Ω × Ω)
    (hz : 0 < max (balance β a Y F u T z - doubleRow (crossing β a Y F u T) z / R) 0) :
    ∃ t ∈ Set.Icc (0:ℝ) a,
      active β t R Y F u T z ∨ active β t R Y F u T z.swap := by
  have h := sub_pos.mp ((lt_max_iff.mp hz).resolve_right (lt_irrefl _))
  obtain ⟨i,hi⟩ := weight_time β ha hy hF u T z
  obtain ⟨j,hj⟩ := weight_time β ha hy hF u T z.swap
  unfold doubleRow at h
  rw [ordering β ha hy hF,hi,hj,← intervalIntegral.integral_add i j,
    ← intervalIntegral.integral_div] at h
  have k : IntervalIntegrable (fun t ↦ tiltOrder β t Y F u T z) volume 0 a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    apply continuousOn_iff_continuous_domRestrict.mpr
    have c (V W : Ω) : Continuous (fun t : Set.Icc (0:ℝ) a ↦ weightAt β t Y u T (V,W)) :=
      continuous_const.mul (density_path β hy u T continuous_subtype_val continuous_const)
    exact ((c z.1 z.2).sub (c z.2 z.1)).mul
      ((variance_path β hF u T continuous_subtype_val continuous_const).sub
        (variance_path β hF u T continuous_subtype_val continuous_const))
  by_contra! hh
  apply (not_le.mpr h)
  refine intervalIntegral.integral_mono_on ha k ((i.add j).div_const _) ?_
  intro t ht
  have m (V : Ω × Ω) : 0 ≤ weightAt β t Y u T V :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have n (V) : 0 ≤ vWall β t F u T V := remaining_nonneg β t hF (fasten T u V)
  by_contra! hl
  exact (strict_order R (m z) (m z.swap) (n z.1) (n z.2) hl).elim (hh t ht).1 (hh t ht).2

/-- In units of the conditional mean movement, both ends are cheap.
This estimate does not compare probabilities at two different times. -/
def ends (R : ℕ) (H m y : ℝ) :=
  2 * ((1 - y / H)^R + (1 - (m-y)/H)^R)

theorem ends_nonneg (R : ℕ) (hH : 0 < H) {m y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) m)
    (hm : m ≤ H) : 0 ≤ ends R H m y := by
  have a := sub_nonneg.mpr ((div_le_one hH).mpr (hy.2.trans hm))
  have b := sub_nonneg.mpr ((div_le_one hH).mpr (show m-y ≤ H by linarith only [hy.1,hm]))
  exact mul_nonneg (by norm_num) (add_nonneg (pow_nonneg a R) (pow_nonneg b R))

theorem ends_cover (R : ℕ) (hH : 0 < H) {m y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) m)
    (hm : m ≤ H) (h : 2 * (R : ℝ) * y ≤ H ∨ 2 * (R : ℝ) * (m - y) ≤ H) :
    1 ≤ ends R H m y := by
  have step (z : ℝ) (hz : z ≤ H) (p : 2*(R:ℝ)*z ≤ H) : 1 ≤ 2 * (1 - z/H)^R := by
    have w : -2 ≤ -(z/H) := by linarith only [(div_le_one hH).mpr hz]
    have b := one_add_mul_le_pow w R
    rw [← sub_eq_add_neg] at b
    have c : 2*(R:ℝ)*(z/H) ≤ 1 := by rwa [← mul_div_assoc,div_le_one hH]
    linarith only [b,c]
  have a := sub_nonneg.mpr ((div_le_one hH).mpr (hy.2.trans hm))
  have l : m-y ≤ H := by linarith only [hy.1,hm]
  have b := sub_nonneg.mpr ((div_le_one hH).mpr l)
  unfold ends
  rcases h with i|i
  · linarith only [step y (hy.2.trans hm) i,pow_nonneg b R]
  linarith only [step (m-y) l i,pow_nonneg a R]

set_option maxHeartbeats 900000 in
-- The same conditional mean is used in the two primitives.
theorem ends_integral (hH : 0 < H) (R : ℕ)
    {m v : ℝ → ℝ} (hd : ∀ t, HasDerivAt m (v t) t) (hv : Continuous v)
    (hm : m a - m 0 ∈ Set.Icc (0 : ℝ) H) :
    (∫ t in (0:ℝ)..a, ends R H (m a - m 0) (m t - m 0) * v t) ≤
      4*H / (R+1:ℝ) := by
  let l := fun t ↦ 1 - (m t - m 0) / H
  let r := fun t ↦ 1 - (m a - m t) / H
  let p := fun t ↦ 2*H / (R+1:ℝ) * (r t ^ (R+1) - l t ^ (R+1))
  have d (t) : HasDerivAt p (ends R H (m a - m 0) (m t - m 0) * v t) t := by
    have dl := (((hd t).sub_const (m 0)).div_const H).const_sub 1
    have dr := (((hd t).const_sub (m a)).div_const H).const_sub 1
    have z := ((dr.pow (R+1)).sub (dl.pow (R+1))).const_mul (2*H / (R+1:ℝ))
    convert z using 1
    unfold ends
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,sub_sub_sub_cancel_right]
    field_simp
    ring
  have cm : Continuous m := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have c : Continuous (fun t ↦ ends R H (m a - m 0) (m t - m 0) * v t) := by
    unfold ends
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := p) (fun t _ ↦ d t)
    (c.intervalIntegrable _ _)]
  have pos : 0 ≤ (1 - (m a-m 0) / H)^(R+1) :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one hH).mpr hm.2)) _
  simp only [p,l,r,sub_self,zero_div,sub_zero,one_pow]
  rw [show 4*H / (R+1:ℝ) = 2*(2*H/(R+1:ℝ)) by ring]
  have b := mul_nonneg (show 0 ≤ 2*H / (R+1:ℝ) by positivity) pos
  linarith only [b]

/-- The second record is distributed by the full signed source at each time.
The first record sets both endpoints of its own conditional mean. -/
def endpointCost (β a : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (V W : Ω) :=
  density β 0 Y u T V * ∫ t in (0:ℝ)..a,
    density β t Y u T W *
    (ends R H (onRecord β a F u T V) (onRecord β t F u T V) * vWall β t F u T V)

theorem progress (β : ℝ) {F : Ω → ℝ} (hF : Continuous F) (u : L → Option G)
    (T : Finset L) (V : Ω) (ha : 0 ≤ a) :
    0 ≤ onRecord β a F u T V ∧
    ∀ t ∈ Set.Icc (0:ℝ) a,
      onRecord β t F u T V ∈ Set.Icc (0:ℝ) (onRecord β a F u T V) := by
  have h (s t : ℝ) (hst : s ≤ t) : 0 ≤ ∫ r in s..t, vWall β r F u T V :=
    intervalIntegral.integral_nonneg hst fun r _ ↦ remaining_nonneg β r hF (fasten T u V)
  refine ⟨h _ _ ha,fun t ht ↦ ⟨h _ _ ht.1,?_⟩⟩
  have c : Continuous (fun r ↦ vWall β r F u T V) := remaining_cont β hF (fasten T u V)
  unfold onRecord
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := volume) 0 t) (c.intervalIntegrable t a)]
  exact le_add_of_nonneg_right (h t a ht.2)

set_option maxHeartbeats 900000 in
-- The held record is unchanged throughout the time integration.
theorem endpoint_row (β : ℝ) (ha : 0 ≤ a) (R : ℕ) (hH : 0 < H) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H) (V : Ω) :
    (∫ W, endpointCost β a R H Y F u T V W ∂π₀) ∈
      Set.Icc (0:ℝ) (density β 0 Y u T V * (4*H / (R+1:ℝ))) := by
  let z := onRecord β a F u T V
  let m := fun t ↦ average β t F (fasten T u V) F
  let v := fun t ↦ vWall β t F u T V
  have hd (t : ℝ) : HasDerivAt m (v t) t := mean_deriv β (fasten T u V) hF t
  have hv : Continuous v := remaining_cont β hF (fasten T u V)
  have hm : Continuous m := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have e (t : ℝ) : onRecord β t F u T V = m t - m 0 := onRecord_eq β t hF u T V
  have hp : 0 < density β 0 Y u T V := Real.exp_pos _
  obtain ⟨hl,hl'⟩ := progress β hF u T V ha
  have h₁ : z ≤ H :=
    le_of_mul_le_mul_left ((both_profiles β ha hy hF u T hf ho).2.2.2.1 V).2.1 hp
  let w := fun t ↦ ends R H z (onRecord β t F u T V) * v t
  have cw : Continuous w := by
    unfold w ends
    simp_rw [e]
    fun_prop
  have eq := (swap_time ha (fun t W ↦ density β t Y u T W * w t)
    ((density_path β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).mul
      (cw.comp (continuous_subtype_val.comp continuous_fst)))).2.2
  simp only [integral_mul_const,density_one β _ hy u T hf,one_mul] at eq
  change (∫ W, density β 0 Y u T V * (∫ t in (0:ℝ)..a,
    density β t Y u T W * w t) ∂π₀) ∈ _
  rw [integral_const_mul,← eq]
  refine ⟨mul_nonneg hp.le (intervalIntegral.integral_nonneg ha ?_),
    mul_le_mul_of_nonneg_left ?_ hp.le⟩
  · exact fun t ht ↦ mul_nonneg (ends_nonneg R hH (hl' t ht) h₁)
      (remaining_nonneg β t hF (fasten T u V))
  have h₂ : m a - m 0 ∈ Set.Icc (0:ℝ) H := by rw [← e a]; exact ⟨hl,h₁⟩
  unfold w z
  simp_rw [e]
  exact ends_integral hH R hd hv h₂

def allowance (β a : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (z : Ω × Ω) := endpointCost β a R H Y F u T z.1 z.2

set_option maxHeartbeats 900000 in
-- The cap reads only the clock, the fixed pins and the first record.
theorem allowance_ct (β : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (R : ℕ) (H : ℝ)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) :
    Continuous (allowance β a R H Y F u T) := by
  let _ : MeasureSpace (Set.Icc (0:ℝ) a) := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (MeasureTheory.volume : Measure (Set.Icc (0:ℝ) a)) := by
    constructor
    rw [← volume_image_subtype_coe measurableSet_Icc,Set.image_univ,Subtype.range_coe]
    exact measure_Icc_lt_top
  have he (f : ℝ → ℝ) : (∫ s in (0:ℝ)..a, f s) = (∫ s : Set.Icc (0:ℝ) a, f s) := by
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha]
  have c : Continuous (fun z : I₁ × Ω ↦ redraw β z.1 F T u F z.2) :=
    regular_read β hF u T (f := fun _ ↦ F) (hF.comp continuous_snd)
  let ι : Set.Icc (0:ℝ) a → I₁ := fun t ↦ ⟨t.1,t.2.1,t.2.2.trans hu⟩
  have ci : Continuous ι := continuous_subtype_val.subtype_mk _
  have cc : Continuous (fun z : (Ω × Ω) × Set.Icc (0:ℝ) a ↦
      ends R H (onRecord β a F u T z.1.1) (onRecord β z.2 F u T z.1.1)) := by
    simp_rw [onRecord_eq β _ hF]
    have cl := (redraw_cont β a hF hF T u).sub (redraw_cont β 0 hF hF T u)
    have cr : Continuous (fun z : (Ω × Ω) × Set.Icc (0:ℝ) a ↦
        redraw β z.2 F T u F z.1.1 - redraw β 0 F T u F z.1.1) :=
      (c.comp ((ci.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).sub
        ((redraw_cont β 0 hF hF T u).comp (continuous_fst.comp continuous_fst))
    have cs : Continuous (fun z : (Ω × Ω) × Set.Icc (0:ℝ) a ↦
        redraw β a F T u F z.1.1 - redraw β 0 F T u F z.1.1) :=
      cl.comp (continuous_fst.comp continuous_fst)
    unfold ends
    exact continuous_const.mul
      (((continuous_const.sub (cr.div_const _)).pow R).add
        ((continuous_const.sub ((cs.sub cr).div_const _)).pow R))
  unfold allowance endpointCost
  simp_rw [he]
  refine (density_path β hy u T continuous_const continuous_fst).mul ?_
  exact continuous_integral_compact _ _
    ((density_path β hy u T (continuous_subtype_val.comp continuous_snd)
      (continuous_snd.comp continuous_fst)).mul
      (cc.mul (variance_path β hF u T (continuous_subtype_val.comp continuous_snd)
        (continuous_fst.comp continuous_fst))))

theorem end_price (β : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (R : ℕ) (hH : 0 < H)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H) :
    let A := allowance β a R H Y F u T
    Continuous A ∧ (∀ z, 0 ≤ A z) ∧
      (∫ z, doubleRow A z ∂π₂) ≤ 2 * (4*H / (R+1:ℝ)) := by
  intro A
  have ca : Continuous A := allowance_ct β ha hu R H hy hF u T
  obtain ⟨cp,_,_,h,hp,_,_⟩ := both_profiles β ha hy hF u T hf ho
  refine ⟨ca,?_,?_⟩
  · intro z
    have h₁ : onRecord β a F u T z.1 ≤ H :=
      le_of_mul_le_mul_left (h z.1).2.1 (Real.exp_pos _)
    refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ha ?_)
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (ends_nonneg R hH ((progress β hF u T z.1 ha).2 t ht) h₁)
        (remaining_nonneg β t hF (fasten T u z.1)))
  have i : Integrable A π₂ := integrable_cont ca
  rw [double_mass ca,integral_prod _ i]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have j : Integrable (fun V ↦ density β 0 Y u T V * (4*H / (R+1:ℝ))) π₀ :=
    integrable_cont (cp.mul continuous_const)
  have k := integral_mono i.integral_prod_left j
    (fun V ↦ (endpoint_row β ha R hH hy hF u T hf ho V).2)
  rwa [integral_mul_const,hp,one_mul] at k

def interiorHit (β a t : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (z : Ω × Ω) : Prop :=
  active β t R Y F u T z ∧ H < 2*(R:ℝ)*onRecord β t F u T z.1 ∧
    H < 2*(R:ℝ)*(onRecord β a F u T z.1 - onRecord β t F u T z.1)

theorem order_middle {p r v w y z m l : ℝ} (R : ℕ) (hH : 0 < H)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hy : y ∈ Set.Icc (0 : ℝ) m) (hm : m ≤ H) (hz : z ∈ Set.Icc (0 : ℝ) l) (hl : l ≤ H)
    (h : (p * v + r * w) / R + (p * (ends R H m y * v) + r * (ends R H l z * w)) <
      (p - r) * (v - w)) :
    (opposed R p r v w ∧ H < 2*(R:ℝ)*y ∧ H < 2*(R:ℝ)*(m-y)) ∨
    (opposed R r p w v ∧ H < 2*(R:ℝ)*z ∧ H < 2*(R:ℝ)*(l-z)) := by
  have b := mul_nonneg hp (mul_nonneg (ends_nonneg R hH hy hm) hv)
  have c := mul_nonneg hr (mul_nonneg (ends_nonneg R hH hz hl) hw)
  have g := div_nonneg (add_nonneg (mul_nonneg hp hv) (mul_nonneg hr hw))
    (Nat.cast_nonneg (α := ℝ) R)
  rcases strict_order R hp hr hv hw ((le_add_of_nonneg_right (add_nonneg b c)).trans_lt h)
    with a|a
  · left
    refine ⟨a,?_⟩
    by_contra! hn
    have c₁ := ends_cover R hH hy hm ((le_or_gt _ H).imp_right hn)
    have i := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv c₁) hp
    have j := mul_le_mul (sub_le_self p hr) (sub_le_self v hw) (sub_nonneg.mpr a.2.1.le) hp
    linarith only [h,c,g,i,j]
  right
  refine ⟨a,?_⟩
  by_contra! hn
  have c₂ := ends_cover R hH hz hl ((le_or_gt _ H).imp_right hn)
  have i := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw c₂) hr
  have j := mul_le_mul (sub_le_self r hp) (sub_le_self w hv) (sub_nonneg.mpr a.2.1.le) hr
  linarith only [h,b,g,i,j]

theorem allowance_time (β : ℝ) (ha : 0 ≤ a) (R : ℕ) (H : ℝ) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L) (z : Ω × Ω) :
    let b := fun t ↦ weightAt β t Y u T z *
      (ends R H (onRecord β a F u T z.1) (onRecord β t F u T z.1) * vWall β t F u T z.1)
    IntervalIntegrable b volume 0 a ∧ allowance β a R H Y F u T z = ∫ t in (0:ℝ)..a, b t := by
  intro b
  have c : Continuous (fun t ↦ onRecord β t F u T z.1) := by
    simp_rw [onRecord_eq β _ hF]
    exact (continuous_iff_continuousAt.mpr
      (fun t ↦ (mean_deriv β (fasten T u z.1) hF t).continuousAt)).sub continuous_const
  have d : Continuous (fun t ↦ ends R H (onRecord β a F u T z.1) (onRecord β t F u T z.1) *
      vWall β t F u T z.1) :=
    Continuous.mul (by unfold ends; fun_prop) (remaining_cont β hF (fasten T u z.1))
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc ha
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_const.mul
      (density_path β hy u T continuous_subtype_val continuous_const)).mul
        (d.comp continuous_subtype_val)
  · unfold b allowance endpointCost weightAt
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1400000 in
-- Look for a single tilt witnessing both failures, on the same ordered pair.
theorem middle_at (β : ℝ) (ha : 0 ≤ a) (R : ℕ) (hH : 0 < H) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H) (z : Ω × Ω)
    (hz : 0 < max (balance β a Y F u T z - doubleRow (crossing β a Y F u T) z / R -
      doubleRow (allowance β a R H Y F u T) z) 0) :
    ∃ t ∈ Set.Icc (0:ℝ) a,
      interiorHit β a t R H Y F u T z ∨ interiorHit β a t R H Y F u T z.swap := by
  have h₀ := sub_pos.mp ((lt_max_iff.mp hz).resolve_right (lt_irrefl _))
  have h := (lt_sub_iff_add_lt.mp h₀)
  rw [add_comm] at h
  obtain ⟨p,hp⟩ := allowance_time β ha R H hy hF u T z
  obtain ⟨r,hr⟩ := allowance_time β ha R H hy hF u T z.swap
  obtain ⟨i,hi⟩ := weight_time β ha hy hF u T z
  obtain ⟨j,hj⟩ := weight_time β ha hy hF u T z.swap
  unfold doubleRow at h
  rw [ordering β ha hy hF,hi,hj,← intervalIntegral.integral_add i j,
    ← intervalIntegral.integral_div,hp,hr,← intervalIntegral.integral_add p r,
    ← intervalIntegral.integral_add ((i.add j).div_const _) (p.add r)] at h
  have k : IntervalIntegrable (fun t ↦ tiltOrder β t Y F u T z) volume 0 a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    apply continuousOn_iff_continuous_domRestrict.mpr
    have c (V W : Ω) : Continuous (fun t : Set.Icc (0:ℝ) a ↦ weightAt β t Y u T (V,W)) :=
      continuous_const.mul (density_path β hy u T continuous_subtype_val continuous_const)
    exact ((c z.1 z.2).sub (c z.2 z.1)).mul
      ((variance_path β hF u T continuous_subtype_val continuous_const).sub
        (variance_path β hF u T continuous_subtype_val continuous_const))
  by_contra hh
  apply (not_le.mpr h)
  refine intervalIntegral.integral_mono_on ha k (((i.add j).div_const _).add (p.add r)) ?_
  intro t ht
  have m (V : Ω × Ω) : 0 ≤ weightAt β t Y u T V :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have n (V) : 0 ≤ vWall β t F u T V := remaining_nonneg β t hF (fasten T u V)
  have q (V) : onRecord β a F u T V ≤ H :=
    le_of_mul_le_mul_left ((both_profiles β ha hy hF u T hf ho).2.2.2.1 V).2.1
      (Real.exp_pos _)
  by_contra! hl
  exact hh ⟨t,ht,order_middle R hH (m z) (m z.swap) (n z.1) (n z.2)
    ((progress β hF u T z.1 ha).2 t ht) (q z.1)
    ((progress β hF u T z.2 ha).2 t ht) (q z.2) hl⟩

/-- Integrate over the two orders before removing any positive discrepancy.
The two divisions by two account for the two copies, also on exceptional pairs. -/
def excess (β q a : ℝ) (R : ℕ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (E : Set (Ω × Ω)) :=
  let C := balance β a Y F u T
  let B := doubleRow (crossing β a Y F u T)
  q^4 / 2 * ((∫ z, min (C z) 0 ∂π₂) + ∫ z in Eᶜ, max (C z - B z / R) 0 ∂π₂)

def light (β a : ℝ) (R : ℕ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (H : ℝ) (E : Set (Ω × Ω)) : Prop :=
  MeasurableSet E ∧ (∫ z in E, doubleRow (crossing β a Y F u T) z ∂π₂) ≤ 2 * H / R

theorem pair_cut {B C : Ω × Ω → ℝ} (cb : Continuous B) (cc : Continuous C)
    (h : ∀ z, 0 ≤ B z ∧ C z ≤ B z) (hb : (∫ z, B z ∂π₂) ≤ 2 * H)
    (R : ℕ) {E : Set (Ω × Ω)} (he : MeasurableSet E) (hs : (∫ z in E, B z ∂π₂) ≤ 2 * H / R) :
    (∫ z, C z ∂π₂) - ((∫ z, min (C z) 0 ∂π₂) + ∫ z in Eᶜ, max (C z - B z / R) 0 ∂π₂)
      ∈ Set.Icc (0:ℝ) (4 * H / R) := by
  let k := fun z ↦ min (C z) 0
  let w := fun z ↦ max (C z - B z / R) 0
  let d := fun z ↦ C z - k z - w z
  have ck : Continuous k := cc.min continuous_const
  have cw : Continuous w := (cc.sub (cb.div_const _)).max continuous_const
  have cd : Continuous d := (cc.sub ck).sub cw
  have hd (z) : 0 ≤ d z ∧ d z ≤ B z / R ∧ w z ≤ B z := by
    obtain ⟨h₁,h₂⟩ := h z
    have h₃ := div_nonneg h₁ (Nat.cast_nonneg (α := ℝ) R)
    dsimp only [d,k,w]
    simp only [min_def,max_def]
    split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩
  have i : Integrable d π₂ := integrable_cont cd
  have j : Integrable w π₂ := integrable_cont cw
  have l : Integrable B π₂ := integrable_cont cb
  have hm := integral_mono i (l.div_const (R:ℝ)) (fun z ↦ (hd z).2.1)
  rw [integral_div] at hm
  have hm' := hm.trans (div_le_div_of_nonneg_right hb (Nat.cast_nonneg R))
  have hw := (integral_mono (j.integrableOn (s := E)) (l.integrableOn (s := E))
    (fun z ↦ (hd z).2.2)).trans hs
  have eq : (∫ z, d z ∂π₂) = (∫ z, C z ∂π₂) - (∫ z, k z ∂π₂) - (∫ z, w z ∂π₂) := by
    unfold d
    have ii : Integrable (fun z ↦ C z - k z) π₂ := (integrable_cont cc).sub (integrable_cont ck)
    rw [integral_sub ii j,integral_sub (integrable_cont cc) (integrable_cont ck)]
  rw [← integral_add_compl he j] at eq
  have hd₀ : 0 ≤ ∫ z, d z ∂π₂ := integral_nonneg fun z ↦ (hd z).1
  have hw₀ : 0 ≤ ∫ z in E, w z ∂π₂ := integral_nonneg fun z ↦ le_max_right _ _
  change _ - ((∫ z, k z ∂π₂) + (∫ z in Eᶜ, w z ∂π₂)) ∈ _
  rw [Set.mem_Icc,show 4 * H / (R:ℝ) = 2 * H / R + 2 * H / R by ring]
  constructor <;> linarith only [hm',hw,eq,hd₀,hw₀]

/-- The crossed total over a rare first record needs no estimate under
the moving density. The reversed term has the same bound on a rare
*second* record. Neither assertion swaps the two probability laws. -/
theorem rare_first (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H)
    {A : Set Ω} (hl : (∫ V in A, density β 0 Y u T V ∂π₀) ≤ 1 / R) :
    (∫ z in A ×ˢ Set.univ, crossing β a Y F u T z ∂π₂) ≤ H / R := by
  obtain ⟨cp,cf,_,h,_,_,_⟩ := both_profiles β ha hy hF u T hf ho
  have hH := (abs_nonneg _).trans (ho (fun _ ↦ 1) (fun _ ↦ 1))
  have i : Integrable (crossing β a Y F u T) π₂ :=
    integrable_cont (crossing_ct β ha hy hF u T)
  rw [setIntegral_prod _ i.integrableOn]
  simp_rw [setIntegral_univ,crossing_row β ha hy hF u T hf]
  have k : Integrable (fun V ↦ density β 0 Y u T V * H) π₀ :=
    integrable_cont (cp.mul continuous_const)
  have s := integral_mono (integrable_cont (ν := π₀) cf).integrableOn
    (k.integrableOn (s := A)) (fun V ↦ (h V).2.1)
  rw [integral_mul_const] at s
  exact s.trans ((mul_le_mul_of_nonneg_right hl hH).trans_eq (by ring))

theorem rare_rectangle (β : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ}
    (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hl : (∫ V in A, density β 0 Y u T V ∂π₀) ≤ 1 / R)
    (hr : (∫ V in B, density β 0 Y u T V ∂π₀) ≤ 1 / R) :
    light β a R Y F u T H (A ×ˢ B) := by
  let f := crossing β a Y F u T
  have c : Continuous f := crossing_ct β ha hy hF u T
  have i : Integrable f π₂ := integrable_cont c
  have j : Integrable (fun z : Ω × Ω ↦ f z.swap) π₂ := integrable_cont (c.comp continuous_swap)
  have m {A B : Set Ω} (h : (∫ V in A, density β 0 Y u T V ∂π₀) ≤ 1 / R) :
      (∫ z in A ×ˢ B, f z ∂π₂) ≤ H / R := by
    refine le_trans ?_ (rare_first β ha hy hF u T hf ho h)
    exact setIntegral_mono_set i.integrableOn
      (ae_of_all _ (fun z ↦ crossing_nonneg β ha Y hF u T z))
      (ae_of_all _ (fun z hz ↦ ⟨hz.1,Set.mem_univ _⟩))
  refine ⟨hA.prod hB,?_⟩
  unfold doubleRow
  rw [integral_add i.integrableOn j.integrableOn,setIntegral_prod_swap]
  exact (add_le_add (m (B := B) hl) (m (B := A) hr)).trans_eq (by ring)

/-- Subtract the two conditional-end allowances only from the positive
part. The negative part and the true time-dependent density are unchanged. -/
def middle (β q a : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (E : Set (Ω × Ω)) :=
  let C := balance β a Y F u T
  let B := doubleRow (crossing β a Y F u T)
  let A := doubleRow (allowance β a R H Y F u T)
  q^4 / 2 * ((∫ z, min (C z) 0 ∂π₂) + ∫ z in Eᶜ, max (C z - B z / R - A z) 0 ∂π₂)

set_option maxHeartbeats 900000 in
-- This charge holds even for sets having full mass under both clocks.
theorem ends_paid (ha : 0 ≤ a) (hu : a ≤ 1) (hH : 0 < H)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H)
    (hs : q ^ 4 * H ≤ e * R) (hr : 1 ≤ R) (E : Set (Ω × Ω)) :
    excess β q a R Y F u T E - middle β q a R H Y F u T E ∈ Set.Icc (0:ℝ) (4 * e) := by
  let A := doubleRow (allowance β a R H Y F u T)
  let C := balance β a Y F u T
  let B := doubleRow (crossing β a Y F u T)
  let J := fun z ↦ max (C z - B z / R) 0
  let K := fun z ↦ max (C z - B z / R - A z) 0
  obtain ⟨ca,hn,hm⟩ := end_price β ha hu R hH hy hF u T hf ho
  obtain ⟨cb,cc,_⟩ := paired_mass β ha hy hF u T hf ho
  have h₁ : Continuous A := double_ct ca
  have h₂ : Continuous (fun z ↦ C z - B z / R) := cc.sub (cb.div_const _)
  have i : Integrable J π₂ := integrable_cont (h₂.max continuous_const)
  have j : Integrable K π₂ := integrable_cont ((h₂.sub h₁).max continuous_const)
  have k : Integrable A π₂ := integrable_cont h₁
  have h (z) : 0 ≤ A z := add_nonneg (hn _) (hn _)
  have p (z) : J z - K z ∈ Set.Icc (0:ℝ) (A z) := by
    unfold J K
    rw [Set.mem_Icc]
    simp only [max_def]
    have h' := h z
    split_ifs <;> constructor <;> linarith
  have lo : 0 ≤ ∫ z in Eᶜ, J z - K z ∂π₂ := integral_nonneg fun z ↦ (p z).1
  have hi := (integral_mono ((i.sub j).integrableOn (s := Eᶜ)) k.integrableOn
    (fun z ↦ (p z).2)).trans ((integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ h) k).trans hm)
  have he : 0 ≤ e := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ q^4 * H).trans hs) (by exact_mod_cast (show 0 < R by omega))
  have bound : q^4 / 2 * (2 * (4*H / (R+1:ℝ))) ≤ 4 * e := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [he,hs]
  unfold excess middle
  rw [Set.mem_Icc,← mul_sub,add_sub_add_left_eq_sub,
    ← integral_sub i.integrableOn j.integrableOn]
  exact ⟨mul_nonneg (by positivity) lo,
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ q^4 / 2)).trans bound⟩

set_option maxHeartbeats 900000 in
-- Compare two signed payments. The one-record exceptional set and the
-- two-record exceptional set can be chosen independently.
theorem compare_records {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F)
    {u : L → Option G} {T : Finset L} (hf : ∀ l ∈ T, u l = none) (hR : 1 ≤ R)
    (ha : 0 ≤ a) (ho : ∀ V W, |F V - F W| ≤ H) (hs : q ^ 4 * H ≤ e * R)
    {A : Set Ω} (hA : MeasurableSet A)
    (hl : (∫ V in A, density β 0 Y u T V ∂π₀) ≤ 1 / R)
    {E : Set (Ω × Ω)} (he : light β a R Y F u T H E) :
    |residual β q a R Y F u T A - excess β q a R Y F u T E| ≤ 2 * e := by
  obtain ⟨cp,cf,cg,h,hp,_,_⟩ := both_profiles β ha hy hF u T hf ho
  have hH := (abs_nonneg _).trans (ho (fun _ ↦ 1) (fun _ ↦ 1))
  have first := cut_profiles cp cf cg hH h hp hR hA hl
  obtain ⟨cb,cc,hb,_,hi,hc⟩ := paired_mass β ha hy hF u T hf ho
  have second := pair_cut cb cc hb hi R he.1 he.2
  rw [hc,Set.mem_Icc] at second
  have hr : 0 < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hz : q^4 * (2 * H / R) ≤ 2 * e := by
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [hs]
  have hq : 0 ≤ q^4 := by positivity
  rw [Set.mem_Icc] at first
  dsimp only [WilsonRecordChange4D.residual,excess]
  rw [show 4 * H / (R:ℝ) = 2*(2*H/(R:ℝ)) by ring] at second
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left first.1 hq,
    mul_le_mul_of_nonneg_left first.2 hq,mul_le_mul_of_nonneg_left second.1 hq,
    mul_le_mul_of_nonneg_left second.2 hq,hz]

theorem core_compare (hb : 1 ≤ β) (hr : 128 ≤ R) (hd : d ≤ R / 32) (hm : R / 2 < M)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : q ^ 4 * scalePrice β R c ≤ e * R) (b σ : Bool) (x : Λ)
    {u : L → Option G} (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    {Y : Ω → ℝ} (hy : Continuous Y)
    {E : Set (Ω × Ω)}
    (he : light β a R Y (localHead β R c b σ x) u (inward R d x) (scalePrice β R c) E) :
    |residual β q a R Y (localHead β R c b σ x) u (inward R d x) ∅ -
      middle β q a R (scalePrice β R c) Y (localHead β R c b σ x) u (inward R d x) E| ≤
      6 * e := by
  have hf : ∀ l ∈ inward R d x, u l = none := by
    intro l hl
    apply hu
    have : torusInfDist M x l.1 = 3*R/5-d := (Finset.mem_filter.mp hl).2
    omega
  have ho : ∀ V W, |localHead β R c b σ x V - localHead β R c b σ x W| ≤
      scalePrice β R c := by
    intro V W
    simpa only [localHead,Nat.cast_one,mul_one] using
      torus_range β hr hm c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) V W
  have p := compare_records hy (source_cont _ _ _ _ _ _) hf (by omega) ha ho hs
    MeasurableSet.empty (by rw [setIntegral_empty]; positivity) he
  have hH : 0 < scalePrice β R c := by
    have h₁ : 0 < β := zero_lt_one.trans_le hb
    have h₂ : 0 < R := by omega
    unfold scalePrice
    positivity
  have z := ends_paid (β := β) ha ha' hH hy (source_cont _ _ _ _ _ _) u _ hf ho hs (by omega) E
  refine (abs_sub_le _ (excess β q a R Y (localHead β R c b σ x) u (inward R d x) E) _).trans ?_
  exact (add_le_add p ((abs_of_nonneg z.1).le.trans z.2)).trans_eq (by ring)

/-- Account for the actual change of the signed core predictor from the
fifth depth to a separately chosen deeper shell. This square uses Y in
the outer mean and F in the two conditional normalizers. -/
def correction (β q a : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T Z : Finset L) := q^4 * ∫ t in (0:ℝ)..a, stepSq β Y u F T Z t

theorem transport (ha : 0 ≤ a) (ha' : a ≤ 1)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F)
    {u : L → Option G} {T Z A B : Finset L}
    (ht : Reads β Y u F T A) (hz : Reads β Y u F Z B) (hab : A ⊆ B) (q : ℝ) :
    0 ≤ correction β q a Y F u T Z ∧
    q^4 * windowCurrent β 0 a Y u F Z =
      q^4 * windowCurrent β 0 a Y u F T + correction β q a Y F u T Z := by
  have eq : stepSq β Y u F T Z =
      fun t ↦ shellCurrent β Y u F Z t - shellCurrent β Y u F T t := by
    funext t
    rw [step_eq β t hy hF ht hz hab,add_sub_cancel_left]
  have g := WilsonCommonPredictions4D.current_mono β le_rfl ha ha' hy hF ht hz hab
  unfold correction windowCurrent
  rw [eq,intervalIntegral.integral_sub (restrict_time le_rfl ha ha' (along β hy hF u Z))
    (restrict_time le_rfl ha ha' (along β hy hF u T))]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr g),by ring⟩

theorem transport_cost (ha : 0 ≤ a) (ha' : a ≤ 1)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F)
    {u : L → Option G} {T Z A B : Finset L}
    (ht : Reads β Y u F T A) (hz : Reads β Y u F Z B) (hab : A ⊆ B)
    (h : Filtered β q a R Y F u T (e / 4)) (k : Filtered β q a R Y F u Z (e / 4))
    {E : Set (Ω × Ω)}
    (hc : |residual β q a R Y F u Z ∅ - middle β q a R H Y F u Z E| ≤ 6 * e) :
    |residual β q a R Y F u T ∅ -
      (middle β q a R H Y F u Z E - correction β q a Y F u T Z)| ≤ 8 * e := by
  have d := (transport ha ha' hy hF ht hz hab q).2
  have i := abs_le.mp (h ∅ MeasurableSet.empty (by rw [setIntegral_empty]; positivity))
  have j := abs_le.mp (k ∅ MeasurableSet.empty (by rw [setIntegral_empty]; positivity))
  apply abs_le.mpr
  constructor <;> linarith only [d,i.1,i.2,j.1,j.2,(abs_le.mp hc).1,(abs_le.mp hc).2]

/-- The actual simultaneous and held depths may differ at every origin.
Each displacement cost uses its own record and normalizer.
The held boundary force has its own square and enters exactly once. -/
def moving (β q a : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) (u v : Fin n → L → Option G) (d k : ℕ) (ε : ℝ) : Prop :=
  let Y := source β R c b σ x
  let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
  let X := fun j ↦ localHead β R c (b j) (σ j) (x j)
  let L₁ := fun j i ↦ inward R i (x j)
  let L₂ := fun j i ↦ outward R i (x j)
  ∀ r s h l : Fin n → ℕ,
    (∀ j, d ≤ r j ∧ r j ≤ s j ∧ s j ≤ d+k) →
    (∀ j, d ≤ h j ∧ h j ≤ l j ∧ l j ≤ d+k) →
    112 * (∑ j, (correction β q a Y (X j) blank (L₁ j (r j)) (L₁ j (s j)) +
      (correction β q a (Z j) (X j) (u j) (L₁ j (h j)) (L₁ j (l j)) +
       correction β q a (Z j) (edge β (u j) (v j)) (u j) (L₂ j (h j)) (L₂ j (l j))))) ≤ ε * n

theorem stretch {Y F : Ω → ℝ} (hy : Continuous Y) (hf : Continuous F)
    {u : L → Option G} {T A : ℕ → Finset L} {N : ℕ}
    (hr : ∀ i ≤ N, Reads β Y u F (T i) (A i))
    (hm : ∀ i j, i ≤ j → A i ⊆ A j) (ha : 0 ≤ a) (hu : a ≤ 1)
    {r s l : ℕ} (h : d ≤ r ∧ r ≤ s ∧ s ≤ l) (hl : l ≤ N) (q : ℝ) :
    correction β q a Y F u (T r) (T s) ≤ q^4 *
      (windowCurrent β 0 a Y u F (T l) - windowCurrent β 0 a Y u F (T d)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have k := (transport ha hu hy hf (hr r (by omega)) (hr s (by omega)) (hm _ _ h₂) q).2
  have m := current_mono β le_rfl ha hu hy hf
    (hr d (by omega)) (hr r (by omega)) (hm _ _ h₁)
  have n₁ := current_mono β le_rfl ha hu hy hf
    (hr s (by omega)) (hr l hl) (hm _ _ h₃)
  have hq := mul_le_mul_of_nonneg_left (sub_le_sub n₁ m) (show 0 ≤ q^4 by positivity)
  linarith only [k,hq]

set_option maxHeartbeats 1900000 in
-- Sum the actual signed currents before charging the block.
theorem small_motion (β q : ℝ) (hw : a ∈ I₁) {R r k : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (hr' : 64 * r ≤ R) (hk : 0 < k) (hl : 128 * k ≤ R) (c : Bool → ℝ)
    (hs : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c)
    {ε : ℝ} (hp : 28672 * k * creditScale c * (q * R) ^ 4 ≤ ε)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j)) :
    ∃ d, r ≤ d ∧ d+k ≤ R/32 ∧ moving β q a R c b σ x u v d k ε := by
  let Y := source β R c b σ x
  let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
  let F := slice β Y blank (joined x R) Set.univ a
  let H := fun j ↦ slice β (Z j) (u j) (rim (x j) R) Set.univ a
  let I := fun d ↦ F d + ∑ j, H j d
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz (j) : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hf (d) : F d ∈ Set.Icc (0:ℝ) (countPrice R c b σ) :=
    slice_bounds β hy blank _ MeasurableSet.univ hw d (oscillation β hm c b σ x)
  have hh (j d) : H j d ∈ Set.Icc (0:ℝ) (scalePrice β R c) :=
    slice_bounds β (hz j) (u j) _ MeasurableSet.univ hw d
      (one_range β hr hm c (b j) (σ j) (x j) (hu j) (hv j))
  have hn : 0 ≤ I r := add_nonneg (hf r).1 (Finset.sum_nonneg fun j _ ↦ (hh j r).1)
  have hb (d) : I d ≤ (R : ℝ) ^ 5 * (2 * creditScale c * n) := by
    have h₁ : countPrice R c b σ ≤ scalePrice β R c * n := by
      refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
      unfold scalePrice
      rw [add_mul, mul_right_comm _ (n:ℝ)]
      exact le_add_of_nonneg_right (by positivity)
    have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hh j d).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    unfold I
    linarith only [(hf d).2, h₁, h₂, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
  have hc : 0 ≤ 2 * creditScale c * n := by unfold creditScale; positivity
  obtain ⟨d, hd, hd', ht⟩ := choose_run I hk hr' hl hc hn (fun d _ ↦ hb d)
    (q := q) (η := ε*n)
    (by linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)])
  refine ⟨d,hd,hd',?_⟩
  unfold moving
  intro _S _W X L₁ L₂ r' s h l hp' hq
  let J := fun j i ↦ windowCurrent β 0 a Y blank (X j) (L₁ j i)
  let G₁ := fun j i ↦ windowCurrent β 0 a (Z j) (u j) (X j) (L₁ j i)
  let G₂ := fun j i ↦ windowCurrent β 0 a (Z j) (u j) (edge β (u j) (v j)) (L₂ j i)
  have eq (i) (h' : i ≤ R/32) : I i = ∑ j, (J j i + (G₁ j i + G₂ j i)) := by
    rw [Finset.sum_add_distrib]
    have ht : F i = ∑ j, J j i := by
      simpa only [F,slice,Set.indicator_univ,windowEnergy] using
        joint_net β le_rfl hw.1 hw.2 hr h' c b σ x sep
    unfold I
    rw [ht]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by
      simpa only [H,slice,Set.indicator_univ,windowEnergy] using
        held_net β le_rfl hw.1 hw.2 hr h' c (b j) (σ j) (x j) (hu j) (hv j))
  rw [eq _ hd',eq _ (by omega),← Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum] at ht
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num : (0:ℝ) ≤ 112)) ht
  intro j _
  have hx : Continuous (X j) := source_cont _ _ _ _ _ _
  have j₁ := stretch (T := L₁ j) (A := fun i ↦ outer (x j) (3*R/5-i))
    hy hx (fun i hi ↦ torus_reads β hr hi c b σ x sep j)
    (fun _ _ hi ↦ (nest R hi (x j)).1) hw.1 hw.2 (hp' j) hd' q
  have j₂ := stretch (T := L₁ j) (A := fun i ↦ outer (x j) (3*R/5-i))
    (hz j) hx
    (fun i hi ↦ (held_reads β hr hi c (b j) (σ j) (x j) (hu j) (hv j)).1)
    (fun _ _ hi ↦ (nest R hi (x j)).1) hw.1 hw.2 (hq j) hd' q
  have j₃ := stretch (T := L₂ j) (A := fun i ↦ disk (x j) (3*R/5+i))
    (hz j) (edge_cont _ _ _)
    (fun i hi ↦ (held_reads β hr hi c (b j) (σ j) (x j) (hu j) (hv j)).2)
    (fun _ _ hi ↦ (nest R hi (x j)).2) hw.1 hw.2 (hq j) hd' q
  refine (add_le_add j₁ (add_le_add j₂ j₃)).trans_eq ?_
  unfold J G₁ G₂
  ring

set_option maxHeartbeats 1200000 in
-- First choose the clock length, then a common block for both experiments.
/-- The absolute cost of every origin's independently chosen shell change
inside the selected run fits one common budget. Take a to be the physical
initial fifth endpoint in particular. This controls changes, not the
prediction already present at the entrance. -/
theorem physical_motion {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (D : ℕ) {P : ℝ} (hP : 0 < P) (c : Bool → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    128 * N ≤ R ∧ N * (q * R)^2 ≤ 1 ∧
    ∀ k : ℕ, 0 < k → 128 * k ≤ R → k * (q * R)^2 ≤ 1 →
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ a ∈ I₁, ∃ d, 4 * D ≤ d ∧ d+k ≤ R/32 ∧ moving β q a R c b σ x u v d k ε := by
  have hc : 0 < creditScale c := by unfold creditScale; positivity
  let e := min 1 (min (1 / ((N:ℝ)+1)) (ε / (28672 * creditScale c)))
  have he : 0 < e := by unfold e; positivity
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hP he,
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 * D + 128 * N + 256)] with m hp hβ hx hm
  intro R β M₂ q
  have hm' : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hβ₀ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  change 0 + 48 * β < 1 * R at hβ
  have hs := scale_uniform β (show 1 ≤ R by omega)
    (by rw [abs_of_nonneg hβ₀]; linarith only [hβ, hβ₀]) c
  have hq : q * R ≤ e := hp _ (by positivity) le_rfl
  have hq' : 0 ≤ q * R := by unfold q; positivity
  have h₁ : (q * R)^2 ≤ e :=
    (pow_le_of_le_one hq' (hq.trans (min_le_left _ _)) (by decide : 2 ≠ 0)).trans hq
  have h₂ := h₁.trans (min_le_right _ _)
  have hn := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (h₂.trans (min_le_left _ _))
  have hb' := (le_div_iff₀ (by positivity : 0 < 28672 * creditScale c)).mp
    (h₂.trans (min_le_right _ _))
  refine ⟨by omega, by linarith only [hn, sq_nonneg (q*R)], ?_⟩
  intro k hk hl ht n b σ x sep u v hu hv
  have h₃ : 28672 * k * creditScale c * (q * R)^4 ≤ ε := by
    have h := mul_le_mul_of_nonneg_right ht (by positivity :
      0 ≤ (q * R)^2 * (28672 * creditScale c))
    linarith only [h, hb']
  intro a ha'
  exact small_motion β q ha' hr hx.2.2.1 (by omega : 64 * (4*D) ≤ R) hk hl c hs h₃ b σ x
    (fun i j h ↦ hx.2.2.2 _ _ (sep i j h)) u v hu hv

set_option maxHeartbeats 2100000 in
-- Keep the two clocks, the ordered lists and the edge subtraction in one specialization.
/-- Along the original two-loop schedule the error of the signed pair formula
is at most nine epsilon per origin. The fifth term here ends at the prescribed
cutoff. The first four passes remain literal, with no second late charge. -/
theorem physical_pairs {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε →
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let a₀ := cutoff β q R
    let s := factorTime c (ε/4) * baseTime β q R
    0 < s ∧ s ≤ a₀ ∧ a₀ ≤ 1 ∧ 4 * D < R / 32 ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let S := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    let A := allEnds β q S blank T
    let F := outstanding β q R S blank T
    let J := shiftedPrice β q R S blank T
    (∀ d : Fin n → ℕ, (∀ j, 4*D ≤ d j ∧ d j ≤ R/32) →
    ∀ E : Fin n → Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      (∀ j, light β a₀ R S (localHead β R c (b j) (σ j) (x j)) blank
        (inward R (d j) (x j)) (scalePrice β R c) (E j)) →
      |F - (wallPrice β q S blank 4 T +
        ∑ j, (middle β q a₀ R (scalePrice β R c) S (localHead β R c (b j) (σ j) (x j)) blank
          (inward R (d j) (x j)) (E j) -
          correction β q a₀ S (localHead β R c (b j) (σ j) (x j)) blank
            (inward R (4*D) (x j)) (inward R (d j) (x j))))| ≤ 9*ε*n) ∧
    |F-J| ≤ ε/4*n ∧ J ≤ 2*A + ε*n ∧ A ≤ J + ε*n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β S (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let U := ∑ j, outstanding β q R (Z j) (u j) (Ls j)
    let B := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let W := ∑ j, shiftedPrice β q R (Z j) (u j) (Ls j)
    (∀ j, ∀ d : ℕ, 4*D ≤ d → d ≤ R/32 →
      ∀ E : Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      light β a₀ R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
        (inward R d (x j)) (scalePrice β R c) E →
      let I := ∫ t in (0:ℝ)..a₀, debitAt β (Z j) (u j) (edge β (u j) (v j))
        (outward R (4*D) (x j)) t
      0 ≤ I ∧ |outstanding β q R (Z j) (u j) (Ls j) -
        (wallPrice β q (Z j) (u j) 4 (Ls j) +
        (middle β q a₀ R (scalePrice β R c) (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
          (inward R d (x j)) E - correction β q a₀ (Z j)
            (localHead β R c (b j) (σ j) (x j)) (u j) (inward R (4*D) (x j))
            (inward R d (x j)) - q^4 * I))| ≤ 9*ε) ∧
    |U-W| ≤ ε/4*n ∧ W ≤ 2*B + ε*n ∧ B ≤ W + ε*n ∧
    W ≤ 3 / 2 * C + ε*n ∧ C ≤ 3 / 2 * W + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_change (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε 0 hε (by intro h'; exact (lt_irrefl _ h').elim),
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (2 * (WilsonLateTilt4D.cost c + 20736) / ε)),
    eventually_ge_atTop (256 : ℕ)] with m hm hz h₃ h₅ hm'
  intro R β M₂ q a₀ s
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hb' : 1 ≤ β := h₃
  have hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ ε * β := by
    rw [mul_comm ε β]
    exact (div_le_iff₀ hε).mp h₅
  obtain ⟨sp,hsa,ha',hD',rest⟩ := hm
  have hD₁ : 4 * D ≤ R / 32 := hD'.le
  have ha : 0 ≤ a₀ := sp.le.trans hsa
  have hs : q^4 * scalePrice β R c ≤ ε * R := by
    have f := mul_le_mul_of_nonneg_right (forward_scale hb' hR ha' c hp)
      (Nat.cast_nonneg (α := ℝ) R)
    have g := mul_le_mul_of_nonneg_left (scale_le hb' (by omega : 1 ≤ R) c)
      (show 0 ≤ q^4 by positivity)
    linarith only [f,g]
  refine ⟨sp,hsa,ha',hD',?_⟩
  intro n b σ x sep S T A F J
  have sep' : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
  obtain ⟨hT,ha₁,ha₂,ha₃,ha₄,hrest⟩ := rest n b σ x sep
  refine ⟨?_,ha₂,ha₃,ha₄,?_⟩
  · intro d hd' E hE
    have hi := ha₁ (fun _ ↦ ∅) (fun _ ↦ MeasurableSet.empty)
      (fun _ ↦ by rw [setIntegral_empty]; positivity)
    let V := fun j ↦ localHead β R c (b j) (σ j) (x j)
    let W := fun j ↦ inward R (4*D) (x j)
    let Z := fun j ↦ inward R (d j) (x j)
    have hj : |(∑ j, residual β q a₀ R S (V j) blank (W j) ∅) -
        ∑ j, (middle β q a₀ R (scalePrice β R c) S (V j) blank (Z j) (E j) -
          correction β q a₀ S (V j) blank (W j) (Z j))| ≤ 8*ε*n := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hY : Continuous S := source_cont _ _ _ _ _ _
      have ht (j) := transport_cost ha ha' hY (source_cont _ _ _ _ _ _)
        (torus_reads β hR hD₁ c b σ x sep' j)
        (torus_reads β hR (hd' j).2 c b σ x sep' j) (nest R (hd' j).1 (x j)).1
        ((hT _ hD₁ a₀ hsa ha').2 j) ((hT _ (hd' j).2 a₀ hsa ha').2 j)
        (core_compare hb' hR (hd' j).2 hM ha ha' hs (b j) (σ j) (x j) (u := blank)
          (fun _ _ ↦ rfl) hY (hE j))
      exact (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ ht j).trans_eq
        (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
    refine (abs_sub_le _ (wallPrice β q S blank 4 T +
      ∑ j, residual β q a₀ R S (V j) blank (W j) ∅) _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact (add_le_add hi hj).trans_eq (by ring)
  intro u v hu hv E hE Y Z Ls U B C W
  obtain ⟨hZ,h₁,h₂,h₃',h₄,h₅',h₆⟩ := hrest u v hu hv E hE
  refine ⟨?_,h₂,h₃',h₄,h₅',h₆⟩
  intro j d hd₁ hd₂ A' hA I
  obtain ⟨hi,hj⟩ := h₁ j ∅ MeasurableSet.empty (by rw [setIntegral_empty]; positivity)
  have hc : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hk := transport_cost ha ha' hc (source_cont _ _ _ _ _ _)
    (held_reads β hR hD₁ c (b j) (σ j) (x j) (hu j) (hv j)).1
    (held_reads β hR hd₂ c (b j) (σ j) (x j) (hu j) (hv j)).1 (nest R hd₁ (x j)).1
    (hZ j _ hD₁ a₀ hsa ha').2 (hZ j _ hd₂ a₀ hsa ha').2
    (core_compare hb' hR hd₂ hM ha ha' hs (b j) (σ j) (x j) (fun l ↦ (hu j l).mpr) hc hA)
  refine ⟨hi,?_⟩
  refine (abs_sub_le _ (wallPrice β q (Z j) (u j) 4 (Ls j) +
    (residual β q a₀ R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
      (inward R (4*D) (x j)) ∅ - q^4 * I)) _).trans ?_
  rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
  exact (add_le_add hj hk).trans_eq (by ring)

end
end Aperanton.WilsonPairedRecords4D
