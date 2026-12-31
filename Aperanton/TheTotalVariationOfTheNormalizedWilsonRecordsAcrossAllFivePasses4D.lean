import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Aperanton.TheSpeedOfTheNormalizedRecordChangeAtTheFifthWilsonWall4D

/-!
# One dominating density for every tilt of each Wilson wall

Normalize before taking variation. The comparison applies even to
a time interval chosen separately at every record after seeing its
entire trajectory. The remaining large record costs are left explicit.
-/

namespace Aperanton.WilsonRecordSweep4D

open Aperanton.WilsonFastRecords4D
open Aperanton.WilsonPairedRecords4D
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

variable {r K : ℝ}

def traffic (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  density β t Y u T V * |wallSignal β t Y u T V|

def envelope (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  density β 0 Y u T V + ∫ s in (0 : ℝ)..1, traffic β s Y u T V

theorem path_time (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    Continuous (fun s ↦ density β s Y u T V) ∧ Continuous (fun s ↦ wallSignal β s Y u T V) :=
  ⟨(continuous_iff_continuousAt.mpr
    (fun s ↦ (log_score β s hy u T V).continuousAt)).rexp,
    continuous_iff_continuousAt.mpr (fun s ↦ (score_change β s hy u T V).continuousAt)⟩

theorem covers_interval (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) {t : ℝ} (ht : t ∈ I₁) :
    density β t Y u T V ≤ envelope β Y u T V := by
  let f := fun s ↦ density β s Y u T V
  let g := fun s ↦ wallSignal β s Y u T V
  obtain ⟨hp,hg⟩ := path_time β hy u T V
  have hd (s : ℝ) : HasDerivAt f (f s * g s) s := (log_score β s hy u T V).exp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (fun s _ ↦ hd s) ((hp.mul hg).intervalIntegrable _ _)
  have h (s) : 0 ≤ traffic β s Y u T V := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hc : Continuous (fun s ↦ traffic β s Y u T V) := hp.mul hg.abs
  have hlo := intervalIntegral.integral_mono_on ht.1
    ((hp.mul hg).intervalIntegrable _ _) (hc.intervalIntegrable (μ := volume) _ _)
    (fun s _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  have hhi := intervalIntegral.integral_nonneg (μ := volume) ht.2 (fun s _ ↦ h s)
  have hab := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t 1)
  change f t ≤ f 0 + _
  rw [← sub_le_iff_le_add', ← he, ← hab]
  exact hlo.trans (le_add_of_nonneg_right hhi)

theorem traffic_swap (β : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    Continuous (envelope β Y u T) ∧
    ContinuousOn (fun s ↦ ∫ V, traffic β s Y u T V ∂π₀) I₁ ∧
    (∫ V, envelope β Y u T V ∂π₀) = (∫ V, density β 0 Y u T V ∂π₀) +
      ∫ s in (0 : ℝ)..1, ∫ V, traffic β s Y u T V ∂π₀ := by
  obtain ⟨h,h',he⟩ := swap_time zero_le_one (fun t ↦ traffic β t Y u T)
    ((density_path β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).mul
      (signal_ct β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).abs)
  have hp : Continuous (density β 0 Y u T) := density_path β hy u T continuous_const continuous_id'
  exact ⟨hp.add h,h',by rw [he]; exact integral_add (integrable_cont hp) (integrable_cont h)⟩

theorem traffic_bound (β t : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    (∫ V, traffic β t Y u T V ∂π₀) ≤ Real.sqrt (remaining β t Y u) := by
  let g := wallSignal β t Y u T
  let m := average β t Y u (fun V ↦ |g V|)
  have hg : Continuous g := signal_ct β hy u T continuous_const continuous_id'
  have h := density_test β t hy hg.abs u T hf (fun V W ↦
    congrArg abs (signal_fixed β t Y u (Finset.Subset.refl T) u V W))
  change m = (∫ V, traffic β t Y u T V ∂π₀) at h
  rw [← h]
  apply Real.le_sqrt_of_sq_le
  have ho := ordered_mean β t hy u
    (f := fun V ↦ 2*m*|g V| - m^2) (g := fun V ↦ g V ^ 2)
    ((continuous_const.mul hg.abs).sub continuous_const) (hg.pow 2) (fun V ↦ by
      nlinarith only [sq_nonneg (|g V|-m),sq_abs (g V)])
  rw [avg_sub β t hy u (show Continuous (fun V ↦ 2*m*|g V|) from continuous_const.mul hg.abs)
      (continuous_const (y := m^2)),
    mean_on_fiber β t hy u (fun _ ↦ m^2) _ (fun _ ↦ rfl)] at ho
  have hx : average β t Y u (fun V ↦ 2*m*|g V|) = 2*m*m := by
    change _ = 2*m*average β t Y u (fun V ↦ |g V|)
    simp only [average,meanAt,parent,mul_left_comm _ (2*m),integral_const_mul,mul_div_assoc]
  rw [hx] at ho
  change 2*m*m-m^2 ≤ wallEnergy β t Y u T at ho
  have hn := ordered_mean β t hy u (f := fun _ ↦ 0) continuous_const (vWall_cont β t hy u T)
    (fun V ↦ remaining_nonneg β t hy (fasten T u V))
  rw [mean_on_fiber β t hy u (fun _ ↦ 0) _ (fun _ ↦ rfl),hidden β t hy] at hn
  linarith only [hn,ho]

def travel (β : ℝ) (R : ℕ) (c : Bool → ℝ) :=
  1 + (2 * WilsonLateTilt4D.cost c + 7) * β * (R : ℝ)^2

theorem travel_pos (hb : 1 ≤ β) (R : ℕ) (c : Bool → ℝ) :
    0 < travel β R c := by
  have hc := WilsonLateTilt4D.cost_pos c
  have hp := zero_lt_one.trans_le hb
  unfold travel
  positivity

theorem cover_mass (hb : 1 ≤ β) (hr : 128 ≤ R) (c : Bool → ℝ)
    {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (hf : ∀ l ∈ T, u l = none) {N : ℝ} (hn : 1 ≤ N)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * remaining β t Y u) ≤
      2 * WilsonLateTilt4D.cost c * β * (R : ℝ) ^ 4 * N) :
    (∫ V, envelope β Y u T V ∂π₀) ≤ travel β R c * N := by
  have hc := remaining_cont β hy u
  have hv (s) := remaining_nonneg β s hy u
  have hR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨_,hi,he⟩ := traffic_swap β hy u T
  rw [he,density_one β 0 hy u T hf]
  have hs := speed_integral (V := fun s ↦ remaining β s Y u) (C := WilsonLateTilt4D.cost c*N)
    hb hR hc hv (hc.intervalIntegrable 0 1) (fun s ↦ by linarith only [hv s])
    (by linarith only [hw])
  refine (add_le_add hn ((intervalIntegral.integral_mono_on zero_le_one
    (hi.intervalIntegrable_of_Icc zero_le_one) (hc.sqrt.intervalIntegrable _ _)
    (fun t _ ↦ traffic_bound β t hy u T hf)).trans hs)).trans ?_
  unfold travel
  linarith only [mul_le_mul_of_nonneg_right hn
    (show 0 ≤ β * (R : ℝ)^2 from mul_nonneg (zero_le_one.trans hb) (sq_nonneg _))]

theorem joint_budget (hb : 1 ≤ β) (hr : 128 ≤ R) (hM : R / 2 < M)
    (hd : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    (∫ t in (0 : ℝ)..1, (t + floorTime β) * remaining β t Y blank) ≤
      2 * WilsonLateTilt4D.cost c * β * (R : ℝ) ^ 4 * n := by
  intro Y
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hi := remaining_cont β hy blank
  have h₁ : countPrice R c b σ ≤ scalePrice β R c * n := by
    refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
    unfold scalePrice
    rw [add_mul, mul_right_comm _ (n:ℝ)]
    exact le_add_of_nonneg_right (by positivity)
  have hh := (held_pressure β hy blank (oscillation β hM c b σ x)).trans h₁
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ floorTime β from (Real.exp_pos _).le)
  have hi₁ : IntervalIntegrable (fun t ↦ t * remaining β t Y blank) volume 0 1 :=
    (continuous_id'.mul hi).intervalIntegrable 0 1
  have hi₂ := (hi.intervalIntegrable (μ := volume) 0 1).const_mul (floorTime β)
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul]
  have he := torus_entropy hb hr hM hd c b σ x sep
  change (∫ t in (0 : ℝ)..1, t * remaining β t Y blank) ≤ _ at he
  linarith only [he,hf,mul_le_mul_of_nonneg_right (early_budget hb (by omega) hd c)
    (Nat.cast_nonneg (α := ℝ) n)]

def pathEnergy (β a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ t in (0 : ℝ)..a, density β t Y u T V * wallSignal β t Y u T V ^ 2

theorem path_energy (β : ℝ) (ha : 0 ≤ a) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    Continuous (pathEnergy β a Y u T) ∧
    windowEnergy β 0 a Y u T = ∫ V, pathEnergy β a Y u T V ∂π₀ := by
  obtain ⟨hc,_,he⟩ := swap_time ha (fun t V ↦ density β t Y u T V * wallSignal β t Y u T V ^ 2)
    ((density_path β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).mul
      ((signal_ct β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).pow 2))
  refine ⟨hc,Eq.trans ?_ he⟩
  apply intervalIntegral.integral_congr
  intro t _
  exact density_test β t hy
    ((signal_ct β hy u T continuous_const continuous_id').pow 2) u T hf
    (fun V W ↦ congrArg (· ^ 2) (signal_fixed β t Y u (Finset.Subset.refl T) u V W))

def current (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  density β t Y u T V * wallSignal β t Y u T V

/-- The signed cost on one fixed record, including its two boundary currents. -/
theorem path_compensation (β a : ℝ) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    pathEnergy β a Y u T V =
      current β a Y u T V - current β 0 Y u T V +
        ∫ t in (0 : ℝ)..a, density β t Y u T V *
          (remaining β t Y u - vWall β t Y u T V) := by
  let p := fun s ↦ density β s Y u T V
  let g := fun s ↦ wallSignal β s Y u T V
  let D := fun s ↦ remaining β s Y u - vWall β s Y u T V
  obtain ⟨cp,cg⟩ := path_time β hy u T V
  have cd : Continuous D := (remaining_cont β hy u).sub (remaining_cont β hy (fasten T u V))
  have hi : IntervalIntegrable (fun t ↦ p t * g t ^ 2) volume 0 a :=
    (cp.mul (cg.pow 2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t ↦ p t * D t) volume 0 a :=
    (cp.mul cd).intervalIntegrable _ _
  have hd (s) : HasDerivAt (fun t ↦ p t * g t) (p s * g s ^ 2 - p s * D s) s := by
    convert ((log_score β s hy u T V).exp.mul (score_change β s hy u T V)) using 1
    · rfl
    · unfold p g D density vWall
      ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at eq
  exact sub_eq_iff_eq_add.mp eq

/-- A one-sided estimate. Only falls matter. Subtract the terminal
minimum over every remaining interval, then apply the second mean
value theorem to the resulting monotone function against the signed
density derivative. -/
theorem one_way {p g : ℝ → ℝ} (hp : Continuous p) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt p (p t * g t) t) (hn : ∀ t, 0 ≤ p t)
    (ha : 0 ≤ a) {k : ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) a, ∀ t ∈ Set.Icc s a, g s - g t ≤ k) :
    (∫ t in (0 : ℝ)..a, p t * g t ^ 2) - (p a * g a - p 0 * g 0) ≤
      k * (p 0 + ∫ t in (0 : ℝ)..a, p t * |g t|) := by
  let r := fun s ↦ sInf (g '' Set.Icc s a)
  have hc (s : ℝ) (hs : s ≤ a) : IsLeast (g '' Set.Icc s a) (r s) := by
    have h := isCompact_Icc.image_of_continuousOn
      (hg.continuousOn : ContinuousOn g (Set.Icc s a))
    exact h.isLeast_sInf ((Set.nonempty_Icc.mpr hs).image g)
  have hr (s) (hs : s ∈ Set.Icc (0 : ℝ) a) : r s ≤ g s ∧ g s ≤ r s + k := by
    obtain ⟨t,ht,he⟩ := (hc s hs.2).1
    exact ⟨(hc s hs.2).2 ⟨s,Set.left_mem_Icc.mpr hs.2,rfl⟩,
      by linarith only [hf s hs t ht,he]⟩
  have hm : MonotoneOn r (Set.Icc 0 a) := by
    intro x hx y hy hxy
    exact (hc x hx.2).2 ((Set.image_mono (Set.Icc_subset_Icc hxy le_rfl)) (hc y hy.2).1)
  have he : r a = g a := by simp [r]
  let f := fun s ↦ r s - r 0
  have mf : MonotoneOn f (Set.Icc 0 a) :=
    fun _ hx _ hy h ↦ sub_le_sub (hm hx hy h) le_rfl
  let v := fun t ↦ p t * g t
  have cv : Continuous v := hp.mul hg
  have hv (s t) : (∫ x in s..t, v x) = p t - p s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (cv.intervalIntegrable _ _)
  have iv := cv.intervalIntegrable (μ := volume) 0 a
  have fi : IntervalIntegrable f volume 0 a := by
    apply MonotoneOn.intervalIntegrable
    rwa [Set.uIcc_of_le ha]
  obtain ⟨x,_,hx⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    ha (show 0 ≤ f 0 by simp [f]) mf iv
  rw [hv] at hx
  have ij : IntervalIntegrable (fun t ↦ p t * |g t|) volume 0 a :=
    (hp.mul hg.abs).intervalIntegrable _ _
  have i₁ := fi.mul_continuousOn cv.continuousOn
  have i₂ := iv.const_mul (r 0)
  have i₃ := ij.const_mul k
  have iq : IntervalIntegrable (fun t ↦ p t * g t ^ 2) volume 0 a :=
    (hp.mul (hg.pow 2)).intervalIntegrable _ _
  have ho := intervalIntegral.integral_mono_on ha iq ((i₁.add i₂).add i₃) (fun t ht ↦ by
    change _ ≤ f t * v t + r 0 * v t + k * (p t * |g t|)
    obtain ⟨hl,hu⟩ := hr t ht
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (g t)) (sub_nonneg.mpr hl)
    have h₂ := mul_le_mul_of_nonneg_right (show g t - r t ≤ k by linarith) (abs_nonneg (g t))
    unfold f v
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) (hn t)])
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
    hx,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hv] at ho
  have h₀ : 0 ≤ f a := sub_nonneg.mpr (hm (Set.left_mem_Icc.mpr ha)
    (Set.right_mem_Icc.mpr ha) ha)
  have hx' := mul_nonneg h₀ (hn x)
  unfold f at ho hx'
  rw [he] at ho hx'
  linarith only [ho,hx',mul_le_mul_of_nonneg_left (hr 0 (Set.left_mem_Icc.mpr ha)).2 (hn 0)]

def netAt (β a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  pathEnergy β a Y u T V - (current β a Y u T V - current β 0 Y u T V)

theorem net_eq (β a : ℝ) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) :
    netAt β a Y u T V = ∫ t in (0 : ℝ)..a, density β t Y u T V *
      (remaining β t Y u - vWall β t Y u T V) := by
  unfold netAt
  rw [path_compensation β a hy u T V,add_sub_cancel_left]

theorem current_cancels (β t : ℝ) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    Continuous (current β t Y u T) ∧ (∫ V, current β t Y u T V ∂π₀) = 0 := by
  have hg : Continuous (wallSignal β t Y u T) := signal_ct β hy u T continuous_const continuous_id'
  have hp : Continuous (density β t Y u T) := density_path β hy u T continuous_const continuous_id'
  exact ⟨hp.mul hg,(density_test β t hy hg u T hf
    (signal_fixed β t Y u (Finset.Subset.refl T) u)).symm.trans (signal_zero β t hy u T)⟩

theorem net_energy (β : ℝ) (ha : 0 ≤ a) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    Continuous (netAt β a Y u T) ∧
    windowEnergy β 0 a Y u T = ∫ V, netAt β a Y u T V ∂π₀ := by
  obtain ⟨hc,he⟩ := path_energy β ha hy u T hf
  obtain ⟨h₁,c₁⟩ := current_cancels β a hy u T hf
  obtain ⟨h₀,c₀⟩ := current_cancels β 0 hy u T hf
  have hd : Continuous (fun V ↦ current β a Y u T V - current β 0 Y u T V) := h₁.sub h₀
  refine ⟨hc.sub hd,?_⟩
  unfold netAt
  rw [integral_sub (integrable_cont hc) (integrable_cont hd),
    integral_sub (integrable_cont h₁) (integrable_cont h₀),c₁,c₀,sub_zero,sub_zero,he]

/-- Preserve the entire negative integral, even on records with small falls. -/
def excessAt (β a w b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  let d := w * netAt β a Y u T V
  min d 0 + max (d - b * envelope β Y u T V) 0

def dueAt (β a w b : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ V, excessAt β a w b Y u T V ∂π₀

theorem fall_required (β : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (V : Ω) {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (h : 0 < excessAt β a w b Y u T V) :
    ∃ s ∈ Set.Icc (0 : ℝ) a, ∃ t ∈ Set.Ioc s a,
      b < w * (wallSignal β s Y u T V - wallSignal β t Y u T V) := by
  by_contra! hf
  let p := fun r ↦ density β r Y u T V
  let g := fun r ↦ wallSignal β r Y u T V
  obtain ⟨hp,hg⟩ := path_time β hy u T V
  have hh := one_way (p := p) (g := g) hp hg
    (fun s ↦ (log_score β s hy u T V).exp) (fun _ ↦ (Real.exp_pos _).le)
    ha (k := b/w) (fun s hs t ht ↦ by
      rw [le_div_iff₀ hw,mul_comm]
      rcases ht.1.eq_or_lt with he | hl
      · subst t
        simpa using hb
      exact hf s hs t ⟨hl,ht.2⟩)
  have hn : Continuous (fun t ↦ p t * |g t|) := hp.mul hg.abs
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hn.intervalIntegrable (μ := volume) 0 a) (hn.intervalIntegrable a 1)
  have hl := intervalIntegral.integral_nonneg (μ := volume) hu
    (fun t _ ↦ show 0 ≤ p t * |g t| from mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hv : p 0 + (∫ t in (0 : ℝ)..a, p t * |g t|) ≤ envelope β Y u T V :=
    add_le_add le_rfl ((le_add_of_nonneg_right hl).trans_eq he)
  have h₀ : netAt β a Y u T V ≤ b / w * envelope β Y u T V :=
    hh.trans (mul_le_mul_of_nonneg_left hv (div_nonneg hb hw.le))
  rw [div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm] at h₀
  dsimp only [excessAt] at h
  rw [max_eq_right (sub_nonpos.mpr h₀),add_zero] at h
  exact h.not_ge (min_le_right _ _)

theorem clip_signed {d z : ℝ} (hz : 0 ≤ z) :
    d - (min d 0 + max (d - z) 0) ∈ Set.Icc (0 : ℝ) z := by
  rw [Set.mem_Icc]
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem cap_loss (β : ℝ) (ha : 0 ≤ a) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none)
    (w : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    w * windowEnergy β 0 a Y u T - dueAt β a w b Y u T ∈
      Set.Icc (0 : ℝ) (b * ∫ V, envelope β Y u T V ∂π₀) := by
  obtain ⟨hc,he⟩ := net_energy β ha hy u T hf
  have hp := (traffic_swap β hy u T).1
  have hc' : Continuous (fun V ↦ w * netAt β a Y u T V) := continuous_const.mul hc
  have hp' : Continuous (fun V ↦ b * envelope β Y u T V) := continuous_const.mul hp
  have h : Continuous (excessAt β a w b Y u T) :=
    (hc'.min continuous_const).add ((hc'.sub hp').max continuous_const)
  have hi := integrable_cont hc' (ν := π₀)
  have hj := integrable_cont h (ν := π₀)
  have hl (V : Ω) : 0 ≤ b * envelope β Y u T V :=
    mul_nonneg hb (le_trans (Real.exp_pos _).le
      (covers_interval β hy u T V (Set.left_mem_Icc.mpr zero_le_one)))
  unfold dueAt
  rw [he,← integral_const_mul,← integral_const_mul,← integral_sub hi hj]
  exact ⟨integral_nonneg (fun V ↦ (clip_signed (d := w * netAt β a Y u T V) (hl V)).1),
    integral_mono (hi.sub hj) (integrable_cont hp') (fun V ↦
      (clip_signed (d := w * netAt β a Y u T V) (hl V)).2)⟩

def fiveDue (β q b : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) :=
  (∑ i ∈ Finset.range 4, dueAt β 1 (q^i) b Y u (T i)) +
    dueAt β (cutoff β q R) (q^4) b Y u (T 4)

def allowanceAt (N ε r : ℝ) := if N = 0 then 0 else ε / r

theorem charge_five (hb : 1 ≤ β) (hr : 128 ≤ R) (c : Bool → ℝ)
    {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (hf : ∀ i ≤ 4, ∀ l ∈ T i, u l = none)
    {N ε : ℝ} (hn : N = 0 ∨ 1 ≤ N) (he : 0 < ε)
    (hw : (∫ t in (0 : ℝ)..1, (t + floorTime β) * remaining β t Y u) ≤
      2 * WilsonLateTilt4D.cost c * β * (R : ℝ) ^ 4 * N) :
    outstanding β q R Y u T - fiveDue β q (allowanceAt N ε (travel β R c)) R Y u T ∈
      Set.Icc (0 : ℝ) (5 * ε * N) := by
  let b := allowanceAt N ε (travel β R c)
  have ht := travel_pos hb R c
  have hp : 0 ≤ b := by unfold b allowanceAt; split <;> positivity
  have hi (i : ℕ) (h : i ≤ 4) (a : ℝ) (ha : 0 ≤ a) :
      q^i * windowEnergy β 0 a Y u (T i) - dueAt β a (q^i) b Y u (T i) ∈
        Set.Icc (0 : ℝ) (ε*N) := by
    have h₁ := cap_loss β ha hy u (T i) (hf i h) (q^i) hp
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    rcases hn with h₀ | h₀
    · simp [b,allowanceAt,h₀]
    refine (mul_le_mul_of_nonneg_left (cover_mass hb hr c hy u _ (hf i h) h₀ hw)
      hp).trans_eq ?_
    have nz := (zero_lt_one.trans_le h₀).ne'
    simp only [b,allowanceAt,ite_eq_right nz]
    field_simp
  have h₁ := hi 4 le_rfl (cutoff β q R) (by unfold cutoff; positivity)
  let f := fun i ↦ q^i * windowEnergy β 0 1 Y u (T i) - dueAt β 1 (q^i) b Y u (T i)
  have hl : 0 ≤ ∑ i ∈ Finset.range 4, f i :=
    Finset.sum_nonneg fun i h ↦ (hi i (Finset.mem_range.mp h).le 1 zero_le_one).1
  have hu : (∑ i ∈ Finset.range 4, f i) ≤ 4 * (ε*N) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ε*N) fun i h ↦
      (hi i (Finset.mem_range.mp h).le 1 zero_le_one).2).trans_eq ?_
    simp
  have ht' : wallPrice β q Y u 4 T =
      ∑ i ∈ Finset.range 4, q^i * windowEnergy β 0 1 Y u (T i) := by
    unfold wallPrice windowEnergy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (T i)),
      sub_zero,sub_self]
  unfold outstanding fiveDue
  rw [ht',add_sub_add_comm,← Finset.sum_sub_distrib]
  exact ⟨add_nonneg hl h₁.1,(add_le_add hu h₁.2).trans_eq (by ring)⟩

set_option maxHeartbeats 2600000 in
-- The height is chosen before the tuple and the two exterior assignments.
/-- Price the covered parts of all five passes using the very same signed
comparisons as in physical_speed. No second tail charge is made. -/
theorem physical_sweep {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ) (N : ℕ), 0 < ε →
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let a₀ := cutoff β q R
    let s := factorTime c (ε/4) * baseTime β q R
    let r := speedScale β q ε R c
    0 < r ∧ N ≤ r * a₀ ∧ 0 < s ∧ s ≤ a₀ ∧ a₀ ≤ 1 ∧ 4 * D < R / 32 ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let S := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    let A := allEnds β q S blank T
    let F := outstanding β q R S blank T
    let J := shiftedPrice β q R S blank T
    F - fiveDue β q (allowanceAt n ε (travel β R c)) R S blank T ∈
      Set.Icc (0 : ℝ) (5 * ε * n) ∧
    (∀ d : Fin n → ℕ, (∀ j, 4*D ≤ d j ∧ d j ≤ R/32) →
    ∀ E : Fin n → Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      (∀ j, light β a₀ R S (localHead β R c (b j) (σ j) (x j)) blank
        (inward R (d j) (x j)) (scalePrice β R c) (E j)) →
    ∀ f : Fin n → (Link4D (cube4 M₂) → G) → ℝ, (∀ j, reference (f j)) →
      |F - (wallPrice β q S blank 4 T +
        ∑ j, (swift β q a₀ r R (scalePrice β R c) S (localHead β R c (b j) (σ j) (x j)) blank
          (inward R (d j) (x j)) (f j) (E j) -
          correction β q a₀ S (localHead β R c (b j) (σ j) (x j)) blank
            (inward R (4*D) (x j)) (inward R (d j) (x j))))| ≤ 11*ε*n) ∧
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
    U - (∑ j, fiveDue β q (ε / travel β R c) R (Z j) (u j) (Ls j)) ∈
      Set.Icc (0 : ℝ) (5 * ε * n) ∧
    (∀ j, ∀ d : ℕ, 4*D ≤ d → d ≤ R/32 →
      ∀ E : Set ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)),
      light β a₀ R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
        (inward R d (x j)) (scalePrice β R c) E →
      ∀ f : (Link4D (cube4 M₂) → G) → ℝ, reference f →
      let I := ∫ t in (0:ℝ)..a₀, debitAt β (Z j) (u j) (edge β (u j) (v j))
        (outward R (4*D) (x j)) t
      0 ≤ I ∧ |outstanding β q R (Z j) (u j) (Ls j) -
        (wallPrice β q (Z j) (u j) 4 (Ls j) +
        (swift β q a₀ r R (scalePrice β R c) (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
          (inward R d (x j)) f E - correction β q a₀ (Z j)
            (localHead β R c (b j) (σ j) (x j)) (u j) (inward R (4*D) (x j))
            (inward R d (x j)) - q^4 * I))| ≤ 11*ε) ∧
    |U-W| ≤ ε/4*n ∧ W ≤ 2*B + ε*n ∧ B ≤ W + ε*n ∧
    W ≤ 3 / 2 * C + ε*n ∧ C ≤ 3 / 2 * W + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_speed (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε N hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε N hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (256 : ℕ)] with m hm hz hArc h₃ hm'
  intro R β M₂ q a₀ s r
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hb' : 1 ≤ β := h₃
  have hp := zero_lt_one.trans_le hb'
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 :=
    small_arc hp.le (hArc _ (by positivity) le_rfl)
  obtain ⟨h₁,h₂,h₃',h₄,h₅,h₆,rest⟩ := hm
  refine ⟨h₁,h₂,h₃',h₄,h₅,h₆,?_⟩
  intro n b σ x sep S T A F J
  obtain ⟨h₇,h₈,h₉,h₁₀,held⟩ := rest n b σ x sep
  refine ⟨?_,h₇,h₈,h₉,h₁₀,?_⟩
  · have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
      fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
    have hn : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
      exact_mod_cast (show n = 0 ∨ 1 ≤ n by omega)
    exact charge_five hb' hR c (source_cont _ _ _ _ _ _) blank T
      (fun _ _ _ _ ↦ rfl) hn hε (joint_budget hb' hR hM hcap c b σ x hs)
  intro u v hu hv E hE Y Z Ls U B C W
  refine ⟨?_,held u v hu hv E hE⟩
  have part (j : Fin n) :
      outstanding β q R (Z j) (u j) (Ls j) - fiveDue β q (ε / travel β R c) R
        (Z j) (u j) (Ls j) ∈ Set.Icc (0 : ℝ) (5 * ε) := by
    have hs (i : ℕ) (hi : i ≤ 4) : ∀ l ∈ Ls j i, u j l = none := by
      have hh := (held_free β hR c (b j) (σ j) (x j) (hu j) (hv j)
        ((Nat.mul_le_mul_right D hi).trans_lt h₆)).1
      simpa only [Ls,nearPair,rim,one_mul] using hh
    have hz' : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) (u j) (v j)
    have hm' := charge_five (q := q) hb' hR c hz' (u j) (Ls j) hs (N := 1) (Or.inr le_rfl)
      hε (by
        rw [mul_one]
        exact weighted_budget hb' hR hM hcap c (b j) (σ j) (x j) (hu j) (hv j))
    simpa only [allowanceAt,one_ne_zero,ite_false,mul_one] using hm'
  unfold U
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun j _ ↦ (part j).1),?_⟩
  refine (Finset.sum_le_sum (g := fun _ ↦ 5 * ε) fun j _ ↦ (part j).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end
end Aperanton.WilsonRecordSweep4D
