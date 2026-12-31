import Aperanton.TheTwoOrdersOfNormalizedWilsonRecordsAcrossTheFifthPass4D

/-!
# The change in log odds required by a signed Wilson record loss

Integrate the conditional susceptibility times the clock on the shorter
free ball, uniformly for every shell assignment. A second reference
density of total mass at most one can be chosen after the pins and
the shell. Use this bound to pay a linear-in-time part of the loss
in the two record orders. The remaining pairs require a fast fall of
the normalized likelihood ratio, with a strict earlier witness in the
difference of the two predictions. Keep every negative contribution.
-/

namespace Aperanton.WilsonFastRecords4D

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

/-- Entropy cost at a given record, including atypical records. -/
theorem record_entropy (hb : 1 ≤ β) (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hm : R / 2 < M) (hc : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none) (V : Ω) :
    let F := localHead β R c b σ x
    (∫ t in (0:ℝ)..1, t * vWall β t F u (inward R d x) V) ≤
      WilsonLateTilt4D.cost c * β * (R:ℝ)^4 := by
  intro F
  let T := inward R d x
  let h := innerPins x R d u V
  have hF : Continuous F := source_cont _ _ _ _ _ _
  have m : (fun t ↦ average β t F (fasten T u V) F) = fun t ↦ average β t F h F :=
    funext fun t ↦ inner_at β t hr hd c b σ x u V
  have v (t) : vWall β t F u T V = remaining β t F h := by
    have h₁ := mean_deriv β (fasten T u V) hF t
    rw [m] at h₁
    exact h₁.unique (mean_deriv β h hF t)
  change (∫ t in (0:ℝ)..1, t * vWall β t F u T V) ≤ _
  simp_rw [v, entropy_integral β hF h]
  let k := 3*R/5-d
  let j := (5*(k-1)+3)/4
  obtain ⟨h₁,h₂,h₃⟩ := pins_exact hr hd x hu V
  have hj : 1 ≤ j := by unfold j k; omega
  let H := 4608 * |(c b)⁻¹| * (R:ℝ)^4
  let P := WilsonLateTilt4D.free x j
  let Z := Real.log (parent β h (PinnedHeadTest4D.tilt F 1))
  let B := Real.log (∫ W, base β h W ∂π₀)
  let C := 442*β*P.card + H
  have bound (U : Ω) : F (fill h U) ≤ C + Z - B := by
    let w := fun W ↦ base β h W * PinnedHeadTest4D.tilt F 1 (fill h W)
    have hw : Integrable w π₀ :=
      integrable_cont ((base_cont β h).mul ((tilt_cont 1 hF).comp (pin_field h)))
    have eq := (tilted_tube_lower hb zero_le_one h₃ hF U (H := H) (fun _ hv ↦
      (abs_le.mp (source_change β (by omega : 1 ≤ R) hm c b σ x hc
        (close_fill h₃ (Real.exp_pos _) hv))).2)).trans
        (setIntegral_le_integral hw (ae_of_all _ fun W ↦
          (mul_pos (wilsonBoltzmann4D_pos χ β (fill h W))
            (Real.exp_pos (1 * F (fill h W)))).le))
    have hz := Real.log_le_log (mul_pos (base_pos β h) (Real.exp_pos _)) eq
    rw [Real.log_mul (base_pos β h).ne' (Real.exp_pos _).ne',Real.log_exp] at hz
    change B + (1 * (F (fill h U) - H) - 442 * β * P.card) ≤ Z at hz
    unfold C
    linarith only [hz]
  have hfix (U : Ω) : F (fill h U) = F U := by
    apply outside_fixed (fun l ↦ 4 * j / 5 < torusInfDist M x l.1)
    · intro l hl
      exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
        (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
    intro l hl
    have hpin : h l = none := (h₃ l).mpr (le_of_not_gt hl)
    simp [fill,hpin]
  simp_rw [hfix] at bound
  have k₁ := ordered_mean β 1 hF h hF (g := fun _ ↦ C + Z - B) continuous_const bound
  rw [mean_on_fiber β 1 hF h (fun _ ↦ C + Z - B) _ (fun _ ↦ rfl)] at k₁
  refine le_trans (b := C) ?_ ?_
  · change 1 * _ - Z + B ≤ C
    linarith only [k₁]
  have k₂ : (P.card : ℝ) ≤ 10368 * (R:ℝ)^4 :=
    by exact_mod_cast (free_card x hj).trans (Nat.mul_le_mul_left 10368 (Nat.pow_le_pow_left h₂ 4))
  have k₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by cases b <;> simp
  have k₄ := mul_le_mul_of_nonneg_right
    (k₃.trans (le_mul_of_one_le_right (by positivity) hb))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  unfold C H WilsonLateTilt4D.cost
  linarith only [k₄,mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans hb),
    mul_nonneg (zero_le_one.trans hb) (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)]

def reference (J : Ω → ℝ) : Prop :=
  Continuous J ∧ (∀ V, 0 ≤ J V) ∧ (∫ V, J V ∂π₀) ≤ 1

theorem use_tilt (β s : ℝ) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (hf : ∀ l ∈ T, u l = none) :
    reference (density β s Y u T) :=
  ⟨density_path β hy u T continuous_const continuous_id',fun _ ↦ (Real.exp_pos _).le,
    (density_one β s hy u T hf).le⟩

def toll (β a r : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (J : Ω → ℝ) (z : Ω × Ω) :=
  r * (density β 0 Y u T z.1 + J z.1) *
    ∫ t in (0:ℝ)..a, density β t Y u T z.2 * (t * vWall β t F u T z.1)

theorem toll_ct (β r : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ} (hy : Continuous Y)
    (hF : Continuous F) (u : L → Option G) (T : Finset L) {J : Ω → ℝ}
    (hj : reference J) : Continuous (toll β a r Y F u T J) := by
  let _ : MeasureSpace (Set.Icc (0:ℝ) a) := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (MeasureTheory.volume : Measure (Set.Icc (0:ℝ) a)) := by
    constructor
    rw [← volume_image_subtype_coe measurableSet_Icc,Set.image_univ,Subtype.range_coe]
    exact measure_Icc_lt_top
  have he (f : ℝ → ℝ) : (∫ s in (0:ℝ)..a, f s) = (∫ s : Set.Icc (0:ℝ) a, f s) := by
    rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le ha]
  unfold toll
  simp_rw [he]
  refine (continuous_const.mul ((density_path β hy u T continuous_const
    continuous_fst).add (hj.1.comp continuous_fst))).mul ?_
  exact continuous_integral_compact _ _
    ((density_path β hy u T (continuous_subtype_val.comp continuous_snd)
      (continuous_snd.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).mul
        (variance_path β hF u T (continuous_subtype_val.comp continuous_snd)
          (continuous_fst.comp continuous_fst))))

theorem toll_price (β : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 0 ≤ r)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) {J : Ω → ℝ} (hj : reference J) (hk : 0 ≤ K)
    (ht : ∀ V, (∫ t in (0 : ℝ)..1, t * vWall β t F u T V) ≤ K) :
    let B := toll β a r Y F u T J
    Continuous B ∧ (∀ z, 0 ≤ B z) ∧ (∫ z, doubleRow B z ∂π₂) ≤ 4 * r * K := by
  intro B
  have cb : Continuous B := toll_ct β r ha hy hF u T hj
  have cp := (use_tilt β 0 hy u T hf).1
  have p (V) : 0 ≤ density β 0 Y u T V + J V := add_nonneg (Real.exp_pos _).le (hj.2.1 V)
  refine ⟨cb,?_,?_⟩
  · intro z
    exact mul_nonneg (mul_nonneg hr (p _)) (intervalIntegral.integral_nonneg ha
      (fun t ht ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg ht.1 (remaining_nonneg β t hF (fasten T u z.1)))))
  have i : Integrable B π₂ := integrable_cont cb
  rw [double_mass cb,integral_prod _ i]
  let b := fun V ↦ r * (density β 0 Y u T V + J V) * K
  have j : Integrable b π₀ :=
    integrable_cont ((continuous_const.mul (cp.add hj.1)).mul continuous_const)
  have hi (V : Ω) : (∫ W, B (V,W) ∂π₀) ≤ b V := by
    let w := fun t ↦ t * vWall β t F u T V
    have cw : Continuous w := continuous_id'.mul (remaining_cont β hF (fasten T u V))
    have eq := (swap_time ha (fun t W ↦ density β t Y u T W * w t)
      ((density_path β hy u T (continuous_subtype_val.comp continuous_fst) continuous_snd).mul
        (cw.comp (continuous_subtype_val.comp continuous_fst)))).2.2
    simp only [integral_mul_const,density_one β _ hy u T hf,one_mul] at eq
    change (∫ W, r * (density β 0 Y u T V + J V) *
      (∫ t in (0:ℝ)..a, density β t Y u T W * w t) ∂π₀) ≤ _
    rw [integral_const_mul,← eq]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr (p V))
    refine le_trans ?_ (ht V)
    exact intervalIntegral.integral_mono_interval le_rfl ha hu
      ((ae_restrict_mem measurableSet_Ioc).mono
        (fun t ht ↦ mul_nonneg ht.1.le (remaining_nonneg β t hF (fasten T u V))))
      (cw.intervalIntegrable _ _)
  have g := integral_mono i.integral_prod_left j hi
  refine (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold b
  rw [integral_mul_const,integral_const_mul,
    integral_add (integrable_cont cp) (integrable_cont hj.1),density_one β 0 hy u T hf]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj.2.2 hr) hk]

def rateAt (β t r : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (J : Ω → ℝ) (z : Ω × Ω) :=
  r * (density β 0 Y u T z.1 + J z.1) *
    (density β t Y u T z.2 * (t * vWall β t F u T z.1))

theorem toll_time (β r : ℝ) (ha : 0 ≤ a) {Y F : Ω → ℝ} (hy : Continuous Y)
    (hF : Continuous F) (u : L → Option G) (T : Finset L) (J : Ω → ℝ) (z : Ω × Ω) :
    let b := fun t ↦ rateAt β t r Y F u T J z
    IntervalIntegrable b volume 0 a ∧ toll β a r Y F u T J z = ∫ t in (0:ℝ)..a, b t := by
  intro b
  constructor
  · apply ContinuousOn.intervalIntegrable_of_Icc ha
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_const.mul ((density_path β hy u T continuous_subtype_val
      continuous_const).mul (continuous_subtype_val.mul
        (variance_path β hF u T continuous_subtype_val continuous_const)))
  · simp only [b,rateAt,toll,intervalIntegral.integral_const_mul]

/-- The slope of the full normalized log odds, including the second
record. The two predictions have the same time and initial pins. -/
theorem earlier_score (β : ℝ) {t : ℝ} (ht : 0 < t) {Y : Ω → ℝ} (hy : Continuous Y)
    (u : L → Option G) (T : Finset L) (z : Ω × Ω) (w : ℝ)
    (h : w * t * weightAt β t Y u T z <
      weightAt β t Y u T z - weightAt β t Y u T z.swap) :
    (w * t < ∫ s in (0:ℝ)..t, wallSignal β s Y u T z.2 - wallSignal β s Y u T z.1) ∧
      ∃ s ∈ Set.Ioo (0:ℝ) t, w < wallSignal β s Y u T z.2 - wallSignal β s Y u T z.1 := by
  let L₁ := fun s ↦ logRow β s Y u T z.2 - logRow β s Y u T z.1
  let L₂ := fun s ↦ wallSignal β s Y u T z.2 - wallSignal β s Y u T z.1
  have hd (s) : HasDerivAt L₁ (L₂ s) s := (log_score β s hy u T z.2).sub
    (log_score β s hy u T z.1)
  have hc : Continuous L₁ := continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
  obtain ⟨s,hs,hg⟩ := exists_hasDerivAt_eq_slope L₁ L₂ ht hc.continuousOn (fun v _ ↦ hd v)
  have cg : Continuous L₂ :=
    (continuous_iff_continuousAt.mpr (fun s ↦ (score_change β s hy u T z.2).continuousAt)).sub
      (continuous_iff_continuousAt.mpr (fun s ↦ (score_change β s hy u T z.1).continuousAt))
  suffices lt : w * t < L₁ t - L₁ 0 by
    refine ⟨?_,s,hs,?_⟩
    · change w * t < ∫ s in (0:ℝ)..t, L₂ s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (cg.intervalIntegrable _ _)]
      exact lt
    · change w < L₂ s
      rwa [hg,sub_zero,lt_div_iff₀ ht]
  have hp : 0 < weightAt β t Y u T z := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hi : weightAt β t Y u T z.swap =
      Real.exp (L₁ 0 - L₁ t) * weightAt β t Y u T z := by
    simp only [weightAt,density,L₁,Prod.fst_swap,Prod.snd_swap,← Real.exp_add]
    congr 1
    ring
  rw [hi] at h
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (L₁ 0 - L₁ t)) hp.le
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h,h₁]

def fast (β a t r : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (J : Ω → ℝ) (z : Ω × Ω) : Prop :=
  let w := r * (1 + J z.1 / density β 0 Y u T z.1)
  interiorHit β a t R H Y F u T z ∧ 0 < t ∧ w*t < 1 ∧
    (w * t < ∫ s in (0:ℝ)..t, wallSignal β s Y u T z.2 - wallSignal β s Y u T z.1) ∧
    ∃ s ∈ Set.Ioo (0:ℝ) t, w < wallSignal β s Y u T z.2 - wallSignal β s Y u T z.1

theorem speed (β : ℝ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G)
    (T : Finset L) (J : Ω → ℝ) (z : Ω × Ω)
    (h : interiorHit β a t R H Y F u T z)
    (hh : rateAt β t r Y F u T J z < tiltOrder β t Y F u T z) :
    fast β a t r R H Y F u T J z := by
  let w := r * (1 + J z.1 / density β 0 Y u T z.1)
  let p := weightAt β t Y u T z
  let k := weightAt β t Y u T z.swap
  let v := vWall β t F u T z.1
  let l := vWall β t F u T z.2
  have h₁ : k < p := h.1.1
  have h₂ : l < v := h.1.2.1
  have hl : 0 ≤ l := remaining_nonneg β t hF (fasten T u z.2)
  have hk : 0 < k := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hv := hl.trans_lt h₂
  have hp := hk.trans h₁
  have hd : 0 < density β 0 Y u T z.1 := Real.exp_pos _
  have eq : rateAt β t r Y F u T J z = w * t * p * v := by
    unfold rateAt w p weightAt v
    field_simp
  have h₀ : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    intro he
    subst t
    dsimp only [k,p,weightAt] at h₁
    exact (lt_irrefl _ (h₁.trans_eq (mul_comm _ _)))
  rw [eq] at hh
  change w * t * p * v < (p-k)*(v-l) at hh
  have hlt : w*t*p < p-k :=
    lt_of_mul_lt_mul_right (hh.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_self v hl) (sub_nonneg.mpr h₁.le))) hv.le
  refine ⟨h,h₀,?_,earlier_score β h₀ hy u T z w hlt⟩
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [one_mul]
  exact hlt.trans (sub_lt_self _ hk)

def leftOver (β a r : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (J : Ω → ℝ) (z : Ω × Ω) :=
  max (balance β a Y F u T z - doubleRow (crossing β a Y F u T) z / R -
    doubleRow (allowance β a R H Y F u T) z - doubleRow (toll β a r Y F u T J) z) 0

set_option maxHeartbeats 1800000 in
-- Both failures must occur on one ordered pair at one time.
theorem fast_at (β : ℝ) (ha : 0 ≤ a) (hr₀ : 0 ≤ r) (R : ℕ) (hH : 0 < H)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) (ho : ∀ V W, |F V - F W| ≤ H) (z : Ω × Ω)
    {J : Ω → ℝ} (hJ : reference J) (hz : 0 < leftOver β a r R H Y F u T J z) :
    ∃ t ∈ Set.Icc (0:ℝ) a,
      fast β a t r R H Y F u T J z ∨ fast β a t r R H Y F u T J z.swap := by
  unfold leftOver at hz
  have h₀ := sub_pos.mp ((lt_max_iff.mp hz).resolve_right (lt_irrefl _))
  have h := lt_sub_iff_add_lt.mp (lt_sub_iff_add_lt.mp h₀)
  rw [add_comm,add_comm (doubleRow (toll β a r Y F u T J) z)] at h
  obtain ⟨f,hf₁⟩ := toll_time β r ha hy hF u T J z
  obtain ⟨g,hg₁⟩ := toll_time β r ha hy hF u T J z.swap
  obtain ⟨p,hp⟩ := allowance_time β ha R H hy hF u T z
  obtain ⟨r₁,hr⟩ := allowance_time β ha R H hy hF u T z.swap
  obtain ⟨i,hi⟩ := weight_time β ha hy hF u T z
  obtain ⟨j,hj⟩ := weight_time β ha hy hF u T z.swap
  unfold doubleRow at h
  rw [ordering β ha hy hF,hi,hj,← intervalIntegral.integral_add i j,
    ← intervalIntegral.integral_div,hp,hr,← intervalIntegral.integral_add p r₁,
    hf₁,hg₁,← intervalIntegral.integral_add f g,
    ← intervalIntegral.integral_add (p.add r₁) (f.add g),
    ← intervalIntegral.integral_add ((i.add j).div_const _) ((p.add r₁).add (f.add g))] at h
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
  refine intervalIntegral.integral_mono_on ha k
    (((i.add j).div_const _).add ((p.add r₁).add (f.add g))) ?_
  intro t ht
  have m (V : Ω × Ω) : 0 ≤ weightAt β t Y u T V :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have n (V) : 0 ≤ vWall β t F u T V := remaining_nonneg β t hF (fasten T u V)
  have q (V) : onRecord β a F u T V ≤ H :=
    le_of_mul_le_mul_left ((both_profiles β ha hy hF u T hf ho).2.2.2.1 V).2.1
      (Real.exp_pos _)
  by_contra! hl
  have n₁ (v : Ω × Ω) : 0 ≤ rateAt β t r Y F u T J v :=
    mul_nonneg (mul_nonneg hr₀ (add_nonneg (Real.exp_pos _).le (hJ.2.1 _)))
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg ht.1 (n _)))
  have n₂ (v : Ω × Ω) : 0 ≤ weightAt β t Y u T v *
      (ends R H (onRecord β a F u T v.1) (onRecord β t F u T v.1) * vWall β t F u T v.1) :=
    mul_nonneg (m _) (mul_nonneg
      (ends_nonneg R hH ((progress β hF u T v.1 ha).2 t ht) (q _)) (n _))
  have ht₀ := add_nonneg (n₁ z) (n₁ z.swap)
  have hl₀ := add_nonneg (div_nonneg (add_nonneg (mul_nonneg (m z) (n z.1))
    (mul_nonneg (m z.swap) (n z.2))) (Nat.cast_nonneg (α := ℝ) R))
    (add_nonneg (n₂ z) (n₂ z.swap))
  rw [← add_assoc] at hl
  have hi := order_middle R hH (m z) (m z.swap) (n z.1) (n z.2)
    ((progress β hF u T z.1 ha).2 t ht) (q z.1)
    ((progress β hF u T z.2 ha).2 t ht) (q z.2) ((le_add_of_nonneg_right ht₀).trans_lt hl)
  have h₂ : rateAt β t r Y F u T J z + rateAt β t r Y F u T J z.swap <
      tiltOrder β t Y F u T z := (le_add_of_nonneg_left hl₀).trans_lt hl
  refine hh ⟨t,ht,?_⟩
  rcases hi with l|l
  · exact Or.inl (speed β r ht.1 hy hF u T J z l
      ((le_add_of_nonneg_right (n₁ z.swap)).trans_lt h₂))
  have he : tiltOrder β t Y F u T z.swap = tiltOrder β t Y F u T z := by
    unfold tiltOrder
    dsimp
    ring
  exact Or.inr (speed β r ht.1 hy hF u T J z.swap l
    (((le_add_of_nonneg_left (n₁ z)).trans_lt h₂).trans_eq he.symm))

def swift (β q a r : ℝ) (R : ℕ) (H : ℝ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (J : Ω → ℝ) (E : Set (Ω × Ω)) :=
  q^4 / 2 * ((∫ z, min (balance β a Y F u T z) 0 ∂π₂) +
    ∫ z in Eᶜ, leftOver β a r R H Y F u T J z ∂π₂)

set_option maxHeartbeats 800000 in
-- The total payment for both directions uses a forward entropy on each short ball.
theorem price (R : ℕ) (H : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 0 ≤ r)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) {f : Ω → ℝ} (hj : reference f) (hk : 0 ≤ K)
    (ht : ∀ V, (∫ t in (0 : ℝ)..1, t * vWall β t F u T V) ≤ K)
    (ho : ∀ V W, |F V - F W| ≤ H) (E : Set (Ω × Ω)) :
    middle β q a R H Y F u T E - swift β q a r R H Y F u T f E ∈
      Set.Icc (0:ℝ) (2 * q^4 * r * K) := by
  let A := doubleRow (toll β a r Y F u T f)
  let C := balance β a Y F u T
  let B := doubleRow (crossing β a Y F u T)
  let D := doubleRow (allowance β a R H Y F u T)
  let J := fun z ↦ max (C z - B z / R - D z) 0
  let X := fun z ↦ max (C z - B z / R - D z - A z) 0
  obtain ⟨ca,hn,hm⟩ := toll_price β ha hu hr hy hF u T hf hj hk ht
  obtain ⟨cb,cc,_⟩ := paired_mass β ha hy hF u T hf ho
  have h₁ : Continuous A := double_ct ca
  have hd : Continuous D := double_ct (allowance_ct β ha hu R H hy hF u T)
  have h₂ : Continuous (fun z ↦ C z - B z / R - D z) := (cc.sub (cb.div_const _)).sub hd
  have i : Integrable J π₂ := integrable_cont (h₂.max continuous_const)
  have j : Integrable X π₂ := integrable_cont ((h₂.sub h₁).max continuous_const)
  have k : Integrable A π₂ := integrable_cont h₁
  have h (z) : 0 ≤ A z := add_nonneg (hn _) (hn _)
  have p (z) : J z - X z ∈ Set.Icc (0:ℝ) (A z) := by
    unfold J X
    rw [Set.mem_Icc]
    simp only [max_def]
    have h' := h z
    split_ifs <;> constructor <;> linarith
  have lo : 0 ≤ ∫ z in Eᶜ, J z - X z ∂π₂ := integral_nonneg fun z ↦ (p z).1
  have hi := (integral_mono ((i.sub j).integrableOn (s := Eᶜ)) k.integrableOn
    (fun z ↦ (p z).2)).trans ((integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ h) k).trans hm)
  have bound : q^4 / 2 * (4 * r * K) ≤ 2 * q^4 * r * K := le_of_eq (by ring)
  unfold WilsonPairedRecords4D.middle swift leftOver
  rw [Set.mem_Icc,← mul_sub,add_sub_add_left_eq_sub,
    ← integral_sub i.integrableOn j.integrableOn]
  exact ⟨mul_nonneg (by positivity) lo,
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ q^4 / 2)).trans bound⟩


theorem core_speed (hb : 1 ≤ β) (hr : 128 ≤ R) (hd : d ≤ R / 32) (hm : R / 2 < M)
    (hc : (R : ℝ) * Real.exp (-6 * β) ≤ 1) (ha : 0 ≤ a) (hu : a ≤ 1) (hr₀ : 0 ≤ r)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    {u : L → Option G} (hfree : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    {Y : Ω → ℝ} (hy : Continuous Y) {J : Ω → ℝ} (hj : reference J)
    (E : Set (Ω × Ω)) :
    let F := localHead β R c b σ x
    let T := inward R d x
    middle β q a R (scalePrice β R c) Y F u T E -
      swift β q a r R (scalePrice β R c) Y F u T J E ∈ Set.Icc (0:ℝ)
        (2 * q^4 * r * (WilsonLateTilt4D.cost c * β * (R:ℝ)^4)) ∧
    (∀ z, 0 < leftOver β a r R (scalePrice β R c) Y F u T J z →
      ∃ t ∈ Set.Icc (0:ℝ) a,
        fast β a t r R (scalePrice β R c) Y F u T J z ∨
        fast β a t r R (scalePrice β R c) Y F u T J z.swap) := by
  intro F T
  have hf : ∀ l ∈ inward R d x, u l = none := by
    intro l hl
    apply hfree
    have : torusInfDist M x l.1 = 3*R/5-d := (Finset.mem_filter.mp hl).2
    omega
  have ho : ∀ V W, |localHead β R c b σ x V - localHead β R c b σ x W| ≤
      scalePrice β R c := by
    intro V W
    simpa only [localHead,Nat.cast_one,mul_one] using
      torus_range β hr hm c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) V W
  have hH : 0 < scalePrice β R c := by
    have h₁ : 0 < β := zero_lt_one.trans_le hb
    have h₂ : 0 < R := by omega
    unfold scalePrice
    positivity
  have k := WilsonLateTilt4D.cost_pos c
  have hβ := zero_lt_one.trans_le hb
  have hF : Continuous F := source_cont _ _ _ _ _ _
  exact ⟨price R _ ha hu hr₀ hy hF u T hf hj (by positivity)
      (record_entropy hb hr hd hm hc c b σ x hfree) ho E,
    fun z hz ↦ fast_at β ha hr₀ R hH hy hF u T hf ho z hj hz⟩

def speedScale (β q ε : ℝ) (R : ℕ) (c : Bool → ℝ) :=
  ε * β / (WilsonLateTilt4D.cost c * cutoff β q R)

theorem unit_price (hβ : 0 < β) (hq : 0 < q) (hR : 0 < R) (ε : ℝ) (c : Bool → ℝ) :
    2 * q^4 * speedScale β q ε R c * (WilsonLateTilt4D.cost c * β * (R:ℝ)^4) = 2*ε := by
  have hk := WilsonLateTilt4D.cost_pos c
  unfold speedScale cutoff
  field_simp

set_option maxHeartbeats 2400000 in
-- No dependence of the onset on tuple size, exterior, test densities or depths.
/-- The first four passes are unchanged. Only large log-odds speeds
in the middle of the conditional response can remain on the positive
side of the fifth payment. The negative side and the edge debit survive. -/
theorem physical_speed {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
  obtain ⟨D,P,hD,hP,h⟩ := physical_pairs (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε N hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (N * WilsonLateTilt4D.cost c / ε)),
    eventually_ge_atTop (256 : ℕ)] with m hm hz hArc h₃ h₅ hm'
  intro R β M₂ q a₀ s r
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hr₀ : 0 < R := by omega
  have hb' : 1 ≤ β := h₃
  have hp := zero_lt_one.trans_le hb'
  have hq : 0 < q := by unfold q; positivity
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 :=
    small_arc hp.le (hArc _ (by positivity) le_rfl)
  obtain ⟨sp,hsa,ha',hD',rest⟩ := hm
  have ha : 0 < a₀ := sp.trans_le hsa
  have hk := WilsonLateTilt4D.cost_pos c
  have hr : 0 < r := div_pos (mul_pos hε hp) (mul_pos hk ha)
  have hs : N ≤ r * a₀ := by
    change (N:ℝ) ≤ ε * β / (WilsonLateTilt4D.cost c * a₀) * a₀
    rw [← mul_div_right_comm,le_div_iff₀ (mul_pos hk ha)]
    have hw := (div_le_iff₀ hε).mp h₅
    change (N:ℝ) * WilsonLateTilt4D.cost c ≤ β * ε at hw
    linarith only [mul_le_mul_of_nonneg_right hw ha.le]
  refine ⟨hr,hs,sp,hsa,ha',hD',?_⟩
  intro n b σ x sep S T A F J
  have costAt (j : Fin n) {d : ℕ} (hd : d ≤ R/32)
      {u : Link4D (cube4 M₂) → Option G}
      (hu : ∀ l, torusInfDist M₂ (x j) l.1 ≤ 4 * R / 5 → u l = none)
      {Y : (Link4D (cube4 M₂) → G) → ℝ} (hy : Continuous Y)
      {f : (Link4D (cube4 M₂) → G) → ℝ} (hf : reference f) (E) :
      let Z := localHead β R c (b j) (σ j) (x j)
      let B := inward R d (x j)
      |middle β q a₀ R (scalePrice β R c) Y Z u B E -
        swift β q a₀ r R (scalePrice β R c) Y Z u B f E| ≤ 2*ε := by
    intro Z B
    have p := (core_speed (q := q) hb' hR hd hM hcap ha.le ha' hr.le c (b j) (σ j)
      (x j) hu hy hf E).1
    rw [abs_of_nonneg p.1]
    exact p.2.trans_eq (unit_price hp hq hr₀ ε c)
  obtain ⟨h₁,h₂,h₄,h₆,hrest⟩ := rest n b σ x sep
  refine ⟨?_,h₂,h₄,h₆,?_⟩
  · intro d hd' E hE f hf
    refine (abs_sub_le _ _ _).trans ((add_le_add (h₁ d hd' E hE) ?_).trans
      (le_of_eq (show 9*ε*n + 2*ε*n = 11*ε*n by ring)))
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ 2*ε) ?_).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
    intro j _
    rw [sub_sub_sub_cancel_right]
    exact costAt j (hd' j).2 (u := blank) (fun _ _ ↦ rfl)
      (source_cont _ _ _ _ _ _) (hf j) (E j)
  intro u v hu hv E hE Y Z Ls U B C W
  obtain ⟨h₇,h₈⟩ := hrest u v hu hv E hE
  refine ⟨?_,h₈⟩
  intro j d hd₁ hd₂ A' hA f hf I
  obtain ⟨hi,hj⟩ := h₇ j d hd₁ hd₂ A' hA
  refine ⟨hi,?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add hj ?_).trans
    (le_of_eq (show 9*ε + 2*ε = 11*ε by ring)))
  rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact costAt j hd₂ (u := u j) (fun l ↦ (hu j l).mpr)
    (mixed_cont β (source_cont _ _ _ _ _ _) (u j) (v j)) hf A'

end
end Aperanton.WilsonFastRecords4D
