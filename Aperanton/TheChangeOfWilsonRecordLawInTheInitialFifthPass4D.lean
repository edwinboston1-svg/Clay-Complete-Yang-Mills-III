import Aperanton.TheSignedTimeDifferencesOnTheInitialFifthWilsonWall4D
import Aperanton.TheTrueOscillationOfBothSignedElectricHeadsAtEveryWilsonWall4D

/-!
# The endpoint and the change of record law on the initial fifth Wilson interval

The full response and the conditional response on each fixed record are large.
Freezing just the record distribution at tilt zero gives a signed cancellation
up to a uniform endpoint error. The outer distribution of the actual hidden
variance still moves with the tilt. Its signed contribution remains explicit.
-/

namespace Aperanton.WilsonRecordChange4D

open Aperanton.WilsonFifthTime4D
open Aperanton.CornerResponseWilson4D (ordinary_corner coeff held center_redraw)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (coreBoxAt torusInfDist_le_of_mem_coreBoxAt)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (card_coreBox)
open Aperanton.WilsonInnerRecord4D (head_shield)
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonFourShell4D (Fits survival fractions_measurable project_chain terminal_le)
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPriceTransport4D (inward outward)
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.WilsonNextWall4D
open Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_add_right)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary su2_abs_charPlaq_le_two)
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

def onRecord (β a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ t in (0:ℝ)..a, vWall β t Y u T V

def initial (β a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β 0 Y u (onRecord β a Y u T)

def live (β a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in (0:ℝ)..a, debitAt β Y u Y T t

def changeCost (β q a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  q^4 * (initial β a Y u T - live β a Y u T)

theorem onRecord_eq (β a : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) (V : Ω) :
    onRecord β a Y u T V = redraw β a Y T u Y V - redraw β 0 Y T u Y V :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ average β t Y (fasten T u V) Y)
    (fun t _ ↦ mean_deriv β (fasten T u V) hy t)
    ((remaining_cont β hy (fasten T u V)).intervalIntegrable _ _)

theorem freeze (β a : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) :
    initial β a Y u T =
      average β 0 Y u (redraw β a Y T u Y) - average β 0 Y u Y := by
  unfold initial
  rw [show onRecord β a Y u T = _ from funext (onRecord_eq β a hy u T),
    avg_sub β 0 hy u (redraw_cont β a hy hy T u) (redraw_cont β 0 hy hy T u),
    move_through β 0 hy hy]

theorem uniform_score (β q a : ℝ) {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G)
    (T : Finset L) {e : ℝ}
    (h : ∀ V W, q ^ 4 * (redraw β a Y T u Y V - redraw β a Y T u Y W) ≤ e) (V : Ω) :
    |q^4 * wallSignal β a Y u T V| ≤ e := by
  let f := redraw β a Y T u Y
  have hf : Continuous f := redraw_cont β a hy hy T u
  have hh (W : Ω) : |q^4 * (f V - f W)| ≤ e := by
    unfold f
    exact abs_le.mpr ⟨by linarith only [h W V],h V W⟩
  have l : |average β a Y u (fun W ↦ q^4 * (f V - f W))| ≤ e :=
    mean_bound β u (tilt_cont a hy) (fun _ ↦ Real.exp_pos _) hh
  rw [expectation_scale β a hy u (f := fun W ↦ f V - f W) (continuous_const.sub hf),
    avg_sub β a hy u continuous_const hf,
      mean_on_fiber β a hy u (fun _ ↦ f V) _ (fun _ ↦ rfl)] at l
  unfold f at l
  rw [move_through β a hy hy] at l
  rw [center_redraw β a hy]
  exact l

/-- Both experiments below use this conclusion. The lower tests are on the
two positive payments, never on their signed difference. -/
def Tested (β q a : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (e B : ℝ) : Prop :=
  (∀ V, |q^4 * wallSignal β a Y u T V| ≤ e) ∧
  (∀ V, B ≤ q^4 * onRecord β a Y u T V) ∧
  B ≤ q^4 * initial β a Y u T ∧
  B - e ≤ q^4 * ∫ t in (0:ℝ)..a, remaining β t Y u ∧
  q^4 * windowEnergy β 0 a Y u T =
    changeCost β q a Y u T - average β 0 Y u (fun V ↦ q^4 * wallSignal β a Y u T V) ∧
  |q^4 * windowEnergy β 0 a Y u T - changeCost β q a Y u T| ≤ e

set_option maxHeartbeats 900000 in
-- Expand the two different means and the interval integral in the same identity.
theorem test_ledger (β q : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {Y : Ω → ℝ} (hy : Continuous Y) (u : L → Option G) (T : Finset L) {e B : ℝ}
    (h : ∀ V W, q ^ 4 * (redraw β a Y T u Y V - redraw β a Y T u Y W) ≤ e)
    (l : ∀ V, B ≤ q ^ 4 * (redraw β a Y T u Y V - redraw β 0 Y T u Y V)) :
    Tested β q a Y u T e B := by
  have he := uniform_score β q a hy u T h
  have hw : |average β 0 Y u (fun V ↦ q^4 * wallSignal β a Y u T V)| ≤ e :=
    mean_bound β u (tilt_cont 0 hy) (fun _ ↦ Real.exp_pos _) he
  have hb (V : Ω) : B ≤ q^4 * onRecord β a Y u T V := by
    rw [onRecord_eq β a hy]; exact l V
  have ht : Continuous (onRecord β a Y u T) := by
    rw [show onRecord β a Y u T = _ from funext (onRecord_eq β a hy u T)]
    exact (redraw_cont β a hy hy T u).sub (redraw_cont β 0 hy hy T u)
  have m := ordered_mean β 0 hy u (f := fun _ ↦ B) (g := fun V ↦ q^4 * onRecord β a Y u T V)
    continuous_const (continuous_const.mul ht) hb
  rw [mean_on_fiber β 0 hy u (fun _ ↦ B) B (fun _ ↦ rfl),expectation_scale β 0 hy u ht] at m
  change B ≤ q^4 * initial β a Y u T at m
  have id : average β 0 Y u (fun V ↦ q^4 * wallSignal β a Y u T V) =
      q^4 * (initial β a Y u T - rise β 0 a Y u Y) := by
    have cen : wallSignal β a Y u T =
        fun V ↦ redraw β a Y T u Y V - average β a Y u Y := funext (center_redraw β a hy u T)
    rw [expectation_scale β 0 hy u (wallSignal_cont β a hy u T),freeze β a hy,cen,
      avg_sub β 0 hy u (redraw_cont β a hy hy T u) continuous_const,
      mean_on_fiber β 0 hy u (fun _ ↦ average β a Y u Y) _ (fun _ ↦ rfl)]
    unfold rise
    ring
  refine ⟨he,hb,m,?_,?_,?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hy t)
      ((remaining_cont β hy u).intervalIntegrable _ _)]
    unfold rise at id
    linarith only [id,m,(abs_le.mp hw).2]
  · rw [total_account β le_rfl ha ha' hy,id]
    unfold changeCost live
    ring
  · rw [id] at hw
    rw [total_account β le_rfl ha ha' hy]
    unfold changeCost live
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hw).2],by linarith only [(abs_le.mp hw).1]⟩

/-- Apply the normalized Haar tube to the actual shorter free ball.
The radius in the cardinality bound can be reduced without changing
the source coefficient or its core box. -/
theorem shorter_pin {β a : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a) (ha' : a ≤ 1)
    {R : ℕ} (hr : 128 ≤ R) (hM : R / 2 < M) (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u : L → Option G}
    {r : ℕ} (hr₁ : R / 2 + 2 ≤ 4 * r / 5) (hr₂ : r ≤ R)
    (hu : throughRadius x (4 * r / 5) u) (V : Ω) :
    let H := localHead β R c b σ x
    a * (H V - average β a H u H) ≤ WilsonLateTilt4D.cost c * β * (R : ℝ)^4 := by
  intro H
  have hh : Continuous H := source_cont _ _ _ _ _ _
  have eq : H (fill u V) = H V := by
    apply outside_fixed (fun l ↦ 4 * r / 5 < torusInfDist M x l.1)
    · intro l hl
      exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
        (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
    intro l hl
    simp [fill,(hu l).mpr (le_of_not_gt hl)]
  let A := 4608 * |(c b)⁻¹| * (R : ℝ)^4
  have p := tube_pressure hb ha hu hh V (H := A)
    (fun _ hv ↦ (abs_le.mp (source_change β (by omega : 1 ≤ R) hM c b σ x hr'
      (close_fill hu (Real.exp_pos _) hv))).2)
  rw [eq] at p
  have h₂ : ((WilsonLateTilt4D.free x r).card : ℝ) ≤ 10368 * (R : ℝ)^4 := by
    exact_mod_cast (free_card x (by omega : 1 ≤ r)).trans
      (Nat.mul_le_mul_left 10368 (Nat.pow_le_pow_left hr₂ 4))
  have h₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by cases b <;> simp
  have h₄ := mul_le_mul_of_nonneg_right
    (h₃.trans (le_mul_of_one_le_right (by positivity) hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  apply p.trans
  have hb' := zero_le_one.trans hb
  have h₅ := mul_le_of_le_one_left (by unfold A; positivity : 0 ≤ A) ha'
  unfold A at h₅ ⊢
  unfold WilsonLateTilt4D.cost
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₂ hb',
    mul_nonneg hb' (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)]

def innerPins (x : Λ) (R d : ℕ) (u : L → Option G) (V : Ω) :=
  fasten (outer x (3*R/5-d)) u V

theorem pins_exact {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (x : Λ) {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    (V : Ω) :
    let k := 3*R/5-d
    let r := (5*(k-1)+3)/4
    R/2+2 ≤ 4*r/5 ∧ r ≤ R ∧ throughRadius x (4*r/5) (innerPins x R d u V) := by
  intro k r
  have h : 4*r/5 = k-1 := by unfold r; omega
  rw [h]
  refine ⟨by unfold k; omega,by unfold r k; omega,?_⟩
  intro l
  change fasten (outer x k) u V l = none ↔ _
  simp only [fasten,outer,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · simp only [reduceCtorEq,false_iff]; unfold k at *; omega
  · rw [hu l (by unfold k at *; omega)]
    simp only [true_iff]
    unfold k at *
    omega

theorem inner_at (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) (u : L → Option G) (V : Ω) :
    let H := localHead β R c b σ x
    redraw β t H (inward R d x) u H V = average β t H (innerPins x R d u V) H :=
  congrFun (head_shield β t (by omega : R/2+2 ≤ 3*R/5-d) c b σ x u).symm V

/-- One bound on the signed prediction at every record, with no
restriction to a high-probability subset of raw links. -/
theorem core_ceiling {β q a e : ℝ} (hb : 1 ≤ β) (ha : 0 < a) (ha' : a ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32) (hM : R / 2 < M)
    (hr' : (R : ℝ) * Real.exp (-6 * β) ≤ 1) (c : Bool → ℝ)
    (he : 2 * (WilsonLateTilt4D.cost c + 20736) * baseTime β q R ≤ e * a)
    (b σ : Bool) (x : Λ) {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    (V W : Ω) :
    let H := localHead β R c b σ x
    q^4 * (H W - redraw β a H (inward R d x) u H V) ≤ e/2 := by
  intro H
  rw [inner_at β a hr hd c b σ x]
  obtain ⟨h₁,h₂,h₃⟩ := pins_exact hr hd x hu V
  have h := shorter_pin hb ha.le ha' hr hM hr' c b σ x h₁ h₂ h₃ W
  have w := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q^4)
  unfold baseTime at he
  apply le_of_mul_le_mul_right _ ha
  have hβ := zero_le_one.trans hb
  unfold H
  linarith only [w,he,show 0 ≤ β * (q * R)^4 by positivity]

theorem mean_pair (β q a : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (u : L → Option G) (T : Finset L) {e : ℝ}
    (h : ∀ V W, q ^ 4 * (H W - redraw β a H T u H V) ≤ e)
    (V W : Ω) : q^4 * (redraw β a H T u H V - redraw β a H T u H W) ≤ e := by
  let A := fasten T u V
  let z := redraw β a H T u H W
  have j := ordered_mean β a hc A (f := fun U ↦ q^4 * (H U - z)) (g := fun _ ↦ e)
    (continuous_const.mul (hc.sub continuous_const)) continuous_const (h W)
  rw [expectation_scale β a hc A (f := fun U ↦ H U - z) (hc.sub continuous_const),
    avg_sub β a hc A hc continuous_const,
    mean_on_fiber β a hc A (fun _ ↦ z) z (fun _ ↦ rfl),
    mean_on_fiber β a hc A (fun _ ↦ e) e (fun _ ↦ rfl)] at j
  exact j

def Small (β : ℝ) (x : Λ) (R : ℕ) (b : Bool) (h : L → Option G) : Prop :=
  ∀ y ∈ coreBoxAt M R x, |held β h (electricMagnetic b y)| ≤ 2

theorem ordinary {R d r : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32) (hwide : 32 * r ≤ R)
    {β : ℝ} (h : ∀ (h : L → Option G) (y : Λ),
      (∀ l, torusInfDist M y l.1 ≤ r → h l = none) →
        ∀ b, |held β h (electricMagnetic b y)| ≤ 2)
    (x : Λ) (b : Bool) {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    (V : Ω) : Small β x R b (innerPins x R d u V) := by
  intro y hy
  apply h
  intro l hl
  have h₁ := torusInfDist_le_of_mem_coreBoxAt hy
  have h₂ := torusInfDist_triangle x y l.1
  have h₃ : torusInfDist M x l.1 < 3*R/5-d := by omega
  have h₄ : l ∉ outer x (3*R/5-d) :=
    fun h ↦ (not_le.mpr h₃) (Finset.mem_filter.mp h).2
  simp [innerPins,fasten,h₄,hu l (by omega)]

theorem average_sum (β : ℝ) (h : L → Option G) {Y : Ω → ℝ} (hy : Continuous Y)
    {F : Λ → Ω → ℝ} (hf : ∀ y, Continuous (F y)) (s : Finset Λ) :
    average β 0 Y h (fun V ↦ ∑ y ∈ s, F y V) = ∑ y ∈ s, average β 0 Y h (F y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_on_fiber β 0 hy h (fun _ ↦ 0) 0 (fun _ ↦ rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (expectation_add β 0 hy h (hf i) (continuous_finsetSum _ (fun j _ ↦ hf j))).trans
      (congrArg (_ + ·) ih)

def size (R : ℕ) (c : Bool → ℝ) (b σ : Bool) :=
  countPrice R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ)

set_option maxHeartbeats 900000 in
-- Check the four sign and head cases on the periodic witness.
/-- At zero tilt only, use the ordinary free windows at every site.
The zero-tilt distribution is the same on the two sides of the test. -/
theorem start_gap (hm : 2 ∣ M) {β : ℝ} {R : ℕ} (hM : R / 2 < M) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) (h : L → Option G) (hc : Small β x R b h) :
    let H := localHead β R c b σ x
    ∃ V, 7/16 * size R c b σ ≤ H V - average β 0 H h H := by
  intro H
  let A := coeff R c b σ
  let τ : Bool := decide (0 ≤ A)
  let V : Ω := WilsonAlternatingHeads4D.wave hm b τ
  have hy : Continuous H := source_cont _ _ _ _ _ _
  let F := fun y U ↦ A * (electricMagnetic b y V - electricMagnetic b y U)
  have hf (y : Λ) : Continuous (F y) :=
    continuous_const.mul (continuous_const.sub
      (WilsonAngularCurrentsAtOnePinnedTrial4D.head_cont b y))
  have hl (y : Λ) (h' : y ∈ coreBoxAt M R x) :
      14 * |A| ≤ average β 0 H h (F y) := by
    have hz : average β 0 H h (electricMagnetic b y) =
        held β h (electricMagnetic b y) := by
      have h₁ : PinnedHeadTest4D.tilt H 0 = PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 := by
        funext U; simp [PinnedHeadTest4D.tilt]
      rw [held,average,average,h₁]
    unfold F
    rw [expectation_scale β 0 hy h (f := fun U ↦ electricMagnetic b y V - electricMagnetic b y U)
      (continuous_const.sub (WilsonAngularCurrentsAtOnePinnedTrial4D.head_cont b y)),
      avg_sub β 0 hy h continuous_const (WilsonAngularCurrentsAtOnePinnedTrial4D.head_cont b y),
      mean_on_fiber β 0 hy h (fun _ ↦ electricMagnetic b y V) _ (fun _ ↦ rfl),hz]
    obtain ⟨hp,hn⟩ := abs_le.mp (hc y h')
    unfold V τ
    rw [WilsonAlternatingHeads4D.simultaneous hm b]
    by_cases ha : 0 ≤ A
    · simp only [decide_eq_true ha,ite_true,abs_of_nonneg ha]
      linarith only [mul_le_mul_of_nonneg_left hn ha]
    · simp only [decide_eq_false ha,Bool.false_eq_true,ite_false,abs_of_neg (not_le.mp ha)]
      linarith only [mul_le_mul_of_nonpos_left hp (not_le.mp ha).le]
  have hsum : (fun U ↦ H V - H U) =
      fun U ↦ ∑ y ∈ coreBoxAt M R x, F y U := by
    funext U
    simp only [H,localHead,source,Fin.sum_univ_one,← mul_sub,← Finset.sum_sub_distrib]
    simp only [centeredHead,sub_sub_sub_cancel_right,F,A,coeff,Finset.mul_sum]
  refine ⟨V,?_⟩
  have eq : H V - average β 0 H h H = average β 0 H h (fun U ↦ H V - H U) := by
    rw [avg_sub β 0 hy h continuous_const hy,
      mean_on_fiber β 0 hy h (fun _ ↦ H V) _ (fun _ ↦ rfl)]
  rw [eq,hsum,average_sum β h hy hf]
  apply le_trans _ (Finset.sum_le_sum (s := coreBoxAt M R x) hl)
  simp only [Finset.sum_const,nsmul_eq_mul,coreBoxAt,Finset.card_map,card_coreBox hM,
    size,countPrice,Fin.sum_univ_one,A,coeff]
  exact le_of_eq (by ring)

/-- Local hypotheses independent of all origins and signs. -/
structure Window (M R d : ℕ) [NeZero M] (β q a e B : ℝ) (c : Bool → ℝ) : Prop where
  hb : 1 ≤ β
  ha : 0 < a
  hu : a ≤ 1
  he : 0 ≤ e
  hr : 128 ≤ R
  hd : d ≤ R/32
  hm : R/2 < M
  even : 2 ∣ M
  arc : (R:ℝ) * Real.exp (-6 * β) ≤ 1
  scale : 2 * (WilsonLateTilt4D.cost c + 20736) * baseTime β q R ≤ e * a
  big : ∀ b σ, 16 * (B+e) ≤ q^4 * size R c b σ
  start : ∀ (x : Site4D (cube4 M)) (b : Bool) (u : Link4D (cube4 M) → Option G),
    (∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none) →
    ∀ V, Small β x R b (innerPins x R d u V)

variable {R d : ℕ} {β q a e B : ℝ} {c : Bool → ℝ}

theorem core_test (p : Window M R d β q a e B c) (b σ : Bool) (x : Λ)
    {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none) (V W : Ω) :
    let H := localHead β R c b σ x
    let T := inward R d x
    q^4 * (redraw β a H T u H V - redraw β a H T u H W) ≤ e/2 ∧
      B + e/2 ≤ q^4 * (redraw β a H T u H V - redraw β 0 H T u H V) := by
  intro H T
  have top := core_ceiling p.hb p.ha p.hu p.hr p.hd p.hm p.arc c p.scale b σ x hu
  refine ⟨mean_pair β q a (WilsonInnerRecord4D.head_cont β R c b σ x) u T top V W,?_⟩
  obtain ⟨U,h⟩ := start_gap p.even p.hm c b σ x _ (p.start x b u hu V)
  rw [inner_at β 0 p.hr p.hd c b σ x]
  have z := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q^4)
  have m := p.big b σ
  have pos : 0 ≤ q^4 * size R c b σ := by
    rw [size,WilsonAlternatingHeads4D.charge]; positivity
  unfold H T
  linarith only [z,m,pos,top V U]

theorem joint (p : Window M R d β q a e B c)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    Tested β q a (source β R c b σ x) blank (joined x R d) (e*n) (B*n) := by
  let H := fun j ↦ localHead β R c (b j) (σ j) (x j)
  let f := fun t j ↦ redraw β t (H j) (inward R d (x j)) blank (H j)
  have z (t : ℝ) (V : Ω) : redraw β t (source β R c b σ x) (joined x R d)
      blank (source β R c b σ x) V = ∑ j, f t j V :=
    (joint_record β t p.hr p.hd c b σ x sep V).1
  have h (j : Fin n) (V W : Ω) :
      q^4 * (f a j V - f a j W) ≤ e ∧ B ≤ q^4 * (f a j V - f 0 j V) := by
    obtain ⟨l,r⟩ := core_test p (b j) (σ j) (x j) (u := blank) (fun _ _ ↦ rfl) V W
    exact ⟨l.trans (half_le_self p.he),
      (le_add_of_nonneg_right (div_nonneg p.he (by norm_num))).trans r⟩
  refine test_ledger β q p.ha.le p.hu (source_cont _ _ _ _ _ _) blank _ ?_ ?_
  · intro V W
    rw [z,z,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ (h j V W).1).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  intro V
  rw [z,z,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ (h j V V).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem edge_diameter (p : Window M R d β q a e B c)
    (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (t w : ℝ) (V W : Ω) :
    let Z := edge β u v
    let T := outward R d x
    q^4 * (redraw β t Z T u Z V - redraw β w Z T u Z W) ≤ e/2 := by
  intro Z T
  have hz : Continuous Z := edge_cont _ _ _
  let K := 20736 * β * (R:ℝ)^3
  have hb := zero_lt_one.trans_le p.hb
  have h (U : Ω) : Z U - redraw β w Z T u Z W ≤ K := by
    have k := held_center_cost β (fasten T u W) (tilt_cont w hz) (fun _ ↦ Real.exp_pos _) hz
      (WilsonInnerRecord4D.edge_range β p.hr p.hm hu hv) U
    rw [abs_of_pos hb] at k
    exact (abs_le.mp k).2
  have hw := ordered_mean β t hz (fasten T u V) (f := fun U ↦ Z U - redraw β w Z T u Z W)
    (g := fun _ ↦ K) (hz.sub continuous_const) continuous_const h
  rw [avg_sub β t hz _ hz continuous_const,
    mean_on_fiber β t hz _ (fun _ ↦ redraw β w Z T u Z W) _ (fun _ ↦ rfl),
    mean_on_fiber β t hz _ (fun _ ↦ K) K (fun _ ↦ rfl)] at hw
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by have := p.hr; omega)
  have hk : K ≤ (WilsonLateTilt4D.cost c + 20736) * β * (R:ℝ)^4 :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (WilsonLateTilt4D.cost_pos c).le) hb.le)
      (pow_le_pow_right₀ hR (by decide : 3 ≤ 4)) (by positivity)
      (mul_nonneg (add_nonneg (WilsonLateTilt4D.cost_pos c).le (by norm_num)) hb.le)
  refine (mul_le_mul_of_nonneg_left (hw.trans hk) (by positivity : 0 ≤ q^4)).trans ?_
  have s := p.scale
  unfold baseTime at s
  linarith only [s,mul_le_of_le_one_right p.he p.hu]

theorem held_test (p : Window M R d β q a e B c) (b σ : Bool) (x : Λ)
    {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    Tested β q a (origin β R c b σ x u v) u (rim x R d) e B := by
  have top := core_test p b σ x (u := u) (fun l ↦ (hu l).mpr)
  have side := edge_diameter p x hu hv
  have hy : Continuous (origin β R c b σ x u v) :=
    mixed_cont β (source_cont _ _ _ _ _ _) u v
  refine test_ledger β q p.ha.le p.hu hy u _ ?_ ?_
  · intro V W
    rw [rim_mean β a p.hr p.hd c b σ x hu hv V,rim_mean β a p.hr p.hd c b σ x hu hv W]
    have h := (top V W).1
    have k := side a a V W
    unfold inward at h
    unfold outward at k
    linarith only [h,k]
  intro V
  rw [rim_mean β a p.hr p.hd c b σ x hu hv V,rim_mean β 0 p.hr p.hd c b σ x hu hv V]
  have h := (top V V).2
  have k := side 0 a V V
  unfold inward at h
  unfold outward at k
  linarith only [h,k]


/-- Integrate along the full-tilt law first at a fixed raw record. -/
def received (β a : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  ∫ t in (0:ℝ)..a, density β t Y u T V * vWall β t F u T V

def sent (β a : ℝ) (Y F : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  density β 0 Y u T V * onRecord β a F u T V

set_option maxHeartbeats 800000 in
-- Identify the continuously varying conditional variance before swapping integrals.
theorem both_profiles (β : ℝ) {a : ℝ} (ha : 0 ≤ a)
    {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F) (u : L → Option G) (T : Finset L)
    (hf : ∀ l ∈ T, u l = none) {H : ℝ} (ho : ∀ V W, |F V - F W| ≤ H) :
    let p := density β 0 Y u T
    let f := sent β a Y F u T
    let g := received β a Y F u T
    Continuous p ∧ Continuous f ∧ Continuous g ∧
    (∀ V, 0 ≤ f V ∧ f V ≤ p V * H ∧ 0 ≤ g V) ∧
    (∫ V, p V ∂π₀) = 1 ∧ (∫ V, f V ∂π₀) = average β 0 Y u (onRecord β a F u T) ∧
    (∫ V, g V ∂π₀) = ∫ t in (0:ℝ)..a, debitAt β Y u F T t := by
  intro p f g
  have cd {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
      {t : P → ℝ} (ht : Continuous t) {V : P → Ω} (hv : Continuous V) :
      Continuous (fun z ↦ density β (t z) Y u T (V z)) := by
    simp_rw [← wave_sq]
    exact (wave_ct β hy u T ht hv).pow 2
  have cp : Continuous p := cd (continuous_const (y := (0:ℝ))) continuous_id'
  have cr : Continuous (onRecord β a F u T) := by
    rw [show onRecord β a F u T = _ from funext (onRecord_eq β a hF u T)]
    exact (redraw_cont β a hF hF T u).sub (redraw_cont β 0 hF hF T u)
  have hv : Continuous (fun z : Set.Icc (0:ℝ) a × Ω ↦ vWall β z.1 F u T z.2) := by
    have h := (drift_ct (P := Set.Icc (0:ℝ) a × Ω) β hF u T
      (continuous_subtype_val.comp continuous_fst) continuous_snd).add ((remaining_cont β hF u).comp
        (continuous_subtype_val.comp continuous_fst))
    simp only [Pi.add_def,drift,Function.comp_def,sub_add_cancel] at h
    exact h
  obtain ⟨cg,_,he⟩ := swap_time ha
    (fun t V ↦ density β t Y u T V * vWall β t F u T V)
    ((cd (continuous_subtype_val.comp continuous_fst) continuous_snd).mul hv)
  refine ⟨cp,cp.mul cr,cg,?_,density_one β 0 hy u T hf,?_,?_⟩
  · intro V
    have hp : 0 ≤ p V := (Real.exp_pos _).le
    have hh : 0 ≤ onRecord β a F u T V := intervalIntegral.integral_nonneg ha
      (fun t _ ↦ remaining_nonneg β t hF (fasten T u V))
    have hb : onRecord β a F u T V ≤ H := by
      rw [onRecord_eq β a hF]
      have h := held_center_cost β (fasten T u V) (tilt_cont 0 hF)
        (fun _ ↦ Real.exp_pos _) hF ho
      have hu := ordered_mean β a hF (fasten T u V)
        (f := fun W ↦ F W - redraw β 0 F T u F V) (g := fun _ ↦ H)
        (hF.sub continuous_const) continuous_const
        (fun W ↦ le_trans (le_abs_self _) (h W))
      rw [avg_sub β a hF _ hF continuous_const,
        mean_on_fiber β a hF _ (fun _ ↦ redraw β 0 F T u F V) _ (fun _ ↦ rfl),
        mean_on_fiber β a hF _ (fun _ ↦ H) H (fun _ ↦ rfl)] at hu
      exact hu
    exact ⟨mul_nonneg hp hh,mul_le_mul_of_nonneg_left hb hp,intervalIntegral.integral_nonneg ha
      (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (remaining_nonneg β t hF (fasten T u V)))⟩
  · exact (density_test β 0 hy cr u T hf
      (fun V W ↦ by simp only [onRecord,vWall,fastened])).symm
  · refine he.symm.trans ?_
    exact intervalIntegral.integral_congr (fun t _ ↦
      (density_test β t hy (vWall_cont β t hF u T) u T hf
        (fun V W ↦ by simp only [vWall,fastened])).symm)

/-- At every record keep every negative difference. Keep the positive part
only beyond a relative loss of 1/R and off the specified exceptional set.
No claim of rarity under the moving law is needed. -/
def residual (β q a : ℝ) (R : ℕ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (E : Set Ω) :=
  let f := sent β a Y F u T
  let g := received β a Y F u T
  q^4 * ((∫ V, min (f V - g V) 0 ∂π₀) +
    ∫ V in Eᶜ, max (f V - g V - f V / R) 0 ∂π₀)

set_option maxHeartbeats 800000 in
-- Split the positive and negative parts and integrate over complementary sets.
theorem cut_profiles {p f g : Ω → ℝ} (cp : Continuous p) (cf : Continuous f)
    (cg : Continuous g) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ V, 0 ≤ f V ∧ f V ≤ p V * H ∧ 0 ≤ g V) (hp : (∫ V, p V ∂π₀) = 1)
    {R : ℕ} (hR : 1 ≤ R) {E : Set Ω} (hE : MeasurableSet E)
    (hsmall : (∫ V in E, p V ∂π₀) ≤ 1 / R) :
    ((∫ V, f V ∂π₀) - (∫ V, g V ∂π₀)) - ((∫ V, min (f V - g V) 0 ∂π₀) +
      ∫ V in Eᶜ, max (f V - g V - f V / R) 0 ∂π₀) ∈ Set.Icc (0:ℝ) (2 * H / R) := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  let z := fun V ↦ f V - g V
  let u := fun V ↦ min (z V) 0
  let w := fun V ↦ max (z V - f V / R) 0
  let d := fun V ↦ z V - u V - w V
  have cz : Continuous z := cf.sub cg
  have cu : Continuous u := cz.min continuous_const
  have cw : Continuous w := (cz.sub (cf.div_const _)).max continuous_const
  have cd : Continuous d := (cz.sub cu).sub cw
  have hl (V) : 0 ≤ d V ∧ d V ≤ p V * H / R ∧ w V ≤ p V * H := by
    obtain ⟨h₁,h₂,h₃⟩ := h V
    have h₄ := div_le_div_of_nonneg_right h₂ (zero_le_one.trans hr)
    have h₅ := div_nonneg h₁ (zero_le_one.trans hr)
    dsimp only [d,u,w,z]
    simp only [min_def,max_def]
    split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩
  have i : Integrable d π₀ := integrable_cont cd
  have j : Integrable w π₀ := integrable_cont cw
  have k : Integrable (fun V ↦ p V * H) π₀ := integrable_cont (cp.mul continuous_const)
  have hd : (∫ V, d V ∂π₀) ≤ H / R := by
    have y := integral_mono i (k.div_const (R:ℝ)) (fun V ↦ (hl V).2.1)
    simpa only [integral_div,integral_mul_const,hp,one_mul] using y
  have hw : (∫ V in E, w V ∂π₀) ≤ H / R := by
    have y := integral_mono (j.integrableOn (s := E)) (k.integrableOn (s := E))
      (fun V ↦ (hl V).2.2)
    rw [integral_mul_const] at y
    exact y.trans ((mul_le_mul_of_nonneg_right hsmall hH).trans_eq (by ring))
  have hs : (∫ V, d V ∂π₀) = (∫ V, f V ∂π₀) - (∫ V, g V ∂π₀) -
      (∫ V, u V ∂π₀) - (∫ V, w V ∂π₀) := by
    unfold d
    have ii : Integrable (fun V ↦ z V - u V) π₀ := (integrable_cont cz).sub (integrable_cont cu)
    rw [integral_sub ii j,
      integral_sub (integrable_cont cz) (integrable_cont cu)]
    unfold z
    rw [integral_sub (integrable_cont cf) (integrable_cont cg)]
  rw [← integral_add_compl hE j] at hs
  have hd₀ : 0 ≤ ∫ V, d V ∂π₀ := integral_nonneg fun V ↦ (hl V).1
  have hw₀ : 0 ≤ ∫ V in E, w V ∂π₀ := integral_nonneg fun V ↦ le_max_right _ _
  change _ - ((∫ V, u V ∂π₀) + (∫ V in Eᶜ, w V ∂π₀)) ∈ _
  rw [Set.mem_Icc,show 2 * H / (R:ℝ) = H / R + H / R by ring]
  constructor <;> linarith only [hd,hw,hs,hd₀,hw₀]


/-- The outer law is that of Y throughout, even when F is a single core.
The allowance on the exceptional set is measured at time zero only.
All negative terms are kept, including those on the exceptional set. -/
def Filtered (β q a : ℝ) (R : ℕ) (Y F : Ω → ℝ) (u : L → Option G)
    (T : Finset L) (ε : ℝ) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → (∫ V in E, density β 0 Y u T V ∂π₀) ≤ 1 / R →
    |q^4 * windowCurrent β 0 a Y u F T - residual β q a R Y F u T E| ≤ 3 * ε

set_option maxHeartbeats 900000 in
-- Use both normalized expectations and the moving density on the same fiber.
theorem localize {Y F : Ω → ℝ} (hy : Continuous Y) (hF : Continuous F)
    {u : L → Option G} {T A : Finset L} (h : Reads β Y u F T A)
    (hf : ∀ l ∈ T, u l = none) (hR : 1 ≤ R) (ha : 0 ≤ a) (hu : a ≤ 1)
    {H : ℝ} (ho : ∀ V W, |F V - F W| ≤ H)
    (hs : q ^ 4 * H ≤ e * R)
    (ht : ∀ V W, q ^ 4 * (redraw β a F T u F V - redraw β a F T u F W) ≤ e) :
    Filtered β q a R Y F u T e := by
  intro E hE hsmall
  obtain ⟨cp,cf,cg,h',hp,hf',hg⟩ := both_profiles β ha hy hF u T hf ho
  have hH := (abs_nonneg _).trans (ho (fun _ ↦ 1) (fun _ ↦ 1))
  have hl := cut_profiles cp cf cg hH h' hp hR hE hsmall
  rw [hf',hg,Set.mem_Icc] at hl
  have hr : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hz : q^4 * (2 * H / R) ≤ 2 * e := by
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [hs]
  have mean (t : ℝ) : average β t Y u (redraw β t F T u F) = average β t Y u F := by
    rw [← h.1 t,move_through β t hy hF]
  let r := redraw β a F T u F
  have cr : Continuous r := redraw_cont β a hF hF T u
  have hbound (V) : |q^4 * (r V - average β a Y u F)| ≤ e := by
    have b : |average β a Y u (fun W ↦ q^4 * (r V - r W))| ≤ e :=
      mean_bound β u (tilt_cont a hy) (fun _ ↦ Real.exp_pos _) (f := fun W ↦ q^4 * (r V - r W))
        (fun W ↦ abs_le.mpr ⟨by unfold r; linarith only [ht W V],ht V W⟩)
    rw [expectation_scale β a hy u (f := fun W ↦ r V - r W) (continuous_const.sub cr),
      avg_sub β a hy u continuous_const cr,
      mean_on_fiber β a hy u (fun _ ↦ r V) _ (fun _ ↦ rfl)] at b
    have step : average β a Y u r = average β a Y u F := mean a
    rw [step] at b
    exact b
  have hw : |average β 0 Y u (fun V ↦ q^4 * (r V - average β a Y u F))| ≤ e :=
    mean_bound β u (tilt_cont 0 hy) (fun _ ↦ Real.exp_pos _)
      (f := fun V ↦ q^4 * (r V - average β a Y u F)) hbound
  rw [expectation_scale β 0 hy u (f := fun V ↦ r V - average β a Y u F)
    (cr.sub continuous_const),
    avg_sub β 0 hy u cr continuous_const,
    mean_on_fiber β 0 hy u (fun _ ↦ average β a Y u F) _ (fun _ ↦ rfl),abs_le] at hw
  have heq : average β 0 Y u (onRecord β a F u T) =
      average β 0 Y u r - average β 0 Y u F := by
    rw [show onRecord β a F u T = _ from funext (onRecord_eq β a hF u T),
      avg_sub β 0 hy u cr (redraw_cont β 0 hF hF T u),mean 0]
  rw [heq] at hl
  have hq' : 0 ≤ q^4 := by positivity
  rw [(account β le_rfl ha hu hy hF h).1]
  unfold residual rise
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl.1 hq',
    mul_le_mul_of_nonneg_left hl.2 hq',hw.1,hw.2,hz]

theorem core_filter (p : Window M R d β q a e B c)
    (hs : q ^ 4 * scalePrice β R c ≤ e * R) (b σ : Bool) (x : Λ)
    {u : L → Option G}
    (hu : ∀ l, torusInfDist M x l.1 ≤ 4 * R / 5 → u l = none)
    {Y : Ω → ℝ} (hy : Continuous Y) {A : Finset L}
    (h : Reads β Y u (localHead β R c b σ x) (inward R d x) A) :
    Filtered β q a R Y (localHead β R c b σ x) u (inward R d x) e := by
  have hf : ∀ l ∈ inward R d x, u l = none := by
    intro l hl
    apply hu
    have : torusInfDist M x l.1 = 3*R/5-d := (Finset.mem_filter.mp hl).2
    omega
  have ho : ∀ V W, |localHead β R c b σ x V - localHead β R c b σ x W| ≤
      scalePrice β R c := by
    intro V W
    simpa only [localHead,Nat.cast_one,mul_one] using
      torus_range β p.hr p.hm c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) V W
  exact localize hy (source_cont _ _ _ _ _ _) h hf (by have := p.hr; omega) p.ha.le p.hu
    ho hs fun V W ↦ (core_test p b σ x hu V W).1.trans (half_le_self p.he)


/-- A separate set of rare initial records is allowed for each origin.
No union or independence of the simultaneous records is required. -/
theorem assembled {Y : Ω → ℝ} {F : Fin n → Ω → ℝ} {u : L → Option G}
    {T : Fin n → Finset L} {A : Finset L}
    (h : ∀ j, Filtered β q a R Y (F j) u (T j) e)
    (hnet : windowEnergy β 0 a Y u A = ∑ j, windowCurrent β 0 a Y u (F j) (T j))
    (E : Fin n → Set Ω) (hm : ∀ j, MeasurableSet (E j))
    (hs : ∀ j, (∫ V in E j, density β 0 Y u (T j) V ∂π₀) ≤ 1 / R) :
    |q^4 * windowEnergy β 0 a Y u A - ∑ j, residual β q a R Y (F j) u (T j) (E j)| ≤
      3 * e * n := by
  rw [hnet,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j (E j) (hm j) (hs j)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

set_option maxHeartbeats 900000 in
-- Check the signed boundary debit at both endpoints for every held assignment.
theorem held_assembled (p : Window M R d β q a e B c)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (h : Filtered β q a R (origin β R c b σ x u v) (localHead β R c b σ x) u
      (inward R d x) e)
    (E : Set Ω) (hm : MeasurableSet E)
    (hs : (∫ V in E, density β 0 (origin β R c b σ x u v) u (inward R d x) V ∂π₀) ≤ 1 / R) :
    let Y := origin β R c b σ x u v
    let H := localHead β R c b σ x
    let D := ∫ t in (0:ℝ)..a, debitAt β Y u (edge β u v) (outward R d x) t
    0 ≤ D ∧ |q^4 * windowEnergy β 0 a Y u (rim x R d) -
      (residual β q a R Y H u (inward R d x) E - q^4 * D)| ≤ 4 * e := by
  intro Y H D
  have hy : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hv' := account β le_rfl p.ha.le p.hu hy (edge_cont β u v)
    (held_reads β p.hr p.hd c b σ x hu hv).2
  let Z := edge β u v
  have h₀ : windowCurrent β 0 a Y u Z (outward R d x) = rise β 0 a Y u Z - D := hv'.1
  have h₁ : windowCurrent β 0 a Y u Z (outward R d x) ≤ rise β 0 a Y u Z := hv'.2
  have h₂ : |q^4 * rise β 0 a Y u Z| ≤ e := by
    let L₁ := 20736 * β * (R:ℝ)^3
    have hb := zero_lt_one.trans_le p.hb
    have hR : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by have := p.hr; omega)
    have hm' : |rise β 0 a Y u Z| ≤ L₁ := by
      have hh : |average β a Y u (fun V ↦ Z V - average β 0 Y u Z)| ≤ L₁ := by
        apply mean_bound β u (tilt_cont a hy) (fun _ ↦ Real.exp_pos _)
        intro V
        have h := held_center_cost β u (tilt_cont 0 hy) (fun _ ↦ Real.exp_pos _)
          (edge_cont β u v) (WilsonInnerRecord4D.edge_range β p.hr p.hm hu hv) V
        rw [abs_of_pos hb] at h
        exact h
      rw [avg_sub β a hy u (edge_cont β u v) continuous_const,
        mean_on_fiber β a hy u (fun _ ↦ average β 0 Y u Z) _ (fun _ ↦ rfl)] at hh
      exact hh
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ q^4)]
    have hk : L₁ ≤ (WilsonLateTilt4D.cost c + 20736) * β * (R:ℝ)^4 :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (WilsonLateTilt4D.cost_pos c).le) hb.le)
        (pow_le_pow_right₀ hR (by decide : 3 ≤ 4)) (by positivity)
        (mul_nonneg (add_nonneg (WilsonLateTilt4D.cost_pos c).le (by norm_num)) hb.le)
    have q₁ := mul_le_mul_of_nonneg_left (hm'.trans hk) (by positivity : 0 ≤ q^4)
    have sc := p.scale
    unfold baseTime at sc
    linarith only [sc,q₁,mul_le_of_le_one_right p.he p.hu,p.he]
  have h₃ := abs_le.mp (h E hm hs)
  refine ⟨by linarith only [h₀,h₁],?_⟩
  rw [held_net β le_rfl p.ha.le p.hu p.hr p.hd c b σ x hu hv]
  have h₄ := congrArg (fun r ↦ q^4 * r) h₀
  unfold Y H Z D at *
  apply abs_le.mpr
  constructor <;> linarith only [h₃.1,h₃.2,h₄,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-- Keep the first four complete and charge the initial fifth only
through the signed difference between the two record averages. -/
def shiftedPrice (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) :=
  wallPrice β q Y u 4 T + changeCost β q (cutoff β q R) Y u (T 4)

theorem shifted_error (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (h : Tested β q (cutoff β q R) Y u (T 4) e B) :
    |outstanding β q R Y u T - shiftedPrice β q R Y u T| ≤ e := by
  rw [outstanding,shiftedPrice,add_sub_add_left_eq_sub]
  exact h.2.2.2.2.2

set_option maxHeartbeats 2800000 in
-- Specialize both clocks at once, with the pass orders and all admissible records.
/-- Uniform in the original placement, record order and exteriors.
The starting and terminal costs can be compared before the time integrals
on the nonconstant record distribution are estimated. The latter estimate
remains open. Take H = 0 for the upper comparison without any additional
schedule or nonvanishing hypothesis. Positive H tests the full integrals. -/
theorem physical_change {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε H : ℝ), 0 < ε →
    (0 < H → (∀ b, c b ≠ 0) ∧ ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop, db m ≤ A₀) →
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
    (∀ d ≤ R/32, ∀ a : ℝ, s ≤ a → a ≤ 1 →
      Tested β q a S blank (joined x R d) (ε/4*n) ((H-ε/4)*n) ∧
      ∀ j, Filtered β q a R S (localHead β R c (b j) (σ j) (x j)) blank
        (inward R d (x j)) (ε/4)) ∧
    (∀ E : Fin n → Set (Link4D (cube4 M₂) → G), (∀ j, MeasurableSet (E j)) →
      (∀ j, (∫ V in E j, density β 0 S blank (inward R (4*D) (x j)) V
        ∂(linkHaar4D G (cube4 M₂))) ≤ 1 / R) →
      |F - (wallPrice β q S blank 4 T +
        ∑ j, residual β q a₀ R S (localHead β R c (b j) (σ j) (x j)) blank
          (inward R (4*D) (x j)) (E j))| ≤ ε*n) ∧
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
    (∀ j, ∀ d ≤ R/32, ∀ a : ℝ, s ≤ a → a ≤ 1 →
      Tested β q a (Z j) (u j) (rim (x j) R d) (ε/4) (H-ε/4) ∧
      Filtered β q a R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
        (inward R d (x j)) (ε/4)) ∧
    (∀ j, ∀ E : Set (Link4D (cube4 M₂) → G), MeasurableSet E →
      (∫ V in E, density β 0 (Z j) (u j) (inward R (4*D) (x j)) V
        ∂(linkHaar4D G (cube4 M₂))) ≤ 1 / R →
      let I := ∫ t in (0:ℝ)..a₀, debitAt β (Z j) (u j) (edge β (u j) (v j))
        (outward R (4*D) (x j)) t
      0 ≤ I ∧ |outstanding β q R (Z j) (u j) (Ls j) -
        (wallPrice β q (Z j) (u j) 4 (Ls j) +
        (residual β q a₀ R (Z j) (localHead β R c (b j) (σ j) (x j)) (u j)
          (inward R (4*D) (x j)) E - q^4 * I))| ≤ ε) ∧
    |U-W| ≤ ε/4*n ∧ W ≤ 2*B + ε*n ∧ B ≤ W + ε*n ∧
    W ≤ 3 / 2 * C + ε*n ∧ C ≤ 3 / 2 * W + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_currents (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε H hε hH
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨r,β₀,_,hfront⟩ := ordinary_corner
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  have hbig : ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
      let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
      ∀ b σ, 16 * ((H-e)+e) ≤ q^4 * size R c b σ := by
    by_cases hpos : 0 < H
    · obtain ⟨hc,A₀,ha⟩ := hH hpos
      filter_upwards [WilsonAlternatingHeads4D.fifth (M₁ := M₁) hℓ hδ hb hd ha hP
        (show 0 < 16 * H by positivity) c] with m h'
      intro R β q b σ
      rw [sub_add_cancel]
      exact (h' b σ (hc b)).le
    refine Eventually.of_forall ?_
    intro m R β q b σ
    rw [sub_add_cancel,size,WilsonAlternatingHeads4D.charge]
    exact le_trans (by linarith : 16 * H ≤ 0) (by positivity)
  filter_upwards [h c e he, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hbig,
    hβ.eventually (eventually_ge_atTop 1),hβ.eventually (eventually_ge_atTop β₀),
    hβ.eventually (eventually_ge_atTop (2 * (WilsonLateTilt4D.cost c + 20736) / e)),
    eventually_ge_atTop (256 + 64 * r : ℕ)] with m hm hz h_arc hg h₃ h₄ h₅ hm'
  intro R β M₂ q a₀ s
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have hM : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hb' : 1 ≤ β := h₃
  have hq : 0 < q := by
    have h' : 0 < R := by omega
    unfold q; positivity
  have hp : 2 * (WilsonLateTilt4D.cost c + 20736) ≤ e * β := by
    rw [mul_comm e β]
    exact (div_le_iff₀ he).mp h₅
  obtain ⟨_,ha',_,hD',rest⟩ := hm
  have hD₁ : 4 * D ≤ R / 32 := hD'.le
  obtain ⟨bp,hl,hsa,hk⟩ := earlier hb' hR hq he c hp
  have sp : 0 < s := bp.trans_le hl
  have hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1 :=
    small_arc (zero_le_one.trans hb') (h_arc _ (by positivity) le_rfl)
  have hs : q^4 * scalePrice β R c ≤ e * R := by
    have f := mul_le_mul_of_nonneg_right (forward_scale hb' hR ha' c hp)
      (Nat.cast_nonneg (α := ℝ) R)
    have g := mul_le_mul_of_nonneg_left (scale_le hb' (by omega : 1 ≤ R) c)
      (pow_nonneg hq.le 4)
    linarith only [f,g]
  have hw (d : ℕ) (hd' : d ≤ R/32) (a : ℝ) (h₁ : s ≤ a) (h₂ : a ≤ 1) :
      Window M₂ R d β q a e (H-e) c := by
    refine ⟨hb',sp.trans_le h₁,h₂,he.le,hR,hd',hM,
      dvd_mul_right _ _,hcap,?_,?_,?_⟩
    · exact hk.trans (mul_le_mul_of_nonneg_left h₁ he.le)
    · intro b σ
      exact hg b σ
    intro x b u hu V
    exact ordinary hR hd' (show 32*r ≤ R by omega) (hfront M₂ (by omega) β h₄) x b hu V
  refine ⟨sp,hsa,ha',hD',?_⟩
  intro n b σ x sep S T A F J
  have sep' : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hz.2.2.2 _ _ (sep i j h')
  have ht : |F-J| ≤ e*n := shifted_error β q R S blank T
    (joint (hw _ hD₁ a₀ hsa ha') b σ x sep')
  have hεn := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨_,_,fl,fr,hrest⟩ := rest n b σ x sep
  change F ≤ 2 * A at fl
  change A ≤ F + e*n at fr
  refine ⟨?_,?_,ht,?_,?_,?_⟩
  · intro d hd' a h₁ h₂
    have h := joint (hw d hd' a h₁ h₂) b σ x sep'
    refine ⟨h,?_⟩
    intro j
    exact core_filter (hw d hd' a h₁ h₂) hs (b j) (σ j) (x j) (u := blank)
      (fun _ _ ↦ rfl) (show Continuous S from source_cont _ _ _ _ _ _)
      (torus_reads β hR hd' c b σ x sep' j)
  · intro E hm hs'
    let L₁ := fun j ↦ localHead β R c (b j) (σ j) (x j)
    let L₂ := fun j ↦ inward R (4*D) (x j)
    have he' (j) : Filtered β q a₀ R S (L₁ j) blank (L₂ j) e :=
      core_filter (hw _ hD₁ a₀ hsa ha') hs (b j) (σ j) (x j) (u := blank)
        (fun _ _ ↦ rfl) (show Continuous S from source_cont _ _ _ _ _ _)
        (torus_reads β hR hD₁ c b σ x sep' j)
    have hnet := joint_net β le_rfl (sp.le.trans hsa) ha' hR hD₁ c b σ x sep'
    have l := assembled he' hnet E hm hs'
    unfold F outstanding
    rw [add_sub_add_left_eq_sub]
    exact l.trans (mul_le_mul_of_nonneg_right (by unfold e; linarith only [hε] : 3*e ≤ ε)
      (Nat.cast_nonneg _))
  · unfold e at ht; linarith only [fl,(abs_le.mp ht).1,hεn]
  · unfold e at ht fr; linarith only [fr,(abs_le.mp ht).2,hεn]
  intro u v hu hv E hE Y Z Ls U B C W
  have hx (j : Fin n) (d : ℕ) (hd' : d ≤ R/32) (a : ℝ) (h₁ : s ≤ a) (h₂ : a ≤ 1) :
      Tested β q a (Z j) (u j) (rim (x j) R d) e (H-e) :=
    held_test (hw d hd' a h₁ h₂) (b j) (σ j) (x j) (hu j) (hv j)
  have ht' : |U-W| ≤ e*n := by
    unfold U W
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hr (j : Fin n) := shifted_error β q R (Z j) (u j) (Ls j)
      (show Tested β q a₀ (Z j) (u j) (Ls j 4) e (H-e) from by
        simpa only [Ls,nearPair,rim,one_mul] using hx j _ hD₁ a₀ hsa ha')
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hr j).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
  obtain ⟨_,_,ul,ur,cl,cr⟩ := hrest u v hu hv E hE
  change U ≤ 2*B at ul
  change B ≤ U + e*n at ur
  change U ≤ 3 / 2 * C + e*n at cl
  change C ≤ 3 / 2 * U + e*n at cr
  refine ⟨?_,?_,ht',?_,?_,?_,?_⟩
  · intro j d hd' a h₁ h₂
    have h := hx j d hd' a h₁ h₂
    have hc' : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    exact ⟨h,core_filter (hw d hd' a h₁ h₂) hs (b j) (σ j) (x j)
      (fun l ↦ (hu j l).mpr) hc' (held_reads β hR hd' c (b j) (σ j) (x j) (hu j) (hv j)).1⟩
  · intro j E hm hs' I
    have hc' : Continuous (Z j) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
    have p := hw _ hD₁ a₀ hsa ha'
    have hf := core_filter p hs (b j) (σ j) (x j) (fun l ↦ (hu j l).mpr)
      hc' (held_reads β hR hD₁ c (b j) (σ j) (x j) (hu j) (hv j)).1
    obtain ⟨hi,hj⟩ := held_assembled p (b j) (σ j) (x j) (hu j) (hv j) hf E hm hs'
    refine ⟨hi,?_⟩
    rw [outstanding,add_sub_add_left_eq_sub,
      show Ls j 4 = rim (x j) R (4*D) by ext; simp [Ls,nearPair,rim]]
    exact hj.trans (by unfold e; linarith : 4*e ≤ ε)
  all_goals unfold e at ht' ur cl cr
  · linarith only [ul,(abs_le.mp ht').1,hεn]
  · linarith only [ur,(abs_le.mp ht').2,hεn]
  · linarith only [cl,(abs_le.mp ht').1,hεn]
  · linarith only [cr,(abs_le.mp ht').2,hεn]

end
end Aperanton.WilsonRecordChange4D
