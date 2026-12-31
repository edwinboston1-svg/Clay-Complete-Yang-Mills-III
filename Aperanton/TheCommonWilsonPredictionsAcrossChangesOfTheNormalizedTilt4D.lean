import Aperanton.AnAbsoluteBudgetForWilsonExcursionsOnOneCommonFifthPassBlock4D

/-!
# The normalized cost of large predictions that last across tilt times

At tilt t, test the likelihood ratio for a second tilt against all earlier
wall records. The square root of its maximum costs at most two, including
the initial wall. Use both directions to charge common predictions.
A remaining positive integrand forces a fall of the directed score and
a deficit in the conditional variance on every wall of its block.
The cost of these simultaneous deficits is open.
-/

namespace Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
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

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

local notation "π₀" => linkHaar4D G (cube4 M)

def rootRatio (β t s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :=
  wave β s Y u T V / wave β t Y u T V

theorem rootRatio_sq (β t s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) (V : Ω) :
    rootRatio β t s Y u T V ^ 2 = density β s Y u T V / density β t Y u T V := by
  rw [rootRatio, div_pow, wave_sq, wave_sq]

theorem rootRatio_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : Finset L)
    {t s : P → ℝ} (ht : Continuous t) (hs : Continuous s) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun p ↦ rootRatio β (t p) (s p) Y u T (Z p)) :=
  (wave_ct β hc u T hs hz).div (wave_ct β hc u T ht hz) (fun _ ↦ (Real.exp_pos _).ne')

theorem log_change_eq (β t s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {Z : Ω → ℝ} (hz : Continuous Z) {u : L → Option G} {T A : Finset L} {V W : Ω}
    (h : ∀ r, wallSignal β r Y u T V = wallSignal β r Z u A W) :
    logRow β s Y u T V - logRow β t Y u T V =
    logRow β s Z u A W - logRow β t Z u A W := by
  have ct : Continuous (fun r ↦ wallSignal β r Y u T V) :=
    continuous_iff_continuousAt.mpr fun r ↦ (score_change β r hc u T V).continuousAt
  have hi := ct.intervalIntegrable (μ := volume) t s
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_ : r ∈ Set.uIcc t s) ↦ log_score β r hc u T V) hi]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ (log_score β r hz u A W).congr_deriv (h r).symm) hi

theorem rootRatio_eq (β t s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {Z : Ω → ℝ} (hz : Continuous Z) {u : L → Option G} {T A : Finset L} {V W : Ω}
    (h : ∀ r, wallSignal β r Y u T V = wallSignal β r Z u A W) :
    rootRatio β t s Y u T V = rootRatio β t s Z u A W := by
  simp only [rootRatio, wave, ← Real.exp_sub, ← sub_div, log_change_eq β t s hc hz h]

/-- Even if the enlarged history contains pins, the test uses the original
global partition on that fiber. -/
theorem change_test (β t s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (A : Finset L) {f : Ω → ℝ} (hf : Continuous f)
    (fixed : ∀ V W, f (fill (fasten A u V) W) = f V) :
    average β t Y u (fun V ↦ rootRatio β t s Y u A V ^ 2 * f V) = average β s Y u f := by
  let P := fun r h ↦ parent β h (PinnedHeadTest4D.tilt Y r)
  have pos (r h) : 0 < P r h := denominator_pos β r hc h
  let g := fun V ↦ PinnedHeadTest4D.tilt Y (s-t) V * f V
  have cg : Continuous g := (tilt_cont _ hc).mul hf
  have hp (V) : PinnedHeadTest4D.tilt Y t V * g V = PinnedHeadTest4D.tilt Y s V * f V := by
    simp only [g, PinnedHeadTest4D.tilt, ← mul_assoc, ← Real.exp_add,
      show t * Y V + (s-t) * Y V = s * Y V by ring]
  have e (V : Ω) : redraw β t Y A u g V = P s (fasten A u V) * f V / P t (fasten A u V) := by
    rw [redraw, average, meanAt, parent_form_step]
    apply congrArg (· / P t (fasten A u V))
    unfold P parent
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun W ↦ ?_)
    change _ * (PinnedHeadTest4D.tilt Y t (fill (fasten A u V) W) * g _) = _
    rw [hp, fixed, ← mul_assoc]
    rfl
  have w (V : Ω) : rootRatio β t s Y u A V ^ 2 * f V =
      (P t u / P s u) * redraw β t Y A u g V := by
    rw [rootRatio_sq,e]
    simp only [density, logRow, Real.exp_sub, Real.exp_log (denominator_pos β _ hc _)]
    change P s (fasten A u V) / P s u / (P t (fasten A u V) / P t u) * f V = _
    field_simp [(pos s u).ne', (pos t u).ne', (pos t (fasten A u V)).ne']
  simp_rw [w]
  rw [expectation_scale β t hc u (redraw_cont β t hc cg A u),
    WilsonRingLoss4D.move_through β t hc cg u A]
  unfold average meanAt
  simp_rw [hp]
  unfold P
  field_simp [(denominator_pos β t hc u).ne', (denominator_pos β s hc u).ne']

def recordMax (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => max (recordMax X i) (X i)

theorem recordMax_one (X : ℕ → ℝ) (i : ℕ) : 1 ≤ recordMax X i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_max_of_le_left ih

theorem recordMax_ge (X : ℕ → ℝ) {i j : ℕ} (h : j < i) : X j ≤ recordMax X i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | he
    · exact le_max_right _ _
    exact le_max_of_le_left (ih he)

theorem recordMax_congr {X Z : ℕ → ℝ} {i : ℕ} (h : ∀ j < i, X j = Z j) :
    recordMax X i = recordMax Z i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [recordMax,recordMax,ih (fun j hj ↦ h j (by omega)), h i (by omega)]

theorem recordMax_ct {P : Type} [TopologicalSpace P] {X : ℕ → P → ℝ}
    (hx : ∀ i, Continuous (X i)) (k : ℕ) :
    Continuous fun V ↦ recordMax (fun i ↦ X i V) k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.max (hx _)

theorem max_step {a : ℝ} (ha : 0 < a) (b : ℝ) :
    max a b + b^2 * (max a b)⁻¹ ≤ a + b^2 * a⁻¹ := by
  rcases le_total b a with h|h
  · rw [max_eq_left h]
  have hb := ha.trans_le h
  rw [max_eq_right h]
  field_simp
  linarith only [sq_nonneg (a-b)]

def likelihoodMax (β t s : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (e : ℕ) (V : Ω) := recordMax (fun i ↦ rootRatio β t s Y u (T i) V) (e+1)

/-- A single budget under tilt t for a depth selected after seeing the field.
The reciprocal term is tested under tilt s, including its own normalizer. -/
theorem maximum (β t s : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e : ℕ} (h : History β Y u T e) :
    let m := likelihoodMax β t s Y u T e
    average β t Y u m + average β s Y u (fun V ↦ (m V)⁻¹) ≤ 2 ∧
    average β t Y u m ≤ 2 := by
  let X := fun i ↦ rootRatio β t s Y u (T i)
  let Z := fun i V ↦ recordMax (fun j ↦ X j V) i
  have hx (i) : Continuous (X i) :=
    rootRatio_ct β hc u _ continuous_const continuous_const continuous_id'
  have hz (i) : Continuous (Z i) := recordMax_ct hx i
  have h₁ (i V) : 0 < Z i V := zero_lt_one.trans_le (recordMax_one _ _)
  have hi (i) : Continuous (fun V ↦ (Z i V)⁻¹) := (hz i).inv₀ (fun V ↦ (h₁ i V).ne')
  have ht (i : ℕ) (hi' : i ≤ e) (j : ℕ) (hj : j ≤ i+1) :
      average β t Y u (fun V ↦ X i V ^ 2 * (Z j V)⁻¹) =
        average β s Y u (fun V ↦ (Z j V)⁻¹) := by
    obtain ⟨A,hA,he⟩ := h i hi'
    have eq : X i = rootRatio β t s Y u A := funext fun V ↦
      rootRatio_eq β t s hc hc (fun r ↦ congrFun (he r) V)
    rw [eq]
    refine change_test β t s hc u A (hi j) ?_
    intro V W
    apply congrArg Inv.inv
    apply recordMax_congr
    intro k hk
    exact rootRatio_eq β t s hc hc (fun r ↦ signal_fixed β r Y u (hA k (by omega)) u V W)
  have hb (j : ℕ) (hj : j ≤ e+1) :
      average β t Y u (Z j) + average β s Y u (fun V ↦ (Z j V)⁻¹) ≤ 2 := by
    induction j with
    | zero =>
      change average β t Y u (fun _ ↦ 1) + average β s Y u (fun _ ↦ (1:ℝ)⁻¹) ≤ 2
      rw [inv_one, mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl),
        mean_on_fiber β s hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
      norm_num
    | succ i ih =>
      have c (j) : Continuous (fun V ↦ X i V ^ 2 * (Z j V)⁻¹) := ((hx i).pow 2).mul (hi j)
      have he := ordered_mean β t hc u ((hz (i+1)).add (c (i+1))) ((hz i).add (c i))
        (fun V ↦ max_step (h₁ i V) (X i V))
      erw [expectation_add β t hc u (hz (i+1)) (c (i+1)), expectation_add β t hc u (hz i) (c i),
        ht i (by omega) (i+1) le_rfl, ht i (by omega) i (by omega)] at he
      exact he.trans (ih (by omega))
  intro m
  have hn := ordered_mean β s hc u (f := fun _ ↦ 0) continuous_const (hi (e+1))
    (fun V ↦ (inv_pos.mpr (h₁ (e+1) V)).le)
  rw [mean_on_fiber β s hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at hn
  exact ⟨hb _ le_rfl, (le_add_of_nonneg_right hn).trans (hb _ le_rfl)⟩

def lag (w p : ℝ) := Real.sqrt (w*p)

def allowance (β t w p : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (e : ℕ) (V : Ω) :=
  48 / w * (likelihoodMax β t (t + lag w p) Y u T e V +
            likelihoodMax β t (t - lag w p) Y u T e V)

theorem allowance_ct {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β w p : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    (e : ℕ) {t : P → ℝ} (ht : Continuous t) {Z : P → Ω} (hz : Continuous Z) :
    Continuous (fun z ↦ allowance β (t z) w p Y u T e (Z z)) := by
  have h {s : P → ℝ} (hs : Continuous s) :
      Continuous (fun z ↦ likelihoodMax β (t z) (s z) Y u T e (Z z)) :=
    recordMax_ct (X := fun i z ↦ rootRatio β (t z) (s z) Y u (T i) (Z z))
      (fun i ↦ rootRatio_ct β hc u _ ht hs hz) _
  exact continuous_const.mul ((h (ht.add continuous_const)).add (h (ht.sub continuous_const)))

theorem allowance_bounds (β t p : ℝ) {w : ℝ} (hw : 0 < w)
    {Y : Ω → ℝ} (hc : Continuous Y) {u : L → Option G}
    {T : ℕ → Finset L} {e : ℕ} (h : History β Y u T e) :
    (∀ V, 0 ≤ allowance β t w p Y u T e V) ∧
    average β t Y u (allowance β t w p Y u T e) ≤ 192 / w := by
  have hn (s V) : 0 ≤ likelihoodMax β t s Y u T e V := zero_le_one.trans (recordMax_one _ _)
  have ct (s) : Continuous (likelihoodMax β t s Y u T e) :=
    recordMax_ct (X := fun i V ↦ rootRatio β t s Y u (T i) V)
      (fun i ↦ rootRatio_ct β hc u _ continuous_const continuous_const continuous_id') _
  constructor
  · intro V
    exact mul_nonneg (by positivity : 0 ≤ 48 / w) (add_nonneg (hn _ V) (hn _ V))
  unfold allowance
  erw [expectation_scale β t hc u ((ct (t+lag w p)).add (ct (t-lag w p))),
    expectation_add β t hc u (ct (t+lag w p)) (ct (t-lag w p))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (maximum β t _ hc h).2 (maximum β t _ hc h).2)
    (by positivity : 0 ≤ 48 / w)).trans_eq ?_
  ring

def unpaid (β t w p L₀ : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (e a k : ℕ) (V : Ω) :=
  max 0 (tall w p L₀ (pathAt β t Y u T a V) k - allowance β t w p Y u T e V)

/-- A derivative must recede within the chosen lag if its initial value is
large compared with the growth of the square root of the likelihood. -/
theorem retreat {F D B : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt F (D x) x) (hd : ∀ x, HasDerivAt D (B x) x)
    {h : ℝ} (hh : 0 < h) (hp : 0 < D 0)
    (hg : 32 * Real.exp ((F h - F 0) / 2) < h ^ 2 * D 0 ^ 2) :
    ∃ r ∈ Set.Ioo 0 h, 2 * D r < D 0 ∧
      ∃ z ∈ Set.Ioo 0 r, D 0 < 2 * h * (-B z) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun r ↦ (hf r).continuousAt
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun r ↦ (hd r).continuousAt
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F D hh cf.continuousOn (fun r _ ↦ hf r)
  rw [sub_zero] at he
  have hl : 2 * D r < D 0 := by
    by_contra! hn
    have ha : h * D 0 / 4 ≤ (F h - F 0) / 2 := by
      linarith only [(eq_div_iff hh.ne').mp he, mul_le_mul_of_nonneg_left hn hh.le]
    have hb := (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ h * D 0 / 4) 2).trans
      (Real.exp_le_exp.mpr ha)
    norm_num [Nat.factorial] at hb
    linarith only [hg,hb]
  obtain ⟨z,hz,he'⟩ := exists_hasDerivAt_eq_slope D B hr.1 cd.continuousOn (fun z _ ↦ hd z)
  rw [sub_zero] at he'
  have eq := (eq_div_iff hr.1.ne').mp he'
  have hb : B z < 0 := lt_of_not_ge fun h ↦ by
    linarith only [eq,hl,hp,mul_nonneg h hr.1.le]
  exact ⟨r,hr,hl,z,hz,by linarith only [eq,hl,mul_lt_mul_of_neg_left hr.2 hb]⟩

set_option maxHeartbeats 750000 in
-- The score and both derivatives use the same fastened record.
/-- Every index of a surviving run has an actual drop at a nearby tilt.
The orientation is common across indices. The witness times may differ.
Only the auxiliary comparison tilts may leave the integration interval. -/
theorem unpaid_support (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {e a k : ℕ} (hk : a + k ≤ e)
    {w p L₀ : ℝ} (hw : 0 < w) (hp : 0 < p) (hl : 0 ≤ L₀)
    {V : Ω} (hu : 0 < unpaid β t w p L₀ Y u T e a k V) :
    let F := pathAt β t Y u T a V
    let h := lag w p
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
    ∀ i ≤ k, 2 * |F i - F 0| < |F 0| ∧ 0 < d * F i ∧ 3 * L₀ < 4 * w * p * F i ^ 2 ∧
      ∃ r ∈ Set.Ioo 0 h, 2 * (d * wallSignal β (t+d*r) Y u (T (a+i)) V) < d * F i ∧
      ∃ z ∈ Set.Ioo 0 r, d * F i < 2 * h *
        (remaining β (t+d*z) Y u - remaining β (t+d*z) Y (fasten (T (a+i)) u V)) := by
  intro F h
  let A := allowance β t w p Y u T e V
  let Z := fun s ↦ likelihoodMax β t s Y u T e V
  have hz (s) : 0 ≤ Z s := zero_le_one.trans (recordMax_one _ _)
  have hz' : 0 ≤ A := mul_nonneg (by positivity : 0 ≤ 48 / w) (add_nonneg (hz _) (hz _))
  have h₁ : A < tall w p L₀ F k := sub_pos.mp ((lt_max_iff.mp hu).resolve_left (lt_irrefl _))
  have ht := tall_support hw hp.le hl (hz'.trans_lt h₁)
  have h₂ : A < p * common F k := by
    have hh := (lt_max_iff.mp h₁).resolve_left (not_lt.mpr hz')
    exact hh.trans_le (sub_le_self _ (div_nonneg hl hw.le))
  obtain ⟨d,hd,hs⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ i ≤ k, 0 < d * F i := by
    rcases le_total 0 (F 0) with hv|hv
    · refine ⟨1,Or.inl rfl,fun i hi ↦ ?_⟩
      rw [one_mul]
      exact lt_of_not_ge fun hn ↦ (not_le.mpr (ht i hi).2.1) (mul_nonpos_of_nonpos_of_nonneg hn hv)
    refine ⟨-1,Or.inr rfl,fun i hi ↦ ?_⟩
    rw [neg_one_mul,neg_pos]
    exact lt_of_not_ge fun hn ↦ (not_le.mpr (ht i hi).2.1) (mul_nonpos_of_nonneg_of_nonpos hn hv)
  refine ⟨d,hd,fun i hi ↦ ⟨(ht i hi).1,hs i hi,(ht i hi).2.2,?_⟩⟩
  let B := T (a+i)
  let Lg := fun x ↦ logRow β (t+d*x) Y u B V
  let D := fun x ↦ d * wallSignal β (t+d*x) Y u B V
  let C := fun x ↦ remaining β (t+d*x) Y (fasten B u V) - remaining β (t+d*x) Y u
  have dd : d^2 = 1 := by rcases hd with rfl|rfl <;> norm_num
  have ct (x : ℝ) : HasDerivAt (fun r ↦ t+d*r) d x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul d).const_add t)
  have hg (x) : HasDerivAt Lg (D x) x := by
    apply ((log_score β (t+d*x) hc u B V).comp x (ct x)).congr_deriv
    unfold D
    ring
  have hd' (x) : HasDerivAt D (C x) x := by
    apply (((score_change β (t+d*x) hc u B V).comp x (ct x)).const_mul d).congr_deriv
    change d * (C x * d) = C x
    linear_combination C x * dd
  have h₃ : 3 * common F k ≤ 4 * F i ^ 2 := by
    have hh := (lt_max_iff.mp (show 0 < common F k from
      pos_of_mul_pos_right (hz'.trans_lt h₂) hp.le)).resolve_left (lt_irrefl _)
    rw [common,max_eq_right hh.le]
    linarith only [excursion_ge F hi, sq_nonneg (3 * F 0 - 4 * F i)]
  have he : Real.exp ((Lg h - Lg 0) / 2) ≤ Z (t+h) + Z (t-h) := by
    have h₄ : rootRatio β t (t+d*h) Y u B V ≤ Z (t+d*h) :=
      recordMax_ge (fun j ↦ rootRatio β t (t+d*h) Y u (T j) V)
        (show a+i < e+1 by omega)
    simp only [Lg, mul_zero,add_zero, sub_div,Real.exp_sub]
    refine h₄.trans ?_
    rcases hd with rfl|rfl
    · rw [one_mul]
      exact le_add_of_nonneg_right (hz _)
    rw [neg_one_mul,← sub_eq_add_neg]
    exact le_add_of_nonneg_left (hz _)
  have ee : D 0 = d * F i := by simp only [D,B,F,pathAt,mul_zero,add_zero]
  have hh : h ^ 2 = w*p := Real.sq_sqrt (mul_pos hw hp).le
  have hm : 32 * Real.exp ((Lg h - Lg 0) / 2) < h ^ 2 * D 0 ^ 2 := by
    rw [ee,mul_pow,dd,one_mul,hh]
    have h₄ : 48 * (Z (t+h) + Z (t-h)) < w * (p * common F k) := by
      change 48 / w * (Z (t+h) + Z (t-h)) < _ at h₂
      rw [div_mul_eq_mul_div] at h₂
      linarith only [(div_lt_iff₀ hw).mp h₂]
    linarith only [h₄,he,mul_le_mul_of_nonneg_left h₃ (mul_pos hw hp).le,
      Real.exp_pos ((Lg h - Lg 0) / 2)]
  obtain ⟨r,hr,hr',z,hz₀,hz₁⟩ := retreat hg hd' (Real.sqrt_pos.mpr (mul_pos hw hp))
    (ee.symm ▸ hs i hi) hm
  rw [ee] at hr' hz₁
  unfold C at hz₁
  rw [neg_sub] at hz₁
  exact ⟨r,hr,hr',z,hz₀,hz₁⟩

def deficitSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (e a k : ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (unpaid β s w p L₀ Y u T e a k)) t

set_option maxHeartbeats 750000 in
-- Elaborate continuity and both masked integrals together.
theorem one_block (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e : ℕ} (h : History β Y u T e)
    {S : Set ℝ} (hs : MeasurableSet S) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (p L₀ : ℝ) (a k : ℕ) :
    tallSlice β Y u T S w p L₀ a k - deficitSlice β Y u T S w p L₀ e a k ∈
      Set.Icc (0 : ℝ) 192 := by
  let F := fun t V ↦ tall w p L₀ (pathAt β t Y u T a V) k
  let Z := fun t ↦ allowance β t w p Y u T e
  let U := fun t ↦ unpaid β t w p L₀ Y u T e a k
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  have ka (i : ℕ) : Continuous (fun z : I₁ × Ω ↦ pathAt β z.1 Y u T a z.2 i) :=
    signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
  have cf : Continuous (fun z : I₁ × Ω ↦ F z.1 z.2) :=
    continuous_const.max ((continuous_const.mul (common_ct
      (F := fun i (z : I₁ × Ω) ↦ pathAt β z.1 Y u T a z.2 i) ka k)).sub continuous_const)
  have cz : Continuous (fun z : I₁ × Ω ↦ Z z.1 z.2) :=
    allowance_ct β w p hc u T e (continuous_subtype_val.comp continuous_fst) continuous_snd
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have itf := it F cf
  have itu := it U (continuous_const.max (cf.sub cz))
  have hh (t : ℝ) : test F t - test U t ∈ Set.Icc (0 : ℝ) (192 / w) := by
    by_cases ht : t ∈ S
    · simp only [test,Set.indicator_of_mem ht]
      have ch (j) : Continuous (fun V ↦ pathAt β t Y u T a V j) :=
        wallSignal_cont β t hc u _
      have cF : Continuous (F t) :=
        continuous_const.max ((continuous_const.mul
          (common_ct (F := fun j V ↦ pathAt β t Y u T a V j) ch k)).sub continuous_const)
      have cZ : Continuous (Z t) :=
        allowance_ct β w p hc u T e continuous_const continuous_id'
      have cU : Continuous (U t) := continuous_const.max (cF.sub cZ)
      obtain ⟨hn,hz⟩ := allowance_bounds β t p hw hc h
      have hl := ordered_mean β t hc u cU cF fun V ↦
        max_le (le_max_left _ _) (sub_le_self _ (hn V))
      have hu := ordered_mean β t hc u (cF.sub cU) cZ fun V ↦
        sub_le_comm.mpr (le_max_right _ _)
      erw [avg_sub β t hc u cF cU] at hu
      exact ⟨sub_nonneg.mpr hl,hu.trans hz⟩
    simp only [test,Set.indicator_of_notMem ht, sub_zero]
    exact ⟨le_rfl,by positivity⟩
  change (∫ t in (0 : ℝ)..w, test F t) - (∫ t in (0 : ℝ)..w, test U t) ∈ _
  rw [← intervalIntegral.integral_sub itf itu]
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t _ ↦ (hh t).1),?_⟩
  have ht := intervalIntegral.integral_mono_on hw.le (itf.sub itu)
    intervalIntegrable_const (fun t _ ↦ (hh t).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel₀ _ hw.ne'] at ht
  exact ht

theorem block_total {f g : ℕ → ℝ} (m : ℕ)
    (h : ∀ j < m, f j - g j ∈ Set.Icc (0 : ℝ) 192) :
    blocks f m - blocks g m ∈ Set.Icc (0 : ℝ) 192 := by
  have he : blocks (fun _ ↦ 192) m + ratio^m * 192 = 192 := by
    clear h
    induction m with
    | zero => simp [blocks]
    | succ m ih =>
      simp only [blocks,Finset.sum_range_succ,pow_succ] at ih ⊢
      unfold ratio at ih ⊢
      linarith only [ih]
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hp (i : ℕ) : 0 ≤ ratio ^ i / 113 := by unfold ratio; positivity
  refine ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp _) (h i (Finset.mem_range.mp hi)).1,?_⟩
  have hh : blocks (fun _ ↦ 192) m ≤ 192 := by
    exact (le_add_of_nonneg_right (by unfold ratio; positivity)).trans_eq he
  exact le_trans (Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)).2 (hp _)) hh

def deficits (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ deficitSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) (4 * D + J) (i*D+j*k) k) (rounds R)

theorem five_blocks (β q : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) {u : L → Option G}
    {T : ℕ → Finset L} {D J R : ℕ} (h : History β Y u T (4 * D + J))
    (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1) (z : ℝ) :
    high β q R Y u T D J z - deficits β q R Y u T D J z ∈ Set.Icc (0 : ℝ) 960 := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun (i : ℕ) ↦ if i = 4 then cutoff β q R else 1
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i : ℕ) :
      blocks (fun j ↦ tallSlice β Y u T S (w i) (q^i) (floorAt z j) (i*D+j*k) k) (rounds R) -
      blocks (fun j ↦ deficitSlice β Y u T S (w i) (q^i) (floorAt z j) (4 * D + J) (i*D+j*k) k)
        (rounds R) ∈ Set.Icc (0 : ℝ) 192 := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact block_total _ fun j _ ↦ one_block β hc h hs hw.1 hw.2 _ _ _ _
  rw [high,deficits,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hh i).1,?_⟩
  exact (Finset.sum_le_sum (s := Finset.range 5) fun i _ ↦ (hh i).2).trans_eq (by norm_num)

theorem shift_cost {Y Z : Ω → ℝ} {u : L → Option G} {A : ℝ} (s : shiftOn u Y Z A)
    (β q : ℝ) (hy : Continuous Y) (hz : Continuous Z) (T : ℕ → Finset L) (D J R : ℕ) (z : ℝ) :
    high β q R Y u T D J z = high β q R Z u T D J z ∧
    deficits β q R Y u T D J z = deficits β q R Z u T D J z := by
  have he (t w p : ℝ) (e : ℕ) (U : Ω) :
      allowance β t w p Y u T e (fill u U) = allowance β t w p Z u T e (fill u U) := by
    have hh (v : ℝ) (i : ℕ) :
        rootRatio β t v Y u (T i) (fill u U) = rootRatio β t v Z u (T i) (fill u U) :=
      rootRatio_eq β t v hy hz fun r ↦ congrFun (shifted_path s β r hz T i U) 0
    simp only [allowance,likelihoodMax,hh]
  have hs := (shifted_budget s β q hz T D J R).1
  constructor
  · simp only [high,hs,blocks]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun r : ℝ ↦ (ratio ^ j / 113) * r) ?_
    unfold tallSlice
    apply intervalIntegral.integral_congr
    intro t _
    by_cases h : t ∈ persistent β Z u T (4*D) J R
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      exact s.test β t fun V ↦ by rw [shifted_path s β t hz]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]
  simp only [deficits,hs,blocks]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun r : ℝ ↦ (ratio ^ j / 113) * r) ?_
  unfold deficitSlice
  apply intervalIntegral.integral_congr
  intro t _
  by_cases h : t ∈ persistent β Z u T (4*D) J R
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact s.test β t fun V ↦ by simp only [unpaid,he,shifted_path s β t hz]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem zero_clock (β q : ℝ) (u : L → Option G) (T : ℕ → Finset L)
    {R D J : ℕ} (ha : 0 < cutoff β q R)
    (h : History β (fun _ ↦ 0) u T (4 * D + J)) :
    high β q R (fun _ ↦ 0) u T D J 0 = deficits β q R (fun _ ↦ 0) u T D J 0 := by
  let Y : Ω → ℝ := fun _ ↦ 0
  have he (t : ℝ) (V : Ω) (a k : ℕ) (w p : ℝ) (hw : 0 < w) :
      tall w p 0 (pathAt β t Y u T a V) k =
      unpaid β t w p 0 Y u T (4 * D + J) a k V := by
    let F := pathAt β t Y u T a V
    have h₀ : F 0 = 0 := by
      have hm (v : L → Option G) : average β t Y v Y = 0 :=
        mean_on_fiber β t (show Continuous Y from continuous_const) v Y 0 (fun _ ↦ rfl)
      change average β t Y _ (fun U ↦ Y U - average β t Y u Y) = _
      rw [hm]
      simp only [sub_zero,hm]
    have h₁ : common F k = 0 := by
      refine max_eq_left ?_
      rw [h₀]
      unfold excursion
      nlinarith [sq_nonneg (running (fun i ↦ F i - F 0) k),
        sq_nonneg (running (fun i ↦ F 0 - F i) k)]
    have ht : tall w p 0 F k = 0 := by simp [tall,h₁]
    have hn := (allowance_bounds β t p hw continuous_const h).1 V
    change tall w p 0 F k = max 0 (tall w p 0 F k - _)
    rw [ht,max_eq_left (sub_le_self _ hn)]
  simp only [high,deficits,blocks,floorAt,mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (fun r : ℝ ↦ (ratio ^ j / 113) * r) ?_
  have hw : 0 < if i = 4 then cutoff β q R else 1 := by split <;> first | assumption | norm_num
  unfold tallSlice deficitSlice
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ persistent β (fun _ ↦ 0) u T (4*D) J R
  · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    apply congrArg (average β t Y u)
    exact funext fun V ↦ he t V _ _ _ _ hw
  rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht]

theorem combined (β q : ℝ) {R D J : ℕ} (hr : 128 ≤ R) (he : 4 * D + J = R / 32)
    (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (u v : Fin n → L → Option G)
    (hu : ∀ j, throughRadius (x j) (4 * R / 5) (u j))
    (hv : ∀ j, throughRadius (x j) (4 * R / 5) (v j)) (z : ℝ) :
    let Y := source β R c b σ x
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (z*n) +
      ∑ j, high β q R (Z j) (u j) (rim (x j) R) D J z
    let F := deficits β q R Y blank (joined x R) D J (z*n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J z
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    ∀ j, high β q R (X j) (u j) (rim (x j) R) D J z =
      high β q R (Z j) (u j) (rim (x j) R) D J z := by
  intro Y Z X H F
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hj : History β Y blank (joined x R) (4 * D + J) :=
    he.symm ▸ joint_history β hr c b σ x sep
  have h₁ : high β q R Y blank (joined x R) D J (z*n) -
      deficits β q R Y blank (joined x R) D J (z*n) ∈ Set.Icc (0 : ℝ) (960 * n) := by
    by_cases hn : n = 0
    · subst n
      have eq : Y = fun _ ↦ 0 := by funext V; simp [Y,source]
      rw [eq] at hj ⊢
      simp only [Nat.cast_zero,mul_zero,zero_clock β q blank _ ha hj,sub_self]
      exact ⟨le_rfl,le_rfl⟩
    have h₀ := five_blocks β q hy hj ha ha' (z*n)
    exact ⟨h₀.1,h₀.2.trans (le_mul_of_one_le_right (by norm_num)
      (by exact_mod_cast (show 1 ≤ n by omega)))⟩
  have hz (j) : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hs (j) : high β q R (X j) (u j) (rim (x j) R) D J z =
      high β q R (Z j) (u j) (rim (x j) R) D J z ∧
      deficits β q R (X j) (u j) (rim (x j) R) D J z =
      deficits β q R (Z j) (u j) (rim (x j) R) D J z := by
    obtain ⟨_,s⟩ := selected β (by omega : 4 ≤ R) c b σ x sep j (hu j) (v j)
    exact shift_cost s β q (mixed_cont _ hy _ _) (hz j) _ _ _ _ _
  have hh (j) : high β q R (Z j) (u j) (rim (x j) R) D J z -
      deficits β q R (X j) (u j) (rim (x j) R) D J z ∈ Set.Icc (0 : ℝ) 960 := by
    rw [(hs j).2]
    apply five_blocks β q (hz j) _ ha ha'
    rw [he]
    exact held_history β hr c (b j) (σ j) (x j) (hu j) (hv j)
  refine ⟨?_,fun j ↦ (hs j).1⟩
  unfold H F
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine ⟨add_nonneg h₁.1 (Finset.sum_nonneg fun j _ ↦ (hh j).1),?_⟩
  exact (add_le_add h₁.2 (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hh j).2)).trans_eq
    (by simp; ring)

set_option maxHeartbeats 1600000 in
-- Keep all interval and assignment quantifiers from physical_runs.
/-- The charged part of the combined high contribution costs at most
1920 per insertion, with no restriction on assignments or signs. The
unpaid part uses the full pinned tilt, including the exterior change. -/
theorem physical_deficits {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ N ≤ span R J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
    let G₁ := kept β q R Y blank (joined x R) D J
    let A₁ := paid β q R Y blank (joined x R) D J
    (∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β Y blank T ≤ ε * n) ∧
    (∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w Y blank (joined x R i)
      jointAbs β a w R d c b σ x - F d ∈ Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - F r)) ∧
    0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n ∧
    outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U ≤ 2 * B ∧ B ≤ U + 2 * ε * n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let W := ∑ j, residual β q R (Z j) (u j) (rim (x j) R) D J
    let B' := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (mixed β Y (u j) (v j)) (u j) 5 (E j)
    let G₂ := ∑ j, kept β q R (Z j) (u j) (rim (x j) R) D J
    let A₂ := ∑ j, paid β q R (Z j) (u j) (rim (x j) R) D J
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε
    let F := deficits β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    (∀ j, ∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w (Z j) (u j) (rim (x j) R i)
      let A := fun i ↦ mixedAbs β a w R i c (b j) (σ j) (x j) (u j) (v j)
      A d - F d ∈ Set.Icc (0:ℝ) (A r - F r)) ∧
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * (R:ℝ)^2 ≤ 1 →
      let A := mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j)
      let I := windowEnergy β a w (Z j) (u j) (rim (x j) R d)
      q^4 * |heldEdge β a w R d c (b j) (σ j) (x j) (u j) (v j)| ≤ ε ∧
      q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε)) ∧
    0 ≤ A₂ ∧ W + A₂ ≤ G₂ + ε * n ∧
    U + W + (A₁ + A₂) ≤ G₁ + G₂ + 2 * ε * n ∧
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_runs (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c N ε hε, h c N 1 zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm h₁ hx
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have he : 4 * D + J = R / 32 := by unfold J at hJ ⊢; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  refine ⟨hm.1,hm.2.1,hJ,hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,ho₂,hb₂,hb₂',hcl⟩ := hh u v hu hv E hE
  obtain ⟨hc,hs⟩ := combined β q hR he hm.1 hcut c b σ x
    (fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')) u v hu hv ε
  have heq : H = high β q R Y blank (joined x R) D J (ε*n) +
      ∑ j, high β q R (Z j) (u j) (rim (x j) R) D J ε :=
    congrArg (fun v : ℝ ↦ high β q R Y blank (joined x R) D J (ε*n) + v)
      (Finset.sum_congr rfl fun j _ ↦ hs j)
  have hc' : H - F ∈ Set.Icc (0 : ℝ) (1920 * n) := by rw [heq]; exact hc
  have hp : U + W + (A₁ + A₂) ≤ H + 22 * ε * n := by rw [heq]; exact hprice
  have hp' : U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n := by
    linarith only [hp,hc'.2]
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hc',hp',?_,ho₂,hb₂,hb₂',hcl⟩
  change B ≤ U + 2 * ε * n at hb₁'
  change B' ≤ W + 2 * ε * n at hb₂'
  linarith only [hb₁',hb₂',hp']


end
end Aperanton.WilsonTiltRun4D
