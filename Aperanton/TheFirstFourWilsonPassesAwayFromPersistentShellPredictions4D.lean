import Aperanton.TheMaximumCreditOfTheCompensatedWilsonShellTransport4D
import Aperanton.TheCovariancePreservedAcrossAllFiveSignedWilsonWalls4D

/-!
# The first four passes at tilt times with loss across the Wilson shells

Under the law at the current tilt, project each centered shell prediction
back onto the next shell. Its retained fraction controls the earlier energy.
Multiply the fractions on disjoint depth intervals before integrating.
The part with small product has a uniform budget. On the remaining times
keep all four terms and the initial portion of the fifth. The full
signed linear bound on this remainder is open.
-/

namespace Aperanton.WilsonFourShell4D
open Aperanton.WilsonPriceTransport4D (creditScale)
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonFifthLength4D (pointwise one_center chargeCost)
open Aperanton.WilsonLateTilt4D (start start_mem reserve pair_slack small_arc)
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonDirectCurrent4D
  (cutoff outstanding physical_currents restrict_time windowEnergy)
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

/-- Retained second moment divided by the original second moment.
The value at zero energy is zero. -/
def fractionKept (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T Z : Finset L) :=
  nextAt β t Y u T Z / wallEnergy β t Y u T

theorem projection_step (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (h : Bridges β Y u T Z) :
    let a := wallEnergy β t Y u T
    let b := wallEnergy β t Y u Z
    let r := fractionKept β t Y u T Z
    r ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ r * b ∧ a ≤ b := by
  intro a b r
  let f := wallSignal β t Y u T
  let g := wallSignal β t Y u Z
  let z := redraw β t Y Z u f
  have hf : Continuous f := wallSignal_cont β t hc u T
  have hg : Continuous g := wallSignal_cont β t hc u Z
  have hz : Continuous z := redraw_cont β t hc hf Z u
  have ha : 0 ≤ a := wall_nonneg β t hc u T
  have hb : 0 ≤ b := wall_nonneg β t hc u Z
  let c := nextAt β t Y u T Z
  have h₁ : pairing β t Y u f z = c := paired_redraw β t hc u Z hf hf
  have h₂ : pairing β t Y u g z = a := by
    unfold z
    rw [pull β t hc u Z hg hf (signal_fixed β t Y u (Finset.Subset.refl _) u),
      WilsonWallNeighborhood4D.flip]
    exact h.2 t
  have ha' : pairing β t Y u f f = a := by simp [pairing, wallEnergy, a, f, sq]
  have hb' : pairing β t Y u g g = b := by simp [pairing, wallEnergy, b, g, sq]
  have hc' : pairing β t Y u z z = c := rfl
  have h₃ := square_minorant β t hc u hf hz 1
  have h₄ := square_minorant β t hc u hg hz 0
  have h₅ := square_minorant β t hc u hg hf 1
  rw [ha', h₁, hc'] at h₃
  rw [hc'] at h₄
  rw [hb', ha', WilsonWallNeighborhood4D.flip β t Y u g f, h.2 t] at h₅
  have hca : c ≤ a := by linarith only [h₃]
  have h0 : 0 ≤ c := by linarith only [h₄]
  have hab : a ≤ b := by
    change 2 * 1 * a - 1^2 * b ≤ a at h₅
    linarith only [h₅]
  change c / a ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ c / a * b ∧ a ≤ b
  rcases ha.eq_or_lt with e | e
  · rw [← e]
    simp [hb]
  have hb₀ := e.trans_le hab
  refine ⟨⟨div_nonneg h0 ha, (div_le_one e).mpr hca⟩, ?_, hab⟩
  have hh := square_minorant β t hc u hg hz (a / b)
  rw [hb', h₂, hc'] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ e]
  field_simp at hh
  linarith only [hh]

/-- Ordered subintervals of the depth range. Endpoints may touch.
Intervals can skip shells and their interiors must be disjoint. -/
def Fits : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | d, e, [] => d ≤ e
  | d, e, (i,j) :: l => d ≤ i ∧ i < j ∧ Fits j e l

theorem Fits.le {d e : ℕ} {l : List (ℕ × ℕ)} (hl : Fits d e l) : d ≤ e := by
  induction l generalizing d with
  | nil => exact hl
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    rw [Fits] at hl
    exact hl.1.trans (hl.2.1.le.trans (ih hl.2.2))

def survival (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (l : List (ℕ × ℕ)) :=
  (l.map fun ij ↦ fractionKept β t Y u (T ij.1) (T ij.2)).prod

def loss (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (l : List (ℕ × ℕ)) :=
  (l.map fun ij ↦ 1 - fractionKept β t Y u (T ij.1) (T ij.2)).sum

/-- All projections in the product use the current tilt. A gap in the
list costs only monotonicity. No spectral hypothesis is needed. -/
theorem project_chain (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {d e : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ i j, i < j → j ≤ e → Bridges β Y u (T i) (T j)) (hl : Fits d e l) :
    survival β t Y u T l ∈ Set.Icc (0 : ℝ) 1 ∧
    wallEnergy β t Y u (T d) ≤ survival β t Y u T l * wallEnergy β t Y u (T e) ∧
    survival β t Y u T l ≤ Real.exp (-loss β t Y u T l) := by
  have hm (i j : ℕ) (hi : i ≤ j) (hj : j ≤ e) :
      wallEnergy β t Y u (T i) ≤ wallEnergy β t Y u (T j) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact le_rfl
    exact (projection_step β t hc (h i j hi hj)).2.2
  induction l generalizing d with
  | nil =>
    simpa [survival, loss] using hm d e hl.le le_rfl
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    rw [Fits] at hl
    obtain ⟨hh, hi, he⟩ := ih hl.2.2
    obtain ⟨hr, hs, _⟩ := projection_step β t hc (h i j hl.2.1 hl.2.2.le)
    let r := fractionKept β t Y u (T i) (T j)
    simp only [survival, loss, List.map_cons, List.sum_cons, List.prod_cons]
    change r * survival β t Y u T l ∈ Set.Icc (0 : ℝ) 1 ∧
      wallEnergy β t Y u (T d) ≤ r * survival β t Y u T l * wallEnergy β t Y u (T e) ∧
      r * survival β t Y u T l ≤ Real.exp (-(1 - r + loss β t Y u T l))
    refine ⟨⟨mul_nonneg hr.1 hh.1, (mul_le_of_le_one_left hh.1 hr.2).trans hh.2⟩, ?_, ?_⟩
    · rw [mul_assoc]
      exact ((hm d i hl.1 (hl.2.1.le.trans hl.2.2.le)).trans hs).trans
        (mul_le_mul_of_nonneg_left hi hr.1)
    rw [neg_add, Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp (-(1 - r))]) he hh.1
      (Real.exp_pos _).le

def persistent (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d J R : ℕ) : Set ℝ :=
  {t | ∀ l, Fits d (d + J) l →
    1 < (R : ℝ) ^ 6 * survival β (Set.projIcc 0 1 zero_le_one t) Y u T l}

theorem fractions_measurable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (l : List (ℕ × ℕ)) :
    Measurable (fun t : I₁ ↦ survival β t Y u T l) ∧
    Measurable (fun t : I₁ ↦ loss β t Y u T l) := by
  have hn (A B : Finset L) : Continuous (fun t : I₁ ↦ nextAt β t Y u A B) := by
    have h : regular (fun t ↦ redraw β t Y B u (wallSignal β t Y u A)) :=
      regular_read β hc u B (f := fun t ↦ wallSignal β t Y u A)
        (signal_ct β hc u A (t := fun z : I₁ × Ω ↦ (z.1:ℝ))
          (continuous_subtype_val.comp continuous_fst) continuous_snd)
    unfold regular at h
    let g := fun t ↦ redraw β t Y B u (wallSignal β t Y u A)
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V * g t V) (h.mul h)
  have hw (A : Finset L) : Continuous (fun t : I₁ ↦ wallEnergy β t Y u A) :=
    fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ wallSignal β (t:ℝ) Y u A V ^ 2)
      ((signal_ct β hc u A (continuous_subtype_val.comp continuous_fst) continuous_snd).pow 2)
  induction l with
  | nil =>
    simp only [survival, loss, List.map_nil, List.prod_nil, List.sum_nil]
    exact ⟨measurable_const, measurable_const⟩
  | cons p l ih =>
    have hf := (hn (T p.1) (T p.2)).measurable.div (hw (T p.1)).measurable
    simp only [survival, loss, List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨hf.mul ih.1, (measurable_const.sub hf).add ih.2⟩

theorem persistent_measurable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (d J R : ℕ) :
    MeasurableSet (persistent β Y u T d J R) := by
  rw [persistent, Set.ofPred_forall]
  refine MeasurableSet.iInter fun l ↦ ?_
  by_cases hl : Fits d (d + J) l
  · simp only [hl, true_implies]
    have hm := (fractions_measurable β hc u T l).1
    have hp : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
    exact measurableSet_lt measurable_const (measurable_const.mul (hm.comp hp.measurable))
  simp [hl]

theorem loss_budget (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (d J R : ℕ) (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ d + J → Bridges β Y u (T i) (T j))
    (ht : t ∈ I₁) (hs : t ∈ persistent β Y u T d J R)
    {l : List (ℕ × ℕ)} (hl : Fits d (d + J) l) :
    loss β t Y u T l < 6 * Real.log (R : ℝ) := by
  simp only [persistent, Set.mem_ofPred_eq, Set.projIcc_of_mem _ ht] at hs
  have he := (hs l hl).trans_le (mul_le_mul_of_nonneg_left
    (project_chain β t hc u T h hl).2.2 (by positivity))
  rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)] at he
  rw [← Real.exp_lt_exp, show (6 : ℝ) = (↑(6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < (R : ℝ))]
  exact he

theorem terminal_le (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) :
    wallEnergy β t Y u T ≤ remaining β t Y u := by
  have h₀ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const
    (vWall_cont β t hc u T) (fun _ ↦ remaining_nonneg β t hc _)
  rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl), hidden β t hc u] at h₀
  exact sub_nonneg.mp h₀

theorem early_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (d J R : ℕ)
    (h : ∀ i j, i < j → j ≤ d + J → Bridges β Y u (T i) (T j))
    (ht : t ∈ I₁) (hs : t ∉ persistent β Y u T d J R) (i : ℕ) (hi : i ≤ d) :
    (R : ℝ) ^ 6 * wallEnergy β t Y u (T i) ≤ remaining β t Y u := by
  have ha : wallEnergy β t Y u (T i) ≤ wallEnergy β t Y u (T d) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact le_rfl
    exact (projection_step β t hc (h i d hi (by omega))).2.2
  simp only [persistent, Set.mem_ofPred_eq, Set.projIcc_of_mem _ ht, not_forall, not_lt] at hs
  obtain ⟨l, hl, hs⟩ := hs
  have hb := (project_chain β t hc u T h hl).2.1
  refine (mul_le_mul_of_nonneg_left (ha.trans hb) (by positivity : 0 ≤ (R : ℝ) ^ 6)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_of_le_one_left (wall_nonneg β t hc u _) hs).trans ?_
  exact terminal_le β t hc u _

def firstFour (q : ℝ) (F : ℕ → ℝ → ℝ) (S : Set ℝ) :=
  ∑ i ∈ Finset.range 4, q^i * ∫ t in (0 : ℝ)..1, S.indicator (F i) t

def fifth (q : ℝ) (F : ℕ → ℝ → ℝ) :=
  q ^ 4 * ∫ t in (0 : ℝ)..1, F 4 t

/-- The fifth pass occurs once on its entire interval. Only the first
four are partitioned. The budget is for their complementary part. -/
def Split (q : ℝ) (F : ℕ → ℝ → ℝ) (S : Set ℝ) (bill budget : ℝ) : Prop :=
  bill = firstFour q F S + fifth q F + firstFour q F Sᶜ ∧
    firstFour q F Sᶜ ∈ Set.Icc (0 : ℝ) budget

theorem partition_four (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (F : ℕ → ℝ → ℝ) {S : Set ℝ}
    (hm : MeasurableSet S) {R : ℕ} (hr : 0 < R)
    (hi : ∀ i < 4, IntervalIntegrable (F i) volume 0 1)
    (hf : ∀ i < 4, ∀ t ∈ I₁, 0 ≤ F i t)
    (hs : ∀ i < 4, ∀ t ∈ I₁, t ∉ S → (R : ℝ) ^ 6 * F i t ≤ 2 * remaining β t Y u)
    {H budget : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : 8 * H ≤ (R : ℝ) ^ 6 * budget) :
    Split q F S (SignedOrderWilson4D.total 5 q fun i ↦ ∫ t in (0:ℝ)..1, F i t) budget := by
  have ii (i : ℕ) (h : i < 4) (A : Set ℝ) (ha : MeasurableSet A) :
      IntervalIntegrable (A.indicator (F i)) volume 0 1 :=
    intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hi i h)).indicator ha)
  have hn (i : ℕ) (h : i < 4) :
      0 ≤ ∫ t in (0:ℝ)..1, Sᶜ.indicator (F i) t := by
    refine intervalIntegral.integral_nonneg zero_le_one ?_
    intro t ht
    by_cases he : t ∈ Sᶜ
    · rw [Set.indicator_of_mem he]
      exact hf i h t ht
    rw [Set.indicator_of_notMem he]
  constructor
  · unfold SignedOrderWilson4D.total firstFour fifth
    rw [show 5 = 4 + 1 from rfl, Finset.sum_range_succ, add_right_comm _ (_ * _),
      ← Finset.sum_add_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl ?_)
    intro i h
    have h' := Finset.mem_range.mp h
    rw [← mul_add, ← intervalIntegral.integral_add (ii i h' S hm) (ii i h' Sᶜ hm.compl)]
    have e : (fun t ↦ S.indicator (F i) t + Sᶜ.indicator (F i) t) = F i := by
      funext t
      by_cases ht : t ∈ S <;> simp [ht]
    rw [e]
  refine ⟨Finset.sum_nonneg (fun i h ↦ mul_nonneg (pow_nonneg hq.1 _)
    (hn i (Finset.mem_range.mp h))), ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R : ℝ) ^ 6)
  refine le_trans ?_ hp
  unfold firstFour
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _i ∈ Finset.range 4, 2 * H) (Finset.sum_le_sum ?_)
    (by simp; ring_nf; exact le_rfl)
  intro i h
  have h' := Finset.mem_range.mp h
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hn i h')
    (pow_le_one₀ hq.1 hq.2)) (by positivity : 0 ≤ (R : ℝ) ^ 6)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (held_pressure β hc u ho) (by norm_num : (0:ℝ) ≤ 2))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((ii i h' Sᶜ hm.compl).const_mul _)
    (((remaining_cont β hc u).intervalIntegrable 0 1).const_mul _) ?_
  intro t ht
  by_cases he : t ∈ S
  · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr he), mul_zero]
    exact mul_nonneg (by norm_num) (remaining_nonneg β t hc u)
  rw [Set.indicator_of_mem (Set.mem_compl he)]
  exact hs i h' t ht he


/-- A weight may use a different family of disjoint intervals at each
tilt. This test uses only normalized redraws at depths d through d + J. -/
def Allowed (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d J R : ℕ) (w : ℝ → ℝ) : Prop :=
  Measurable w ∧ ∀ t ∈ I₁, 0 ≤ w t ∧ ∃ l, Fits d (d + J) l ∧
    (R : ℝ) ^ 5 * w t * survival β t Y u T l ≤ 1

/-- A full-clock bound in addition to the disjoint estimate.
No measurability of a choice of witnessing intervals is required. -/
def Weighted (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d J R : ℕ) (q : ℝ) (F : ℕ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ w, Allowed β Y u T d J R w →
    (∀ i < 4, IntervalIntegrable (fun t ↦ w t * F i t) volume 0 1) ∧
    (∑ i ∈ Finset.range 4, q^i * ∫ t in (0 : ℝ)..1, w t * F i t) ∈ Set.Icc (0 : ℝ) (8 * C)


/-- An explicit positive weight on the entire interval for each fixed
test list, with no bound on its number of intervals required. -/
theorem exponential_weight (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {d J R : ℕ} (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ d + J → Bridges β Y u (T i) (T j))
    {l : List (ℕ × ℕ)} (hl : Fits d (d + J) l) :
    Allowed β Y u T d J R fun t ↦
      Real.exp (loss β (Set.projIcc 0 1 zero_le_one t) Y u T l) / (R : ℝ) ^ 5 := by
  have hp : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  have hm := (fractions_measurable β hc u T l).2.comp hp.measurable
  refine ⟨hm.exp.div_const _, ?_⟩
  intro t ht
  simp only [Set.projIcc_of_mem _ ht]
  refine ⟨by positivity, l, hl, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (R:ℝ) ^ 5 ≠ 0)]
  refine (mul_le_mul_of_nonneg_left (project_chain β t hc u T h hl).2.2
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem weighted_four (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (F : ℕ → ℝ → ℝ)
    (T : ℕ → Finset L) (d J : ℕ) {R : ℕ} (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ d + J → Bridges β Y u (T i) (T j))
    (hi : ∀ i < 4, IntervalIntegrable (F i) volume 0 1)
    (hf : ∀ i < 4, ∀ t ∈ I₁, F i t ∈ Set.Icc (0 : ℝ) (2 * wallEnergy β t Y u (T d)))
    {H C : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : H ≤ (R : ℝ) ^ 5 * C) :
    Weighted β Y u T d J R q F C := by
  intro w hw
  have hR : 0 < (R : ℝ) ^ 5 := by positivity
  have hn (i : ℕ) (ih : i < 4) (t : ℝ) (ht : t ∈ I₁) : 0 ≤ w t * F i t :=
    mul_nonneg (hw.2 t ht).1 (hf i ih t ht).1
  have hb (i : ℕ) (ih : i < 4) (t : ℝ) (ht : t ∈ I₁) :
      w t * F i t ≤ 2 * remaining β t Y u / (R : ℝ) ^ 5 := by
    obtain ⟨hw₀, l, hl, he⟩ := hw.2 t ht
    have hs := (project_chain β t hc u T h hl).2.1
    have hu := (hf i ih t ht).2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    rw [le_div_iff₀' hR, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hR.le hw₀)).trans ?_
    rw [mul_left_comm, ← mul_assoc ((R : ℝ) ^ 5 * w t)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (wall_nonneg β t hc u _) he).trans (terminal_le β t hc u _))
      (by norm_num)
  have hv := (((remaining_cont β hc u).intervalIntegrable (μ := volume) 0 1).const_mul
    (2:ℝ)).div_const ((R:ℝ) ^ 5)
  have hx (i : ℕ) (ih : i < 4) :
      IntervalIntegrable (fun t ↦ w t * F i t) volume 0 1 := by
    refine hv.mono_fun' (hw.1.aestronglyMeasurable.mul
      (hi i ih).aestronglyMeasurable_restrict_uIoc) ?_
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ I₁ := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hn i ih t ht')]
    exact hb i ih t ht'
  have h₀ (i : ℕ) (ih : i < 4) : 0 ≤ ∫ t in (0:ℝ)..1, w t * F i t :=
    intervalIntegral.integral_nonneg zero_le_one (hn i ih)
  refine ⟨hx, Finset.sum_nonneg (fun i hi' ↦ mul_nonneg (pow_nonneg hq.1 _)
    (h₀ i (Finset.mem_range.mp hi'))), ?_⟩
  refine le_trans (b := ∑ _i ∈ Finset.range 4, 2 * C) (Finset.sum_le_sum ?_)
    (by simp; ring_nf; exact le_rfl)
  intro i hi'
  have ih := Finset.mem_range.mp hi'
  refine (mul_le_of_le_one_left (h₀ i ih) (pow_le_one₀ hq.1 hq.2)).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hx i ih) hv (hb i ih)).trans ?_)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, div_le_iff₀' hR]
  linarith only [held_pressure β hc u ho, hp]

theorem both_four (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (F : ℕ → ℝ → ℝ)
    (T : ℕ → Finset L) (d J : ℕ) {R : ℕ} (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ d + J → Bridges β Y u (T i) (T j))
    (hi : ∀ i < 4, IntervalIntegrable (F i) volume 0 1)
    (hf : ∀ i < 4, ∀ t ∈ I₁, F i t ∈ Set.Icc (0 : ℝ) (2 * wallEnergy β t Y u (T d)))
    {H C budget : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : 8 * H ≤ (R : ℝ) ^ 6 * budget)
    (hC : H ≤ (R : ℝ) ^ 5 * C) :
    Split q F (persistent β Y u T d J R)
      (SignedOrderWilson4D.total 5 q fun i ↦ ∫ t in (0:ℝ)..1, F i t) budget ∧
    Weighted β Y u T d J R q F C := by
  refine ⟨partition_four β hc u hq F (persistent_measurable β hc u T d J R) hr hi
    (fun i ih t ht ↦ (hf i ih t ht).1) ?_ ho hp,
    weighted_four β hc u hq F T d J hr h hi hf ho hC⟩
  intro i ih t ht hs
  refine (mul_le_mul_of_nonneg_left (hf i ih t ht).2 (by positivity : 0 ≤ (R:ℝ) ^ 6)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (early_energy β t hc u T d J R h ht hs d le_rfl) (by norm_num)

theorem step_le_peak (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {D J : ℕ}
    (h : ∀ i j, i < j → j ≤ 4 * D + J → Bridges β Y u (T i) (T j))
    {i : ℕ} (hi : i ≤ 4) :
    wallEnergy β t Y u (T (i*D)) ≤ wallEnergy β t Y u (T (4*D)) := by
  rcases (Nat.mul_le_mul_right D hi).eq_or_lt with he | hl
  · rw [he]
  exact (projection_step β t hc (h _ _ hl (by omega))).2.2
def twoSided (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (D i : ℕ) (t : ℝ) :=
  ((1-t)^2 + t^2) * wallEnergy β t Y u (T (i*D))

theorem projected_four (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → Finset L)
    (D J : ℕ) {R : ℕ} (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ 4 * D + J → Bridges β Y u (T i) (T j))
    {H C budget : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : 8 * H ≤ (R : ℝ) ^ 6 * budget)
    (hC : H ≤ (R : ℝ) ^ 5 * C) :
    Split q (twoSided β Y u T D) (persistent β Y u T (4*D) J R)
      (allEnds β q Y u (fun i ↦ T (i * D))) budget ∧
    Weighted β Y u T (4*D) J R q (twoSided β Y u T D) C := by
  simp only [allEnds, ends_eq β hc]
  refine both_four β hc u hq _ T (4*D) J hr h
    (fun i _ ↦ (energy_time β hc u (T (i*D))).continuousOn_mul
      ((((continuous_const.sub continuous_id').pow 2).add (continuous_id'.pow 2)).continuousOn))
    ?_ ho hp hC
  intro i hi t ht
  refine ⟨mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (wall_nonneg β t hc u _), ?_⟩
  refine (mul_le_of_le_one_left (wall_nonneg β t hc u (T (i*D)))
    (by linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)] : (1-t)^2 + t^2 ≤ 1)).trans ?_
  exact (step_le_peak β t hc u T h hi.le).trans (le_mul_of_one_le_left
    (wall_nonneg β t hc u _) (by norm_num))

def clean (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (E : ℕ → List L) (i : ℕ) :=
  runCost β Y u (1/10) true (E i) u

theorem clean_nonneg (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {es : List L} {T : Finset L} {h : L → Option G} (hv : admissibleOrder es h T) :
    0 ≤ runCost β Y u (1/10) true es h t := by
  induction es generalizing T h with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [runCost]
    exact integral_nonneg fun a ↦ mul_nonneg
      ((forecast β t hc h e (hv.2 e List.mem_cons_self).1).2.1 a).le
      (add_nonneg (sq_nonneg _) (ih (hv.next a)))

/-- The partition for the clean run is taken in the original tilt t = 1-s.
Keep the actual ordered predictor under Y. Only its wall energy is shifted. -/
theorem clean_four (β : ℝ) {Y Z : Ω → ℝ} (hy : Continuous Y) (hz : Continuous Z)
    (u : L → Option G) {A : ℝ} (hshift : shiftOn u Y Z A)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → Finset L)
    (D J : ℕ) {R : ℕ} (hr : 0 < R)
    (h : ∀ i j, i < j → j ≤ 4 * D + J → Bridges β Z u (T i) (T j))
    {H H' C budget : ℝ} (ho : ∀ U V, |Z U - Z V| ≤ H) (ho' : ∀ U V, |Y U - Y V| ≤ H')
    (hp : 8 * H ≤ (R : ℝ) ^ 6 * budget) (hC : H ≤ (R : ℝ) ^ 5 * C) (E : ℕ → List L)
    (hv : ∀ i ≤ 4, admissibleOrder (E i) u (T (i * D)))
    (hs : ∀ i < 4, ∀ t : ℝ,
      |wallEnergy β t Y u (T (i * D)) - clean β Y u E i t| ≤
        1/5 * clean β Y u E i t + 1/5 * q * wallEnergy β t Y u (T ((i + 1) * D))) :
    Split q (clean β Y u E) (persistent β Z u T (4*D) J R)
      (cleanPrice β q Y u 5 E) budget ∧
    Weighted β Z u T (4*D) J R q (clean β Y u E) C := by
  have he : cleanPrice β q Y u 5 E =
      SignedOrderWilson4D.total 5 q fun i ↦ ∫ t in (0:ℝ)..1, clean β Y u E i t := by
    unfold cleanPrice SignedOrderWilson4D.total clean
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [intervalIntegral.integral_comp_sub_left (f := runCost β Y u (1/10) true (E i) u),
        sub_self, sub_zero]
  rw [he]
  refine both_four β hz u hq _ T (4*D) J hr h
    (fun i hi ↦ time_integrable β hy u _ ho' (hv i hi.le) true)
    ?_ ho hp hC
  intro i hi t _
  refine ⟨clean_nonneg β t hy u (hv i hi.le), ?_⟩
  have hw := (abs_le.mp (hs i hi t)).1
  rw [hshift.wall β t hz, hshift.wall β t hz] at hw
  have hb (k : ℕ) (hk : k ≤ 4) := step_le_peak β t hz u T h hk
  have hh := mul_le_of_le_one_left (wall_nonneg β t hz u (T ((i + 1) * D))) hq.2
  have hx : clean β Y u E i t ≤ 5/4 * wallEnergy β t Z u (T (i * D)) +
      1/4 * wallEnergy β t Z u (T ((i + 1) * D)) := by linarith only [hw, hh]
  unfold clean at hx
  linarith only [hx, hb i hi.le, hb (i+1) hi, wall_nonneg β t hz u (T (4*D))]

theorem sum_split {n : ℕ} (q : ℝ) (F : Fin n → ℕ → ℝ → ℝ) (S : Fin n → Set ℝ)
    (bill : Fin n → ℝ) (ε : ℝ) (h : ∀ j, Split q (F j) (S j) (bill j) ε) :
    (∑ j, bill j) - ((∑ j, firstFour q (F j) (S j)) + ∑ j, fifth q (F j)) ∈
      Set.Icc (0 : ℝ) (ε * n) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hi (j) : bill j - (firstFour q (F j) (S j) + fifth q (F j)) ∈ Set.Icc (0 : ℝ) ε := by
    rw [(h j).1, add_sub_cancel_left]
    exact (h j).2
  refine ⟨Finset.sum_nonneg (fun j _ ↦ (hi j).1), ?_⟩
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hi j).2).trans_eq
    (by simp [mul_comm])

theorem scale_uniform (β : ℝ) {R : ℕ} (hr : 1 ≤ R) (hb : |β| ≤ R)
    (c : Bool → ℝ) : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c := by
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have h : |β| * (R : ℝ)^3 ≤ (R : ℝ) ^ 5 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (R : ℝ)^3)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hr' (by decide)
  unfold scalePrice creditScale
  linarith only [h]

/-- No tuning of the pass spacing or weight is used for these two laws. -/
theorem signed_walls (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {D J : ℕ} (hj : 4 * D + J ≤ R / 32)
    (c : Bool → ℝ) {ε : ℝ} (he : 8 * scalePrice β R c ≤ (R : ℝ) ^ 6 * ε)
    (hs : scalePrice β R c ≤ (R : ℝ) ^ 5 * creditScale c)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let Y := source β R c b σ x
    (Split q (twoSided β Y blank (joined x R) D) (persistent β Y blank (joined x R) (4*D) J R)
      (allEnds β q Y blank (fun i ↦ joined x R (i * D))) (ε * n) ∧
      Weighted β Y blank (joined x R) (4*D) J R q (twoSided β Y blank (joined x R) D)
        (creditScale c * n)) ∧
    ∀ (j : Fin n) (u v : L → Option G),
    throughRadius (x j) (4 * R / 5) u → throughRadius (x j) (4 * R / 5) v →
    let Z := origin β R c (b j) (σ j) (x j) u v
    Split q (twoSided β Z u (rim (x j) R) D) (persistent β Z u (rim (x j) R) (4*D) J R)
      (allEnds β q Z u (nearPair (x j) R D)) ε ∧
    Weighted β Z u (rim (x j) R) (4*D) J R q (twoSided β Z u (rim (x j) R) D) (creditScale c) := by
  intro Y
  have hp : 0 < R := by omega
  constructor
  · have hh : countPrice R c b σ ≤ scalePrice β R c * n := by
      refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
      unfold scalePrice
      rw [add_mul, mul_right_comm _ (n : ℝ)]
      exact le_add_of_nonneg_right (by positivity)
    exact projected_four β (source_cont _ _ _ _ _ _) blank hq (joined x R) D J hp
      (fun _ _ hl hu ↦ joint_bridge β hr c b σ x sep hl (hu.trans hj))
      (oscillation β hm c b σ x)
      (by linarith only [hh, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n : 0 ≤ (n : ℝ))])
      (by rw [← mul_assoc]; exact hh.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)))
  intro j u v hu hv Z
  have hw : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
    funext i
    ext l
    simp [nearPair, rim]
  rw [hw]
  exact projected_four β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _) u hq _ D J hp
    (fun _ _ hl ht ↦ held_bridge β hr c (b j) (σ j) (x j) hu hv hl (ht.trans hj))
    (one_range β hr hm c (b j) (σ j) (x j) hu hv) he hs

/-- Use a late-time estimate on the fifth pass at the very same q.
No part of this charge is assigned to the first four. -/
theorem join_fifth {q a ε bill : ℝ} {F : ℕ → ℝ → ℝ} {S : Set ℝ}
    (h : Split q F S bill ε) (ha : a ∈ I₁)
    (hi : IntervalIntegrable (F 4) volume 0 1)
    (hn : ∀ t, 0 ≤ F 4 t) (ht : q ^ 4 * (∫ t in a..1, F 4 t) ≤ ε) :
    bill - (firstFour q F S + q ^ 4 * (∫ t in (0:ℝ)..a, F 4 t)) ∈
      Set.Icc (0 : ℝ) (2 * ε) := by
  have h₀ : IntervalIntegrable (F 4) volume 0 a := by
    apply hi.mono_set
    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha.2
  have h₁ : IntervalIntegrable (F 4) volume a 1 := by
    apply hi.mono_set
    rw [Set.uIcc_of_le ha.2, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha.1 le_rfl
  have h₂ : 0 ≤ q ^ 4 * (∫ t in a..1, F 4 t) := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ha.2 (fun t _ ↦ hn t))
  rw [h.1, fifth, ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, mul_add]
  exact ⟨by linarith only [h.2.1, h₂], by linarith only [h.2.2, ht]⟩

set_option maxHeartbeats 1200000 in
-- Specialize the five-step predictor and both projection estimates at the same cutoff.

/-- The same spacing and prefactor work for every accuracy, tuple and
choice of exteriors. The two normalized laws have their own sets of
persistent times. Each held clean run uses its own ordered list. -/
theorem physical_four {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 32 ≤ J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    (Split q (twoSided β Y blank (joined x R) D) (persistent β Y blank (joined x R) (4*D) J R)
      (allEnds β q Y blank (fun i ↦ joined x R (i * D))) (ε * n) ∧
      Weighted β Y blank (joined x R) (4*D) J R q (twoSided β Y blank (joined x R) D)
        (creditScale c * n)) ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    ∀ j : Fin n,
    let U := mixed β Y (u j) (v j)
    let Z := origin β R c (b j) (σ j) (x j) (u j) (v j)
    let S := persistent β Z (u j) (rim (x j) R) (4*D) J R
    (Split q (twoSided β Z (u j) (rim (x j) R) D) S
      (allEnds β q Z (u j) (nearPair (x j) R D)) ε ∧
      Weighted β Z (u j) (rim (x j) R) (4*D) J R q (twoSided β Z (u j) (rim (x j) R) D)
        (creditScale c)) ∧
    (Split q (clean β U (u j) (E j)) S (cleanPrice β q U (u j) 5 (E j)) ε ∧
      Weighted β Z (u j) (rim (x j) R) (4*D) J R q (clean β U (u j) (E j)) (creditScale c)) ∧
    cleanPrice β q U (u j) 5 (E j) - (firstFour q (clean β U (u j) (E j)) S +
      q ^ 4 * (∫ t in (0:ℝ)..start β ^ 2, clean β U (u j) (E j) 4 t)) ∈
      Set.Icc (0 : ℝ) (2 * ε) := by
  obtain ⟨D, P, hD, hP, obs⟩ := pointwise (1/5) (by norm_num)
  refine ⟨D, P, hD, hP, ?_⟩
  intro c ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (8 * creditScale c / ε)
  have hgrow := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [reserve (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hgrow.eventually (eventually_ge_atTop 1),
    hgrow.eventually (eventually_ge_atTop (1000 * (chargeCost c / ε))),
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    late_geometry (M₁ := M₁) hℓ hδ hK D hP,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop (r + 256 + 160 * D)]
    with m hp hcap hbl hl hβ hg hx hm
  intro R β M₂ q J
  have hR : 128 ≤ R := hg.1
  have hj : 32 ≤ J := hg.2.1
  have hM : 2 * R ≤ M₂ := hg.2.2.1
  have hm' : R / 2 < M₂ := hx.2.2.1
  have he : 4 * D + J = R / 32 := by unfold J at hj ⊢; omega
  have hβ₁ : 1 ≤ β := hbl
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hslack : q * R ≤ start β := pair_slack hP.le (by positivity) hβ₀
    (hp _ (by positivity) le_rfl)
  have hqR : q * R ≤ 1 := hslack.trans (start_mem hβ₀).2
  have hcold : (R : ℝ) * Real.exp (-6 * β) ≤ 1 := small_arc hβ₀
    (hcap _ (by positivity) le_rfl)
  have hsmall : chargeCost c * start β ≤ ε := by
    unfold start
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε,
      ← div_le_iff₀ hε]
    linarith only [show 1000 * (chargeCost c / ε) ≤ β from hl, Real.add_one_le_exp (β/1000)]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  have hbnd : m + R / 2 ≤ R + 2 := hx.2.1
  have h5 : 5 * D ≤ R / 32 := by omega
  change 0 + 48 * β < 1 * R at hβ
  have hsc := scale_uniform β (show 1 ≤ R by omega)
    (by rw [abs_of_nonneg hβ₀]; linarith only [hβ, hβ₀]) c
  have hsize : 8 * scalePrice β R c ≤ (R : ℝ) ^ 6 * ε := by
    have hpr : 8 * creditScale c ≤ R * ε := ((div_lt_iff₀ hε).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ R by omega)) hε.le)
    linarith only [hsc, mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ (R:ℝ) ^ 5)]
  refine ⟨hqR, hj, ?_⟩
  intro n b σ x sep Y
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h ↦ hx.2.2.2 _ _ (sep i j h)
  have hw := signed_walls β hR hm' hq (D := D) (J := J) he.le c hsize hsc b σ x hs
  refine ⟨hw.1, ?_⟩
  intro u v hu hv E hE j U Z S
  refine ⟨hw.2 j _ _ (hu j) (hv j), ?_⟩
  obtain ⟨a, hshift⟩ := selected β (by omega : 4 ≤ R) c b σ x hs j (hu j) (v j)
  have hy : Continuous U := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hobs := obs M₂ (by omega) (by omega) β hβ₀ R hR hm' (x j) n c b σ x (u j) (v j)
    (hu j) (hv j) (fun k ↦ by
      by_cases e : k = j
      · exact Or.inl (congrArg x e)
      exact Or.inr (hs k j e)) 5 h5 (E j) (hE j)
  have hq' : 0 < q := by
    have : 0 < R := by omega
    unfold q
    positivity
  have hcent := one_center hβ₁ hq' hR hm' hcold hslack c (b j) (σ j) (x j)
    (hu j) (hv j) hy hshift hobs.1 (fun i hi l ↦ ((hE j i hi).2 l).mpr) hobs.2
  have hh : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
    funext i
    ext l
    simp [nearPair, rim]
  rw [hh] at hobs
  have hu' := mixed_range β hm' c b σ x (outer_cover (hu j) (hv j))
  have hclean := clean_four β hy hz (u j) hshift hq (rim (x j) R) D J (by omega : 0 < R)
    (fun _ _ hl ht ↦ held_bridge β hR c (b j) (σ j) (x j) (hu j) (hv j) hl (ht.trans he.le))
    (one_range β hR hm' c (b j) (σ j) (x j) (hu j) (hv j))
    hu' hsize hsc (E j) (fun i hi ↦ hobs.1 i (by omega)) (fun i hi ↦ hobs.2 i (by omega))
  exact ⟨hclean, join_fifth hclean.1
    ⟨sq_nonneg _, pow_le_one₀ (start_mem hβ₀).1.le (start_mem hβ₀).2⟩
    (time_integrable β hy _ _ hu' (hobs.1 4 (by decide)) true)
    (fun t ↦ clean_nonneg β t hy _ (hobs.1 4 (by decide))) (hcent.1.2.2.trans hsmall)⟩

/-- Restrict the outstanding bill to persistent times. The order-four
index has only the initial interval from the signed current comparison. -/
def residual (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) :=
  let S := persistent β Y u T (4*D) J R
  ∑ i ∈ Finset.range 5, q^i * ∫ t in (0:ℝ)..(if i = 4 then cutoff β q R else 1),
    S.indicator (fun s ↦ wallEnergy β s Y u (T (i*D))) t

theorem restrict_outstanding (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {D J R : ℕ} (hr : 0 < R)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : cutoff β q R ∈ I₁)
    (h : ∀ i j, i < j → j ≤ 4 * D + J → Bridges β Y u (T i) (T j))
    {H budget : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : 5 * H ≤ (R : ℝ) ^ 6 * budget) :
    outstanding β q R Y u (fun i ↦ T (i*D)) - residual β q R Y u T D J ∈
      Set.Icc (0 : ℝ) budget := by
  let S := persistent β Y u T (4*D) J R
  let F := fun (i : ℕ) (t : ℝ) ↦ wallEnergy β t Y u (T (i*D))
  let a := fun (i : ℕ) ↦ if i = 4 then cutoff β q R else 1
  have e : outstanding β q R Y u (fun i ↦ T (i*D)) =
      ∑ i ∈ Finset.range 5, q^i * ∫ t in (0:ℝ)..a i, F i t := by
    rw [show 5 = 4+1 from rfl, Finset.sum_range_succ, outstanding]
    have e₄ : a 4 = cutoff β q R := ite_eq_left rfl
    rw [e₄]
    unfold wallPrice SignedOrderWilson4D.total
    refine congrArg (· + q ^ 4 * windowEnergy β 0 (cutoff β q R) Y u (T (4*D)))
      (Finset.sum_congr rfl ?_)
    intro i hi
    have ei : a i = 1 := ite_eq_right (Finset.mem_range.mp hi).ne
    dsimp only
    rw [ei, intervalIntegral.integral_comp_sub_left
      (f := fun t ↦ wallEnergy β t Y u (T (i*D))), sub_self, sub_zero]
  let B := fun i ↦ (∫ t in (0:ℝ)..a i, F i t) -
    (∫ t in (0:ℝ)..a i, S.indicator (F i) t)
  have bound (i : ℕ) (hi : i < 5) : 0 ≤ B i ∧ (R : ℝ) ^ 6 * B i ≤ H := by
    have hi' : i * D ≤ 4 * D := Nat.mul_le_mul_right D (by omega)
    have hai : a i ∈ I₁ := by
      unfold a
      split
      · exact ha
      exact ⟨zero_le_one, le_rfl⟩
    have hf : IntervalIntegrable (F i) volume 0 (a i) :=
      restrict_time le_rfl hai.1 hai.2 (energy_time β hc u _)
    have hs : IntervalIntegrable (S.indicator (F i)) volume 0 (a i) :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hf).indicator
        (persistent_measurable β hc u T _ _ _))
    have hv := (remaining_cont β hc u).intervalIntegrable (μ := volume) 0 1
    unfold B
    rw [← intervalIntegral.integral_sub hf hs]
    constructor
    · refine intervalIntegral.integral_nonneg hai.1 ?_
      intro t _
      by_cases ht : t ∈ S
      · rw [Set.indicator_of_mem ht, sub_self]
      rw [Set.indicator_of_notMem ht, sub_zero]
      exact wall_nonneg β t hc u _
    rw [← intervalIntegral.integral_const_mul]
    refine le_trans ?_ ((intervalIntegral.integral_mono_interval le_rfl hai.1 hai.2
      (.of_forall fun t ↦ remaining_nonneg β t hc u) hv).trans (held_pressure β hc u ho))
    refine intervalIntegral.integral_mono_on hai.1 ((hf.sub hs).const_mul _)
      (restrict_time le_rfl hai.1 hai.2 hv) ?_
    intro t ht
    by_cases he : t ∈ S
    · rw [Set.indicator_of_mem he, sub_self, mul_zero]
      exact remaining_nonneg β t hc u
    rw [Set.indicator_of_notMem he, sub_zero]
    exact early_energy β t hc u T (4*D) J R h ⟨ht.1, ht.2.trans hai.2⟩ he _ hi'
  rw [e, residual]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change (∑ i ∈ Finset.range 5, q^i * B i) ∈ Set.Icc (0 : ℝ) budget
  refine ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (pow_nonneg hq.1 _)
    (bound i (Finset.mem_range.mp hi)).1, ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ) ^ 6)
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _i ∈ Finset.range 5, H) (Finset.sum_le_sum ?_) (by simpa using hp)
  intro i hi
  obtain ⟨hn, hu⟩ := bound i (Finset.mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn (pow_le_one₀ hq.1 hq.2))
    (by positivity : 0 ≤ (R:ℝ) ^ 6)).trans hu

set_option maxHeartbeats 1400000 in
-- Compare three tuple sums under the full physical_currents telescope.
/-- Use the constants returned by physical_currents itself. Both
comparisons transfer in both directions. No comparison price or
persistence estimate is a hypothesis. -/
theorem physical_residual {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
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
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n := by
  obtain ⟨D, P, hD, hP, h⟩ := physical_currents (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D, P, hD, hP, ?_⟩
  intro c ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (5 * creditScale c / ε)
  filter_upwards [h c ε hε, physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    late_geometry (M₁ := M₁) hℓ hδ hK D hP,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop (r + 2)]
    with m hh hp hβ hg hx hm
  intro R β M₂ q J
  have hR : 128 ≤ R := hg.1
  have hj : 32 ≤ J := hg.2.1
  have hm' : R / 2 < M₂ := hx.2.2.1
  have he : 4 * D + J = R / 32 := by unfold J at hj ⊢; omega
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  have hβ₀ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  change 0 + 48 * β < 1 * R at hβ
  have hsc := scale_uniform β (show 1 ≤ R by omega)
    (by rw [abs_of_nonneg hβ₀]; linarith only [hβ, hβ₀]) c
  have hsize : 5 * scalePrice β R c ≤ (R : ℝ) ^ 6 * ε := by
    have hbnd : m + R / 2 ≤ R + 2 := hx.2.1
    have hpr : 5 * creditScale c ≤ R * ε := ((div_lt_iff₀ hε).mp hr).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ R by omega)) hε.le)
    linarith only [hsc, mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ (R:ℝ) ^ 5)]
  have hcut : cutoff β q R ∈ I₁ := ⟨hh.1.le, hh.2.1⟩
  refine ⟨hh.1, hh.2.2.1, hj, ?_⟩
  intro n b σ x sep Y T B U
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  obtain ⟨_, _, hu, hb', hh'⟩ := hh.2.2.2.2 n b σ x sep
  have hcount : countPrice R c b σ ≤ scalePrice β R c * n := by
    refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
    unfold scalePrice
    rw [add_mul, mul_right_comm _ (n : ℝ)]
    exact le_add_of_nonneg_right (by positivity)
  have hcut' : outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) :=
    restrict_outstanding β (source_cont _ _ _ _ _ _) blank (joined x R)
      (D := D) (J := J) (by omega : 0 < R) hq hcut
      (fun _ _ h₁ h₂ ↦ joint_bridge β hR c b σ x hs h₁ (h₂.trans he.le))
      (oscillation β hm' c b σ x)
      (by linarith only [hcount, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
  change outstanding β q R Y blank T ≤ 2 * B at hu
  change B ≤ outstanding β q R Y blank T + ε * n at hb'
  refine ⟨hcut', (sub_nonneg.mp hcut'.1).trans hu, by linarith only [hcut'.2, hb'], ?_⟩
  intro u v h₁ h₂ E hE Z Ls W B' C
  let O := ∑ j, outstanding β q R (Z j) (u j) (Ls j)
  obtain ⟨_, _, hl, hm₁, hm₂, hm₃⟩ := hh' u v h₁ h₂ E hE
  change O ≤ 2 * B' at hl
  change B' ≤ O + ε * n at hm₁
  change O ≤ 3/2 * C + ε * n at hm₂
  change C ≤ 3/2 * O + ε * n at hm₃
  have ho : O - W ∈ Set.Icc (0 : ℝ) (ε * n) := by
    have hsingle (j : Fin n) : outstanding β q R (Z j) (u j) (Ls j) -
        residual β q R (Z j) (u j) (rim (x j) R) D J ∈ Set.Icc (0 : ℝ) ε := by
      have heq : Ls j = fun i ↦ rim (x j) R (i*D) := by
        funext i
        ext l
        simp [Ls, nearPair, rim]
      rw [heq]
      have hz : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
      exact restrict_outstanding β hz (u j) (rim (x j) R) (D := D) (J := J)
        (by omega : 0 < R) hq hcut
        (fun _ _ hi hk ↦ held_bridge β hR c (b j) (σ j) (x j) (h₁ j) (h₂ j) hi (hk.trans he.le))
        (one_range β hR hm' c (b j) (σ j) (x j) (h₁ j) (h₂ j)) hsize
    unfold O W
    rw [← Finset.sum_sub_distrib]
    exact ⟨Finset.sum_nonneg fun j _ ↦ (hsingle j).1,
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hsingle j).2).trans_eq (by simp [mul_comm])⟩
  exact ⟨ho, (sub_nonneg.mp ho.1).trans hl, by linarith only [ho.2, hm₁],
    (sub_nonneg.mp ho.1).trans hm₂, by linarith only [ho.2, hm₃]⟩
end
end Aperanton.WilsonFourShell4D
