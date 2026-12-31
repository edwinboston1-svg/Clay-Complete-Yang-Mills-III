import Aperanton.TheFailureProbabilityOfAReplacementWilsonWall4D

/-!
# Half-anchor failures under normalized Wilson redraws

A clipped test uses the original wall signals. The redraw conditions on
the anchor, an optional set of links and precisely the previously sampled
walls. The conditional first and second moments of the positive shortfall
give a failure bound without a density comparison. A second comparison
retains the change in the mean of the clipped test under conditioning.

The excess exponential moment on low fields is charged to excursions.
The resulting threshold is constant for all five passes. Small anchors can also
be absorbed. The last integrals require a sustained increase of acceptance
under conditioning. Their absolute bound is open.
-/

namespace Aperanton.WilsonFresh4D
open Aperanton.WilsonBandFloor4D (centered_failure)
open Aperanton.WilsonBandCharge4D
open Aperanton.WilsonReturnBand4D (Reads FreeShell haar_formula joined_free held_free)
open Aperanton.WilsonRingLoss4D (signal_zero)
open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual loss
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

def accept (x y : ℝ) := min 1 (max 0 (2*x*y - x^2))

theorem accept_bounds (x y : ℝ) : accept x y ∈ I₁ :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem accept_ct {P : Type} [TopologicalSpace P] {x y : P → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun V ↦ accept (x V) (y V)) :=
  continuous_const.min (continuous_const.max
    (((continuous_const.mul hx).mul hy).sub (hx.pow 2)))

def checkWall (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A B : Finset L) (V : Ω) :=
  accept (wallSignal β t Y u A V) (wallSignal β t Y u B V)

def chance (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A B H : Finset L) (V : Ω) :=
  1 - redraw β t Y H u (checkWall β t Y u A B) V

set_option maxHeartbeats 700000 in
-- Compare the two observables on the same fastened fiber.
/-- Freezing the anchor changes no centers, even when H intersects B. -/
theorem frozen (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) {A H : Finset L}
    (ha : A ⊆ H) (B : Finset L) (V : Ω) :
    let x := wallSignal β t Y u A V
    chance β t Y u A B H V = 1 - average β t Y (fasten H u V)
      (fun U ↦ accept x (wallSignal β t Y u B U)) := by
  intro x
  have s : shiftOn (fasten H u V) Y Y 0 := fun _ ↦ (add_zero _).symm
  unfold chance redraw
  refine congrArg (fun z : ℝ ↦ 1 - z) ?_
  apply s.test
  intro U
  simp only [checkWall,signal_fixed β t Y u ha u V U,x]

/-- The unconditional lower bound loses exactly a signed change of test
mean. There is no independence hypothesis on the two walls. -/
theorem mean_comparison (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {A H : Finset L} (ha : A ⊆ H) (B : Finset L) (V : Ω) :
    let x := wallSignal β t Y u A V
    let f := fun U ↦ accept x (wallSignal β t Y u B U)
    let drift := average β t Y (fasten H u V) f - average β t Y u f
    x^2 ≤ (x^2 + 4 * wallEnergy β t Y u B) * (chance β t Y u A B H V + drift) := by
  intro x f drift
  have cf : Continuous f := accept_ct continuous_const (wallSignal_cont β t hc u B)
  have hh := centered_failure β t hc u B x cf (fun U ↦ (accept_bounds _ _).2)
    (fun U h ↦ sub_pos.mp ((lt_max_iff.mp (lt_min_iff.mp h).2).resolve_left (lt_irrefl _)))
  rw [avg_sub β t hc u (f := fun _ ↦ 1) continuous_const cf,
    mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hh
  rw [frozen β t Y u ha]
  unfold drift
  change _ ≤ _ * (1 - average β t Y (fasten H u V) f + _)
  rw [sub_add_sub_cancel]
  exact hh

/-- Under the actual conditional law the squared mean positive
shortfall is bounded by its second moment times the failure chance.
This version needs neither a density ratio nor a centering correction. -/
theorem half_failure (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {A H : Finset L} (ha : A ⊆ H) (B : Finset L) (V : Ω) :
    let x := wallSignal β t Y u A V
    let D := fun U ↦ max 0 (x^2 - 2*x*wallSignal β t Y u B U)
    let v := fasten H u V
    0 ≤ chance β t Y u A B H V ∧
    average β t Y v D ^ 2 ≤ chance β t Y u A B H V * average β t Y v (fun U ↦ D U ^ 2) := by
  intro x D v
  let y := wallSignal β t Y u B
  let f := fun U ↦ accept x (y U)
  let P := chance β t Y u A B H V
  let a := average β t Y v D
  let b := average β t Y v (fun U ↦ D U ^ 2)
  have cy : Continuous y := wallSignal_cont β t hc u B
  have cf : Continuous f := accept_ct continuous_const cy
  have cd : Continuous D :=
    continuous_const.max (continuous_const.sub (continuous_const.mul cy))
  have he : P = 1 - average β t Y v f := frozen β t Y u ha B V
  have hn : 0 ≤ P := by
    rw [he,sub_nonneg]
    exact (ordered_mean β t hc v cf (g := fun _ ↦ 1) continuous_const
      (fun U ↦ (accept_bounds _ _).2)).trans_eq
      (mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl))
  have dual (s r : ℝ) : 2*s*r*a ≤ s^2*b + r^2*P := by
    have h (U) : 2*s*r * D U ≤ s^2 * D U^2 + r^2 * (1 - f U) := by
      rcases le_total (2*x*y U) (x^2) with h|h
      · have hf : f U = 0 := by
          unfold f accept
          rw [max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]
        rw [hf]
        linarith only [sq_nonneg (s*D U - r)]
      have hd : D U = 0 := max_eq_left (sub_nonpos.mpr h)
      rw [hd,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (accept_bounds _ _).2)
    have hh := ordered_mean β t hc v (f := fun U ↦ 2*s*r * D U)
      (g := fun U ↦ s^2 * D U^2 + r^2 * (1 - f U))
      (continuous_const.mul cd)
      ((continuous_const.mul (cd.pow 2)).add (continuous_const.mul (continuous_const.sub cf))) h
    erw [expectation_scale β t hc v cd,mean_linear β t hc v (cd.pow 2)
      (continuous_const.sub cf),avg_sub β t hc v (f := fun _ ↦ 1) continuous_const cf,
      mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at hh
    rw [he]
    exact hh
  refine ⟨hn,?_⟩
  change a^2 ≤ P*b
  rcases hn.eq_or_lt with he'|hp
  · have h := dual a (b/2+1)
    rw [← he',zero_mul]
    rw [← he'] at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ hp
  linarith only [dual P a]

theorem accept_of_margin {x y : ℝ} (h : 2 ≤ x ^ 2 - 4 * (y - x) ^ 2) :
    accept x y = 1 := by
  apply min_eq_left
  exact le_max_of_le_right (by linarith only [h,sq_nonneg (x-2*y)])

/-- Direct comparison with the original band experiment, including
the fixed final wall and the two normalized likelihoods. -/
theorem band_chance (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (e a i : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (V : Ω) :
    chance β t Y u (T a) (T (a+(i+1))) (seen T e (a+i)) V ≤
      loss β t Y u (fun j ↦ seen T e (a+j)) (passTest β t w p l Y u T a) i V := by
  refine sub_le_sub_left (ordered_mean β t hc (fasten (seen T e (a+i)) u V)
    (f := passTest β t w p l Y u T a i) (g := checkWall β t Y u (T a) (T (a+(i+1))))
    (passTest_ct β w p l hc u T a i continuous_const continuous_id')
    (accept_ct (wallSignal_cont β t hc u _) (wallSignal_cont β t hc u _)) ?_) 1
  intro U
  by_cases h : 0 < passTest β t w p l Y u T a i U
  · let x := wallSignal β t Y u (T a) U
    let B := T (a+(i+1))
    let y := wallSignal β t Y u B U
    let r := fun s ↦ rootRatio β t s Y u B U
    let z := max 1 (r (t + lag w p)) + max 1 (r (t - lag w p))
    have hz : 2 ≤ z := by
      unfold z
      linarith only [le_max_left (1:ℝ) (r (t + lag w p)),le_max_left (1:ℝ) (r (t - lag w p))]
    have hh : 3 ≤ 48/w * z := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hw]
      linarith only [hz,hw']
    have he : 0 < 1 + (p * (x^2 - 4 * (y-x)^2) - l/w - 48/w * z) :=
      (lt_max_iff.mp (lt_min_iff.mp h).2).resolve_left (lt_irrefl _)
    have hm : 2 ≤ x^2 - 4*(y-x)^2 := by
      by_contra! hn
      linarith only [he,hh,div_nonneg hl hw.le,mul_le_mul_of_nonneg_left hn.le hp.1,hp.2]
    change _ ≤ accept x y
    rw [accept_of_margin hm]
    exact min_le_left _ _
  exact (le_of_not_gt h).trans (accept_bounds _ _).1

/-- Index zero is the anchor. Indices past the block are clipped.
The order may skip walls, repeat them or run backwards. -/
def sampled (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) :=
  T (a + min k (ρ i))

def record (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) :=
  (T a ∪ B) ∪ (Finset.range i).biUnion (sampled T a k ρ)

omit [NeZero M] in
theorem record_mono (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {i j : ℕ} (h : i ≤ j) : record T a k B ρ i ⊆ record T a k B ρ j := by
  intro l hl
  rcases Finset.mem_union.mp hl with h₁|h₁
  · exact Finset.mem_union_left _ h₁
  obtain ⟨r,hr,he⟩ := Finset.mem_biUnion.mp h₁
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) h),he⟩)

def risk (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :=
  ∑ i ∈ Finset.range k, chance β t Y u (T a) (sampled T a k ρ i) (record T a k B ρ i) V

theorem risk_regular (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    regular (fun t ↦ risk β t Y u T a k B ρ) := by
  unfold regular risk
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.sub ?_
  exact regular_read β hc u _ (f := fun t ↦ checkWall β t Y u (T a) (sampled T a k ρ i))
    (accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd))

def rest (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :=
  let U := low β t w p l Y u T R e a k V
  max 0 (U - 5/4 * U * (Real.exp (risk β t Y u T a k B ρ V) - 1))

theorem rest_support (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) {R : ℕ} (hr : 0 < R) (e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {V : Ω} (h : 0 < rest β t w p l Y u T R e a k B ρ V) :
    0 < unpaid β t w p l Y u T e a k V ∧
    bandLoss β t w p l Y u T e a k V < 6 * Real.log R ∧
    risk β t Y u T a k B ρ V < Real.log (9/5) := by
  let U := low β t w p l Y u T R e a k V
  let X := risk β t Y u T a k B ρ V
  have he : 0 < U - 5/4 * U * (Real.exp X - 1) :=
    (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hu : 0 < U := lt_of_le_of_ne (le_max_left _ _) (by
    intro eq
    rw [← eq] at he
    norm_num at he)
  obtain ⟨h₁,h₂⟩ := low_support β t w p l Y u T hr e a k hu
  refine ⟨h₁,h₂,?_⟩
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0:ℝ) < 9/5)]
  apply lt_of_mul_lt_mul_left _ hu.le
  change U * Real.exp X < _
  linarith only [he]

theorem low_le (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁)
    (hl : 0 ≤ l) (V : Ω) :
    low β t w p l Y u T R e a k V ≤
      p * max 0 (common (pathAt β t Y u T a V) k - 2) := by
  let U := unpaid β t w p l Y u T e a k V
  let C := common (pathAt β t Y u T a V) k
  let A := allowance β t w p Y u T e V
  have hn : 0 ≤ U := le_max_left _ _
  have hh : 2 ≤ A := by
    unfold A allowance
    rw [div_mul_eq_mul_div,le_div_iff₀ hw]
    linarith only [hw', show 1 ≤ likelihoodMax β t (t+lag w p) Y u T e V from recordMax_one _ _,
      show 1 ≤ likelihoodMax β t (t-lag w p) Y u T e V from recordMax_one _ _]
  have hu : U ≤ p * max 0 (C-2) := by
    have hp' := mul_nonneg hp.1 (le_max_left (0:ℝ) (C-2))
    refine max_le hp' (sub_le_iff_le_add.mpr (max_le (by linarith only [hp',hh]) ?_))
    change p*C - l/w ≤ _
    linarith only [hh,hp.2,div_nonneg hl hw.le,
      mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (C-2)) hp.1]
  exact max_le (hn.trans hu) ((sub_le_self _ (div_nonneg
    (mul_nonneg hn (Real.exp_pos _).le) (by positivity))).trans hu)

/-- A pointwise comparison with the entire excursion, independent
of the number of sampled walls. -/
theorem pay_path (F : ℕ → ℝ) (k : ℕ) (ρ : ℕ → ℕ) {p U X : ℝ} (hp : 0 ≤ p)
    (hn : 0 ≤ U) (hu : U ≤ p * max 0 (common F k - 2)) (hx : 0 ≤ X) :
    let G₀ := p * max 0 (F 0 ^ 2 - 2)
    let P := ∏ i ∈ Finset.range k, accept (F 0) (F (min k (ρ i)))
    2 * (U - max 0 (U - 5/4 * U * (Real.exp X - 1))) ≤
      5/2 * (G₀ * (Real.exp X * P) - G₀) + p * tariff F k := by
  intro G₀ P
  have hg : 0 ≤ G₀ := mul_nonneg hp (le_max_left _ _)
  have ht : 0 ≤ excursion F k := by unfold excursion; positivity
  by_cases h : 2 < common F k
  · have he : 2 < F 0 ^ 2 - 4 * excursion F k :=
      (lt_max_iff.mp h).resolve_left (by norm_num)
    have ep : P = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact accept_of_margin (by
        linarith only [he,excursion_ge F (min_le_left k (ρ i))])
    have hu' : U ≤ G₀ := by
      refine hu.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hp)
      exact sub_le_sub (max_le (sq_nonneg _) (sub_le_self _ (by positivity))) le_rfl
    have hh := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))
    rw [ep,mul_one]
    unfold tariff
    linarith only [hh,mul_nonneg hp ht,le_max_right (0:ℝ) (U - 5/4 * U * (Real.exp X - 1))]
  have hc : common F k ≤ 2 := le_of_not_gt h
  rw [max_eq_left (sub_nonpos.mpr hc),mul_zero] at hu
  have h₁ : G₀ ≤ p * (4 * excursion F k) := by
    refine mul_le_mul_of_nonneg_left (max_le (by positivity) ?_) hp
    linarith only [(le_max_right _ _).trans hc]
  have h₂ : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ (accept_bounds _ _).1
  rw [le_antisymm hu hn]
  unfold tariff
  linarith only [h₁,mul_nonneg hg (mul_nonneg (Real.exp_pos X).le h₂),
    le_max_left (0:ℝ) (0 - 5/4 * 0 * (Real.exp X - 1))]

theorem low_regular (β w p l : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) :
    regular (fun t ↦ low β t w p l Y u T R e a k) := by
  have ca : regular (fun t ↦ unpaid β t w p l Y u T e a k) :=
    unpaid_ct β w p l hc u T e a k (continuous_subtype_val.comp continuous_fst) continuous_snd
  have cb := bandLoss_regular β w p l hc u T e a k
  unfold regular at *
  exact continuous_const.max (ca.sub ((ca.mul cb.rexp).div_const _))

theorem risk_nonneg (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :
    0 ≤ risk β t Y u T a k B ρ V :=
  Finset.sum_nonneg fun i _ ↦ (half_failure β t hc u
    (A := T a) (H := record T a k B ρ i)
    (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)) _ V).1

set_option maxHeartbeats 1200000 in
-- Use the same tilt and pin in every factor, including the final tariff.
theorem rest_cost (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l)
    (cu : Continuous (low β t w p l Y u T R e a k))
    (cr : Continuous (rest β t w p l Y u T R e a k B ρ)) :
    2 * (average β t Y u (low β t w p l Y u T R e a k) -
      average β t Y u (rest β t w p l Y u T R e a k B ρ)) ≤
      p * tariffAt β t Y u T a k := by
  let A := record T a k B ρ
  let f := fun i ↦ checkWall β t Y u (T a) (sampled T a k ρ i)
  let F := fun V ↦ p * max 0 (wallSignal β t Y u (T a) V ^ 2 - 2)
  let G₀ := loss β t Y u A f
  let H := fun V ↦ F V * ∏ i ∈ Finset.range k, (Real.exp (G₀ i V) * f i V)
  let C := fun V ↦ tariff (pathAt β t Y u T a V) k
  have cx (i) := wallSignal_cont β t hc u (T (a+i))
  have cF : Continuous F :=
    continuous_const.mul (continuous_const.max (((cx 0).pow 2).sub continuous_const))
  have cf (i) : Continuous (f i) := accept_ct (cx 0) (cx _)
  have cg (i) : Continuous (G₀ i) := loss_ct β t hc u A i (cf i)
  have ch : Continuous H := cF.mul (continuous_finsetProd _ fun i _ ↦ (cg i).rexp.mul (cf i))
  have cc : Continuous C := continuous_const.mul
    (excursion_ct (F := fun i ↦ wallSignal β t Y u (T (a+i))) cx k)
  have hn (i V) : 0 ≤ f i V := (accept_bounds _ _).1
  have ha (j) : T a ⊆ A j := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hh (i j : ℕ) (hi : i < j) (U V : Ω) :
      f i (fill (fasten (A j) u U) V) = f i U := by
    have hb : sampled T a k ρ i ⊆ A j := fun _ h ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,h⟩)
    simp only [f,checkWall,signal_fixed β t Y u (ha j) u U V,signal_fixed β t Y u hb u U V]
  have hb : average β t Y u H ≤ average β t Y u F :=
    trials β t hc u (A := A) (fun _ _ h ↦ record_mono T a k B ρ h)
      cF (fun V ↦ mul_nonneg hp.1 (le_max_left _ _))
      (fun j U V ↦ by simp only [F,signal_fixed β t Y u (ha j) u U V]) cf hn hh k
  have hz := ordered_mean β t hc u
    (f := fun V ↦ 2 * (low β t w p l Y u T R e a k V - rest β t w p l Y u T R e a k B ρ V))
    (g := fun V ↦ 5/2 * (H V - F V) + p * C V) (continuous_const.mul (cu.sub cr))
    ((continuous_const.mul (ch.sub cF)).add (continuous_const.mul cc)) (fun V ↦ by
      unfold H
      rw [Finset.prod_mul_distrib,← Real.exp_sum]
      exact pay_path (pathAt β t Y u T a V) k ρ hp.1 (le_max_left _ _)
        (low_le β t Y u T R e a k hw hw' hp hl V) (risk_nonneg β t hc u T a k B ρ V))
  erw [expectation_scale β t hc u (cu.sub cr),avg_sub β t hc u cu cr,
    mean_linear β t hc u (ch.sub cF) cc,
    avg_sub β t hc u ch cF] at hz
  change _ ≤ p * average β t Y u C
  exact hz.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) (sub_nonpos.mpr hb)))

def restSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (rest β s w p L₀ Y u T R e a k B ρ)) t

set_option maxHeartbeats 1000000 in
-- Restrict the three observables to one common time mask.
theorem slice_charge (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) :
    let D := lowSlice β Y u T S w p l R e a k
    let Z := restSlice β Y u T S w p l R e a k B ρ
    0 ≤ Z ∧ Z ≤ D ∧ 2 * (D-Z) ≤ p * tariffSlice β Y u T S w a k := by
  let U := fun t ↦ low β t w p l Y u T R e a k
  let Z := fun t ↦ rest β t w p l Y u T R e a k B ρ
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let W := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  have ca : regular U := low_regular β w p l hc u T R e a k
  have cb := risk_regular β hc u T a k B ρ
  unfold regular at ca cb
  have cc : Continuous (fun z : I₁ × Ω ↦ Z z.1 z.2) :=
    continuous_const.max (ca.sub ((continuous_const.mul ca).mul (cb.rexp.sub continuous_const)))
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have hwc : IntervalIntegrable W volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (tariff_time β hc u T a k))
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 w) :
      0 ≤ test Z t ∧ test Z t ≤ test U t ∧ 2 * (test U t - test Z t) ≤ p * W t := by
    by_cases h : t ∈ S
    · simp only [test,W,Set.indicator_of_mem h]
      let s : I₁ := ⟨t,ht.1,ht.2.trans hw'⟩
      have ce : Continuous (fun V : Ω ↦ (s,V)) := continuous_const.prodMk continuous_id'
      have cu := ca.comp ce
      have cZ := cc.comp ce
      change Continuous (U t) at cu
      change Continuous (Z t) at cZ
      have hn (V) : 0 ≤ U t V := le_max_left _ _
      have h₁ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cZ
        (fun V ↦ le_max_left _ _)
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h₁
      have h₂ := ordered_mean β t hc u cZ cu (fun V ↦ max_le (hn V)
        (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hn V)) (sub_nonneg.mpr
          (Real.one_le_exp_iff.mpr (risk_nonneg β t hc u T a k B ρ V))))))
      exact ⟨h₁,h₂,rest_cost β t hc u T R e a k B ρ hw hw' hp hl cu cZ⟩
    simp [test,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test Z t) ∧
    (∫ t in (0:ℝ)..w, test Z t) ≤ (∫ t in (0:ℝ)..w, test U t) ∧
    2 * ((∫ t in (0:ℝ)..w, test U t) - (∫ t in (0:ℝ)..w, test Z t)) ≤
      p * (∫ t in (0:ℝ)..w, W t)
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_mono_on hw.le (it Z cc) (it U ca) (fun t h ↦ (hh t h).2.1),?_⟩
  rw [← intervalIntegral.integral_sub (it U ca) (it Z cc),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it U ca).sub (it Z cc)).const_mul _)
    (hwc.const_mul _) (fun t h ↦ (hh t h).2.2)

def restTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ restSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k
      (B i j) (ρ i j)) (rounds R)

theorem five_charge (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hp : 0 ≤ z)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    let F := lowTotal β q R Y u T D J z
    let Z := restTotal β q R Y u T D J z B ρ
    0 ≤ Z ∧ Z ≤ F ∧ 2 * (F-Z) ≤ paid β q R Y u T D J := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ lowSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let Z := fun i j ↦ restSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let E := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) :
      0 ≤ Z i j ∧ Z i j ≤ F i j ∧ 2 * (F i j - Z i j) ≤ q^i * E i j := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact slice_charge β hc u T hs R (4*D+J) (i*D+j*k) k (B i j) (ρ i j)
      hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
      (l := floorAt z j) (by unfold floorAt; positivity)
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change 0 ≤ (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∧
    (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ≤
      (∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) ∧
    2 * ((∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) -
      (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R))) ≤
      ∑ i ∈ Finset.range 5, q^i * blocks (E i) (rounds R)
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (hn _) (hh i j).1,Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hh i j).2.1 (hn j),?_⟩
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [blocks,blocks,blocks,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub,mul_left_comm,mul_left_comm (q^i)]
  exact mul_le_mul_of_nonneg_left (hh i j).2.2 (hn j)

theorem base_nonneg (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q : ℝ} (hq : 0 ≤ q) (R D J : ℕ) (ha : 0 < cutoff β q R) :
    0 ≤ residual β q R Y u T D J := by
  unfold WilsonFourShell4D.residual
  dsimp only
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hq i)
    (intervalIntegral.integral_nonneg (by split <;> first | exact ha.le | norm_num) ?_)
  intro t _
  exact Set.indicator_nonneg (fun _ _ ↦ wall_nonneg β _ hc u _) t

/-- One scale for every index, using the same masked-law integrands
that already occur in the comparison of five passes. -/
def envelope (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) :=
  2 * commonAt β t Y u T a k + tariffAt β t Y u T a k

theorem energy_envelope (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a : ℕ) {k i : ℕ} (hi : i ≤ k) :
    wallEnergy β t Y u (T (a+i)) ≤ envelope β t Y u T a k := by
  have hc' (j) := wallSignal_cont β t hc u (T (a+j))
  let C := fun V ↦ common (pathAt β t Y u T a V) k
  let E := fun V ↦ tariff (pathAt β t Y u T a V) k
  have cc : Continuous C := common_ct (F := fun j ↦ wallSignal β t Y u (T (a+j))) hc' k
  have ce : Continuous E := continuous_const.mul
    (excursion_ct (F := fun j ↦ wallSignal β t Y u (T (a+j))) hc' k)
  have h := ordered_mean β t hc u ((hc' i).pow 2) (g := fun V ↦ 2 * C V + E V)
    ((continuous_const.mul cc).add ce) (fun V ↦ by
      let F := pathAt β t Y u T a V
      change F i ^ 2 ≤ 2 * common F k + 10 * excursion F k
      have hh : F 0 ^ 2 - 4 * excursion F k ≤ common F k := le_max_right _ _
      linarith only [hh,excursion_ge F hi,sq_nonneg (F i - 2 * F 0)])
  erw [expectation_add β t hc u (continuous_const.mul cc) ce, expectation_scale β t hc u cc] at h
  exact h

def bias (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :=
  max 0 (rest β t w p l Y u T R e a k B ρ V - p * envelope β t Y u T a k / 16)

/-- Signed change of acceptance probability from the global law to
the actual conditional one, with the same numerical anchor in both. -/
def advantage (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A D H : Finset L) (V : Ω) :=
  let x := wallSignal β t Y u A V
  let f := fun U ↦ accept x (wallSignal β t Y u D U)
  average β t Y (fasten H u V) f - average β t Y u f

theorem trial_bias (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {A H : Finset L} (ha : A ⊆ H) (D : Finset L) (V : Ω)
    (hb : wallEnergy β t Y u D < 16 * wallSignal β t Y u A V ^ 2) :
    1/65 < chance β t Y u A D H V + advantage β t Y u A D H V := by
  let x := wallSignal β t Y u A V
  let W := wallEnergy β t Y u D
  have hn : 0 ≤ W := wall_nonneg β t hc u D
  change W < 16 * x ^ 2 at hb
  have hp : 0 < x ^ 2 + 4 * W := by linarith only [hn,hb]
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_lt_of_le ?_ (mean_comparison β t hc u ha D V)
  change (x ^ 2 + 4 * W) * _ < x ^ 2
  linarith only [hb]

set_option maxHeartbeats 900000 in
-- A fixed numerical lower bound on the mean signed drift over a block.
/-- This conclusion is necessary on every field in the final integrals.
No pointwise persistence statement is inferred from a second moment. -/
theorem bias_support (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {R : ℕ} (hr : 0 < R) (e a : ℕ) {k : ℕ} (hk : 130 ≤ k)
    (B : Finset L) (ρ : ℕ → ℕ) {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : p ∈ I₁) (hl : 0 ≤ l) {V : Ω} (h : 0 < bias β t w p l Y u T R e a k B ρ V) :
    0 < unpaid β t w p l Y u T e a k V ∧
    bandLoss β t w p l Y u T e a k V < 6 * Real.log R ∧
    risk β t Y u T a k B ρ V < Real.log (9/5) ∧
    envelope β t Y u T a k < 16 * wallSignal β t Y u (T a) V ^ 2 ∧
    (k:ℝ) / 130 < ∑ i ∈ Finset.range k,
      advantage β t Y u (T a) (sampled T a k ρ i) (record T a k B ρ i) V := by
  let x := wallSignal β t Y u (T a) V
  let C := envelope β t Y u T a k
  let U := low β t w p l Y u T R e a k V
  let Z := rest β t w p l Y u T R e a k B ρ V
  have hn : 0 ≤ C := (wall_nonneg β t hc u _).trans
    (energy_envelope β t hc u T a (Nat.zero_le k))
  have he : p * C / 16 < Z := sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have hz : 0 < Z := lt_of_le_of_lt (div_nonneg (mul_nonneg hp.1 hn) (by norm_num)) he
  obtain ⟨hu,hb,hrisk⟩ := rest_support β t w p l Y u T hr e a k B ρ hz
  have h₁ : Z ≤ U := by
    have hU : 0 ≤ U := le_max_left _ _
    exact max_le hU (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hU)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (risk_nonneg β t hc u T a k B ρ V)))))
  have h₂ : U ≤ p * x ^ 2 := by
    refine (low_le β t Y u T R e a k hw hw' hp hl V).trans (mul_le_mul_of_nonneg_left
      (max_le (sq_nonneg _) ?_) hp.1)
    have hh : 0 ≤ excursion (pathAt β t Y u T a V) k := by unfold excursion; positivity
    exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans
      (max_le (sq_nonneg _) (sub_le_self _ (by positivity)))
  have hc₀ : C < 16 * x ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hp.1
    linarith only [he,h₁,h₂]
  refine ⟨hu,hb,hrisk,hc₀,?_⟩
  let P := fun i ↦ chance β t Y u (T a) (sampled T a k ρ i) (record T a k B ρ i) V
  let D := fun i ↦ advantage β t Y u (T a) (sampled T a k ρ i) (record T a k B ρ i) V
  have hh (i : ℕ) : 1/65 ≤ P i + D i :=
    (trial_bias β t hc u (A := T a) (H := record T a k B ρ i)
      (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)) (sampled T a k ρ i) V
      ((energy_envelope β t hc u T a (min_le_left k (ρ i))).trans_lt hc₀)).le
  have hs := Finset.sum_le_sum (s := Finset.range k) (fun i _ ↦ hh i)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib] at hs
  change (∑ i ∈ Finset.range k, P i) < _ at hrisk
  change (k:ℝ) / 130 < ∑ i ∈ Finset.range k, D i
  linarith only [hs,hrisk,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/5),
    (show (130:ℝ) ≤ k by exact_mod_cast hk)]

def biasSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (bias β s w p L₀ Y u T R e a k B ρ)) t

theorem envelope_ct (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) :
    Continuous (fun s : I₁ ↦ envelope β s Y u T a k) := by
  have hf (i : ℕ) : Continuous (fun z : I₁ × Ω ↦ wallSignal β z.1 Y u (T (a+i)) z.2) :=
    signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
  have h₁ := fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ common (pathAt β t Y u T a V) k)
    (common_ct (F := fun i (z : I₁ × Ω) ↦ wallSignal β z.1 Y u (T (a+i)) z.2) hf k)
  have h₂ := fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ tariff (pathAt β t Y u T a V) k)
    (continuous_const.mul (excursion_ct
      (F := fun i (z : I₁ × Ω) ↦ wallSignal β z.1 Y u (T (a+i)) z.2) hf k))
  exact (continuous_const.mul h₁).add h₂

theorem slice_bias (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) :
    let Q := restSlice β Y u T S w p l R e a k B ρ
    let P := biasSlice β Y u T S w p l R e a k B ρ
    0 ≤ P ∧ P ≤ Q ∧ 16 * (Q-P) ≤
      p * (2 * commonSlice β Y u T S w a k + tariffSlice β Y u T S w a k) := by
  let U := fun t ↦ low β t w p l Y u T R e a k
  let Z := fun t ↦ rest β t w p l Y u T R e a k B ρ
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let W := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  let P := fun t ↦ bias β t w p l Y u T R e a k B ρ
  let D := S.indicator (fun t ↦ commonAt β t Y u T a k)
  have ca : regular U := low_regular β w p l hc u T R e a k
  have cb := risk_regular β hc u T a k B ρ
  unfold regular at ca cb
  have cc : Continuous (fun z : I₁ × Ω ↦ Z z.1 z.2) :=
    continuous_const.max (ca.sub ((continuous_const.mul ca).mul (cb.rexp.sub continuous_const)))
  have cp : Continuous (fun z : I₁ × Ω ↦ P z.1 z.2) :=
    continuous_const.max (cc.sub ((continuous_const.mul
      ((envelope_ct β hc u T a k).comp continuous_fst)).div_const _))
  have it (g : ℝ → Ω → ℝ) (cg : Continuous (fun z : I₁ × Ω ↦ g z.1 z.2)) :
      IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  have hwc : IntervalIntegrable W volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (tariff_time β hc u T a k))
  have hd : IntervalIntegrable D volume 0 w :=
    restrict_time le_rfl hw.le hw' (masked hs (common_time β hc u T a k))
  have hh (t : ℝ) (ht : t ∈ Set.Icc 0 w) :
      0 ≤ test P t ∧ test P t ≤ test Z t ∧
      16 * (test Z t - test P t) ≤ p * (2 * D t + W t) := by
    by_cases h : t ∈ S
    · simp only [test,D,W,Set.indicator_of_mem h]
      let s : I₁ := ⟨t,ht.1,ht.2.trans hw'⟩
      have ce : Continuous (fun V : Ω ↦ (s,V)) := continuous_const.prodMk continuous_id'
      have cP := cp.comp ce
      have cZ := cc.comp ce
      change Continuous (P t) at cP
      change Continuous (Z t) at cZ
      let C := p * envelope β t Y u T a k
      have hn : 0 ≤ C := mul_nonneg hp.1 ((wall_nonneg β t hc u _).trans
        (energy_envelope β t hc u T a (Nat.zero_le k)))
      have h₁ := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cP
        (fun V ↦ le_max_left _ _)
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at h₁
      have h₂ := ordered_mean β t hc u cP cZ (fun V ↦ max_le (le_max_left _ _)
        (sub_le_self _ (div_nonneg hn (by norm_num))))
      have h₃ := ordered_mean β t hc u (f := fun V ↦ Z t V - P t V) (g := fun _ ↦ C/16)
        (cZ.sub cP) continuous_const (fun V ↦ sub_le_comm.mpr (le_max_right _ _))
      rw [avg_sub β t hc u cZ cP,
        mean_on_fiber β t hc u (fun _ ↦ C/16) (C/16) (fun _ ↦ rfl)] at h₃
      refine ⟨h₁,h₂,?_⟩
      rw [mul_comm]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mp h₃
    simp [test,D,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test P t) ∧
    (∫ t in (0:ℝ)..w, test P t) ≤ (∫ t in (0:ℝ)..w, test Z t) ∧
    16 * ((∫ t in (0:ℝ)..w, test Z t) - (∫ t in (0:ℝ)..w, test P t)) ≤
      p * (2 * (∫ t in (0:ℝ)..w, D t) + (∫ t in (0:ℝ)..w, W t))
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_mono_on hw.le (it P cp) (it Z cc) (fun t h ↦ (hh t h).2.1),?_⟩
  rw [← intervalIntegral.integral_sub (it Z cc) (it P cp),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hd.const_mul 2) hwc,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it Z cc).sub (it P cp)).const_mul _)
    (((hd.const_mul _).add hwc).const_mul _) (fun t h ↦ (hh t h).2.2)

def biasTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ biasSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k
      (B i j) (ρ i j)) (rounds R)

theorem five_bias (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (B : ℕ → ℕ → Finset L) (ρ : ℕ → ℕ → ℕ → ℕ) :
    let F := restTotal β q R Y u T D J z B ρ
    let Z := biasTotal β q R Y u T D J z B ρ
    0 ≤ Z ∧ Z ≤ F ∧ 16 * (F-Z) ≤
      2 * kept β q R Y u T D J + paid β q R Y u T D J := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ restSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let Z := fun i j ↦ biasSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
    (B i j) (ρ i j)
  let C := fun i j ↦ commonSlice β Y u T S (w i) (i*D+j*k) k
  let E := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) :
      0 ≤ Z i j ∧ Z i j ≤ F i j ∧ 16 * (F i j - Z i j) ≤ q^i * (2 * C i j + E i j) := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact slice_bias β hc u T hs R (4*D+J) (i*D+j*k) k (B i j) (ρ i j)
      hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
      (l := floorAt z j)
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change 0 ≤ (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∧
    (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ≤
      (∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) ∧
    16 * ((∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) -
      (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R))) ≤
      2 * (∑ i ∈ Finset.range 5, q^i * blocks (C i) (rounds R)) +
        ∑ i ∈ Finset.range 5, q^i * blocks (E i) (rounds R)
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (hn _) (hh i j).1,Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hh i j).2.1 (hn j),?_⟩
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hh' := mul_le_mul_of_nonneg_left (hh i j).2.2 (hn j)
  linarith only [hh']

/-- A record containing the anchor cannot in general center the next
signal conditionally. It retains at least the full anchor energy. If the
record only uses walls up to the anchor, the excess is exactly zero. -/
def forecast (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (a j : ℕ) (H : Finset L) :=
  let x := wallSignal β t Y u (T a)
  let r := redraw β t Y H u (wallSignal β t Y u (T j))
  let d := average β t Y u (fun V ↦ (r V - x V)^2)
  0 ≤ d ∧ average β t Y u (fun V ↦ r V ^ 2) = wallEnergy β t Y u (T a) + d ∧
    (H ⊆ (Finset.range (a+1)).biUnion T → d = 0)

theorem history_forecast (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e a j : ℕ} (h : History β Y u T e)
    (ha : a ≤ j) (hj : j ≤ e) {H : Finset L} (hh : T a ⊆ H) :
    forecast β t Y u T a j H := by
  let x := wallSignal β t Y u (T a)
  let y := wallSignal β t Y u (T j)
  let r := redraw β t Y H u y
  have cx : Continuous x := wallSignal_cont β t hc u _
  have cy : Continuous y := wallSignal_cont β t hc u _
  have cr : Continuous r := redraw_cont β t hc cy H u
  have test (f : Ω → ℝ) (cf : Continuous f)
      (hf : ∀ U V, f (fill (fasten H u U) V) = f U)
      (hs : ∀ Z, (∀ i ≤ a, T i ⊆ Z) → ∀ U V, f (fill (fasten Z u U) V) = f U) :
      pairing β t Y u f r = pairing β t Y u f x := by
    obtain ⟨A,hA,eA⟩ := h a (ha.trans hj)
    obtain ⟨J,hJ,eJ⟩ := h j hj
    unfold r
    rw [pull β t hc u H cf cy hf]
    unfold y x
    rw [eA,eJ]
    exact (wall_test β t hc cf u J (hs J fun i hi ↦ hJ i (hi.trans ha))).symm.trans
      (wall_test β t hc cf u A (hs A hA))
  have eq := test x cx (signal_fixed β t Y u hh u)
    (fun Z hs ↦ signal_fixed β t Y u (hs a le_rfl) u)
  have hd := cross_square β t hc u cr cx
  change _ = _ + _ - 2 * pairing β t Y u x r at hd
  rw [eq] at hd
  have ex : pairing β t Y u x x = average β t Y u (fun V ↦ x V ^ 2) := by
    simp only [pairing,sq]
  rw [ex] at hd
  have hn := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const ((cr.sub cx).pow 2)
    (fun _ ↦ sq_nonneg _)
  rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at hn
  refine ⟨hn,?_,?_⟩
  · change average β t Y u (fun V ↦ r V ^ 2) = average β t Y u (fun V ↦ x V ^ 2) +
      average β t Y u (fun V ↦ (r V - x V)^2)
    linarith only [hd]
  intro hr
  have he := test r cr (fixed_read β t Y u H y) (by
    intro Z hs U V
    have hz : H ⊆ Z := by
      intro l hl
      obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp (hr hl)
      exact hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hi'
    exact earlier_read β t Y u hz y U V)
  rw [WilsonWallNeighborhood4D.flip β t Y u r x,eq,ex] at he
  have er : average β t Y u (fun V ↦ r V ^ 2) = average β t Y u (fun V ↦ x V ^ 2) := by
    simpa only [pairing,sq] using he
  exact hd.trans (by rw [er]; ring)

theorem both_forecasts (β t : ℝ) {R : ℕ} (hr : 128 ≤ R)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {a j : ℕ} (ha : a ≤ j) (hj : j ≤ R / 32) :
    let Y := source β R c b σ x
    (∀ H, joined x R a ⊆ H → forecast β t Y blank (joined x R) a j H) ∧
    ∀ i, ∀ u v : L → Option G, throughRadius (x i) (4 * R / 5) u →
      throughRadius (x i) (4 * R / 5) v → ∀ H, rim (x i) R a ⊆ H →
      forecast β t (mixed β Y u v) u (rim (x i) R) a j H := by
  intro Y
  refine ⟨fun _ h ↦ history_forecast β t (source_cont _ _ _ _ _ _)
    (joint_history β hr c b σ x sep) ha hj h,?_⟩
  intro i u v hu hv H hh
  let X := mixed β Y u v
  let Z := origin β R c (b i) (σ i) (x i) u v
  let T := rim (x i) R
  have hz : Continuous Z := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  obtain ⟨_,s⟩ := selected β (by omega : 4 ≤ R) c b σ x sep i hu v
  have he (d : ℕ) (U : Ω) :
      wallSignal β t X u (T d) (fill u U) = wallSignal β t Z u (T d) (fill u U) :=
    congrFun (shifted_path s β t hz (fun _ ↦ T d) 0 U) 0
  let r := fun W ↦ redraw β t W H u (wallSignal β t W u (T j))
  have hr' (U) : r X (fill u U) = r Z (fill u U) := shifted_read s β t H U (he j)
  have h₁ : average β t X u (fun V ↦ r X V ^ 2) = average β t Z u (fun V ↦ r Z V ^ 2) :=
    s.test β t fun U ↦ by simp only [hr']
  have h₂ : average β t X u (fun V ↦ (r X V - wallSignal β t X u (T a) V)^2) =
      average β t Z u (fun V ↦ (r Z V - wallSignal β t Z u (T a) V)^2) :=
    s.test β t fun U ↦ by simp only [hr',he]
  change forecast β t X u T a j H
  unfold forecast
  dsimp only
  unfold r at h₁ h₂
  rw [h₂,h₁,s.wall β t hz]
  exact history_forecast β t hz (held_history β hr c (b i) (σ i) (x i) hu hv) ha hj hh

set_option maxHeartbeats 3700000 in
-- Keep the arbitrary mixed sources and all time windows of physical_band.
/-- A fixed failure threshold simultaneously in the joint and all held
integrals. Each block may use different auxiliary links and different
orders of observation. Half the excursion tariff remains available. -/
theorem physical_half {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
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
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ max N 130 ≤ span R J ∧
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
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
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
    ordinaryBand β Y blank (joined x R) (4*D+J) ∧
    (∀ j, ordinaryBand β (X j) (u j) (rim (x j) R) (4*D+J)) ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n ∧
    ∀ (H₁ : ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₁ : ℕ → ℕ → ℕ → ℕ)
      (H₂ : Fin n → ℕ → ℕ → Finset (Link4D (cube4 M₂))) (ρ₂ : Fin n → ℕ → ℕ → ℕ → ℕ),
    let Q₁ := restTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let Q₂ := ∑ j, restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    let I₁' := biasTotal β q R Y blank (joined x R) D J (ε*n) H₁ ρ₁
    let I₂' := ∑ j, biasTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 2 * (L₁-Q₁) ≤ A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 2 * (L₂-Q₂) ≤ A₂ ∧
    L₁ + L₂ ≤ 2 * (Q₁ + Q₂) + (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/2 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n ∧
    0 ≤ I₁' ∧ I₁' ≤ Q₁ ∧ 0 ≤ I₂' ∧ I₂' ≤ Q₂ ∧
    5 * (L₁ + L₂) ≤ 16 * (I₁' + I₂') + (21120 + 249 * ε) * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_band (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c (max N 130) ε hε, h c (max N 130) 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm h₁ hp hx
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ I₁ := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  refine ⟨hm.1,hm.2.1,hJ,hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc'⟩ := hh u v hu hv E hE
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',?_⟩
  intro H₁ ρ₁ H₂ ρ₂ Q₁ Q₂ I₁' I₂'
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h₀ : 0 ≤ U := base_nonneg β hy blank (joined x R) hq.1 R D J hm.1
  have h₀' : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    base_nonneg β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _)
      (u j) (rim (x j) R) hq.1 R D J hm.1
  have hQ : 0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 2 * (L₁-Q₁) ≤ A₁ :=
    five_charge β hy blank (joined x R) hq (z := ε*n) (by positivity) R D J hm.1 hcut H₁ ρ₁
  have hP (j : Fin n) :
      let Q := restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      let L₀ := lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
      0 ≤ Q ∧ Q ≤ L₀ ∧ 2 * (L₀-Q) ≤ paid β q R (Z j) (u j) (rim (x j) R) D J := by
    have h := five_charge β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      hq hε.le R D J hm.1 hcut (H₂ j) (ρ₂ j)
    exact ⟨h.1,h.2.1,h.2.2.trans_eq
      (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2.2.1⟩
  have hQ' : 2 * (L₂-Q₂) ≤ A₂ := by
    unfold L₂ Q₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hP j).2.2
  refine ⟨hQ.1,hQ.2.1,hQ.2.2,Finset.sum_nonneg fun j _ ↦ (hP j).1,
    Finset.sum_le_sum fun j _ ↦ (hP j).2.1,hQ',?_,?_,?_,?_⟩
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ',h₀,h₀']
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ']
  · change B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n at hB
    linarith only [hB,hQ.2.2,hQ']
  have hj : 0 ≤ I₁' ∧ I₁' ≤ Q₁ ∧ 16 * (Q₁-I₁') ≤ 2 * G₁ + A₁ :=
    five_bias β hy blank (joined x R) (z := ε*n) hq R D J hm.1 hcut H₁ ρ₁
  let Gj := fun j ↦ kept β q R (Z j) (u j) (rim (x j) R) D J
  let Aj := fun j ↦ paid β q R (Z j) (u j) (rim (x j) R) D J
  let Hj := fun j ↦ high β q R (X j) (u j) (rim (x j) R) D J ε
  have hk (j : Fin n) :
      let Q := restTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      let I := biasTotal β q R (X j) (u j) (rim (x j) R) D J ε (H₂ j) (ρ₂ j)
      0 ≤ I ∧ I ≤ Q ∧ 16 * (Q-I) ≤ 2 * Gj j + Aj j ∧ Gj j ≤ Hj j + 10 * ε := by
    have h := five_bias β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      (z := ε) hq R D J hm.1 hcut (H₂ j) (ρ₂ j)
    have s := (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2
    refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_,?_⟩
    · rw [s.1,s.2.1]
    exact s.1.symm.trans_le (kept_high β q hm.1 hcut
      (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R) D J hε.le)
  refine ⟨hj.1,hj.2.1,Finset.sum_nonneg fun j _ ↦ (hk j).1,
    Finset.sum_le_sum fun j _ ↦ (hk j).2.1,?_⟩
  have hk' : 16 * (Q₂-I₂') ≤ 2 * G₂ + A₂ := by
    unfold Q₂ I₂' G₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (hk j).2.2.1
  have hg' : G₁ + G₂ ≤ H + 20 * ε * n := by
    have hl₁ := kept_high β q hm.1 hcut hy blank (joined x R) D J
      (show 0 ≤ ε * n by positivity)
    have hl₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hk j).2.2.2
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hl₂
    change G₁ ≤ _ at hl₁
    change G₂ ≤ (∑ j, Hj j) + _ at hl₂
    change _ ≤ high β q R Y blank (joined x R) D J (ε * n) + (∑ j, Hj j) + _
    linarith only [hl₁,hl₂]
  change H - F ∈ Set.Icc (0:ℝ) (1920 * n) at hprice
  change F - (L₁ + L₂) ∈ Set.Icc (0:ℝ) (ε * n) at hdiff
  change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
  linarith only [hQ.2.2,hQ',hj.2.2,hk',hg',hprice.2,hdiff.2,hU,h₀,h₀']

end
end Aperanton.WilsonFresh4D
