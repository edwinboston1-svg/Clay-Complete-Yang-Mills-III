import Aperanton.SignedCovarianceOfTheFirstWilsonFailure4D

/-!
# Conditional hazards after all previous Wilson wall tests

At a fixed anchor use the law reweighted by the entire preceding
product, with its own normalizer. The cost of simultaneous failure
is carried by the excursion tariff. A single charge works for every
order and every finite number of repeated tests on the block.
The contribution on fibers with high survival is still open.
-/

namespace Aperanton.WilsonSurvivorHazard4D
open Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D
open Aperanton.WilsonRingLoss4D (move_through)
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

def alive (β t : ℝ) (Y : Ω → ℝ) (v : L → Option G) (f : ℕ → Ω → ℝ) (i : ℕ) :=
  average β t Y v (prefixWeight f i)

def hazard (β t : ℝ) (Y : Ω → ℝ) (v : L → Option G) (f : ℕ → Ω → ℝ) (i : ℕ) :=
  average β t Y v (fun W ↦ prefixWeight f i W * (1 - f i W)) / alive β t Y v f i

theorem exact_hazard (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁) (i : ℕ) :
    let A := prefixWeight f i
    let s := alive β t Y v f
    let h := hazard β t Y v f i
    s (i+1) ∈ Set.Icc (0:ℝ) (s i) ∧ h ∈ I₁ ∧ s (i+1) = s i * (1-h) ∧
    (0 < s i → 0 < parent β v (fun V ↦ PinnedHeadTest4D.tilt Y t V * A V) ∧
      h = parent β v (fun V ↦ PinnedHeadTest4D.tilt Y t V * (A V * (1-f i V))) /
        parent β v (fun V ↦ PinnedHeadTest4D.tilt Y t V * A V)) := by
  intro A s h
  have ca : Continuous A := prefix_ct cf _
  have hb : prefixWeight f (i+1) = fun V ↦ A V * f i V :=
    funext fun _ ↦ Finset.prod_range_succ _ _
  have hn : 0 ≤ s (i+1) := (prefix_mean β t hc v cf hf _).1
  have hs : s (i+1) ≤ s i := by
    unfold s alive
    rw [hb]
    exact ordered_mean β t hc v (ca.mul (cf i)) ca fun V ↦
      mul_le_of_le_one_right (prefix_bounds hf i V).1 (hf i V).2
  have he : h = (s i - s (i+1)) / s i := by
    unfold h hazard s alive
    erw [hb,← avg_sub β t hc v ca (ca.mul (cf i))]
    refine congrArg (· / _) (congrArg (average β t Y v) ?_)
    funext V
    change A V * _ = A V - A V * f i V
    ring
  refine ⟨⟨hn,hs⟩,?_,?_,?_⟩
  · rw [he]
    exact ⟨div_nonneg (sub_nonneg.mpr hs) (hn.trans hs),
      div_le_one_of_le₀ (sub_le_self _ hn) (hn.trans hs)⟩
  · rw [he]
    rcases (hn.trans hs).eq_or_lt with hi|hi
    · rw [← hi,zero_mul]
      exact le_antisymm (hs.trans hi.ge) hn
    field_simp
    ring
  intro hi
  have hz := denominator_pos β t hc v
  have hp : 0 < parent β v (fun V ↦ PinnedHeadTest4D.tilt Y t V * A V) :=
    (div_pos_iff_of_pos_right hz).mp hi
  refine ⟨hp,?_⟩
  unfold h hazard alive average meanAt
  exact div_div_div_cancel_right₀ hz.ne' _ _

theorem survive (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁) (n : ℕ) :
    let S := alive β t Y v f
    let h := hazard β t Y v f
    S n = ∏ i ∈ Finset.range n, (1-h i) ∧
    S n ≤ Real.exp (-(∑ i ∈ Finset.range n, h i)) ∧
    (∀ i ≤ n, S n ≤ S i) := by
  intro S h
  have he (i) : S (i+1) = S i * (1-h i) := (exact_hazard β t hc v cf hf i).2.2.1
  have ha : Antitone S := antitone_nat_of_succ_le fun i ↦
    (exact_hazard β t hc v cf hf i).1.2
  have hp : S n = ∏ i ∈ Finset.range n, (1-h i) := by
    induction n with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      exact mean_on_fiber β t hc v _ _ fun _ ↦ by simp [prefixWeight]
    | succ n ih => rw [he,ih,Finset.prod_range_succ]
  refine ⟨hp,?_,fun _ hi ↦ ha hi⟩
  rw [hp,← Finset.sum_neg_distrib,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (exact_hazard β t hc v cf hf i).2.1.2)
    fun i _ ↦ by linarith only [Real.add_one_le_exp (-h i)]

theorem survivor_redraw (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) (i : ℕ) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let D := WilsonFresh4D.sampled T a k ρ i
    let H := record T a k B ρ i
    hazard β t Y v f i =
      average β t Y v (fun W ↦ prefixWeight f i W * chance β t Y u (T a) D H W) /
        alive β t Y v f i := by
  intro v f D H
  have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have he (W) : fasten H v W = fasten H u W := by
    funext l
    by_cases hl : l ∈ H
    · simp [fasten,hl]
    have hn : l ∉ T a := fun h ↦ hl (ha h)
    simp [fasten,v,hl,hn]
  let g := fun W ↦ 1-f i W
  have cf := trial_ct β t hc u T a k ρ
  have cg : Continuous g := continuous_const.sub (cf i)
  have hk : known v H (prefixWeight f i) := by
    intro W Z
    rw [he]
    exact read_prefix β t Y u T a k B ρ i W Z
  have h : redraw β t Y H v g = chance β t Y u (T a) D H := by
    funext W
    unfold redraw g
    rw [he,avg_sub β t hc _ continuous_const (cf i),mean_on_fiber β t hc _ _ 1 (fun _ ↦ rfl)]
    rfl
  have hp := pull β t hc v H (prefix_ct cf i) cg hk
  rw [h] at hp
  exact congrArg (· / alive β t Y v f i) hp.symm

theorem surplus_hazard (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 0 < k) (B : Finset L) (ρ : ℕ → ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (U : Ω) (h : 0 < surplus β t w p l Y u T R e a k B ρ (fill u U)) :
    let v := fasten (T a) u (fill u U)
    let f := trial β t Y u T a k ρ
    (∑ i ∈ Finset.range k, hazard β t Y v f i) < Real.log 32 := by
  intro v f
  have h₁ := (obstruction β t hc u T R e a k hk B ρ hw hw' hp hl ht U h).1
  have h₂ := (survive β t hc v (trial_ct β t hc u T a k ρ)
    (fun _ _ ↦ accept_bounds _ _) k).2.1
  have he := Real.log_lt_log (by norm_num : (0:ℝ) < 1/32) (h₁.trans_le h₂)
  rw [Real.log_exp,one_div,Real.log_inv] at he
  exact neg_lt_neg_iff.mp he

theorem repeat_anchor (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (V : Ω) (i : ℕ)
    (h : 1 ≤ wallSignal β t Y u (T a) V ^ 2) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k (fun _ ↦ 0)
    alive β t Y v f i = 1 ∧ hazard β t Y v f i = 0 := by
  intro v f
  have he (j W) : f j (fill v W) = 1 := by
    simp only [f,trial,WilsonFresh4D.sampled,Nat.min_zero,Nat.add_zero,checkWall,v,
      signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
    apply min_eq_left
    exact le_trans (by linarith only [h]) (le_max_right _ _)
  refine ⟨mean_on_fiber β t hc v (prefixWeight f i) 1 (fun W ↦
    Finset.prod_eq_one fun j _ ↦ he j W),?_⟩
  unfold hazard
  rw [mean_on_fiber β t hc v _ 0 (fun W ↦ by rw [he i W,sub_self,mul_zero]),zero_div]

def debit (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (V : Ω) := tariff (pathAt β t Y u T a V) k

def retained (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (V : Ω) :=
  let v := fasten (T a) u V
  max 0 (average β t Y v (low β t w p l Y u T R e a k) -
    (4/5)*p*average β t Y v (debit β t Y u T a k))

theorem debit_ct (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) : regular (fun t ↦ debit β t Y u T a k) :=
  continuous_const.mul (excursion_ct
    (F := fun i (z : I₁ × Ω) ↦ wallSignal β z.1 Y u (T (a+i)) z.2)
    (fun _ ↦ signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd) k)

theorem debit_nonneg (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (V : Ω) : 0 ≤ debit β t Y u T a k V := by
  unfold debit tariff excursion
  positivity

/-- A deterministic test of every order and length. One excursion
pays the failure of an entire product, even with repeated links. -/
theorem joint_failure (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (R e a k : ℕ) (ρ : ℕ → ℕ) (N : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (V : Ω) :
    let x := wallSignal β t Y u (T a) V
    let b := max 0 (x^2 - 2)
    let A := prefixWeight (trial β t Y u T a k ρ) N V
    low β t w p l Y u T R e a k V ≤ p*b*A ∧
    5*b*(1-A) ≤ 2*debit β t Y u T a k V := by
  intro x b A
  let F := pathAt β t Y u T a V
  have hs := low_le β t Y u T R e a k hw hw' hp hl V
  have he : 0 ≤ excursion F k := by unfold excursion; positivity
  have ha : A ∈ I₁ := prefix_bounds (f := trial β t Y u T a k ρ)
    (fun _ _ ↦ accept_bounds _ _) N V
  by_cases hh : 2 < x^2 - 4 * excursion F k
  · have hA : A = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      change accept x (F (min k (ρ i))) = 1
      change 2 < F 0 ^ 2 - 4 * excursion F k at hh
      change accept (F 0) _ = _
      exact accept_of_margin (by linarith only [hh,excursion_ge F (min_le_left k (ρ i))])
    rw [hA,mul_one,sub_self,mul_zero]
    have h₁ : common F k ≤ x^2 := max_le (sq_nonneg _) (sub_le_self _ (by positivity))
    exact ⟨hs.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl
      (sub_le_sub h₁ le_rfl)) hp.1),mul_nonneg (by norm_num) (debit_nonneg _ _ _ _ _ _ _ _)⟩
  have hh' : common F k ≤ 2 := max_le (by norm_num) (le_of_not_gt hh)
  change low _ _ _ _ _ _ _ _ _ _ _ _ _ ≤ p * max 0 (common F k - 2) at hs
  rw [max_eq_left (sub_nonpos.mpr hh'),mul_zero] at hs
  have hb : b ≤ 4 * excursion F k := max_le (by positivity) (by linarith only [le_of_not_gt hh])
  have hn : 0 ≤ b := le_max_left _ _
  refine ⟨hs.trans (mul_nonneg (mul_nonneg hp.1 hn) ha.1),?_⟩
  change 5*b*(1-A) ≤ 2 * (10 * excursion F k)
  linarith only [hb,mul_nonneg hn ha.1]

set_option maxHeartbeats 1400000 in
-- Compare conditional probabilities on a common fiber.
theorem hazard_ceiling (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) {w p l : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) (h : 0 < retained β t w p l Y u T R e a k V) (ρ : ℕ → ℕ) (N : ℕ) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let S := alive β t Y v f
    let H := hazard β t Y v f
    (∀ i ≤ N, 2/3 < S i) ∧ S N = ∏ i ∈ Finset.range N, (1-H i) ∧
      (∑ i ∈ Finset.range N, H i) < Real.log (3/2) := by
  intro v f S H
  let Z := low β t w p l Y u T R e a k
  let D := debit β t Y u T a k
  let A := prefixWeight f N
  let x := wallSignal β t Y u (T a)
  let b := fun W ↦ max 0 (x W ^ 2 - 2)
  have cz : Continuous Z := regular_section (low_regular β w p l hc u T R e a k) ht
  have cd : Continuous D := regular_section (debit_ct β hc u T a k) ht
  have cb : Continuous b := continuous_const.max (((wallSignal_cont β t hc u _).pow 2).sub
    continuous_const)
  have cf := trial_ct β t hc u T a k ρ
  have ca : Continuous A := prefix_ct cf N
  have hi := joint_failure β t Y u T R e a k ρ N hw hw' hp hl
  have hn := ordered_mean β t hc v cz ((continuous_const.mul cb).mul ca) (fun W ↦ (hi W).1)
  have hm := ordered_mean β t hc v ((continuous_const.mul cb).mul (continuous_const.sub ca))
    (continuous_const.mul cd) (fun W ↦ (hi W).2)
  have hb (W) : b (fill v W) = b V := by
    simp only [b,x,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
  have eq : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  have fix (r : ℝ) (g : Ω → ℝ) (cg : Continuous g) :
      average β t Y v (fun W ↦ r * b W * g W) = r * b V * average β t Y v g := by
    rw [← expectation_scale β t hc v cg]
    apply eq.test
    intro W
    rw [hb]
  erw [fix p A ca] at hn
  erw [fix 5 (fun W ↦ 1-A W) (continuous_const.sub ca),avg_sub β t hc v continuous_const ca,
    mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl),expectation_scale β t hc v cd] at hm
  have he : (4/5)*p*average β t Y v D < p*b V * average β t Y v A :=
    (sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))).trans_le hn
  have hs : 2/3 < S N := by
    by_contra! hh
    change average β t Y v A ≤ 2/3 at hh
    have hb' : 0 ≤ b V := le_max_left _ _
    linarith only [he,mul_le_mul_of_nonneg_left hm hp.1,
      mul_le_mul_of_nonneg_left hh (mul_nonneg hp.1 hb')]
  have h₀ := survive β t hc v cf (fun _ _ ↦ accept_bounds _ _) N
  refine ⟨fun i hi' ↦ hs.trans_le (h₀.2.2 i hi'),h₀.1,?_⟩
  have he' := Real.log_lt_log (by norm_num : (0:ℝ) < 2/3) (hs.trans_le h₀.2.1)
  rw [Real.log_exp,show (2:ℝ)/3 = (3/2)⁻¹ by norm_num,Real.log_inv] at he'
  exact neg_lt_neg_iff.mp he'

def retainedSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p l : ℝ) (R e a k : ℕ) :=
  ∫ t in (0 : ℝ)..w, S.indicator (fun s ↦ average β s Y u (retained β s w p l Y u T R e a k)) t

set_option maxHeartbeats 1500000 in
-- Mask both anchor integrals by the same Wilson set.
theorem slice_charge_once (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) :
    let L₀ := lowSlice β Y u T S w p l R e a k
    let P := retainedSlice β Y u T S w p l R e a k
    0 ≤ P ∧ P ≤ L₀ ∧ 5 * (L₀-P) ≤ 4 * p * tariffSlice β Y u T S w a k := by
  let Z := fun t ↦ low β t w p l Y u T R e a k
  let P := fun t ↦ retained β t w p l Y u T R e a k
  let D := fun t ↦ debit β t Y u T a k
  let W := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  have cc : regular Z := low_regular β w p l hc u T R e a k
  have cd : regular D := debit_ct β hc u T a k
  have cr := regular_read β hc u (T a) cc
  have cr' := regular_read β hc u (T a) cd
  unfold regular at cc cd cr cr'
  have cp : Continuous (fun z : I₁ × Ω ↦ P z.1 z.2) :=
    continuous_const.max (cr.sub (continuous_const.mul cr'))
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
      0 ≤ test P t ∧ test P t ≤ test Z t ∧
      5 * (test Z t - test P t) ≤ 4 * p * W t := by
    by_cases h : t ∈ S
    · simp only [test,W,Set.indicator_of_mem h]
      have ht₀ : t ∈ I₁ := ⟨ht.1,ht.2.trans hw'⟩
      have cP := regular_section (f := P) cp ht₀
      have cZ := regular_section (f := Z) cc ht₀
      have cD := regular_section (f := D) cd ht₀
      let A := redraw β t Y (T a) u (Z t)
      let E := redraw β t Y (T a) u (D t)
      have cA : Continuous A := redraw_cont β t hc cZ _ _
      have cE : Continuous E := redraw_cont β t hc cD _ _
      have hn {f : Ω → ℝ} (cf : Continuous f) (hf : ∀ V, 0 ≤ f V)
          (v : L → Option G) : 0 ≤ average β t Y v f := by
        have h₀ := ordered_mean β t hc v (f := fun _ ↦ 0) continuous_const cf hf
        rwa [mean_on_fiber β t hc v _ 0 (fun _ ↦ rfl)] at h₀
      have ha (V) : 0 ≤ A V := hn cZ (fun _ ↦ le_max_left _ _) _
      have he (V) : 0 ≤ E V := hn cD (debit_nonneg _ _ _ _ _ _ _) _
      have h₂ := ordered_mean β t hc u cP cA (fun V ↦ max_le (ha V)
        (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hp.1) (he V))))
      have h₃ := ordered_mean β t hc u (f := fun V ↦ A V - P t V)
        (g := fun V ↦ 4/5*p*E V) (cA.sub cP) (continuous_const.mul cE)
        (fun _ ↦ sub_le_comm.mpr (le_max_right _ _))
      have ea : average β t Y u A = average β t Y u (Z t) := move_through β t hc cZ u _
      have ee : average β t Y u E = tariffAt β t Y u T a k := move_through β t hc cD u _
      rw [ea] at h₂
      rw [avg_sub β t hc u cA cP,ea,expectation_scale β t hc u cE,ee] at h₃
      exact ⟨hn cP (fun _ ↦ le_max_left _ _) u,h₂,by linarith only [h₃]⟩
    simp [test,W,Set.indicator_of_notMem h]
  change 0 ≤ (∫ t in (0:ℝ)..w, test P t) ∧
    (∫ t in (0:ℝ)..w, test P t) ≤ (∫ t in (0:ℝ)..w, test Z t) ∧
    5 * ((∫ t in (0:ℝ)..w, test Z t) - (∫ t in (0:ℝ)..w, test P t)) ≤
      4 * p * (∫ t in (0:ℝ)..w, W t)
  refine ⟨intervalIntegral.integral_nonneg hw.le (fun t h ↦ (hh t h).1),
    intervalIntegral.integral_mono_on hw.le (it P cp) (it Z cc) (fun t h ↦ (hh t h).2.1),?_⟩
  rw [← intervalIntegral.integral_sub (it Z cc) (it P cp),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hw.le (((it Z cc).sub (it P cp)).const_mul _)
    (hwc.const_mul _) (fun t h ↦ (hh t h).2.2)

def retainedTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ retainedSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) R (4 * D + J) (i*D+j*k) k) (rounds R)

theorem charge_all (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1) :
    let L₀ := lowTotal β q R Y u T D J z
    let Z := retainedTotal β q R Y u T D J z
    0 ≤ Z ∧ Z ≤ L₀ ∧ 5 * (L₀-Z) ≤ 4 * paid β q R Y u T D J := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let F := fun i j ↦ lowSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let Z := fun i j ↦ retainedSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let E := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have hs := persistent_measurable β hc u T (4*D) J R
  have hh (i j : ℕ) :
      0 ≤ Z i j ∧ Z i j ≤ F i j ∧ 5 * (F i j - Z i j) ≤ 4*q^i*E i j := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    exact slice_charge_once β hc u T hs R (4*D+J) (i*D+j*k) k
      hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩ (l := floorAt z j)
  have hn (j : ℕ) : 0 ≤ ratio^j / 113 := by unfold ratio; positivity
  change 0 ≤ (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ∧
    (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R)) ≤
      (∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) ∧
    5 * ((∑ i ∈ Finset.range 5, blocks (F i) (rounds R)) -
      (∑ i ∈ Finset.range 5, blocks (Z i) (rounds R))) ≤
      4 * (∑ i ∈ Finset.range 5, q^i * blocks (E i) (rounds R))
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (hn _) (hh i j).1,Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hh i j).2.1 (hn j),?_⟩
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold blocks
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hh' := mul_le_mul_of_nonneg_left (hh i j).2.2 (hn j)
  linarith only [hh']

set_option maxHeartbeats 3700000 in
-- Carry all physical window comparisons.
/-- Charge four fifths of the existing tariff once, including the
initial fifth window with its original weight. The high
survival integrals are unpaid. -/
theorem physical_hazards {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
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
    let Q₁ := retainedTotal β q R Y blank (joined x R) D J (ε*n)
    let Q₂ := ∑ j, retainedTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 5 * (L₁-Q₁) ≤ 4*A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 5 * (L₂-Q₂) ≤ 4*A₂ ∧
    L₁ + L₂ ≤ 5 * (Q₁ + Q₂) + 4 * (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n := by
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
  intro Q₁ Q₂
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have h₀ : 0 ≤ U := base_nonneg β hy blank (joined x R) hq.1 R D J hm.1
  have h₀' : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    base_nonneg β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _)
      (u j) (rim (x j) R) hq.1 R D J hm.1
  have hQ : 0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 5 * (L₁-Q₁) ≤ 4*A₁ :=
    charge_all β hy blank (joined x R) hq (z := ε*n) R D J hm.1 hcut
  have hP (j : Fin n) :
      let Q := retainedTotal β q R (X j) (u j) (rim (x j) R) D J ε
      let L₀ := lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
      0 ≤ Q ∧ Q ≤ L₀ ∧ 5 * (L₀-Q) ≤ 4 * paid β q R (Z j) (u j) (rim (x j) R) D J := by
    have h := charge_all β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R)
      hq (z := ε) R D J hm.1 hcut
    exact ⟨h.1,h.2.1,h.2.2.trans_eq (congrArg ((4:ℝ) * ·)
      (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2.2.1)⟩
  have hQ' : 5 * (L₂-Q₂) ≤ 4*A₂ := by
    unfold L₂ Q₂ A₂
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hP j).2.2
  refine ⟨hQ.1,hQ.2.1,hQ.2.2,Finset.sum_nonneg fun j _ ↦ (hP j).1,
    Finset.sum_le_sum fun j _ ↦ (hP j).2.1,hQ',?_,?_,?_⟩
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ',h₀,h₀']
  · change U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n at hU
    linarith only [hU,hQ.2.2,hQ']
  change B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n at hB
  linarith only [hB,hQ.2.2,hQ']

end
end Aperanton.WilsonSurvivorHazard4D
