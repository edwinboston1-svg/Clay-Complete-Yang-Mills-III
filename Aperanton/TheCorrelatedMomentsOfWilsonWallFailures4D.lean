import Aperanton.TheConditionalHazardsOfWilsonWallSurvival4D

/-!
# Conditional second moments of the clipped Wilson losses

Keep the full matrix of ordered pairs on a single normalized anchor
fiber. The excursion tariff controls the ratio of squared mean to
second moment with the exact anchor weight. Positive remaining
charge forces that ratio strictly below one third when defined.
-/

namespace Aperanton.WilsonSurvivalMoments4D
open Aperanton.WilsonSurvivorHazard4D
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


def failAt (f : ℕ → Ω → ℝ) (j : ℕ) (V : Ω) := 1 - f j V

def mass (f : ℕ → Ω → ℝ) (J : Finset ℕ) (V : Ω) := ∑ i ∈ J, failAt f i V

omit [NeZero M] in
theorem mass_ct {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (J : Finset ℕ) :
    Continuous (mass f J) :=
  continuous_finsetSum J fun i _ ↦ continuous_const.sub (cf i)

theorem mean_sum (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (J : Finset ℕ) :
    average β t Y v (fun V ↦ ∑ i ∈ J, f i V) =
      ∑ i ∈ J, average β t Y v (f i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_on_fiber β t hc v _ 0 fun _ ↦ rfl
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    rw [expectation_add β t hc v (cf i) (continuous_finsetSum J fun j _ ↦ cf j),ih]

/-- J indexes occurrences. Distinct indices that test the same wall
are kept in the double sum with both orders. -/
theorem moments (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    {f : ℕ → Ω → ℝ} (cf : ∀ i, Continuous (f i)) (hf : ∀ i V, f i V ∈ I₁)
    (J : Finset ℕ) :
    let X := mass f J
    let m := fun i ↦ average β t Y v (failAt f i)
    let C := fun i j ↦ pairing β t Y v (failAt f i) (failAt f j)
    average β t Y v X = ∑ i ∈ J, m i ∧
    average β t Y v (fun V ↦ X V ^ 2) = ∑ i ∈ J, ∑ j ∈ J, C i j ∧
    ∀ i j, C i j ∈ Set.Icc (max 0 (m i + m j - 1)) (min (m i) (m j)) := by
  intro X m C
  have cg (i) : Continuous (failAt f i) := continuous_const.sub (cf i)
  have hg (i V) : failAt f i V ∈ I₁ := ⟨sub_nonneg.mpr (hf i V).2,sub_le_self _ (hf i V).1⟩
  refine ⟨mean_sum β t hc v cg J,?_,?_⟩
  · have he : (fun V ↦ X V ^ 2) = fun V ↦
        ∑ i ∈ J, ∑ j ∈ J, failAt f i V * failAt f j V := by
      funext V
      unfold X mass
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    rw [he,mean_sum β t hc v (f := fun i V ↦ ∑ j ∈ J, failAt f i V * failAt f j V)
      (fun i ↦ continuous_finsetSum _ fun j _ ↦ (cg i).mul (cg j))]
    exact Finset.sum_congr rfl fun i _ ↦ mean_sum β t hc v
      (f := fun j V ↦ failAt f i V * failAt f j V) (fun j ↦ (cg i).mul (cg j)) J
  intro i j
  have c : Continuous (fun V ↦ failAt f i V * failAt f j V) := (cg i).mul (cg j)
  have hn := ordered_mean β t hc v (f := fun _ ↦ 0) continuous_const c
    fun V ↦ mul_nonneg (hg i V).1 (hg j V).1
  rw [mean_on_fiber β t hc v _ 0 (fun _ ↦ rfl)] at hn
  have he := ordered_mean β t hc v (f := fun V ↦ failAt f i V + failAt f j V - 1)
    (((cg i).add (cg j)).sub continuous_const) c (fun V ↦ by
      linarith only [mul_nonneg (sub_nonneg.mpr (hg i V).2) (sub_nonneg.mpr (hg j V).2)])
  erw [avg_sub β t hc v ((cg i).add (cg j)) continuous_const,
    expectation_add β t hc v (cg i) (cg j),mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at he
  exact ⟨max_le hn he,le_min
    (ordered_mean β t hc v c (cg i) fun V ↦ mul_le_of_le_one_right (hg i V).1 (hg j V).2)
    (ordered_mean β t hc v c (cg j) fun V ↦ mul_le_of_le_one_left (hg j V).1 (hg i V).2)⟩

theorem fiber_order (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (v : L → Option G) (cf : Continuous f) (cg : Continuous g)
    (h : ∀ W, f (fill v W) ≤ g (fill v W)) :
    average β t Y v f ≤ average β t Y v g := by
  have hs : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  have he : average β t Y v (fun V ↦ max (f V) (g V)) = average β t Y v g :=
    hs.test β t fun W ↦ max_eq_right (h W)
  exact (ordered_mean β t hc v cf (cf.max cg) fun _ ↦ le_max_left _ _).trans_eq he

theorem dual_price (β t : ℝ) {Y X D Z : Ω → ℝ} (hc : Continuous Y) (v : L → Option G)
    (cx : Continuous X) (cd : Continuous D) (cz : Continuous Z)
    {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : ∀ W, let V := fill v W
      0 ≤ D V ∧ Z V ≤ p * b ∧ (X V ≠ 0 → 5 * b ≤ 2 * D V ∧ Z V ≤ 0))
    (r : ℝ) :
    let m := average β t Y v X
    let s := average β t Y v (fun V ↦ X V ^ 2)
    5*b*(2*r*m - r^2*s) ≤ 2*average β t Y v D ∧
    average β t Y v Z ≤ p*b*(1-(2*r*m - r^2*s)) := by
  intro m s
  let f := fun V ↦ 2*r*X V + (-(r^2))*(X V ^ 2)
  have cf : Continuous f := (continuous_const.mul cx).add (continuous_const.mul (cx.pow 2))
  have he : average β t Y v f = 2*r*m - r^2*s := by
    unfold f
    erw [mean_linear β t hc v cx (cx.pow 2),neg_mul,← sub_eq_add_neg]
    rfl
  have hh (W) : let V := fill v W
      5*b*f V ≤ 2*D V ∧ Z V ≤ p*b*(1-f V) := by
    intro V
    obtain ⟨hn,hz,hi⟩ := h W
    by_cases e : X V = 0
    · have h₀ : f V = 0 := by simp [f,e]
      rw [h₀,mul_zero,sub_zero,mul_one]
      exact ⟨mul_nonneg (by norm_num) hn,hz⟩
    have ha : f V ≤ 1 := by unfold f; linarith only [sq_nonneg (1-r*X V)]
    exact ⟨(mul_le_of_le_one_right (by positivity) ha).trans (hi e).1,
      (hi e).2.trans (mul_nonneg (mul_nonneg hp hb) (sub_nonneg.mpr ha))⟩
  have h₁ := fiber_order β t hc v (f := fun V ↦ 5*b*f V) (g := fun V ↦ 2*D V)
    (continuous_const.mul cf) (continuous_const.mul cd) (fun W ↦ (hh W).1)
  have h₂ := fiber_order β t hc v (g := fun V ↦ p*b*(1-f V)) cz
    (continuous_const.mul (continuous_const.sub cf)) (fun W ↦ (hh W).2)
  rw [expectation_scale β t hc v cf,expectation_scale β t hc v cd,he] at h₁
  erw [expectation_scale β t hc v (continuous_const.sub cf),avg_sub β t hc v continuous_const cf,
    mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl),he] at h₂
  exact ⟨h₁,h₂⟩

set_option maxHeartbeats 1600000 in
-- Combine both quadratic estimates before optimizing.
/-- The anchor weight is clipped before averaging. Nonnegativity of
the tariff on zero-loss fields is a separate input to the dual bound. -/
theorem ratio_charge (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) {w p l : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) (ρ : ℕ → ℕ) (J : Finset ℕ) :
    let v := fasten (T a) u V
    let b := max 0 (wallSignal β t Y u (T a) V ^ 2 - 2)
    let X := mass (trial β t Y u T a k ρ) J
    let m := average β t Y v X
    let s := average β t Y v (fun W ↦ X W ^ 2)
    let c := m^2/s
    let D := average β t Y v (debit β t Y u T a k)
    let Z := average β t Y v (low β t w p l Y u T R e a k)
    0 ≤ b ∧ 0 ≤ D ∧ (0 < m → 0 < s) ∧ 5*b*c ≤ 2*D ∧ Z ≤ p*b*(1-c) ∧
    (0 < retained β t w p l Y u T R e a k V →
      c < 1/3 ∧ (0 < m → 3*m^2 < s)) := by
  intro v b X m s c D Z
  have cd := regular_section (debit_ct β hc u T a k) ht
  have cz := regular_section (low_regular β w p l hc u T R e a k) ht
  have cx : Continuous X := mass_ct (trial_ct β t hc u T a k ρ) J
  have hb : 0 ≤ b := le_max_left _ _
  have hd : 0 ≤ D := by
    have h := ordered_mean β t hc v (f := fun _ ↦ 0) continuous_const cd
      (debit_nonneg _ _ _ _ _ _ _)
    rwa [mean_on_fiber β t hc v _ 0 (fun _ ↦ rfl)] at h
  have hs : 0 < m → 0 < s := by
    intro h
    by_contra! hn
    have he : m = 0 := mean_on_fiber β t hc v X 0 fun W ↦ sq_eq_zero_iff.mp
      (supported β t hc v (cx.pow 2) (fun _ ↦ sq_nonneg _) hn W)
    exact h.ne' he
  have hx (W) :
      let U := fill v W
      0 ≤ debit β t Y u T a k U ∧ low β t w p l Y u T R e a k U ≤ p*b ∧
      (X U ≠ 0 → 5*b ≤ 2*debit β t Y u T a k U ∧ low β t w p l Y u T R e a k U ≤ 0) := by
    intro U
    let F := pathAt β t Y u T a U
    have he : b = max 0 (F 0 ^ 2 - 2) := by
      change b = max 0 (wallSignal β t Y u (T a) (fill (fasten (T a) u V) W) ^ 2 - 2)
      rw [signal_fixed β t Y u (Finset.Subset.refl _) u V W]
    have ht' : low β t w p l Y u T R e a k U ≤ p * max 0 (common F k - 2) :=
      low_le β t Y u T R e a k hw hw' hp hl U
    have hn : 0 ≤ excursion F k := by unfold excursion; positivity
    have hh : common F k ≤ F 0 ^ 2 := max_le (sq_nonneg _) (sub_le_self _ (by positivity))
    rw [he]
    refine ⟨debit_nonneg _ _ _ _ _ _ _ _,ht'.trans (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub hh le_rfl)) hp.1),?_⟩
    intro h
    have h₀ : F 0 ^ 2 - 4 * excursion F k ≤ 2 := by
      by_contra! hg
      apply h
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change 1 - accept (F 0) (F (min k (ρ i))) = 0
      exact sub_eq_zero.mpr (accept_of_margin
        (by linarith only [hg,excursion_ge F (min_le_left k (ρ i))])).symm
    have h₁ : max 0 (F 0 ^ 2 - 2) ≤ 4 * excursion F k :=
      max_le (by positivity) (by linarith only [h₀])
    have h₂ : common F k ≤ 2 := max_le (by norm_num) h₀
    rw [max_eq_left (sub_nonpos.mpr h₂),mul_zero] at ht'
    refine ⟨?_,ht'⟩
    change _ ≤ 2 * (10 * excursion F k)
    linarith only [h₁]
  have h := dual_price β t hc v cx cd cz hb hp.1 hx (m/s)
  have he : 2*(m/s)*m - (m/s)^2*s = c := by
    by_cases hz : s = 0
    · simp [c,hz]
    unfold c
    field_simp
    ring
  change 5*b*(2*(m/s)*m - (m/s)^2*s) ≤ 2*D ∧ Z ≤ p*b*(1-(2*(m/s)*m - (m/s)^2*s)) at h
  rw [he] at h
  refine ⟨hb,hd,hs,h.1,h.2,?_⟩
  intro hr
  have hh : 4/5*p*D < Z := sub_pos.mp ((lt_max_iff.mp hr).resolve_left (lt_irrefl _))
  have h₃ : c < 1/3 := by
    by_contra! ha
    linarith only [hh,h.2,mul_le_mul_of_nonneg_left h.1 hp.1,
      mul_le_mul_of_nonneg_left ha (mul_nonneg hp.1 hb)]
  refine ⟨h₃,fun hm ↦ ?_⟩
  have h₄ := (div_lt_iff₀ (hs hm)).mp h₃
  linarith only [h₄]

end
end Aperanton.WilsonSurvivalMoments4D
