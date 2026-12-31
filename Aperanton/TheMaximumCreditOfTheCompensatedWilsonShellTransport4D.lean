import Aperanton.TheCostLeftAfterEveryPairOfCompensatedWilsonShellAssignments4D

/-!
# The largest credit from changing Wilson shell assignments

At a common tilt, a difference of two normalized redraws costs at most
one compensated price. This bounds all choices of records in the direct
transport comparison. The size of the physical signed prediction remains open.
-/

namespace Aperanton.WilsonPriceTransport4D
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont edge_range)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.WilsonWallDrift4D (vWall)
open Aperanton.WilsonTransportLoss4D (twelve price_le limitCost tiny)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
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
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

/-- Use W from zero to the comparison time and V from there to one. -/
theorem redraw_sub_le_localPrice
    (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : Finset L) (V W : Ω)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    redraw β t H T u H V - redraw β t H T u H W ≤
      localPrice β H u T := by
  obtain ⟨hi, hle⟩ := local_floor β hh u T
  have bound (U : Ω) {a b : ℝ} (hab : a ≤ b)
      (hf : IntervalIntegrable (floorV β H u T) volume a b) :
      (∫ s in a..b, floorV β H u T s) ≤
        redraw β b H T u H U - redraw β a H T u H U := by
    have hv : IntervalIntegrable (fun s ↦ vWall β s H u T U) volume a b :=
      (remaining_cont β hh (fasten T u U)).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on hab hf hv (fun s _ ↦ hle s U)).trans_eq ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ redraw β s H T u H U) (fun s _ ↦ mean_deriv β _ hh s) hv
  have hl := hi.mono_set (show Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 1 by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ht.2)
  have hr := hi.mono_set (show Set.uIcc t 1 ⊆ Set.uIcc (0 : ℝ) 1 by
    rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ht.1 le_rfl)
  have e₁ := le_csSup (isCompact_univ.image (redraw_cont β 1 hh hh T u)).bddAbove
    (Set.mem_image_of_mem _ (Set.mem_univ V))
  have e₀ := csInf_le (isCompact_univ.image (redraw_cont β 0 hh hh T u)).bddBelow
    (Set.mem_image_of_mem _ (Set.mem_univ W))
  rw [localPrice, ← intervalIntegral.integral_add_adjacent_intervals hl hr]
  linarith only [bound W ht.1 hl, bound V ht.2 hr, e₁, e₀]

theorem gain_le_localPrice_sq
    (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : Finset L) (V W : Ω) :
    gain β H u T V W ≤ (localPrice β H u T) ^ 2 := by
  have hc (U : Ω) : Continuous (fun t ↦ redraw β t H T u H U) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β (fasten T u U) hh t).continuousAt
  unfold gain
  have hi := (((hc V).sub (hc W)).pow 2).intervalIntegrable (μ := volume) 0 1
  have he : (∫ _t in (0 : ℝ)..1, (localPrice β H u T) ^ 2) = (localPrice β H u T) ^ 2 := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const ?_)
    he.le
  intro t ht
  have hab := redraw_sub_le_localPrice β hh u T V W ht
  have hba := redraw_sub_le_localPrice β hh u T W V ht
  exact sq_le_sq' (by linarith only [hba]) hab

/-- The same two records may be used in the single step. -/
theorem price_mono_of_room (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) {T Z : Finset L} (h : Room H T Z) :
    localPrice β H u T ≤ localPrice β H u Z := by
  have hs := shrink β hh u h (range_fraction β T).1.le
    (honest β hh u h 1) (honest β hh u h 1)
  have hg : gain β H u T 1 1 = 0 := by simp [gain]
  rw [hg, mul_zero, add_zero] at hs
  exact hs.trans (mul_le_of_le_one_left (lower_cost β hh u Z)
    (sub_le_self _ (range_fraction β T).1.le))

/-- The bound holds for all record sequences, including a chain of length zero. -/
theorem credit_le_terminal_price (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : ℕ → Finset L) (d a : ℕ)
    (h : ∀ i < a, Room H (T (d + i)) (T (d + (i + 1)))) (V W : ℕ → Ω) :
    credit β H u T d a V W ≤ (1 - keep β T d a) / 4 * localPrice β H u (T (d + a)) ^ 2 := by
  induction a with
  | zero => simp [credit, keep]
  | succ a ih =>
    have prev := ih (fun i hi ↦ h i (by omega))
    have step := price_mono_of_room β hh u (h a (by omega))
    have hs := pow_le_pow_left₀ (lower_cost β hh u _) step 2
    have hp := prev.trans (mul_le_mul_of_nonneg_left hs
      (div_nonneg (sub_nonneg.mpr (keep_range β T d a).2) (by norm_num)))
    have hg := (gain_le_localPrice_sq β hh u (T (d + a)) (V a) (W a)).trans hs
    have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (div_nonneg (range_fraction β (T (d + a))).1.le (by norm_num : (0 : ℝ) ≤ 4)))
      (keep_range β T d a).1
    have hk : keep β T d (a + 1) = keep β T d a * (1 - fraction β (T (d + a))) :=
      Finset.prod_range_succ _ _
    rw [hk, credit, Finset.sum_range_succ]
    unfold credit at hp
    exact (add_le_add hp hn).trans_eq (by ring)

/-- Include both the reduction from keep and the entire optimized credit. -/
theorem balance_loss (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : ℕ → Finset L) (d a : ℕ)
    (h : ∀ i < a, Room H (T (d + i)) (T (d + (i + 1)))) (V W : ℕ → Ω) :
    let p := localPrice β H u (T (d + a))
    0 ≤ p - balance β H u T d a V W ∧
    p - balance β H u T d a V W ≤ (1 - keep β T d a) * (p + p ^ 2 / 4) := by
  intro p
  have he : p - balance β H u T d a V W =
      (1 - keep β T d a) * p + credit β H u T d a V W := by unfold balance p; ring
  rw [he]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (keep_range β T d a).2)
    (lower_cost β hh u _)) (credit_nonneg _ _ _ _ _ _ _ _), ?_⟩
  exact (add_le_add le_rfl (credit_le_terminal_price β hh u T d a h V W)).trans_eq
    (by unfold p; ring)

open Aperanton.WilsonReturnBand4D (touches ratio)
open Aperanton.WilsonInnerRecord4D (shell)
open Aperanton.WilsonWallCutoff4D (late_geometry)

theorem shell_fraction_le {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (x : Λ) {k : ℕ} (hk : 2 ≤ k) (hM : 2 * k ≤ M) :
    fraction β (shell x k) ≤ 1 / ((P * (R : ℝ) ^ 4) ^ 4 * (1 + |β|) ^ 2) := by
  have hb : P * (R : ℝ) ^ 4 ≤ Real.exp (β * (53899 / 2500)) := by
    rw [Real.exp_neg] at hq
    rw [← div_le_one (Real.exp_pos _), div_eq_mul_inv]
    linarith only [hq]
  have h : (12 : ℝ) ≤ (touches (shell x k)).card := by exact_mod_cast twelve x hk hM
  have hz : 1 + |β| ≤ Real.exp |β| := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hu : (P * (R : ℝ) ^ 4) ^ 2 * (1 + |β|) ≤ ratio β (shell x k) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2) hz
      (by positivity) (by positivity)).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, ratio, Real.exp_le_exp]
    linarith only [le_abs_self β, mul_le_mul_of_nonneg_left h (abs_nonneg β), abs_nonneg β]
  rw [fraction, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show (P * (R : ℝ) ^ 4) ^ 4 = ((P * (R : ℝ) ^ 4) ^ 2) ^ 2 by ring, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hu 2

theorem keep_shells {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (x : Λ) (k : ℕ → ℕ) (d a : ℕ) (ha : a ≤ R)
    (h : ∀ i < a, 2 ≤ k (d + i) ∧ 2 * k (d + i) ≤ M) :
    1 - keep β (fun i ↦ shell x (k i)) d a ≤ 1 / (P ^ 4 * (R : ℝ) ^ 15 * (1 + |β|) ^ 2) := by
  let T := fun i ↦ shell x (k i)
  let y := 1 / ((P * (R : ℝ) ^ 4) ^ 4 * (1 + |β|) ^ 2)
  have hy : 0 ≤ y := by unfold y; positivity
  have step (b : ℕ) (hb : b ≤ a) : 1 - keep β T d b ≤ (b : ℝ) * y := by
    induction b with
    | zero => simp [keep]
    | succ b ih =>
      have hk : keep β T d (b + 1) = keep β T d b * (1 - fraction β (T (d + b))) :=
        Finset.prod_range_succ _ _
      have h₀ : fraction β (T (d + b)) ≤ y :=
        shell_fraction_le hp hr hq x (h b hb).1 (h b hb).2
      have h₁ := mul_le_mul (keep_range β T d b).2 h₀ (range_fraction _ _).1.le zero_le_one
      rw [hk, Nat.cast_succ]
      linarith only [ih (by omega), h₁]
  have he : (R : ℝ) * y = 1 / (P ^ 4 * (R : ℝ) ^ 15 * (1 + |β|) ^ 2) := by
    unfold y
    field_simp
  exact (step a le_rfl).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hy).trans_eq he)

/-- The explicit transport can save at most this amount, for any assignments. -/
theorem shell_saving {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 1 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (x : Λ) (k : ℕ → ℕ) (d a : ℕ) (ha : a ≤ R)
    (h : ∀ i < a, 2 ≤ k (d + i) ∧ 2 * k (d + i) ≤ M)
    {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    (hs : ∀ i < a, Room H (shell x (k (d + i))) (shell x (k (d + (i + 1)))))
    {C : ℝ} (hc : 0 ≤ C) (ho : ∀ U V, |H U - H V| ≤ C * (R : ℝ) ^ 5 * (1 + |β|))
    (V W : ℕ → Ω) :
    let T := fun i ↦ shell x (k i)
    let p := localPrice β H u (T (d + a))
    p - balance β H u T d a V W ∈ Set.Icc (0 : ℝ)
      (min ((1 + C / 4) / (P ^ 4 * (R : ℝ) ^ 10) * p) (limitCost P C R)) := by
  intro T p
  obtain ⟨hl, hu⟩ := balance_loss β hh u T d a hs V W
  have h₀ : 0 ≤ p := lower_cost β hh u _
  have h₁ : p ≤ C * (R : ℝ) ^ 5 * (1 + |β|) := (price_le β hh u _ ho).1
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have hz : 1 ≤ 1 + |β| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : p + p ^ 2 / 4 ≤ (1 + C / 4) * (R : ℝ) ^ 5 * (1 + |β|) * p := by
    have h₃ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 5) hr') hz
    linarith only [mul_le_mul_of_nonneg_right h₃ h₀, mul_le_mul_of_nonneg_right h₁ h₀]
  let F := (1 + C / 4) / (P ^ 4 * (R : ℝ) ^ 10)
  have hF : 0 ≤ F := by unfold F; positivity
  have hn : 0 < 1 + |β| := by positivity
  have hr₀ : 0 < (R : ℝ) := by exact_mod_cast hr
  have h₄ : p - balance β H u T d a V W ≤ F * (p / (1 + |β|)) := by
    refine hu.trans ((mul_le_mul (keep_shells hp hr hq x k d a ha h) h₂
      (by positivity) (by positivity)).trans_eq ?_)
    unfold F
    field_simp
  refine ⟨hl, le_min (h₄.trans (mul_le_mul_of_nonneg_left (div_le_self h₀ hz) hF)) ?_⟩
  refine h₄.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mpr h₁) hF).trans_eq ?_)
  unfold F limitCost
  field_simp

/-- Common cap for the one-head source and the change of exterior action. -/
def creditScale (c : Bool → ℝ) :=
  1024 * (|(c false)⁻¹| + |(c true)⁻¹|) + 20736

theorem both_savings {P β : ℝ} (hp : 0 < P) {R d a : ℕ} (hr : 128 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 * R ≤ M) (hd : d + a ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) (V W : ℕ → Ω) :
    let T := fun i ↦ inward R i x
    let Z := fun i ↦ outward R i x
    let C := creditScale c
    let I := fun p ↦ Set.Icc (0 : ℝ)
      (min ((1 + C / 4) / (P ^ 4 * (R : ℝ) ^ 10) * p) (limitCost P C R))
    innerPrice β R (d + a) c b σ x -
      balance β (localHead β R c b σ x) blank T d a V W ∈ I (innerPrice β R (d + a) c b σ x) ∧
    ∀ {u v : L → Option G}, throughRadius x (4 * R / 5) u →
      throughRadius x (4 * R / 5) v →
      outerPrice β R (d + a) x u v - balance β (edge β u v) u Z d a V W ∈
        I (outerPrice β R (d + a) x u v) := by
  intro T Z C I
  have hc : 0 ≤ C := by unfold C creditScale; positivity
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  constructor
  · refine shell_saving hp (by omega) hq x (fun i ↦ 3 * R / 5 - i) d a (by omega)
      (fun i hi ↦ ⟨by omega, by omega⟩) (H := localHead β R c b σ x)
      (source_cont _ _ _ _ _ _) blank
      (fun i hi ↦ inside β hr (by omega) (by omega) c b σ x) hc ?_ V W
    intro U X
    have h := (oscillation β (by omega : R / 2 < M) c
      (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) U X).trans
      (tuple_price (by omega) c _ _)
    rw [Nat.cast_one, mul_one] at h
    refine h.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (abs_nonneg β))))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)
  intro u v hu hv
  refine shell_saving hp (by omega) hq x (fun i ↦ 3 * R / 5 + i) d a (by omega)
    (fun i hi ↦ ⟨by omega, by omega⟩) (edge_cont β u v) u
    (fun i hi ↦ outside β (by omega) (by omega) x hu hv) hc ?_ V W
  intro U X
  refine (edge_range β hr (by omega) hu hv U X).trans ?_
  rw [mul_right_comm]
  have hC : 20736 ≤ C := by unfold C creditScale; exact le_add_of_nonneg_left (by positivity)
  exact mul_le_mul (mul_le_mul hC (pow_le_pow_right₀ hr' (by decide)) (by positivity) hc)
    (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)

/-- No upper bound on the remainder is needed for this limitation of
the explicit comparison. The extra coupling cost is absorbed in the
shell fraction. The estimate is relative even at zero terminal price. -/
theorem physical_credit_loss {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {P : ℝ} (hp : 0 < P) (c : Bool → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1 ∧
    ∀ d a : ℕ, d + a ≤ R / 32 → ∀ (b σ : Bool) (x : Site4D (cube4 M₂))
      (V W : ℕ → Link4D (cube4 M₂) → G),
    let T := fun i ↦ inward R i x
    let Z := fun i ↦ outward R i x
    innerPrice β R (d + a) c b σ x -
      balance β (localHead β R c b σ x) blank T d a V W ∈
        Set.Icc (0 : ℝ) (ε * min (innerPrice β R (d + a) c b σ x) 1) ∧
    ∀ {u v : Link4D (cube4 M₂) → Option G}, throughRadius x (4 * R / 5) u →
      throughRadius x (4 * R / 5) v →
      outerPrice β R (d + a) x u v - balance β (edge β u v) u Z d a V W ∈
        Set.Icc (0 : ℝ) (ε * min (outerPrice β R (d + a) x u v) 1) := by
  let C := creditScale c
  obtain ⟨r, hr⟩ := tiny hp hε C
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hp zero_lt_one,
    late_geometry (M₁ := M₁) hℓ hδ hK 0 hp,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (r + 2)] with m hq hg hx hm
  intro R β M₂
  have hR : 128 ≤ R := hg.1
  have he : m + R / 2 ≤ R + 2 := hx.2.1
  have hq' : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1 :=
    hq _ (by positivity) le_rfl
  refine ⟨hq', ?_⟩
  intro d a hi b σ x V W T Z
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hc : 1 ≤ C := by
    unfold C creditScale
    exact le_trans (by norm_num : (1 : ℝ) ≤ 20736) (le_add_of_nonneg_left (by positivity))
  have hs := hr R (by omega)
  have ht : (1 + C / 4) / (P ^ 4 * (R : ℝ) ^ 10) ≤ ε := by
    apply le_trans _ hs
    unfold limitCost
    have hc' : 0 ≤ C := zero_le_one.trans hc
    exact div_le_div₀ (by positivity) (by nlinarith only [hc]) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide)) (by positivity))
  have e {p v : ℝ} (hn : 0 ≤ p) (h : p - v ∈ Set.Icc (0 : ℝ)
      (min ((1 + C / 4) / (P ^ 4 * (R : ℝ) ^ 10) * p) (limitCost P C R))) :
      p - v ∈ Set.Icc (0 : ℝ) (ε * min p 1) := by
    refine ⟨h.1, h.2.trans ?_⟩
    rw [mul_min_of_nonneg _ _ hε.le, mul_one]
    exact min_le_min (mul_le_mul_of_nonneg_right ht hn) hs
  have hf := both_savings hp hR hq' hg.2.2.1 hi c b σ x V W
  exact ⟨e (lower_cost β (source_cont _ _ _ _ _ _) blank _) hf.1,
    fun hu hv ↦ e (lower_cost β (edge_cont β _ _) _ _) (hf.2 hu hv)⟩

/-- The two sums used in physical_transport at d = 4D and a = J.
The error is simultaneous in the tuple, signs, exteriors and witnesses.
Only the comparison prices occur here. -/
theorem five_price_loss {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {P : ℝ} (hp : 0 < P) (D : ℕ) (c : Bool → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let J := R / 32 - 4 * D
    P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1 ∧
    0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂))
      (V W : Fin n → ℕ → Link4D (cube4 M₂) → G),
    let T := fun j i ↦ inward R i (x j)
    let Z := fun j i ↦ outward R i (x j)
    let B := ∑ j, balance β (localHead β R c (b j) (σ j) (x j)) blank
      (T j) (4 * D) J (V j) (W j)
    let I := fun p ↦ Set.Icc (0 : ℝ) (ε * min p (n : ℝ))
    (∑ j, innerPrice β R (R / 32) c (b j) (σ j) (x j)) - B ∈
      I (∑ j, innerPrice β R (R / 32) c (b j) (σ j) (x j)) ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    let B' := ∑ j, balance β (edge β (u j) (v j)) (u j) (Z j) (4 * D) J (V j) (W j)
    (∑ j, outerPrice β R (R / 32) (x j) (u j) (v j)) - B' ∈
      I (∑ j, outerPrice β R (R / 32) (x j) (u j) (v j)) := by
  filter_upwards [physical_credit_loss (M₁ := M₁) hℓ hδ hb hd hK hp c hε,
    late_geometry (M₁ := M₁) hℓ hδ hK D hp] with m hm hg
  intro R β M₂ J
  have hj : 32 ≤ J := hg.2.1
  have he : 4 * D + J = R / 32 := by unfold J at hj ⊢; omega
  refine ⟨hm.1, by omega, ?_⟩
  intro n b σ x V W T Z B I
  have sum_le (f g : Fin n → ℝ)
      (h : ∀ j, f j - g j ∈ Set.Icc (0 : ℝ) (ε * min (f j) 1)) :
      (∑ j, f j) - (∑ j, g j) ∈ I (∑ j, f j) := by
    rw [← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_nonneg (fun j _ ↦ (h j).1), ?_⟩
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ (h j).2)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hε.le
    refine le_min (Finset.sum_le_sum fun j _ ↦ min_le_left _ _) ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j ↦ fun _ ↦
      min_le_right (f j) 1)).trans_eq (by simp)
  have hx (j : Fin n) := hm.2 (4 * D) J he.le (b j) (σ j) (x j) (V j) (W j)
  simp only [he] at hx
  exact ⟨sum_le _ _ (fun j ↦ (hx j).1),
    fun u v hu hv ↦ sum_le _ _ (fun j ↦ (hx j).2 (hu j) (hv j))⟩

/-- For every choice of assignments, the sum used in the explicit
comparison lies between half the terminal sum and the terminal sum.
Thus any uniform linear budget for even one pair per tuple transfers
to the terminal prices. This makes no lower claim on signed responses. -/
theorem five_budget {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {P : ℝ} (hp : 0 < P) (D : ℕ) (c : Bool → ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let J := R / 32 - 4 * D
    P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1 ∧
    0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂))
      (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    let T := fun j i ↦ inward R i (x j)
    let Z := fun j i ↦ outward R i (x j)
    let S := (∑ j, innerPrice β R (R / 32) c (b j) (σ j) (x j)) +
      ∑ j, outerPrice β R (R / 32) (x j) (u j) (v j)
    ∀ V W V' W' : Fin n → ℕ → Link4D (cube4 M₂) → G,
    let B := ∑ j, balance β (localHead β R c (b j) (σ j) (x j)) blank
      (T j) (4 * D) J (V j) (W j)
    let B' := ∑ j, balance β (edge β (u j) (v j)) (u j) (Z j) (4 * D) J (V' j) (W' j)
    S / 2 ≤ B + B' ∧ B + B' ≤ S := by
  filter_upwards [five_price_loss (M₁ := M₁) hℓ hδ hb hd hK hp D c
    (show (0 : ℝ) < 1 / 2 by norm_num)] with m hm
  intro R β M₂ J
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro n b σ x u v hu hv T Z S V W V' W' B B'
  have e {p z : ℝ} (h : p - z ∈ Set.Icc (0 : ℝ) (1 / 2 * min p (n : ℝ))) :
      p / 2 ≤ z ∧ z ≤ p := by
    have h' := h.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    exact ⟨by linarith only [h'], sub_nonneg.mp h.1⟩
  have hi := e (hm.2.2 n b σ x V W).1
  have ho := e ((hm.2.2 n b σ x V' W').2 u v hu hv)
  unfold S
  rw [add_div]
  exact ⟨add_le_add hi.1 ho.1, add_le_add hi.2 ho.2⟩

end
end Aperanton.WilsonPriceTransport4D
