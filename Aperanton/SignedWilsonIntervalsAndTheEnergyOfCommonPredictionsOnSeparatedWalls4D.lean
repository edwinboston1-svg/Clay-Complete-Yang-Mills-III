import Aperanton.TheFirstFourWilsonPassesAwayFromPersistentShellPredictions4D
import Aperanton.TheSignedTimeDifferencesOnTheInitialFifthWilsonWall4D

/-!
# Common signed predictions along a full sequence of shells

Keep the simultaneous and the pinned laws throughout. A maximal inequality
controls the largest change along the entire list on one field. Locate
the part of the persistent energy supported by fields on which the sign
and size are retained at every intermediate radius. Track the negative
signed contributions separately for arbitrary tilt intervals.
-/

namespace Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonLocalDebit4D (debitAt)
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

/-- At each depth there is a single conditioning record containing
all earlier observations. It gives the same centered conditional mean
as the current wall at every tilt. -/
def History (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (e : ℕ) :=
  ∀ j ≤ e, ∃ A : Finset L, (∀ i ≤ j, T i ⊆ A) ∧
    ∀ t, wallSignal β t Y u (T j) = wallSignal β t Y u A

theorem joint_history (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    History β (source β R c b σ x) blank (joined x R) (R / 32) := by
  intro j hj
  let Y := source β R c b σ x
  let J := Finset.univ.biUnion fun k ↦ insidePair (x k) R j 0
  let A := Finset.univ.biUnion fun k ↦ throughPair (x k) R j 0
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  have hs : screened J A := by
    constructor
    · intro l h
      obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨k,hk,(pair_screen (x k) R j 0).1.1 he⟩
    rintro p ⟨l,he,h⟩ w hw
    obtain ⟨k,hk,hd⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k,hk,(pair_screen (x k) R j 0).1.2 p ⟨l,he,hd⟩ w hw⟩
  have h₁ (l) (h : l ∈ joined x R j) : l ∉ J := by
    intro hw
    obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hw
    have he' := (rim_mem _ _ _ _).mp he
    have ha' := (Finset.mem_filter.mp ha).2
    by_cases hr' : a = k
    · subst a
      omega
    have h' := torusInfDist_triangle (x a) l.1 (x k)
    rw [torusInfDist_symm M l.1 (x k)] at h'
    have hx := sep a k hr'
    unfold radius Nat.dist at he' ha'
    omega
  have h₂ : joined x R j = A \ J := by
    ext l
    constructor
    · intro h
      refine Finset.mem_sdiff.mpr ⟨?_,h₁ l h⟩
      obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simp only [(rim_mem _ _ _ _).mp he];omega⟩⟩
    intro h
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨k,hk,?_⟩
    unfold rim
    rw [(pair_screen (x k) R j 0).2]
    exact Finset.mem_sdiff.mpr ⟨he,fun h ↦ hn (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)⟩
  have hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V := by
    apply outside_fixed (· ∈ J)
    intro l h
    obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
    refine (both_miss β R c b σ x l ?_).2
    have hh := (pair_buffer hr (i := 0) (D := j) (by simpa using hj)
      (cover (x k) R 1) (cover (x k) R 1)).2 l he
    intro a
    by_cases eq : a = k
    · exact hh.2 (x a) (.inl (congrArg x eq))
    exact hh.2 (x a) (.inr (sep a k eq))
  refine ⟨A, ?_, ?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hl
    · rw [h₂]
      exact Finset.sdiff_subset
    intro l h
    obtain ⟨k, hk, he⟩ := Finset.mem_biUnion.mp h
    exact hs.1 (Finset.mem_biUnion.mpr ⟨k, hk, inclusion (x k) R hl he⟩)
  intro t
  rw [h₂]
  exact wall_thin β t hc (f := fun V ↦ Y V - average β t Y blank Y)
    (hc.sub continuous_const) hs blank (fun _ _ h ↦ ⟨hy _ _ h, by rw [hy _ _ h]⟩)

theorem held_history (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    History β (origin β R c b σ x u v) u (rim x R) (R / 32) := by
  intro j hj
  let Y := origin β R c b σ x u v
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hi : (0 + 1) * j ≤ R / 32 := by simpa using hj
  obtain ⟨h₁, h₂⟩ := pair_buffer hr hi hu hv
  obtain ⟨h₃, h₄⟩ := pair_screen x R j 0
  have hy (U V : Ω) (h : ∀ l ∉ insidePair x R j 0, U l = V l) : Y U = Y V :=
    buffered_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) h₁
      (fun l hh _ ↦ (h₂ l hh).2 x (Or.inl rfl)) U V h
  refine ⟨throughPair x R j 0, ?_, ?_⟩
  · intro i h
    rcases h.eq_or_lt with rfl | hl
    · unfold rim
      rw [h₄]
      exact Finset.sdiff_subset
    exact (inclusion x R hl).trans h₃.1
  intro t
  unfold rim
  rw [h₄]
  exact wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y)
    (hc.sub continuous_const) h₃ u (fun _ _ h ↦ ⟨hy _ _ h, by rw [hy _ _ h]⟩)

theorem history_test (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e i : ℕ} (h : History β Y u T e)
    (hi : i ≤ e) {f : Ω → ℝ} (hf : Continuous f)
    (hd : ∀ V W, (∀ j ≤ i, wallSignal β t Y u (T j) V = wallSignal β t Y u (T j) W) →
      f V = f W) :
    pairing β t Y u f (wallSignal β t Y u (T i)) = covPath β Y u Set.univ f t := by
  obtain ⟨A, hA, he⟩ := h i hi
  rw [he]
  exact (wall_test β t hc hf u A fun V W ↦
    hd _ _ fun j hj ↦ signal_fixed β t Y u (hA j hj) u V W).symm

/-- Positive running maximum, with zero included. -/
def running (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (running X k) (X (k+1))

theorem running_ct {P : Type} [TopologicalSpace P] {X : ℕ → P → ℝ}
    (hx : ∀ i, Continuous (X i)) (k : ℕ) :
    Continuous fun V ↦ running (fun i ↦ X i V) k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.max (hx _)

theorem running_congr {X Z : ℕ → ℝ} {k : ℕ} (h : ∀ i ≤ k, X i = Z i) :
    running X k = running Z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [running, running, ih (fun i hi ↦ h i (by omega)), h _ le_rfl]

theorem running_nonneg (X : ℕ → ℝ) (k : ℕ) : 0 ≤ running X k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_max_of_le_left ih

theorem running_ge {X : ℕ → ℝ} (h₀ : X 0 = 0) {i k : ℕ} (hi : i ≤ k) :
    X i ≤ running X k ∧ 0 ≤ running X k := by
  induction k with
  | zero => rw [show i = 0 by omega, h₀, running]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [running]
    have hpos := running_nonneg X k
    refine ⟨?_, le_max_of_le_left hpos⟩
    rcases hi.eq_or_lt with rfl | hl
    · exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega)).1

/-- The discrete maximal inequality under the very same normalized
law. The predictable test is a function of all previous records. -/
theorem running_bound (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Continuous (X i)) (k : ℕ)
    (h : ∀ i < k, ∀ f : Ω → ℝ, Continuous f →
      (∀ V W, (∀ j ≤ i, X j V = X j W) → f V = f W) →
      pairing β t Y u f (X (i+1)) = pairing β t Y u f (X i)) :
    let A := fun V ↦ running (fun i ↦ X i V) k
    average β t Y u (fun V ↦ A V ^ 2) ≤ 4 * average β t Y u (fun V ↦ X k V ^ 2) := by
  let Z := fun i V ↦ running (fun j ↦ X j V) i
  have hz (i) : Continuous (Z i) := running_ct hx i
  have hs (i : ℕ) (hi : i ≤ k) :
      average β t Y u (fun V ↦ Z i V ^ 2) ≤ 2 * pairing β t Y u (Z i) (X i) := by
    induction i with
    | zero =>
      simp only [Z, running, pairing, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)]
      simp
    | succ i ih =>
      have he := h i hi (Z i) (hz i) (fun _ _ h' ↦ running_congr h')
      let f := fun j V ↦ Z j V ^ 2 - 2 * (Z j V * X (i+1) V)
      have hf (j) : Continuous (f j) := ((hz j).pow 2).sub
        (continuous_const.mul ((hz j).mul (hx (i+1))))
      have hl := ordered_mean β t hc u (hf (i+1)) (hf i) (fun V ↦ by
        change max (Z i V) (X (i+1) V) ^ 2 -
          2 * (max (Z i V) (X (i+1) V) * X (i+1) V) ≤
          Z i V ^ 2 - 2 * (Z i V * X (i+1) V)
        rcases le_total (Z i V) (X (i+1) V) with hv | hv
        · rw [max_eq_right hv]
          linarith only [sq_nonneg (Z i V - X (i+1) V)]
        rw [max_eq_left hv])
      have e (j) : average β t Y u (f j) =
          average β t Y u (fun V ↦ Z j V ^ 2) - 2 * pairing β t Y u (Z j) (X (i+1)) := by
        unfold f pairing
        rw [avg_sub β t hc u (f := fun V ↦ Z j V ^ 2)
          (g := fun V ↦ 2 * (Z j V * X (i+1) V)) ((hz j).pow 2)
          (continuous_const.mul ((hz j).mul (hx (i+1)))),
          expectation_scale β t hc u (f := fun V ↦ Z j V * X (i+1) V) ((hz j).mul (hx (i+1)))]
      rw [e, e, he] at hl
      linarith only [hl, ih (by omega)]
  intro A
  have hm := square_minorant β t hc u (hz k) (hx k) (1/2)
  have ha := hs k le_rfl
  change average β t Y u (fun V ↦ Z k V ^ 2) ≤ 4 * average β t Y u (fun V ↦ X k V ^ 2)
  simp only [pairing, sq] at hm ha ⊢
  linarith only [hm, ha]

def excursion (F : ℕ → ℝ) (k : ℕ) :=
  (running (fun j ↦ F j - F 0) k)^2 + (running (fun j ↦ F 0 - F j) k)^2

/-- A nonzero value requires agreement of sign and relative size at
every intermediate radius on this field. -/
def common (F : ℕ → ℝ) (k : ℕ) := max 0 (F 0 ^ 2 - 4 * excursion F k)

theorem excursion_ge (F : ℕ → ℝ) {k i : ℕ} (hi : i ≤ k) :
    (F i - F 0)^2 ≤ excursion F k := by
  have h₁ := running_ge (X := fun i ↦ F i - F 0) (sub_self _) hi
  have h₂ := running_ge (X := fun i ↦ F 0 - F i) (sub_self _) hi
  unfold excursion
  rcases le_total (F 0) (F i) with he | he
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr he) h₁.1 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  rw [← neg_sub (F 0), neg_sq]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr he) h₂.1 2).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem common_implies {F : ℕ → ℝ} {k : ℕ} (h : 0 < common F k) (i : ℕ) (hi : i ≤ k) :
    2 * |F i - F 0| < |F 0| ∧ 0 < F i * F 0 := by
  have hm := excursion_ge F hi
  have hh := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
    rw [mul_pow, sq_abs, sq_abs]
    linarith only [hh, hm]
  linarith only [hh, hm, sq_nonneg (F i), sq_nonneg (F 0)]

theorem excursion_ct {P : Type} [TopologicalSpace P] {F : ℕ → P → ℝ}
    (hf : ∀ i, Continuous (F i)) (k : ℕ) :
    Continuous fun V ↦ excursion (fun i ↦ F i V) k :=
  ((running_ct (X := fun i V ↦ F i V - F 0 V)
    (fun i ↦ (hf i).sub (hf 0)) k).pow 2).add
    ((running_ct (X := fun i V ↦ F 0 V - F i V)
      (fun i ↦ (hf 0).sub (hf i)) k).pow 2)

theorem common_ct {P : Type} [TopologicalSpace P] {F : ℕ → P → ℝ}
    (hf : ∀ i, Continuous (F i)) (k : ℕ) :
    Continuous fun V ↦ common (fun i ↦ F i V) k :=
  continuous_const.max (((hf 0).pow 2).sub (continuous_const.mul (excursion_ct hf k)))

/-- The part charged to maximal excursions. A field with even one
sign failure or a relative discrepancy of at least one half pays its
whole initial square here. -/
def exception (F : ℕ → ℝ) (k : ℕ) := F 0 ^ 2 - common F k

theorem charge_failure {F : ℕ → ℝ} {k i : ℕ} (hi : i ≤ k)
    (h : |F 0| ≤ 2 * |F i - F 0| ∨ F i * F 0 ≤ 0) :
    exception F k = F 0 ^ 2 := by
  have hc : common F k = 0 := by
    refine le_antisymm (le_of_not_gt fun hh ↦ ?_) (le_max_left _ _)
    obtain ⟨h₁, h₂⟩ := common_implies hh i hi
    exact h.elim (not_le.mpr h₁) (not_le.mpr h₂)
  rw [exception, hc, sub_zero]

theorem exception_bounds (F : ℕ → ℝ) (k : ℕ) :
    exception F k ∈ Set.Icc (0 : ℝ) (4 * excursion F k) := by
  unfold exception common
  have he : 0 ≤ excursion F k := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨sub_nonneg.mpr (max_le (sq_nonneg _) (sub_le_self _ (by positivity))),
    sub_le_comm.mpr (le_max_right _ _)⟩

/-- A continuous majorant for the largest squared prediction on the
exceptional event. The index of the largest value can differ from the
index witnessing failure. -/
def tariff (F : ℕ → ℝ) (k : ℕ) := 10 * excursion F k

theorem charge_entire_run {F : ℕ → ℝ} {k : ℕ}
    (h : ∃ i ≤ k, |F 0| ≤ 2 * |F i - F 0| ∨ F i * F 0 ≤ 0) (j : ℕ) (hj : j ≤ k) :
    F j ^ 2 ≤ tariff F k := by
  obtain ⟨i, hi, hh⟩ := h
  have he := (exception_bounds F k).2
  rw [charge_failure hi hh] at he
  unfold tariff
  linarith only [he, excursion_ge F hj, sq_nonneg (F j - 2 * F 0)]

def pathAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a : ℕ) (U : Ω) (j : ℕ) :=
  wallSignal β t Y u (T (a+j)) U

def commonAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) :=
  average β t Y u (fun U ↦ common (pathAt β t Y u T a U) k)

def tariffAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) :=
  average β t Y u (fun U ↦ tariff (pathAt β t Y u T a U) k)

set_option maxHeartbeats 850000 in
-- The two predictable tests and three mean identities share one tilt.
theorem pay_exception (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e a k : ℕ} (h : History β Y u T e)
    (hk : a + k ≤ e) :
    let W := fun j ↦ wallEnergy β t Y u (T j)
    let D := average β t Y u (fun U ↦ exception (pathAt β t Y u T a U) k)
    D = W a - commonAt β t Y u T a k ∧ D ∈ Set.Icc (0 : ℝ) (32 * (W (a+k) - W a)) ∧
    tariffAt β t Y u T a k ∈ Set.Icc (0 : ℝ) (80 * (W (a+k) - W a)) := by
  intro W D
  let F := fun j ↦ wallSignal β t Y u (T (a+j))
  let X := fun j U ↦ F j U - F 0 U
  let Z := fun j U ↦ F 0 U - F j U
  have hf (j) : Continuous (F j) := wallSignal_cont β t hc u _
  have hx (j) : Continuous (X j) := (hf j).sub (hf 0)
  have hz (j) : Continuous (Z j) := (hf 0).sub (hf j)
  have hm (i : ℕ) (hi : i < k) (f : Ω → ℝ) (cf : Continuous f)
      (hd : ∀ V W, (∀ j ≤ i, F j V = F j W) → f V = f W) :
      pairing β t Y u f (F (i+1)) = pairing β t Y u f (F i) := by
    exact (history_test β t hc h (show a+(i+1) ≤ e by omega) cf
      (fun V W he ↦ hd V W fun j _ ↦ he (a+j) (by omega))).trans
      (history_test β t hc h (show a+i ≤ e by omega) cf
        (fun V W he ↦ hd V W fun j _ ↦ he (a+j) (by omega))).symm
  have h₁ := running_bound β t hc u X hx k (by
    intro i hi f cf hd
    have he := hm i hi f cf (fun V W hv ↦ hd V W fun j hj ↦
      congrArg₂ (· - ·) (hv j hj) (hv 0 (Nat.zero_le _)))
    unfold X
    rw [sub_right β t hc u (hf _) (hf _) cf, sub_right β t hc u (hf _) (hf _) cf, he])
  have h₂ := running_bound β t hc u Z hz k (by
    intro i hi f cf hd
    have he := hm i hi f cf (fun V W hv ↦ hd V W fun j hj ↦
      congrArg₂ (· - ·) (hv 0 (Nat.zero_le _)) (hv j hj))
    unfold Z
    rw [sub_right β t hc u (hf _) (hf _) cf, sub_right β t hc u (hf _) (hf _) cf, he])
  have hpair : pairing β t Y u (F 0) (F k) = W a := by
    have he : pairing β t Y u (F 0) (F k) = pairing β t Y u (F 0) (F 0) :=
      (history_test β t hc h hk (hf 0) (fun _ _ e ↦ e a (by omega))).trans
        (history_test β t hc h (show a ≤ e by omega) (hf 0) (fun _ _ e ↦ e a le_rfl)).symm
    rw [he]
    simp only [pairing, W, F, wallEnergy, Nat.add_zero, sq]
  have ex : average β t Y u (fun V ↦ X k V ^ 2) = W (a+k) - W a := by
    unfold X
    rw [cross_square β t hc u (hf k) (hf 0)]
    change W (a+k) + W a - 2 * pairing β t Y u (F 0) (F k) = _
    rw [hpair]
    ring
  have ez : average β t Y u (fun V ↦ Z k V ^ 2) = W (a+k) - W a := by
    rw [← ex]
    exact congrArg (average β t Y u) (funext fun V ↦ by unfold Z X; ring)
  let A := fun V ↦ excursion (pathAt β t Y u T a V) k
  let B := fun V ↦ common (pathAt β t Y u T a V) k
  have ca : Continuous A := excursion_ct hf k
  have cb : Continuous B := common_ct hf k
  have cd : Continuous (fun U ↦ exception (pathAt β t Y u T a U) k) :=
    ((hf 0).pow 2).sub cb
  have ha : average β t Y u A ≤ 8 * (W (a+k) - W a) := by
    let P := fun V ↦ running (fun i ↦ X i V) k
    let N := fun V ↦ running (fun i ↦ Z i V) k
    change average β t Y u (fun V ↦ P V ^ 2 + N V ^ 2) ≤ _
    have cp : Continuous P := running_ct hx k
    have cn : Continuous N := running_ct hz k
    rw [expectation_add β t hc u (f := fun V ↦ P V ^ 2) (g := fun V ↦ N V ^ 2)
      (cp.pow 2) (cn.pow 2)]
    change average β t Y u (fun V ↦ P V ^ 2) ≤ 4 * average β t Y u (fun V ↦ X k V ^ 2) at h₁
    change average β t Y u (fun V ↦ N V ^ 2) ≤ 4 * average β t Y u (fun V ↦ Z k V ^ 2) at h₂
    rw [ex] at h₁
    rw [ez] at h₂
    linarith only [h₁, h₂]
  have hb : tariffAt β t Y u T a k ∈ Set.Icc (0 : ℝ) (80 * (W (a+k) - W a)) := by
    have hn := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const ca
      (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at hn
    change average β t Y u (fun V ↦ 10 * A V) ∈ _
    rw [expectation_scale β t hc u ca]
    exact ⟨by positivity, by linarith only [ha]⟩
  refine ⟨avg_sub β t hc u ((hf 0).pow 2) cb, ⟨?_, ?_⟩, hb⟩
  · have hh := ordered_mean β t hc u (f := fun _ ↦ 0) continuous_const cd
      (fun U ↦ (exception_bounds _ _).1)
    rwa [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at hh
  have hh := ordered_mean β t hc u cd (g := fun V ↦ 4 * A V) (continuous_const.mul ca)
    (fun U ↦ (exception_bounds _ _).2)
  rw [expectation_scale β t hc u ca] at hh
  exact hh.trans (by linarith only [ha])

/-- Include index zero in the maximum of squares. -/
def largest (F : ℕ → ℝ) (k : ℕ) :=
  max (F 0 ^ 2) (running (fun i ↦ F i ^ 2) k)

theorem largest_le {F : ℕ → ℝ} {k : ℕ} {r : ℝ} (h : ∀ i ≤ k, F i ^ 2 ≤ r) :
    largest F k ≤ r := by
  have h₀ := h 0 (Nat.zero_le _)
  refine max_le h₀ ?_
  induction k with
  | zero => exact (sq_nonneg _).trans h₀
  | succ k ih =>
    exact max_le (ih (fun i hi ↦ h i (by omega))) (h _ le_rfl)

theorem le_largest (F : ℕ → ℝ) {k i : ℕ} (hi : i ≤ k) : F i ^ 2 ≤ largest F k := by
  unfold largest
  induction k with
  | zero => rw [show i = 0 by omega]; exact le_max_left _ _
  | succ k ih =>
    rw [running]
    rcases hi.eq_or_lt with rfl | hl
    · exact le_max_of_le_right (le_max_right _ _)
    exact (ih (by omega)).trans (max_le_max le_rfl (le_max_left _ _))

def failed (F : Ω → ℕ → ℝ) (k : ℕ) :=
  {V | ∃ i ≤ k, |F V 0| ≤ 2 * |F V i - F V 0| ∨ F V i * F V 0 ≤ 0}

theorem failed_measurable {F : Ω → ℕ → ℝ} (hf : ∀ j, Continuous fun V ↦ F V j) (k : ℕ) :
    MeasurableSet (failed F k) := by
  simp only [failed, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun j ↦ ?_
  by_cases hj : j ≤ k
  · simp only [hj, true_and]
    exact ((isClosed_le (hf 0).abs (continuous_const.mul ((hf j).sub (hf 0)).abs)).union
      (isClosed_le ((hf j).mul (hf 0)) continuous_const)).measurableSet
  simp [hj]

theorem masked_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S : Set Ω} (hs : MeasurableSet S) (h : ∀ U, S.indicator f U ≤ g U) :
    average β t Y u (S.indicator f) ≤ average β t Y u g := by
  let W := wilsonBoltzmann4D (charPlaq G su2FundRep) β (N := cube4 M)
  let Z := PinnedHeadTest4D.tilt Y t
  have hw : Continuous W := continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β
  have hz : Continuous Z := tilt_cont t hc
  have hu : Continuous (fill u) := pin_field u
  have hi := (integrable_cont (ν := linkHaar4D G (cube4 M))
    ((hw.mul (hz.mul hf)).comp hu)).indicator
    (hs.preimage hu.measurable)
  have he : (fill u ⁻¹' S).indicator ((W * (Z * f)) ∘ fill u) =
      fun V ↦ W (fill u V) * (Z (fill u V) * S.indicator f (fill u V)) := by
    funext V
    by_cases hv : fill u V ∈ S <;> simp [hv]
  rw [he] at hi
  refine div_le_div_of_nonneg_right ?_ (denominator_pos β t hc u).le
  refine integral_mono hi (integrable_cont ((hw.mul (hz.mul hg)).comp hu)) fun U ↦ ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le)
    (wilsonBoltzmann4D_pos _ _ _).le

theorem exceptional_maximum (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e a k : ℕ} (h : History β Y u T e)
    (hk : a + k ≤ e) :
    let F := pathAt β t Y u T a
    let P := average β t Y u ((failed F k).indicator (fun U ↦ largest (F U) k))
    P ≤ tariffAt β t Y u T a k ∧
    tariffAt β t Y u T a k ≤ 80 * (wallEnergy β t Y u (T (a+k)) - wallEnergy β t Y u (T a)) := by
  intro F P
  have hf (j) : Continuous (fun V ↦ F V j) := wallSignal_cont β t hc u _
  have ht : Continuous (fun V ↦ tariff (F V) k) :=
    continuous_const.mul (excursion_ct (F := fun i V ↦ F V i) hf k)
  have hp : Continuous (fun V ↦ largest (F V) k) :=
    ((hf 0).pow 2).max (running_ct (X := fun i V ↦ F V i ^ 2) (fun i ↦ (hf i).pow 2) k)
  refine ⟨masked_mean β t hc u hp ht (failed_measurable hf k) ?_,
    (pay_exception β t hc h hk).2.2.2⟩
  intro U
  by_cases he : U ∈ failed F k
  · rw [Set.indicator_of_mem he]
    exact largest_le (charge_entire_run he)
  rw [Set.indicator_of_notMem he]
  unfold tariff excursion
  positivity

def slice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a : ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ wallEnergy β s Y u (T a)) t

def commonSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a k : ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ commonAt β s Y u T a k) t

def tariffSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a k : ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ tariffAt β s Y u T a k) t

theorem masked {S : Set ℝ} (hs : MeasurableSet S) {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (S.indicator f) volume 0 1 :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi).indicator hs)

theorem common_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) :
    IntervalIntegrable (fun t ↦ commonAt β t Y u T a k) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  have hf (i : ℕ) : Continuous (fun z : I₁ × Ω ↦ wallSignal β z.1 Y u (T (a+i)) z.2) :=
    signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ common (pathAt β t Y u T a V) k)
    (common_ct (F := fun i (z : I₁ × Ω) ↦ wallSignal β z.1 Y u (T (a+i)) z.2) hf k)

theorem tariff_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (a k : ℕ) :
    IntervalIntegrable (fun t ↦ tariffAt β t Y u T a k) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  have hf (i : ℕ) : Continuous (fun z : I₁ × Ω ↦ wallSignal β z.1 Y u (T (a+i)) z.2) :=
    signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ tariff (pathAt β t Y u T a V) k)
    (continuous_const.mul (excursion_ct
      (F := fun i (z : I₁ × Ω) ↦ wallSignal β z.1 Y u (T (a+i)) z.2) hf k))

theorem slice_bounds (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    {w : ℝ} (hw : w ∈ I₁) (a : ℕ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    slice β Y u T S w a ∈ Set.Icc (0 : ℝ) H := by
  constructor
  · apply intervalIntegral.integral_nonneg hw.1
    intro t _
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      exact wall_nonneg β t hc u _
    rw [Set.indicator_of_notMem h]
  have hv := (remaining_cont β hc u).intervalIntegrable (μ := volume) 0 1
  refine le_trans ?_ ((intervalIntegral.integral_mono_interval le_rfl hw.1 hw.2
    (.of_forall fun t ↦ remaining_nonneg β t hc u) hv).trans (held_pressure β hc u ho))
  refine intervalIntegral.integral_mono_on hw.1
    (restrict_time le_rfl hw.1 hw.2 (masked hs (energy_time β hc u _)))
    (restrict_time le_rfl hw.1 hw.2 hv) ?_
  intro t _
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem ht]
    exact terminal_le β t hc u _
  rw [Set.indicator_of_notMem ht]
  exact remaining_nonneg β t hc u

theorem integrated_exception (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {e a k : ℕ} (h : History β Y u T e)
    (hk : a + k ≤ e) {S : Set ℝ} (hs : MeasurableSet S) {w : ℝ} (hw : w ∈ I₁) :
    let I := slice β Y u T S w
    let B := tariffSlice β Y u T S w a k
    0 ≤ B ∧ 113 * I a + B ≤ commonSlice β Y u T S w a k + 112 * I (a+k) := by
  let F := fun i ↦ S.indicator (fun t ↦ wallEnergy β t Y u (T i))
  let C := S.indicator (fun t ↦ commonAt β t Y u T a k)
  let B := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  have hi (i) : IntervalIntegrable (F i) volume 0 w :=
    restrict_time le_rfl hw.1 hw.2 (masked hs (energy_time β hc u _))
  have hg : IntervalIntegrable C volume 0 w :=
    restrict_time le_rfl hw.1 hw.2 (masked hs (common_time β hc u T a k))
  have hb : IntervalIntegrable B volume 0 w :=
    restrict_time le_rfl hw.1 hw.2 (masked hs (tariff_time β hc u T a k))
  have h₁ (t : ℝ) : 0 ≤ B t ∧ 113 * F a t + B t ≤ C t + 112 * F (a+k) t := by
    by_cases ht : t ∈ S
    · simp only [F, C, B, Set.indicator_of_mem ht]
      obtain ⟨he, ⟨_, he'⟩, hn, hu⟩ := pay_exception β t hc h hk
      exact ⟨hn, by linarith only [he, he', hu]⟩
    simp [F, C, B, ht]
  intro I P
  refine ⟨intervalIntegral.integral_nonneg hw.1 (fun t _ ↦ (h₁ t).1), ?_⟩
  have h₂ := intervalIntegral.integral_mono_on hw.1 (((hi a).const_mul 113).add hb)
    (hg.add ((hi (a+k)).const_mul 112)) (fun t _ ↦ (h₁ t).2)
  rw [intervalIntegral.integral_add ((hi a).const_mul 113) hb,
    intervalIntegral.integral_add hg ((hi (a+k)).const_mul 112),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h₂
  exact h₂

def ratio : ℝ := 112 / 113

def rounds (R : ℕ) := 112 * (Nat.log 2 R + 1) * 6

def span (R J : ℕ) := J / rounds R

theorem tail_discount (R : ℕ) : (R : ℝ)^6 * ratio ^ rounds R ≤ 1 := by
  have hd : (2 : ℝ) ≤ (113 / 112 : ℝ)^112 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/112 by norm_num) 112
    convert h using 1 <;> norm_num
  have h : (R : ℝ) ≤ 2^(Nat.log 2 R + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  have hh : (R : ℝ)^6 ≤ (113 / 112 : ℝ) ^ rounds R := by
    rw [rounds, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (h.trans (pow_le_pow_left₀ (by norm_num) hd _)) _
  refine (mul_le_mul_of_nonneg_right hh (by unfold ratio; positivity :
    0 ≤ ratio ^ rounds R)).trans_eq ?_
  rw [← mul_pow, show (113 / 112 : ℝ) * ratio = 1 by unfold ratio; norm_num, one_pow]

/-- One normalized geometric weight for each consecutive block. -/
def blocks (f : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, (ratio ^ j / 113) * f j

theorem aggregate (I C B : ℕ → ℝ) (m : ℕ)
    (h : ∀ j < m, 0 ≤ B j ∧ 113 * I j + B j ≤ C j + 112 * I (j + 1)) :
    0 ≤ blocks B m ∧ I 0 + blocks B m ≤ blocks C m + ratio^m * I m := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    obtain ⟨hn, hu⟩ := h m (by omega)
    obtain ⟨h₁, h₂⟩ := ih (fun j hj ↦ h j (by omega))
    simp only [blocks, Finset.sum_range_succ, pow_succ] at h₁ h₂ ⊢
    have hr : 0 ≤ ratio ^ m / 113 := by unfold ratio; positivity
    refine ⟨add_nonneg h₁ (mul_nonneg hr hn), ?_⟩
    have he := mul_le_mul_of_nonneg_left hu hr
    unfold ratio at he h₂ ⊢
    linarith only [he, h₂]

/-- The first four integrals go all the way to one. Only pass four
(zero based) ends at the cutoff. Each pass starts its own walk. -/
def five (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (f : Set ℝ → ℝ → ℕ → ℕ → ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, q^i * blocks
    (fun j ↦ f S (if i = 4 then cutoff β q R else 1) (i*D+j*k) k) (rounds R)

def kept (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) :=
  five β q R Y u T D J (commonSlice β Y u T)

def paid (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) :=
  five β q R Y u T D J (tariffSlice β Y u T)

set_option maxHeartbeats 800000 in
-- Match the five masked intervals and the last block of each walk.
theorem pay_five (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {D J R : ℕ} (hr : 0 < R)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : cutoff β q R ∈ I₁)
    (h : History β Y u T (4 * D + J))
    {H budget : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (hp : 5 * H ≤ (R : ℝ) ^ 6 * budget) :
    0 ≤ paid β q R Y u T D J ∧
    residual β q R Y u T D J + paid β q R Y u T D J ≤ kept β q R Y u T D J + budget := by
  let S := persistent β Y u T (4*D) J R
  have hs : MeasurableSet S := persistent_measurable β hc u T _ _ _
  let m := rounds R
  let k := span R J
  let w := fun (i : ℕ) ↦ if i = 4 then cutoff β q R else 1
  let I := fun i j ↦ slice β Y u T S (w i) (i*D+j*k)
  let C := fun i j ↦ commonSlice β Y u T S (w i) (i*D+j*k) k
  let B := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  have ht (i : ℕ) (hi : i < 5) :
      0 ≤ q^i * blocks (B i) m ∧
      (R:ℝ)^6 * (q^i * I i 0 + q^i * blocks (B i) m - q^i * blocks (C i) m) ≤ H := by
    have hw : w i ∈ I₁ := by
      unfold w
      split
      · exact ha
      exact ⟨zero_le_one, le_rfl⟩
    have hf (j : ℕ) (hj : j < m) :
        0 ≤ B i j ∧ 113 * I i j + B i j ≤ C i j + 112 * I i (j+1) := by
      have h₁ : (j+1)*k ≤ J := (Nat.mul_le_mul_right k hj).trans (by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self J m)
      have h₂ := Nat.mul_le_mul_right D (show i ≤ 4 by omega)
      rw [Nat.succ_mul] at h₁
      have he := integrated_exception β hc h
        (show i*D+j*k+k ≤ 4*D+J by omega) hs hw
      unfold I
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact he
    obtain ⟨hn, hu⟩ := aggregate (I i) (C i) (B i) m hf
    have hq' := pow_nonneg hq.1 i
    refine ⟨mul_nonneg hq' hn, ?_⟩
    have hi' : I i m ∈ Set.Icc (0:ℝ) H := slice_bounds β hc u T hs hw _ ho
    have hd : (R:ℝ)^6 * (ratio^m * I i m) ≤ H := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left hi'.1 (tail_discount R)).trans hi'.2
    apply le_trans _ hd
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_add, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu) hq').trans
      (mul_le_of_le_one_left (mul_nonneg (by unfold ratio; positivity) hi'.1)
        (pow_le_one₀ hq.1 hq.2))
  have he : residual β q R Y u T D J = ∑ i ∈ Finset.range 5, q^i * I i 0 := by
    simp only [I, zero_mul, add_zero, WilsonFourShell4D.residual, slice, S, w]
  rw [he]
  refine ⟨Finset.sum_nonneg fun i hi ↦ (ht i (Finset.mem_range.mp hi)).1, ?_⟩
  change _ + (∑ i ∈ Finset.range 5, q^i * blocks (B i) m) ≤
    (∑ i ∈ Finset.range 5, q^i * blocks (C i) m) + _
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^6)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (b := ∑ _i ∈ Finset.range 5, H) (Finset.sum_le_sum ?_) (by simpa using hp)
  exact fun i hi ↦ (ht i (Finset.mem_range.mp hi)).2

/-- For every requested run length the same deterministic division
works for all tuple sizes, signs, assignments and passes. -/
theorem long_runs (D N : ℕ) :
    ∀ᶠ R : ℕ in atTop, N ≤ span R (R / 32 - 4 * D) := by
  have hs (i : ℕ) (hi : 4 ≤ i) : i^2 ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ 2]
      nlinarith
  let d := 86016 * N + 4
  filter_upwards [eventually_ge_atTop (2^d + 256*D + 64)] with R hR
  have hbase : 256*D + 64 ≤ R :=
    (show 256*D + 64 ≤ 2^d + 256*D + 64 from
      Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hR
  let l := Nat.log 2 R
  have hl : d ≤ l := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have h₁ := (hs l (by unfold d at hl; omega)).trans
    (Nat.pow_log_le_self 2 (by omega : R ≠ 0))
  have h₂ : 86016 * N ≤ l := by unfold d at hl; omega
  have h₃ : 64 * (N * rounds R) ≤ R := by
    change 64 * (N * (112 * (l + 1) * 6)) ≤ R
    nlinarith [Nat.mul_le_mul_right l h₂]
  unfold span
  apply (Nat.le_div_iff_mul_le (by unfold rounds; positivity : 0 < rounds R)).mpr
  omega

/-- Remove a threshold that grows with the block index. The length
of the tilt interval is w and the pass weight is p. -/
def tall (w p L₀ : ℝ) (F : ℕ → ℝ) (k : ℕ) :=
  max 0 (p * common F k - L₀ / w)

theorem tall_support {w p L₀ : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hl : 0 ≤ L₀)
    {F : ℕ → ℝ} {k : ℕ} (h : 0 < tall w p L₀ F k) (j : ℕ) (hj : j ≤ k) :
    2 * |F j - F 0| < |F 0| ∧ 0 < F j * F 0 ∧ 3 * L₀ < 4 * w * p * F j ^ 2 := by
  have he := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hc : 0 < common F k := by
    by_contra! hn
    linarith only [he, mul_nonpos_of_nonneg_of_nonpos hp hn, div_nonneg hl hw.le]
  have hh := common_implies hc j hj
  refine ⟨hh.1, hh.2, ?_⟩
  have h₁ : 3 * common F k ≤ 4 * F j ^ 2 := by
    have hc' := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
    rw [common, max_eq_right hc'.le]
    linarith only [excursion_ge F hj, sq_nonneg (3 * F 0 - 4 * F j)]
  have h₂ := (div_lt_iff₀ hw).mp (sub_pos.mp he)
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw.le hp)]

def tallSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w p L₀ : ℝ) (a k : ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ average β s Y u
    (fun V ↦ tall w p L₀ (pathAt β s Y u T a V) k)) t

theorem threshold (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S) {w : ℝ} (hw : 0 < w)
    (hw₁ : w ≤ 1) (p : ℝ) {L₀ : ℝ} (hl : 0 ≤ L₀) (a k : ℕ) :
    p * commonSlice β Y u T S w a k ≤ tallSlice β Y u T S w p L₀ a k + L₀ := by
  let F := fun (t : ℝ) (U : Ω) ↦ pathAt β t Y u T a U
  let A := fun (t : ℝ) ↦ average β t Y u (fun V ↦ tall w p L₀ (F t V) k)
  let B := fun (t : ℝ) ↦ commonAt β t Y u T a k
  have ha : IntervalIntegrable A volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    have hf (i : ℕ) : Continuous (fun z : I₁ × Ω ↦ F z.1 z.2 i) :=
      signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ tall w p L₀ (F t V) k)
      (continuous_const.max ((continuous_const.mul
        (common_ct (F := fun i (z : I₁ × Ω) ↦ F z.1 z.2 i) hf k)).sub continuous_const))
  have h₁ : IntervalIntegrable (S.indicator A) volume 0 w :=
    restrict_time le_rfl hw.le hw₁ (masked hs ha)
  have h₂ : IntervalIntegrable (S.indicator B) volume 0 w :=
    restrict_time le_rfl hw.le hw₁ (masked hs (common_time β hc u T a k))
  have h₃ (t : ℝ) : p * S.indicator B t ≤ S.indicator A t + L₀ / w := by
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      have cf (i) : Continuous (fun V ↦ F t V i) := wallSignal_cont β t hc u _
      have cb := common_ct (F := fun i V ↦ F t V i) cf k
      have ca : Continuous (fun V ↦ tall w p L₀ (F t V) k) :=
        continuous_const.max ((continuous_const.mul cb).sub continuous_const)
      have he := ordered_mean β t hc u
        (f := fun V ↦ p * common (F t V) k - L₀ / w)
        ((continuous_const.mul cb).sub continuous_const) ca (fun V ↦ le_max_right _ _)
      rw [avg_sub β t hc u (f := fun V ↦ p * common (F t V) k) (g := fun _ ↦ L₀/w)
          (continuous_const.mul cb) continuous_const,
        expectation_scale β t hc u (f := fun V ↦ common (F t V) k) cb,
        mean_on_fiber β t hc u (fun _ ↦ L₀/w) (L₀/w) (fun _ ↦ rfl)] at he
      exact sub_le_iff_le_add.mp he
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero, zero_add]
    exact div_nonneg hl hw.le
  have h₄ := intervalIntegral.integral_mono_on hw.le (h₂.const_mul p)
    (h₁.add (intervalIntegrable_const (c := L₀/w))) (fun t _ ↦ h₃ t)
  rw [intervalIntegral.integral_add h₁ intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_div_cancel₀ _ hw.ne'] at h₄
  exact h₄

def floorAt (z : ℝ) (j : ℕ) := (225 / 224 : ℝ)^j * z

theorem floor_sum {z : ℝ} (h : 0 ≤ z) (m : ℕ) : blocks (floorAt z) m ≤ 2 * z := by
  suffices blocks (floorAt z) m + (225/226 : ℝ)^m * (2*z) = 2*z from
    (le_add_of_nonneg_right (by positivity)).trans_eq this
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks, Finset.sum_range_succ, pow_succ (225/226 : ℝ), floorAt]
    have he : ratio^m / 113 * ((225/224 : ℝ)^m * z) = (225/226 : ℝ)^m * z / 113 := by
      rw [show (225/226 : ℝ) = ratio * (225/224) by unfold ratio; norm_num, mul_pow]
      ring
    rw [he]
    unfold blocks at ih
    linarith only [ih]

def high (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (z : ℝ) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, blocks (fun j ↦ tallSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (q^i) (floorAt z j) (i*D+j*k) k) (rounds R)

theorem kept_high (β q : ℝ) {R : ℕ} (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    kept β q R Y u T D J ≤ high β q R Y u T D J z + 10 * z := by
  let S := persistent β Y u T (4*D) J R
  have hs := persistent_measurable β hc u T (4*D) J R
  let k := span R J
  have hh : 10*z = ∑ _i ∈ Finset.range 5, 2*z := by simp; ring
  rw [hh, high, kept, five, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let w := if i = 4 then cutoff β q R else 1
  have hw : 0 < w ∧ w ≤ 1 := by
    unfold w
    split
    · exact ⟨ha, ha'⟩
    exact ⟨zero_lt_one, le_rfl⟩
  refine le_trans ?_ (add_le_add le_rfl (floor_sum hz (rounds R)))
  unfold blocks
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_left_comm (q^i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (threshold β hc u T hs hw.1 hw.2 (q^i)
    (by unfold floorAt; positivity : 0 ≤ floorAt z j) (i*D+j*k) k)
      (by unfold ratio; positivity)

/-- On any tilt subinterval each component current increases with
depth under its own full law. -/
theorem current_mono (β : ℝ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {Y H : Ω → ℝ} (hy : Continuous Y) (hh : Continuous H)
    {u : L → Option G} {T Z A C : Finset L} (ht : Reads β Y u H T A)
    (hz : Reads β Y u H Z C) (h : A ⊆ C) :
    windowCurrent β a w Y u H T ≤ windowCurrent β a w Y u H Z := by
  refine intervalIntegral.integral_mono_on haw (restrict_time ha haw hw (along β hy hh u T))
    (restrict_time ha haw hw (along β hy hh u Z)) ?_
  intro t _
  rw [step_eq β t hy hh ht hz h]
  exact le_add_of_nonneg_right (square_pos β t hy u
    (f := fun V ↦ redraw β t H Z u H V - redraw β t H T u H V)
    ((redraw_cont β t hh hh _ _).sub (redraw_cont β t hh hh _ _)))

theorem excess_mono {x y : ℝ} (h : x ≤ y) :
    |y| - y ∈ Set.Icc (0:ℝ) (|x| - x) := by
  have ha := abs_add_le x (y-x)
  rw [show x + (y - x) = y by ring, abs_of_nonneg (sub_nonneg.mpr h)] at ha
  exact ⟨sub_nonneg.mpr (le_abs_self y), by linarith only [ha]⟩

theorem joint_excess (β : ℝ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R r d : ℕ} (hr : 128 ≤ R) (hrd : r ≤ d) (hd : d ≤ R / 32)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    let E := fun i ↦ windowEnergy β a w (source β R c b σ x) blank (joined x R i)
    jointAbs β a w R d c b σ x - E d ∈
      Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - E r) := by
  intro E
  have h (j : Fin n) : torusTerm β a w R r c b σ x j ≤ torusTerm β a w R d c b σ x j :=
    current_mono β ha haw hw (source_cont _ _ _ _ _ _) (source_cont _ _ _ _ _ _)
      (torus_reads β hr (hrd.trans hd) c b σ x sep j)
      (torus_reads β hr hd c b σ x sep j) (nest R hrd (x j)).1
  unfold E jointAbs
  rw [joint_net β ha haw hw hr hd c b σ x sep,
    joint_net β ha haw hw hr (hrd.trans hd) c b σ x sep,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg (fun j _ ↦ (excess_mono (h j)).1),
    Finset.sum_le_sum (fun j _ ↦ (excess_mono (h j)).2)⟩

theorem held_excess (β : ℝ) {a w : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R r d : ℕ} (hr : 128 ≤ R) (hrd : r ≤ d) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let E := fun i ↦ windowEnergy β a w (origin β R c b σ x u v) u (rim x R i)
    mixedAbs β a w R d c b σ x u v - E d ∈
      Set.Icc (0:ℝ) (mixedAbs β a w R r c b σ x u v - E r) := by
  intro E
  have hy := mixed_cont β (source_cont β R c (fun _ : Fin 1 ↦ b)
    (fun _ ↦ σ) (fun _ ↦ x)) u v
  have h := held_reads β hr (hrd.trans hd) c b σ x hu hv
  have k := held_reads β hr hd c b σ x hu hv
  have h₁ : heldCore β a w R r c b σ x u v ≤ heldCore β a w R d c b σ x u v :=
    current_mono β ha haw hw hy (source_cont _ _ _ _ _ _) h.1 k.1 (nest R hrd x).1
  have h₂ : heldEdge β a w R r c b σ x u v ≤ heldEdge β a w R d c b σ x u v :=
    current_mono β ha haw hw hy (edge_cont _ _ _) h.2 k.2 (nest R hrd x).2
  unfold E mixedAbs
  rw [held_net β ha haw hw hr hd c b σ x hu hv,
    held_net β ha haw hw hr (hrd.trans hd) c b σ x hu hv,
    add_sub_add_comm, add_sub_add_comm]
  exact ⟨add_nonneg (excess_mono h₁).1 (excess_mono h₂).1,
    add_le_add (excess_mono h₁).2 (excess_mono h₂).2⟩

/-- Keep the conditional variance debit at the exterior. Its size,
including its contribution with a negative sign, is controlled on a
time interval by the squared oscillation of the edge alone. -/
theorem exterior_window {β q a w : ℝ} (hb : 1 ≤ β) (ha : 0 ≤ a)
    (haw : a ≤ w) (hw : w ≤ 1) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (hM : R / 2 < M) (ha' : cutoff β q R ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    q^4 * |heldEdge β a w R d c b σ x u v| ≤
      20736 / (β * R) + 20736^2 * cutoff β q R * ((w-a) * (R:ℝ)^2) := by
  let Y := origin β R c b σ x u v
  let Z := edge β u v
  let T := outward R d x
  let L₀ := ∫ t in a..w, debitAt β Y u Z T t
  let E := heldEdge β a w R d c b σ x u v
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hz : Continuous Z := edge_cont _ _ _
  let H := 20736 * |β| * (R:ℝ)^3
  have h (t) : debitAt β Y u Z T t ≤ H^2 := by
    have hl := ordered_mean β t hy u (vWall_cont β t hz u T)
      (g := fun _ ↦ H^2) continuous_const
      (fun V ↦ remaining_le β t hz (fasten T u V) (WilsonInnerRecord4D.edge_range β hr hM hu hv))
    rwa [mean_on_fiber β t hy u (fun _ ↦ H^2) (H^2) (fun _ ↦ rfl)] at hl
  have hi := intervalIntegral.integral_mono_on haw
    (restrict_time ha haw hw (WilsonLocalDebit4D.debit_time β hy hz u T))
    intervalIntegrable_const (fun t _ ↦ h t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  change L₀ ≤ (w-a) * H^2 at hi
  obtain ⟨h₁, h₂, _, h₃, _⟩ := WilsonFifthTime4D.outer_current hb ha haw hw
    hr hd hM ha' c b σ x hu hv
  rw [h₁, show ∀ x y z : ℝ, x + y - (x - z) = y + z by intros; ring] at h₃
  change |q^4 * (E + L₀)| ≤ _ at h₃
  have hp : 0 ≤ q^4 := by positivity
  have hc : |q^4 * L₀| ≤ 20736^2 * cutoff β q R * ((w-a) * (R:ℝ)^2) := by
    rw [abs_of_nonneg (mul_nonneg hp h₂)]
    refine (mul_le_mul_of_nonneg_left hi hp).trans_eq ?_
    unfold H cutoff
    rw [abs_of_nonneg (zero_le_one.trans hb)]
    ring
  have hd' := (abs_sub_le (q^4 * (E + L₀)) 0 (q^4 * L₀))
  rw [sub_zero, zero_sub, abs_neg, mul_add, add_sub_cancel_right] at hd'
  rw [abs_mul, abs_of_nonneg hp] at hd'
  rw [mul_add] at h₃
  exact hd'.trans (add_le_add h₃ hc)

theorem short_excess {β q ε a w : ℝ} (hb : 1 ≤ β) (he : 0 < ε)
    (hb' : 41472 / ε ≤ β) (ha : 0 ≤ a) (haw : a ≤ w) (hw : w ≤ 1)
    {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32) (hM : R / 2 < M)
    (ha' : cutoff β q R ≤ 1) (hc : cutoff β q R ≤ ε / (2 * 20736 ^ 2))
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (ht : (w - a) * (R : ℝ) ^ 2 ≤ 1) :
    let A := mixedAbs β a w R d c b σ x u v
    let I := windowEnergy β a w (origin β R c b σ x u v) u (rim x R d)
    q^4 * |heldEdge β a w R d c b σ x u v| ≤ ε ∧
    q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε) := by
  intro A I
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hβ : 0 < β := zero_lt_one.trans_le hb
  have h₁ : 20736 / (β * R) ≤ ε / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < β * R)).mpr
    linarith only [(div_le_iff₀ he).mp hb',
      mul_le_mul_of_nonneg_left hR (mul_pos hβ he).le]
  have h₂ := mul_le_of_le_one_right
    (show 0 ≤ 20736^2 * cutoff β q R by unfold cutoff; positivity) ht
  have h₃ := exterior_window hb ha haw hw hr hd hM ha' c b σ x hu hv
  have h₄ : q^4 * |heldEdge β a w R d c b σ x u v| ≤ ε := by
    linarith only [h₁, h₂, h₃, hc]
  refine ⟨h₄, mul_nonneg (by positivity)
    (held_excess β ha haw hw hr le_rfl hd c b σ x hu hv).1, ?_⟩
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg haw fun t _ ↦
    wall_nonneg β t (mixed_cont _ (source_cont _ _ _ _ _ _) _ _) u _
  let F := heldCore β a w R d c b σ x u v
  let E := heldEdge β a w R d c b σ x u v
  have heq : I = F + E := held_net β ha haw hw hr hd c b σ x hu hv
  have hh := abs_sub_le I 0 E
  rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hi, heq, add_sub_cancel_right] at hh
  have h₅ : A - I ≤ 2 * |E| := by
    change |F| + |E| - I ≤ _
    linarith only [hh, heq]
  exact (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ q^4)).trans
    (by change q^4 * |E| ≤ ε at h₄; linarith only [h₄])

/-- A constant shift on the actual pinned fiber still cancels after
any further fastening from that fiber. -/
theorem shifted_read {Y Z f g : Ω → ℝ} {u : L → Option G} {A : ℝ}
    (s : shiftOn u Y Z A) (β t : ℝ) (T : Finset L) (U : Ω)
    (h : ∀ V, f (fill u V) = g (fill u V)) :
    redraw β t Y T u f (fill u U) = redraw β t Z T u g (fill u U) := by
  let k := fasten T u (fill u U)
  have eq (W : Ω) : fill u (fill k W) = fill k W := by
    funext l
    by_cases hl : l ∈ T <;> cases he : u l <;> simp [fill,k,fasten,he,hl]
  have sk : shiftOn k Y Z A := fun W ↦ by simpa only [eq] using s (fill k W)
  exact sk.test β t fun W ↦ by simpa only [eq] using h (fill k W)

theorem shifted_path {Y Z : Ω → ℝ} {u : L → Option G} {A : ℝ} (s : shiftOn u Y Z A)
    (β t : ℝ) (hz : Continuous Z) (T : ℕ → Finset L) (a : ℕ) (U : Ω) :
    pathAt β t Y u T a (fill u U) = pathAt β t Z u T a (fill u U) := by
  funext j
  unfold pathAt wallSignal
  apply shifted_read s
  intro V
  simp only [s V, s.center β t hz, add_sub_add_right_eq_sub]

theorem shifted_fraction {Y Z : Ω → ℝ} {u : L → Option G} {A : ℝ} (s : shiftOn u Y Z A)
    (β t : ℝ) (hz : Continuous Z) (T B : Finset L) :
    fractionKept β t Y u T B = fractionKept β t Z u T B := by
  rw [fractionKept, fractionKept, s.wall β t hz]
  congr 1
  have he (U : Ω) : wallSignal β t Y u T (fill u U) = wallSignal β t Z u T (fill u U) :=
    congrFun (shifted_path s β t hz (fun _ ↦ T) 0 U) 0
  unfold nextAt WilsonReturnBand4D.cost2 pairing
  apply s.test
  intro U
  simp only [shifted_read s β t B U he]

theorem shifted_budget {Y Z : Ω → ℝ} {u : L → Option G} {A : ℝ} (s : shiftOn u Y Z A)
    (β q : ℝ) (hz : Continuous Z) (T : ℕ → Finset L) (D J R : ℕ) :
    persistent β Y u T (4*D) J R = persistent β Z u T (4*D) J R ∧
    residual β q R Y u T D J = residual β q R Z u T D J ∧
    kept β q R Y u T D J = kept β q R Z u T D J ∧
    paid β q R Y u T D J = paid β q R Z u T D J ∧
    ∀ z, high β q R Y u T D J z = high β q R Z u T D J z := by
  have hs : persistent β Y u T (4*D) J R = persistent β Z u T (4*D) J R := by
    simp only [persistent, survival, shifted_fraction s β _ hz]
  have hc (t a k) : commonAt β t Y u T a k = commonAt β t Z u T a k :=
    s.test β t fun V ↦ congrArg (fun F ↦ common F k) (shifted_path s β t hz T a V)
  have ht (t a k) : tariffAt β t Y u T a k = tariffAt β t Z u T a k :=
    s.test β t fun V ↦ congrArg (fun F ↦ tariff F k) (shifted_path s β t hz T a V)
  have he (t w p L₀ a k) :
      average β t Y u (fun V ↦ tall w p L₀ (pathAt β t Y u T a V) k) =
      average β t Z u (fun V ↦ tall w p L₀ (pathAt β t Z u T a V) k) :=
    s.test β t fun V ↦ congrArg (fun F ↦ tall w p L₀ F k) (shifted_path s β t hz T a V)
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · simp only [WilsonFourShell4D.residual, hs, s.wall β _ hz]
  · simp only [kept, five, commonSlice, hs, hc]
  · simp only [paid, five, tariffSlice, hs, ht]
  intro z
  simp only [high, tallSlice, hs, he]

/-- Use the mixed tuple tilt itself for the held clock. This also
matches the persistent mask, which involves a second conditional
expectation, and the entire exceptional tariff. -/
theorem selected_budget (β q : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) {u : L → Option G} (hu : throughRadius (x j) (4 * R / 5) u)
    (v : L → Option G) (D J : ℕ) :
    let Y := mixed β (source β R c b σ x) u v
    let Z := origin β R c (b j) (σ j) (x j) u v
    let T := rim (x j) R
    persistent β Y u T (4*D) J R = persistent β Z u T (4*D) J R ∧
    residual β q R Y u T D J = residual β q R Z u T D J ∧
    kept β q R Y u T D J = kept β q R Z u T D J ∧
    paid β q R Y u T D J = paid β q R Z u T D J ∧
    ∀ z, high β q R Y u T D J z = high β q R Z u T D J z := by
  obtain ⟨_, h⟩ := selected β (by omega : 4 ≤ R) c b σ x sep j hu v
  exact shifted_budget h β q (mixed_cont _ (source_cont _ _ _ _ _ _) _ _) _ D J R

set_option maxHeartbeats 2600000 in
-- The same spacing and weight control both laws, all windows and all block sums.
/-- The entire two-law residual plus the run tariffs is bounded by
the common-field contributions plus a uniform error. The common-field
contributions themselves are still to be bounded. -/
theorem physical_runs {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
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
    U + W + (A₁ + A₂) ≤ high β q R Y blank (joined x R) D J (ε * n) +
      (∑ j, high β q R (Z j) (u j) (rim (x j) R) D J ε) + 22 * ε * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n := by
  obtain ⟨D, P, hD, hP, h⟩ := physical_currents (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D, P, hD, hP, ?_⟩
  intro c N ε hε
  obtain ⟨s, hs₀⟩ := eventually_atTop.1 (long_runs D N)
  obtain ⟨r, hr⟩ := exists_nat_gt (5 * creditScale c / ε)
  have ht := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε hε, physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    CornerResponseWilson4D.eventually_large (M₁ := M₁) hℓ hδ hb hd ha 0 zero_lt_one,
    late_geometry (M₁ := M₁) hℓ hδ hK D hP,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop (r + s + 2),
    ht.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop (41472 / ε)),
    h c (ε / (2 * 20736^2)) (by positivity)]
    with m hh hp hβ hg hx hm hβ₁ hβ₂ hsmall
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
  have hbnd : m + R / 2 ≤ R + 2 := hx.2.1
  refine ⟨hh.1, hh.2.2.1, hj, hs₀ R (by omega), ?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  obtain ⟨abs₁, forw₁, hu, hb', hh'⟩ := hh.2.2.2.2 n b σ x sep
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
  have hj' : History β Y blank (joined x R) (4*D+J) := by
    rw [he]
    exact joint_history β hR c b σ x hs
  have hjb : 0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n :=
    pay_five β (source_cont _ _ _ _ _ _) (by omega : 0 < R) hq hcut hj'
      (oscillation β hm' c b σ x)
      (by linarith only [hcount, mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
  refine ⟨abs₁, forw₁, fun _ _ h₃ h₄ _ _ h₅ h₆ h₇ ↦
    joint_excess β h₅ h₆ h₇ hR h₃ h₄ c b σ x hs, hjb.1, hjb.2,
    hcut', (sub_nonneg.mp hcut'.1).trans hu, by linarith only [hcut'.2, hb'], ?_⟩
  intro u v h₁ h₂ E hE Z Ls W B' C G₂ A₂
  let O := ∑ j, outstanding β q R (Z j) (u j) (Ls j)
  obtain ⟨abs₂, forw₂, hl, hm₁, hm₂, hm₃⟩ := hh' u v h₁ h₂ E hE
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
  have hheld (j : Fin n) : 0 ≤ paid β q R (Z j) (u j) (rim (x j) R) D J ∧
      residual β q R (Z j) (u j) (rim (x j) R) D J +
      paid β q R (Z j) (u j) (rim (x j) R) D J ≤
        kept β q R (Z j) (u j) (rim (x j) R) D J + ε := by
    have hz : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have hjz : History β (Z j) (u j) (rim (x j) R) (4*D+J) := by
      rw [he]
      exact held_history β hR c (b j) (σ j) (x j) (h₁ j) (h₂ j)
    exact pay_five β hz (by omega : 0 < R) hq hcut hjz
      (one_range β hR hm' c (b j) (σ j) (x j) (h₁ j) (h₂ j)) hsize
  have hzb : W + A₂ ≤ G₂ + ε * n := by
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hheld j).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (n:ℝ)] at ht
    exact ht
  have hsm : cutoff β q R ≤ ε / (2 * 20736^2) :=
    hsmall.2.2.1.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (start_mem hβ₀).1.le (start_mem hβ₀).2))
  refine ⟨abs₂, forw₂, fun j _ _ h₃ h₄ _ _ h₅ h₆ h₇ ↦
    held_excess β h₅ h₆ h₇ hR h₃ h₄ c (b j) (σ j) (x j) (h₁ j) (h₂ j),
    fun j _ hd' _ _ ha' haw hw hl' ↦ short_excess hβ₁ hε hβ₂ ha' haw hw hR hd' hm'
      hcut.2 hsm c (b j) (σ j) (x j) (h₁ j) (h₂ j) hl',
    Finset.sum_nonneg (fun j _ ↦ (hheld j).1), hzb, ?_, ?_,
    ho, (sub_nonneg.mp ho.1).trans hl, by linarith only [ho.2, hm₁],
    (sub_nonneg.mp ho.1).trans hm₂, by linarith only [ho.2, hm₃]⟩
  · linarith only [hjb.2, hzb]
  have ht₁ : G₁ ≤ high β q R Y blank (joined x R) D J (ε*n) + 10 * (ε*n) :=
    kept_high β q hh.1 hcut.2 (source_cont _ _ _ _ _ _) blank _ D J (by positivity)
  have ht₂ : G₂ ≤ (∑ j, high β q R (Z j) (u j) (rim (x j) R) D J ε) + 10 * ε * n := by
    have htz (j) : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      kept_high β q hh.1 hcut.2 (htz j) (u j) (rim (x j) R) D J hε.le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (n:ℝ)] at ht
    exact ht
  linarith only [hjb.2, hzb, ht₁, ht₂]
end
end Aperanton.WilsonCommonPredictions4D
