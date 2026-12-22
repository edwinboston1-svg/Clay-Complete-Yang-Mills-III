/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
import Aperanton.RegionConditionalExpectation4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# How far conditional reflections can travel in a Wilson annulus

Keep the successive two-layer bands of one parity and integrate the other
links with their conditional Wilson density. Reflect across the range of
this conditional expectation. The reflection preserves the squared norm.
For an observable inside a ball followed by a retained band it can be
computed by resampling only the missing links inside the ball.

Start at the conditional cube on the first band and alternate reflections.
Until reaching the outer shell, every reflected function has the same
pairing with that shell. Each reflection uses the full Wilson action.

The pairings under the mean of the two parity updates obey a discrete
heat equation. A hyperbolic cosine comparison bounds the loss of overlap
after n steps by a Gaussian in the number of intervening bands.
-/

namespace Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D


open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ContinuumO4Restoration4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_collar cont)
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (full)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M : ℕ} [NeZero M] {r s i j m : ℕ} {β : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)
local notation "L" => Link4D (cube4 M)
variable {F H K : (Link4D (cube4 M) → SU2Group) → ℝ}

def fixedBy (D : L → Prop) (F : Ω → ℝ) :=
  ∀ U V : Ω, (∀ e, ¬D e → U e = V e) → F U = F V

open Classical in
def update (β : ℝ) (D : L → Prop) (F : Ω → ℝ) := regionCondExpect G₂ chi β D F

def reflect (β : ℝ) (D : L → Prop) (F : Ω → ℝ) (U : Ω) :=
  2 * update β D F U - F U

open Classical in
theorem update_cts (β : ℝ) (D : L → Prop) (hf : Continuous F) :
    Continuous (update β D F) :=
  (continuous_regionCondExpect G₂ cont β D hf).2

theorem reflect_cts (β : ℝ) (D : L → Prop) (hf : Continuous F) :
    Continuous (reflect β D F) :=
  (scale_cts 2 (update_cts β D hf)).sub hf

open Classical in
theorem fixed_update (β : ℝ) (D : L → Prop) (F : Ω → ℝ) : fixedBy D (update β D F) :=
  fun _ _ h ↦ regionCondExpect_congr_exterior G₂ chi β D F h

theorem projection (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H)
    (h : fixedBy D H) : pair β (update β D F) H = pair β F H := by
  classical
  rw [pair_comm,pair_comm β F]
  have hu : Continuous (fun U ↦ H U * update β D F U) := hh.mul (update_cts β D hf)
  have ht : Continuous (fun U ↦ H U * F U) := hh.mul hf
  unfold pair
  rw [full β hu,full β ht]
  exact (ymExpect4D_mul_regionCondExpect_eq G₂ cont β D hh hf h).symm

theorem update_swap (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H) :
    pair β (update β D F) H = pair β F (update β D H) := by
  rw [←projection β D hf (update_cts β D hh) (fixed_update β D H),pair_comm β (update β D F)
    (update β D H),projection β D hh (update_cts β D hf) (fixed_update β D F),pair_comm]

theorem reflect_pair (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H) :
    pair β (reflect β D F) H = 2 * pair β (update β D F) H - pair β F H := by
  unfold reflect
  rw [pair_sub β (scale_cts _ (update_cts β D hf)) hf hh,pair_scale]

theorem reflect_swap (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H) :
    pair β (reflect β D F) H = pair β F (reflect β D H) := by
  rw [reflect_pair β D hf hh,pair_comm β F (reflect β D H),reflect_pair β D hh hf,
    update_swap β D hf hh,pair_comm β (update β D H),pair_comm β H]

theorem reflect_fixed (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H)
    (h : fixedBy D H) : pair β (reflect β D F) H = pair β F H := by
  rw [reflect_pair β D hf hh,projection β D hf hh h]
  ring

theorem reflect_isometry (β : ℝ) (D : L → Prop) (hf : Continuous F) (hh : Continuous H) :
    pair β (reflect β D F) (reflect β D H) = pair β F H := by
  have ht := reflect_cts β D hh
  rw [reflect_pair β D hf ht,pair_comm β (update β D F),
    reflect_fixed β D hh (update_cts β D hf) (fixed_update β D F),
    pair_comm β F,reflect_pair β D hh hf,update_swap β D hh hf,pair_comm β H F]
  ring

theorem reflect_norm (β : ℝ) (D : L → Prop) (hf : Continuous F) :
    normSq β (reflect β D F) = normSq β F := reflect_isometry β D hf hf

def inside (s : ℕ) (F : Ω → ℝ) :=
  ∀ U V : Ω, (∀ e, torusInfDist M 0 e.1 ≤ s → U e = V e) → F U = F V

def clipped (D : L → Prop) (s : ℕ) (e : L) := D e ∧ torusInfDist M 0 e.1 ≤ s

theorem neighbour (x : Site4D (cube4 M)) (a : Fin 4) :
    torusInfDist M 0 (shiftSite4D x a) ≤ torusInfDist M 0 x + 1 ∧
    torusInfDist M 0 x ≤ torusInfDist M 0 (shiftSite4D x a) + 1 := by
  have h := torusInfDist_shiftSite4D_le_one x a
  have h₁ := torusInfDist_triangle 0 x (shiftSite4D x a)
  have h₂ := torusInfDist_triangle 0 (shiftSite4D x a) x
  rw [torusInfDist_symm M (shiftSite4D x a) x] at h₂
  omega

theorem enlarged (D : L → Prop) (s : ℕ) (p : Plaquette4D (cube4 M))
    (hp : plaqReads (clipped D s) p) :
    plaqInside (ballLinkPred M (s+2) 0) p := by
  have h₁ := neighbour p.1 p.2.1.1
  have h₂ := neighbour p.1 p.2.1.2
  simp only [plaqReads,clipped] at hp
  simp only [plaqInside,ballLinkPred]
  omega

theorem localized (β : ℝ) (D : L → Prop) (hi : inside s F) (U V : Ω)
    (h : ∀ e, torusInfDist M 0 e.1 ≤ s + 2 → ¬clipped D s e → U e = V e) :
    update β (clipped D s) F U = update β (clipped D s) F V := by
  classical
  apply regionCondExpect_congr_closure G₂ chi β (clipped D s) (enlarged D s) _ h
  exact fun W Z he ↦ hi W Z fun e hx ↦ he e (by unfold ballLinkPred; omega)

theorem reflect_inside (β : ℝ) (D : L → Prop) (hi : inside s F) :
    inside (s+2) (reflect β (clipped D s) F) := by
  intro U V h
  unfold reflect
  rw [localized β D hi U V (fun e he _ ↦ h e he),hi U V (fun e he ↦ h e (by omega))]

def separator (D : L → Prop) (s : ℕ) :=
  ∀ e, s < torusInfDist M 0 e.1 → torusInfDist M 0 e.1 ≤ s+2 → ¬D e

theorem clip_fixed (β : ℝ) {D : L → Prop} (hs : separator D s) (hi : inside s F) :
    fixedBy D (update β (clipped D s) F) := by
  intro U V h
  apply localized β D hi
  intro e he hn
  apply h e
  by_cases hl : torusInfDist M 0 e.1 ≤ s
  · exact fun hd ↦ hn ⟨hd,hl⟩
  exact hs e (by omega) he

theorem clip_pair (β : ℝ) {D : L → Prop} (hs : separator D s) (hi : inside s F)
    (hf : Continuous F) (hh : Continuous H) :
    pair β (reflect β (clipped D s) F) H = pair β (reflect β D F) H := by
  have hu : fixedBy (clipped D s) (update β D H) :=
    fun U V he ↦ fixed_update β D H U V fun e hn ↦ he e fun h ↦ hn h.1
  rw [reflect_pair β _ hf hh,reflect_pair β _ hf hh,update_swap β D hf hh,
    pair_comm β (update β (clipped D s) F),
    ←projection β D hh (update_cts β _ hf) (clip_fixed β hs hi),
    pair_comm β (update β D H),projection β _ hf (update_cts β D hh) hu]

def mask (M : ℕ) [NeZero M] (r i : ℕ) (e : Link4D (cube4 M)) : Prop :=
  ¬∃ k : ℕ, k % 2 = i % 2 ∧ r + 2*k < torusInfDist M 0 e.1 ∧
    torusInfDist M 0 e.1 ≤ r + 2*k + 2

theorem mask_period (M : ℕ) [NeZero M] (r i : ℕ) :
    mask M r (i+2) = mask M r i := by
  funext e
  unfold mask
  rw [show (i+2) % 2 = i % 2 by omega]

theorem separates (M : ℕ) [NeZero M] (r i : ℕ) :
    separator (mask M r i) (r+2*i) :=
  fun _ h h' hd ↦ hd ⟨i,rfl,h,h'⟩

def wave (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) : ℕ → (Link4D (cube4 M) → G₂) → ℝ
  | 0 => shell M β r
  | i+1 => reflect β (clipped (mask M r (i+1)) (r+2*(i+1))) (wave M β r i)

theorem wave_cts (M : ℕ) [NeZero M] (β : ℝ) (r i : ℕ) : Continuous (wave M β r i) := by
  induction i with
  | zero => exact shell_continuous ..
  | succ i ih => exact reflect_cts β _ ih

theorem wave_norm (M : ℕ) [NeZero M] (β : ℝ) (r i : ℕ) :
    normSq β (wave M β r i) = mass M β r := by
  induction i with
  | zero => exact shell_norm ..
  | succ i ih =>
    rw [wave,reflect_norm β _ (wave_cts ..),ih]

theorem wave_inside (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (i : ℕ) :
    inside (r+2*(i+1)) (wave M β r i) := by
  induction i with
  | zero =>
    intro U V h
    exact shell_collar β hr fun e _ he ↦ h e he
  | succ i ih =>
    rw [wave,show r+2*(i+1+1) = r+2*(i+1)+2 by omega]
    exact reflect_inside β _ ih

theorem wave_outer (M : ℕ) [NeZero M] (β : ℝ) (h : r + 2 * i ≤ s) :
    pair β (wave M β r i) (shell M β s) = mass M β s := by
  induction i with
  | zero => exact shell_pair M β (by omega)
  | succ i ih =>
    have hh : fixedBy (clipped (mask M r (i+1)) (r+2*(i+1))) (shell M β s) := by
      intro U V he
      apply shell_collar β (by omega)
      intro e hn _
      exact he e fun hc ↦ hn (hc.2.trans h)
    rw [wave,reflect_fixed β _ (wave_cts ..) (shell_continuous ..) hh]
    exact ih (by omega)

theorem wave_right (β : ℝ) (hr : 1 ≤ r) (i : ℕ) (hh : Continuous H) :
    pair β (wave M β r (i+1)) H =
      pair β (wave M β r i) (reflect β (mask M r (i+1)) H) := by
  rw [wave,clip_pair β (separates M r (i+1)) (wave_inside M β hr i) (wave_cts ..) hh,
    reflect_swap β _ (wave_cts ..) hh]

theorem wave_left (β : ℝ) (hr : 1 ≤ r) (i : ℕ) (hh : Continuous H) :
    pair β (wave M β r i) H =
      pair β (wave M β r (i+1)) (reflect β (mask M r (i+1)) H) := by
  rw [wave,clip_pair β (separates M r (i+1)) (wave_inside M β hr i)
    (wave_cts ..) (reflect_cts β _ hh),reflect_isometry β _ (wave_cts ..) hh]

theorem wave_start (β : ℝ) (hr : 1 ≤ r) (hh : Continuous H) :
    pair β (wave M β r 0) (reflect β (mask M r 0) H) = pair β (wave M β r 0) H := by
  have hs : fixedBy (mask M r 0) (shell M β r) := by
    intro U V h
    apply shell_collar β hr
    intro e hn he
    exact h e fun h' ↦ h' ⟨0,rfl,lt_of_not_ge hn,he⟩
  rw [wave,pair_comm,reflect_fixed β _ hh (shell_continuous ..) hs,pair_comm]

/-- A single heat bath step chooses the retained parity with equal probability. -/
def step (β : ℝ) (r : ℕ) (F : Ω → ℝ) (U : Ω) :=
  (1/2:ℝ) * (update β (mask M r 0) F U + update β (mask M r 1) F U)

theorem step_cts (β : ℝ) (r : ℕ) (hf : Continuous F) :
    Continuous (step β r F) :=
  scale_cts _ ((update_cts β _ hf).add (update_cts β _ hf))

theorem step_pair (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    4 * pair β (step β r F) H =
      2 * pair β F H + pair β (reflect β (mask M r 0) F) H +
        pair β (reflect β (mask M r 1) F) H := by
  unfold step
  rw [pair_scale,pair_add β (update_cts β _ hf) (update_cts β _ hf) hh,
    reflect_pair β _ hf hh,reflect_pair β _ hf hh]
  ring

theorem step_swap (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (step β r F) H = pair β F (step β r H) := by
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [pair_comm β F (step β r H),step_pair β r hf hh,step_pair β r hh hf,
    reflect_swap β _ hf hh,reflect_swap β (mask M r 1) hf hh,pair_comm β H F,
    pair_comm β (reflect β _ H),pair_comm β (reflect β _ H)]

theorem mask_sum (M : ℕ) [NeZero M] (r i : ℕ) (g : (Link4D (cube4 M) → Prop) → ℝ) :
    g (mask M r 0) + g (mask M r 1) = g (mask M r i) + g (mask M r (i+1)) := by
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi
  · have he : mask M r i = mask M r 0 := by
      funext e
      simp only [mask,hi,Nat.zero_mod]
    have ho : mask M r (i+1) = mask M r 1 := by
      funext e
      unfold mask
      rw [show (i+1)%2 = 1%2 by omega]
    rw [he,ho]
  · have he : mask M r i = mask M r 1 := by
      funext e
      unfold mask
      rw [show i%2 = 1%2 by omega]
    have ho : mask M r (i+1) = mask M r 0 := by
      funext e
      unfold mask
      rw [show (i+1)%2 = 0%2 by omega]
    rw [he,ho,add_comm]

theorem neighbours_sum (β : ℝ) (hr : 1 ≤ r) (i : ℕ) (hh : Continuous H) :
    pair β (wave M β r i) (reflect β (mask M r 0) H) +
      pair β (wave M β r i) (reflect β (mask M r 1) H) =
    pair β (wave M β r (i-1)) H + pair β (wave M β r (i+1)) H := by
  have h₀ : pair β (wave M β r i) (reflect β (mask M r i) H) =
      pair β (wave M β r (i-1)) H := by
    cases i with
    | zero => exact wave_start β hr hh
    | succ i => exact (wave_left β hr i hh).symm
  have h₁ := wave_right β hr i hh (M := M)
  rw [h₁,← h₀]
  exact mask_sum M r i (fun D ↦ pair β (wave M β r i) (reflect β D H))

theorem step_wave (β : ℝ) (hr : 1 ≤ r) (i : ℕ) (hh : Continuous H) :
    4 * pair β (wave M β r i) (step β r H) =
      2 * pair β (wave M β r i) H + pair β (wave M β r (i-1)) H +
        pair β (wave M β r (i+1)) H := by
  rw [pair_comm,step_pair β r hh (wave_cts ..),
    pair_comm β H,pair_comm β (reflect β _ H),pair_comm β (reflect β _ H),add_assoc,
    neighbours_sum β hr i hh,add_assoc]

def bathe (β : ℝ) (r : ℕ) (F : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => F
  | n+1 => step β r (bathe β r F n)

theorem bathe_cts (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    Continuous (bathe β r F n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_cts β r ih

theorem step_bathe (β : ℝ) (r n : ℕ) (F : Ω → ℝ) :
    step β r (bathe β r F n) = bathe β r (step β r F) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step β r) ih

theorem bathe_swap (β : ℝ) (r n : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (bathe β r F n) H = pair β F (bathe β r H n) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    change pair β (step β r (bathe β r F n)) H = pair β F (step β r (bathe β r H n))
    rw [step_swap β r (bathe_cts β r n hf) hh,ih (step_cts β r hh),step_bathe]

section HeatBound

def barrier (a : ℝ) (i : ℕ) := Real.cosh ((2*(i:ℝ)+1)*a)

theorem barrier_step (a : ℝ) (i : ℕ) :
    2 * barrier a i + barrier a (i - 1) + barrier a (i + 1) =
      4 * Real.cosh a ^ 2 * barrier a i := by
  have hp : barrier a (i + 1) = Real.cosh ((2*(i:ℝ)+1)*a + 2*a) := by
    unfold barrier
    push_cast
    congr 1
    ring
  have hm : barrier a (i - 1) = Real.cosh ((2*(i:ℝ)+1)*a - 2*a) := by
    cases i with
    | zero =>
      rw [show ((2*((0:ℕ):ℝ)+1)*a - 2*a) = -a by push_cast; ring,Real.cosh_neg]
      simp [barrier]
    | succ i =>
      unfold barrier
      simp only [Nat.succ_sub_one,Nat.cast_succ]
      congr 1
      ring
  rw [hp,hm,Real.cosh_add,Real.cosh_sub,Real.cosh_two_mul]
  unfold barrier
  linear_combination -2 * Real.cosh ((2*(i:ℝ)+1)*a) * Real.cosh_sq_sub_sinh_sq a

theorem barrier_bound (a : ℝ) (i : ℕ) :
    2 * barrier a i + barrier a (i - 1) + barrier a (i + 1) ≤
      4 * Real.exp (a ^ 2) * barrier a i := by
  rw [barrier_step]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Real.cosh_pos _).le
  have hh := pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) 2
  rwa [sq (Real.exp _),←Real.exp_add,add_halves] at hh

/-- The reflecting walk on the nonnegative integers. The first d+1 entries
start above b and the other entries can fall short by at most 2A. -/
theorem walk (h : ℕ → ℕ → ℝ) {b A : ℝ} {d : ℕ} (hA : 0 ≤ A)
    (h₀ : ∀ i ≤ d, h 0 i = b) (h₁ : ∀ i, b - h 0 i ≤ 2 * A)
    (hs : ∀ n i, 4 * h (n + 1) i = 2 * h n i + h n (i - 1) + h n (i + 1))
    {a : ℝ} (ha : 0 ≤ a) (n i : ℕ) :
    b - h n i ≤ 4 * A *
      Real.exp ((n:ℝ) * a^2 - (2*(d:ℝ)+1)*a) * barrier a i := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_sub]
    by_cases hi : i ≤ d
    · rw [h₀ i hi,sub_self]
      exact mul_nonneg (by positivity) (Real.cosh_pos _).le
    apply (h₁ i).trans
    have hdi : (d:ℝ) ≤ i := by exact_mod_cast le_of_not_ge hi
    have hd := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show (2*(d:ℝ)+1) ≤ 2*(i:ℝ)+1 by linarith) ha)
    unfold barrier
    rw [Real.cosh_eq]
    have hh := mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_right
      (Real.exp_pos (-((2*(i:ℝ)+1)*a))).le))
        (show 0 ≤ 2*A*Real.exp (-((2*(d:ℝ)+1)*a)) by positivity)
    rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,show ((n:ℝ)+1)*a^2 - (2*(d:ℝ)+1)*a =
      ((n:ℝ)*a^2 - (2*(d:ℝ)+1)*a) + a^2 by ring, Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left (barrier_bound a i)
      (show 0 ≤ 4*A*Real.exp ((n:ℝ)*a^2-(2*(d:ℝ)+1)*a) by positivity)
    linarith only [hs n i, ih i, ih (i - 1), ih (i + 1), hh]

theorem walk_at_zero (h : ℕ → ℕ → ℝ) {b A : ℝ} {d n : ℕ} (hn : 0 < n)
    (hA : 0 ≤ A) (h₀ : ∀ i ≤ d, h 0 i = b) (h₁ : ∀ i, b - h 0 i ≤ 2 * A)
    (hs : ∀ p i, 4 * h (p + 1) i = 2 * h p i + h p (i - 1) + h p (i + 1)) :
    b - h n 0 ≤ 4 * A * Real.exp (-((d:ℝ)^2 / n)) := by
  let a : ℝ := d / (n:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have h' := walk h hA h₀ h₁ hs ha n 0
  have hb : barrier a 0 ≤ Real.exp a := by
    simp only [barrier,Nat.cast_zero,mul_zero,zero_add,one_mul,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_self ha)]
  have he : (n:ℝ) * a^2 - (2*(d:ℝ)+1)*a + a = -((d:ℝ)^2/n) := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    unfold a
    field_simp
    ring
  refine (h'.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  rw [mul_assoc _ (Real.exp _) (Real.exp _),←Real.exp_add,he]

end HeatBound

/-- The second moment remaining after n random parity updates. -/
def heatEnergy (M : ℕ) [NeZero M] (β : ℝ) (r n : ℕ) :=
  normSq β (bathe β r (shell M β r) n)

theorem shell_comparison (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) {d n : ℕ}
    (hd : r + 2 * d ≤ s) (hn : 0 < n) :
    mass M β s ≤ heatEnergy M β r n + 8 * mass M β r * Real.exp (-((d:ℝ)^2 / n)) := by
  let h (p i : ℕ) := pair β (wave M β r i) (bathe β r (shell M β s) p)
  have h₀ (i : ℕ) (hi : i ≤ d) : h 0 i = mass M β s :=
    wave_outer M β (by omega)
  have h₁ (i : ℕ) : mass M β s - h 0 i ≤ 2 * mass M β r := by
    have ha := norm_nn β (fun U ↦ wave M β r i U + shell M β s U)
    rw [norm_add β (wave_cts ..) (shell_continuous ..),wave_norm,shell_norm] at ha
    have hb := norm_nn β (fun U ↦ shell M β r U - shell M β s U)
    rw [norm_sub β (shell_continuous ..) (shell_continuous ..),shell_norm,shell_norm,
      shell_pair M β (show r ≤ s by omega)] at hb
    change mass M β s - pair β (wave M β r i) (shell M β s) ≤ _
    linarith
  have hs (p i : ℕ) :
      4 * h (p+1) i = 2 * h p i + h p (i-1) + h p (i+1) :=
    step_wave β hr i (bathe_cts β r p (shell_continuous M β s))
  have ha : 0 ≤ mass M β r := (shell_norm M β r) ▸ norm_nn β (shell M β r)
  have hw := walk_at_zero h hn ha h₀ h₁ hs
  change mass M β s - pair β (shell M β r) (bathe β r (shell M β s) n) ≤ _ at hw
  rw [←bathe_swap β r n (shell_continuous ..) (shell_continuous ..)] at hw
  have hn₀ := norm_nn β (fun U ↦ bathe β r (shell M β r) n U - shell M β s U)
  rw [norm_sub β (bathe_cts β r n (shell_continuous ..)) (shell_continuous ..),
    shell_norm] at hn₀
  unfold heatEnergy
  linarith

/-- An energy surplus after one doubling needs a surviving heat signal.
The error is relative to the inner mass even when that mass vanishes. -/
theorem doubled (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    c * mass M β (2*r) - mass M β r ≤
      c * heatEnergy M β r n - mass M β r +
        (8*c*Real.exp (-(((r/2:ℕ):ℝ)^2/n))) * mass M β r := by
  have hh := shell_comparison M β hr (show r+2*(r/2) ≤ 2*r by omega) hn
  linarith only [mul_le_mul_of_nonneg_left hh hc]

end
end Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
