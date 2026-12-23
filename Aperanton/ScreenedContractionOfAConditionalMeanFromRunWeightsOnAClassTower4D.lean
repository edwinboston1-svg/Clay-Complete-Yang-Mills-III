/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-!
# Screened contraction of a conditional mean from the weights of runs of unclean screens

Namespace `Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The towers of conditional means on a class of functions `ClassCondExpectTower` (root 912), a
sequence of levels `lev 0 ≤ lev 1 ≤ …`, and between the levels `lev k` and `lev (k + 1)` a
screen: a cutoff `χ k` with values in `[0, 1]`.

## What it proves

1. `runFrom χ l d`, the product of `1 - χ i` over the `d` screens `l, …, l + d - 1` (the run of
   unclean screens); `wFrom w l d`, the product of the numbers `w i` over the same screens;
   `screenCert`, the certificate `Δ 0 = r₀`,
   `Δ (k + 1) = Δ k (1 - χ k) + u k (B χ k + A (1 - χ k))`; `screenQ`, the numbers
   `Q 0 = r₀`, `Q (k + 1) = w k Q k + (B + A w k) u k`; `screenA δ = 2 exp (2 δ)`,
   `screenB δ = (exp δ - 1) (2 exp (2 δ) + 1)`; `screenRate`, the rate of one screen:
   `w k + 2 exp δ (screenB δ + screenA δ w k)` at an active screen, `w k` at a skipped one.
2. `functional_cert_run_le`: for a positive linear functional `Λ` on the admissible functions
   with `Λ (runFrom χ l d) ≤ wFrom w l d` for the runs that end at `m`:
   `Λ (Δ j · runFrom χ j d) ≤ wFrom w j d · Q j` for `j + d = m`.
3. `classTower_screened_contraction`: THE CONTRACTION THROUGH THE SCREENS. For a class `Inner k`
   of functions (closed under constants, sums and products, growing with `k`, with `χ k` in
   `Inner (k + 1)`), a function `f` of `Inner 0` with `a₀ ≤ f ≤ b₀`, and at every active screen
   `k < K`: the rule `E_(lev (k+1)) [E_(lev k)[Y] χ k] = E_(lev (k+1)) [Y χ k]` for `Y` of
   `Inner k`; the two-sided ratio
   `exp (-δ) u E_(lev (k+1))[χ k] ≤ E_(lev (k+1))[Y χ k] ≤ exp δ u E_(lev (k+1))[χ k]`
   at every point, with a number `u ≥ 0`, for every `Y` of `Inner k` whose conditional mean at
   the level `lev k` is nonnegative; and `1/2 ≤ globalE (χ k)`; at every skipped screen
   `χ k = 0`; and `globalE (runFrom χ l d) ≤ wFrom w l d` for `l + d ≤ K`:
   there is a number `c` with
   `|globalE f - c| ≤ (b₀ - a₀)/2 · ∏_{k < K} screenRate δ act w k`, and with
   `|E_(lev K)[f] ω - c| ≤ (b₀ - a₀)/2 · ∏_{k < K} screenRate δ act w k` at every point `ω` at
   which the runs that end at `K` weigh at most `wFrom w l d` under `E_(lev K)`.
4. `classTower_screened_sub_globalE_le`: under the same hypotheses
   `|E_(lev K)[f] ω - globalE f| ≤ (b₀ - a₀) · ∏_{k < K} screenRate δ act w k` at such a point.

## The proof

A certificate at every level: `|E_(lev k)[f] - c_k| ≤ E_(lev k)[Δ k]` at EVERY point. At an
active screen the two-sided ratio is applied to the two functions `f - c_k + Δ k` and `Δ k`,
whose conditional means at the level `lev k` are nonnegative; `u k` is the number of the second
one and `c_(k+1) = c_k + u_P - u k`. The weight of a point at which the screen is unclean
enters the certificate and not the constant, so no hypothesis is asked at every point on the
weight of an unclean screen: the weights enter at the end, at the points of the conclusion and
under `globalE`, through the runs of consecutive screens.

## The constant at the values its hypotheses force

The rate of an active screen at `δ = 0` is `5 w`; at `w = 0` it is
`2 exp δ (exp δ - 1)(2 exp (2 δ) + 1)`, about `6 δ` for small `δ`; at `δ = 0.05`, `w = 0.05` it
is `0.6285`; at `δ = 0.1`, `w = 0.05` it is `1.12`. The bound holds no additive term: it is the
product of the rates times half the width `b₀ - a₀`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the top level difference of the dial corrected cell field (roots 2290, 2296):
the pyramid mean of that difference is a conditional mean of the one-rung mean over the fine
links of a ball at a fine exterior, less the one-rung mean over all fine links. Root 2301 holds
the contraction with the weight of an unclean ring group asked at every exterior; the one-rung
weights of root 926 hold at an exterior with a clean collar and for runs of disjoint groups,
which is the form of the hypotheses here. The two-sided ratio is that of root 929
(`strideAnnulusGroup_stepSetCondExpect_two_sided`), with the reading property of root 931
(`stepSetCondExpect_regNonTree_congr_exterior`) for the conditional mean `E_(lev k)[Y]`.

## The controls

With `K = 0` the product is `1` and the bound is `|f - (a₀ + b₀)/2| ≤ (b₀ - a₀)/2`. With every
screen skipped and `w = 1` the product is `1`. With `δ = 0` and `w = 0` at an active screen the
rate is `0`: the conditional mean at the level `lev K` is the constant `c` at every point at
which the last screen is clean with conditional weight one. Without `1/2 ≤ globalE (χ k)` the
statement fails: for `χ k = 0` at an active screen the ratio holds with every `u`.

## Domain of the theorems

Every tower of conditional means on a class of functions of any type.
-/

set_option autoImplicit false

namespace Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D

noncomputable section

open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

/-! ## Section 1. The runs, the certificate and its numbers -/

/-- The run of `d` unclean screens from the screen `l`: the product of `1 - χ i` over
    `i = l, …, l + d - 1`. -/
def runFrom {Ω : Type*} (χ : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | _, 0 => fun _ ↦ 1
  | l, d + 1 => fun x ↦ (1 - χ l x) * runFrom χ (l + 1) d x

/-- The product of the weights `w i` over `i = l, …, l + d - 1`. -/
def wFrom (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | l, d + 1 => w l * wFrom w (l + 1) d

/-- The first constant of the certificate. -/
def screenA (δ : ℝ) : ℝ := 2 * Real.exp (2 * δ)

/-- The second constant of the certificate. -/
def screenB (δ : ℝ) : ℝ := (Real.exp δ - 1) * (2 * Real.exp (2 * δ) + 1)

/-- The certificate of the level `k`. -/
def screenCert {Ω : Type*} (χ : ℕ → Ω → ℝ) (r₀ A B : ℝ) (u : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ r₀
  | k + 1 => fun x ↦ screenCert χ r₀ A B u k x * (1 - χ k x) +
      u k * (B * χ k x + A * (1 - χ k x))

/-- The numbers that bound the certificate. -/
def screenQ (r₀ A B : ℝ) (w u : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | j + 1 => w j * screenQ r₀ A B w u j + (B + A * w j) * u j

/-- The rate of one screen. -/
def screenRate (δ : ℝ) (act : ℕ → Prop) [DecidablePred act] (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if act j then w j + 2 * Real.exp δ * (screenB δ + screenA δ * w j) else w j

theorem runFrom_zero_apply {Ω : Type*} (χ : ℕ → Ω → ℝ) (l : ℕ) (x : Ω) :
    runFrom χ l 0 x = 1 := rfl

theorem runFrom_succ_apply {Ω : Type*} (χ : ℕ → Ω → ℝ) (l d : ℕ) (x : Ω) :
    runFrom χ l (d + 1) x = (1 - χ l x) * runFrom χ (l + 1) d x := rfl

theorem screenCert_succ_apply {Ω : Type*} (χ : ℕ → Ω → ℝ) (r₀ A B : ℝ) (u : ℕ → ℝ) (k : ℕ)
    (x : Ω) :
    screenCert χ r₀ A B u (k + 1) x =
      screenCert χ r₀ A B u k x * (1 - χ k x) + u k * (B * χ k x + A * (1 - χ k x)) := rfl

theorem runFrom_nonneg {Ω : Type*} {χ : ℕ → Ω → ℝ} (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1) :
    ∀ (d l : ℕ) (x : Ω), 0 ≤ runFrom χ l d x := by
  intro d
  induction d with
  | zero =>
    intro l x
    rw [runFrom_zero_apply]
    exact zero_le_one
  | succ d ih =>
    intro l x
    rw [runFrom_succ_apply]
    exact mul_nonneg (sub_nonneg.mpr (hχ l x).2) (ih (l + 1) x)

theorem wFrom_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) : ∀ (d l : ℕ), 0 ≤ wFrom w l d := by
  intro d
  induction d with
  | zero =>
    intro l
    exact zero_le_one
  | succ d ih =>
    intro l
    exact mul_nonneg (hw l) (ih (l + 1))

theorem adm_runFrom {Ω : Type*} (T : ClassCondExpectTower Ω) {χ : ℕ → Ω → ℝ}
    (hχa : ∀ k, T.Adm (χ k)) : ∀ (d l : ℕ), T.Adm (runFrom χ l d) := by
  intro d
  induction d with
  | zero =>
    intro l
    exact T.adm_const 1
  | succ d ih =>
    intro l
    exact T.adm_mul (T.adm_sub (T.adm_const 1) (hχa l)) (ih (l + 1))

theorem adm_screenCert {Ω : Type*} (T : ClassCondExpectTower Ω) {χ : ℕ → Ω → ℝ}
    (hχa : ∀ k, T.Adm (χ k)) (r₀ A B : ℝ) (u : ℕ → ℝ) :
    ∀ k, T.Adm (screenCert χ r₀ A B u k) := by
  intro k
  induction k with
  | zero => exact T.adm_const r₀
  | succ k ih =>
    exact T.adm_add (T.adm_mul ih (T.adm_sub (T.adm_const 1) (hχa k)))
      (T.adm_smul (u k) (T.adm_add (T.adm_smul B (hχa k))
        (T.adm_smul A (T.adm_sub (T.adm_const 1) (hχa k)))))

theorem screenCert_nonneg {Ω : Type*} {χ : ℕ → Ω → ℝ} (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {r₀ A B : ℝ} (hr : 0 ≤ r₀) (hA : 0 ≤ A) (hB : 0 ≤ B) {u : ℕ → ℝ} :
    ∀ k, (∀ j < k, 0 ≤ u j) → ∀ x, 0 ≤ screenCert χ r₀ A B u k x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    exact hr
  | succ k ih =>
    intro hu x
    rw [screenCert_succ_apply]
    have h1 := ih (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)) x
    have h2 : 0 ≤ 1 - χ k x := sub_nonneg.mpr (hχ k x).2
    have h3 := hu k (Nat.lt_succ_self k)
    exact add_nonneg (mul_nonneg h1 h2)
      (mul_nonneg h3 (add_nonneg (mul_nonneg hB (hχ k x).1) (mul_nonneg hA h2)))

theorem screenCert_congr {Ω : Type*} (χ : ℕ → Ω → ℝ) (r₀ A B : ℝ) {u u' : ℕ → ℝ} :
    ∀ k, (∀ j < k, u j = u' j) → screenCert χ r₀ A B u k = screenCert χ r₀ A B u' k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro h
    funext x
    rw [screenCert_succ_apply, screenCert_succ_apply,
      ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-! ## Section 2. The certificate against the runs under a positive functional -/

/-- **THE CERTIFICATE AGAINST THE RUNS.** For a positive linear functional on the admissible
    functions under which the runs that end at `m` weigh at most `wFrom`, the certificate of
    the level `j` times the run from `j` to `m` weighs at most `wFrom w j d` times `Q j`. -/
theorem functional_cert_run_le {Ω : Type*} (T : ClassCondExpectTower Ω) (Λ : (Ω → ℝ) → ℝ)
    (hΛadd : ∀ {f g : Ω → ℝ}, T.Adm f → T.Adm g → Λ (fun x ↦ f x + g x) = Λ f + Λ g)
    (hΛsmul : ∀ (c : ℝ) {f : Ω → ℝ}, T.Adm f → Λ (fun x ↦ c * f x) = c * Λ f)
    (hΛmono : ∀ {f g : Ω → ℝ}, T.Adm f → T.Adm g → (∀ x, f x ≤ g x) → Λ f ≤ Λ g)
    {χ : ℕ → Ω → ℝ} (hχa : ∀ k, T.Adm (χ k)) (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {r₀ A B : ℝ} (hr : 0 ≤ r₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {w u : ℕ → ℝ} (m : ℕ) (hu : ∀ j < m, 0 ≤ u j)
    (hrun : ∀ l d, l + d = m → Λ (runFrom χ l d) ≤ wFrom w l d) :
    ∀ j d, j + d = m →
      Λ (fun x ↦ screenCert χ r₀ A B u j x * runFrom χ j d x) ≤
        wFrom w j d * screenQ r₀ A B w u j := by
  intro j
  induction j with
  | zero =>
    intro d hd
    have e : (fun x ↦ screenCert χ r₀ A B u 0 x * runFrom χ 0 d x) =
        fun x ↦ r₀ * runFrom χ 0 d x := rfl
    have e2 : screenQ r₀ A B w u 0 = r₀ := rfl
    rw [e, hΛsmul r₀ (adm_runFrom T hχa d 0), e2]
    have h := mul_le_mul_of_nonneg_left (hrun 0 d hd) hr
    linarith
  | succ j ih =>
    intro d hd
    have hj : j < m := by omega
    have huj : 0 ≤ u j := hu j hj
    have hΔa : T.Adm (screenCert χ r₀ A B u j) := adm_screenCert T hχa r₀ A B u j
    have hΔ1a : T.Adm (screenCert χ r₀ A B u (j + 1)) :=
      adm_screenCert T hχa r₀ A B u (j + 1)
    have hR1a : T.Adm (runFrom χ (j + 1) d) := adm_runFrom T hχa d (j + 1)
    have hR0a : T.Adm (runFrom χ j (d + 1)) := adm_runFrom T hχa (d + 1) j
    have hpt : ∀ x, screenCert χ r₀ A B u (j + 1) x * runFrom χ (j + 1) d x ≤
        screenCert χ r₀ A B u j x * runFrom χ j (d + 1) x +
          u j * B * runFrom χ (j + 1) d x + u j * A * runFrom χ j (d + 1) x := by
      intro x
      rw [screenCert_succ_apply, runFrom_succ_apply]
      have hR : 0 ≤ runFrom χ (j + 1) d x := runFrom_nonneg hχ d (j + 1) x
      have h1 : 0 ≤ 1 - χ j x := sub_nonneg.mpr (hχ j x).2
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg huj hB) hR) h1]
    have hmono := hΛmono (T.adm_mul hΔ1a hR1a)
      (T.adm_add (T.adm_add (T.adm_mul hΔa hR0a) (T.adm_smul (u j * B) hR1a))
        (T.adm_smul (u j * A) hR0a)) hpt
    rw [hΛadd (T.adm_add (T.adm_mul hΔa hR0a) (T.adm_smul (u j * B) hR1a))
        (T.adm_smul (u j * A) hR0a),
      hΛadd (T.adm_mul hΔa hR0a) (T.adm_smul (u j * B) hR1a),
      hΛsmul (u j * B) hR1a, hΛsmul (u j * A) hR0a] at hmono
    have h1 := ih (d + 1) (by omega)
    have h2 := mul_le_mul_of_nonneg_left (hrun (j + 1) d hd) (mul_nonneg huj hB)
    have h3 := mul_le_mul_of_nonneg_left (hrun j (d + 1) (by omega)) (mul_nonneg huj hA)
    have ew : wFrom w j (d + 1) = w j * wFrom w (j + 1) d := rfl
    have eQ : screenQ r₀ A B w u (j + 1) =
        w j * screenQ r₀ A B w u j + (B + A * w j) * u j := rfl
    rw [ew] at h1 h3
    rw [eQ]
    nlinarith [h1, h2, h3, hmono]

/-! ## Section 3. The contraction through the screens -/

/-- **THE CONTRACTION THROUGH THE SCREENS.** There is a number `c` such that the global mean of
    `f`, and the conditional mean of `f` at the level `lev K` at every point at which the runs
    that end at `K` weigh at most `wFrom`, lie within half the width of `f` times the product of
    the rates of the screens from `c`. -/
theorem classTower_screened_contraction {Ω : Type*} (T : ClassCondExpectTower Ω)
    (lev : ℕ → ℕ) (hlev : ∀ k, lev k ≤ lev (k + 1))
    (Inner : ℕ → (Ω → ℝ) → Prop)
    (hI_adm : ∀ k Y, Inner k Y → T.Adm Y)
    (hI_const : ∀ k (c : ℝ), Inner k (fun _ ↦ c))
    (hI_add : ∀ k Y Z, Inner k Y → Inner k Z → Inner k (fun x ↦ Y x + Z x))
    (hI_mul : ∀ k Y Z, Inner k Y → Inner k Z → Inner k (fun x ↦ Y x * Z x))
    (hI_mono : ∀ k Y, Inner k Y → Inner (k + 1) Y)
    {f : Ω → ℝ} (hf : Inner 0 f) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hfb : ∀ x, a₀ ≤ f x ∧ f x ≤ b₀)
    (χ : ℕ → Ω → ℝ) (hχI : ∀ k, Inner (k + 1) (χ k))
    (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (act : ℕ → Prop) [DecidablePred act]
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (K : ℕ)
    (hχz : ∀ k < K, ¬ act k → ∀ x, χ k x = 0)
    (hpull : ∀ k < K, act k → ∀ Y, Inner k Y → ∀ ω,
      T.E (lev (k + 1)) (fun x ↦ T.E (lev k) Y x * χ k x) ω =
        T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω)
    (hratio : ∀ k < K, act k → ∀ Y, Inner k Y → (∀ x, 0 ≤ T.E (lev k) Y x) →
      ∃ u : ℝ, 0 ≤ u ∧
        (∀ ω, Real.exp (-δ) * u * T.E (lev (k + 1)) (χ k) ω ≤
          T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω) ∧
        (∀ ω, T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω ≤
          Real.exp δ * u * T.E (lev (k + 1)) (χ k) ω))
    (hhalf : ∀ k < K, act k → (1 / 2 : ℝ) ≤ T.globalE (χ k))
    (hrunG : ∀ l d, l + d ≤ K → T.globalE (runFrom χ l d) ≤ wFrom w l d) :
    ∃ c : ℝ,
      |T.globalE f - c| ≤ (b₀ - a₀) / 2 * ∏ j ∈ Finset.range K, screenRate δ act w j ∧
      ∀ ω, (∀ l d, l + d = K → T.E (lev K) (runFrom χ l d) ω ≤ wFrom w l d) →
        |T.E (lev K) f ω - c| ≤
          (b₀ - a₀) / 2 * ∏ j ∈ Finset.range K, screenRate δ act w j := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = (b₀ - a₀) / 2 := ⟨_, rfl⟩
  rw [← hr₀]
  have hr : 0 ≤ r₀ := by
    rw [hr₀]
    linarith
  have hE1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have hE2 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have hEi0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have hEi1 : Real.exp (-δ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hEEi : Real.exp (-δ) * Real.exp δ = 1 := by
    rw [← Real.exp_add]
    simp
  have hEsq : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEE : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hE1) (sub_nonneg.mpr hEi1), hEEi]
  have hA0 : 0 ≤ screenA δ := by
    unfold screenA
    linarith
  have hA1 : 1 ≤ screenA δ := by
    unfold screenA
    linarith
  have hB0 : 0 ≤ screenB δ := by
    unfold screenB
    exact mul_nonneg (by linarith) (by linarith)
  have hBA : screenB δ = (Real.exp δ - 1) * (screenA δ + 1) := by
    unfold screenB screenA
    ring
  have hχa : ∀ k, T.Adm (χ k) := fun k ↦ hI_adm (k + 1) _ (hχI k)
  have hfa : T.Adm f := hI_adm 0 f hf
  have hI_sub : ∀ k Y Z, Inner k Y → Inner k Z → Inner k (fun x ↦ Y x - Z x) := by
    intro k Y Z hY hZ
    have h := hI_add k _ _ hY (hI_mul k _ _ (hI_const k (-1)) hZ)
    have e : (fun x ↦ Y x - Z x) = fun x ↦ Y x + (-1) * Z x := by
      funext x
      ring
    rw [e]
    exact h
  have hfI : ∀ k, Inner k f := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => exact hI_mono k f ih
  have hΔI : ∀ (u : ℕ → ℝ) (k : ℕ),
      Inner k (screenCert χ r₀ (screenA δ) (screenB δ) u k) := by
    intro u k
    induction k with
    | zero => exact hI_const 0 r₀
    | succ k ih =>
      have h1χ : Inner (k + 1) (fun x ↦ 1 - χ k x) :=
        hI_sub (k + 1) _ _ (hI_const (k + 1) 1) (hχI k)
      exact hI_add (k + 1) _ _ (hI_mul (k + 1) _ _ (hI_mono k _ ih) h1χ)
        (hI_mul (k + 1) _ _ (hI_const (k + 1) (u k))
          (hI_add (k + 1) _ _ (hI_mul (k + 1) _ _ (hI_const (k + 1) (screenB δ)) (hχI k))
            (hI_mul (k + 1) _ _ (hI_const (k + 1) (screenA δ)) h1χ)))
  -- the certificate at every level
  have hS : ∀ k, k ≤ K → ∃ c : ℝ, ∃ u : ℕ → ℝ,
      (∀ j, j < k → 0 ≤ u j ∧
        (act j → u j ≤ 2 * Real.exp δ *
          T.globalE (screenCert χ r₀ (screenA δ) (screenB δ) u j)) ∧
        (¬ act j → u j = 0)) ∧
      ∀ x, |T.E (lev k) f x - c| ≤
        T.E (lev k) (screenCert χ r₀ (screenA δ) (screenB δ) u k) x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(a₀ + b₀) / 2, fun _ ↦ 0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun x ↦ ?_⟩
      have h1 := T.E_mono (lev 0) (T.adm_const a₀) hfa (fun y ↦ (hfb y).1) x
      have h2 := T.E_mono (lev 0) hfa (T.adm_const b₀) (fun y ↦ (hfb y).2) x
      rw [T.E_const (lev 0) a₀ x] at h1
      rw [T.E_const (lev 0) b₀ x] at h2
      have e : T.E (lev 0) (screenCert χ r₀ (screenA δ) (screenB δ) (fun _ ↦ 0) 0) x = r₀ :=
        T.E_const (lev 0) r₀ x
      rw [e, abs_le, hr₀]
      constructor <;> linarith
    | succ k ih =>
      intro hk
      have hkK : k < K := Nat.lt_of_succ_le hk
      obtain ⟨c, u, hu, hcert⟩ := ih (Nat.le_of_lt hkK)
      have hχka : T.Adm (χ k) := hχa k
      have hEkf : T.Adm (T.E (lev k) f) := T.adm_E (lev k) hfa
      have e0 : ∀ x, T.E (lev (k + 1)) f x - c =
          T.E (lev (k + 1)) (fun y ↦ T.E (lev k) f y - c) x := by
        intro x
        rw [T.E_sub (lev (k + 1)) hEkf (T.adm_const c) x, T.E_const (lev (k + 1)) c x,
          T.E_tower (hlev k) hfa x]
      by_cases hact : act k
      · -- an active screen
        obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Ω → ℝ,
            Δ = screenCert χ r₀ (screenA δ) (screenB δ) u k := ⟨_, rfl⟩
        have hΔI' : Inner k Δ := by
          rw [hΔdef]
          exact hΔI u k
        have hΔa : T.Adm Δ := hI_adm k Δ hΔI'
        have hΔ0 : ∀ x, 0 ≤ Δ x := by
          intro x
          rw [hΔdef]
          exact screenCert_nonneg hχ hr hA0 hB0 k (fun j hj ↦ (hu j hj).1) x
        have hcert' : ∀ x, |T.E (lev k) f x - c| ≤ T.E (lev k) Δ x := by
          intro x
          rw [hΔdef]
          exact hcert x
        have hYPI : Inner k (fun x ↦ f x - c + Δ x) :=
          hI_add k _ _ (hI_sub k _ _ (hfI k) (hI_const k c)) hΔI'
        have hYPa : T.Adm (fun x ↦ f x - c + Δ x) := hI_adm k _ hYPI
        have hEP : ∀ x, T.E (lev k) (fun y ↦ f y - c + Δ y) x =
            T.E (lev k) f x - c + T.E (lev k) Δ x := by
          intro x
          rw [T.E_add (lev k) (T.adm_sub hfa (T.adm_const c)) hΔa x,
            T.E_sub (lev k) hfa (T.adm_const c) x, T.E_const (lev k) c x]
        have hD0 : ∀ x, 0 ≤ T.E (lev k) Δ x := fun x ↦ T.E_nonneg (lev k) hΔa hΔ0 x
        have hP0 : ∀ x, 0 ≤ T.E (lev k) (fun y ↦ f y - c + Δ y) x := by
          intro x
          rw [hEP x]
          have h := (abs_le.mp (hcert' x)).1
          linarith
        have hP2 : ∀ x, T.E (lev k) (fun y ↦ f y - c + Δ y) x ≤ 2 * T.E (lev k) Δ x := by
          intro x
          rw [hEP x]
          have h := (abs_le.mp (hcert' x)).2
          linarith
        obtain ⟨uP, huP0, hPlo, hPhi⟩ := hratio k hkK hact _ hYPI hP0
        obtain ⟨uD, huD0, hDlo, hDhi⟩ := hratio k hkK hact Δ hΔI' hD0
        have hpullP := hpull k hkK hact _ hYPI
        have hpullD := hpull k hkK hact Δ hΔI'
        have h1χa : T.Adm (fun x ↦ 1 - χ k x) := T.adm_sub (T.adm_const 1) hχka
        have hEkP : T.Adm (T.E (lev k) (fun y ↦ f y - c + Δ y)) := T.adm_E (lev k) hYPa
        have hEkD : T.Adm (T.E (lev k) Δ) := T.adm_E (lev k) hΔa
        have hEχa : T.Adm (T.E (lev (k + 1)) (χ k)) := T.adm_E (lev (k + 1)) hχka
        have hg : (1 / 2 : ℝ) ≤ T.globalE (χ k) := hhalf k hkK hact
        have hgpos : 0 < T.globalE (χ k) := by linarith
        -- the two numbers of the ratios
        have hrel : uP ≤ screenA δ * uD := by
          have hpt : ∀ x, Real.exp (-δ) * uP * T.E (lev (k + 1)) (χ k) x ≤
              2 * (Real.exp δ * uD) * T.E (lev (k + 1)) (χ k) x := by
            intro x
            have h1 := hPlo x
            rw [← hpullP x] at h1
            have h2 := T.E_mono (lev (k + 1)) (T.adm_mul hEkP hχka)
              (T.adm_smul 2 (T.adm_mul hEkD hχka))
              (fun y ↦ by
                have h := mul_le_mul_of_nonneg_right (hP2 y) (hχ k y).1
                linarith) x
            rw [T.E_smul (lev (k + 1)) 2 (T.adm_mul hEkD hχka) x, hpullD x] at h2
            have h3 := hDhi x
            linarith
          have hG := T.globalE_mono (T.adm_smul (Real.exp (-δ) * uP) hEχa)
            (T.adm_smul (2 * (Real.exp δ * uD)) hEχa) hpt
          rw [T.globalE_smul (Real.exp (-δ) * uP) hEχa,
            T.globalE_smul (2 * (Real.exp δ * uD)) hEχa,
            T.globalE_tower (lev (k + 1)) hχka] at hG
          have h4 : Real.exp (-δ) * uP ≤ 2 * (Real.exp δ * uD) :=
            le_of_mul_le_mul_right hG hgpos
          have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos δ).le
          have h6 : Real.exp δ * (Real.exp (-δ) * uP) =
              Real.exp (-δ) * Real.exp δ * uP := by ring
          rw [h6, hEEi, one_mul] at h5
          unfold screenA
          rw [hEsq]
          linarith
        have huD : uD ≤ 2 * Real.exp δ * T.globalE Δ := by
          have hpt : ∀ x, Real.exp (-δ) * uD * T.E (lev (k + 1)) (χ k) x ≤
              T.E (lev (k + 1)) Δ x := by
            intro x
            have h1 := hDlo x
            have h2 := T.E_mono (lev (k + 1)) (T.adm_mul hΔa hχka) hΔa
              (fun y ↦ by
                have h := mul_nonneg (hΔ0 y) (sub_nonneg.mpr (hχ k y).2)
                linarith) x
            linarith
          have hG := T.globalE_mono (T.adm_smul (Real.exp (-δ) * uD) hEχa)
            (T.adm_E (lev (k + 1)) hΔa) hpt
          rw [T.globalE_smul (Real.exp (-δ) * uD) hEχa,
            T.globalE_tower (lev (k + 1)) hχka, T.globalE_tower (lev (k + 1)) hΔa] at hG
          have h4 : Real.exp (-δ) * uD * (1 / 2) ≤ T.globalE Δ := by
            have h := mul_le_mul_of_nonneg_left hg (mul_nonneg hEi0.le huD0)
            linarith
          have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos δ).le
          have h6 : Real.exp δ * (Real.exp (-δ) * uD * (1 / 2)) =
              Real.exp (-δ) * Real.exp δ * (uD / 2) := by ring
          rw [h6, hEEi, one_mul] at h5
          linarith
        obtain ⟨u', hu'k, hu'j⟩ : ∃ u' : ℕ → ℝ, u' k = uD ∧ ∀ j, j ≠ k → u' j = u j :=
          ⟨fun j ↦ if j = k then uD else u j, by simp, fun j hj ↦ by simp [hj]⟩
        have hcongr : ∀ j, j ≤ k →
            screenCert χ r₀ (screenA δ) (screenB δ) u' j =
              screenCert χ r₀ (screenA δ) (screenB δ) u j := fun j hj ↦
          screenCert_congr χ r₀ (screenA δ) (screenB δ) j
            (fun i hi ↦ hu'j i (Nat.ne_of_lt (lt_of_lt_of_le hi hj)))
        refine ⟨c + (uP - uD), u', ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · rw [hjk, hu'k, hcongr k le_rfl, ← hΔdef]
            exact ⟨huD0, fun _ ↦ huD, fun h ↦ absurd hact h⟩
          · have hjk' : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk
            rw [hu'j j hjk, hcongr j (Nat.le_of_lt hjk')]
            exact hu j hjk'
        · intro x
          have hΔ1 : screenCert χ r₀ (screenA δ) (screenB δ) u' (k + 1) =
              fun y ↦ Δ y * (1 - χ k y) +
                uD * (screenB δ * χ k y + screenA δ * (1 - χ k y)) := by
            funext y
            rw [screenCert_succ_apply, hcongr k le_rfl, ← hΔdef, hu'k]
          rw [hΔ1]
          have hq0 : 0 ≤ T.E (lev (k + 1)) (χ k) x :=
            T.E_nonneg (lev (k + 1)) hχka (fun y ↦ (hχ k y).1) x
          have hq1 : T.E (lev (k + 1)) (χ k) x ≤ 1 :=
            T.E_le_one (lev (k + 1)) hχka (fun y ↦ (hχ k y).2) x
          have hRHS : T.E (lev (k + 1)) (fun y ↦ Δ y * (1 - χ k y) +
              uD * (screenB δ * χ k y + screenA δ * (1 - χ k y))) x =
              T.E (lev (k + 1)) Δ x - T.E (lev (k + 1)) (fun y ↦ Δ y * χ k y) x +
                uD * (screenB δ * T.E (lev (k + 1)) (χ k) x +
                  screenA δ * (1 - T.E (lev (k + 1)) (χ k) x)) := by
            have e1 : (fun y ↦ Δ y * (1 - χ k y)) = fun y ↦ Δ y - Δ y * χ k y := by
              funext y
              ring
            rw [T.E_add (lev (k + 1)) (T.adm_mul hΔa h1χa)
                (T.adm_smul uD (T.adm_add (T.adm_smul (screenB δ) hχka)
                  (T.adm_smul (screenA δ) h1χa))) x,
              T.E_smul (lev (k + 1)) uD (T.adm_add (T.adm_smul (screenB δ) hχka)
                (T.adm_smul (screenA δ) h1χa)) x,
              T.E_add (lev (k + 1)) (T.adm_smul (screenB δ) hχka)
                (T.adm_smul (screenA δ) h1χa) x,
              T.E_smul (lev (k + 1)) (screenB δ) hχka x,
              T.E_smul (lev (k + 1)) (screenA δ) h1χa x,
              T.E_sub (lev (k + 1)) (T.adm_const 1) hχka x, T.E_const (lev (k + 1)) 1 x,
              e1, T.E_sub (lev (k + 1)) hΔa (T.adm_mul hΔa hχka) x]
          have hLHS : T.E (lev (k + 1)) f x - c =
              T.E (lev (k + 1)) (fun y ↦ (f y - c + Δ y) * χ k y) x -
                  T.E (lev (k + 1)) (fun y ↦ Δ y * χ k y) x +
                T.E (lev (k + 1)) (fun y ↦ (T.E (lev k) f y - c) * (1 - χ k y)) x := by
            have e1 : (fun y ↦ T.E (lev k) f y - c) = fun y ↦
                T.E (lev k) (fun z ↦ f z - c + Δ z) y * χ k y - T.E (lev k) Δ y * χ k y +
                  (T.E (lev k) f y - c) * (1 - χ k y) := by
              funext y
              rw [hEP y]
              ring
            rw [e0 x, e1, T.E_add (lev (k + 1))
                (T.adm_sub (T.adm_mul hEkP hχka) (T.adm_mul hEkD hχka))
                (T.adm_mul (T.adm_sub hEkf (T.adm_const c)) h1χa) x,
              T.E_sub (lev (k + 1)) (T.adm_mul hEkP hχka) (T.adm_mul hEkD hχka) x,
              hpullP x, hpullD x]
          have hT3 : |T.E (lev (k + 1)) (fun y ↦ (T.E (lev k) f y - c) * (1 - χ k y)) x| ≤
              T.E (lev (k + 1)) Δ x - T.E (lev (k + 1)) (fun y ↦ Δ y * χ k y) x := by
            have hDa3 : T.Adm (fun y ↦ T.E (lev k) Δ y * (1 - χ k y)) := T.adm_mul hEkD h1χa
            have hTa3 : T.Adm (fun y ↦ (T.E (lev k) f y - c) * (1 - χ k y)) :=
              T.adm_mul (T.adm_sub hEkf (T.adm_const c)) h1χa
            have hup := T.E_mono (lev (k + 1)) hTa3 hDa3 (fun y ↦
              mul_le_mul_of_nonneg_right (abs_le.mp (hcert' y)).2
                (sub_nonneg.mpr (hχ k y).2)) x
            have hlo := T.E_mono (lev (k + 1)) (T.adm_smul (-1) hDa3) hTa3 (fun y ↦ by
              have h := mul_le_mul_of_nonneg_right (abs_le.mp (hcert' y)).1
                (sub_nonneg.mpr (hχ k y).2)
              linarith) x
            rw [T.E_smul (lev (k + 1)) (-1) hDa3 x] at hlo
            have e3 : T.E (lev (k + 1)) (fun y ↦ T.E (lev k) Δ y * (1 - χ k y)) x =
                T.E (lev (k + 1)) Δ x - T.E (lev (k + 1)) (fun y ↦ Δ y * χ k y) x := by
              have e : (fun y ↦ T.E (lev k) Δ y * (1 - χ k y)) =
                  fun y ↦ T.E (lev k) Δ y - T.E (lev k) Δ y * χ k y := by
                funext y
                ring
              rw [e, T.E_sub (lev (k + 1)) hEkD (T.adm_mul hEkD hχka) x,
                T.E_tower (hlev k) hΔa x, hpullD x]
            rw [e3] at hup hlo
            rw [abs_le]
            constructor <;> linarith
          have hXPlo := hPlo x
          have hXPhi := hPhi x
          have hXDlo := hDlo x
          have hXDhi := hDhi x
          have hqEi : 0 ≤ 1 - Real.exp (-δ) * T.E (lev (k + 1)) (χ k) x := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hEi1) hq0]
          have t1 : 0 ≤ (Real.exp δ - 1) * T.E (lev (k + 1)) (χ k) x *
              (screenA δ * uD - uP) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hE1) hq0) (sub_nonneg.mpr hrel)
          have t2 : 0 ≤ uP * (1 - T.E (lev (k + 1)) (χ k) x) :=
            mul_nonneg huP0 (sub_nonneg.mpr hq1)
          have t3 : 0 ≤ uD * T.E (lev (k + 1)) (χ k) x *
              (Real.exp δ - 1 - (1 - Real.exp (-δ))) :=
            mul_nonneg (mul_nonneg huD0 hq0) (sub_nonneg.mpr hEE)
          have t4 : 0 ≤ (screenA δ - 1) * uD * (1 - T.E (lev (k + 1)) (χ k) x) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hA1) huD0) (sub_nonneg.mpr hq1)
          have s1 : 0 ≤ (screenA δ * uD - uP) *
              (1 - Real.exp (-δ) * T.E (lev (k + 1)) (χ k) x) :=
            mul_nonneg (sub_nonneg.mpr hrel) hqEi
          have s2 : 0 ≤ uD * (1 - T.E (lev (k + 1)) (χ k) x) :=
            mul_nonneg huD0 (sub_nonneg.mpr hq1)
          have s3 : 0 ≤ screenA δ * uD * T.E (lev (k + 1)) (χ k) x *
              (Real.exp δ - 1 - (1 - Real.exp (-δ))) :=
            mul_nonneg (mul_nonneg (mul_nonneg hA0 huD0) hq0) (sub_nonneg.mpr hEE)
          have e : T.E (lev (k + 1)) f x - (c + (uP - uD)) =
              T.E (lev (k + 1)) f x - c - (uP - uD) := by ring
          rw [hRHS, e, hLHS, hBA]
          rw [abs_le] at hT3 ⊢
          constructor
          · linarith [s1, s2, s3, hXPlo, hXDhi, hT3.1]
          · linarith [t1, t2, t3, t4, hXPhi, hXDlo, hT3.2]
      · -- a skipped screen
        have hχ0 : ∀ x, χ k x = 0 := hχz k hkK hact
        obtain ⟨u', hu'k, hu'j⟩ : ∃ u' : ℕ → ℝ, u' k = 0 ∧ ∀ j, j ≠ k → u' j = u j :=
          ⟨fun j ↦ if j = k then 0 else u j, by simp, fun j hj ↦ by simp [hj]⟩
        have hcongr : ∀ j, j ≤ k →
            screenCert χ r₀ (screenA δ) (screenB δ) u' j =
              screenCert χ r₀ (screenA δ) (screenB δ) u j := fun j hj ↦
          screenCert_congr χ r₀ (screenA δ) (screenB δ) j
            (fun i hi ↦ hu'j i (Nat.ne_of_lt (lt_of_lt_of_le hi hj)))
        refine ⟨c, u', ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · rw [hjk, hu'k]
            exact ⟨le_rfl, fun h ↦ absurd h hact, fun _ ↦ rfl⟩
          · have hjk' : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk
            rw [hu'j j hjk, hcongr j (Nat.le_of_lt hjk')]
            exact hu j hjk'
        · intro x
          have hΔ1 : screenCert χ r₀ (screenA δ) (screenB δ) u' (k + 1) =
              screenCert χ r₀ (screenA δ) (screenB δ) u k := by
            funext y
            rw [screenCert_succ_apply, hcongr k le_rfl, hu'k, hχ0 y]
            ring
          have hΔa : T.Adm (screenCert χ r₀ (screenA δ) (screenB δ) u k) :=
            adm_screenCert T hχa r₀ (screenA δ) (screenB δ) u k
          have hEkD := T.adm_E (lev k) hΔa
          have hup := T.E_mono (lev (k + 1)) (T.adm_sub hEkf (T.adm_const c)) hEkD
            (fun y ↦ (abs_le.mp (hcert y)).2) x
          have hlo := T.E_mono (lev (k + 1)) (T.adm_smul (-1) hEkD)
            (T.adm_sub hEkf (T.adm_const c)) (fun y ↦ by
              have h := (abs_le.mp (hcert y)).1
              linarith) x
          rw [T.E_smul (lev (k + 1)) (-1) hEkD x] at hlo
          rw [T.E_tower (hlev k) hΔa x] at hup hlo
          rw [hΔ1, e0 x, abs_le]
          constructor <;> linarith
  obtain ⟨c, u, hu, hcert⟩ := hS K le_rfl
  have hu0 : ∀ j < K, 0 ≤ u j := fun j hj ↦ (hu j hj).1
  -- the global mean of the certificate against the numbers
  have hQG : ∀ j, j ≤ K →
      T.globalE (screenCert χ r₀ (screenA δ) (screenB δ) u j) ≤
        screenQ r₀ (screenA δ) (screenB δ) w u j := by
    intro j hj
    have h : T.globalE (fun x ↦ screenCert χ r₀ (screenA δ) (screenB δ) u j x *
        runFrom χ j 0 x) ≤ wFrom w j 0 * screenQ r₀ (screenA δ) (screenB δ) w u j :=
      functional_cert_run_le T T.globalE (fun hf hg ↦ T.globalE_add hf hg)
        (fun c _ hf ↦ T.globalE_smul c hf) (fun hf hg h ↦ T.globalE_mono hf hg h) hχa hχ hr
        hA0 hB0 j (fun i hi ↦ hu0 i (lt_of_lt_of_le hi hj))
        (fun l d hld ↦ hrunG l d (by omega)) j 0 (by omega)
    have e : (fun x ↦ screenCert χ r₀ (screenA δ) (screenB δ) u j x * runFrom χ j 0 x) =
        screenCert χ r₀ (screenA δ) (screenB δ) u j := by
      funext x
      rw [runFrom_zero_apply, mul_one]
    have e2 : wFrom w j 0 = 1 := rfl
    rw [e, e2, one_mul] at h
    exact h
  have hQ0 : ∀ j, j ≤ K → 0 ≤ screenQ r₀ (screenA δ) (screenB δ) w u j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hr
    | succ j ih =>
      intro hj
      have e : screenQ r₀ (screenA δ) (screenB δ) w u (j + 1) =
          w j * screenQ r₀ (screenA δ) (screenB δ) w u j +
            (screenB δ + screenA δ * w j) * u j := rfl
      rw [e]
      exact add_nonneg (mul_nonneg (hw j) (ih (by omega)))
        (mul_nonneg (add_nonneg hB0 (mul_nonneg hA0 (hw j))) (hu0 j (by omega)))
  have hrate0 : ∀ j, 0 ≤ screenRate δ act w j := by
    intro j
    unfold screenRate
    split_ifs with hact
    · have h1 : 0 ≤ 2 * Real.exp δ * (screenB δ + screenA δ * w j) :=
        mul_nonneg (by positivity) (add_nonneg hB0 (mul_nonneg hA0 (hw j)))
      have h2 := hw j
      linarith
    · exact hw j
  have hQle : ∀ j, j ≤ K → screenQ r₀ (screenA δ) (screenB δ) w u j ≤
      r₀ * ∏ i ∈ Finset.range j, screenRate δ act w i := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : screenQ r₀ (screenA δ) (screenB δ) w u 0 = r₀ := rfl
      rw [e0]
      simp
    | succ j ih =>
      intro hj
      have hjK : j < K := by omega
      have e : screenQ r₀ (screenA δ) (screenB δ) w u (j + 1) =
          w j * screenQ r₀ (screenA δ) (screenB δ) w u j +
            (screenB δ + screenA δ * w j) * u j := rfl
      have hstep : screenQ r₀ (screenA δ) (screenB δ) w u (j + 1) ≤
          screenRate δ act w j * screenQ r₀ (screenA δ) (screenB δ) w u j := by
        rw [e]
        unfold screenRate
        split_ifs with hact
        · have h2 := (hu j hjK).2.1 hact
          have h3 := mul_le_mul_of_nonneg_left (hQG j (by omega))
            (by positivity : (0 : ℝ) ≤ 2 * Real.exp δ)
          have h5 := mul_le_mul_of_nonneg_left (h2.trans h3)
            (add_nonneg hB0 (mul_nonneg hA0 (hw j)))
          linarith
        · rw [(hu j hjK).2.2 hact]
          simp
      rw [Finset.prod_range_succ]
      have h6 := mul_le_mul_of_nonneg_left (ih (by omega)) (hrate0 j)
      linarith
  refine ⟨c, ?_, ?_⟩
  · have hΔa : T.Adm (screenCert χ r₀ (screenA δ) (screenB δ) u K) :=
      adm_screenCert T hχa r₀ (screenA δ) (screenB δ) u K
    have hEKf := T.adm_E (lev K) hfa
    have hEKD := T.adm_E (lev K) hΔa
    have hup := T.globalE_mono (T.adm_sub hEKf (T.adm_const c)) hEKD
      (fun y ↦ (abs_le.mp (hcert y)).2)
    have hlo := T.globalE_mono (T.adm_smul (-1) hEKD) (T.adm_sub hEKf (T.adm_const c))
      (fun y ↦ by
        have h := (abs_le.mp (hcert y)).1
        linarith)
    rw [T.globalE_smul (-1) hEKD] at hlo
    rw [T.globalE_sub hEKf (T.adm_const c), T.globalE_const c, T.globalE_tower (lev K) hfa,
      T.globalE_tower (lev K) hΔa] at hup hlo
    have h1 := hQG K le_rfl
    have h2 := hQle K le_rfl
    rw [abs_le]
    constructor <;> linarith
  · intro ω hrunω
    have h : T.E (lev K) (fun x ↦ screenCert χ r₀ (screenA δ) (screenB δ) u K x *
        runFrom χ K 0 x) ω ≤ wFrom w K 0 * screenQ r₀ (screenA δ) (screenB δ) w u K :=
      functional_cert_run_le T (fun g ↦ T.E (lev K) g ω)
        (fun hf hg ↦ T.E_add (lev K) hf hg ω) (fun c _ hf ↦ T.E_smul (lev K) c hf ω)
        (fun hf hg h ↦ T.E_mono (lev K) hf hg h ω) hχa hχ hr hA0 hB0 K hu0 hrunω K 0
        (by omega)
    have e : (fun x ↦ screenCert χ r₀ (screenA δ) (screenB δ) u K x * runFrom χ K 0 x) =
        screenCert χ r₀ (screenA δ) (screenB δ) u K := by
      funext x
      rw [runFrom_zero_apply, mul_one]
    have e2 : wFrom w K 0 = 1 := rfl
    rw [e, e2, one_mul] at h
    have h1 := hcert ω
    have h2 := hQle K le_rfl
    linarith

/-- **THE CONDITIONAL MEAN AGAINST THE GLOBAL MEAN.** At a point at which the runs that end at
    `K` weigh at most `wFrom`, the conditional mean of `f` at the level `lev K` lies within the
    width of `f` times the product of the rates of the screens from the global mean of `f`. -/
theorem classTower_screened_sub_globalE_le {Ω : Type*} (T : ClassCondExpectTower Ω)
    (lev : ℕ → ℕ) (hlev : ∀ k, lev k ≤ lev (k + 1))
    (Inner : ℕ → (Ω → ℝ) → Prop)
    (hI_adm : ∀ k Y, Inner k Y → T.Adm Y)
    (hI_const : ∀ k (c : ℝ), Inner k (fun _ ↦ c))
    (hI_add : ∀ k Y Z, Inner k Y → Inner k Z → Inner k (fun x ↦ Y x + Z x))
    (hI_mul : ∀ k Y Z, Inner k Y → Inner k Z → Inner k (fun x ↦ Y x * Z x))
    (hI_mono : ∀ k Y, Inner k Y → Inner (k + 1) Y)
    {f : Ω → ℝ} (hf : Inner 0 f) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hfb : ∀ x, a₀ ≤ f x ∧ f x ≤ b₀)
    (χ : ℕ → Ω → ℝ) (hχI : ∀ k, Inner (k + 1) (χ k))
    (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (act : ℕ → Prop) [DecidablePred act]
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (K : ℕ)
    (hχz : ∀ k < K, ¬ act k → ∀ x, χ k x = 0)
    (hpull : ∀ k < K, act k → ∀ Y, Inner k Y → ∀ ω,
      T.E (lev (k + 1)) (fun x ↦ T.E (lev k) Y x * χ k x) ω =
        T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω)
    (hratio : ∀ k < K, act k → ∀ Y, Inner k Y → (∀ x, 0 ≤ T.E (lev k) Y x) →
      ∃ u : ℝ, 0 ≤ u ∧
        (∀ ω, Real.exp (-δ) * u * T.E (lev (k + 1)) (χ k) ω ≤
          T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω) ∧
        (∀ ω, T.E (lev (k + 1)) (fun x ↦ Y x * χ k x) ω ≤
          Real.exp δ * u * T.E (lev (k + 1)) (χ k) ω))
    (hhalf : ∀ k < K, act k → (1 / 2 : ℝ) ≤ T.globalE (χ k))
    (hrunG : ∀ l d, l + d ≤ K → T.globalE (runFrom χ l d) ≤ wFrom w l d)
    (ω : Ω) (hrunω : ∀ l d, l + d = K → T.E (lev K) (runFrom χ l d) ω ≤ wFrom w l d) :
    |T.E (lev K) f ω - T.globalE f| ≤
      (b₀ - a₀) * ∏ j ∈ Finset.range K, screenRate δ act w j := by
  obtain ⟨c, hc1, hc2⟩ := classTower_screened_contraction T lev hlev Inner hI_adm hI_const
    hI_add hI_mul hI_mono hf hab hfb χ hχI hχ hδ act w hw K hχz hpull hratio hhalf hrunG
  have h1 := abs_le.mp hc1
  have h2 := abs_le.mp (hc2 ω hrunω)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end

end Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
