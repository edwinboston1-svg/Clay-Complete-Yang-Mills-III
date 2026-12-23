/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D

/-!
# The pointwise certificate of the screened contraction of a conditional mean

Namespace
`Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The towers of conditional means on a class of functions `ClassCondExpectTower` (root 912) with
the screens, the runs `runFrom`, the certificate `screenCert`, the numbers `screenQ` and the
rates `screenRate` of root 2315.

## What it proves

1. `screenCert_mono`: the certificate grows with the numbers `u`.
2. `screenU δ act w r₀`, the explicit numbers of the certificate:
   `2 exp δ · r₀ · ∏_{i < j} screenRate δ act w i` at an active screen `j`, `0` at a skipped
   one; `screenQ_screenU_le`: with these numbers `Q j ≤ r₀ ∏_{i < j} screenRate δ act w i`.
3. `functional_abs_sub_le_of_cert`: FROM A CERTIFICATE TO ANY MEAN. If
   `|E_M[f] - c| ≤ E_M[screenCert … u K]` at every point, then for every positive linear
   functional `Λ` on the admissible functions that fixes the constants, with
   `Λ (E_M[g]) = Λ g`, under which the runs that end at `K` weigh at most `wFrom w l d`:
   `|Λ f - c| ≤ screenQ r₀ A B w u K`.
4. `classTower_screened_certificate`: THE CERTIFICATE AT EVERY POINT. Under the hypotheses of
   `classTower_screened_contraction` of root 2315 (the class `Inner`, the rule that takes a
   screen out of an inner conditional mean, the two-sided ratio at every active screen,
   `1/2 ≤ globalE (χ k)`, `χ k = 0` at every skipped screen, the runs under `globalE`) there is
   a number `c` with `|globalE f - c| ≤ (b₀ - a₀)/2 · ∏_{k < K} screenRate δ act w k` and, AT
   EVERY POINT `x`,
   `|E_(lev K)[f] x - c| ≤ E_(lev K)[screenCert χ ((b₀ - a₀)/2) A B (screenU …) K] x`,
   the certificate with the explicit numbers.

## The row

Root 2315 states the contraction at the points at which the runs of unclean screens weigh at
most `wFrom` under the conditional mean of the last level. A conditional mean over a larger
set, or a mean under another law, of `E_(lev K)[f]` meets points at which they do not. The
certificate holds at every point and it is the conditional mean of an explicit polynomial in
the screens: by 3 it passes to every positive functional that is compatible with the last
level, and the weights that enter are those of the runs under that functional.

## The constant at the values its hypotheses force

The certificate at `K = 0` is the constant `(b₀ - a₀)/2`. Under a functional with the same
weights `w` the bound of 3 is at most `(b₀ - a₀)/2` times the product of the rates of root
2315 (`screenQ_screenU_le`): `0.6285` a screen at `δ = 0.05`, `w = 0.05`.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of root
1594), through the top level difference of the dial corrected cell field (roots 2290, 2296):
its pyramid mean is a mean, over the coarse field inside the ball and the fine links of the
ball, of a one-rung conditional mean over the non-tree links of a region; 3 carries the
contraction through the ring groups to that mean.

## The controls

With `K = 0` statement 4 is `|E_(lev 0)[f] - c| ≤ (b₀ - a₀)/2`. In 3 the functional
`Λ g = E_M[g] ω` gives the statement of root 2315 at the point `ω`.

## Domain of the theorems

Every tower of conditional means on a class of functions of any type.
-/

set_option autoImplicit false

namespace Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D

noncomputable section

open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D

/-! ## Section 1. The certificate with explicit numbers -/

/-- The certificate grows with the numbers `u`. -/
theorem screenCert_mono {Ω : Type*} {χ : ℕ → Ω → ℝ} (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {r₀ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {u u' : ℕ → ℝ} :
    ∀ k, (∀ j < k, u j ≤ u' j) →
      ∀ x, screenCert χ r₀ A B u k x ≤ screenCert χ r₀ A B u' k x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    exact le_rfl
  | succ k ih =>
    intro h x
    rw [screenCert_succ_apply, screenCert_succ_apply]
    have h1 := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) x
    have h2 : 0 ≤ 1 - χ k x := sub_nonneg.mpr (hχ k x).2
    have h3 := h k (Nat.lt_succ_self k)
    have h4 : 0 ≤ B * χ k x + A * (1 - χ k x) :=
      add_nonneg (mul_nonneg hB (hχ k x).1) (mul_nonneg hA h2)
    exact add_le_add (mul_le_mul_of_nonneg_right h1 h2) (mul_le_mul_of_nonneg_right h3 h4)

/-- The explicit numbers of the certificate. -/
def screenU (δ : ℝ) (act : ℕ → Prop) [DecidablePred act] (w : ℕ → ℝ) (r₀ : ℝ) (j : ℕ) : ℝ :=
  if act j then 2 * Real.exp δ * (r₀ * ∏ i ∈ Finset.range j, screenRate δ act w i) else 0

theorem screenRate_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (act : ℕ → Prop) [DecidablePred act]
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (j : ℕ) : 0 ≤ screenRate δ act w j := by
  have hE1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have hE2 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have hA0 : 0 ≤ screenA δ := by
    unfold screenA
    linarith
  have hB0 : 0 ≤ screenB δ := by
    unfold screenB
    exact mul_nonneg (by linarith) (by linarith)
  unfold screenRate
  split_ifs with hact
  · have h1 : 0 ≤ 2 * Real.exp δ * (screenB δ + screenA δ * w j) :=
      mul_nonneg (by positivity) (add_nonneg hB0 (mul_nonneg hA0 (hw j)))
    have h2 := hw j
    linarith
  · exact hw j

theorem screenU_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (act : ℕ → Prop) [DecidablePred act]
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {r₀ : ℝ} (hr : 0 ≤ r₀) (j : ℕ) :
    0 ≤ screenU δ act w r₀ j := by
  unfold screenU
  split_ifs with hact
  · exact mul_nonneg (by positivity)
      (mul_nonneg hr (Finset.prod_nonneg fun i _ ↦ screenRate_nonneg hδ act hw i))
  · exact le_rfl

/-- With the explicit numbers, `Q j` is at most `r₀` times the product of the rates. -/
theorem screenQ_screenU_le (δ : ℝ) (act : ℕ → Prop) [DecidablePred act]
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (r₀ : ℝ) :
    ∀ j, screenQ r₀ (screenA δ) (screenB δ) w (screenU δ act w r₀) j ≤
      r₀ * ∏ i ∈ Finset.range j, screenRate δ act w i := by
  intro j
  induction j with
  | zero =>
    have e0 : screenQ r₀ (screenA δ) (screenB δ) w (screenU δ act w r₀) 0 = r₀ := rfl
    rw [e0]
    simp
  | succ j ih =>
    have e : screenQ r₀ (screenA δ) (screenB δ) w (screenU δ act w r₀) (j + 1) =
        w j * screenQ r₀ (screenA δ) (screenB δ) w (screenU δ act w r₀) j +
          (screenB δ + screenA δ * w j) * screenU δ act w r₀ j := rfl
    rw [e, Finset.prod_range_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (hw j)
    by_cases hact : act j
    · have eU : screenU δ act w r₀ j =
          2 * Real.exp δ * (r₀ * ∏ i ∈ Finset.range j, screenRate δ act w i) := by
        simp [screenU, hact]
      have eR : screenRate δ act w j =
          w j + 2 * Real.exp δ * (screenB δ + screenA δ * w j) := by
        simp [screenRate, hact]
      rw [eU, eR]
      linarith
    · have eU : screenU δ act w r₀ j = 0 := by
        simp [screenU, hact]
      have eR : screenRate δ act w j = w j := by
        simp [screenRate, hact]
      rw [eU, eR]
      linarith

/-! ## Section 2. From a certificate to any mean -/

/-- **FROM A CERTIFICATE TO ANY MEAN.** A certificate at every point of the conditional mean of
    the level `M` passes to every positive linear functional that fixes the constants and is
    compatible with that level: the weights that enter are those of the runs under the
    functional. -/
theorem functional_abs_sub_le_of_cert {Ω : Type*} (T : ClassCondExpectTower Ω)
    (Λ : (Ω → ℝ) → ℝ)
    (hΛadd : ∀ {f g : Ω → ℝ}, T.Adm f → T.Adm g → Λ (fun x ↦ f x + g x) = Λ f + Λ g)
    (hΛsmul : ∀ (c : ℝ) {f : Ω → ℝ}, T.Adm f → Λ (fun x ↦ c * f x) = c * Λ f)
    (hΛmono : ∀ {f g : Ω → ℝ}, T.Adm f → T.Adm g → (∀ x, f x ≤ g x) → Λ f ≤ Λ g)
    (hΛconst : ∀ c : ℝ, Λ (fun _ ↦ c) = c)
    (M : ℕ) (hΛtower : ∀ {g : Ω → ℝ}, T.Adm g → Λ (T.E M g) = Λ g)
    {χ : ℕ → Ω → ℝ} (hχa : ∀ k, T.Adm (χ k)) (hχ : ∀ k x, 0 ≤ χ k x ∧ χ k x ≤ 1)
    {r₀ A B : ℝ} (hr : 0 ≤ r₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {w u : ℕ → ℝ} (K : ℕ) (hu : ∀ j < K, 0 ≤ u j)
    (hrun : ∀ l d, l + d = K → Λ (runFrom χ l d) ≤ wFrom w l d)
    {f : Ω → ℝ} (hfa : T.Adm f) {c : ℝ}
    (hcert : ∀ x, |T.E M f x - c| ≤ T.E M (screenCert χ r₀ A B u K) x) :
    |Λ f - c| ≤ screenQ r₀ A B w u K := by
  have hΔa : T.Adm (screenCert χ r₀ A B u K) := adm_screenCert T hχa r₀ A B u K
  have hEf := T.adm_E M hfa
  have hED := T.adm_E M hΔa
  have hsub : Λ (fun x ↦ T.E M f x - c) = Λ f - c := by
    have e : (fun x ↦ T.E M f x - c) = fun x ↦ T.E M f x + (-c) := by
      funext x
      ring
    rw [e, hΛadd hEf (T.adm_const (-c)), hΛconst (-c), hΛtower hfa]
    ring
  have hup := hΛmono (T.adm_sub hEf (T.adm_const c)) hED (fun y ↦ (abs_le.mp (hcert y)).2)
  have hlo := hΛmono (T.adm_smul (-1) hED) (T.adm_sub hEf (T.adm_const c))
    (fun y ↦ by
      have h := (abs_le.mp (hcert y)).1
      linarith)
  rw [hΛsmul (-1) hED] at hlo
  rw [hsub, hΛtower hΔa] at hup hlo
  have h : Λ (fun x ↦ screenCert χ r₀ A B u K x * runFrom χ K 0 x) ≤
      wFrom w K 0 * screenQ r₀ A B w u K :=
    functional_cert_run_le T Λ @hΛadd hΛsmul @hΛmono hχa hχ hr hA hB K hu hrun K 0 (by omega)
  have e : (fun x ↦ screenCert χ r₀ A B u K x * runFrom χ K 0 x) =
      screenCert χ r₀ A B u K := by
    funext x
    rw [runFrom_zero_apply, mul_one]
  have e2 : wFrom w K 0 = 1 := rfl
  rw [e, e2, one_mul] at h
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 3. The certificate at every point -/

/-- **THE CERTIFICATE AT EVERY POINT.** There is a number `c` within half the width of `f`
    times the product of the rates from the global mean of `f`, such that at every point the
    conditional mean of `f` at the level `lev K` lies within the conditional mean of the
    certificate with the explicit numbers from `c`. -/
theorem classTower_screened_certificate {Ω : Type*} (T : ClassCondExpectTower Ω)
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
      ∀ x, |T.E (lev K) f x - c| ≤
        T.E (lev K) (screenCert χ ((b₀ - a₀) / 2) (screenA δ) (screenB δ)
          (screenU δ act w ((b₀ - a₀) / 2)) K) x := by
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
  have hule : ∀ j, j < K → u j ≤ screenU δ act w r₀ j := by
    intro j hj
    unfold screenU
    split_ifs with hact
    · have h1 := (hu j hj).2.1 hact
      have h2 := mul_le_mul_of_nonneg_left
        ((hQG j (Nat.le_of_lt hj)).trans (hQle j (Nat.le_of_lt hj)))
        (by positivity : (0 : ℝ) ≤ 2 * Real.exp δ)
      exact h1.trans h2
    · exact le_of_eq ((hu j hj).2.2 hact)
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
  · intro x
    have hΔa : T.Adm (screenCert χ r₀ (screenA δ) (screenB δ) u K) :=
      adm_screenCert T hχa r₀ (screenA δ) (screenB δ) u K
    have hΔa' : T.Adm (screenCert χ r₀ (screenA δ) (screenB δ) (screenU δ act w r₀) K) :=
      adm_screenCert T hχa r₀ (screenA δ) (screenB δ) (screenU δ act w r₀) K
    have h1 := T.E_mono (lev K) hΔa hΔa' (screenCert_mono hχ hA0 hB0 K hule) x
    exact (hcert x).trans h1

end

end Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
