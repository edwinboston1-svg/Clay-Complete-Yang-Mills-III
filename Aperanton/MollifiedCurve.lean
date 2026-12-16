/-
  Aperanton/MollifiedCurve.lean -- KERNELS, THE MOLLIFIED CURVE AND ITS DERIVATIVE, THE
  APPROXIMATION AT A POINT OF CONTINUITY, NONNEGATIVE DERIVATIVES OF EVEN ORDER, AND TAYLOR'S
  FORMULA FOR A SEQUENCE OF CURVES EACH THE DERIVATIVE OF THE ONE BEFORE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 49
  (staked alone, `84fde69100`, before any line of this file), rows M1, M4, M4', M6 and the
  formula M8 rests on.  No datum, no family of a field theory and no lattice in this file.

  `K` is a complete complex inner product space.  `IsKer r k`: `k : ℝ → ℝ` smooth, zero outside
  `[−r, r]`.  `kD k = −k′`.  `mol w k s = ∫ k(θ − s) • w(θ) dθ`.  `cutIcc d f` is `f` on
  `[−d, d]` and `0` outside.

  What is proved.
   M1   `hasDerivAt_mol`: for an integrable `w` and a kernel `k`, `mol w k` has the derivative
        `mol w (kD k) s` at every `s`.  (The convolution with a `C¹` function of compact support.)
   M6   `exists_ker_approx`: at a point of continuity of an integrable `w` there are kernels of
        arbitrarily small radius with `‖mol w k 0 − w 0‖ ≤ ε`.
   M4   `evenDeriv_bound`: `Eₙ′ = Oₙ`, `Oₙ′ = Eₙ₊₁`, `Eₙ ≥ 0`, `Oₙ(0) = 0` on `(−d, d)` give
        `Eₙ₊ⱼ(0) u²ʲ/(2j)! ≤ Eₙ(u)` for `0 ≤ u < d`.
   M4'  `evenDeriv_live`: `Eₙ = (−1)ⁿ cos`, `Oₙ = (−1)ⁿ⁺¹ sin` have every hypothesis of M4 but
        the positivity and fail its conclusion at `n = 1`, `j = 1`, `u = 1`.
   For M8  `derivSeq_remainder`, `derivSeq_hasSum`: curves `Aₙ` with `Aₙ′ = Aₙ₊₁` and
        `‖Aₙ(σ)‖ ρⁿ ≤ C n!` on `(−d, d)`: `A₀(s) = Σₘ (sᵐ/m!) • Aₘ(0)` for `|s| < d`, `|s| < ρ`.
        Its proof is the fencing theorem and an induction; Mathlib's Taylor formula with
        derivatives within a set is not used.

  Classical.  W = 0; the claim is the build.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.SymmetricJet

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace Aperanton.SymmetricJet

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## Kernels -/

/-- **A KERNEL OF RADIUS `r`**: a smooth real function that vanishes outside `[−r, r]`. -/
structure IsKer (r : ℝ) (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  supp : ∀ u, k u ≠ 0 → |u| ≤ r

/-- `D k = −k′`. -/
def kD (k : ℝ → ℝ) : ℝ → ℝ := fun u ↦ -deriv k u

lemma IsKer.mono {r r' : ℝ} {k : ℝ → ℝ} (h : IsKer r k) (hr : r ≤ r') : IsKer r' k :=
  ⟨h.smooth, fun u hu ↦ (h.supp u hu).trans hr⟩

lemma IsKer.continuous {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : Continuous k := h.smooth.continuous

lemma IsKer.zero_of_lt {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) {u : ℝ} (hu : r < |u|) : k u = 0 := by
  by_contra hne
  exact absurd (h.supp u hne) (not_le.mpr hu)

lemma IsKer.hasCompactSupport {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : HasCompactSupport k := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun u hu ↦ ?_
  by_contra hne
  exact hu (abs_le.mp (h.supp u hne))

lemma IsKer.bounded {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |k u| ≤ B := by
  obtain ⟨C, hC⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  exact ⟨max C 0, le_max_right _ _, fun u ↦ ((Real.norm_eq_abs _).symm.le.trans (hC u)).trans
    (le_max_left _ _)⟩

/-- The derivative of a kernel is a kernel of the same radius. -/
lemma IsKer.kD_ker {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : IsKer r (kD k) where
  smooth := ((contDiff_infty_iff_deriv.mp h.smooth).2).neg
  supp := by
    intro u hu
    by_contra hur
    rw [not_le] at hur
    have hopen : IsOpen {v : ℝ | r < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : k =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hur] with v hv
      exact h.zero_of_lt hv
    apply hu
    show -deriv k u = 0
    rw [hev.deriv_eq, deriv_const, neg_zero]

lemma IsKer.iterate {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : ∀ n : ℕ, IsKer r (kD^[n] k)
  | 0 => h
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact (IsKer.iterate h n).kD_ker

/-- The reflected kernel. -/
lemma IsKer.neg {r : ℝ} {k : ℝ → ℝ} (h : IsKer r k) : IsKer r (fun u ↦ k (-u)) where
  smooth := h.smooth.comp contDiff_neg
  supp := fun u hu ↦ by
    have := h.supp (-u) hu
    rwa [abs_neg] at this

/-! ## The mollified curve -/

/-- **THE MOLLIFIED CURVE** `mol w k s = ∫ k(θ − s) • w(θ) dθ`. -/
def mol (w : ℝ → K) (k : ℝ → ℝ) (s : ℝ) : K := ∫ θ, k (θ - s) • w θ

lemma aestronglyMeasurable_mol_integrand {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ}
    (hk : IsKer r k) (s : ℝ) : AEStronglyMeasurable (fun θ ↦ k (θ - s) • w θ) volume :=
  ((hk.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).smul
    hw.aestronglyMeasurable

lemma integrable_mol_integrand {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ}
    (hk : IsKer r k) (s : ℝ) : Integrable (fun θ ↦ k (θ - s) • w θ) := by
  obtain ⟨B, hB0, hB⟩ := hk.bounded
  refine (hw.norm.const_mul B).mono' (aestronglyMeasurable_mol_integrand hw hk s)
    (Eventually.of_forall fun θ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- A mollified curve is bounded by the bound of the kernel times the integral of the norm. -/
lemma norm_mol_le {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) {B : ℝ}
    (hB : ∀ u, |k u| ≤ B) (s : ℝ) : ‖mol w k s‖ ≤ B * ∫ θ, ‖w θ‖ := by
  unfold mol
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_mol_integrand hw hk s).norm (hw.norm.const_mul B) fun θ ↦ ?_
  show ‖k (θ - s) • w θ‖ ≤ B * ‖w θ‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- **M1: THE DERIVATIVE OF A MOLLIFIED CURVE.** -/
theorem hasDerivAt_mol {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k)
    (s : ℝ) : HasDerivAt (mol w k) (mol w (kD k) s) s := by
  set L : K →L[ℝ] ℝ →L[ℝ] K := (ContinuousLinearMap.lsmul ℝ ℝ).flip with hL
  set g : ℝ → ℝ := fun u ↦ k (-u) with hg
  have hgk : IsKer r g := hk.neg
  have hg1 : ContDiff ℝ 1 g := hgk.smooth.of_le (by exact_mod_cast le_top)
  have h := hgk.hasCompactSupport.hasDerivAt_convolution_right L hw.locallyIntegrable hg1 s
  have e1 : MeasureTheory.convolution w g L volume = mol w k := by
    funext x
    show ∫ t, L (w t) (g (x - t)) = ∫ θ, k (θ - x) • w θ
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    show k (-(x - t)) • w t = k (t - x) • w t
    rw [neg_sub]
  have e2 : MeasureTheory.convolution w (deriv g) L volume s = mol w (kD k) s := by
    show ∫ t, L (w t) (deriv g (s - t)) = ∫ θ, kD k (θ - s) • w θ
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    show deriv g (s - t) • w t = kD k (t - s) • w t
    have e3 : deriv g (s - t) = kD k (t - s) := by
      show deriv (fun u ↦ k (-u)) (s - t) = -deriv k (t - s)
      rw [deriv_comp_neg, neg_sub]
    rw [e3]
  rw [e1, e2] at h
  exact h

/-- The mollified curves of the iterated derivatives of a kernel: each is the derivative of the
one before. -/
lemma hasDerivAt_mol_iterate {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ}
    (hk : IsKer r k) (n : ℕ) (s : ℝ) :
    HasDerivAt (mol w (kD^[n] k)) (mol w (kD^[n + 1] k) s) s := by
  rw [Function.iterate_succ_apply']
  exact hasDerivAt_mol hw (hk.iterate n) s

/-! ## The truncation of a curve to a closed interval -/

/-- The curve on `[−d, d]`, `0` outside. -/
def cutIcc (d : ℝ) (f : ℝ → K) : ℝ → K := (Set.Icc (-d) d).indicator f

lemma cutIcc_of_abs_le {d : ℝ} {f : ℝ → K} {θ : ℝ} (h : |θ| ≤ d) : cutIcc d f θ = f θ :=
  Set.indicator_of_mem (show θ ∈ Set.Icc (-d) d from abs_le.mp h) f

lemma integrable_cutIcc {d : ℝ} {f : ℝ → K} (hf : ContinuousOn f (Set.Icc (-d) d)) :
    Integrable (cutIcc d f) :=
  (hf.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma continuousAt_cutIcc_zero {d : ℝ} (hd : 0 < d) {f : ℝ → K}
    (hf : ContinuousOn f (Set.Icc (-d) d)) : ContinuousAt (cutIcc d f) 0 := by
  have hmem : Set.Icc (-d) d ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hd
  have h1 : ContinuousAt f 0 := hf.continuousAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with θ hθ
  exact (Set.indicator_of_mem hθ f).symm

/-! ## M6. The approximation at a point of continuity -/

/-- **M6: THE APPROXIMATION.**  At a point of continuity of an integrable `w` there are kernels of
arbitrarily small radius whose mollified vector is as near to `w 0` as asked. -/
theorem exists_ker_approx {w : ℝ → K} (hw : Integrable w) (hc : ContinuousAt w 0) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (r : ℝ) (k : ℝ → ℝ), 0 < r ∧ r < δ ∧ IsKer r k ∧ ‖mol w k 0 - w 0‖ ≤ ε := by
  obtain ⟨η, hη, hηw⟩ := Metric.continuousAt_iff.mp hc ε hε
  set ρ : ℝ := min η δ / 2 with hρdef
  have hm : 0 < min η δ := lt_min hη hδ
  have hρ : 0 < ρ := by positivity
  have hρη : ρ < η := by
    have := min_le_left η δ
    linarith
  have hρδ : ρ < δ := by
    have := min_le_right η δ
    linarith
  let φ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set k : ℝ → ℝ := φ.normed volume with hk
  have hsupp : ∀ u, k u ≠ 0 → |u| < ρ := by
    intro u hu
    have hmem : u ∈ Function.support (φ.normed volume) := hu
    rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hker : IsKer ρ k := ⟨φ.contDiff_normed, fun u hu ↦ (hsupp u hu).le⟩
  have hknn : ∀ u, 0 ≤ k u := fun u ↦ φ.nonneg_normed u
  have hkint : ∫ u, k u = 1 := φ.integral_normed
  have hkI : Integrable k := hker.continuous.integrable_of_hasCompactSupport hker.hasCompactSupport
  refine ⟨ρ, k, hρ, hρδ, hker, ?_⟩
  have hI1 : Integrable (fun θ ↦ k θ • w θ) := by
    have := integrable_mol_integrand hw hker 0
    simpa using this
  have hI2 : Integrable (fun θ ↦ k θ • w 0) := hkI.smul_const (w 0)
  have e1 : mol w k 0 - w 0 = ∫ θ, k θ • (w θ - w 0) := by
    have h2 : ∫ θ, k θ • w 0 = w 0 := by
      rw [integral_smul_const, hkint, one_smul]
    have h3 : mol w k 0 = ∫ θ, k θ • w θ := by
      unfold mol
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      show k (θ - 0) • w θ = k θ • w θ
      rw [sub_zero]
    have h4 : ∫ θ, k θ • (w θ - w 0) = (∫ θ, k θ • w θ) - ∫ θ, k θ • w 0 := by
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      show k θ • (w θ - w 0) = k θ • w θ - k θ • w 0
      rw [smul_sub]
    rw [h4, h3, h2]
  rw [e1]
  have hbound : ∀ θ, ‖k θ • (w θ - w 0)‖ ≤ ε * k θ := by
    intro θ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hknn θ), mul_comm]
    by_cases hk0 : k θ = 0
    · rw [hk0, mul_zero, mul_zero]
    · have hθ : dist θ 0 < η := by
        rw [Real.dist_eq, sub_zero]
        exact (hsupp θ hk0).trans hρη
      have := (hηw hθ).le
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_right this (hknn θ)
  calc ‖∫ θ, k θ • (w θ - w 0)‖ ≤ ∫ θ, ε * k θ :=
        norm_integral_le_of_norm_le (hkI.const_mul ε) (Eventually.of_forall hbound)
    _ = ε := by rw [integral_const_mul, hkint, mul_one]

/-! ## M4. Nonnegative derivatives of even order -/

/-- A function with a nonnegative derivative on `[0, d)` does not decrease there. -/
lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {d : ℝ}
    (hf : ∀ u, |u| < d → HasDerivAt f (f' u) u) (hf' : ∀ u, 0 ≤ u → u < d → 0 ≤ f' u)
    {c : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) : f 0 ≤ f c := by
  have hin : ∀ u ∈ Set.Icc (0 : ℝ) c, |u| < d := fun u hu ↦ by
    rw [abs_of_nonneg hu.1]
    exact lt_of_le_of_lt hu.2 hcd
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) c) := fun u hu ↦
    (hf u (hin u hu)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) c)) := fun u hu ↦
    (hf u (hin u (interior_subset hu))).differentiableAt.differentiableWithinAt
  have hnn : ∀ u ∈ interior (Set.Icc (0 : ℝ) c), 0 ≤ deriv f u := fun u hu ↦ by
    have hu' := interior_subset hu
    rw [(hf u (hin u hu')).deriv]
    exact hf' u hu'.1 (lt_of_le_of_lt hu'.2 hcd)
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hcont hdiff hnn
    (Set.left_mem_Icc.mpr hc0) (Set.right_mem_Icc.mpr hc0) hc0

/-- The derivative of `c v^{m+1}/(m+1)!` is `c v^m/m!`. -/
lemma hasDerivAt_monomial (c : ℝ) (m : ℕ) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ c * v ^ (m + 1) / ((m + 1).factorial : ℝ))
      (c * v ^ m / (m.factorial : ℝ)) v := by
  have h := ((hasDerivAt_pow (m + 1) v).const_mul c).div_const ((m + 1).factorial : ℝ)
  have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm : ((m : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have e : c * (((m + 1 : ℕ) : ℝ) * v ^ (m + 1 - 1)) / ((m + 1).factorial : ℝ) =
      c * v ^ m / (m.factorial : ℝ) := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  rw [e] at h
  exact h

/-- **M4: NONNEGATIVE DERIVATIVES OF EVEN ORDER.**  `Eₙ′ = Oₙ`, `Oₙ′ = Eₙ₊₁`, `Eₙ ≥ 0`, `Oₙ(0) = 0` on `(−d, d)`: for
`0 ≤ u < d`, `Eₙ₊ⱼ(0) u²ʲ/(2j)! ≤ Eₙ(u)`. -/
theorem evenDeriv_bound {E O : ℕ → ℝ → ℝ} {d : ℝ}
    (hE : ∀ n u, |u| < d → HasDerivAt (E n) (O n u) u)
    (hO : ∀ n u, |u| < d → HasDerivAt (O n) (E (n + 1) u) u)
    (hpos : ∀ n u, |u| < d → 0 ≤ E n u) (hO0 : ∀ n, O n 0 = 0) :
    ∀ (j n : ℕ) (u : ℝ), 0 ≤ u → u < d →
      E (n + j) 0 * u ^ (2 * j) / ((2 * j).factorial : ℝ) ≤ E n u := by
  have habs : ∀ {v : ℝ}, 0 ≤ v → v < d → |v| < d := fun hv0 hvd ↦ by
    rw [abs_of_nonneg hv0]
    exact hvd
  have hOnn : ∀ n s, 0 ≤ s → s < d → 0 ≤ O n s := fun n s hs0 hsd ↦ by
    have h := le_of_hasDerivAt_nonneg (hO n) (fun v hv0 hvd ↦ hpos (n + 1) v (habs hv0 hvd))
      hs0 hsd
    rw [hO0 n] at h
    exact h
  intro j
  induction j with
  | zero =>
    intro n u hu0 hud
    have h := le_of_hasDerivAt_nonneg (hE n) (hOnn n) hu0 hud
    rw [Nat.mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, add_zero]
    exact h
  | succ j ih =>
    intro n u hu0 hud
    have hd0 : 0 < d := lt_of_le_of_lt hu0 hud
    have hz : |(0 : ℝ)| < d := by
      rw [abs_zero]
      exact hd0
    set c : ℝ := E (n + (j + 1)) 0 with hc
    have hc0 : 0 ≤ c := hpos _ 0 hz
    have ih1 : ∀ s, 0 ≤ s → s < d →
        c * s ^ (2 * j) / ((2 * j).factorial : ℝ) ≤ E (n + 1) s := by
      intro s hs0 hsd
      have h := ih (n + 1) s hs0 hsd
      have e : n + 1 + j = n + (j + 1) := by omega
      rw [e] at h
      exact h
    -- the first step: `Oₙ(s) ≥ c s^{2j+1}/(2j+1)!`
    have h1 : ∀ s, 0 ≤ s → s < d →
        c * s ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) ≤ O n s := by
      intro s hs0 hsd
      have hder : ∀ v, |v| < d → HasDerivAt
          (fun v ↦ O n v - c * v ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
          (E (n + 1) v - c * v ^ (2 * j) / ((2 * j).factorial : ℝ)) v :=
        fun v hv ↦ (hO n v hv).sub (hasDerivAt_monomial c (2 * j) v)
      have h := le_of_hasDerivAt_nonneg hder
        (fun v hv0 hvd ↦ sub_nonneg.mpr (ih1 v hv0 hvd)) hs0 hsd
      have e0 : O n 0 - c * (0 : ℝ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) = 0 := by
        rw [hO0 n, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, sub_zero]
      rw [e0] at h
      linarith
    -- the second step: `Eₙ(u) ≥ c u^{2j+2}/(2j+2)!`
    have hder : ∀ v, |v| < d → HasDerivAt
        (fun v ↦ E n v - c * v ^ (2 * j + 1 + 1) / ((2 * j + 1 + 1).factorial : ℝ))
        (O n v - c * v ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) v :=
      fun v hv ↦ (hE n v hv).sub (hasDerivAt_monomial c (2 * j + 1) v)
    have h := le_of_hasDerivAt_nonneg hder
      (fun v hv0 hvd ↦ sub_nonneg.mpr (h1 v hv0 hvd)) hu0 hud
    have e0 : E n 0 - c * (0 : ℝ) ^ (2 * j + 1 + 1) / ((2 * j + 1 + 1).factorial : ℝ) = E n 0 := by
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, sub_zero]
    rw [e0] at h
    have hE0 : 0 ≤ E n 0 := hpos n 0 hz
    have e2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [e2]
    linarith

/-- **M4′: THE LIVE SIDE OF M4.**  `Eₙ = (−1)ⁿ cos` and `Oₙ = (−1)ⁿ⁺¹ sin` have every hypothesis
of M4 but the positivity of `Eₙ`, and the conclusion of M4 fails for them at `n = 1`, `j = 1`,
`u = 1`: it reads `1/2 ≤ −cos 1`. -/
theorem evenDeriv_live :
    ∃ E O : ℕ → ℝ → ℝ, (∀ n u, HasDerivAt (E n) (O n u) u) ∧
      (∀ n u, HasDerivAt (O n) (E (n + 1) u) u) ∧ (∀ n, O n 0 = 0) ∧
      ¬ (E (1 + 1) 0 * (1 : ℝ) ^ (2 * 1) / ((2 * 1).factorial : ℝ) ≤ E 1 1) := by
  refine ⟨fun n v ↦ (-1 : ℝ) ^ n * Real.cos v, fun n v ↦ (-1 : ℝ) ^ (n + 1) * Real.sin v,
    fun n u ↦ ?_, fun n u ↦ ?_, fun n ↦ ?_, ?_⟩
  · have h := (Real.hasDerivAt_cos u).const_mul ((-1 : ℝ) ^ n)
    have e : (-1 : ℝ) ^ n * -Real.sin u = (-1 : ℝ) ^ (n + 1) * Real.sin u := by
      rw [pow_succ]
      ring
    rw [e] at h
    exact h
  · exact (Real.hasDerivAt_sin u).const_mul ((-1 : ℝ) ^ (n + 1))
  · show (-1 : ℝ) ^ (n + 1) * Real.sin 0 = 0
    rw [Real.sin_zero, mul_zero]
  · show ¬ ((-1 : ℝ) ^ (1 + 1) * Real.cos 0 * (1 : ℝ) ^ (2 * 1) / ((2 * 1).factorial : ℝ) ≤
      (-1 : ℝ) ^ 1 * Real.cos 1)
    have hc := Real.cos_one_pos
    have h2 : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [Real.cos_zero, h2]
    intro h
    norm_num at h
    linarith

/-! ## Taylor's formula for a sequence of curves, each the derivative of the one before -/

lemma hasDerivAt_pow_div_factorial (m : ℕ) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ (m + 1) / ((m + 1).factorial : ℝ)) (v ^ m / (m.factorial : ℝ))
      v := by
  have h := hasDerivAt_monomial 1 m v
  simpa only [one_mul] using h

/-- The derivative of a Taylor polynomial with vector coefficients. -/
lemma hasDerivAt_taylorPoly (c : ℕ → K) : ∀ (n : ℕ) (σ : ℝ),
    HasDerivAt (fun σ : ℝ ↦ ∑ m ∈ Finset.range (n + 1), (σ ^ m / (m.factorial : ℝ)) • c m)
      (∑ m ∈ Finset.range n, (σ ^ m / (m.factorial : ℝ)) • c (m + 1)) σ
  | 0, σ => by
      have e : (fun σ : ℝ ↦ ∑ m ∈ Finset.range (0 + 1), (σ ^ m / (m.factorial : ℝ)) • c m) =
          fun _ ↦ c 0 := by
        funext σ
        rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      rw [e, Finset.sum_range_zero]
      exact hasDerivAt_const σ (c 0)
  | n + 1, σ => by
      have ih := hasDerivAt_taylorPoly c n σ
      have ht : HasDerivAt (fun σ : ℝ ↦ (σ ^ (n + 1) / ((n + 1).factorial : ℝ)) • c (n + 1))
          ((σ ^ n / (n.factorial : ℝ)) • c (n + 1)) σ :=
        (hasDerivAt_pow_div_factorial n σ).smul_const (c (n + 1))
      have hs := ih.add ht
      have e1 : (fun σ : ℝ ↦ ∑ m ∈ Finset.range (n + 1 + 1), (σ ^ m / (m.factorial : ℝ)) • c m) =
          fun σ ↦ (∑ m ∈ Finset.range (n + 1), (σ ^ m / (m.factorial : ℝ)) • c m) +
            (σ ^ (n + 1) / ((n + 1).factorial : ℝ)) • c (n + 1) :=
        funext fun σ ↦ Finset.sum_range_succ _ _
      rw [e1, Finset.sum_range_succ]
      exact hs

/-- **THE REMAINDER.**  For `0 ≤ s < d` and a bound `M` of the `(j + n)`-th curve on
`[0, s]`: the `j`-th curve at `s` minus its Taylor polynomial of `n` terms has norm at most
`M sⁿ/n!`. -/
lemma derivSeq_remainder {A : ℕ → ℝ → K} {d : ℝ}
    (hA : ∀ n σ, |σ| < d → HasDerivAt (A n) (A (n + 1) σ) σ) :
    ∀ (n j : ℕ) (M s : ℝ), 0 ≤ s → s < d → (∀ σ, 0 ≤ σ → σ ≤ s → ‖A (j + n) σ‖ ≤ M) →
      ‖A j s - ∑ m ∈ Finset.range n, (s ^ m / (m.factorial : ℝ)) • A (j + m) 0‖ ≤
        M * s ^ n / (n.factorial : ℝ)
  | 0, j, M, s, hs0, hsd, hM => by
      rw [Finset.sum_range_zero, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]
      exact hM s hs0 le_rfl
  | n + 1, j, M, s, hs0, hsd, hM => by
      set g : ℝ → K := fun σ ↦
        A j σ - ∑ m ∈ Finset.range (n + 1), (σ ^ m / (m.factorial : ℝ)) • A (j + m) 0 with hg
      set g' : ℝ → K := fun σ ↦
        A (j + 1) σ - ∑ m ∈ Finset.range n, (σ ^ m / (m.factorial : ℝ)) • A (j + (m + 1)) 0
        with hg'
      have habs : ∀ σ, 0 ≤ σ → σ ≤ s → |σ| < d := fun σ h0 h1 ↦ by
        rw [abs_of_nonneg h0]
        exact lt_of_le_of_lt h1 hsd
      have hder : ∀ σ, 0 ≤ σ → σ ≤ s → HasDerivAt g (g' σ) σ := fun σ h0 h1 ↦
        (hA j σ (habs σ h0 h1)).sub (hasDerivAt_taylorPoly (fun m ↦ A (j + m) 0) n σ)
      have hbound : ∀ σ, 0 ≤ σ → σ ≤ s → ‖g' σ‖ ≤ M * σ ^ n / (n.factorial : ℝ) := by
        intro σ h0 h1
        have ih := derivSeq_remainder hA n (j + 1) M σ h0 (lt_of_le_of_lt h1 hsd)
          (fun τ ht0 ht1 ↦ by
            have h2 := hM τ ht0 (ht1.trans h1)
            have e : j + 1 + n = j + (n + 1) := by omega
            rw [e]
            exact h2)
        have e : (fun m ↦ (σ ^ m / (m.factorial : ℝ)) • A (j + 1 + m) 0) =
            fun m ↦ (σ ^ m / (m.factorial : ℝ)) • A (j + (m + 1)) 0 := funext fun m ↦ by
          have e3 : j + 1 + m = j + (m + 1) := by omega
          rw [e3]
        rw [e] at ih
        exact ih
      have hg0 : g 0 = 0 := by
        show A j 0 - ∑ m ∈ Finset.range (n + 1), ((0 : ℝ) ^ m / (m.factorial : ℝ)) • A (j + m) 0
          = 0
        have h1 : ∑ m ∈ Finset.range (n + 1), ((0 : ℝ) ^ m / (m.factorial : ℝ)) • A (j + m) 0 =
            A j 0 := by
          rw [Finset.sum_range_succ']
          have h2 : ∑ m ∈ Finset.range n,
              ((0 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) • A (j + (m + 1)) 0 = 0 :=
            Finset.sum_eq_zero fun m _ ↦ by
              rw [zero_pow (Nat.succ_ne_zero m), zero_div, zero_smul]
          rw [h2, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
            add_zero]
        rw [h1, sub_self]
      have hcont : ContinuousOn g (Set.Icc 0 s) := fun σ hσ ↦
        (hder σ hσ.1 hσ.2).continuousAt.continuousWithinAt
      have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g')
        (a := 0) (b := s) (B := fun σ ↦ M * σ ^ (n + 1) / ((n + 1).factorial : ℝ))
        (B' := fun σ ↦ M * σ ^ n / (n.factorial : ℝ)) hcont
        (fun σ hσ ↦ (hder σ hσ.1 hσ.2.le).hasDerivWithinAt)
        (by
          show ‖g 0‖ ≤ M * (0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
          rw [hg0, norm_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div])
        (fun σ ↦ hasDerivAt_monomial M n σ) (fun σ hσ ↦ hbound σ hσ.1 hσ.2.le)
      exact hfence (Set.right_mem_Icc.mpr hs0)

/-- **TAYLOR'S FORMULA, ON THE RIGHT OF `0`.** -/
theorem derivSeq_hasSum_nonneg {A : ℕ → ℝ → K} {d C ρ : ℝ}
    (hA : ∀ n σ, |σ| < d → HasDerivAt (A n) (A (n + 1) σ) σ) (hρ : 0 < ρ)
    (hbd : ∀ n σ, |σ| < d → ‖A n σ‖ * ρ ^ n ≤ C * (n.factorial : ℝ)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsd : s < d) (hsρ : s < ρ) :
    HasSum (fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • A m 0) (A 0 s) := by
  have hq0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hq1 : s / ρ < 1 := (div_lt_one hρ).mpr hsρ
  have hd0 : 0 < d := lt_of_le_of_lt hs0 hsd
  have hz : |(0 : ℝ)| < d := by
    rw [abs_zero]
    exact hd0
  have hAn : ∀ n σ, |σ| < d → ‖A n σ‖ ≤ C * (n.factorial : ℝ) / ρ ^ n := fun n σ hσ ↦ by
    rw [le_div_iff₀ (pow_pos hρ n)]
    exact hbd n σ hσ
  have hscale : ∀ n : ℕ, C * (n.factorial : ℝ) / ρ ^ n * s ^ n / (n.factorial : ℝ) =
      C * (s / ρ) ^ n := by
    intro n
    have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hρn : ρ ^ n ≠ 0 := (pow_pos hρ n).ne'
    rw [div_pow]
    field_simp
  have hterm : ∀ m : ℕ, ‖(s ^ m / (m.factorial : ℝ)) • A m 0‖ ≤ C * (s / ρ) ^ m := by
    intro m
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
    have hc : 0 ≤ s ^ m / (m.factorial : ℝ) := div_nonneg (pow_nonneg hs0 m) hf.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, ← hscale m]
    have h1 := hAn m 0 hz
    calc s ^ m / (m.factorial : ℝ) * ‖A m 0‖
        ≤ s ^ m / (m.factorial : ℝ) * (C * (m.factorial : ℝ) / ρ ^ m) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = C * (m.factorial : ℝ) / ρ ^ m * s ^ m / (m.factorial : ℝ) := by ring
  have hsum : Summable fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • A m 0 :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left C) hterm
  have hrem : ∀ n : ℕ,
      ‖A 0 s - ∑ m ∈ Finset.range n, (s ^ m / (m.factorial : ℝ)) • A m 0‖ ≤ C * (s / ρ) ^ n := by
    intro n
    have h := derivSeq_remainder hA n 0 (C * (n.factorial : ℝ) / ρ ^ n) s hs0 hsd
      (fun σ h0 h1 ↦ by
        rw [zero_add]
        exact hAn n σ (by
          rw [abs_of_nonneg h0]
          exact lt_of_le_of_lt h1 hsd))
    have e : (fun m ↦ (s ^ m / (m.factorial : ℝ)) • A (0 + m) 0) =
        fun m ↦ (s ^ m / (m.factorial : ℝ)) • A m 0 := funext fun m ↦ by rw [zero_add]
    rw [e, hscale n] at h
    exact h
  have htend : Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n, (s ^ m / (m.factorial : ℝ)) • A m 0) atTop
      (𝓝 (A 0 s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgeo : Tendsto (fun n : ℕ ↦ C * (s / ρ) ^ n) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
      rwa [mul_zero] at h
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hgeo
    rw [norm_sub_rev]
    exact hrem n
  have huniq := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
  rw [← huniq]
  exact hsum.hasSum

/-- **TAYLOR'S FORMULA FOR A SEQUENCE OF CURVES.**  Curves `Aₙ` on `(−d, d)` with `Aₙ′ = Aₙ₊₁` and
`‖Aₙ(σ)‖ ρⁿ ≤ C n!`: for `|s| < d`, `|s| < ρ`, `A₀(s) = Σₘ (sᵐ/m!) • Aₘ(0)`. -/
theorem derivSeq_hasSum {A : ℕ → ℝ → K} {d C ρ : ℝ}
    (hA : ∀ n σ, |σ| < d → HasDerivAt (A n) (A (n + 1) σ) σ) (hρ : 0 < ρ)
    (hbd : ∀ n σ, |σ| < d → ‖A n σ‖ * ρ ^ n ≤ C * (n.factorial : ℝ)) {s : ℝ} (hsd : |s| < d)
    (hsρ : |s| < ρ) :
    HasSum (fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • A m 0) (A 0 s) := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hsd hsρ
    exact derivSeq_hasSum_nonneg hA hρ hbd h hsd hsρ
  · rw [abs_of_neg h] at hsd hsρ
    set B : ℕ → ℝ → K := fun n σ ↦ ((-1 : ℝ) ^ n) • A n (-σ) with hB
    have hBder : ∀ n σ, |σ| < d → HasDerivAt (B n) (B (n + 1) σ) σ := by
      intro n σ hσ
      have hσ' : |(-σ)| < d := by rwa [abs_neg]
      have h1 : HasDerivAt (fun σ : ℝ ↦ A n (-σ)) (-(A (n + 1) (-σ))) σ := by
        have h2 := HasDerivAt.scomp (h := fun σ : ℝ ↦ -σ) σ (hA n (-σ) hσ') (hasDerivAt_neg σ)
        have e : (-1 : ℝ) • A (n + 1) (-σ) = -(A (n + 1) (-σ)) := neg_one_smul ℝ _
        rw [e] at h2
        exact h2
      have h3 := h1.const_smul ((-1 : ℝ) ^ n)
      have e : ((-1 : ℝ) ^ n) • -(A (n + 1) (-σ)) = ((-1 : ℝ) ^ (n + 1)) • A (n + 1) (-σ) := by
        rw [pow_succ, mul_smul, neg_one_smul]
      rw [e] at h3
      exact h3
    have hBbd : ∀ n σ, |σ| < d → ‖B n σ‖ * ρ ^ n ≤ C * (n.factorial : ℝ) := by
      intro n σ hσ
      show ‖((-1 : ℝ) ^ n) • A n (-σ)‖ * ρ ^ n ≤ C * (n.factorial : ℝ)
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hbd n (-σ) (by rwa [abs_neg])
    have hs' := derivSeq_hasSum_nonneg hBder hρ hBbd (s := -s) (by linarith) hsd hsρ
    have e0 : B 0 (-s) = A 0 s := by
      show ((-1 : ℝ) ^ 0) • A 0 (- -s) = A 0 s
      rw [pow_zero, one_smul, neg_neg]
    have e1 : (fun m : ℕ ↦ ((-s) ^ m / (m.factorial : ℝ)) • B m 0) =
        fun m ↦ (s ^ m / (m.factorial : ℝ)) • A m 0 := by
      funext m
      show ((-s) ^ m / (m.factorial : ℝ)) • (((-1 : ℝ) ^ m) • A m (-0)) =
        (s ^ m / (m.factorial : ℝ)) • A m 0
      have h1 : (-s) ^ m * (-1 : ℝ) ^ m = s ^ m := by
        rw [← mul_pow]
        congr 1
        ring
      rw [neg_zero, smul_smul, div_mul_eq_mul_div, h1]
    rw [e0, e1] at hs'
    exact hs'

end

end Aperanton.SymmetricJet

#print axioms Aperanton.SymmetricJet.hasDerivAt_mol
#print axioms Aperanton.SymmetricJet.norm_mol_le
#print axioms Aperanton.SymmetricJet.exists_ker_approx
#print axioms Aperanton.SymmetricJet.evenDeriv_bound
#print axioms Aperanton.SymmetricJet.evenDeriv_live
#print axioms Aperanton.SymmetricJet.derivSeq_remainder
#print axioms Aperanton.SymmetricJet.derivSeq_hasSum
