/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepAfterACommonBlockKernel4D

/-!
# A further common kernel keeps the bounds of the ratio of the two coarse weights

Namespace `Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D`.

After a common kernel `Q` the two lattices of the step of the comparison are read through the
ratio `ρ` of their two coarse weights: `pushWeight Q C_K = C_Q * ρ`, with `C_K` the coarse
weight of the step at `y'` and `C_Q` the coarse weight of `Q` at `y`. Here a second kernel
`Q₂` follows `Q`.

* `continuous_pushWeight`: the pushforward of a continuous function by a continuous kernel is
  continuous.
* `compKer Q Q₂`: the composite kernel, `∫ Q U V * Q₂ V V' dV`.
* `compKer_nonneg`, `integral_compKer`, `continuous_compKer`: the composite of two kernels that
  are continuous, non-negative and of unit integral is continuous, non-negative and of unit
  integral.
* `pushWeight_compKer`: the pushforward by the composite is the pushforward by `Q₂` of the
  pushforward by `Q`.
* `coarseBoltzmann4D_compKer`: the coarse weight of the composite is the pushforward by `Q₂`
  of the coarse weight of `Q`.
* `pushWeight_le_mul_pushWeight`, `mul_pushWeight_le_pushWeight`: for a kernel `Q₂ ≥ 0`,
  `T ≤ b W` gives `pushWeight Q₂ T ≤ b pushWeight Q₂ W`, and `a W ≤ T` gives
  `a pushWeight Q₂ W ≤ pushWeight Q₂ T`.
* `bounds_of_pushWeight_of_ratio`: if `T = W ρ` with `W ≥ 0` and `a ≤ ρ ≤ b`, then
  `a pushWeight Q₂ W ≤ pushWeight Q₂ T ≤ b pushWeight Q₂ W`.
* `ratio_bounds_of_eq`: `a w ≤ t ≤ b w`, `w > 0` and `t = w ρ'` give `a ≤ ρ' ≤ b`.
* `bounds_of_the_coarse_weights_of_compKer`: if the ratio `ρ` after `Q` has `a ≤ ρ ≤ b`, then
  after the composite of `Q` and `Q₂ ≥ 0` the pushforward of the coarse weight of the step lies
  between `a` and `b` times the coarse weight of the composite at `y`.
* `ratio_bounds_of_compKer`: every ratio `ρ'` after the composite, at a configuration where
  the coarse weight of the composite at `y` is positive, has `a ≤ ρ' ≤ b`.

So the composite of `Q` with a further kernel is again a kernel of the statement of the step
after a common kernel, and the ratio after it takes its values between the same two bounds.
-/

set_option autoImplicit false

namespace Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Nk Nf Nm Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nk μ)] [∀ μ, NeZero (Nf μ)]
  [∀ μ, NeZero (Nm μ)] [∀ μ, NeZero (Nc μ)]

/-! ## Section 1. The pushforward of a continuous function is continuous -/

/-- The pushforward of a continuous function by a continuous kernel is continuous. -/
theorem continuous_pushWeight {Q : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hQ : Continuous (Function.uncurry Q)) {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    Continuous (pushWeight Q F) := by
  let Φ : (Link4D Nc → G) → (Link4D Nf → G) → ℝ := fun V U ↦ Q U V * F U
  have hΦ : Continuous (Function.uncurry Φ) :=
    (hQ.comp (continuous_snd.prodMk continuous_fst)).mul (hF.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set ((Link4D Nc → G) × (Link4D Nf → G)))).exists_bound_of_continuousOn hΦ.continuousOn
  have h : Continuous fun V : Link4D Nc → G ↦ ∫ U, Φ V U ∂(linkHaar4D G Nf) :=
    continuous_of_dominated
      (fun V ↦ (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun V ↦ Filter.Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun U ↦ hΦ.comp (continuous_id.prodMk continuous_const))
  exact h

/-! ## Section 2. The composite of two kernels -/

/-- The composite of two kernels: `∫ Q U V * Q₂ V V' dV`. -/
def compKer (Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ)
    (Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ) (U : Link4D Nf → G)
    (V' : Link4D Nc → G) : ℝ :=
  pushWeight Q₂ (Q U) V'

omit [T2Space G] [SecondCountableTopology G] [∀ (μ : Fin 4), NeZero (Nf μ)] in
/-- The composite of two kernels `≥ 0` is `≥ 0`. -/
theorem compKer_nonneg {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ0 : ∀ U V, 0 ≤ Q U V)
    (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V') (U : Link4D Nf → G) (V' : Link4D Nc → G) :
    0 ≤ compKer Q Q₂ U V' := by
  unfold compKer pushWeight
  exact integral_nonneg fun V ↦ mul_nonneg (hQ₂0 V V') (hQ0 U V)

omit [T2Space G] [∀ (μ : Fin 4), NeZero (Nf μ)] in
/-- The composite of two continuous kernels of unit integral has unit integral. -/
theorem integral_compKer {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQn : ∀ U : Link4D Nf → G, ∫ V : Link4D Nm → G, Q U V ∂(linkHaar4D G Nm) = 1)
    (hQ₂ : Continuous (Function.uncurry Q₂))
    (hQ₂n : ∀ V : Link4D Nm → G, ∫ V' : Link4D Nc → G, Q₂ V V' ∂(linkHaar4D G Nc) = 1)
    (U : Link4D Nf → G) :
    ∫ V' : Link4D Nc → G, compKer Q Q₂ U V' ∂(linkHaar4D G Nc) = 1 := by
  have hQU : Continuous (Q U) := hQ.comp (continuous_const.prodMk continuous_id)
  unfold compKer
  rw [integral_pushWeight hQ₂ hQ₂n hQU]
  exact hQn U

/-- The composite of two continuous kernels is continuous. -/
theorem continuous_compKer {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ₂ : Continuous (Function.uncurry Q₂)) :
    Continuous (Function.uncurry (compKer Q Q₂)) := by
  let Φ : ((Link4D Nf → G) × (Link4D Nc → G)) → (Link4D Nm → G) → ℝ :=
    fun p V ↦ Q₂ V p.2 * Q p.1 V
  have hΦ : Continuous (Function.uncurry Φ) :=
    (hQ₂.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
      (hQ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ :
    Set (((Link4D Nf → G) × (Link4D Nc → G)) × (Link4D Nm → G)))).exists_bound_of_continuousOn
      hΦ.continuousOn
  have h : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
      ∫ V, Φ p V ∂(linkHaar4D G Nm) :=
    continuous_of_dominated
      (fun p ↦ (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun V ↦ hM (p, V) (Set.mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun V ↦ hΦ.comp (continuous_id.prodMk continuous_const))
  exact h

omit [T2Space G] in
/-- The pushforward by the composite of two continuous kernels is the pushforward by the
    second of the pushforward by the first. -/
theorem pushWeight_compKer {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ₂ : Continuous (Function.uncurry Q₂)) {F : (Link4D Nf → G) → ℝ} (hF : Continuous F)
    (V' : Link4D Nc → G) :
    pushWeight (compKer Q Q₂) F V' = pushWeight Q₂ (pushWeight Q F) V' := by
  have hjoint : Continuous (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nm → G) ↦
      Q₂ V V' * Q U V * F U) :=
    ((hQ₂.comp (continuous_snd.prodMk continuous_const)).mul hQ).mul (hF.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nm → G) ↦
      Q₂ V V' * Q U V * F U) ((linkHaar4D G Nf).prod (linkHaar4D G Nm)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc pushWeight (compKer Q Q₂) F V'
      = ∫ U, ∫ V, Q₂ V V' * Q U V * F U ∂(linkHaar4D G Nm) ∂(linkHaar4D G Nf) := by
        simp only [pushWeight, compKer]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        exact (integral_mul_const (F U) _).symm
    _ = ∫ V, ∫ U, Q₂ V V' * Q U V * F U ∂(linkHaar4D G Nf) ∂(linkHaar4D G Nm) :=
        integral_integral_swap hInt
    _ = pushWeight Q₂ (pushWeight Q F) V' := by
        simp only [pushWeight]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change ∫ U, Q₂ V V' * Q U V * F U ∂(linkHaar4D G Nf) =
          Q₂ V V' * ∫ U, Q U V * F U ∂(linkHaar4D G Nf)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        change Q₂ V V' * Q U V * F U = Q₂ V V' * (Q U V * F U)
        ring

omit [T2Space G] in
/-- The coarse weight of the composite is the pushforward by the second kernel of the coarse
    weight of the first. -/
theorem coarseBoltzmann4D_compKer {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ₂ : Continuous (Function.uncurry Q₂)) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (V' : Link4D Nc → G) :
    coarseBoltzmann4D G (compKer Q Q₂) s β V' =
      pushWeight Q₂ (coarseBoltzmann4D G Q s β) V' :=
  pushWeight_compKer hQ hQ₂ (continuous_wilsonBoltzmann4D G hs β) V'

/-! ## Section 3. A kernel `≥ 0` keeps two-sided bounds -/

omit [T2Space G] in
/-- For a continuous kernel `Q₂ ≥ 0` and continuous `W`, `T` with `T ≤ b W`:
    `pushWeight Q₂ T ≤ b pushWeight Q₂ W`. -/
theorem pushWeight_le_mul_pushWeight {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ}
    (hQ₂ : Continuous (Function.uncurry Q₂)) (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V')
    {W T : (Link4D Nm → G) → ℝ} (hW : Continuous W) (hT : Continuous T) {b : ℝ}
    (h : ∀ V, T V ≤ b * W V) (V' : Link4D Nc → G) :
    pushWeight Q₂ T V' ≤ b * pushWeight Q₂ W V' := by
  have hc : Continuous fun V : Link4D Nm → G ↦ Q₂ V V' :=
    hQ₂.comp (continuous_id.prodMk continuous_const)
  have hiT : Integrable (fun V ↦ Q₂ V V' * T V) (linkHaar4D G Nm) :=
    (hc.mul hT).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiW : Integrable (fun V ↦ Q₂ V V' * W V) (linkHaar4D G Nm) :=
    (hc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold pushWeight
  rw [← integral_const_mul]
  refine integral_mono hiT (hiW.const_mul b) fun V ↦ ?_
  change Q₂ V V' * T V ≤ b * (Q₂ V V' * W V)
  calc Q₂ V V' * T V ≤ Q₂ V V' * (b * W V) := mul_le_mul_of_nonneg_left (h V) (hQ₂0 V V')
    _ = b * (Q₂ V V' * W V) := by ring

omit [T2Space G] in
/-- For a continuous kernel `Q₂ ≥ 0` and continuous `W`, `T` with `a W ≤ T`:
    `a pushWeight Q₂ W ≤ pushWeight Q₂ T`. -/
theorem mul_pushWeight_le_pushWeight {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ}
    (hQ₂ : Continuous (Function.uncurry Q₂)) (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V')
    {W T : (Link4D Nm → G) → ℝ} (hW : Continuous W) (hT : Continuous T) {a : ℝ}
    (h : ∀ V, a * W V ≤ T V) (V' : Link4D Nc → G) :
    a * pushWeight Q₂ W V' ≤ pushWeight Q₂ T V' := by
  have hc : Continuous fun V : Link4D Nm → G ↦ Q₂ V V' :=
    hQ₂.comp (continuous_id.prodMk continuous_const)
  have hiT : Integrable (fun V ↦ Q₂ V V' * T V) (linkHaar4D G Nm) :=
    (hc.mul hT).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiW : Integrable (fun V ↦ Q₂ V V' * W V) (linkHaar4D G Nm) :=
    (hc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold pushWeight
  rw [← integral_const_mul]
  refine integral_mono (hiW.const_mul a) hiT fun V ↦ ?_
  change a * (Q₂ V V' * W V) ≤ Q₂ V V' * T V
  calc a * (Q₂ V V' * W V) = Q₂ V V' * (a * W V) := by ring
    _ ≤ Q₂ V V' * T V := mul_le_mul_of_nonneg_left (h V) (hQ₂0 V V')

omit [T2Space G] in
/-- **A further kernel keeps the bounds of a ratio.** If `T = W ρ` with `W ≥ 0` and
    `a ≤ ρ ≤ b`, then for a continuous kernel `Q₂ ≥ 0`:
    `a pushWeight Q₂ W ≤ pushWeight Q₂ T ≤ b pushWeight Q₂ W`. -/
theorem bounds_of_pushWeight_of_ratio {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ}
    (hQ₂ : Continuous (Function.uncurry Q₂)) (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V')
    {W T ρ : (Link4D Nm → G) → ℝ} (hW : Continuous W) (hT : Continuous T)
    (hW0 : ∀ V, 0 ≤ W V) (hρ : ∀ V, T V = W V * ρ V) {a b : ℝ} (ha : ∀ V, a ≤ ρ V)
    (hb : ∀ V, ρ V ≤ b) (V' : Link4D Nc → G) :
    a * pushWeight Q₂ W V' ≤ pushWeight Q₂ T V' ∧
      pushWeight Q₂ T V' ≤ b * pushWeight Q₂ W V' := by
  refine ⟨mul_pushWeight_le_pushWeight hQ₂ hQ₂0 hW hT (fun V ↦ ?_) V',
    pushWeight_le_mul_pushWeight hQ₂ hQ₂0 hW hT (fun V ↦ ?_) V'⟩
  · rw [hρ V, mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha V) (hW0 V)
  · rw [hρ V, mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb V) (hW0 V)

/-- `a w ≤ t ≤ b w`, `w > 0` and `t = w ρ'` give `a ≤ ρ' ≤ b`. -/
theorem ratio_bounds_of_eq {w t a b ρ' : ℝ} (hw : 0 < w) (h1 : a * w ≤ t) (h2 : t ≤ b * w)
    (h : t = w * ρ') : a ≤ ρ' ∧ ρ' ≤ b := by
  constructor
  · refine le_of_mul_le_mul_left ?_ hw
    linarith
  · refine le_of_mul_le_mul_left ?_ hw
    linarith

/-! ## Section 4. The ratio of the two coarse weights after a further kernel -/

/-- **The coarse weights after the composite.** Let `K`, `Q`, `Q₂` be continuous kernels,
    `Q, Q₂ ≥ 0`, and `ρ` the ratio after `Q`:
    `pushWeight Q (coarseBoltzmann4D G K s y') = coarseBoltzmann4D G Q s y * ρ`. If
    `a ≤ ρ ≤ b`, then after the composite of `Q` and `Q₂` the pushforward of the coarse weight
    of `K` at `y'` lies between `a` and `b` times the coarse weight of the composite at `y`. -/
theorem bounds_of_the_coarse_weights_of_compKer {s : G → ℝ} (hs : Continuous s) (y y' : ℝ)
    {K : (Link4D Nk → G) → (Link4D Nf → G) → ℝ} (hK : Continuous (Function.uncurry K))
    {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ0 : ∀ U V, 0 ≤ Q U V)
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ₂ : Continuous (Function.uncurry Q₂))
    (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V') {ρ : (Link4D Nm → G) → ℝ}
    (hρ : ∀ V, pushWeight Q (coarseBoltzmann4D G K s y') V =
      coarseBoltzmann4D G Q s y V * ρ V)
    {a b : ℝ} (ha : ∀ V, a ≤ ρ V) (hb : ∀ V, ρ V ≤ b) (V' : Link4D Nc → G) :
    a * coarseBoltzmann4D G (compKer Q Q₂) s y V' ≤
        pushWeight (compKer Q Q₂) (coarseBoltzmann4D G K s y') V' ∧
      pushWeight (compKer Q Q₂) (coarseBoltzmann4D G K s y') V' ≤
        b * coarseBoltzmann4D G (compKer Q Q₂) s y V' := by
  have hCK : Continuous (coarseBoltzmann4D G K s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hK hs y'
  have hCQ : Continuous (coarseBoltzmann4D G Q s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQ hs y
  rw [coarseBoltzmann4D_compKer hQ hQ₂ hs y V', pushWeight_compKer hQ hQ₂ hCK V']
  exact bounds_of_pushWeight_of_ratio hQ₂ hQ₂0 hCQ (continuous_pushWeight hQ hCK)
    (coarseBoltzmann4D_nonneg hQ0 s y) hρ ha hb V'

/-- **The ratio after a further kernel lies between the same bounds.** With the kernels and
    the ratio `ρ` of `bounds_of_the_coarse_weights_of_compKer`, `a ≤ ρ ≤ b`: at a configuration
    `V'` where the coarse weight of the composite at `y` is positive, every `ρ'` with
    `pushWeight (compKer Q Q₂) (coarseBoltzmann4D G K s y') V' =
      coarseBoltzmann4D G (compKer Q Q₂) s y V' * ρ'` has `a ≤ ρ' ≤ b`. -/
theorem ratio_bounds_of_compKer {s : G → ℝ} (hs : Continuous s) (y y' : ℝ)
    {K : (Link4D Nk → G) → (Link4D Nf → G) → ℝ} (hK : Continuous (Function.uncurry K))
    {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ0 : ∀ U V, 0 ≤ Q U V)
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ₂ : Continuous (Function.uncurry Q₂))
    (hQ₂0 : ∀ V V', 0 ≤ Q₂ V V') {ρ : (Link4D Nm → G) → ℝ}
    (hρ : ∀ V, pushWeight Q (coarseBoltzmann4D G K s y') V =
      coarseBoltzmann4D G Q s y V * ρ V)
    {a b : ℝ} (ha : ∀ V, a ≤ ρ V) (hb : ∀ V, ρ V ≤ b) {V' : Link4D Nc → G} {ρ' : ℝ}
    (hpos : 0 < coarseBoltzmann4D G (compKer Q Q₂) s y V')
    (hρ' : pushWeight (compKer Q Q₂) (coarseBoltzmann4D G K s y') V' =
      coarseBoltzmann4D G (compKer Q Q₂) s y V' * ρ') :
    a ≤ ρ' ∧ ρ' ≤ b := by
  obtain ⟨h1, h2⟩ :=
    bounds_of_the_coarse_weights_of_compKer hs y y' hK hQ hQ0 hQ₂ hQ₂0 hρ ha hb V'
  exact ratio_bounds_of_eq hpos h1 h2 hρ'

end

end Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
