/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
import Aperanton.NestedBallConditionalTowerLaw4D

/-!
# Normalizing the sparse restriction inside Wilson balls

Use the same measurable event in the numerator and denominator of each
conditional mean and of the centering constant. The change of each ratio
costs at most twice its discarded probability, even for a null fiber.
Integrating those probabilities uses a measurable version of the tower law.
-/
namespace Aperanton.NormalizedSparseWilsonAnnulus4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

private lemma weighted_int {X : Type} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} (hw : Integrable w μ) (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x ↦ w x * f x) μ := by
  refine (hw.norm.mul_const B).mono'
    (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NeZero M] in
private lemma patch_cont (r : ℕ) (z : Site4D (cube4 M)) :
    Continuous (fun p : Ω × (Subtype (ballLinkPred M r z) → G) ↦
      patchBallLinks M r z p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

theorem measurable_ball (hs : Continuous s) (β : ℝ) (r : ℕ) (z : Site4D (cube4 M))
    {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (ballCondExpect G s β M r z f) := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by unfold ballLinkHaar; infer_instance
  have hp := (patch_cont (G := G) r z).measurable
  have hw := (continuous_wilsonBoltzmann4D G hs β).measurable.comp hp
  have hd := (continuous_ballCondExpect G hs β M r z
    (Φ := fun _ ↦ (1:ℝ)) continuous_const).1.measurable
  exact ((hw.mul (hf.comp hp)).stronglyMeasurable.integral_prod_right'
    (ν := ballLinkHaar G M r z)).measurable.div hd

theorem ball_bound (hs : Continuous s) (β : ℝ) (r : ℕ) (z : Site4D (cube4 M))
    {f : Ω → ℝ} {B : ℝ} (hb : ∀ U, |f U| ≤ B) (U : Ω) :
    |ballCondExpect G s β M r z f U| ≤ B := by
  have : IsProbabilityMeasure (ballLinkHaar G M r z) := by unfold ballLinkHaar; infer_instance
  let P := fun u ↦ patchBallLinks M r z u U
  have hp : Continuous P := (patch_cont r z).comp (continuous_const.prodMk continuous_id)
  have hi := ((continuous_wilsonBoltzmann4D G hs β).comp hp).integrable_of_hasCompactSupport
    (μ := ballLinkHaar G M r z) (HasCompactSupport.of_compactSpace _)
  have hz := ballCondPartition_pos G hs β M r z U
  unfold ballCondExpect
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm B]
  unfold ballCondPartition
  rw [← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const B) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos _ _ _)]
  exact mul_le_mul_of_nonneg_left (hb _) (wilsonBoltzmann4D_pos _ _ _).le

/-- Bounded measurable insertions, including hard restrictions on interior links. -/
theorem measurable_ball_tower (hs : Continuous s) (β : ℝ) (r : ℕ) (z : Site4D (cube4 M))
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    ymExpect4D G s β (cube4 M) (ballCondExpect G s β M r z f) =
      ymExpect4D G s β (cube4 M) f := by
  let P := ballLinkPred M r z
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ := ballLinkHaar G M r z
  let ν : Measure ({l : Link4D (cube4 M) // ¬ P l} → G) := Measure.pi (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ := by unfold μ ballLinkHaar; infer_instance
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have mp : MeasurePreserving e.symm (μ.prod ν) (linkHaar4D G (cube4 M)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  have hw := integrable_continuous_linkHaar4D G
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β)
  have h₁ := mp.integrable_comp_of_integrable (weighted_int hw (measurable_ball hs β r z hf)
    (ball_bound hs β r z hb))
  have h₂ := mp.integrable_comp_of_integrable (weighted_int hw hf hb)
  simp only [Function.comp_def] at h₁ h₂
  unfold ymExpect4D
  congr 1
  rw [← mp.map_eq, e.symm.measurableEmbedding.integral_map,
    e.symm.measurableEmbedding.integral_map, integral_prod_symm _ h₁, integral_prod_symm _ h₂]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  let W := e.symm (fun _ ↦ 1, v)
  have he (u : Subtype P → G) : e.symm (u, v) = patchBallLinks M r z u W := by
    funext l
    by_cases hl : P l <;>
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchBallLinks, W, P, hl]
  have hc (u : Subtype P → G) : ballCondExpect G s β M r z f (e.symm (u, v)) =
      ballCondExpect G s β M r z f W :=
    ballCondExpect_congr_exterior G s β z f fun l hl ↦ by rw [he]; simp [patchBallLinks, hl]
  dsimp only
  simp_rw [hc, he]
  rw [integral_mul_const]
  exact mul_div_cancel₀ _ (ballCondPartition_pos G hs β M r z W).ne'

section Restrict

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Restricted expectation with zero on fibers of zero retained mass. -/
def restrictMean (T : (Y → ℝ) → ℝ) (S : Set Y) (f : Y → ℝ) :=
  T (S.indicator f) / T (S.indicator (fun _ ↦ 1))

private lemma split_average {μ : Measure X} {w : X → ℝ}
    (hw : Integrable w μ) (hp : ∀ x, 0 < w x) (hz : 0 < ∫ x, w x ∂μ)
    {P : X → Y} (hP : Measurable P) {S : Set Y} (hS : MeasurableSet S)
    {f : Y → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    let T := fun g : Y → ℝ ↦ (∫ x, w x * g (P x) ∂μ) / (∫ x, w x ∂μ)
    |restrictMean T S f| ≤ 1 ∧
      |T f - restrictMean T S f| ≤ 2 * T (Sᶜ.indicator fun _ ↦ 1) := by
  intro T
  let mass := fun A : Set Y ↦ T (A.indicator fun _ ↦ 1)
  have split (g : Y → ℝ) (hg : Measurable g) (hg' : ∀ y, |g y| ≤ 1) :
      T g = T (S.indicator g) + T (Sᶜ.indicator g) := by
    have hi := weighted_int hw (hg.comp hP) (fun x ↦ hg' (P x))
    have hA (A : Set Y) (ha : MeasurableSet A) :
        Integrable (fun x ↦ w x * A.indicator g (P x)) μ := by
      convert hi.indicator (ha.preimage hP) using 1
      funext x
      by_cases hx : P x ∈ A <;> simp [hx]
    unfold T
    rw [← add_div, ← integral_add (hA _ hS) (hA _ hS.compl)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : P x ∈ S <;> simp [hx]
  have bd (A : Set Y) (ha : MeasurableSet A) : |T (A.indicator f)| ≤ mass A := by
    have hi : Integrable (fun x ↦ w x * A.indicator (fun _ ↦ (1:ℝ)) (P x)) μ := by
      convert hw.indicator (ha.preimage hP) using 1
      funext x
      by_cases hx : P x ∈ A <;> simp [hx]
    unfold mass T
    rw [abs_div, abs_of_pos hz, ← Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hi
      (Eventually.of_forall fun x ↦ ?_)) hz.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp x)]
    apply mul_le_mul_of_nonneg_left _ (hp x).le
    by_cases hx : P x ∈ A
    · simpa only [Set.indicator_of_mem hx] using hb (P x)
    · simp [hx]
  have h1 := split (fun _ ↦ 1) measurable_const (by simp)
  have hsum : mass S + mass Sᶜ = 1 := by
    unfold mass
    rw [← h1]
    simp only [T, mul_one, div_self hz.ne']
  have hn := (abs_nonneg _).trans (bd S hS)
  have hn' := (abs_nonneg _).trans (bd Sᶜ hS.compl)
  let y := restrictMean T S f
  have hy : |y| ≤ 1 := by
    change |T (S.indicator f) / mass S| ≤ 1
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
    exact bd S hS
  have idy : mass S * y = T (S.indicator f) := by
    change mass S * (T (S.indicator f) / mass S) = _
    rcases hn.eq_or_lt with h|h
    · have ho := abs_nonpos_iff.mp ((bd S hS).trans h.ge)
      simp [ho]
    exact mul_div_cancel₀ _ h.ne'
  refine ⟨hy, ?_⟩
  change |T f - y| ≤ 2 * mass Sᶜ
  rw [split f hf hb, ← idy, show mass S * y + T (Sᶜ.indicator f) - y =
    T (Sᶜ.indicator f) - mass Sᶜ * y by linear_combination y * hsum]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hn', two_mul]
  exact add_le_add (bd _ hS.compl) (mul_le_of_le_one_right hn' hy)

end Restrict

theorem restricted_ball_estimate (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    let T := fun g ↦ ballCondExpect G s β M r 0 g U
    |restrictMean T S f| ≤ 1 ∧
      |T f - restrictMean T S f| ≤ 2 * T (Sᶜ.indicator fun _ ↦ 1) := by
  have : IsProbabilityMeasure (ballLinkHaar G M r 0) := by unfold ballLinkHaar; infer_instance
  let P := fun u ↦ patchBallLinks M r 0 u U
  have hp : Continuous P := (patch_cont r 0).comp (continuous_const.prodMk continuous_id)
  have hi := ((continuous_wilsonBoltzmann4D G hs β).comp hp).integrable_of_hasCompactSupport
    (μ := ballLinkHaar G M r 0) (HasCompactSupport.of_compactSpace _)
  exact split_average hi (fun _ ↦ wilsonBoltzmann4D_pos _ _ _)
    (ballCondPartition_pos G hs β M r 0 U) hp.measurable hS hf hb

theorem restricted_mean_estimate (hs : Continuous s) (β : ℝ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) :
    let T := ymExpect4D G s β (cube4 M)
    |restrictMean T S f| ≤ 1 ∧
      |T f - restrictMean T S f| ≤ 2 * T (Sᶜ.indicator fun _ ↦ 1) :=
  split_average (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β))
    (fun _ ↦ wilsonBoltzmann4D_pos _ _ _) (wilsonPartition4D_pos G hs β (cube4 M))
    measurable_id hS hf hb

private lemma exp_delta {a x y : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ 2) :
    Real.exp (a * |x|) - Real.exp (a * |y|) ≤ a * Real.exp (2 * a) * |x-y| := by
  have h := Real.add_one_le_exp (a * |y| - a * |x|)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  have he := Real.exp_le_exp.mpr (show a * |x| ≤ 2 * a by nlinarith)
  have hu := (le_abs_self _).trans (abs_abs_sub_abs_le x y)
  calc
    _ ≤ a * Real.exp (a * |x|) * (|x| - |y|) := by linarith only [h]
    _ ≤ a * Real.exp (a * |x|) * |x-y| := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) (abs_nonneg _)

/-- Each of the R interior partition functions and the centering partition
function are restricted to S before taking the ratios. -/
def retained (s : G → ℝ) (β : ℝ) (R : ℕ) (S : Set Ω) (f : Ω → ℝ) (U : Ω) : ℝ :=
  1 / (R : ℝ) * ∑ j : Fin R,
    (restrictMean (fun g ↦ ballCondExpect G s β M (R + j.val) 0 g U) S f -
      restrictMean (ymExpect4D G s β (cube4 M)) S f)

theorem measurable_retained (hs : Continuous s) (β : ℝ) (R : ℕ)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (retained s β R S f) := by
  unfold retained restrictMean
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  exact ((measurable_ball hs β _ _ (hf.indicator hS)).div
    (measurable_ball hs β _ _ (measurable_const.indicator hS))).sub measurable_const

private lemma average_bound {R : ℕ} (hR : 1 ≤ R) (g : Fin R → ℝ)
    (hg : ∀ i, |g i| ≤ 2) : |1 / (R:ℝ) * ∑ i, g i| ≤ 2 := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1 / R by positivity)]
  have h := (Finset.abs_sum_le_sum_abs g Finset.univ).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hg i)
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1 / R)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hr.ne', one_mul]

theorem retained_bound (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    |retained s β R S f U| ≤ 2 := by
  unfold retained
  refine average_bound hR _ fun i ↦ (abs_sub _ _).trans ?_
  rw [show (2:ℝ) = 1 + 1 by norm_num]
  exact add_le_add (restricted_ball_estimate hs β _ hS hf hb U).1
    (restricted_mean_estimate hs β hS hf hb).1

/-- Pointwise exponential comparison. No inverse retained probability enters
the upper bound. The two terms are the conditional and global discarded masses. -/
theorem annulus_change (hs : Continuous s) (β : ℝ) {R : ℕ} (hR : 1 ≤ R)
    {S : Set Ω} (hS : MeasurableSet S) {ψ : Site4D (cube4 M) → Ω → ℝ}
    (hf : Continuous (ψ 0)) (hb : ∀ U, |ψ 0 U| ≤ 1) {a : ℝ} (ha : 0 ≤ a) (U : Ω) :
    let bad := Sᶜ.indicator (fun _ ↦ (1:ℝ))
    let p := ymExpect4D G s β (cube4 M) bad
    let X := annulusCondCentred G s β M R ψ 0 U
    let Y := retained s β R S (ψ 0) U
    |Real.exp (a * |X|) - Real.exp (a * |Y|)| ≤
      a * Real.exp (2 * a) * (1 / (R:ℝ) * ∑ j : Fin R,
        (2 * ballCondExpect G s β M (R + j.val) 0 bad U + 2 * p)) := by
  intro bad p X Y
  have hX : |X| ≤ 2 := by
    unfold X annulusCondCentred
    refine average_bound hR _ fun i ↦ (abs_sub _ _).trans ?_
    rw [show (2:ℝ) = 1 + 1 by norm_num]
    exact add_le_add (ball_bound hs β _ _ hb U)
      (WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β _ hf hb)
  have hY := retained_bound hs β hR hS hf.measurable hb U
  have hΔ : |Real.exp (a * |X|) - Real.exp (a * |Y|)| ≤
      a * Real.exp (2 * a) * |X - Y| := by
    apply abs_sub_le_iff.mpr
    exact ⟨exp_delta ha hX, (exp_delta (y := X) ha hY).trans_eq (by rw [abs_sub_comm Y X])⟩
  refine hΔ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold X Y annulusCondCentred retained fieldMean
  have hr : (0:ℝ) ≤ 1 / R := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)) hr
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add
    (restricted_ball_estimate hs β _ hS hf.measurable hb U).2
    (restricted_mean_estimate hs β hS hf.measurable hb).2)

end
end Aperanton.NormalizedSparseWilsonAnnulus4D
