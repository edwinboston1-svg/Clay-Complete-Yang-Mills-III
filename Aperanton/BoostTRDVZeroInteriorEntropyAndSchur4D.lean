/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# Zero-Interior-Entropy Conditional KL Lift (`TRDV1`–`TRDV3`), Universal-Covering Fourier-Free
Schur Lower Bound, and `ln 7776` Threshold Foil (`BoostTRDVZeroInteriorEntropyAndSchur4D`)

A module (`0 sorry`, `0 axiom`, `0` direct `Mathlib.*` imports, `LINTSET=1`
clean) machine-checking both Wall-I and Wall-II analytical findings:

1. **`TRDV1` (`ymKL4D`, `predPatchLinks`, `predCondPartition`, `predCondExpect`, `ymKL4D_nonneg`,
   `ymKL4D_eq_marginal_of_extInvariant`):**
   Proves non-negativity `0 ≤ ymKL4D` on bare 4D Wilson `ymExpect4D` (`linkHaar4D G (cube4 M)`) and
   proves via `MeasurableEquiv.piEquivPiSubtypeProd` Fubini that for ANY decidable interior link
   predicate `P` (covering both `ballLinkPred` and `domIntLinkPred`) and ANY `P`-exterior-invariant
   density `q` (`dQ̂ = P_β(du_in | W_ext) dQ(W_ext)`), `ymKL4D G s β M q` equals the pure exterior
   marginal KL integral (**zero interior rough-island entropy penalty**) while
   `ymExpect4D (q * Φ) = ymExpect4D (q * predCondExpect Φ)`.
2. **`TRDV2` & `TRDV3` (`ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound`,
   `ymExpect4D_kl_variational_of_exp_le`, `ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf`):**
   Proves exact two-way Donsker–Varadhan variational equivalence on `ymExpect4D` (quantified ONLY
   over `P`-exterior-invariant densities when `G_0, Y` are `P`-exterior-invariant), unconditional
   high-entropy automatic bound (`c_low * R^4 ≤ ymKL4D q`), and joint sum-of-Weibulls MGF discharge
   `ymExpect4D (G_0.indicator (exp (∑ i, W i))) ≤ (Real.exp C₀) ^ k`.
3. **Wall-II Universal-Covering Schur Relaxation & `ln 7776` Threshold Foil
   (`universalCovering_localWindow_schur_lb`, `gd2_peierls_vacuous_at_ln7776_foil`):**
   Proves that a local-window unconstrained Schur bound `γ_schur * ‖w loc₀‖² ≤ Q_win w` lifts via
   covering pullback to `(γ_schur / m_cov) * ∑ b, ‖c b‖² ≤ Q_global c` for EVERY torus size `M₀`
   (including `M₀ = 1, 2` wrap-around where pullback is non-injective), and proves formally that
   at `β_std ≤ 9` and `ε_sf = 3 / 10`, `16 * exp(-(3 / 4) * β_std * ε_sf) > 1` (refuting the
   `ε_sf`-omitted `β_UV = ln 7776 = 8.96` small-field threshold claim).


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/brain_2026-11-25/839f3eba-0a2e/scratch/boost_investigator`,
file `BoostTRDVZeroInteriorEntropyAndSchur4D.lean`.
-/

set_option autoImplicit false

namespace Aperanton.BoostTRDVZeroInteriorEntropyAndSchur4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe

noncomputable section

/-! ## Section 1: Elementary Entropy & Fenchel–Young Helpers -/

private lemma mul_log_sub_add_one_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have h1 : 1 - Real.log x ≤ Real.exp (-Real.log x) := by
      linarith [Real.add_one_le_exp (-Real.log x)]
    rw [Real.exp_neg, Real.exp_log hpos] at h1
    have hm := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hm
    linarith

private lemma abs_mul_log_le_one_add_sq {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    |x * Real.log x| ≤ 1 + B ^ 2 := by
  have hB_nn : 0 ≤ B := hx.trans hB
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp only [zero_mul, abs_zero]; positivity
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hpos.le hx1
      have hprod_np : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_np
      have hge : x - 1 ≤ x * Real.log x := by linarith [mul_log_sub_add_one_nonneg hpos.le]
      rw [abs_of_nonpos hprod_np]
      nlinarith [sq_nonneg B]
    · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      have hlog_le : Real.log x ≤ x := by
        have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        exact (Real.log_le_iff_le_exp hpos).mpr h1
      have hprod_nn : 0 ≤ x * Real.log x := mul_nonneg hpos.le hlog_nn
      rw [abs_of_nonneg hprod_nn]
      have hsq : x * Real.log x ≤ B * B :=
        mul_le_mul hB (hlog_le.trans hB) hlog_nn hB_nn
      nlinarith

private lemma fenchel_young_mul_le {a b : ℝ} (hb : 0 ≤ b) :
    a * b ≤ b * Real.log b - b + Real.exp a := by
  rcases eq_or_lt_of_le hb with rfl | hpos
  · simp [(Real.exp_pos a).le]
  · have h1 : 1 + (a - Real.log b) ≤ Real.exp (a - Real.log b) := by
      linarith [Real.add_one_le_exp (a - Real.log b)]
    rw [Real.exp_sub, Real.exp_log hpos] at h1
    have hm := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hm
    linarith

private lemma ym_integrable_of_meas_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {F : (Link4D (cube4 M) → G) → ℝ} (hF_m : Measurable F)
    {B : ℝ} (hF_b : ∀ U, |F U| ≤ B) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G (cube4 M)) := by
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set W_max : ℝ := wilsonBoltzmann4D s β U₀
  have hW_pos : 0 < W_max := wilsonBoltzmann4D_pos s β U₀
  refine (integrable_const (W_max * max 0 B)).mono'
    (hB_cont.measurable.mul hF_m).aestronglyMeasurable (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
  exact mul_le_mul (hU₀ (Set.mem_univ U)) ((hF_b U).trans (le_max_right 0 B))
    (abs_nonneg _) hW_pos.le

private lemma ymExpect4D_add_meas
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ}
    (h1_m : Measurable F₁) (h2_m : Measurable F₂)
    {B₁ B₂ : ℝ} (h1_b : ∀ U, |F₁ U| ≤ B₁) (h2_b : ∀ U, |F₂ U| ≤ B₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ F₁ U + F₂ U) =
      ymExpect4D G s β (cube4 M) F₁ + ymExpect4D G s β (cube4 M) F₂ := by
  have hi1 := ym_integrable_of_meas_bdd G hs β M h1_m h1_b
  have hi2 := ym_integrable_of_meas_bdd G hs β M h2_m h2_b
  unfold ymExpect4D
  have hpt : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * (F₁ U + F₂ U)) =
      fun U ↦ wilsonBoltzmann4D s β U * F₁ U + wilsonBoltzmann4D s β U * F₂ U := by
    funext U; ring
  rw [hpt, integral_add hi1 hi2, add_div]

private lemma ymExpect4D_sub_meas
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ}
    (h1_m : Measurable F₁) (h2_m : Measurable F₂)
    {B₁ B₂ : ℝ} (h1_b : ∀ U, |F₁ U| ≤ B₁) (h2_b : ∀ U, |F₂ U| ≤ B₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ F₁ U - F₂ U) =
      ymExpect4D G s β (cube4 M) F₁ - ymExpect4D G s β (cube4 M) F₂ := by
  have hi1 := ym_integrable_of_meas_bdd G hs β M h1_m h1_b
  have hi2 := ym_integrable_of_meas_bdd G hs β M h2_m h2_b
  unfold ymExpect4D
  have hpt : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * (F₁ U - F₂ U)) =
      fun U ↦ wilsonBoltzmann4D s β U * F₁ U - wilsonBoltzmann4D s β U * F₂ U := by
    funext U; ring
  rw [hpt, integral_sub hi1 hi2, sub_div]

private lemma ymExpect4D_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (c : ℝ) (F : (Link4D (cube4 M) → G) → ℝ) :
    ymExpect4D G s β (cube4 M) (fun U ↦ c * F U) = c * ymExpect4D G s β (cube4 M) F := by
  unfold ymExpect4D
  have hpt : (fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * (c * F U)) =
      fun U ↦ c * (wilsonBoltzmann4D s β U * F U) := by
    funext U; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private lemma m_add {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x + g x) := hf.add hg

private lemma m_sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x - g x) := hf.sub hg

private lemma m_mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) := hf.mul hg

private lemma m_cmul {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ c * f x) := measurable_const.mul hf

/-! ## Section 2 (`TRDV1`): Conditional KL Lift & Zero Interior Rough-Island Entropy -/

/-- Relative entropy `D_KL(q dP_β ‖ dP_β) = E_{β, M}[q * log q]` on bare 4D Wilson. -/
def ymKL4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (q : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U))

/-- General link-patching map replacing links in decidable `P` by `u_in` and keeping `W` outside. -/
def predPatchLinks {G : Type*} (M : ℕ) (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (u_in : Subtype P → G) (W : Link4D (cube4 M) → G) (e : Link4D (cube4 M)) : G :=
  if h : P e then u_in ⟨e, h⟩ else W e

/-- Product Haar probability measure on interior links `Subtype P → G`. -/
def predLinkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (P : Link4D (cube4 M) → Prop) [DecidablePred P] :
    Measure (Subtype P → G) :=
  Measure.pi fun _ ↦ probHaar G

/-- Conditional partition integral over `P`-interior links holding exterior links fixed. -/
def predCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype P → G,
    wilsonBoltzmann4D s β (predPatchLinks M P u_in W) ∂(predLinkHaar G M P)

/-- Conditional Wilson expectation over `P`-interior links holding exterior links fixed. -/
def predCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype P → G,
      wilsonBoltzmann4D s β (predPatchLinks M P u_in W) *
        Φ (predPatchLinks M P u_in W) ∂(predLinkHaar G M P)) /
    predCondPartition G s β M P W

/-- **`TRDV1a` (`ymKL4D_nonneg`):**
    Gibbs non-negativity `0 ≤ ymKL4D G s β M q` for every measurable bounded probability density
    `q ≥ 0` with `ymExpect4D G s β (cube4 M) q = 1`. -/
theorem ymKL4D_nonneg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_m : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {B_q : ℝ} (hq_b : ∀ U, q U ≤ B_q)
    (hq_norm : ymExpect4D G s β (cube4 M) q = 1) :
    0 ≤ ymKL4D G s β M q := by
  have hq_abs : ∀ U, |q U| ≤ max 0 B_q := fun U ↦ by
    rw [abs_of_nonneg (hq_nn U)]
    exact (hq_b U).trans (le_max_right 0 B_q)
  have hqlog_m : Measurable (fun U ↦ q U * Real.log (q U)) :=
    m_mul hq_m (Real.measurable_log.comp hq_m)
  have hqlog_b : ∀ U, |q U * Real.log (q U)| ≤ 1 + B_q ^ 2 :=
    fun U ↦ abs_mul_log_le_one_add_sq (hq_nn U) (hq_b U)
  have hnn_exp : 0 ≤ ymExpect4D G s β (cube4 M)
      (fun U ↦ (q U * Real.log (q U) - q U) + 1) := by
    unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) (wilsonPartition4D_pos G hs β (cube4 M)).le
    have hpt : 0 ≤ (q U * Real.log (q U) - q U) + 1 := by
      linarith [mul_log_sub_add_one_nonneg (hq_nn U)]
    exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le hpt
  rw [ymExpect4D_add_meas G hs β M (m_sub hqlog_m hq_m) measurable_const
        (B₁ := (1 + B_q ^ 2) + max 0 B_q) (B₂ := 1)
        (fun U ↦ (abs_sub _ _).trans (add_le_add (hqlog_b U) (hq_abs U)))
        (fun _ ↦ by norm_num),
      ymExpect4D_sub_meas G hs β M hqlog_m hq_m hqlog_b hq_abs,
      hq_norm, ymExpect4D_one G hs β (cube4 M)] at hnn_exp
  unfold ymKL4D
  linarith

/-- **`TRDV1b` (`ymKL4D_eq_marginal_of_extInvariant` — Zero Interior Rough-Island Entropy Lift):**
    For ANY decidable interior link set `P` (with arbitrary rough non-convex interior islands) and
    ANY measurable bounded `q` invariant under `predPatchLinks M P`:
    1. `ymKL4D G s β M q` equals the pure exterior marginal KL integral against `predCondPartition`
       (zero interior entropy cost!);
    2. `ymExpect4D (q * Φ) = ymExpect4D (q * predCondExpect Φ)` for every continuous `Φ`. -/
theorem ymKL4D_eq_marginal_of_extInvariant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_m : Measurable q)
    {B_q : ℝ} (hq_nn : ∀ U, 0 ≤ q U) (hq_b : ∀ U, q U ≤ B_q)
    (hq_ext : ∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
      q (predPatchLinks M P u_in W) = q W)
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ) :
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
    let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) := Measure.pi fun _ ↦ probHaar G
    let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
      fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
    ymKL4D G s β M q =
      (∫ w_out, (q (liftOut w_out) * Real.log (q (liftOut w_out))) *
        predCondPartition G s β M P (liftOut w_out) ∂μ_out) /
        wilsonPartition4D G s β (cube4 M) ∧
    ymExpect4D G s β (cube4 M) (fun U ↦ q U * Φ U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * predCondExpect G s β M P Φ U) := by
  intro me μ_out liftOut
  let μ_in := predLinkHaar G M P
  have : IsProbabilityMeasure (predLinkHaar G M P) := by unfold predLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_in := by unfold μ_in; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in predLinkHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = predPatchLinks M P u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        predPatchLinks, liftOut, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hpatch_cont : Continuous
      (fun p : (Link4D (cube4 M) → G) × (Subtype P → G) ↦ predPatchLinks M P p.2 p.1) := by
    refine continuous_pi fun e ↦ ?_
    unfold predPatchLinks
    by_cases he : P e
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_snd
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply e).comp continuous_fst
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hZ_pos : ∀ W : Link4D (cube4 M) → G, 0 < predCondPartition G s β M P W := fun W ↦ by
    let f : (Subtype P → G) → ℝ := fun u_in ↦ wilsonBoltzmann4D s β (predPatchLinks M P u_in W)
    have hf_c : Continuous f :=
      hB_cont.comp (hpatch_cont.comp (continuous_const.prodMk continuous_id))
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
    have hm : (∫ _u : Subtype P → G, f u₀ ∂(predLinkHaar G M P)) ≤
        predCondPartition G s β M P W :=
      integral_mono (integrable_const (f u₀))
        (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u ↦ hu₀ (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  have hpart_cont : Continuous (predCondPartition G s β M P) := by
    have hp := continuous_parametric_integral_of_continuous (μ := μ_in)
      (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype P → G) ↦
        wilsonBoltzmann4D s β (predPatchLinks M P u_in W))
      (hB_cont.comp hpatch_cont) isCompact_univ
    simp only [Measure.restrict_univ] at hp
    unfold predCondPartition
    exact hp
  have hcond_cont : Continuous (predCondExpect G s β M P Φ) := by
    have hn := continuous_parametric_integral_of_continuous (μ := μ_in)
      (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype P → G) ↦
        wilsonBoltzmann4D s β (predPatchLinks M P u_in W) * Φ (predPatchLinks M P u_in W))
      ((hB_cont.comp hpatch_cont).mul (hΦ_cont.comp hpatch_cont)) isCompact_univ
    simp only [Measure.restrict_univ] at hn
    exact hn.div hpart_cont fun W ↦ (hZ_pos W).ne'
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  set W_max : ℝ := wilsonBoltzmann4D s β U₀
  have hW_pos : 0 < W_max := wilsonBoltzmann4D_pos s β U₀
  constructor
  · -- Part 1: Marginal KL equality (zero interior entropy!)
    unfold ymKL4D ymExpect4D
    congr 1
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
    let g_kl : (Link4D (cube4 M) → G) → ℝ := fun U ↦ q U * Real.log (q U)
    have hg_m : Measurable g_kl := hq_m.mul (Real.measurable_log.comp hq_m)
    have hg_b : ∀ U, |g_kl U| ≤ 1 + B_q ^ 2 :=
      fun U ↦ abs_mul_log_le_one_add_sq (hq_nn U) (hq_b U)
    have hint_kl : Integrable
        (fun p ↦ wilsonBoltzmann4D s β (me.symm p) * g_kl (me.symm p)) (μ_in.prod μ_out) := by
      refine (integrable_const (W_max * (1 + B_q ^ 2))).mono'
        ((hB_cont.comp hsymm_cont).measurable.mul
          (hg_m.comp hsymm_cont.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β (me.symm p))]
      exact mul_le_mul (hU₀ (Set.mem_univ _)) (hg_b _) (abs_nonneg _) hW_pos.le
    rw [MeasureTheory.integral_prod_symm _ hint_kl]
    refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
    dsimp only
    have hpt : ∀ u_in : Subtype P → G,
        wilsonBoltzmann4D s β (me.symm (u_in, w_out)) * g_kl (me.symm (u_in, w_out)) =
          g_kl (liftOut w_out) *
            wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hme_patch u_in w_out]
      dsimp only [g_kl]
      rw [hq_ext u_in (liftOut w_out)]
      ring
    simp_rw [hpt, integral_const_mul]
    rfl
  · -- Part 2: Conditional expectation identity under q
    unfold ymExpect4D
    congr 1
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      me.symm.measurableEmbedding.integral_map]
    obtain ⟨U₁, _, hU₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hΦ_cont.norm.continuousOn
    obtain ⟨U₂, _, hU₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      hcond_cont.norm.continuousOn
    set M_Φ : ℝ := max 1 (max ‖Φ U₁‖ ‖predCondExpect G s β M P Φ U₂‖)
    have hMΦ_pos : 0 < M_Φ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hq_abs : ∀ U, |q U| ≤ max 0 B_q := fun U ↦ by
      rw [abs_of_nonneg (hq_nn U)]; exact (hq_b U).trans (le_max_right 0 B_q)
    have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (q (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) := by
      refine (integrable_const (W_max * (max 0 B_q * M_Φ))).mono'
        ((hB_cont.comp hsymm_cont).measurable.mul
          ((hq_m.comp hsymm_cont.measurable).mul
            (hΦ_cont.comp hsymm_cont).measurable)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β _)]
      have hΦ_le : |Φ (me.symm p)| ≤ M_Φ := by
        rw [← Real.norm_eq_abs]
        exact (hU₁ (Set.mem_univ _)).trans ((le_max_left _ _).trans (le_max_right 1 _))
      exact mul_le_mul (hU₀ (Set.mem_univ _))
        (mul_le_mul (hq_abs _) hΦ_le (abs_nonneg _) (le_max_left 0 B_q))
        (by positivity) hW_pos.le
    have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (q (me.symm p) * predCondExpect G s β M P Φ (me.symm p))) (μ_in.prod μ_out) := by
      refine (integrable_const (W_max * (max 0 B_q * M_Φ))).mono'
        ((hB_cont.comp hsymm_cont).measurable.mul
          ((hq_m.comp hsymm_cont.measurable).mul
            (hcond_cont.comp hsymm_cont).measurable)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β _)]
      have hc_le : |predCondExpect G s β M P Φ (me.symm p)| ≤ M_Φ := by
        rw [← Real.norm_eq_abs]
        exact (hU₂ (Set.mem_univ _)).trans ((le_max_right _ _).trans (le_max_right 1 _))
      exact mul_le_mul (hU₀ (Set.mem_univ _))
        (mul_le_mul (hq_abs _) hc_le (abs_nonneg _) (le_max_left 0 B_q))
        (by positivity) hW_pos.le
    rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
    refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
    dsimp only
    have hC_indep : ∀ u_in : Subtype P → G,
        predCondExpect G s β M P Φ (me.symm (u_in, w_out)) =
          predCondExpect G s β M P Φ (liftOut w_out) := by
      intro u_in
      have hp_eq : ∀ v_in : Subtype P → G,
          predPatchLinks M P v_in (me.symm (u_in, w_out)) =
            predPatchLinks M P v_in (liftOut w_out) := by
        intro v_in; funext e
        by_cases he : P e
        · simp only [predPatchLinks, he, ↓reduceDIte]
        · rw [hme_patch]; simp only [predPatchLinks, he, ↓reduceDIte]
      unfold predCondExpect predCondPartition
      simp_rw [hp_eq]
    have hlhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (q (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
        q (liftOut w_out) *
          ∫ u_in, wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) *
            Φ (predPatchLinks M P u_in (liftOut w_out)) ∂μ_in := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (q (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
          q (liftOut w_out) *
            (wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) *
              Φ (predPatchLinks M P u_in (liftOut w_out))) := fun u_in ↦ by
        rw [hme_patch u_in w_out, hq_ext u_in (liftOut w_out)]; ring
      simp_rw [hpt, integral_const_mul]
    have hrhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (q (me.symm (u_in, w_out)) *
            predCondExpect G s β M P Φ (me.symm (u_in, w_out))) ∂μ_in) =
        (q (liftOut w_out) * predCondExpect G s β M P Φ (liftOut w_out)) *
          predCondPartition G s β M P (liftOut w_out) := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (q (me.symm (u_in, w_out)) *
              predCondExpect G s β M P Φ (me.symm (u_in, w_out))) =
          (q (liftOut w_out) * predCondExpect G s β M P Φ (liftOut w_out)) *
            wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) := fun u_in ↦ by
        rw [hC_indep u_in, hme_patch u_in w_out, hq_ext u_in (liftOut w_out)]; ring
      simp_rw [hpt, integral_const_mul]; rfl
    rw [hlhs, hrhs]
    unfold predCondExpect
    rw [mul_assoc, div_mul_cancel₀ _ (hZ_pos (liftOut w_out)).ne']

/-! ## Section 3 (`TRDV2` & `TRDV3`): Two-Way Donsker–Varadhan & Joint-Weibull MGF -/

/-- **`TRDV2a` (`ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound`):**
    Exact Donsker–Varadhan variational MGF discharge on bare 4D Wilson `ymExpect4D`, quantified
    ONLY over `P`-exterior-invariant probability densities `q > 0` when `G_0` and `Y` are
    `P`-exterior-invariant! -/
theorem ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀_m : MeasurableSet G₀)
    (hG₀_ext : ∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
      predPatchLinks M P u_in W ∈ G₀ ↔ W ∈ G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_m : Measurable Y)
    {B_Y : ℝ} (hY_b : ∀ U, |Y U| ≤ B_Y)
    (hY_ext : ∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
      Y (predPatchLinks M P u_in W) = Y W)
    {lam C₀ : ℝ} (hlam : 0 < lam)
    (hkl_var : ∀ (q : (Link4D (cube4 M) → G) → ℝ) (B_q : ℝ),
      Measurable q → (∀ U, 0 < q U) → (∀ U, q U ≤ B_q) →
      (∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
        q (predPatchLinks M P u_in W) = q W) →
      ymExpect4D G s β (cube4 M) q = 1 →
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U) ≤
        C₀ + ymKL4D G s β M q) :
    ymExpect4D G s β (cube4 M) (fun U ↦ G₀.indicator (fun U' ↦ Real.exp (lam * |Y U'|)) U) ≤
      Real.exp C₀ ∧
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (lam * G₀.indicator (fun U' ↦ |Y U'|) U)) ≤
      Real.exp C₀ := by
  let F : (Link4D (cube4 M) → G) → ℝ := fun U ↦ G₀.indicator (fun U' ↦ |Y U'|) U
  have hF_m : Measurable F := hY_m.abs.indicator hG₀_m
  set M_Y : ℝ := max 0 B_Y
  have hMY_nn : 0 ≤ M_Y := le_max_left 0 B_Y
  have hF_nn : ∀ U, 0 ≤ F U := fun U ↦ by
    by_cases hU : U ∈ G₀ <;> simp [F, hU, abs_nonneg]
  have hF_le : ∀ U, F U ≤ M_Y := fun U ↦ by
    by_cases hU : U ∈ G₀
    · simp only [F, Set.indicator_of_mem hU]
      exact (hY_b U).trans (le_max_right 0 B_Y)
    · simp [F, Set.indicator_of_notMem hU, hMY_nn]
  have hF_ext : ∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
      F (predPatchLinks M P u_in W) = F W := fun u_in W ↦ by
    by_cases hW : W ∈ G₀
    · have hp : predPatchLinks M P u_in W ∈ G₀ := (hG₀_ext u_in W).mpr hW
      simp [F, hW, hp, hY_ext u_in W]
    · have hp : predPatchLinks M P u_in W ∉ G₀ := fun h ↦ hW ((hG₀_ext u_in W).mp h)
      simp [F, hW, hp]
  let E_fn : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Real.exp (lam * F U)
  have hE_m : Measurable E_fn := Real.continuous_exp.measurable.comp (measurable_const.mul hF_m)
  have hE_ge1 : ∀ U, 1 ≤ E_fn U := fun U ↦ Real.one_le_exp (mul_nonneg hlam.le (hF_nn U))
  have hE_le : ∀ U, E_fn U ≤ Real.exp (lam * M_Y) := fun U ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hF_le U) hlam.le)
  set Z_lam : ℝ := ymExpect4D G s β (cube4 M) E_fn
  have hZ_ge1 : 1 ≤ Z_lam := by
    rw [← ymExpect4D_one G hs β (cube4 M)]
    unfold Z_lam ymExpect4D
    refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β (cube4 M)).le
    refine integral_mono (ym_integrable_of_meas_bdd G hs β M measurable_const
      (B := 1) fun _ ↦ by norm_num)
      (ym_integrable_of_meas_bdd G hs β M hE_m (B := Real.exp (lam * M_Y)) fun U ↦ by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE_le U) fun U ↦ ?_
    exact mul_le_mul_of_nonneg_left (hE_ge1 U) (wilsonBoltzmann4D_pos s β U).le
  have hZ_pos : 0 < Z_lam := lt_of_lt_of_le zero_lt_one hZ_ge1
  let q_star : (Link4D (cube4 M) → G) → ℝ := fun U ↦ E_fn U / Z_lam
  have hq_m : Measurable q_star := hE_m.div_const Z_lam
  have hq_pos : ∀ U, 0 < q_star U := fun U ↦ div_pos (Real.exp_pos _) hZ_pos
  have hq_le : ∀ U, q_star U ≤ Real.exp (lam * M_Y) := fun U ↦
    (div_le_iff₀ hZ_pos).mpr
      ((hE_le U).trans (le_mul_of_one_le_right (Real.exp_pos _).le hZ_ge1))
  have hq_ext : ∀ (u_in : Subtype P → G) (W : Link4D (cube4 M) → G),
      q_star (predPatchLinks M P u_in W) = q_star W := fun u_in W ↦ by
    dsimp only [q_star, E_fn]
    rw [hF_ext u_in W]
  have hq_norm : ymExpect4D G s β (cube4 M) q_star = 1 := by
    have h1 : q_star = fun U ↦ Z_lam⁻¹ * E_fn U := by funext U; dsimp only [q_star]; ring
    rw [h1, ymExpect4D_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hkl_eq : ymKL4D G s β M q_star =
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q_star U * F U) - Real.log Z_lam := by
    unfold ymKL4D
    have hpt : (fun U ↦ q_star U * Real.log (q_star U)) =
        fun U ↦ lam * (q_star U * F U) - Real.log Z_lam * q_star U := by
      funext U
      dsimp only [q_star, E_fn]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    have hqf_b : ∀ U, |q_star U * F U| ≤ Real.exp (lam * M_Y) * M_Y := fun U ↦ by
      rw [abs_mul, abs_of_pos (hq_pos U), abs_of_nonneg (hF_nn U)]
      exact mul_le_mul (hq_le U) (hF_le U) (hF_nn U) (Real.exp_pos _).le
    have hq_abs : ∀ U, |q_star U| ≤ Real.exp (lam * M_Y) := fun U ↦ by
      rw [abs_of_pos (hq_pos U)]; exact hq_le U
    rw [hpt, ymExpect4D_sub_meas G hs β M (m_cmul lam (m_mul hq_m hF_m))
      (m_cmul (Real.log Z_lam) hq_m)
      (B₁ := |lam| * (Real.exp (lam * M_Y) * M_Y))
      (B₂ := |Real.log Z_lam| * Real.exp (lam * M_Y))
      (fun U ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hqf_b U) (abs_nonneg lam))
      (fun U ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_abs U) (abs_nonneg _)),
      ymExpect4D_const_mul, ymExpect4D_const_mul, hq_norm, mul_one]
  have hvar := hkl_var q_star (Real.exp (lam * M_Y)) hq_m hq_pos hq_le hq_ext hq_norm
  rw [hkl_eq] at hvar
  have hlog_le : Real.log Z_lam ≤ C₀ := by linarith
  have hZ_le : Z_lam ≤ Real.exp C₀ := by
    rw [← Real.exp_log hZ_pos]
    exact Real.exp_le_exp.mpr hlog_le
  refine ⟨?_, hZ_le⟩
  have hind_le : ymExpect4D G s β (cube4 M)
      (fun U ↦ G₀.indicator (fun U' ↦ Real.exp (lam * |Y U'|)) U) ≤ Z_lam := by
    unfold Z_lam ymExpect4D
    refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β (cube4 M)).le
    have hind_m : Measurable (fun U ↦ G₀.indicator (fun U' ↦ Real.exp (lam * |Y U'|)) U) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hY_m.abs)).indicator hG₀_m
    refine integral_mono
      (ym_integrable_of_meas_bdd G hs β M hind_m (B := Real.exp (lam * M_Y)) fun U ↦ by
        by_cases hU : U ∈ G₀
        · simp only [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ((hY_b U).trans (le_max_right 0 B_Y)) hlam.le)
        · simp [Set.indicator_of_notMem hU, (Real.exp_pos _).le])
      (ym_integrable_of_meas_bdd G hs β M hE_m (B := Real.exp (lam * M_Y)) fun U ↦ by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE_le U) fun U ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ G₀
    · simp [E_fn, F, hU]
    · simp [E_fn, F, hU]
  exact hind_le.trans hZ_le

/-- **`TRDV2b` (`ymExpect4D_kl_variational_of_exp_le` — Converse Donsker–Varadhan Direction):**
    Conversely, `ymExpect4D (exp (lam * G_0.indicator |Y|)) ≤ Real.exp C₀` implies the linear KL
    bound `lam * ymExpect4D (q * G_0.indicator |Y|) ≤ C₀ + ymKL4D G s β M q` for EVERY measurable
    bounded probability density `q ≥ 0` with `ymExpect4D q = 1`. -/
theorem ymExpect4D_kl_variational_of_exp_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀_m : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_m : Measurable Y)
    {B_Y : ℝ} (hY_b : ∀ U, |Y U| ≤ B_Y)
    {lam C₀ : ℝ} (hlam : 0 < lam)
    (hexp_le : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (lam * G₀.indicator (fun U' ↦ |Y U'|) U)) ≤ Real.exp C₀)
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_m : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {B_q : ℝ} (hq_b : ∀ U, q U ≤ B_q)
    (hq_norm : ymExpect4D G s β (cube4 M) q = 1) :
    lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U) ≤
      C₀ + ymKL4D G s β M q := by
  let F : (Link4D (cube4 M) → G) → ℝ := fun U ↦ G₀.indicator (fun U' ↦ |Y U'|) U
  have hF_m : Measurable F := hY_m.abs.indicator hG₀_m
  set M_Y : ℝ := max 0 B_Y
  have hF_le : ∀ U, |F U| ≤ M_Y := fun U ↦ by
    by_cases hU : U ∈ G₀
    · simp only [F, Set.indicator_of_mem hU, abs_abs]
      exact (hY_b U).trans (le_max_right 0 B_Y)
    · simp only [F, Set.indicator_of_notMem hU, abs_zero]
      exact le_max_left 0 B_Y
  have hpt : ∀ U, (lam * F U - C₀) * q U ≤
      (q U * Real.log (q U) - q U) + Real.exp (lam * F U - C₀) :=
    fun U ↦ by linarith [fenchel_young_mul_le (a := lam * F U - C₀) (hq_nn U)]
  have hq_abs : ∀ U, |q U| ≤ max 0 B_q := fun U ↦ by
    rw [abs_of_nonneg (hq_nn U)]; exact (hq_b U).trans (le_max_right 0 B_q)
  have hqlog_m : Measurable (fun U ↦ q U * Real.log (q U)) :=
    m_mul hq_m (Real.measurable_log.comp hq_m)
  have hqlog_b : ∀ U, |q U * Real.log (q U)| ≤ 1 + B_q ^ 2 :=
    fun U ↦ abs_mul_log_le_one_add_sq (hq_nn U) (hq_b U)
  have hexp_m : Measurable (fun U ↦ Real.exp (lam * F U - C₀)) :=
    Real.continuous_exp.measurable.comp (m_sub (m_cmul lam hF_m) measurable_const)
  have hexp_b : ∀ U, |Real.exp (lam * F U - C₀)| ≤ Real.exp (lam * M_Y - C₀) := fun U ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (sub_le_sub_right ?_ C₀)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hF_le U)) hlam.le
  have hlhs_m : Measurable (fun U ↦ (lam * F U - C₀) * q U) :=
    m_mul (m_sub (m_cmul lam hF_m) measurable_const) hq_m
  have hlhs_b : ∀ U, |(lam * F U - C₀) * q U| ≤ (lam * M_Y + |C₀|) * max 0 B_q := fun U ↦ by
    rw [abs_mul]
    refine mul_le_mul ?_ (hq_abs U) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hF_le U) hlam.le
  have hmono : ymExpect4D G s β (cube4 M) (fun U ↦ (lam * F U - C₀) * q U) ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (q U * Real.log (q U) - q U) + Real.exp (lam * F U - C₀)) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β (cube4 M)).le
    refine integral_mono
      (ym_integrable_of_meas_bdd G hs β M hlhs_m hlhs_b)
      (ym_integrable_of_meas_bdd G hs β M (m_add (m_sub hqlog_m hq_m) hexp_m)
        (B := ((1 + B_q ^ 2) + max 0 B_q) + Real.exp (lam * M_Y - C₀)) fun U ↦
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hqlog_b U) (hq_abs U)))
          (hexp_b U)))
      fun U ↦ mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos s β U).le
  have hlhs_eq : ymExpect4D G s β (cube4 M) (fun U ↦ (lam * F U - C₀) * q U) =
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * F U) - C₀ := by
    have h1 : (fun U ↦ (lam * F U - C₀) * q U) =
        fun U ↦ lam * (q U * F U) - C₀ * q U := by funext U; ring
    rw [h1, ymExpect4D_sub_meas G hs β M (m_cmul lam (m_mul hq_m hF_m))
      (m_cmul C₀ hq_m)
      (B₁ := lam * (max 0 B_q * M_Y)) (B₂ := |C₀| * max 0 B_q)
      (fun U ↦ by
        rw [abs_mul, abs_of_pos hlam, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hq_abs U) (hF_le U) (abs_nonneg _) (le_max_left 0 B_q)) hlam.le)
      (fun U ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_abs U) (abs_nonneg C₀)),
      ymExpect4D_const_mul, ymExpect4D_const_mul, hq_norm, mul_one]
  have hrhs_eq : ymExpect4D G s β (cube4 M)
        (fun U ↦ (q U * Real.log (q U) - q U) + Real.exp (lam * F U - C₀)) =
      (ymKL4D G s β M q - 1) +
        Real.exp (-C₀) * ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (lam * F U)) := by
    rw [ymExpect4D_add_meas G hs β M (m_sub hqlog_m hq_m) hexp_m
      (B₁ := (1 + B_q ^ 2) + max 0 B_q) (B₂ := Real.exp (lam * M_Y - C₀))
      (fun U ↦ (abs_sub _ _).trans (add_le_add (hqlog_b U) (hq_abs U))) hexp_b,
      ymExpect4D_sub_meas G hs β M hqlog_m hq_m hqlog_b hq_abs, hq_norm]
    have hexp_fac : (fun U ↦ Real.exp (lam * F U - C₀)) =
        fun U ↦ Real.exp (-C₀) * Real.exp (lam * F U) := by
      funext U; rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [hexp_fac, ymExpect4D_const_mul]
    rfl
  have hexp_prod_le : Real.exp (-C₀) *
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (lam * F U)) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-C₀)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  rw [hlhs_eq, hrhs_eq] at hmono
  linarith

/-- **`TRDV3` (`ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf`):**
    1. **Automatic High-Entropy Cutoff (zero dynamics):** whenever `c_low * R^4 ≤ ymKL4D G s β M q`
       and `|Y| ≤ B_raw`, `ymExpect4D (q * G_0.indicator |Y|) ≤ (B_raw / c_low) * R⁻⁴ * (1 + KL)`.
    2. **Joint Sum-of-Weibulls MGF Discharge:** additive KL control
       `ymExpect4D (q * G_0.indicator (∑ i, W i)) ≤ k * C₀ + ymKL4D q` across probability densities
       `q > 0` implies `ymExpect4D (G_0.indicator (exp (∑ i, W i))) ≤ (Real.exp C₀) ^ k`. -/
theorem ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀_m : MeasurableSet G₀) :
    (∀ {R : ℕ}, 1 ≤ R → ∀ {B_raw c_low : ℝ}, 0 ≤ B_raw → 0 < c_low →
      ∀ {Y q : (Link4D (cube4 M) → G) → ℝ} {B_q : ℝ},
      Measurable Y → (∀ U, |Y U| ≤ B_raw) →
      Measurable q → (∀ U, 0 ≤ q U) → (∀ U, q U ≤ B_q) →
      ymExpect4D G s β (cube4 M) q = 1 →
      c_low * (R : ℝ) ^ 4 ≤ ymKL4D G s β M q →
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U) ≤
        (B_raw / c_low) * ((R : ℝ) ^ 4)⁻¹ * (1 + ymKL4D G s β M q)) ∧
    (∀ {k : ℕ} {C₀ : ℝ} {W : Fin k → (Link4D (cube4 M) → G) → ℝ} {B_W : Fin k → ℝ},
      (∀ i : Fin k, Measurable (W i)) →
      (∀ (i : Fin k) U, 0 ≤ W i U) →
      (∀ (i : Fin k) U, W i U ≤ B_W i) →
      (∀ (q : (Link4D (cube4 M) → G) → ℝ) (B_q : ℝ),
        Measurable q → (∀ U, 0 < q U) → (∀ U, q U ≤ B_q) →
        ymExpect4D G s β (cube4 M) q = 1 →
        ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ ∑ i : Fin k, W i U') U) ≤
          (k : ℝ) * C₀ + ymKL4D G s β M q) →
      ymExpect4D G s β (cube4 M)
          (fun U ↦ G₀.indicator (fun U' ↦ Real.exp (∑ i : Fin k, W i U')) U) ≤
        (Real.exp C₀) ^ k) := by
  constructor
  · -- Part 1: Automatic high-entropy cutoff
    intro R hR B_raw c_low hB_nn hc_pos Y q B_q hY_m hY_b hq_m hq_nn hq_b hq_norm hkl_hi
    have hR_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hR) 4
    have hcR_pos : 0 < c_low * (R : ℝ) ^ 4 := mul_pos hc_pos hR_pos
    have hkl_nn : 0 ≤ ymKL4D G s β M q := le_trans hcR_pos.le hkl_hi
    have hq_abs : ∀ U, |q U| ≤ max 0 B_q := fun U ↦ by
      rw [abs_of_nonneg (hq_nn U)]; exact (hq_b U).trans (le_max_right 0 B_q)
    have hqy_le : ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U) ≤
        B_raw := by
      have h1 : ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U) ≤
          ymExpect4D G s β (cube4 M) (fun U ↦ B_raw * q U) := by
        unfold ymExpect4D
        refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β (cube4 M)).le
        refine integral_mono
          (ym_integrable_of_meas_bdd G hs β M (hq_m.mul (hY_m.abs.indicator hG₀_m))
            (B := max 0 B_q * B_raw) fun U ↦ by
            rw [abs_mul]
            refine mul_le_mul (hq_abs U) ?_ (abs_nonneg _) (le_max_left 0 B_q)
            by_cases hU : U ∈ G₀
            · simp [hU, hY_b U]
            · simp [hU, hB_nn])
          (ym_integrable_of_meas_bdd G hs β M (measurable_const.mul hq_m)
            (B := B_raw * max 0 B_q) fun U ↦ by
            rw [abs_mul, abs_of_nonneg hB_nn]
            exact mul_le_mul_of_nonneg_left (hq_abs U) hB_nn)
          fun U ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
            have hind : G₀.indicator (fun U' ↦ |Y U'|) U ≤ B_raw := by
              by_cases hU : U ∈ G₀
              · simp [hU, hY_b U]
              · simp [hU, hB_nn]
            have hm := mul_le_mul_of_nonneg_left hind (hq_nn U)
            linarith
      rwa [ymExpect4D_const_mul, hq_norm, mul_one] at h1
    have hratio : 1 ≤ ((c_low * (R : ℝ) ^ 4)⁻¹) * (1 + ymKL4D G s β M q) := by
      rw [inv_mul_eq_div, one_le_div hcR_pos]
      linarith
    calc ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun U' ↦ |Y U'|) U)
        ≤ B_raw * 1 := by linarith
      _ ≤ B_raw * (((c_low * (R : ℝ) ^ 4)⁻¹) * (1 + ymKL4D G s β M q)) :=
            mul_le_mul_of_nonneg_left hratio hB_nn
      _ = (B_raw / c_low) * ((R : ℝ) ^ 4)⁻¹ * (1 + ymKL4D G s β M q) := by
            rw [mul_inv]; ring
  · -- Part 2: Joint sum-of-Weibulls MGF via TRDV2a at P = False (empty interior)
    intro k C₀ W B_W hW_m hW_nn hW_b hkl_sum
    let S_W : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ∑ i : Fin k, W i U
    have hS_m : Measurable S_W := Finset.measurable_sum Finset.univ fun i _ ↦ hW_m i
    have hS_nn : ∀ U, 0 ≤ S_W U := fun U ↦ Finset.sum_nonneg fun i _ ↦ hW_nn i U
    have hS_b : ∀ U, |S_W U| ≤ ∑ i : Fin k, B_W i := fun U ↦ by
      rw [abs_of_nonneg (hS_nn U)]
      exact Finset.sum_le_sum fun i _ ↦ hW_b i U
    have hpatch_false : ∀ (u_in : Subtype (fun _ : Link4D (cube4 M) ↦ False) → G)
        (U : Link4D (cube4 M) → G),
        predPatchLinks M (fun _ ↦ False) u_in U = U := by
      intro u_in U; funext e; simp [predPatchLinks]
    have hdv := (ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound G hs β M
      (fun _ ↦ False) hG₀_m
      (fun u_in U ↦ by rw [hpatch_false])
      hS_m hS_b
      (fun u_in U ↦ by rw [hpatch_false])
      (lam := 1) (C₀ := (k : ℝ) * C₀) zero_lt_one
      (fun q B_q hq_m hq_pos hq_le _ hq_norm ↦ by
        have h1 := hkl_sum q B_q hq_m hq_pos hq_le hq_norm
        have hpt : (fun U ↦ q U * G₀.indicator (fun U' ↦ |S_W U'|) U) =
            fun U ↦ q U * G₀.indicator S_W U := by
          funext U
          by_cases hU : U ∈ G₀ <;> simp [hU, abs_of_nonneg (hS_nn U)]
        rwa [one_mul, hpt])).1
    have hpt_exp : (fun U ↦ G₀.indicator (fun U' ↦ Real.exp (1 * |S_W U'|)) U) =
        fun U ↦ G₀.indicator (fun U' ↦ Real.exp (S_W U')) U := by
      funext U
      by_cases hU : U ∈ G₀ <;> simp [hU, abs_of_nonneg (hS_nn U)]
    rw [hpt_exp, Real.exp_nat_mul] at hdv
    exact hdv

/-! ## Section 4: Wall-II Universal-Covering Schur Relaxation & `ln 7776` Refutation Foil -/

/-- **`universalCovering_localWindow_schur_lb`:**
    Fourier-free universal-covering Schur relaxation: if a local window quadratic form `Q_win` on
    `Loc → Fin d → ℝ` satisfies `∑ b : B_idx, Q_win (fun l ↦ c (pull b l)) = m_cov * Q_global c`
    (`0 < m_cov`, `pull b loc₀ = b`) and `γ_schur * ∑ i, (w loc₀ i)² ≤ Q_win w` for ALL
    unconstrained local vectors `w` (even when `pull b` wraps / is non-injective at `M₀ = 1, 2`),
    then `(γ_schur / m_cov) * ∑ b, ∑ i, (c b i)² ≤ Q_global c` uniformly across EVERY `B_idx`. -/
theorem universalCovering_localWindow_schur_lb
    {B_idx Loc : Type*} [Fintype B_idx] {d : ℕ}
    (loc₀ : Loc) (pull : B_idx → Loc → B_idx)
    (hpull₀ : ∀ b : B_idx, pull b loc₀ = b)
    (Q_win : (Loc → Fin d → ℝ) → ℝ)
    (Q_global : (B_idx → Fin d → ℝ) → ℝ)
    {m_cov γ_schur : ℝ} (hm_cov : 0 < m_cov)
    (hcov_sum : ∀ c : B_idx → Fin d → ℝ,
      (∑ b : B_idx, Q_win (fun l ↦ c (pull b l))) = m_cov * Q_global c)
    (hschur : ∀ w : Loc → Fin d → ℝ,
      γ_schur * (∑ i : Fin d, (w loc₀ i) ^ 2) ≤ Q_win w)
    (c : B_idx → Fin d → ℝ) :
    (γ_schur / m_cov) * (∑ b : B_idx, ∑ i : Fin d, (c b i) ^ 2) ≤ Q_global c := by
  have hsum_le : γ_schur * (∑ b : B_idx, ∑ i : Fin d, (c b i) ^ 2) ≤ m_cov * Q_global c := by
    rw [Finset.mul_sum, ← hcov_sum c]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hb := hschur (fun l ↦ c (pull b l))
    rwa [hpull₀ b] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hm_cov]
  linarith

/-- **`gd2_peierls_vacuous_at_ln7776_foil`:**
    Formal refutation of the `ε_sf`-omitted `β_UV = ln 7776 = 8.96` small-field threshold claim:
    for EVERY coupling `β_std ≤ 9` (in particular `β_std = ln 7776 < 9`) at small-field threshold
    `ε_sf = 3 / 10` (below curved `L = 2` Balaban fibre tachyonic onset), `(3 / 4) * β_std * ε_sf ≤
    81 / 40 < log 16`, so the single-plaquette `GD2` (`θ_p = 3 / 4`) Markov bound
    `16 * exp(-((3 / 4) * β_std * ε_sf))` strictly exceeds `1` (vacuous > 100% probability!). -/
theorem gd2_peierls_vacuous_at_ln7776_foil
    {β_std : ℝ} (hβ_le : β_std ≤ 9) :
    1 < 16 * Real.exp (-((3 / 4 : ℝ) * β_std * (3 / 10 : ℝ))) := by
  have hexp_le : Real.exp ((3 / 4 : ℝ) * β_std * (3 / 10 : ℝ)) < 16 := by
    have harg : (3 / 4 : ℝ) * β_std * (3 / 10 : ℝ) ≤ 81 / 40 := by linarith
    have he81 : Real.exp (81 / 40 : ℝ) < 16 := by
      have hsub : Real.exp (27 / 40 : ℝ) < 5 / 2 := by
        have hstep : Real.exp (9 / 40 : ℝ) ≤ 40 / 31 := by
          have h1 : (31 / 40 : ℝ) ≤ Real.exp (-(9 / 40 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(9 / 40 : ℝ))]
          rw [Real.exp_neg] at h1
          have hm := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 31 / 40) (Real.exp_pos _)).mp h1
          norm_num at hm ⊢
          exact hm
        have hp3 : (Real.exp (9 / 40 : ℝ)) ^ 3 ≤ (40 / 31 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hstep 3
        rw [← Real.exp_nat_mul] at hp3
        norm_num at hp3
        linarith
      have hp3 : (Real.exp (27 / 40 : ℝ)) ^ 3 < (5 / 2 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hsub (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul] at hp3
      norm_num at hp3
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_lt he81
  have hm := mul_lt_mul_of_pos_right hexp_le
    (Real.exp_pos (-((3 / 4 : ℝ) * β_std * (3 / 10 : ℝ))))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm

end

end Aperanton.BoostTRDVZeroInteriorEntropyAndSchur4D
