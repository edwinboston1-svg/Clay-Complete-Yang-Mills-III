/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Exact `TRDV1` Zero-Interior-Entropy Conditional KL Lift, Two-Way Donsker–Varadhan Variational
Equivalence, Automatic High-Entropy Cutoff, and Low-Entropy Collar `hmgf` / Joint-Weibull MGF
Discharge on Bare 4D Wilson (`linkHaar4D`)
(`Aperanton.DonskerVaradhanZeroInteriorEntropyLift4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 46 (`TRDV1`–`TRDV4`, pre-code stake `521c61c773`).

`W = 0` on classical Donsker–Varadhan variational duality, Gibbs relative entropy inequality
`x log x - x + 1 ≥ 0`, Fenchel–Young duality `a b ≤ b log b - b + exp a`, and the conditional
relative-entropy chain rule on product probability spaces. Zero proof holes, zero custom postulates,
zero kernel-bypass evaluators, zero direct `Mathlib.*` imports.

## What this file holds (`11` public declarations)

* **`TRDV1` (`ymKL4D`, `predPatchLinks`, `predLinkHaar`, `predCondExpect`, `ymKL4D_nonneg`,
  `ymKL4D_eq_of_extInvariant_lift`):**
  Defines bare 4D Wilson relative entropy `ymKL4D G s β M q := ymExpect4D (q * log q)` and
  arbitrary-predicate conditional expectation `predCondExpect G s β M P` (instantiating to both
  `ballLinkPred M r z` and stopping-domain `domIntLinkPred M D`), proving:
  1. `0 ≤ ymKL4D G s β M q` for every measurable bounded `q ≥ 0` with `ymExpect4D q = 1`;
  2. **Exact Zero-Interior-Entropy Lift (`Suite 96 KAT 96.2`):** for any measurable bounded `q`
     invariant under `predPatchLinks M P` (lifting an exterior measure by `P_β(du_in | W_ext)`),
     `ymKL4D G s β M q` equals the pure exterior marginal KL divergence (ZERO interior rough-island
     entropy cost!) AND `ymExpect4D (q * f) = ymExpect4D (q * predCondExpect G s β M P f)`.
* **`TRDV2` (`ymExpect4D_indicator_exp_le_of_kl_variational`,
  `ymExpect4D_kl_variational_of_exp_le`):**
  Exact two-way Donsker–Varadhan variational equivalence on bare 4D Wilson `ymExpect4D`:
  `ymExpect4D (exp (lam * 1_{G_0} |Y|)) ≤ exp C₀` holds iff EVERY strictly positive measurable
  bounded probability density `q` (restricted to `P`-exterior-invariant `q` when `G_0`, `Y` are
  `P`-exterior-invariant!) obeys `lam * ymExpect4D (q * 1_{G_0} |Y|) ≤ C₀ + ymKL4D q`.
* **`TRDV3` (`faithful_hoffB_of_lowEntropy_collar_bound`,
  `ymExpect4D_jointWeibull_mgf_of_additive_kl_bound`):**
  1. **Automatic High-Entropy Cutoff + Direct `hoffB` Weld (`HEAD` `CLLC2`/`USAA3b`):**
     Unconditionally discharges the entire high-entropy regime `c_low * R⁴ ≤ ymKL4D q` (including
     constant small magnetic fields `U_const`!) with ZERO dynamics via `|Y| ≤ 2`, reducing `hmgf`,
     `hann_uv`, and quarter-box `(k!)²` `hoffB` on `faithfulRescaledCubeField F_sc` strictly to the
     low-entropy collar bound `ymKL4D q < c_low * R⁴` plus large-field tail `hlf`.
  2. **Joint Sum-of-Weibulls MGF Discharge (feeding `#406` `[W1-3]`/`WJMC1`/`OWHS2`):**
     Reduces `ymExpect4D (G_0.indicator (exp (∑ i, W i))) ≤ (exp C₀)^k` directly to the additive
     KL bound `ymExpect4D (q * G_0.indicator (∑ i, W i)) ≤ k * C₀ + ymKL4D q`.
* **`TRDV4` (`su2_trdv_gibbs_saturation_and_nonconvex_interior_foils`):**
  Zero-open-hypothesis controls on bare 4D Wilson `SU2Group` (`cube4 4`, `β = 2`):
  1. Exact Gibbs saturation `ymKL4D q* = ymExpect4D (q* * f) - Real.log Z_*` and exact
     zero-interior-entropy lift across an arbitrary continuous (possibly non-convex double-well)
     interior potential `V_rough(u_in)`;
  2. Sharp unnormalized foil `q ≡ 1 / 2` with `ymKL4D q = (1 / 2) * Real.log (1 / 2) < 0`.

## What this file does not prove (`Law 51`)

* The remaining dynamical low-entropy small-field collar energy bound
  (`ymKL4D q < c_low * R⁴ → E_q[1_{G_0} |Y|] ≤ F_sc.c_R * C_low * R⁻⁴ * (1 + ymKL4D q)`) and the
  large-field tail `hlf` (discharged separately by 4D FILS chessboard) are NOT proved here.
* `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`.
-/

set_option autoImplicit false

namespace Aperanton.DonskerVaradhanZeroInteriorEntropyLift4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## Section 1 (`TRDV1`): Bare 4D Wilson Relative Entropy & Zero-Interior-Entropy Lift -/

section WilsonRelativeEntropy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Bare 4D Wilson Kullback–Leibler relative entropy `D_KL(q dP_β || dP_β) = E_β[q log q]`
    on `cube4 M` (using Lean's convention `0 * Real.log 0 = 0`). -/
def ymKL4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (q : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U))

/-- Patches interior links `u_in : Subtype P → G` onto exterior links `W` for an arbitrary
    decidable link predicate `P : Link4D (cube4 M) → Prop`. -/
def predPatchLinks {G : Type*} (M : ℕ) (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (u_in : Subtype P → G) (W : Link4D (cube4 M) → G) : Link4D (cube4 M) → G :=
  fun e ↦ if he : P e then u_in ⟨e, he⟩ else W e

/-- Normalized product Haar probability measure on links satisfying predicate `P`. -/
def predLinkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) (P : Link4D (cube4 M) → Prop) : Measure (Subtype P → G) :=
  Measure.pi fun _ : Subtype P ↦ probHaar G

private def predCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype P → G,
    wilsonBoltzmann4D s β (predPatchLinks M P u_in W) ∂(predLinkHaar G M P)

/-- Bare 4D Wilson conditional expectation integrating over `P`-interior links with exterior
    configuration `W` fixed. -/
def predCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype P → G,
    wilsonBoltzmann4D s β (predPatchLinks M P u_in W) *
      Φ (predPatchLinks M P u_in W) ∂(predLinkHaar G M P)) /
  predCondPartition G s β M P W

private lemma mul_log_ge_sub_one {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
    rw [mul_neg, mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one] at h2
    linarith

private lemma abs_mul_log_le_one_add_sq {x B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) :
    |x * Real.log x| ≤ 1 + B ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp; positivity
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx hx1
      have hmul_np : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hlog_np
      have hge := mul_log_ge_sub_one hx
      rw [abs_of_nonpos hmul_np]
      have hsq : 0 ≤ B ^ 2 := sq_nonneg B
      linarith
    · have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hlog_le : Real.log x ≤ B := by linarith [Real.log_le_sub_one_of_pos hx_pos]
      have hmul_pos : 0 < x * Real.log x := mul_pos hx_pos hlog_pos
      rw [abs_of_pos hmul_pos]
      have hprod : x * Real.log x ≤ B * B :=
        mul_le_mul hxB hlog_le hlog_pos.le (by linarith)
      have hsq : B * B = B ^ 2 := (sq B).symm
      linarith

private lemma fenchel_young_exp_kl (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    a * b ≤ b * Real.log b - b + Real.exp a := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [(Real.exp_pos a).le]
  · have h1 := Real.add_one_le_exp (a - Real.log b)
    rw [Real.exp_sub, Real.exp_log hb_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb_pos.le
    rw [mul_div_cancel₀ _ hb_pos.ne'] at h2
    have hexp : b * (a - Real.log b + 1) = a * b - b * Real.log b + b := by ring
    linarith

private lemma integrable_wB_mul_bounded {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ U, |f U| ≤ B) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * f U) (linkHaar4D G (cube4 M)) := by
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Integrable.mono' (hB_int.mul_const (max B 0))
    ((hB_cont.measurable.mul hf_meas).aestronglyMeasurable) (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
  exact mul_le_mul_of_nonneg_left ((hf_bdd U).trans (le_max_left B 0))
    (wilsonBoltzmann4D_pos s β U).le

private lemma continuous_predPatchLinks_pair (M : ℕ) (P : Link4D (cube4 M) → Prop)
    [DecidablePred P] :
    Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype P → G) ↦
      predPatchLinks M P p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold predPatchLinks
  by_cases he : P e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

private lemma predCondPartition_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P] (W : Link4D (cube4 M) → G) :
    0 < predCondPartition G s β M P W := by
  have : IsProbabilityMeasure (predLinkHaar G M P) := by unfold predLinkHaar; infer_instance
  let f : (Subtype P → G) → ℝ := fun u_in ↦ wilsonBoltzmann4D s β (predPatchLinks M P u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp
      ((continuous_predPatchLinks_pair M P).comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hmono : (∫ _u : Subtype P → G, f u₀ ∂(predLinkHaar G M P)) ≤
      predCondPartition G s β M P W :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (wilsonBoltzmann4D_pos s β _) hmono

private lemma continuous_predCondExpect {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (predCondExpect G s β M P Φ) := by
  have : IsProbabilityMeasure (predLinkHaar G M P) := by unfold predLinkHaar; infer_instance
  have hpatch := continuous_predPatchLinks_pair (G := G) M P
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype P → G) ↦
      wilsonBoltzmann4D s β (predPatchLinks M P p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart := continuous_parametric_integral_of_continuous (μ := predLinkHaar G M P)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype P → G) ↦
      wilsonBoltzmann4D s β (predPatchLinks M P u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart
  have hnum := continuous_parametric_integral_of_continuous (μ := predLinkHaar G M P)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype P → G) ↦
      wilsonBoltzmann4D s β (predPatchLinks M P u_in W) * Φ (predPatchLinks M P u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  exact hnum.div hpart fun W ↦ (predCondPartition_pos hs β P W).ne'

/-- **TRDV1a (`ymKL4D_nonneg`):**
    Gibbs inequality on bare 4D Wilson `linkHaar4D`: every measurable bounded non-negative density
    `q` normalized to `ymExpect4D G s β (cube4 M) q = 1` has `0 ≤ ymKL4D G s β M q`. -/
theorem ymKL4D_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {B : ℝ} (hq_bdd : ∀ U, q U ≤ B)
    (hq_norm : ymExpect4D G s β (cube4 M) q = 1) :
    0 ≤ ymKL4D G s β M q := by
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hq_abs : ∀ U, |q U| ≤ B := fun U ↦ by rw [abs_of_nonneg (hq_nn U)]; exact hq_bdd U
  have hkl_meas : Measurable (fun U ↦ q U * Real.log (q U)) :=
    hq_meas.mul (Real.measurable_log.comp hq_meas)
  have hkl_bdd : ∀ U, |q U * Real.log (q U)| ≤ 1 + B ^ 2 :=
    fun U ↦ abs_mul_log_le_one_add_sq (hq_nn U) (hq_bdd U)
  have hint_sub : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (q U - 1))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (hq_meas.sub measurable_const) (B := max B 0 + 1) fun U ↦ by
      calc |q U - 1| ≤ |q U| + |1| := abs_sub _ _
        _ ≤ max B 0 + 1 := add_le_add ((hq_abs U).trans (le_max_left B 0)) (by norm_num)
  have hint_kl : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (q U * Real.log (q U)))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β hkl_meas hkl_bdd
  have hmono : ymExpect4D G s β (cube4 M) (fun U ↦ q U - 1) ≤ ymKL4D G s β M q := by
    unfold ymKL4D ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    exact integral_mono hint_sub hint_kl fun U ↦
      mul_le_mul_of_nonneg_left (mul_log_ge_sub_one (hq_nn U)) (wilsonBoltzmann4D_pos s β U).le
  have hsub_eq : ymExpect4D G s β (cube4 M) (fun U ↦ q U - 1) = 0 := by
    have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G (cube4 M)) :=
      (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hq_int := integrable_wB_mul_bounded hs β hq_meas hq_abs
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (q U - 1)) =
        fun U ↦ wilsonBoltzmann4D s β U * q U - wilsonBoltzmann4D s β U :=
      funext fun _ ↦ by ring
    unfold ymExpect4D
    rw [hpt, integral_sub hq_int hB_int, sub_div]
    change ymExpect4D G s β (cube4 M) q -
      wilsonPartition4D G s β (cube4 M) / wilsonPartition4D G s β (cube4 M) = 0
    rw [hq_norm, div_self hZ_pos.ne', sub_self]
  linarith

private lemma trdv1_pred_fubini_setup {M : ℕ} [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P] :
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
    let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) := Measure.pi fun _ ↦ probHaar G
    MeasurePreserving me.symm ((predLinkHaar G M P).prod μ_out) (linkHaar4D G (cube4 M)) ∧
    Continuous me.symm ∧
    ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = predPatchLinks M P u_in (me.symm (fun _ ↦ 1, w_out)) := by
  intro me μ_out
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [μ_out]; unfold linkHaar4D predLinkHaar
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  · refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ by
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ by
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  · intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        predPatchLinks, he]

/-- **TRDV1b (`ymKL4D_eq_of_extInvariant_lift` — Zero-Interior-Entropy Lift on `linkHaar4D`):**
    For ANY decidable interior link predicate `P : Link4D (cube4 M) → Prop` (covering both rigid
    balls and stopping domains `D*(U)` with arbitrary non-convex rough islands inside!) and ANY
    measurable bounded `P`-exterior-invariant density `q` (`q (predPatchLinks M P u_in W) = q W`):
    1. **Zero interior entropy penalty (`Suite 96 KAT 96.2`):** `ymKL4D G s β M q` equals the pure
       exterior marginal KL integral over `{e // ¬ P e} → G`;
    2. **Exact tower preservation:** for every continuous observable `f`,
       `ymExpect4D (q * f) = ymExpect4D (q * predCondExpect G s β M P f)`. -/
theorem ymKL4D_eq_of_extInvariant_lift
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {B : ℝ} (hq_bdd : ∀ U, q U ≤ B)
    (hq_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ P e → U₁ e = U₂ e) → q U₁ = q U₂)
    {f : (Link4D (cube4 M) → G) → ℝ} (hf_cont : Continuous f) :
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
    let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) := Measure.pi fun _ ↦ probHaar G
    let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
      fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
    ymKL4D G s β M q =
      (∫ w_out, (q (liftOut w_out) * Real.log (q (liftOut w_out))) *
        (∫ u_in : Subtype P → G,
          wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out))
            ∂(predLinkHaar G M P)) ∂μ_out) /
      wilsonPartition4D G s β (cube4 M) ∧
    ymExpect4D G s β (cube4 M) (fun U ↦ q U * f U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * predCondExpect G s β M P f U) := by
  intro me μ_out liftOut
  obtain ⟨hmp, hsymm_cont, hme_patch⟩ := trdv1_pred_fubini_setup (G := G) P
  have : IsProbabilityMeasure (predLinkHaar G M P) := by unfold predLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  obtain ⟨MB, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
  have hq_indep : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      q (me.symm (u_in, w_out)) = q (liftOut w_out) := fun u_in w_out ↦
    hq_ext _ _ fun e he ↦ by rw [hme_patch]; simp [predPatchLinks, he]
  refine ⟨?_, ?_⟩
  · -- Part 1: Exact zero-interior-entropy KL identity:
    unfold ymKL4D ymExpect4D
    congr 1
    have hkl_meas : Measurable (fun U ↦ q U * Real.log (q U)) :=
      hq_meas.mul (Real.measurable_log.comp hq_meas)
    have hint_kl : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (q (me.symm p) * Real.log (q (me.symm p)))) ((predLinkHaar G M P).prod μ_out) := by
      refine Integrable.mono' (integrable_const (max MB 0 * (1 + B ^ 2)))
        (((hB_cont.comp hsymm_cont).measurable.mul
          (hkl_meas.comp hsymm_cont.measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs (q _ * _)]
      exact mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
        (abs_mul_log_le_one_add_sq (hq_nn _) (hq_bdd _)) (abs_nonneg _) (le_max_right _ _)
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      MeasureTheory.integral_prod_symm _ hint_kl]
    refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
    dsimp only
    have hpt : ∀ u_in : Subtype P → G,
        wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (q (me.symm (u_in, w_out)) * Real.log (q (me.symm (u_in, w_out)))) =
          (q (liftOut w_out) * Real.log (q (liftOut w_out))) *
            wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hq_indep u_in w_out, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  · -- Part 2: Exact expectation tower:
    unfold ymExpect4D
    congr 1
    have hcond_cont := continuous_predCondExpect hs β P hf_cont
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    obtain ⟨Mc, hMc⟩ := isCompact_univ.exists_bound_of_continuousOn hcond_cont.continuousOn
    have hq_abs : ∀ U, |q U| ≤ max B 0 := fun U ↦ by
      rw [abs_of_nonneg (hq_nn U)]; exact (hq_bdd U).trans (le_max_left B 0)
    have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (q (me.symm p) * f (me.symm p))) ((predLinkHaar G M P).prod μ_out) := by
      refine Integrable.mono' (integrable_const (max MB 0 * (max B 0 * max Mf 0)))
        (((hB_cont.comp hsymm_cont).measurable.mul ((hq_meas.comp hsymm_cont.measurable).mul
          (hf_cont.comp hsymm_cont).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
        (mul_le_mul (by rw [Real.norm_eq_abs]; exact hq_abs _)
          ((hMf _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
    have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
        (q (me.symm p) * predCondExpect G s β M P f (me.symm p)))
        ((predLinkHaar G M P).prod μ_out) := by
      refine Integrable.mono' (integrable_const (max MB 0 * (max B 0 * max Mc 0)))
        (((hB_cont.comp hsymm_cont).measurable.mul ((hq_meas.comp hsymm_cont.measurable).mul
          (hcond_cont.comp hsymm_cont).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
        (mul_le_mul (by rw [Real.norm_eq_abs]; exact hq_abs _)
          ((hMc _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      me.symm.measurableEmbedding.integral_map,
      MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
    refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
    dsimp only
    have hC_indep : ∀ u_in : Subtype P → G,
        predCondExpect G s β M P f (me.symm (u_in, w_out)) =
          predCondExpect G s β M P f (liftOut w_out) := fun u_in ↦ by
      have hp_eq : ∀ v_in : Subtype P → G,
          predPatchLinks M P v_in (me.symm (u_in, w_out)) =
            predPatchLinks M P v_in (liftOut w_out) := fun v_in ↦ by
        funext e
        by_cases he : P e
        · simp only [predPatchLinks, he, ↓reduceDIte]
        · rw [hme_patch]; simp only [predPatchLinks, he, ↓reduceDIte]
      unfold predCondExpect predCondPartition; simp_rw [hp_eq]
    have hL : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (q (me.symm (u_in, w_out)) * f (me.symm (u_in, w_out))) ∂(predLinkHaar G M P)) =
        q (liftOut w_out) * ∫ u_in,
          wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) *
          f (predPatchLinks M P u_in (liftOut w_out)) ∂(predLinkHaar G M P) := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (q (me.symm (u_in, w_out)) * f (me.symm (u_in, w_out))) =
          q (liftOut w_out) * (wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) *
            f (predPatchLinks M P u_in (liftOut w_out))) := fun u_in ↦ by
        rw [hq_indep u_in w_out, hme_patch u_in w_out]; ring
      simp_rw [hpt, integral_const_mul]
    have hR : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (q (me.symm (u_in, w_out)) * predCondExpect G s β M P f (me.symm (u_in, w_out)))
          ∂(predLinkHaar G M P)) =
        (q (liftOut w_out) * predCondExpect G s β M P f (liftOut w_out)) *
          predCondPartition G s β M P (liftOut w_out) := by
      have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
            (q (me.symm (u_in, w_out)) * predCondExpect G s β M P f (me.symm (u_in, w_out))) =
          (q (liftOut w_out) * predCondExpect G s β M P f (liftOut w_out)) *
            wilsonBoltzmann4D s β (predPatchLinks M P u_in (liftOut w_out)) := fun u_in ↦ by
        rw [hq_indep u_in w_out, hC_indep u_in, hme_patch u_in w_out]; ring
      simp_rw [hpt, integral_const_mul]; rfl
    rw [hL, hR]; unfold predCondExpect
    rw [mul_assoc, div_mul_cancel₀ _ (predCondPartition_pos hs β P (liftOut w_out)).ne']

end WilsonRelativeEntropy


/-! ## Section 2 (`TRDV2`): Exact Two-Way Donsker–Varadhan Equivalence on `ymExpect4D` -/

section DonskerVaradhanDuality

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma trdv2_gibbs_saturation {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {g : (Link4D (cube4 M) → G) → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ U, |g U| ≤ B) :
    let Z_g : ℝ := ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (g U))
    let q_g : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Real.exp (g U) / Z_g
    0 < Z_g ∧
    (∀ U, 0 < q_g U) ∧
    (∀ U, q_g U ≤ Real.exp (max B 0) / Z_g) ∧
    ymExpect4D G s β (cube4 M) q_g = 1 ∧
    ymKL4D G s β M q_g = ymExpect4D G s β (cube4 M) (fun U ↦ q_g U * g U) - Real.log Z_g := by
  intro Z_g q_g
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_lo : ∀ U, Real.exp (-(max B 0)) ≤ Real.exp (g U) := fun U ↦
    Real.exp_le_exp.mpr (by linarith [neg_abs_le (g U), (hg_bdd U).trans (le_max_left B 0)])
  have hexp_hi : ∀ U, Real.exp (g U) ≤ Real.exp (max B 0) := fun U ↦
    Real.exp_le_exp.mpr ((le_abs_self (g U)).trans ((hg_bdd U).trans (le_max_left B 0)))
  have hexp_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * Real.exp (g U))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (Real.continuous_exp.measurable.comp hg_meas)
      (B := Real.exp (max B 0)) fun U ↦ by
        rw [abs_of_pos (Real.exp_pos _)]; exact hexp_hi U
  have hZg_ge : Real.exp (-(max B 0)) ≤ Z_g := by
    dsimp only [Z_g]
    unfold ymExpect4D
    rw [le_div_iff₀ hZ_pos]
    calc Real.exp (-(max B 0)) * wilsonPartition4D G s β (cube4 M)
        = ∫ U, wilsonBoltzmann4D s β U * Real.exp (-(max B 0)) ∂(linkHaar4D G (cube4 M)) := by
            rw [integral_mul_const, mul_comm]; rfl
      _ ≤ ∫ U, wilsonBoltzmann4D s β U * Real.exp (g U) ∂(linkHaar4D G (cube4 M)) :=
            integral_mono (hB_int.mul_const _) hexp_int fun U ↦
              mul_le_mul_of_nonneg_left (hexp_lo U) (wilsonBoltzmann4D_pos s β U).le
  have hZg_pos : 0 < Z_g := lt_of_lt_of_le (Real.exp_pos _) hZg_ge
  have hq_pos : ∀ U, 0 < q_g U := fun U ↦ div_pos (Real.exp_pos _) hZg_pos
  have hq_bdd : ∀ U, q_g U ≤ Real.exp (max B 0) / Z_g := fun U ↦
    div_le_div_of_nonneg_right (hexp_hi U) hZg_pos.le
  have hq_norm : ymExpect4D G s β (cube4 M) q_g = 1 := by
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * q_g U) =
        fun U ↦ Z_g⁻¹ * (wilsonBoltzmann4D s β U * Real.exp (g U)) := funext fun U ↦ by
      dsimp only [q_g]; ring
    unfold ymExpect4D
    rw [hpt, integral_const_mul, mul_div_assoc]
    change Z_g⁻¹ * Z_g = 1
    exact inv_mul_cancel₀ hZg_pos.ne'
  refine ⟨hZg_pos, hq_pos, hq_bdd, hq_norm, ?_⟩
  have hq_meas : Measurable q_g := (Real.continuous_exp.measurable.comp hg_meas).div_const Z_g
  have hq_abs : ∀ U, |q_g U| ≤ Real.exp (max B 0) / Z_g := fun U ↦ by
    rw [abs_of_pos (hq_pos U)]; exact hq_bdd U
  have hq_int := integrable_wB_mul_bounded hs β hq_meas hq_abs
  have hqg_int := integrable_wB_mul_bounded hs β (hq_meas.mul hg_meas)
    (B := (Real.exp (max B 0) / Z_g) * max B 0) fun U ↦ by
      rw [abs_mul]
      exact mul_le_mul (hq_abs U) ((hg_bdd U).trans (le_max_left B 0)) (abs_nonneg _)
        (div_nonneg (Real.exp_pos _).le hZg_pos.le)
  have hkl_pt : (fun U ↦ wilsonBoltzmann4D s β U * (q_g U * Real.log (q_g U))) =
      fun U ↦ wilsonBoltzmann4D s β U * (q_g U * g U) -
        Real.log Z_g * (wilsonBoltzmann4D s β U * q_g U) := funext fun U ↦ by
    have hlog : Real.log (q_g U) = g U - Real.log Z_g := by
      dsimp only [q_g]; rw [Real.log_div (Real.exp_pos _).ne' hZg_pos.ne', Real.log_exp]
    rw [hlog]; ring
  unfold ymKL4D ymExpect4D
  rw [hkl_pt, integral_sub hqg_int (hq_int.const_mul _), integral_const_mul, sub_div, mul_div_assoc]
  change ymExpect4D G s β (cube4 M) (fun U ↦ q_g U * g U) -
    Real.log Z_g * ymExpect4D G s β (cube4 M) q_g = _
  rw [hq_norm, mul_one]

/-- **TRDV2a (`ymExpect4D_indicator_exp_le_of_kl_variational`):**
    Exact Donsker–Varadhan variational-to-MGF direction on bare 4D Wilson `ymExpect4D`:
    if every strictly positive measurable bounded `P`-exterior-invariant probability density `q`
    satisfies `lam * ymExpect4D (q * G₀.indicator |Y|) ≤ C₀ + ymKL4D q` (`0 < lam`), then
    `ymExpect4D (exp (lam * G₀.indicator |Y|)) ≤ Real.exp C₀` AND
    `ymExpect4D (G₀.indicator (exp (lam * |Y|))) ≤ Real.exp C₀`. -/
theorem ymExpect4D_indicator_exp_le_of_kl_variational
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (P : Link4D (cube4 M) → Prop)
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀_meas : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_meas : Measurable Y)
    {B : ℝ} (hY_bdd : ∀ U, |Y U| ≤ B)
    (hG₀_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ P e → U₁ e = U₂ e) → (U₁ ∈ G₀ ↔ U₂ ∈ G₀))
    (hY_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ P e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    {lam C₀ : ℝ} (hlam : 0 < lam)
    (hvar : ∀ (q : (Link4D (cube4 M) → G) → ℝ),
      Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ P e → U₁ e = U₂ e) → q U₁ = q U₂) →
      ymExpect4D G s β (cube4 M) q = 1 →
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
        C₀ + ymKL4D G s β M q) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U)) ≤ Real.exp C₀ ∧
      ymExpect4D G s β (cube4 M)
        (G₀.indicator fun U ↦ Real.exp (lam * |Y U|)) ≤ Real.exp C₀ := by
  let g : (Link4D (cube4 M) → G) → ℝ := fun U ↦ lam * G₀.indicator (fun W ↦ |Y W|) U
  have hg_meas : Measurable g := measurable_const.mul (hY_meas.abs.indicator hG₀_meas)
  have hg_bdd : ∀ U, |g U| ≤ lam * max B 0 := fun U ↦ by
    dsimp only [g]; rw [abs_mul, abs_of_pos hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    by_cases hU : U ∈ G₀
    · rw [Set.indicator_of_mem hU, abs_abs]; exact (hY_bdd U).trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hU, abs_zero]; exact le_max_right B 0
  obtain ⟨hZg_pos, hq_pos, hq_bdd, hq_norm, hsat⟩ := trdv2_gibbs_saturation hs β hg_meas hg_bdd
  set Z_g : ℝ := ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (g U))
  set q_g : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Real.exp (g U) / Z_g
  have hq_meas : Measurable q_g := (Real.continuous_exp.measurable.comp hg_meas).div_const Z_g
  have hq_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ P e → U₁ e = U₂ e) → q_g U₁ = q_g U₂ := fun U₁ U₂ hU ↦ by
    dsimp only [q_g, g]
    have hiff := hG₀_ext U₁ U₂ hU
    have hy := hY_ext U₁ U₂ hU
    by_cases h1 : U₁ ∈ G₀
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1), hy]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
  have hv := hvar q_g hq_meas hq_pos ⟨_, hq_bdd⟩ hq_ext hq_norm
  have hpull : ymExpect4D G s β (cube4 M) (fun U ↦ q_g U * g U) =
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q_g U * G₀.indicator (fun W ↦ |Y W|) U) := by
    have hpt : (fun U ↦ q_g U * g U) =
        fun U ↦ lam * (q_g U * G₀.indicator (fun W ↦ |Y W|) U) := funext fun U ↦ by
      dsimp only [g]; ring
    rw [hpt]; exact ymExpect4D_const_mul G s β (cube4 M) _ _
  have hlog_le : Real.log Z_g ≤ C₀ := by linarith [hsat, hpull, hv]
  have hZg_le : Z_g ≤ Real.exp C₀ := by
    rw [← Real.exp_log hZg_pos]; exact Real.exp_le_exp.mpr hlog_le
  refine ⟨hZg_le, ?_⟩
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hint_ind : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
      G₀.indicator (fun W ↦ Real.exp (lam * |Y W|)) U) (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas.abs)).indicator hG₀_meas)
      (B := Real.exp (lam * max B 0)) fun U ↦ by
        by_cases hU : U ∈ G₀
        · rw [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ((hY_bdd U).trans (le_max_left B 0)) hlam.le)
        · rw [Set.indicator_of_notMem hU, abs_zero]; exact (Real.exp_pos _).le
  have hint_full : Integrable (fun U ↦ wilsonBoltzmann4D s β U * Real.exp (g U))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (Real.continuous_exp.measurable.comp hg_meas)
      (B := Real.exp (lam * max B 0)) fun U ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bdd U))
  have hle_Z : ymExpect4D G s β (cube4 M) (G₀.indicator fun U ↦ Real.exp (lam * |Y U|)) ≤ Z_g := by
    dsimp only [Z_g]
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right (integral_mono hint_ind hint_full fun U ↦ ?_) hZ_pos.le
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ G₀
    · simp only [g, Set.indicator_of_mem hU, le_rfl]
    · simp only [g, Set.indicator_of_notMem hU, mul_zero, Real.exp_zero, zero_le_one]
  exact hle_Z.trans hZg_le

/-- **TRDV2b (`ymExpect4D_kl_variational_of_exp_le`):**
    Exact converse Donsker–Varadhan MGF-to-variational direction on bare 4D Wilson `ymExpect4D`:
    if `ymExpect4D (exp (lam * G₀.indicator |Y|)) ≤ Real.exp C₀`, then EVERY measurable bounded
    non-negative density `q` with `ymExpect4D q = 1` satisfies
    `lam * ymExpect4D (q * G₀.indicator |Y|) ≤ C₀ + ymKL4D q`. -/
theorem ymExpect4D_kl_variational_of_exp_le
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀_meas : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_meas : Measurable Y)
    {B : ℝ} (hY_bdd : ∀ U, |Y U| ≤ B) {lam C₀ : ℝ}
    (hexp : ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U)) ≤ Real.exp C₀)
    {q : (Link4D (cube4 M) → G) → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {Mq : ℝ} (hq_bdd : ∀ U, q U ≤ Mq)
    (hq_norm : ymExpect4D G s β (cube4 M) q = 1) :
    lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
      C₀ + ymKL4D G s β M q := by
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hq_abs : ∀ U, |q U| ≤ Mq := fun U ↦ by rw [abs_of_nonneg (hq_nn U)]; exact hq_bdd U
  let a : (Link4D (cube4 M) → G) → ℝ := fun U ↦ lam * G₀.indicator (fun W ↦ |Y W|) U - C₀
  have ha_meas : Measurable a :=
    (measurable_const.mul (hY_meas.abs.indicator hG₀_meas)).sub measurable_const
  have ha_bdd : ∀ U, |a U| ≤ |lam| * max B 0 + |C₀| := fun U ↦ by
    dsimp only [a]
    calc |lam * G₀.indicator (fun W ↦ |Y W|) U - C₀|
        ≤ |lam * G₀.indicator (fun W ↦ |Y W|) U| + |C₀| := abs_sub _ _
      _ ≤ |lam| * max B 0 + |C₀| := by
          rw [abs_mul]; refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) _
          by_cases hU : U ∈ G₀
          · rw [Set.indicator_of_mem hU, abs_abs]; exact (hY_bdd U).trans (le_max_left B 0)
          · rw [Set.indicator_of_notMem hU, abs_zero]; exact le_max_right B 0
  have hint_L : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (a U * q U))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (ha_meas.mul hq_meas)
      (B := (|lam| * max B 0 + |C₀|) * max Mq 0) fun U ↦ by
        rw [abs_mul]
        exact mul_le_mul (ha_bdd U) ((hq_abs U).trans (le_max_left Mq 0)) (abs_nonneg _)
          (by positivity)
  have hint_kl : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (q U * Real.log (q U)))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (hq_meas.mul (Real.measurable_log.comp hq_meas))
      fun U ↦ abs_mul_log_le_one_add_sq (hq_nn U) (hq_bdd U)
  have hint_q := integrable_wB_mul_bounded hs β hq_meas hq_abs
  have hint_ea : Integrable (fun U ↦ wilsonBoltzmann4D s β U * Real.exp (a U))
      (linkHaar4D G (cube4 M)) :=
    integrable_wB_mul_bounded hs β (Real.continuous_exp.measurable.comp ha_meas)
      (B := Real.exp (|lam| * max B 0 + |C₀|)) fun U ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (ha_bdd U))
  have hint_R : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
      (q U * Real.log (q U) - q U + Real.exp (a U))) (linkHaar4D G (cube4 M)) := by
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (q U * Real.log (q U) - q U + Real.exp (a U))) =
        fun U ↦ (wilsonBoltzmann4D s β U * (q U * Real.log (q U)) -
          wilsonBoltzmann4D s β U * q U) + wilsonBoltzmann4D s β U * Real.exp (a U) :=
      funext fun _ ↦ by ring
    rw [hpt]; exact (hint_kl.sub hint_q).add hint_ea
  have hmono : ymExpect4D G s β (cube4 M) (fun U ↦ a U * q U) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U) - q U + Real.exp (a U)) := by
    unfold ymExpect4D
    exact div_le_div_of_nonneg_right
      (integral_mono hint_L hint_R fun U ↦
        mul_le_mul_of_nonneg_left (fenchel_young_exp_kl (a U) (hq_nn U))
          (wilsonBoltzmann4D_pos s β U).le)
      hZ_pos.le
  have hL_eq : ymExpect4D G s β (cube4 M) (fun U ↦ a U * q U) =
      lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) - C₀ := by
    have hint_qy : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        (q U * G₀.indicator (fun W ↦ |Y W|) U)) (linkHaar4D G (cube4 M)) :=
      integrable_wB_mul_bounded hs β (hq_meas.mul (hY_meas.abs.indicator hG₀_meas))
        (B := max Mq 0 * max B 0) fun U ↦ by
          rw [abs_mul]
          refine mul_le_mul ((hq_abs U).trans (le_max_left Mq 0)) ?_
            (abs_nonneg _) (le_max_right _ _)
          by_cases hU : U ∈ G₀
          · rw [Set.indicator_of_mem hU, abs_abs]; exact (hY_bdd U).trans (le_max_left B 0)
          · rw [Set.indicator_of_notMem hU, abs_zero]; exact le_max_right B 0
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (a U * q U)) =
        fun U ↦ lam * (wilsonBoltzmann4D s β U * (q U * G₀.indicator (fun W ↦ |Y W|) U)) -
          C₀ * (wilsonBoltzmann4D s β U * q U) := funext fun U ↦ by dsimp only [a]; ring
    unfold ymExpect4D
    rw [hpt, integral_sub (hint_qy.const_mul lam) (hint_q.const_mul C₀),
      integral_const_mul, integral_const_mul, sub_div, mul_div_assoc, mul_div_assoc]
    change lam * ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) -
      C₀ * ymExpect4D G s β (cube4 M) q = _
    rw [hq_norm, mul_one]
  have hR_eq : ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U) - q U + Real.exp (a U)) =
      ymKL4D G s β M q - 1 + Real.exp (-C₀) *
        ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U)) := by
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (q U * Real.log (q U) - q U + Real.exp (a U))) =
        fun U ↦ (wilsonBoltzmann4D s β U * (q U * Real.log (q U)) -
          wilsonBoltzmann4D s β U * q U) + wilsonBoltzmann4D s β U * Real.exp (a U) :=
      funext fun _ ↦ by ring
    have hea_eq : ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (a U)) =
        Real.exp (-C₀) * ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U)) := by
      have h1 : (fun U ↦ Real.exp (a U)) = fun U ↦ Real.exp (-C₀) *
          Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U) := funext fun U ↦ by
        dsimp only [a]; rw [sub_eq_add_neg, add_comm, Real.exp_add]
      rw [h1]; exact ymExpect4D_const_mul G s β (cube4 M) _ _
    unfold ymKL4D ymExpect4D
    rw [hpt, integral_add (hint_kl.sub hint_q) hint_ea, integral_sub hint_kl hint_q,
      add_div, sub_div]
    change ymKL4D G s β M q - ymExpect4D G s β (cube4 M) q +
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (a U)) = _
    rw [hq_norm, hea_eq]
  have hexp_mul : Real.exp (-C₀) * ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (lam * G₀.indicator (fun W ↦ |Y W|) U)) ≤ 1 := by
    calc _ ≤ Real.exp (-C₀) * Real.exp C₀ := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

end DonskerVaradhanDuality


/-! ## Section 3 (`TRDV3`): Automatic High-Entropy Cutoff, Direct `hoffB`, & Joint-Weibull MGF -/

section HighEntropyCutoffAndWeibull

variable {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
  [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
  [MeasurableSpace G_sc] [BorelSpace G_sc]

private lemma trdv3_highEntropy_auto_bound
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {G₀ : Set (Link4D (cube4 M) → G_sc)} (hG₀_meas : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G_sc) → ℝ} (hY_meas : Measurable Y)
    {B_raw c_low : ℝ} (hB_nn : 0 ≤ B_raw) (hc_low : 0 < c_low) (hY_bdd : ∀ U, |Y U| ≤ B_raw)
    {q : (Link4D (cube4 M) → G_sc) → ℝ} (hq_meas : Measurable q)
    (hq_nn : ∀ U, 0 ≤ q U) {Mq : ℝ} (hq_bdd : ∀ U, q U ≤ Mq)
    (hq_norm : ymExpect4D G_sc s β (cube4 M) q = 1)
    (hhigh : c_low * (R : ℝ) ^ 4 ≤ ymKL4D G_sc s β M q) :
    ymExpect4D G_sc s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
      (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 * (1 + ymKL4D G_sc s β M q) := by
  have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hq_abs : ∀ U, |q U| ≤ Mq := fun U ↦ by rw [abs_of_nonneg (hq_nn U)]; exact hq_bdd U
  have hint_L : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
      (q U * G₀.indicator (fun W ↦ |Y W|) U)) (linkHaar4D G_sc (cube4 M)) :=
    integrable_wB_mul_bounded hs β (hq_meas.mul (hY_meas.abs.indicator hG₀_meas))
      (B := max Mq 0 * B_raw) fun U ↦ by
        rw [abs_mul]
        refine mul_le_mul ((hq_abs U).trans (le_max_left Mq 0)) ?_ (abs_nonneg _) (le_max_right _ _)
        by_cases hU : U ∈ G₀
        · rw [Set.indicator_of_mem hU, abs_abs]; exact hY_bdd U
        · rw [Set.indicator_of_notMem hU, abs_zero]; exact hB_nn
  have hint_q := integrable_wB_mul_bounded hs β hq_meas hq_abs
  have hle_B : ymExpect4D G_sc s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
      B_raw := by
    have h1 : ymExpect4D G_sc s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
        B_raw * ymExpect4D G_sc s β (cube4 M) q := by
      unfold ymExpect4D
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      rw [← integral_const_mul]
      refine integral_mono hint_L (hint_q.const_mul B_raw) fun U ↦ ?_
      have h2 : q U * G₀.indicator (fun W ↦ |Y W|) U ≤ B_raw * q U := by
        by_cases hU : U ∈ G₀
        · rw [Set.indicator_of_mem hU, mul_comm B_raw]
          exact mul_le_mul_of_nonneg_left (hY_bdd U) (hq_nn U)
        · rw [Set.indicator_of_notMem hU, mul_zero]; exact mul_nonneg hB_nn (hq_nn U)
      exact (mul_le_mul_of_nonneg_left h2 (wilsonBoltzmann4D_pos s β U).le).trans_eq (by ring)
    rwa [hq_norm, mul_one] at h1
  have hkl_ge : 1 ≤ (c_low * (R : ℝ) ^ 4)⁻¹ * ymKL4D G_sc s β M q := by
    have hpos : 0 < c_low * (R : ℝ) ^ 4 := mul_pos hc_low (pow_pos hR_pos 4)
    have h1 := mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hpos.le)
    rwa [inv_mul_cancel₀ hpos.ne'] at h1
  have hid : B_raw * ((c_low * (R : ℝ) ^ 4)⁻¹ * ymKL4D G_sc s β M q) =
      (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 * ymKL4D G_sc s β M q := by
    rw [inv_pow]; field_simp [hc_low.ne', hR_pos.ne']
  have hnn : 0 ≤ (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 := by positivity
  calc ymExpect4D G_sc s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U)
      ≤ B_raw := hle_B
    _ ≤ B_raw * ((c_low * (R : ℝ) ^ 4)⁻¹ * ymKL4D G_sc s β M q) :=
        le_mul_of_one_le_right hB_nn hkl_ge
    _ = (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 * ymKL4D G_sc s β M q := hid
    _ ≤ (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 * (1 + ymKL4D G_sc s β M q) :=
        mul_le_mul_of_nonneg_left (by linarith) hnn

/-- **TRDV3a (`faithful_hoffB_of_lowEntropy_collar_bound`):**
    Combines `TRDV2a` with the unconditional automatic high-entropy cutoff (`c_low * R⁴ ≤ ymKL4D q`)
    to discharge `hmgf ≤ Real.exp 1`, `hann_uv`, AND quarter-box `(k!)²` `hoffB` on
    `faithfulRescaledCubeField F_sc` strictly from a **low-entropy** (`ymKL4D q < c_low * R⁴`)
    collar sensitivity bound + the large-field tail `hlf` (discharged for all 20 families by
    `Layer0 §28 SCHF`). -/
theorem faithful_hoffB_of_lowEntropy_collar_bound
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_low c_low C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hc_low : 0 < c_low)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hlow : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let M_m := twoLoopTorusSide M₁ K m
      ∀ (q : (Link4D (cube4 M_m) → G_sc) → ℝ),
        Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) q = 1 →
        ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q < c_low * (R : ℝ) ^ 4 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ q U * (G_good m R).indicator
            (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
          F_sc.c_R * C_low * ((R : ℝ)⁻¹) ^ 4 *
            (1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q))
    (hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_ann₀ := max 1 (max C_low (2 / (F_sc.c_R * c_low)))
    let C_ann := Real.exp 1 * C_ann₀
    let C₀_F := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_ann ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ^ k) ≤
          (F_sc.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  intro C_ann₀ C_ann C₀_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1; rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs_s : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1; rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep g
  have hC₀_ge1 : 1 ≤ C_ann₀ := le_max_left 1 _
  have he1 : 1 ≤ Real.exp 1 := (by norm_num : (1 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
  have hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
    filter_upwards [hlow] with m hm_low R hR1 hRa
    set M_m := twoLoopTorusSide M₁ K m
    have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hX_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m) (M := M_m) (R := R)
      (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0
    have hB_plaq : ∀ U : Link4D (cube4 M_m) → G_sc, |plaqCubeCellField F_sc.wilsonPlaq 0 U| ≤ 1 :=
      fun U ↦ abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0 U
    have hX_bdd : ∀ U : Link4D (cube4 M_m) → G_sc,
        |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
          (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤ 2 := fun U ↦ by
      have hb := (abs_annulusCondCentred_le_of_goodEvent G_sc hs_cont (β_sc m) M_m R 0
        (plaqCubeCellField F_sc.wilsonPlaq) (fun z ↦ continuous_plaqCubeCellField hs_cont z)
        (fun x v W ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x v W) zero_le_one hB_plaq).1 U
      linarith
    have hlam_pos : 0 < (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 := by
      have h1 : 0 < F_sc.c_R * C_ann₀ := mul_pos hcR (by linarith)
      positivity
    refine (ymExpect4D_indicator_exp_le_of_kl_variational hs_cont (β_sc m)
      (P := fun _ ↦ False) (hG_meas m R) hX_cont.measurable hX_bdd
      (fun U₁ U₂ hU ↦ by have : U₁ = U₂ := funext fun e ↦ hU e id; rw [this])
      (fun U₁ U₂ hU ↦ by have : U₁ = U₂ := funext fun e ↦ hU e id; rw [this])
      hlam_pos ?_).2
    intro q hq_meas hq_pos ⟨Mq, hq_bdd⟩ _ hq_norm
    have hkl_nn : 0 ≤ ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q :=
      ymKL4D_nonneg hs_cont (β_sc m) hq_meas (fun U ↦ (hq_pos U).le) hq_bdd hq_norm
    have hbound : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ q U * (G_good m R).indicator
          (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
        F_sc.c_R * C_ann₀ * ((R : ℝ)⁻¹) ^ 4 *
          (1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q) := by
      by_cases hlt : ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q < c_low * (R : ℝ) ^ 4
      · have h1 := hm_low R hR1 hRa q hq_meas hq_pos ⟨Mq, hq_bdd⟩ hq_norm hlt
        have hC_le : C_low ≤ C_ann₀ := (le_max_left _ _).trans (le_max_right 1 _)
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le hcR.le)
            (by positivity : (0 : ℝ) ≤ ((R : ℝ)⁻¹) ^ 4))
          (by linarith : 0 ≤ 1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q)
        exact h1.trans hm
      · push Not at hlt
        have h1 := trdv3_highEntropy_auto_bound hs_cont (β_sc m) hR1 (hG_meas m R)
          hX_cont.measurable zero_le_two hc_low hX_bdd hq_meas (fun U ↦ (hq_pos U).le)
          hq_bdd hq_norm hlt
        have hC_le : 2 / (F_sc.c_R * c_low) ≤ C_ann₀ :=
          (le_max_right _ _).trans (le_max_right 1 _)
        have hcoef : 2 / c_low ≤ F_sc.c_R * C_ann₀ := by
          have hm := mul_le_mul_of_nonneg_left hC_le hcR.le
          have hid : F_sc.c_R * (2 / (F_sc.c_R * c_low)) = 2 / c_low := by
            field_simp [hcR.ne', hc_low.ne']
          linarith
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ ((R : ℝ)⁻¹) ^ 4))
          (by linarith : 0 ≤ 1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q)
        exact h1.trans hm
    have hmul := mul_le_mul_of_nonneg_left hbound hlam_pos.le
    have hcan : ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        (F_sc.c_R * C_ann₀ * ((R : ℝ)⁻¹) ^ 4 *
          (1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q)) =
        1 + ymKL4D G_sc F_sc.wilsonPlaq (β_sc m) M_m q := by
      have hden : F_sc.c_R * C_ann₀ ≠ 0 := (mul_pos hcR (by linarith)).ne'
      rw [inv_pow]; field_simp [hden, hR_pos.ne']
    linarith
  have _ : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G_sc hs_cont habs_s hs1_pos
    (twoLoopTorusSide M₁ K) hcR hC₀_ge1 he1 (twoLoopSpacing ℓ_conf M₁) β_sc G_good hG_meas
    hmgf hlf
  have hoff := faithful_hoffB_of_subexp_annulus_and_largeField F_sc hℓ hC₀_ge1 he1
    huv_pos huv_le1 hK_top β_sc G_good hG_meas hmgf hlf
  exact ⟨hann.1, hann.2, hoff.1, hoff.2.2⟩

/-- **TRDV3b (`ymExpect4D_jointWeibull_mgf_of_additive_kl_bound`):**
    Directly discharges the joint sum-of-Weibulls MGF `ymExpect4D (G₀.indicator (exp (∑ i, W i))) ≤
    (Real.exp C₀) ^ k` consumed by `WJMC1` / `OWHS2` (`#406` `[W1-3]`/`[W1-4]` multi-channel cure)
    on bare 4D Wilson `linkHaar4D` from the additive KL variational bound
    `ymExpect4D (q * G₀.indicator (∑ i, W i)) ≤ k * C₀ + ymKL4D q` over positive densities `q`. -/
theorem ymExpect4D_jointWeibull_mgf_of_additive_kl_bound
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) {M k : ℕ} [NeZero M]
    {G₀ : Set (Link4D (cube4 M) → G_sc)} (hG₀_meas : MeasurableSet G₀)
    (W : Fin k → (Link4D (cube4 M) → G_sc) → ℝ)
    (hW_meas : ∀ i : Fin k, Measurable (W i))
    (hW_nn : ∀ (i : Fin k) (U : Link4D (cube4 M) → G_sc), 0 ≤ W i U)
    {B_W : ℝ} (hW_bdd : ∀ (i : Fin k) (U : Link4D (cube4 M) → G_sc), W i U ≤ B_W)
    (C₀ : ℝ)
    (hadd : ∀ (q : (Link4D (cube4 M) → G_sc) → ℝ),
      Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
      ymExpect4D G_sc s β (cube4 M) q = 1 →
      ymExpect4D G_sc s β (cube4 M)
        (fun U ↦ q U * G₀.indicator (fun U' ↦ ∑ i : Fin k, W i U') U) ≤
        (k : ℝ) * C₀ + ymKL4D G_sc s β M q) :
    ymExpect4D G_sc s β (cube4 M)
      (G₀.indicator fun U ↦ Real.exp (∑ i : Fin k, W i U)) ≤ (Real.exp C₀) ^ k := by
  let S : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ ∑ i : Fin k, W i U
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ ↦ hW_meas i
  have hS_nn : ∀ U, 0 ≤ S U := fun U ↦ Finset.sum_nonneg fun i _ ↦ hW_nn i U
  have hS_bdd : ∀ U, |S U| ≤ (k : ℝ) * max B_W 0 := fun U ↦ by
    rw [abs_of_nonneg (hS_nn U)]
    calc ∑ i : Fin k, W i U ≤ ∑ _i : Fin k, max B_W 0 :=
          Finset.sum_le_sum fun i _ ↦ (hW_bdd i U).trans (le_max_left B_W 0)
      _ = (k : ℝ) * max B_W 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmgf := (ymExpect4D_indicator_exp_le_of_kl_variational hs β (P := fun _ ↦ False)
    hG₀_meas hS_meas hS_bdd
    (fun U₁ U₂ hU ↦ by have : U₁ = U₂ := funext fun e ↦ hU e id; rw [this])
    (fun U₁ U₂ hU ↦ by have : U₁ = U₂ := funext fun e ↦ hU e id; rw [this])
    (lam := 1) (C₀ := (k : ℝ) * C₀) zero_lt_one fun q hq_m hq_p hq_b _ hq_n ↦ by
      rw [one_mul]
      have hrew : (fun U ↦ q U * G₀.indicator (fun U' ↦ |S U'|) U) =
          fun U ↦ q U * G₀.indicator (fun U' ↦ S U') U := funext fun U ↦ by
        by_cases hU : U ∈ G₀
        · simp only [Set.indicator_of_mem hU, abs_of_nonneg (hS_nn U)]
        · simp only [Set.indicator_of_notMem hU]
      rw [hrew]; exact hadd q hq_m hq_p hq_b hq_n).2
  have hrew2 : (G₀.indicator fun U ↦ Real.exp (1 * |S U|)) =
      G₀.indicator fun U ↦ Real.exp (∑ i : Fin k, W i U) := funext fun U ↦ by
    by_cases hU : U ∈ G₀
    · simp only [Set.indicator_of_mem hU, one_mul, abs_of_nonneg (hS_nn U), S]
    · simp only [Set.indicator_of_notMem hU]
  rw [hrew2, Real.exp_nat_mul] at hmgf
  exact hmgf

end HighEntropyCutoffAndWeibull


/-! ## Section 4 (`TRDV4`): `SU(2)` Gibbs Saturation, Non-Convex Lift, & Negative-KL Foils -/

section SU2TRDVFoils

/-- **TRDV4 (`su2_trdv_gibbs_saturation_and_nonconvex_interior_foils`):**
    Concrete zero-open-hypothesis controls on bare 4D Wilson `SU2Group` (`cube4 4`, `β = 2`):
    1. **Exact Gibbs Saturation & Zero-Interior-Entropy Lift on `P₀ e := (e.1 = 0)`:** for
       `f U := plaqCubeCellField s 0 U`, the tilted exterior-invariant Gibbs density
       `q*(U) := exp(predCondExpect P₀ f U) / Z_*` satisfies `ymExpect4D q* = 1`, exact tower
       saturation `ymKL4D q* = ymExpect4D (q* * f) - Real.log Z_*`, and exact zero-interior-entropy
       equality with the exterior marginal KL integral;
    2. **Arbitrary Non-Convex Interior Perturbation Invariance (`Suite 96 KAT 96.2`):** for ANY
       continuous interior potential `V_rough : (Subtype P₀ → SU2Group) → ℝ` (including non-convex
       double-well rough islands!) and ANY continuous `P₀`-exterior-invariant `q ≥ 0`, the joint
       Boltzmann-tilted relative entropy equals the exterior marginal relative entropy identically;
    3. **Sharp Unnormalized Negative-KL Foil:** `q_half := fun _ ↦ 1 / 2` has
       `ymKL4D SU2Group s 2 4 q_half = (1 / 2) * Real.log (1 / 2) < 0`, certifying that
       normalization `ymExpect4D q = 1` is non-vacuously required for `ymKL4D_nonneg`. -/
theorem su2_trdv_gibbs_saturation_and_nonconvex_interior_foils :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let P₀ : Link4D (cube4 4) → Prop := fun e ↦ e.1 = 0
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 4) ↦ SU2Group) P₀
    let μ_out : Measure ({e : Link4D (cube4 4) // ¬ P₀ e} → SU2Group) :=
      Measure.pi fun _ ↦ probHaar SU2Group
    let liftOut : ({e : Link4D (cube4 4) // ¬ P₀ e} → SU2Group) → (Link4D (cube4 4) → SU2Group) :=
      fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
    let f : (Link4D (cube4 4) → SU2Group) → ℝ := plaqCubeCellField s 0
    let g : (Link4D (cube4 4) → SU2Group) → ℝ := predCondExpect SU2Group s 2 4 P₀ f
    let Z_g : ℝ := ymExpect4D SU2Group s 2 (cube4 4) (fun U ↦ Real.exp (g U))
    let q_g : (Link4D (cube4 4) → SU2Group) → ℝ := fun U ↦ Real.exp (g U) / Z_g
    (0 < Z_g ∧
      ymExpect4D SU2Group s 2 (cube4 4) q_g = 1 ∧
      ymKL4D SU2Group s 2 4 q_g = ymExpect4D SU2Group s 2 (cube4 4) (fun U ↦ q_g U * f U) -
        Real.log Z_g ∧
      ymKL4D SU2Group s 2 4 q_g =
        (∫ w_out, (q_g (liftOut w_out) * Real.log (q_g (liftOut w_out))) *
          (∫ u_in : Subtype P₀ → SU2Group,
            wilsonBoltzmann4D s 2 (predPatchLinks 4 P₀ u_in (liftOut w_out))
              ∂(predLinkHaar SU2Group 4 P₀)) ∂μ_out) /
        wilsonPartition4D SU2Group s 2 (cube4 4)) ∧
    (∀ (V_rough : (Subtype P₀ → SU2Group) → ℝ), Continuous V_rough →
      ∀ (q : (Link4D (cube4 4) → SU2Group) → ℝ), Continuous q →
        (∀ U₁ U₂, (∀ e, ¬ P₀ e → U₁ e = U₂ e) → q U₁ = q U₂) →
        (∫ p : (Subtype P₀ → SU2Group) × ({e : Link4D (cube4 4) // ¬ P₀ e} → SU2Group),
          (wilsonBoltzmann4D s 2 (me.symm p) * Real.exp (V_rough p.1)) *
            (q (me.symm p) * Real.log (q (me.symm p))) ∂((predLinkHaar SU2Group 4 P₀).prod μ_out)) =
        ∫ w_out, (q (liftOut w_out) * Real.log (q (liftOut w_out))) *
          (∫ u_in : Subtype P₀ → SU2Group,
            wilsonBoltzmann4D s 2 (predPatchLinks 4 P₀ u_in (liftOut w_out)) *
              Real.exp (V_rough u_in) ∂(predLinkHaar SU2Group 4 P₀)) ∂μ_out) ∧
    (ymKL4D SU2Group s 2 4 (fun _ ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) ∧
      ymKL4D SU2Group s 2 4 (fun _ ↦ (1 / 2 : ℝ)) < 0) := by
  intro s P₀ me μ_out liftOut f g Z_g q_g
  have hs : Continuous s := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hf_cont : Continuous f := continuous_plaqCubeCellField hs 0
  have hg_cont : Continuous g := continuous_predCondExpect hs 2 P₀ hf_cont
  obtain ⟨Bg, hBg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_bdd : ∀ U, |g U| ≤ Bg := fun U ↦ by
    rw [← Real.norm_eq_abs]; exact hBg U (Set.mem_univ U)
  obtain ⟨hZg_pos, hq_pos, hq_bdd, hq_norm, hsat⟩ :=
    trdv2_gibbs_saturation hs 2 hg_cont.measurable hg_bdd
  have hq_meas : Measurable q_g :=
    (Real.continuous_exp.measurable.comp hg_cont.measurable).div_const Z_g
  have hq_ext : ∀ U₁ U₂ : Link4D (cube4 4) → SU2Group,
      (∀ e : Link4D (cube4 4), ¬ P₀ e → U₁ e = U₂ e) → q_g U₁ = q_g U₂ := fun U₁ U₂ hU ↦ by
    have hg_eq : g U₁ = g U₂ := by
      have hp : ∀ u_in : Subtype P₀ → SU2Group,
          predPatchLinks 4 P₀ u_in U₁ = predPatchLinks 4 P₀ u_in U₂ := fun u_in ↦ by
        funext e; by_cases he : P₀ e
        · simp only [predPatchLinks, he, ↓reduceDIte]
        · simp only [predPatchLinks, he, ↓reduceDIte, hU e he]
      dsimp only [g]; unfold predCondExpect predCondPartition; simp_rw [hp]
    dsimp only [q_g]; rw [hg_eq]
  have hlift := ymKL4D_eq_of_extInvariant_lift hs 2 P₀ hq_meas (fun U ↦ (hq_pos U).le) hq_bdd
    hq_ext hf_cont
  refine ⟨⟨hZg_pos, hq_norm, by rw [hsat, hlift.2], hlift.1⟩, ?_, ?_⟩
  · -- Part 2: Arbitrary non-convex interior perturbation V_rough:
    intro V_rough hV_cont q hq_cont hq_ext_q
    obtain ⟨_, hsymm_cont, hme_patch⟩ := trdv1_pred_fubini_setup (G := SU2Group) P₀
    have : IsProbabilityMeasure (predLinkHaar SU2Group 4 P₀) := by
      unfold predLinkHaar; infer_instance
    have : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
    have hB_cont := continuous_wilsonBoltzmann4D SU2Group (N := cube4 4) hs 2
    obtain ⟨MB, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
    obtain ⟨MV, hMV⟩ := isCompact_univ.exists_bound_of_continuousOn hV_cont.continuousOn
    obtain ⟨Bq, hBq⟩ := isCompact_univ.exists_bound_of_continuousOn hq_cont.continuousOn
    have hqlog_meas : Measurable (fun U ↦ q U * Real.log (q U)) :=
      hq_cont.measurable.mul (Real.measurable_log.comp hq_cont.measurable)
    have hint_all : Integrable (fun p : (Subtype P₀ → SU2Group) ×
        ({e : Link4D (cube4 4) // ¬ P₀ e} → SU2Group) ↦
          (wilsonBoltzmann4D s 2 (me.symm p) * Real.exp (V_rough p.1)) *
            (q (me.symm p) * Real.log (q (me.symm p))))
        ((predLinkHaar SU2Group 4 P₀).prod μ_out) := by
      refine Integrable.mono'
        (integrable_const (max MB 0 * Real.exp (max MV 0) * (1 + max Bq 0 ^ 2)))
        ((((hB_cont.comp hsymm_cont).measurable.mul
          (Real.continuous_exp.measurable.comp (hV_cont.measurable.comp measurable_fst))).mul
          (hqlog_meas.comp hsymm_cont.measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
        Real.norm_eq_abs (q _ * _)]
      have hV_le : Real.exp (V_rough p.1) ≤ Real.exp (max MV 0) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans
          ((by rw [← Real.norm_eq_abs]; exact hMV p.1 (Set.mem_univ _)).trans (le_max_left _ _)))
      have hql_le : |q (me.symm p) * Real.log (q (me.symm p))| ≤ 1 + max Bq 0 ^ 2 := by
        have hq_le : |q (me.symm p)| ≤ max Bq 0 :=
          (by rw [← Real.norm_eq_abs]; exact hBq _ (Set.mem_univ _)).trans (le_max_left _ _)
        have hrew : |q (me.symm p) * Real.log (q (me.symm p))| =
            ||q (me.symm p)| * Real.log |q (me.symm p)|| := by
          rw [abs_mul, abs_mul, abs_abs, Real.log_abs]
        rw [hrew]
        exact abs_mul_log_le_one_add_sq (abs_nonneg _) hq_le
      exact mul_le_mul
        (mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
          hV_le (Real.exp_pos _).le (le_max_right _ _))
        hql_le (abs_nonneg _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    rw [MeasureTheory.integral_prod_symm _ hint_all]
    refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
    dsimp only
    have hq_indep : ∀ u_in : Subtype P₀ → SU2Group, q (me.symm (u_in, w_out)) = q (liftOut w_out) :=
      fun u_in ↦ hq_ext_q _ _ fun e he ↦ by rw [hme_patch]; simp [predPatchLinks, he]
    have hpt : ∀ u_in : Subtype P₀ → SU2Group,
        (wilsonBoltzmann4D s 2 (me.symm (u_in, w_out)) * Real.exp (V_rough u_in)) *
            (q (me.symm (u_in, w_out)) * Real.log (q (me.symm (u_in, w_out)))) =
          (q (liftOut w_out) * Real.log (q (liftOut w_out))) *
            (wilsonBoltzmann4D s 2 (predPatchLinks 4 P₀ u_in (liftOut w_out)) *
              Real.exp (V_rough u_in)) := fun u_in ↦ by
      rw [hq_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  · -- Part 3: Sharp unnormalized negative-KL foil `q ≡ 1 / 2`:
    have heq : ymKL4D SU2Group s 2 4 (fun _ ↦ (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) := by
      unfold ymKL4D
      exact WilsonTimeSymmetries4D.ymExpect4D_const SU2Group hs 2 (cube4 4) _
    have hneg : (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    exact ⟨heq, heq ▸ hneg⟩

end SU2TRDVFoils

end

end Aperanton.DonskerVaradhanZeroInteriorEntropyLift4D
