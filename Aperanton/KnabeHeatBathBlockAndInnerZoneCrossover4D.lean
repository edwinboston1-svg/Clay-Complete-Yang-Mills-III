/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.QuotientDatumLabelGuard4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Knabe Heat-Bath Block Criteria, `IZ-COMM` Inner-Zone Floor, and 4D Crossover Reductions (`KHIC`)

Implements Section 38 (`KHIC1`–`KHIC4`) of
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`:

1. **`KHIC1` (`NonInteractingPair`, `gibbsFluctProj`, `patchUpdate`, `condExpSub`,
   `gibbsFluctProj_comm_and_inner_nonneg`, `patch_operatorSq_of_frozenBoundary_poincare`,
   `knabe_heatBath_poincare_of_operatorSq`, `knabe_exactOverlap_poincare`,
   `knabe_variableOverlap_poincare`):**
   Exact Knabe (1988) / Martinelli–Olivieri (1994) finite-patch heat-bath operator-square and
   Poincaré criteria on `G^S` (`Campaign §69.73`).
2. **`KHIC2` (`izCommEnergy`, `izCommFloor`, `simpleLie_izComm_groundState_floor`,
   `abelian_izComm_infimum_zero_and_central_zeroGap`):**
   `Campaign §69.71` Theorem `IZ-COMM` two-matrix commutator Schrödinger ground-state floor `> 0`
   on every compact connected simple Lie group vs abelian `U(1)` / `T^r` (`inf = 0`) and
   central-boson `U(2)` zero orthogonal excitation gap falsifiers.
3. **`KHIC3` (`twistedPlaneConfig4D`, `twistedPlaneConfig4D_holonomy_and_no_flat_lift`,
   `so3_and_chiralSpin4k_falsifiers_vs_simplyConnected_faithful`):**
   Exact `'t Hooft` `w_2 ≠ 0` twisted flat-bundle obstruction on `T^4` separating
   `[SimplyConnectedSpace G]` + injective `FaithfulGaugeCarrier G d` from `SONGroup 3`
   (`so3Relabelled.quotientDatum.pi1Order = 1`, `-16 β L^2` lift penalty) and non-injective chiral
   `Spin(4k)`.
4. **`KHIC4` (`rp_kernel_unitaryChar_nonneg`, `pinned_classFunction_centerOdd_and_casimir_bounds`,
   `dressedCubePatch4D`, `knabe_dressedCutMid_poincare_of_patch_gap`,
   `exists_exitSide_for_knabe_gap`, `faithfulFormB_of_generalRangeExit_and_knabe_gap`):**
   `Reading Log §§50.3, 52.2` reflection-positive class-function positivity and center-odd /
   Casimir bounds (`1 - Z(-1)/Z(1) = 2 h_odd`, `h_odd + (8/3) a_even ≤ κ`), plus the all-torus
   range-`r₀` (`r₀ = 417`) Knabe-to-Form-B reduction from a single finite-`m⁴`-patch
   frozen-boundary Poincaré gap `Γ_m`.

## What this file does not prove

In `KHIC4`, `faithfulFormB_of_generalRangeExit_and_knabe_gap` takes the general-`B_Φ` `m`-step
`blockAlong` exit decomposition `T_exit` and the single finite-`m_patch⁴`-patch frozen-boundary
heat-bath Poincaré bound `Γ_m > 4 * r₀ * (4 * (r₀ + 1) ^ 8) / m_patch` as explicit hypotheses.
Discharging that finite-patch crossover Poincaré bound at `β_eff ∈ [betaUVFloor G L, β_target]`
and unconditional `m`-step curved polymer closure are not proved here; `(UNB)` and the
four-dimensional continuum Yang–Mills mass gap remain open.
-/

set_option autoImplicit false

namespace Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

section KHIC1Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.CutSlabHeatBathCrossover4D

noncomputable section

/-! ## Section 1 (`KHIC1`): Exact Knabe–Martinelli–Olivieri Finite-Patch Heat-Bath Criteria -/

/-- Multiplicative conditional independence of two distinct coordinates `s ≠ t` under weight `W`:
    `W(ω[s ↦ x, t ↦ y]) * W(ω) = W(ω[s ↦ x]) * W(ω[t ↦ y])`. -/
def NonInteractingPair {S G : Type*} [DecidableEq S] (W : (S → G) → ℝ) (s t : S) : Prop :=
  s ≠ t ∧ ∀ (ω : S → G) (x y : G),
    W (Function.update (Function.update ω s x) t y) * W ω =
      W (Function.update ω s x) * W (Function.update ω t y)

/-- Single-coordinate heat-bath fluctuation projection `(I - E_s) f` in `L²(gibbs μ W)`. -/
def gibbsFluctProj {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (W : (S → G) → ℝ) (s : S)
    (f : (S → G) → ℝ) (ω : S → G) : ℝ :=
  f ω - Measure.condExp μ W s f ω

/-- Replaces coordinates inside `B : Finset S` by `τ : B → G` while holding `S \ B` at `ω`. -/
def patchUpdate {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) (s : S) : G :=
  if hs : s ∈ B then τ ⟨s, hs⟩ else ω s

/-- Subset conditional Gibbs expectation `E_W[f | ω_{S \ B}]` over `B → G`. -/
def condExpSub {S : Type*} [DecidableEq S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) (W : (S → G) → ℝ) (B : Finset S)
    (f : (S → G) → ℝ) (ω : S → G) : ℝ :=
  (∫ τ : B → G, W (patchUpdate ω τ) * f (patchUpdate ω τ) ∂(Measure.conf μ)) /
    ∫ τ : B → G, W (patchUpdate ω τ) ∂(Measure.conf μ)

private lemma nonInteractingPair_symm {S G : Type*} [DecidableEq S]
    {W : (S → G) → ℝ} {s t : S} (h : NonInteractingPair W s t) :
    NonInteractingPair W t s := by
  refine ⟨h.1.symm, fun ω y x ↦ ?_⟩
  rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm (W (Function.update ω s x))]

private lemma cond_update_of_nonInteracting {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {s t : S} (hni : NonInteractingPair W s t) (ω : S → G) (y x : G) :
    Measure.cond μ W s (Function.update ω t y) x = Measure.cond μ W s ω x := by
  let _ : Fintype S := Fintype.ofFinite S
  have hWpos : 0 < W ω := hW.pos ω
  have hWypos : 0 < W (Function.update ω t y) := hW.pos (Function.update ω t y)
  have hnum : W (Function.update (Function.update ω t y) s x) =
      W (Function.update ω s x) * (W (Function.update ω t y) / W ω) := by
    rw [Function.update_comm hni.1.symm y x ω, ← mul_div_assoc, eq_div_iff hWpos.ne']
    exact hni.2 ω x y
  have hz : Measure.zsite μ W s (Function.update ω t y) =
      Measure.zsite μ W s ω * (W (Function.update ω t y) / W ω) := by
    unfold Measure.zsite
    have hpt : (fun x' : G ↦ W (Function.update (Function.update ω t y) s x')) =
        fun x' : G ↦ W (Function.update ω s x') * (W (Function.update ω t y) / W ω) := by
      funext x'
      rw [Function.update_comm hni.1.symm y x' ω, ← mul_div_assoc, eq_div_iff hWpos.ne']
      exact hni.2 ω x' y
    rw [hpt, MeasureTheory.integral_mul_const]
  unfold Measure.cond
  rw [hnum, hz]
  exact mul_div_mul_right _ _ (div_pos hWypos hWpos).ne'

private lemma condExp_sub_local {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ f ω' - g ω') ω =
      Measure.condExp μ W s f ω - Measure.condExp μ W s g ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hif : Integrable (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
  have hig : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
  have hpt : (fun x ↦ Measure.cond μ W s ω x *
      (f (Function.update ω s x) - g (Function.update ω s x))) =
      fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x) -
        Measure.cond μ W s ω x * g (Function.update ω s x) := by
    funext x; ring
  rw [hpt, MeasureTheory.integral_sub hif hig]

private lemma condExp_add_local {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ f ω' + g ω') ω =
      Measure.condExp μ W s f ω + Measure.condExp μ W s g ω := by
  have hng : Measure.Obs (fun ω' ↦ -g ω') Kg :=
    ⟨hg.meas.neg, fun ω' ↦ by rw [abs_neg]; exact hg.bd ω'⟩
  have h1 := condExp_sub_local μ hW s hf hng ω
  have h2 := condExp_sub_local μ hW s (obs_const (S := S) (G := G) 0) hg ω
  have h0 : Measure.condExp μ W s (fun _ ↦ (0 : ℝ)) ω = 0 := by
    unfold Measure.condExp; simp
  rw [h0] at h2
  simp only [sub_neg_eq_add, zero_sub] at h1 h2
  linarith

private lemma condExp_smul_local {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (s : S) (c : ℝ) (f : (S → G) → ℝ) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ c * f ω') ω =
      c * Measure.condExp μ W s f ω := by
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W s ω x * (c * f (Function.update ω s x))) =
      fun x ↦ c * (Measure.cond μ W s ω x * f (Function.update ω s x)) := by
    funext x; ring
  rw [hpt, MeasureTheory.integral_const_mul]

private lemma obs_gibbsFluctProj {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (gibbsFluctProj μ W s f) (Kf + Kf) := by
  let _ : Fintype S := Fintype.ofFinite S
  exact obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)

private lemma gibbsFluctProj_self_adj {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) ∧
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have hc := gibbs_condExp_mul_eq μ hW s hf hg
  have hL : (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      fun ω ↦ f ω * g ω - Measure.condExp μ W s f ω * g ω := by
    funext ω; unfold gibbsFluctProj; ring
  have hR : (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) =
      fun ω ↦ f ω * g ω - f ω * Measure.condExp μ W s g ω := by
    funext ω; unfold gibbsFluctProj; ring
  have hM : (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) =
      fun ω ↦ (f ω * g ω - Measure.condExp μ W s f ω * g ω) -
        (f ω * Measure.condExp μ W s g ω -
          Measure.condExp μ W s f ω * Measure.condExp μ W s g ω) := by
    funext ω; unfold gibbsFluctProj; ring
  have h1 : Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) := by
    rw [hL, hR, Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hf hcg), hc.2]
  have h2 : Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) := by
    rw [hL, hM,
      Measure.gibbs_sub (μ := μ) hW (obs_sub (obs_mul hf hg) (obs_mul hcf hg))
        (obs_sub (obs_mul hf hcg) (obs_mul hcf hcg)),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hcg) (obs_mul hcf hcg),
      ← hc.2, hc.1, sub_self, sub_zero]
  exact ⟨h1, h2⟩

/-- **KHIC1a (`gibbsFluctProj_comm_and_inner_nonneg`):**
    Whenever `NonInteractingPair W s t` holds, `Measure.condExp μ W s` and `Measure.condExp μ W t`
    commute pointwise, `gibbsFluctProj μ W s` and `gibbsFluctProj μ W t` commute pointwise, and
    their `L²(gibbs μ W)` inner product equals `‖P_s P_t f‖² ≥ 0`. -/
theorem gibbsFluctProj_comm_and_inner_nonneg
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {s t : S} (hni : NonInteractingPair W s t)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    (∀ ω : S → G,
      Measure.condExp μ W s (Measure.condExp μ W t f) ω =
        Measure.condExp μ W t (Measure.condExp μ W s f) ω) ∧
    (∀ ω : S → G,
      gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω =
        gibbsFluctProj μ W t (gibbsFluctProj μ W s f) ω) ∧
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W t f ω) =
      Measure.gibbs μ W
        (fun ω ↦ (gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω) ^ 2) := by
  have hcomm_ce : ∀ ω : S → G,
      Measure.condExp μ W s (Measure.condExp μ W t f) ω =
        Measure.condExp μ W t (Measure.condExp μ W s f) ω := by
    intro ω
    unfold Measure.condExp
    have hcs_indep : ∀ x y : G,
        Measure.cond μ W t (Function.update ω s x) y = Measure.cond μ W t ω y :=
      fun x y ↦ cond_update_of_nonInteracting μ hW (nonInteractingPair_symm hni) ω x y
    have hct_indep : ∀ y x : G,
        Measure.cond μ W s (Function.update ω t y) x = Measure.cond μ W s ω x :=
      fun y x ↦ cond_update_of_nonInteracting μ hW hni ω y x
    have hL : (∫ x, Measure.cond μ W s ω x *
        (∫ y, Measure.cond μ W t (Function.update ω s x) y *
          f (Function.update (Function.update ω s x) t y) ∂μ) ∂μ) =
        ∫ x, ∫ y, Measure.cond μ W s ω x * Measure.cond μ W t ω y *
          f (Function.update (Function.update ω s x) t y) ∂μ ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hcs_indep x y]
      ring
    have hR : (∫ y, Measure.cond μ W t ω y *
        (∫ x, Measure.cond μ W s (Function.update ω t y) x *
          f (Function.update (Function.update ω t y) s x) ∂μ) ∂μ) =
        ∫ y, ∫ x, Measure.cond μ W s ω x * Measure.cond μ W t ω y *
          f (Function.update (Function.update ω s x) t y) ∂μ ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hct_indep y x, Function.update_comm hni.1.symm y x ω]
      ring
    rw [hL, hR]
    let Φ : G × G → ℝ := fun p ↦
      Measure.cond μ W s ω p.1 * Measure.cond μ W t ω p.2 *
        f (Function.update (Function.update ω s p.1) t p.2)
    have hupd_meas : Measurable (fun p : G × G ↦
        Function.update (Function.update ω s p.1) t p.2) := by
      rw [measurable_pi_iff]
      intro r
      by_cases hrt : r = t
      · subst hrt
        have hpt : (fun p : G × G ↦ Function.update (Function.update ω s p.1) r p.2 r) =
            Prod.snd := by funext p; simp
        rw [hpt]; exact measurable_snd
      · by_cases hrs : r = s
        · subst hrs
          have hpt : (fun p : G × G ↦ Function.update (Function.update ω r p.1) t p.2 r) =
              Prod.fst := by
            funext p; rw [Function.update_of_ne hrt, Function.update_self]
          rw [hpt]; exact measurable_fst
        · have hpt : (fun p : G × G ↦ Function.update (Function.update ω s p.1) t p.2 r) =
              fun _ ↦ ω r := by
            funext p; rw [Function.update_of_ne hrt, Function.update_of_ne hrs]
          rw [hpt]; exact measurable_const
    have hprod_int : Integrable (fun p : G × G ↦
        Measure.cond μ W s ω p.1 * Measure.cond μ W t ω p.2) (μ.prod μ) :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_prod
        (Measure.cond_integrable (μ := μ) hW t ω)
    have hΦ_int : Integrable Φ (μ.prod μ) :=
      hprod_int.mul_bdd (hf.meas.comp hupd_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
    exact MeasureTheory.integral_integral_swap hΦ_int
  have hcomm_fp : ∀ ω : S → G,
      gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω =
        gibbsFluctProj μ W t (gibbsFluctProj μ W s f) ω := by
    intro ω
    have hct := Measure.condExp_obs (μ := μ) hW t hf
    have hcs := Measure.condExp_obs (μ := μ) hW s hf
    unfold gibbsFluctProj
    rw [condExp_sub_local μ hW s hf hct ω, condExp_sub_local μ hW t hf hcs ω, hcomm_ce ω]
    ring
  refine ⟨hcomm_ce, hcomm_fp, ?_⟩
  have hPt := obs_gibbsFluctProj μ hW t hf
  have hPs := obs_gibbsFluctProj μ hW s hf
  have hstep1 := (gibbsFluctProj_self_adj μ hW s hf hPt).2
  have hstep2 : (fun ω ↦ gibbsFluctProj μ W s f ω *
      gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω) =
      fun ω ↦ gibbsFluctProj μ W s f ω *
        gibbsFluctProj μ W t (gibbsFluctProj μ W s f) ω := by
    funext ω; rw [hcomm_fp ω]
  have hstep3 := (gibbsFluctProj_self_adj μ hW t hPs hPs).1.symm.trans
    (gibbsFluctProj_self_adj μ hW t hPs hPs).2
  have hstep4 : Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω *
      gibbsFluctProj μ W t (gibbsFluctProj μ W s f) ω) =
      Measure.gibbs μ W
        (fun ω ↦ (gibbsFluctProj μ W s (gibbsFluctProj μ W t f) ω) ^ 2) := by
    rw [hstep3]
    congr 1
    funext ω
    rw [← hcomm_fp ω, sq]
  exact hstep1.trans (by rw [hstep2, hstep4])

/-! ### Subset conditional expectation `condExpSub` and frozen-boundary patch Poincaré -/

private lemma measurable_patchUpdate {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    {B : Finset S} (ω : S → G) :
    Measurable (fun τ : B → G ↦ patchUpdate ω τ) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hs⟩ : B)
  · simp only [hs, ↓reduceDIte]
    exact measurable_const

private lemma measurable_patchUpdate_joint {S G : Type*} [DecidableEq S] [MeasurableSpace G]
    (B : Finset S) :
    Measurable (fun p : (S → G) × (B → G) ↦ patchUpdate p.1 p.2) := by
  rw [measurable_pi_iff]
  intro s
  unfold patchUpdate
  by_cases hs : s ∈ B
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply (⟨s, hs⟩ : B)).comp measurable_snd
  · simp only [hs, ↓reduceDIte]
    exact (measurable_pi_apply s).comp measurable_fst

private lemma patchUpdate_idem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ₁ τ₂ : B → G) :
    patchUpdate (patchUpdate ω τ₁) τ₂ = patchUpdate ω τ₂ := by
  funext s
  unfold patchUpdate
  by_cases hs : s ∈ B <;> simp [hs]

private lemma patchUpdate_update_mem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    Function.update (patchUpdate ω τ) s x =
      patchUpdate ω (Function.update τ ⟨s, hs⟩ x) := by
  funext r
  by_cases hrs : r = s
  · subst hrs
    simp [patchUpdate, hs]
  · unfold patchUpdate
    rw [Function.update_of_ne hrs]
    by_cases hr : r ∈ B
    · simp only [hr, ↓reduceDIte]
      have hne : (⟨r, hr⟩ : B) ≠ ⟨s, hs⟩ := fun h ↦ hrs (congrArg Subtype.val h)
      rw [Function.update_of_ne hne]
    · simp only [hr, ↓reduceDIte]

private lemma patchUpdate_update_left_mem {S G : Type*} [DecidableEq S] {B : Finset S}
    (ω : S → G) (τ : B → G) {s : S} (hs : s ∈ B) (x : G) :
    patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := by
  funext r
  unfold patchUpdate
  by_cases hr : r ∈ B
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
    rw [Function.update_of_ne hrs]

private lemma weight_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) (ω : S → G) :
    Measure.Weight (fun τ : B → G ↦ W (patchUpdate ω τ)) m M :=
  ⟨hW.meas.comp (measurable_patchUpdate ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩

private lemma obs_patchUpdate {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (B : Finset S) (ω : S → G) :
    Measure.Obs (fun τ : B → G ↦ f (patchUpdate ω τ)) Kf :=
  ⟨hf.meas.comp (measurable_patchUpdate ω), fun _ ↦ hf.bd _⟩

private lemma obs_condExpSub {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (condExpSub μ W B f) Kf := by
  have hjW : Measurable (fun p : (S → G) × (B → G) ↦ W (patchUpdate p.1 p.2)) :=
    hW.meas.comp (measurable_patchUpdate_joint B)
  have hjf : Measurable (fun p : (S → G) × (B → G) ↦ f (patchUpdate p.1 p.2)) :=
    hf.meas.comp (measurable_patchUpdate_joint B)
  have hnum_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) * f (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    ((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable
  have hden_m : Measurable (fun ω : S → G ↦
      ∫ τ : B → G, W (patchUpdate ω τ) ∂(Measure.conf μ)) :=
    (hjW.stronglyMeasurable.integral_prod_right').measurable
  refine ⟨hnum_m.div hden_m, fun ω ↦ ?_⟩
  change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
      (fun τ : B → G ↦ f (patchUpdate ω τ))| ≤ Kf
  exact Measure.abs_gibbs_le (μ := μ) (weight_patchUpdate hW B ω)
    (obs_patchUpdate hf B ω) Kf (fun _ ↦ hf.bd _)

private lemma condExpSub_update_mem {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (B : Finset S) (f : (S → G) → ℝ)
    {s : S} (hs : s ∈ B) (ω : S → G) (x : G) :
    condExpSub μ W B f (Function.update ω s x) = condExpSub μ W B f ω := by
  unfold condExpSub
  simp_rw [patchUpdate_update_left_mem ω _ hs x]

private lemma condExp_condExpSub_mem {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (_hf : Measure.Obs f Kf)
    {s : S} (hs : s ∈ B) (ω : S → G) :
    Measure.condExp μ W s (condExpSub μ W B f) ω = condExpSub μ W B f ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  simp_rw [condExpSub_update_mem μ W B f hs ω]
  rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma gibbs_condExpSub {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (condExpSub μ W B f) = Measure.gibbs μ W f := by
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  unfold Measure.gibbs
  congr 1
  let P : S → Prop := fun s ↦ s ∈ B
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ G) P
  let μB : Measure (Subtype P → G) := Measure.conf μ
  let μBc : Measure (Subtype (fun s ↦ ¬ P s) → G) :=
    @Measure.pi (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ)
  have : IsProbabilityMeasure μBc :=
    @Measure.pi.instIsProbabilityMeasure (Subtype (fun s ↦ ¬ P s)) (fun _ ↦ G)
      (Subtype.fintype (fun s ↦ ¬ P s)) _ (fun _ ↦ μ) _
  have hμB_eq : (@Measure.pi (Subtype P) (fun _ ↦ G)
      (Subtype.fintype P) _ (fun _ ↦ μ)) = μB := by
    unfold μB Measure.conf
    congr 1
    exact Subsingleton.elim _ _
  have hmp : MeasurePreserving me.symm (μB.prod μBc) (Measure.conf μ) := by
    rw [← hμB_eq]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : S ↦ μ) P).symm
  let baseCfg : (Subtype (fun s ↦ ¬ P s) → G) → (S → G) :=
    fun η s ↦ if hs : s ∈ B then g₀ else η ⟨s, hs⟩
  have hsymm_eq : ∀ p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G),
      me.symm p = patchUpdate (baseCfg p.2) p.1 := by
    rintro ⟨τ, η⟩
    funext s
    by_cases hs : s ∈ B
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, P, hs]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchUpdate, baseCfg, P, hs]
  have hces := obs_condExpSub μ hW B hf
  have hintL : Integrable (fun ω ↦ W ω * condExpSub μ W B f ω) (Measure.conf μ) :=
    Measure.integrable_W_mul (μ := μ) hW hces
  have hintR : Integrable (fun ω ↦ W ω * f ω) (Measure.conf μ) :=
    Measure.integrable_W_mul (μ := μ) hW hf
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hintL_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * condExpSub μ W B f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * condExpSub μ W B f ω) ∘ me.symm) (μB.prod μBc)
    rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
  have hintR_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ P s) → G) ↦
      W (me.symm p) * f (me.symm p)) (μB.prod μBc) := by
    change Integrable ((fun ω ↦ W ω * f ω) ∘ me.symm) (μB.prod μBc)
    rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
  rw [MeasureTheory.integral_prod_symm _ hintL_p, MeasureTheory.integral_prod_symm _ hintR_p]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hces_const : ∀ τ : B → G,
      condExpSub μ W B f (me.symm (τ, η)) = condExpSub μ W B f (baseCfg η) := by
    intro τ
    rw [hsymm_eq (τ, η)]
    unfold condExpSub
    simp_rw [patchUpdate_idem (baseCfg η) τ]
  simp_rw [hces_const, hsymm_eq]
  rw [MeasureTheory.integral_mul_const]
  unfold condExpSub
  have hZpos : 0 < ∫ τ : B → G, W (patchUpdate (baseCfg η) τ) ∂(Measure.conf μ) :=
    Measure.integral_W_pos (μ := μ) (weight_patchUpdate hW B (baseCfg η))
  exact mul_div_cancel₀ _ hZpos.ne'

/-- **KHIC1b (`patch_operatorSq_of_frozenBoundary_poincare`):**
    If on `B : Finset S` every frozen exterior configuration `ω : S → G` has finite-`|B|`
    conditional Gibbs Poincaré constant `Γ ≥ 0`, then on `(S → G, gibbs μ W)` both the conditional
    patch Poincaré inequality and the operator-square inequality `Γ * ⟨f, H_B f⟩ ≤ ‖H_B f‖²`
    hold for every bounded observable `f`. -/
theorem patch_operatorSq_of_frozenBoundary_poincare
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : Finset S) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hpatch : ∀ (ω : S → G) {g : (B → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      Γ * gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ)) g ≤
        heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ)) g)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Γ * Measure.gibbs μ W (fun ω ↦ (f ω - condExpSub μ W B f ω) ^ 2) ≤
      (∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) ∧
    Γ * (∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s ∈ B, gibbsFluctProj μ W s f ω) ^ 2) := by
  have hces := obs_condExpSub μ hW B hf
  set f₀ : (S → G) → ℝ := fun ω ↦ f ω - condExpSub μ W B f ω
  have hf₀ : Measure.Obs f₀ (Kf + Kf) := obs_sub hf hces
  have hcond_s : ∀ (ω : S → G) (b : B) (τ : B → G),
      Measure.condExp μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b
        (fun τ' : B → G ↦ f (patchUpdate ω τ')) τ =
      Measure.condExp μ W b.1 f (patchUpdate ω τ) := by
    intro ω b τ
    have hz : Measure.zsite μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b τ =
        Measure.zsite μ W b.1 (patchUpdate ω τ) := by
      unfold Measure.zsite
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [patchUpdate_update_mem ω τ b.2 x]
    unfold Measure.condExp Measure.cond
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hz, patchUpdate_update_mem ω τ b.2 x]
  have hpt_ineq : ∀ ω : S → G,
      Γ * condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω ≤
        condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω := by
    intro ω
    have hp := hpatch ω (obs_patchUpdate hf B ω)
    have hvar_eq : gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ f (patchUpdate ω τ)) =
        condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω := by
      dsimp only [f₀]
      unfold gibbsVar Measure.gibbs condExpSub
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp only
      simp_rw [patchUpdate_idem ω τ]
    have hdir_eq : heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ f (patchUpdate ω τ)) =
        condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω := by
      unfold heatBathDirichlet
      have hterm : ∀ b : B,
          Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
            (fun τ ↦ (f (patchUpdate ω τ) -
              Measure.condExp μ (fun τ' ↦ W (patchUpdate ω τ')) b
                (fun τ' ↦ f (patchUpdate ω τ')) τ) ^ 2) =
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W b.1 f ω') ^ 2) ω := by
        intro b
        unfold Measure.gibbs condExpSub gibbsFluctProj
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        rw [hcond_s ω b τ]
      simp_rw [hterm]
      have hB_eq : (∑ b : B,
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W b.1 f ω') ^ 2) ω) =
          ∑ s ∈ B, condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω :=
        Finset.sum_coe_sort B (fun s ↦
          condExpSub μ W B (fun ω' ↦ (gibbsFluctProj μ W s f ω') ^ 2) ω)
      rw [hB_eq]
      have hWB := weight_patchUpdate hW B ω
      change (∑ s ∈ B, Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)) =
        Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f (patchUpdate ω τ)) ^ 2)
      exact (gibbs_finset_sum B hWB fun s _ ↦
        obs_patchUpdate (obs_sq (obs_gibbsFluctProj μ hW s hf)) B ω).symm
    rwa [hvar_eq, hdir_eq] at hp
  have hsum_sq_obs := obs_finset_sum B fun s _ ↦ obs_sq (obs_gibbsFluctProj μ hW s hf)
  have hpart1 : Γ * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) ≤
      ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) := by
    rw [← gibbs_condExpSub μ hW B (obs_sq hf₀),
      ← gibbs_smul Γ W (condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2)),
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_sq (obs_gibbsFluctProj μ hW s hf)),
      ← gibbs_condExpSub μ hW B hsum_sq_obs]
    have hdiff_nn : ∀ ω, 0 ≤ condExpSub μ W B
        (fun ω' ↦ ∑ s ∈ B, (gibbsFluctProj μ W s f ω') ^ 2) ω -
        Γ * condExpSub μ W B (fun ω' ↦ f₀ ω' ^ 2) ω := fun ω ↦ sub_nonneg.mpr (hpt_ineq ω)
    have h1 := gibbs_nonneg (μ := μ) hW
      (obs_sub (obs_condExpSub μ hW B hsum_sq_obs)
        (obs_smul Γ (obs_condExpSub μ hW B (obs_sq hf₀)))) hdiff_nn
    rw [Measure.gibbs_sub (μ := μ) hW (obs_condExpSub μ hW B hsum_sq_obs)
      (obs_smul Γ (obs_condExpSub μ hW B (obs_sq hf₀)))] at h1
    linarith
  refine ⟨hpart1, ?_⟩
  let HB : (S → G) → ℝ := fun ω ↦ ∑ s ∈ B, gibbsFluctProj μ W s f ω
  have hHB : Measure.Obs HB (∑ _s ∈ B, (Kf + Kf)) :=
    obs_finset_sum B fun s _ ↦ obs_gibbsFluctProj μ hW s hf
  have hPs_f₀ : ∀ s ∈ B, ∀ ω, gibbsFluctProj μ W s f₀ ω = gibbsFluctProj μ W s f ω := by
    intro s hs ω
    unfold gibbsFluctProj f₀
    rw [condExp_sub_local μ hW s hf hces ω, condExp_condExpSub_mem μ hW B hf hs ω]
    ring
  have hcross_eq : (∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)) =
      Measure.gibbs μ W (fun ω ↦ f₀ ω * HB ω) := by
    have hterm : ∀ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ f₀ ω * gibbsFluctProj μ W s f ω) := by
      intro s hs
      have hpt1 : (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2) =
          fun ω ↦ gibbsFluctProj μ W s f₀ ω * gibbsFluctProj μ W s f₀ ω := by
        funext ω; rw [hPs_f₀ s hs ω, sq]
      have hpt2 : (fun ω ↦ f₀ ω * gibbsFluctProj μ W s f ω) =
          fun ω ↦ f₀ ω * gibbsFluctProj μ W s f₀ ω := by
        funext ω; rw [hPs_f₀ s hs ω]
      rw [hpt1, hpt2]
      have sa := gibbsFluctProj_self_adj μ hW s hf₀ hf₀
      exact sa.2.symm.trans sa.1
    rw [Finset.sum_congr rfl hterm,
      ← gibbs_finset_sum B hW (fun s _ ↦ obs_mul hf₀ (obs_gibbsFluctProj μ hW s hf))]
    congr 1
    funext ω
    exact (Finset.mul_sum B (fun s ↦ gibbsFluctProj μ W s f ω) (f₀ ω)).symm
  set D_B := ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s f ω) ^ 2)
  have hDB_nn : 0 ≤ D_B := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (obs_gibbsFluctProj μ hW s hf)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hDB_nn with hDB0 | hDB_pos
  · rw [← hDB0, mul_zero]
    exact gibbs_nonneg hW (obs_sq hHB) (fun _ ↦ sq_nonneg _)
  · have hcs := gibbs_cauchy_schwarz μ hW hf₀ hHB
    rw [← hcross_eq] at hcs
    have hmul1 : Γ * D_B ^ 2 ≤ Γ * (Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) *
        Measure.gibbs μ W (fun ω ↦ HB ω ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs hΓ0
    have hHB_nn : 0 ≤ Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) :=
      gibbs_nonneg hW (obs_sq hHB) (fun _ ↦ sq_nonneg _)
    have hmul2 : (Γ * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2)) *
        Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) ≤
        D_B * Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) :=
      mul_le_mul_of_nonneg_right hpart1 hHB_nn
    have hcomb : D_B * (Γ * D_B) ≤ D_B * Measure.gibbs μ W (fun ω ↦ HB ω ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hcomb hDB_pos

/-! ### Crude product-Haar comparison and exact `unifHeatBathStep` boost to `γ` -/

private def haarPrefixSweep {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (σ : Fin (Fintype.card S) ≃ S) : ℕ → ((S → G) → ℝ) → ((S → G) → ℝ)
  | 0, g => g
  | j + 1, g =>
      if hj : j < Fintype.card S then
        Measure.condExp μ (fun _ ↦ (1 : ℝ)) (σ ⟨j, hj⟩) (haarPrefixSweep μ σ j g)
      else
        haarPrefixSweep μ σ j g

private lemma gibbsVar_le_crude_dirichlet
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    gibbsVar μ W g ≤
      (Fintype.card S : ℝ) * (M / m) ^ 3 * heatBathDirichlet μ W g := by
  let W₀ : (S → G) → ℝ := fun _ ↦ 1
  have hW₀ : Measure.Weight W₀ 1 1 :=
    ⟨measurable_const, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hm_pos : 0 < m := hW.mpos
  have hm_le_M : m ≤ M :=
    (hW.lo (fun _ ↦ Classical.arbitrary G)).trans (hW.hi (fun _ ↦ Classical.arbitrary G))
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  have hmM : 1 ≤ M / m := (one_le_div hm_pos).mpr hm_le_M
  let σ : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let K_N := Fintype.card S
  have hsweep_obs : ∀ (j : ℕ) {f : (S → G) → ℝ} {Kf : ℝ},
      Measure.Obs f Kf → Measure.Obs (haarPrefixSweep μ σ j f) Kf := by
    intro j
    induction j with
    | zero => intro f Kf hf; exact hf
    | succ j ih =>
      intro f Kf hf
      unfold haarPrefixSweep
      split_ifs with hj
      · exact Measure.condExp_obs (μ := μ) hW₀ (σ ⟨j, hj⟩) (ih hf)
      · exact ih hf
  have hW₀_ni : ∀ {s t : S}, s ≠ t → NonInteractingPair W₀ s t :=
    fun hne ↦ ⟨hne, fun _ _ _ ↦ by dsimp [W₀]⟩
  have hsweep_indep : ∀ (j : ℕ) (hj : j ≤ K_N) (i : Fin K_N),
      i.val < j → ∀ (ω : S → G) (x : G),
      haarPrefixSweep μ σ j g (Function.update ω (σ i) x) = haarPrefixSweep μ σ j g ω := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi ω x
      have hj_lt : j < K_N := by omega
      dsimp only [K_N] at hj_lt
      unfold haarPrefixSweep
      simp only [hj_lt, ↓reduceDIte]
      by_cases hij : i.val = j
      · have heq : i = ⟨j, hj_lt⟩ := Fin.ext hij
        rw [heq]
        exact Measure.condExp_update (μ := μ) W₀ (σ ⟨j, hj_lt⟩) _ ω x
      · have hlt : i.val < j := by omega
        have hne_s : σ ⟨j, hj_lt⟩ ≠ σ i := fun h ↦ hij (Fin.ext_iff.mp (σ.injective h)).symm
        have hce_eq : ∀ y : G, haarPrefixSweep μ σ j g
            (Function.update (Function.update ω (σ i) x) (σ ⟨j, hj_lt⟩) y) =
            haarPrefixSweep μ σ j g (Function.update ω (σ ⟨j, hj_lt⟩) y) := by
          intro y
          rw [Function.update_comm hne_s.symm x y ω]
          exact ih (by omega) i hlt _ x
        unfold Measure.condExp Measure.cond Measure.zsite
        simp only [MeasureTheory.integral_const, probReal_univ, one_smul, div_one, one_mul]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hce_eq)
  have hfinal_const : ∀ ω ω' : S → G,
      haarPrefixSweep μ σ K_N g ω = haarPrefixSweep μ σ K_N g ω' := by
    have hosc : Measure.OscBound (haarPrefixSweep μ σ K_N g) (fun _ ↦ 0) := by
      intro s ω x y
      let i := σ.symm s
      have hsi : σ i = s := σ.apply_symm_apply s
      rw [← hsi, hsweep_indep K_N le_rfl i i.isLt ω x, hsweep_indep K_N le_rfl i i.isLt ω y,
        sub_self, abs_zero]
    intro ω ω'
    have hb := Measure.abs_sub_le_sum_osc _ (fun _ ↦ 0) hosc ω ω'
    simp only [Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at hb
    exact hb
  obtain ⟨ω₀⟩ : Nonempty (S → G) := inferInstance
  set c₀ := haarPrefixSweep μ σ K_N g ω₀
  have hvar_le_c₀ : gibbsVar μ W g ≤ Measure.gibbs μ W (fun ω ↦ (g ω - c₀) ^ 2) := by
    set μg := Measure.gibbs μ W g
    have hid : (fun ω ↦ (g ω - c₀) ^ 2) =
        fun ω ↦ (g ω - μg) ^ 2 + (2 * (μg - c₀) * (g ω - μg) + (μg - c₀) ^ 2) := by
      funext ω; ring
    have hu : Measure.Obs (fun ω ↦ g ω - μg) (Kg + |μg|) := obs_sub hg (obs_const μg)
    have hmean0 : Measure.gibbs μ W (fun ω ↦ g ω - μg) = 0 := by
      rw [Measure.gibbs_sub (μ := μ) hW hg (obs_const μg), gibbs_const μ hW μg, sub_self]
    have hexp : Measure.gibbs μ W (fun ω ↦ (g ω - c₀) ^ 2) =
        gibbsVar μ W g + (μg - c₀) ^ 2 := by
      rw [hid, gibbs_add hW (obs_sq hu)
          (obs_add (obs_smul (2 * (μg - c₀)) hu) (obs_const ((μg - c₀) ^ 2))),
        gibbs_add hW (obs_smul (2 * (μg - c₀)) hu) (obs_const ((μg - c₀) ^ 2)),
        gibbs_smul (2 * (μg - c₀)) W _, gibbs_const μ hW ((μg - c₀) ^ 2), hmean0]
      unfold gibbsVar; ring
    linarith [sq_nonneg (μg - c₀)]
  have hgW_to_W₀ : Measure.gibbs μ W (fun ω ↦ (g ω - c₀) ^ 2) ≤
      (M / m) * Measure.gibbs μ W₀ (fun ω ↦ (g ω - c₀) ^ 2) := by
    unfold Measure.gibbs
    have hZW_ge : m ≤ ∫ ω, W ω ∂(Measure.conf μ) := by
      have h := MeasureTheory.integral_mono (integrable_const m)
        (Measure.integrable_W (μ := μ) hW) hW.lo
      simpa using h
    have hZW_pos := Measure.integral_W_pos (μ := μ) hW
    have hZW₀ : ∫ _ω : S → G, W₀ _ω ∂(Measure.conf μ) = 1 := by simp [W₀]
    rw [hZW₀, div_one, div_le_iff₀ hZW_pos]
    have hnum : ∫ ω, W ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ) ≤
        M * ∫ ω, W₀ ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        (Measure.integrable_W_mul (μ := μ) hW (obs_sq (obs_sub hg (obs_const c₀))))
        ((Measure.integrable_W_mul (μ := μ) hW₀ (obs_sq (obs_sub hg (obs_const c₀)))).const_mul M)
        fun ω ↦ ?_
      dsimp [W₀]
      nlinarith [hW.hi ω, sq_nonneg (g ω - c₀)]
    calc ∫ ω, W ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ)
        ≤ M * ∫ ω, W₀ ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ) := hnum
      _ = (M / m) * (∫ ω, W₀ ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ)) * m := by
          field_simp [hm_pos.ne']
      _ ≤ (M / m) * (∫ ω, W₀ ω * (g ω - c₀) ^ 2 ∂(Measure.conf μ)) *
          (∫ ω, W ω ∂(Measure.conf μ)) := by
          refine mul_le_mul_of_nonneg_left hZW_ge ?_
          exact mul_nonneg (div_nonneg hM_pos.le hm_pos.le)
            (MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg zero_le_one (sq_nonneg _))
  have hstep_diff : ∀ (j : ℕ) (hj : j < K_N) (ω : S → G),
      haarPrefixSweep μ σ j g ω - haarPrefixSweep μ σ (j + 1) g ω =
        haarPrefixSweep μ σ j (gibbsFluctProj μ W₀ (σ ⟨j, hj⟩) g) ω := by
    have hsweep_succ : ∀ (m : ℕ) (hm : m < Fintype.card S) (f : (S → G) → ℝ),
        haarPrefixSweep μ σ (m + 1) f =
          Measure.condExp μ W₀ (σ ⟨m, hm⟩) (haarPrefixSweep μ σ m f) := by
      intro m hm f
      funext η
      change (if hj : m < Fintype.card S then
          Measure.condExp μ (fun _ ↦ (1 : ℝ)) (σ ⟨m, hj⟩) (haarPrefixSweep μ σ m f)
        else haarPrefixSweep μ σ m f) η = _
      simp only [hm, ↓reduceDIte]
      rfl
    intro j hj
    have hcomm_j : ∀ (k : ℕ), k ≤ j → ∀ ω : S → G,
        Measure.condExp μ W₀ (σ ⟨j, hj⟩) (haarPrefixSweep μ σ k g) ω =
          haarPrefixSweep μ σ k (Measure.condExp μ W₀ (σ ⟨j, hj⟩) g) ω := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk ω
        have hk_lt : k < j := by omega
        have hk_N : k < Fintype.card S := lt_trans hk_lt hj
        rw [hsweep_succ k hk_N g, hsweep_succ k hk_N (Measure.condExp μ W₀ (σ ⟨j, hj⟩) g)]
        have hne : σ ⟨j, hj⟩ ≠ σ ⟨k, hk_N⟩ := fun h ↦ by
          have heq : j = k := by simpa using Fin.ext_iff.mp (σ.injective h)
          omega
        have hc := (gibbsFluctProj_comm_and_inner_nonneg μ hW₀ (hW₀_ni hne)
          (hsweep_obs k hg)).1 ω
        rw [hc]
        change (∫ x, Measure.cond μ W₀ (σ ⟨k, hk_N⟩) ω x *
            Measure.condExp μ W₀ (σ ⟨j, hj⟩) (haarPrefixSweep μ σ k g)
              (Function.update ω (σ ⟨k, hk_N⟩) x) ∂μ) =
          ∫ x, Measure.cond μ W₀ (σ ⟨k, hk_N⟩) ω x *
            haarPrefixSweep μ σ k (Measure.condExp μ W₀ (σ ⟨j, hj⟩) g)
              (Function.update ω (σ ⟨k, hk_N⟩) x) ∂μ
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [ih hk_lt.le _]
    intro ω
    have hlin : ∀ (k : ℕ) {f₁ f₂ : (S → G) → ℝ} {K₁ K₂ : ℝ},
        Measure.Obs f₁ K₁ → Measure.Obs f₂ K₂ → ∀ ω' : S → G,
        haarPrefixSweep μ σ k (fun η ↦ f₁ η - f₂ η) ω' =
          haarPrefixSweep μ σ k f₁ ω' - haarPrefixSweep μ σ k f₂ ω' := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _; rfl
      | succ k ih =>
        intro f₁ f₂ K₁ K₂ h₁ h₂ ω'
        unfold haarPrefixSweep
        split_ifs with hk
        · have hpt := funext (ih h₁ h₂)
          rw [hpt]
          exact condExp_sub_local μ hW₀ (σ ⟨k, hk⟩) (hsweep_obs k h₁) (hsweep_obs k h₂) ω'
        · exact ih h₁ h₂ ω'
    rw [hsweep_succ j hj g, hcomm_j j le_rfl ω]
    exact (hlin j hg (Measure.condExp_obs (μ := μ) hW₀ (σ ⟨j, hj⟩) hg) ω).symm
  have hsweep_l2 : ∀ (k : ℕ) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf),
      Measure.gibbs μ W₀ (fun ω ↦ (haarPrefixSweep μ σ k f ω) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ f ω ^ 2) := by
    intro k
    induction k with
    | zero => intro _ _ _; exact le_rfl
    | succ k ih =>
      intro f Kf hf
      unfold haarPrefixSweep
      split_ifs with hk
      · have hfk := hsweep_obs k hf
        have hce_sq : Measure.gibbs μ W₀
            (fun ω ↦ (Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) ^ 2) ≤
            Measure.gibbs μ W₀ (fun ω ↦ (haarPrefixSweep μ σ k f ω) ^ 2) := by
          have hcf := Measure.condExp_obs (μ := μ) hW₀ (σ ⟨k, hk⟩) hfk
          have hc := gibbs_condExp_mul_eq μ hW₀ (σ ⟨k, hk⟩) hfk hfk
          have hexp : (fun ω ↦ (gibbsFluctProj μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) ^ 2) =
              fun ω ↦ ((haarPrefixSweep μ σ k f ω) ^ 2 +
                (Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) ^ 2) -
                2 * (Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω *
                  haarPrefixSweep μ σ k f ω) := by
            funext ω; unfold gibbsFluctProj; ring
          have hnn' : 0 ≤ Measure.gibbs μ W₀
              (fun ω ↦ (gibbsFluctProj μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) ^ 2) :=
            gibbs_nonneg hW₀ (obs_sq (obs_gibbsFluctProj μ hW₀ (σ ⟨k, hk⟩) hfk))
              (fun _ ↦ sq_nonneg _)
          rw [hexp,
            Measure.gibbs_sub (μ := μ) hW₀ (obs_add (obs_sq hfk) (obs_sq hcf))
              (obs_smul 2 (obs_mul hcf hfk)),
            gibbs_add hW₀ (obs_sq hfk) (obs_sq hcf), gibbs_smul 2 W₀ _, hc.1] at hnn'
          have hsq' : (fun ω ↦ Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω *
              Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) =
              fun ω ↦ (Measure.condExp μ W₀ (σ ⟨k, hk⟩) (haarPrefixSweep μ σ k f) ω) ^ 2 := by
            funext ω; ring
          rw [hsq'] at hnn'
          linarith
        exact hce_sq.trans (ih hf)
      · exact ih hf
  have htel : ∀ ω : S → G, g ω - c₀ =
      ∑ i : Fin K_N, (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) := by
    intro ω
    have hsum : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, (haarPrefixSweep μ σ j g ω - haarPrefixSweep μ σ (j + 1) g ω)) =
          g ω - haarPrefixSweep μ σ n g ω := by
      intro n
      induction n with
      | zero => simp [haarPrefixSweep]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ haarPrefixSweep μ σ j g ω - haarPrefixSweep μ σ (j + 1) g ω) K_N,
      hsum K_N, hfinal_const ω ω₀]
  have hcs_sum : ∀ ω : S → G, (g ω - c₀) ^ 2 ≤
      (K_N : ℝ) * ∑ i : Fin K_N,
        (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) ^ 2 := by
    intro ω
    rw [htel ω]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K_N)))
      (f := fun i : Fin K_N ↦
        haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω)
    simpa using h
  have hW₀_sum_le : Measure.gibbs μ W₀ (fun ω ↦ (g ω - c₀) ^ 2) ≤
      (K_N : ℝ) * ∑ s : S, Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2) := by
    have h1 : Measure.gibbs μ W₀ (fun ω ↦ (g ω - c₀) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ (K_N : ℝ) * ∑ i : Fin K_N,
          (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) ^ 2) := by
      have hobsR := obs_smul (K_N : ℝ) (obs_finset_sum Finset.univ fun (i : Fin K_N) _ ↦
        obs_sq (obs_sub (hsweep_obs i.val hg) (hsweep_obs (i.val + 1) hg)))
      have hnn := gibbs_nonneg (μ := μ) hW₀ (obs_sub hobsR (obs_sq (obs_sub hg (obs_const c₀))))
        fun ω ↦ sub_nonneg.mpr (hcs_sum ω)
      rw [Measure.gibbs_sub (μ := μ) hW₀ hobsR (obs_sq (obs_sub hg (obs_const c₀)))] at hnn
      linarith
    rw [gibbs_smul (K_N : ℝ) W₀ _,
      gibbs_finset_sum Finset.univ hW₀ (fun (i : Fin K_N) _ ↦
        obs_sq (obs_sub (hsweep_obs i.val hg) (hsweep_obs (i.val + 1) hg)))] at h1
    have hterm_le : ∀ i : Fin K_N,
        Measure.gibbs μ W₀ (fun ω ↦
          (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ (σ i) g ω) ^ 2) := by
      intro i
      have hpt : (fun ω ↦
          (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) ^ 2) =
          fun ω ↦ (haarPrefixSweep μ σ i.val (gibbsFluctProj μ W₀ (σ i) g) ω) ^ 2 := by
        funext ω; rw [hstep_diff i.val i.isLt ω]
      rw [hpt]
      exact hsweep_l2 i.val (obs_gibbsFluctProj μ hW₀ (σ i) hg)
    have hsum_le : (∑ i : Fin K_N, Measure.gibbs μ W₀ (fun ω ↦
        (haarPrefixSweep μ σ i.val g ω - haarPrefixSweep μ σ (i.val + 1) g ω) ^ 2)) ≤
        ∑ i : Fin K_N, Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ (σ i) g ω) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hterm_le i
    have hbij : (∑ i : Fin K_N, Measure.gibbs μ W₀
        (fun ω ↦ (gibbsFluctProj μ W₀ (σ i) g ω) ^ 2)) =
        ∑ s : S, Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2) :=
      Equiv.sum_comp σ (fun s ↦ Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2))
    rw [hbij] at hsum_le
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg K_N))
  have hsingle_cmp : ∀ s : S,
      Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2) ≤
        (M / m) ^ 2 * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) := by
    intro s
    have hmin : Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) := by
      let δ : (S → G) → ℝ := fun ω ↦
        Measure.condExp μ W₀ s g ω - Measure.condExp μ W s g ω
      have hδ : Measure.Obs δ (Kg + Kg) :=
        obs_sub (Measure.condExp_obs (μ := μ) hW₀ s hg) (Measure.condExp_obs (μ := μ) hW s hg)
      have hδ_pull : ∀ ω, Measure.condExp μ W₀ s δ ω = δ ω := by
        intro ω
        unfold δ
        rw [condExp_sub_local μ hW₀ s (Measure.condExp_obs (μ := μ) hW₀ s hg)
          (Measure.condExp_obs (μ := μ) hW s hg) ω]
        have h1 : Measure.condExp μ W₀ s (Measure.condExp μ W₀ s g) ω =
            Measure.condExp μ W₀ s g ω := by
          change (∫ x, Measure.cond μ W₀ s ω x *
              Measure.condExp μ W₀ s g (Function.update ω s x) ∂μ) =
            Measure.condExp μ W₀ s g ω
          simp_rw [Measure.condExp_update (μ := μ) W₀ s g ω]
          rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW₀ s ω, one_mul]
        have h2 : Measure.condExp μ W₀ s (Measure.condExp μ W s g) ω =
            Measure.condExp μ W s g ω := by
          change (∫ x, Measure.cond μ W₀ s ω x *
              Measure.condExp μ W s g (Function.update ω s x) ∂μ) =
            Measure.condExp μ W s g ω
          simp_rw [Measure.condExp_update (μ := μ) W s g ω]
          rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW₀ s ω, one_mul]
        rw [h1, h2]
      have northog : Measure.gibbs μ W₀ (fun ω ↦ gibbsFluctProj μ W₀ s g ω * δ ω) = 0 := by
        have sa := (gibbsFluctProj_self_adj μ hW₀ s hg hδ).1
        have hzero : (fun ω ↦ g ω * gibbsFluctProj μ W₀ s δ ω) = fun _ ↦ 0 := by
          funext ω; unfold gibbsFluctProj; rw [hδ_pull ω, sub_self, mul_zero]
        rw [sa, hzero, gibbs_const μ hW₀ 0]
      have hid : (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) =
          fun ω ↦ ((gibbsFluctProj μ W₀ s g ω) ^ 2 + δ ω ^ 2) +
            2 * (gibbsFluctProj μ W₀ s g ω * δ ω) := by
        funext ω; unfold gibbsFluctProj δ; ring
      rw [hid,
        gibbs_add hW₀ (obs_add (obs_sq (obs_gibbsFluctProj μ hW₀ s hg)) (obs_sq hδ))
          (obs_smul 2 (obs_mul (obs_gibbsFluctProj μ hW₀ s hg) hδ)),
        gibbs_add hW₀ (obs_sq (obs_gibbsFluctProj μ hW₀ s hg)) (obs_sq hδ),
        gibbs_smul 2 W₀ _, northog, mul_zero, add_zero]
      linarith [gibbs_nonneg (μ := μ) hW₀ (obs_sq hδ) (fun _ ↦ sq_nonneg _)]
    have hcmpW : Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) ≤
        (M / m) * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) := by
      unfold Measure.gibbs
      have hZW_le : ∫ ω, W ω ∂(Measure.conf μ) ≤ M := by
        have h := MeasureTheory.integral_mono (Measure.integrable_W (μ := μ) hW)
          (integrable_const M) hW.hi
        simpa using h
      have hZW_pos := Measure.integral_W_pos (μ := μ) hW
      have hZW₀ : ∫ _ω : S → G, W₀ _ω ∂(Measure.conf μ) = 1 := by simp [W₀]
      rw [hZW₀, div_one, mul_div_assoc', le_div_iff₀ hZW_pos]
      have hnum : m * ∫ ω, W₀ ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ) ≤
          ∫ ω, W ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono
          ((Measure.integrable_W_mul (μ := μ) hW₀
            (obs_sq (obs_gibbsFluctProj μ hW s hg))).const_mul m)
          (Measure.integrable_W_mul (μ := μ) hW (obs_sq (obs_gibbsFluctProj μ hW s hg)))
          fun ω ↦ ?_
        dsimp [W₀]
        nlinarith [hW.lo ω, sq_nonneg (gibbsFluctProj μ W s g ω)]
      have hint_nn : 0 ≤ ∫ ω, W₀ ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ) :=
        MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg zero_le_one (sq_nonneg _)
      calc (∫ ω, W₀ ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ)) *
            (∫ ω, W ω ∂(Measure.conf μ))
          ≤ (∫ ω, W₀ ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ)) * M :=
            mul_le_mul_of_nonneg_left hZW_le hint_nn
        _ = (M / m) * (m * ∫ ω, W₀ ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ)) := by
            field_simp [hm_pos.ne']
        _ ≤ (M / m) * ∫ ω, W ω * (gibbsFluctProj μ W s g ω) ^ 2 ∂(Measure.conf μ) :=
            mul_le_mul_of_nonneg_left hnum (div_nonneg hM_pos.le hm_pos.le)
    have hpow2 : (M / m) * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) ≤
        (M / m) ^ 2 * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2) := by
      have hnn := gibbs_nonneg (μ := μ) hW (obs_sq (obs_gibbsFluctProj μ hW s hg))
        (fun _ ↦ sq_nonneg _)
      have h1 : M / m ≤ (M / m) ^ 2 := by nlinarith [hmM]
      exact mul_le_mul_of_nonneg_right h1 hnn
    exact hmin.trans (hcmpW.trans hpow2)
  have hsum_s : (∑ s : S, Measure.gibbs μ W₀ (fun ω ↦ (gibbsFluctProj μ W₀ s g ω) ^ 2)) ≤
      (M / m) ^ 2 * heatBathDirichlet μ W g := by
    unfold heatBathDirichlet
    unfold gibbsFluctProj at hsingle_cmp
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦ hsingle_cmp s
  calc gibbsVar μ W g
      ≤ Measure.gibbs μ W (fun ω ↦ (g ω - c₀) ^ 2) := hvar_le_c₀
    _ ≤ (M / m) * Measure.gibbs μ W₀ (fun ω ↦ (g ω - c₀) ^ 2) := hgW_to_W₀
    _ ≤ (M / m) * ((K_N : ℝ) * ((M / m) ^ 2 * heatBathDirichlet μ W g)) :=
        mul_le_mul_of_nonneg_left
          (hW₀_sum_le.trans (mul_le_mul_of_nonneg_left hsum_s (Nat.cast_nonneg K_N)))
          (div_nonneg hM_pos.le hm_pos.le)
    _ = (Fintype.card S : ℝ) * (M / m) ^ 3 * heatBathDirichlet μ W g := by
        dsimp [K_N]; ring

/-- **KHIC1c (`knabe_heatBath_poincare_of_operatorSq`):**
    If `0 < γ` and the global heat-bath operator `H = ∑ s, (I - E_s)` satisfies the operator-square
    inequality `γ * heatBathDirichlet μ W g ≤ E_W[(∑ s, P_s g)^2]` for every bounded observable `g`,
    then `γ * gibbsVar μ W h ≤ heatBathDirichlet μ W h` holds with **zero loss** in `γ`. -/
theorem knabe_heatBath_poincare_of_operatorSq
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {γ : ℝ} (hγ : 0 < γ)
    (hop : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      γ * heatBathDirichlet μ W g ≤
        Measure.gibbs μ W (fun ω ↦ (∑ s : S, gibbsFluctProj μ W s g ω) ^ 2))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ * gibbsVar μ W h ≤ heatBathDirichlet μ W h := by
  have hNS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set NS : ℝ := (Fintype.card S : ℝ)
  set μh := Measure.gibbs μ W h
  set u : (S → G) → ℝ := fun ω ↦ h ω - μh
  have hu : Measure.Obs u (Kh + |μh|) := obs_sub hh (obs_const μh)
  have hu_mean : Measure.gibbs μ W u = 0 := by
    change Measure.gibbs μ W (fun ω ↦ h ω - μh) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hh (obs_const μh), gibbs_const μ hW μh, sub_self]
  have hdir_u : heatBathDirichlet μ W u = heatBathDirichlet μ W h := by
    unfold heatBathDirichlet
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    funext ω
    dsimp [u]
    rw [condExp_sub_local μ hW s hh (obs_const μh) ω]
    have hc : Measure.condExp μ W s (fun _ ↦ μh) ω = μh := by
      unfold Measure.condExp
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    rw [hc]; ring
  have hvar_u : gibbsVar μ W h = Measure.gibbs μ W (fun ω ↦ u ω ^ 2) := rfl
  rw [hvar_u, ← hdir_u]
  have hDu_nn : 0 ≤ heatBathDirichlet μ W u := Finset.sum_nonneg fun s _ ↦
    gibbs_nonneg hW (obs_sq (obs_gibbsFluctProj μ hW s hu)) (fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hDu_nn with hDu0 | hDu_pos
  · have hcrude := gibbsVar_le_crude_dirichlet μ hW hu
    have hvu : gibbsVar μ W u = Measure.gibbs μ W (fun ω ↦ u ω ^ 2) := by
      unfold gibbsVar; rw [hu_mean]; simp_rw [sub_zero]
    rw [hvu, ← hDu0, mul_zero] at hcrude
    have hu2_nn := gibbs_nonneg (μ := μ) hW (obs_sq hu) (fun _ ↦ sq_nonneg _)
    have hu2_0 : Measure.gibbs μ W (fun ω ↦ u ω ^ 2) = 0 := le_antisymm hcrude hu2_nn
    rw [hu2_0, mul_zero]
    exact hDu_nn
  · let H_op : ((S → G) → ℝ) → (S → G) → ℝ := fun g ω ↦ ∑ s : S, gibbsFluctProj μ W s g ω
    have hH_obs : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
        Measure.Obs (H_op g) (∑ _s : S, (Kg + Kg)) :=
      fun hg ↦ obs_finset_sum Finset.univ fun s _ ↦ obs_gibbsFluctProj μ hW s hg
    have hH_upper : ∀ {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg),
        Measure.gibbs μ W (fun ω ↦ (H_op g ω) ^ 2) ≤ NS * heatBathDirichlet μ W g := by
      intro g Kg hg
      have hpt : ∀ ω, (H_op g ω) ^ 2 ≤ NS * ∑ s : S, (gibbsFluctProj μ W s g ω) ^ 2 := fun ω ↦ by
        simpa [H_op, NS] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
          (f := fun s ↦ gibbsFluctProj μ W s g ω)
      have hobsR := obs_smul NS (obs_finset_sum Finset.univ fun s _ ↦
        obs_sq (obs_gibbsFluctProj μ hW s hg))
      have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hobsR (obs_sq (hH_obs hg)))
        fun ω ↦ sub_nonneg.mpr (hpt ω)
      rw [Measure.gibbs_sub (μ := μ) hW hobsR (obs_sq (hH_obs hg)),
        gibbs_smul NS W _,
        gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_sq (obs_gibbsFluctProj μ hW s hg))] at hnn
      unfold heatBathDirichlet
      unfold gibbsFluctProj at hnn
      linarith
    have hH_bilin : ∀ {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg),
        (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω)) =
          Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) ∧
        Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) =
          Measure.gibbs μ W (fun ω ↦ H_op f ω * g ω) := by
      intro f g Kf Kg hf hg
      have hterm1 : ∀ s : S,
          Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω) =
            Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) := fun s ↦ by
        have sa := gibbsFluctProj_self_adj μ hW s hf hg
        exact sa.2.symm.trans sa.1
      have hterm2 : ∀ s : S,
          Measure.gibbs μ W (fun ω ↦ f ω * gibbsFluctProj μ W s g ω) =
            Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s f ω * g ω) := fun s ↦
        (gibbsFluctProj_self_adj μ hW s hf hg).1.symm
      have h1 : (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s f ω * gibbsFluctProj μ W s g ω)) =
          Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) := by
        simp_rw [hterm1, ← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul hf (obs_gibbsFluctProj μ hW s hg))]
        congr 1; funext ω; exact (Finset.mul_sum Finset.univ _ (f ω)).symm
      have h2 : Measure.gibbs μ W (fun ω ↦ f ω * H_op g ω) =
          Measure.gibbs μ W (fun ω ↦ H_op f ω * g ω) := by
        rw [← h1]
        simp_rw [hterm1, hterm2]
        rw [← gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul (obs_gibbsFluctProj μ hW s hf) hg)]
        congr 1; funext ω; exact (Finset.sum_mul Finset.univ _ (g ω)).symm
      exact ⟨h1, h2⟩
    have hD_le_NS_sq : ∀ {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg),
        heatBathDirichlet μ W g ≤ NS * Measure.gibbs μ W (fun ω ↦ g ω ^ 2) := by
      intro g Kg hg
      have hbil := (hH_bilin hg hg).1
      have hDu_eq : heatBathDirichlet μ W g = Measure.gibbs μ W (fun ω ↦ g ω * H_op g ω) := by
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hbil
        simpa [sq] using hbil
      have hcs := gibbs_cauchy_schwarz μ hW hg (hH_obs hg)
      rw [← hDu_eq] at hcs
      have hup := hH_upper hg
      have hg2_nn := gibbs_nonneg (μ := μ) hW (obs_sq hg) (fun _ ↦ sq_nonneg _)
      have hDg_nn : 0 ≤ heatBathDirichlet μ W g := Finset.sum_nonneg fun s _ ↦
        gibbs_nonneg hW (obs_sq (obs_gibbsFluctProj μ hW s hg)) (fun _ ↦ sq_nonneg _)
      rcases eq_or_lt_of_le hDg_nn with h0 | hpos
      · rw [← h0]; exact mul_nonneg hNS_pos.le hg2_nn
      · have hm := hcs.trans (mul_le_mul_of_nonneg_left hup hg2_nn)
        nlinarith
    have hγ_le_NS : γ ≤ NS := by
      have h1 := (hop hu).trans (hH_upper hu)
      exact le_of_mul_le_mul_right h1 hDu_pos
    let T := unifHeatBathStep μ W
    have hT_eq : ∀ (g : (S → G) → ℝ) (ω : S → G),
        T g ω = g ω - NS⁻¹ * H_op g ω := by
      intro g ω
      unfold T unifHeatBathStep H_op gibbsFluctProj
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hNS_pos.ne']
      ring
    have hT_obs : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg → Measure.Obs (T g) Kg := by
      intro g Kg hg
      unfold T unifHeatBathStep
      have hsum := obs_finset_sum Finset.univ
        (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hg)
      refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNS_pos)]
      have hb := hsum.bd ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
      calc NS⁻¹ * |∑ s : S, Measure.condExp μ W s g ω|
          ≤ NS⁻¹ * (NS * Kg) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hNS_pos.le)
        _ = Kg := inv_mul_cancel_left₀ hNS_pos.ne' Kg
    have hr_obs : ∀ k : ℕ, Measure.Obs (T^[k] u) (Kh + |μh|) := by
      intro k; induction k with
      | zero => exact hu
      | succ k ih => rw [Function.iterate_succ_apply']; exact hT_obs ih
    have hr_mean : ∀ k : ℕ, Measure.gibbs μ W (T^[k] u) = 0 := by
      intro k; induction k with
      | zero => exact hu_mean
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change Measure.gibbs μ W (unifHeatBathStep μ W (T^[k] u)) = 0
        unfold unifHeatBathStep
        rw [gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s (hr_obs k))]
        have hterm : ∀ s : S, Measure.gibbs μ W (Measure.condExp μ W s (T^[k] u)) = 0 :=
          fun s ↦ (Measure.gibbs_condExp (μ := μ) hW s (hr_obs k)).trans ih
        simp_rw [hterm]
        simp
    have hH_lin_sub : ∀ {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (c : ℝ) (ω : S → G),
        H_op (fun η ↦ f η - c * g η) ω = H_op f ω - c * H_op g ω := by
      intro f g Kf Kg hf hg c ω
      unfold H_op gibbsFluctProj
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [condExp_sub_local μ hW s hf (obs_smul c hg) ω, condExp_smul_local μ W s c g ω]
      ring
    have hD_step : ∀ k : ℕ,
        heatBathDirichlet μ W (T^[k + 1] u) ≤
          (1 - γ / NS) * heatBathDirichlet μ W (T^[k] u) := by
      intro k
      set rk := T^[k] u
      have hrk := hr_obs k
      have hHr := hH_obs hrk
      have hpt_T : T^[k + 1] u = fun ω ↦ rk ω - NS⁻¹ * H_op rk ω := by
        rw [Function.iterate_succ_apply']
        exact funext (hT_eq rk)
      have hbil_T := (hH_bilin (hr_obs (k + 1)) (hr_obs (k + 1))).1
      have hD_next : heatBathDirichlet μ W (T^[k + 1] u) =
          Measure.gibbs μ W (fun ω ↦ T^[k + 1] u ω * H_op (T^[k + 1] u) ω) := by
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hbil_T
        simpa [sq] using hbil_T
      have hexp_op : (fun ω ↦ T^[k + 1] u ω * H_op (T^[k + 1] u) ω) =
          fun ω ↦ (rk ω * H_op rk ω -
              NS⁻¹ * (rk ω * H_op (H_op rk) ω + H_op rk ω * H_op rk ω)) +
            (NS⁻¹) ^ 2 * (H_op rk ω * H_op (H_op rk) ω) := by
        funext ω
        have hlin := hH_lin_sub hrk hHr NS⁻¹ ω
        have h1 : T^[k + 1] u ω = rk ω - NS⁻¹ * H_op rk ω := congrFun hpt_T ω
        have h2 : H_op (T^[k + 1] u) ω = H_op rk ω - NS⁻¹ * H_op (H_op rk) ω := by
          rw [hpt_T]; exact hlin
        rw [h1, h2]; ring
      have hHH := hH_obs hHr
      have hsym_r := (hH_bilin hrk hHr).2
      have hDrk : Measure.gibbs μ W (fun ω ↦ rk ω * H_op rk ω) = heatBathDirichlet μ W rk := by
        have hb := (hH_bilin hrk hrk).1
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hb
        simpa [sq] using hb.symm
      have hD_Hr : Measure.gibbs μ W (fun ω ↦ H_op rk ω * H_op (H_op rk) ω) =
          heatBathDirichlet μ W (H_op rk) := by
        have hb := (hH_bilin hHr hHr).1
        unfold heatBathDirichlet
        unfold gibbsFluctProj at hb
        simpa [sq] using hb.symm
      rw [hD_next, hexp_op,
        gibbs_add hW
          (obs_sub (obs_mul hrk hHr)
            (obs_smul NS⁻¹ (obs_add (obs_mul hrk hHH) (obs_mul hHr hHr))))
          (obs_smul (NS⁻¹ ^ 2) (obs_mul hHr hHH)),
        Measure.gibbs_sub (μ := μ) hW (obs_mul hrk hHr)
          (obs_smul NS⁻¹ (obs_add (obs_mul hrk hHH) (obs_mul hHr hHr))),
        gibbs_smul NS⁻¹ W _,
        gibbs_add hW (obs_mul hrk hHH) (obs_mul hHr hHr),
        gibbs_smul (NS⁻¹ ^ 2) W _,
        hsym_r, hDrk, hD_Hr]
      have hsq_eq : (fun ω ↦ H_op rk ω * H_op rk ω) = fun ω ↦ (H_op rk ω) ^ 2 := by
        funext ω; ring
      rw [hsq_eq]
      have h1 := hD_le_NS_sq hHr
      have h2 := hop hrk
      have hinv2 : (NS⁻¹) ^ 2 * heatBathDirichlet μ W (H_op rk) ≤
          NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) := by
        calc (NS⁻¹) ^ 2 * heatBathDirichlet μ W (H_op rk)
            ≤ (NS⁻¹) ^ 2 * (NS * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) := by
              field_simp [hNS_pos.ne']
      have h3 : NS⁻¹ * (γ * heatBathDirichlet μ W rk) ≤
          NS⁻¹ * Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hNS_pos.le)
      calc heatBathDirichlet μ W rk -
            NS⁻¹ * (Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2) +
              Measure.gibbs μ W (fun ω ↦ (H_op rk ω) ^ 2)) +
            NS⁻¹ ^ 2 * heatBathDirichlet μ W (H_op rk)
          ≤ heatBathDirichlet μ W rk - NS⁻¹ * (γ * heatBathDirichlet μ W rk) := by
              linarith [hinv2, h3]
        _ = (1 - γ / NS) * heatBathDirichlet μ W rk := by
            field_simp [hNS_pos.ne']
    set q : ℝ := 1 - γ / NS
    have hq_nn : 0 ≤ q := sub_nonneg.mpr ((div_le_one hNS_pos).mpr hγ_le_NS)
    have hq_lt1 : q < 1 := sub_lt_self 1 (div_pos hγ hNS_pos)
    have hD_pow : ∀ k : ℕ,
        heatBathDirichlet μ W (T^[k] u) ≤ q ^ k * heatBathDirichlet μ W u := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        calc heatBathDirichlet μ W (T^[k + 1] u)
            ≤ q * heatBathDirichlet μ W (T^[k] u) := hD_step k
          _ ≤ q * (q ^ k * heatBathDirichlet μ W u) := mul_le_mul_of_nonneg_left ih hq_nn
          _ = q ^ (k + 1) * heatBathDirichlet μ W u := by rw [pow_succ']; ring
    have hm_le_M : m ≤ M :=
      (hW.lo (fun _ ↦ Classical.arbitrary G)).trans (hW.hi (fun _ ↦ Classical.arbitrary G))
    have hM_pos : 0 < M := lt_of_lt_of_le hW.mpos hm_le_M
    have hr_l2_le : ∀ k : ℕ,
        Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) ≤
          NS * (M / m) ^ 3 * heatBathDirichlet μ W u * q ^ k := by
      intro k
      have hcr := gibbsVar_le_crude_dirichlet μ hW (hr_obs k)
      have hvk : gibbsVar μ W (T^[k] u) = Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) := by
        unfold gibbsVar; rw [hr_mean k]; simp_rw [sub_zero]
      rw [hvk] at hcr
      calc Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2)
          ≤ NS * (M / m) ^ 3 * (q ^ k * heatBathDirichlet μ W u) :=
            hcr.trans (mul_le_mul_of_nonneg_left (hD_pow k)
              (mul_nonneg hNS_pos.le (pow_nonneg (div_nonneg hM_pos.le hW.mpos.le) 3)))
        _ = NS * (M / m) ^ 3 * heatBathDirichlet μ W u * q ^ k := by ring
    let v_seq : ℕ → (S → G) → ℝ := fun k ω ↦
      NS⁻¹ * ∑ j ∈ Finset.range k, T^[j] u ω
    have hv_obs : ∀ k : ℕ, Measure.Obs (v_seq k) (|NS⁻¹| * ∑ _j ∈ Finset.range k, (Kh + |μh|)) :=
      fun k ↦ obs_smul NS⁻¹ (obs_finset_sum (Finset.range k) fun j _ ↦ hr_obs j)
    have hHv_eq : ∀ (k : ℕ) (ω : S → G), H_op (v_seq k) ω = u ω - T^[k] u ω := by
      intro k
      induction k with
      | zero =>
        intro ω; simp [v_seq, H_op, gibbsFluctProj, Measure.condExp]
      | succ k ih =>
        intro ω
        have hv_step : v_seq (k + 1) = fun η ↦ v_seq k η - (-NS⁻¹) * T^[k] u η := by
          funext η; dsimp [v_seq]; rw [Finset.sum_range_succ]; ring
        rw [hv_step, hH_lin_sub (hv_obs k) (hr_obs k) (-NS⁻¹) ω, ih ω,
          Function.iterate_succ_apply', hT_eq (T^[k] u) ω]
        field_simp [hNS_pos.ne']
        ring
    have hseq_ineq : ∀ k : ℕ,
        γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2 ≤
          Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) * heatBathDirichlet μ W u := by
      intro k
      set vk := v_seq k
      have hvk := hv_obs k
      have hcs_sum_S : (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)) ^ 2 ≤
          heatBathDirichlet μ W vk * heatBathDirichlet μ W u := by
        have hdisc : ∀ t : ℝ, 0 ≤ (heatBathDirichlet μ W vk) * t ^ 2 +
            2 * (∑ s : S, Measure.gibbs μ W
              (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)) * t +
            heatBathDirichlet μ W u := by
          intro t
          have hnn : 0 ≤ ∑ s : S, Measure.gibbs μ W
              (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) :=
            Finset.sum_nonneg fun s _ ↦ gibbs_nonneg hW
              (obs_sq (obs_add (obs_smul t (obs_gibbsFluctProj μ hW s hvk))
                (obs_gibbsFluctProj μ hW s hu))) (fun _ ↦ sq_nonneg _)
          have hterm : ∀ s : S, Measure.gibbs μ W
              (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
              t ^ 2 * Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s vk ω) ^ 2) +
                2 * t * Measure.gibbs μ W
                  (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω) +
                Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s u ω) ^ 2) := by
            intro s
            have hpvk := obs_gibbsFluctProj μ hW s hvk
            have hpu := obs_gibbsFluctProj μ hW s hu
            have hexp : (fun ω ↦ (t * gibbsFluctProj μ W s vk ω + gibbsFluctProj μ W s u ω) ^ 2) =
                fun ω ↦ t ^ 2 * (gibbsFluctProj μ W s vk ω) ^ 2 +
                  (2 * t * (gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω) +
                    (gibbsFluctProj μ W s u ω) ^ 2) := by funext ω; ring
            rw [hexp, gibbs_add hW (obs_smul (t ^ 2) (obs_sq hpvk))
                (obs_add (obs_smul (2 * t) (obs_mul hpvk hpu)) (obs_sq hpu)),
              gibbs_smul (t ^ 2) W _,
              gibbs_add hW (obs_smul (2 * t) (obs_mul hpvk hpu)) (obs_sq hpu),
              gibbs_smul (2 * t) W _]
            ring
          simp_rw [hterm] at hnn
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum] at hnn
          unfold heatBathDirichlet
          unfold gibbsFluctProj at hnn ⊢
          linarith
        set A := heatBathDirichlet μ W vk
        set B := ∑ s : S, Measure.gibbs μ W
          (fun ω ↦ gibbsFluctProj μ W s vk ω * gibbsFluctProj μ W s u ω)
        set C := heatBathDirichlet μ W u
        have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ ↦
          gibbs_nonneg hW (obs_sq (obs_gibbsFluctProj μ hW s hvk)) (fun _ ↦ sq_nonneg _)
        rcases eq_or_lt_of_le hA0 with hAz | hAp
        · by_contra hcon
          have hBne : B ≠ 0 := by intro hB0; rw [hB0, ← hAz] at hcon; norm_num at hcon
          have hsp := hdisc (-(C + 1) / (2 * B))
          rw [← hAz, zero_mul, zero_add] at hsp
          have hc : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
          linarith
        · have hsp := hdisc (-B / A)
          have hc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
            field_simp [hAp.ne']; ring
          rw [hc] at hsp
          have hm := mul_le_mul_of_nonneg_left hsp hAp.le
          have hs : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by field_simp [hAp.ne']
          linarith
      have hbil_vk := hH_bilin hvk hu
      rw [hbil_vk.1, hbil_vk.2] at hcs_sum_S
      have hHv_pt : (fun ω ↦ H_op vk ω * u ω) = fun ω ↦ (u ω - T^[k] u ω) * u ω := by
        funext ω; rw [hHv_eq k ω]
      have hHv_sq : (fun ω ↦ (H_op vk ω) ^ 2) = fun ω ↦ (u ω - T^[k] u ω) ^ 2 := by
        funext ω; rw [hHv_eq k ω]
      rw [hHv_pt] at hcs_sum_S
      have hop_vk := hop hvk
      rw [hHv_sq] at hop_vk
      calc γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2
          ≤ γ * (heatBathDirichlet μ W vk * heatBathDirichlet μ W u) :=
            mul_le_mul_of_nonneg_left hcs_sum_S hγ.le
        _ = (γ * heatBathDirichlet μ W vk) * heatBathDirichlet μ W u := by ring
        _ ≤ Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) * heatBathDirichlet μ W u :=
            mul_le_mul_of_nonneg_right hop_vk hDu_nn
    have hr_sq_zero : Tendsto (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2))
        atTop (𝓝 0) := by
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul
        (NS * (M / m) ^ 3 * heatBathDirichlet μ W u)
      rw [mul_zero] at hlim
      exact squeeze_zero (fun k ↦ gibbs_nonneg hW (obs_sq (hr_obs k)) (fun _ ↦ sq_nonneg _))
        hr_l2_le hlim
    have hr_u_zero : Tendsto (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω))
        atTop (𝓝 0) := by
      have hsq_zero : Tendsto
          (fun k : ℕ ↦ (Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) ^ 2)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun k ↦ gibbs_cauchy_schwarz μ hW (hr_obs k) hu)
          (by simpa using hr_sq_zero.mul_const (Measure.gibbs μ W (fun ω ↦ u ω ^ 2)))
      have hcont := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simp only [Real.sqrt_zero] at hcont
      change Tendsto (fun k : ℕ ↦
          Real.sqrt ((Measure.gibbs μ W fun ω ↦ T^[k] u ω * u ω) ^ 2))
        atTop (𝓝 0) at hcont
      have habs : (fun k : ℕ ↦ |Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)|) =
          (fun k : ℕ ↦ Real.sqrt ((Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) ^ 2)) := by
        funext k; exact (Real.sqrt_sq_eq_abs _).symm
      rw [← habs] at hcont
      exact squeeze_zero_norm (fun k ↦ le_of_eq (Real.norm_eq_abs _)) hcont
    set U2 := Measure.gibbs μ W (fun ω ↦ u ω ^ 2)
    have hLHS_lim : Tendsto
        (fun k : ℕ ↦ γ * (Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω)) ^ 2)
        atTop (𝓝 (γ * U2 ^ 2)) := by
      have hpt : ∀ k : ℕ, Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) * u ω) =
          U2 - Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω) := by
        intro k
        have hexp : (fun ω ↦ (u ω - T^[k] u ω) * u ω) =
            fun ω ↦ u ω ^ 2 - T^[k] u ω * u ω := by funext ω; ring
        rw [hexp, Measure.gibbs_sub (μ := μ) hW (obs_sq hu) (obs_mul (hr_obs k) hu)]
      simp_rw [hpt]
      have hsub : Tendsto (fun k : ℕ ↦ U2 - Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω))
          atTop (𝓝 (U2 - 0)) := tendsto_const_nhds.sub hr_u_zero
      rw [sub_zero] at hsub
      exact (hsub.pow 2).const_mul γ
    have hRHS_lim : Tendsto
        (fun k : ℕ ↦ Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) *
          heatBathDirichlet μ W u)
        atTop (𝓝 (U2 * heatBathDirichlet μ W u)) := by
      have hpt : ∀ k : ℕ, Measure.gibbs μ W (fun ω ↦ (u ω - T^[k] u ω) ^ 2) =
          (U2 - 2 * Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) +
            Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2) := by
        intro k
        have hexp : (fun ω ↦ (u ω - T^[k] u ω) ^ 2) =
            fun ω ↦ (u ω ^ 2 - 2 * (T^[k] u ω * u ω)) + (T^[k] u ω) ^ 2 := by funext ω; ring
        rw [hexp, gibbs_add hW
            (obs_sub (obs_sq hu) (obs_smul 2 (obs_mul (hr_obs k) hu))) (obs_sq (hr_obs k)),
          Measure.gibbs_sub (μ := μ) hW (obs_sq hu) (obs_smul 2 (obs_mul (hr_obs k) hu)),
          gibbs_smul 2 W _]
      simp_rw [hpt]
      have h1 : Tendsto
          (fun k : ℕ ↦ (U2 - 2 * Measure.gibbs μ W (fun ω ↦ T^[k] u ω * u ω)) +
            Measure.gibbs μ W (fun ω ↦ (T^[k] u ω) ^ 2))
          atTop (𝓝 ((U2 - 2 * 0) + 0)) :=
        (tendsto_const_nhds.sub (hr_u_zero.const_mul 2)).add hr_sq_zero
      have h2 : (U2 - 2 * 0) + 0 = U2 := by ring
      rw [h2] at h1
      exact h1.mul_const (heatBathDirichlet μ W u)
    have hlim_le : γ * U2 ^ 2 ≤ U2 * heatBathDirichlet μ W u :=
      le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hseq_ineq)
    have hU2_nn : 0 ≤ U2 := gibbs_nonneg (μ := μ) hW (obs_sq hu) (fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hU2_nn with hU2_0 | hU2_pos
    · rw [← hU2_0, mul_zero]; exact hDu_nn
    · have hrew : U2 * (γ * U2) ≤ U2 * heatBathDirichlet μ W u := by linarith
      exact le_of_mul_le_mul_left hrew hU2_pos

/-- **KHIC1d (`knabe_exactOverlap_poincare` — Campaign `69.73` Exact-Overlap Heat-Bath Form):**
    If every coordinate belongs to `n` patches (`1 ≤ n`), every interacting pair `s ≠ t`
    (`¬ NonInteractingPair W s t`) belongs together to **exactly** `N_*` patches (`1 ≤ N_* ≤ n`),
    every non-interacting pair `s ≠ t` belongs together to **at most** `N_*` patches, and each
    patch `B i` satisfies the operator-square bound at `Γ`, then whenever
    `0 < ((n : ℝ) * Γ - ((n - N_* : ℕ) : ℝ)) / (N_* : ℝ)`, that exact constant lower-bounds the
    global heat-bath Poincaré gap (`((m + 1) / m)(Γ - 1 / (m + 1))` on `m⁴` cubes,
    `6 (Γ - 5 / 6)` on plaquette patches). -/
theorem knabe_exactOverlap_poincare
    {S ι : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : ι → Finset S) {n N_star : ℕ} (hN_pos : 1 ≤ N_star) (hN_le : N_star ≤ n)
    (hcov_one : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card = n)
    (hcov_int : ∀ s t : S, s ≠ t → ¬ NonInteractingPair W s t →
      (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card = N_star)
    (hcov_nonint : ∀ s t : S, NonInteractingPair W s t →
      (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card ≤ N_star)
    {Γ : ℝ}
    (hpatch_op : ∀ (i : ι) {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      Γ * (∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2)) ≤
        Measure.gibbs μ W (fun ω ↦ (∑ s ∈ B i, gibbsFluctProj μ W s g ω) ^ 2))
    (hγ_pos : 0 < ((n : ℝ) * Γ - ((n - N_star : ℕ) : ℝ)) / (N_star : ℝ))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    (((n : ℝ) * Γ - ((n - N_star : ℕ) : ℝ)) / (N_star : ℝ)) * gibbsVar μ W h ≤
      heatBathDirichlet μ W h := by
  refine knabe_heatBath_poincare_of_operatorSq μ hW hγ_pos (fun {g Kg} hg ↦ ?_) hh
  have hNs_pos : (0 : ℝ) < (N_star : ℝ) := by exact_mod_cast hN_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hNs_pos]
  let Ip : S → S → ℝ := fun s t ↦
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω)
  have hsq_exp : ∀ A : Finset S,
      Measure.gibbs μ W (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        ∑ s ∈ A, ∑ t ∈ A, Ip s t := by
    intro A
    have hpt : (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        fun ω ↦ ∑ s ∈ A, ∑ t ∈ A,
          gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum A hW (fun s _ ↦ obs_finset_sum A fun t _ ↦
      obs_mul (obs_gibbsFluctProj μ hW s hg) (obs_gibbsFluctProj μ hW t hg))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum A hW fun t _ ↦
      obs_mul (obs_gibbsFluctProj μ hW s hg) (obs_gibbsFluctProj μ hW t hg)
  have hpatch_sum : Γ * ((n : ℝ) * heatBathDirichlet μ W g) ≤
      ∑ s : S, ∑ t : S,
        ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
    have h1 : Γ * (∑ i : ι, ∑ s ∈ B i, Ip s s) ≤
        ∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hop_i := hpatch_op i hg
      rw [hsq_exp (B i)] at hop_i
      simpa [Ip, sq] using hop_i
    have hL_count : (∑ i : ι, ∑ s ∈ B i, Ip s s) = (n : ℝ) * heatBathDirichlet μ W g := by
      have hswap : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
          ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := by
        have hsum_i : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
            ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
        rw [hsum_i, Finset.sum_comm]
      rw [hswap]
      have hinner : ∀ s : S, (∑ i : ι, if s ∈ B i then Ip s s else 0) = (n : ℝ) * Ip s s := by
        intro s
        rw [← Finset.sum_filter, Finset.sum_const, hcov_one s, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
      unfold heatBathDirichlet Ip
      dsimp only [gibbsFluctProj]
      simp_rw [sq]
    have hR_count : (∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
        ∑ s : S, ∑ t : S,
          ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
      have hpt : ∀ i : ι, (∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
          ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
        intro i
        calc (∑ s ∈ B i, ∑ t ∈ B i, Ip s t)
            = ∑ s : S, if s ∈ B i then (∑ t ∈ B i, Ip s t) else 0 := by
                rw [← Finset.sum_filter, Finset.filter_univ_mem]
          _ = ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                by_cases hs : s ∈ B i
                · simp only [hs, true_and, ↓reduceIte]
                  rw [← Finset.sum_filter, Finset.filter_univ_mem]
                · simp [hs]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hL_count, hR_count] at h1
    linarith
  have hglobal_exp : Measure.gibbs μ W
      (fun ω ↦ (∑ s : S, gibbsFluctProj μ W s g ω) ^ 2) * (N_star : ℝ) =
      ∑ s : S, ∑ t : S, (N_star : ℝ) * Ip s t := by
    rw [hsq_exp Finset.univ, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum Finset.univ (Ip s) (N_star : ℝ)
  rw [hglobal_exp]
  have hterm_cmp : ∀ s t : S,
      ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s = t then ((n - N_star : ℕ) : ℝ) * Ip s s else 0) ≤
        (N_star : ℝ) * Ip s t := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simp only [and_self, hcov_one s, ↓reduceIte]
      rw [Nat.cast_sub hN_le]
      ring_nf
      exact le_rfl
    · simp only [hst, ↓reduceIte, sub_zero]
      by_cases hni : NonInteractingPair W s t
      · have hip_nn : 0 ≤ Ip s t := by
          dsimp [Ip]
          rw [(gibbsFluctProj_comm_and_inner_nonneg μ hW hni hg).2.2]
          exact gibbs_nonneg hW
            (obs_sq (obs_gibbsFluctProj μ hW s (obs_gibbsFluctProj μ hW t hg)))
            (fun _ ↦ sq_nonneg _)
        have hc_le : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) ≤
            (N_star : ℝ) := by exact_mod_cast hcov_nonint s t hni
        exact mul_le_mul_of_nonneg_right hc_le hip_nn
      · rw [hcov_int s t hst hni]
  have hsum_cmp : (∑ s : S, ∑ t : S,
      (((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s = t then ((n - N_star : ℕ) : ℝ) * Ip s s else 0))) ≤
      ∑ s : S, ∑ t : S, (N_star : ℝ) * Ip s t :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hterm_cmp s t
  have hdiag_sum : (∑ s : S, ∑ t : S,
      if s = t then ((n - N_star : ℕ) : ℝ) * Ip s s else 0) =
      ((n - N_star : ℕ) : ℝ) * heatBathDirichlet μ W g := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum]
    unfold heatBathDirichlet Ip
    dsimp only [gibbsFluctProj]
    simp_rw [sq]
  simp_rw [Finset.sum_sub_distrib] at hsum_cmp
  linarith

/-- **KHIC1e (`knabe_variableOverlap_poincare` — Variable-Overlap Finite-Range Heat-Bath Form):**
    If every coordinate belongs to `n` patches (`1 ≤ n`), every interacting pair `s ≠ t`
    (`¬ NonInteractingPair W s t`) belongs together to **at least** `N_lo` patches (`N_lo ≤ n`),
    every coordinate's interacting neighbors lie in a finite set `N_int s` of size `≤ D_int`,
    and each patch `B i` satisfies the operator-square bound at `Γ`, then whenever
    `0 < Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ)`, that constant lower-bounds the
    global heat-bath Poincaré gap (requiring zero overlap upper bound on non-interacting pairs). -/
theorem knabe_variableOverlap_poincare
    {S ι : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (B : ι → Finset S) (N_int : S → Finset S)
    {n N_lo D_int : ℕ} (hn_pos : 1 ≤ n) (hN_le : N_lo ≤ n)
    (hcov_one : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card = n)
    (hcov_int_lo : ∀ s t : S, s ≠ t → ¬ NonInteractingPair W s t →
      N_lo ≤ (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NonInteractingPair W s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {Γ : ℝ}
    (hpatch_op : ∀ (i : ι) {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      Γ * (∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (gibbsFluctProj μ W s g ω) ^ 2)) ≤
        Measure.gibbs μ W (fun ω ↦ (∑ s ∈ B i, gibbsFluctProj μ W s g ω) ^ 2))
    (hγ_pos : 0 < Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    (Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ)) * gibbsVar μ W h ≤
      heatBathDirichlet μ W h := by
  classical
  refine knabe_heatBath_poincare_of_operatorSq μ hW hγ_pos (fun {g Kg} hg ↦ ?_) hh
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrew : (Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ) / (n : ℝ)) *
      heatBathDirichlet μ W g =
      ((n : ℝ) * Γ - ((n - N_lo : ℕ) : ℝ) * (D_int : ℝ)) *
        heatBathDirichlet μ W g / (n : ℝ) := by
    field_simp [hn_r.ne']
  rw [hrew, div_le_iff₀ hn_r]
  let Ip : S → S → ℝ := fun s t ↦
    Measure.gibbs μ W (fun ω ↦ gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω)
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := by
    intro s t
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (obs_gibbsFluctProj μ hW s hg) (obs_gibbsFluctProj μ hW t hg)))
      (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (gibbsFluctProj μ W s g ω + gibbsFluctProj μ W t g ω) ^ 2) =
        fun ω ↦ ((gibbsFluctProj μ W s g ω * gibbsFluctProj μ W s g ω) +
          (gibbsFluctProj μ W t g ω * gibbsFluctProj μ W t g ω)) +
          2 * (gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω) := by
      funext ω; ring
    have hps := obs_gibbsFluctProj μ hW s hg
    have hpt := obs_gibbsFluctProj μ hW t hg
    rw [hexp, gibbs_add hW (obs_add (obs_mul hps hps) (obs_mul hpt hpt))
        (obs_smul 2 (obs_mul hps hpt)),
      gibbs_add hW (obs_mul hps hps) (obs_mul hpt hpt),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]
    linarith
  have hsq_exp : ∀ A : Finset S,
      Measure.gibbs μ W (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        ∑ s ∈ A, ∑ t ∈ A, Ip s t := by
    intro A
    have hpt : (fun ω ↦ (∑ s ∈ A, gibbsFluctProj μ W s g ω) ^ 2) =
        fun ω ↦ ∑ s ∈ A, ∑ t ∈ A,
          gibbsFluctProj μ W s g ω * gibbsFluctProj μ W t g ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum A hW (fun s _ ↦ obs_finset_sum A fun t _ ↦
      obs_mul (obs_gibbsFluctProj μ hW s hg) (obs_gibbsFluctProj μ hW t hg))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum A hW fun t _ ↦
      obs_mul (obs_gibbsFluctProj μ hW s hg) (obs_gibbsFluctProj μ hW t hg)
  have hpatch_sum : (n : ℝ) * Γ * heatBathDirichlet μ W g ≤
      ∑ s : S, ∑ t : S,
        ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
    have h1 : Γ * (∑ i : ι, ∑ s ∈ B i, Ip s s) ≤
        ∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hop_i := hpatch_op i hg
      rw [hsq_exp (B i)] at hop_i
      simpa [Ip, sq] using hop_i
    have hL_count : (∑ i : ι, ∑ s ∈ B i, Ip s s) = (n : ℝ) * heatBathDirichlet μ W g := by
      have hswap : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
          ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := by
        have hsum_i : (∑ i : ι, ∑ s ∈ B i, Ip s s) =
            ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
        rw [hsum_i, Finset.sum_comm]
      rw [hswap]
      have hinner : ∀ s : S, (∑ i : ι, if s ∈ B i then Ip s s else 0) = (n : ℝ) * Ip s s := by
        intro s
        rw [← Finset.sum_filter, Finset.sum_const, hcov_one s, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum]
      unfold heatBathDirichlet Ip
      dsimp only [gibbsFluctProj]
      simp_rw [sq]
    have hR_count : (∑ i : ι, ∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
        ∑ s : S, ∑ t : S,
          ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t := by
      have hpt : ∀ i : ι, (∑ s ∈ B i, ∑ t ∈ B i, Ip s t) =
          ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
        intro i
        calc (∑ s ∈ B i, ∑ t ∈ B i, Ip s t)
            = ∑ s : S, if s ∈ B i then (∑ t ∈ B i, Ip s t) else 0 := by
                rw [← Finset.sum_filter, Finset.filter_univ_mem]
          _ = ∑ s : S, ∑ t : S, if s ∈ B i ∧ t ∈ B i then Ip s t else 0 := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                by_cases hs : s ∈ B i
                · simp only [hs, true_and, ↓reduceIte]
                  rw [← Finset.sum_filter, Finset.filter_univ_mem]
                · simp [hs]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hL_count, hR_count] at h1
    linarith
  have hglobal_exp : Measure.gibbs μ W
      (fun ω ↦ (∑ s : S, gibbsFluctProj μ W s g ω) ^ 2) * (n : ℝ) =
      ∑ s : S, ∑ t : S, (n : ℝ) * Ip s t := by
    rw [hsq_exp Finset.univ, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum Finset.univ (Ip s) (n : ℝ)
  rw [hglobal_exp]
  set δn : ℝ := ((n - N_lo : ℕ) : ℝ)
  have hδn_nn : 0 ≤ δn := Nat.cast_nonneg _
  have hpair_diff : ∀ s t : S,
      ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) ≤
        (n : ℝ) * Ip s t := by
    intro s t
    have hc_le_n : ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) ≤ (n : ℝ) := by
      have hsub : (Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i) ⊆
          Finset.univ.filter fun i : ι ↦ s ∈ B i :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (hcov_one s)
    by_cases hst : s = t
    · subst hst
      simp [hcov_one s]
    · by_cases hni : NonInteractingPair W s t
      · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, sub_zero]
        have hip_nn : 0 ≤ Ip s t := by
          dsimp [Ip]
          rw [(gibbsFluctProj_comm_and_inner_nonneg μ hW hni hg).2.2]
          exact gibbs_nonneg hW
            (obs_sq (obs_gibbsFluctProj μ hW s (obs_gibbsFluctProj μ hW t hg)))
            (fun _ ↦ sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hc_le_n hip_nn
      · simp only [hst, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        have hc_ge : (N_lo : ℝ) ≤
            ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) := by
          exact_mod_cast hcov_int_lo s t hst hni
        have hgap_le : (n : ℝ) -
            ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) ≤ δn := by
          dsimp [δn]; rw [Nat.cast_sub hN_le]; linarith
        have hgap_nn : 0 ≤ (n : ℝ) -
            ((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) := by linarith
        have hsum_nn : 0 ≤ (Ip s s + Ip t t) / 2 := by
          have hs0 := gibbs_nonneg (μ := μ) hW (obs_sq (obs_gibbsFluctProj μ hW s hg))
            (fun _ ↦ sq_nonneg _)
          have ht0 := gibbs_nonneg (μ := μ) hW (obs_sq (obs_gibbsFluctProj μ hW t hg))
            (fun _ ↦ sq_nonneg _)
          dsimp [Ip]; simp_rw [← sq]; linarith
        have hcs := hIp_cs s t
        nlinarith
  have hpen_le : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) ≤
      δn * (D_int : ℝ) * heatBathDirichlet μ W g := by
    have hsplit : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0) =
        (δn / 2) * (∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip s s else 0) +
        (δn / 2) * (∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip t t else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    have hsym_cond : ∀ s t : S,
        (s ≠ t ∧ ¬ NonInteractingPair W s t) ↔ (t ≠ s ∧ ¬ NonInteractingPair W t s) :=
      fun s t ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 (nonInteractingPair_symm h)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 (nonInteractingPair_symm h)⟩⟩
    have heq_sums : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip t t else 0) =
        ∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip s s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hc : s ≠ t ∧ ¬ NonInteractingPair W s t
      · have hc' := (hsym_cond s t).mp hc
        simp [hc, hc']
      · have hc' : ¬ (t ≠ s ∧ ¬ NonInteractingPair W t s) := fun h ↦ hc ((hsym_cond s t).mpr h)
        simp [hc, hc']
    rw [hsplit, heq_sums]
    have hrow_s : ∀ s : S,
        (∑ t : S, if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip s s else 0) ≤
          (D_int : ℝ) * Ip s s := by
      intro s
      have hs0 : 0 ≤ Ip s s := by
        dsimp [Ip]; simp_rw [← sq]
        exact gibbs_nonneg hW (obs_sq (obs_gibbsFluctProj μ hW s hg)) (fun _ ↦ sq_nonneg _)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hs0
      have hsub : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NonInteractingPair W s t) ⊆
          N_int s := fun t ht ↦
        hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card s)
    have hsum_s : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip s s else 0) ≤
        (D_int : ℝ) * heatBathDirichlet μ W g := by
      calc (∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NonInteractingPair W s t then Ip s s else 0)
          ≤ ∑ s : S, (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow_s s
        _ = (D_int : ℝ) * heatBathDirichlet μ W g := by
            rw [← Finset.mul_sum]
            unfold heatBathDirichlet Ip
            dsimp only [gibbsFluctProj]
            simp_rw [sq]
    nlinarith
  have hsum_cmp : (∑ s : S, ∑ t : S,
      (((Finset.univ.filter fun i : ι ↦ s ∈ B i ∧ t ∈ B i).card : ℝ) * Ip s t -
        (if s ≠ t ∧ ¬ NonInteractingPair W s t then δn * ((Ip s s + Ip t t) / 2) else 0))) ≤
      ∑ s : S, ∑ t : S, (n : ℝ) * Ip s t :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hpair_diff s t
  simp_rw [Finset.sum_sub_distrib] at hsum_cmp
  linarith

end
end KHIC1Scope

section KHIC2Scope

open MeasureTheory Finset Filter Topology Matrix
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D

noncomputable section

/-! ## Section 2 (`KHIC2`): Campaign `69.71` Theorem `IZ-COMM` Commutator Schrödinger Floor -/

/-- Two-matrix inner-zone Kogut–Susskind commutator Schrödinger quadratic form
    `(1/2) ∫∫ (‖∇_X ψ‖² + ‖∇_Y ψ‖² + g_ym² ‖[X̂, Ŷ]‖_F² ψ²) dX dY`. -/
def izCommEnergy {d n : ℕ} (e : Fin n → Matrix (Fin d) (Fin d) ℂ) (g_ym : ℝ)
    (ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (dψX dψY : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
    ((∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
      g_ym ^ 2 * frobNorm
        ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
          (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 * (ψ p) ^ 2)

/-- Strictly positive Lüscher–Simon `g_ym ^ (2/3)` ground-state energy floor for `izCommEnergy`. -/
def izCommFloor (n : ℕ) (κ_kill g_ym : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((Real.sqrt ((n : ℝ) * κ_kill) * g_ym / 32) ^ (1 / 3 : ℝ)) ^ 2

private lemma hasCompactSupport_of_cube_vanish {n : ℕ} {B : ℝ}
    {F : (Fin n → ℝ) → ℝ} (hvan : ∀ x : Fin n → ℝ, (∃ k : Fin n, B ≤ |x k|) → F x = 0) :
    HasCompactSupport F := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine HasCompactSupport.intro hK fun x hx ↦ ?_
  apply hvan x
  by_contra hall
  push Not at hall
  apply hx
  intro k _
  exact abs_le.mp (hall k).le

private lemma hasCompactSupport_prod_of_cube_vanish {n : ℕ} {B : ℝ}
    {F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    (hvan : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      (∃ k : Fin n, B ≤ |p.1 k| ∨ B ≤ |p.2 k|) → F p = 0) :
    HasCompactSupport F := by
  let K₁ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hK : IsCompact (K₁ ×ˢ K₁) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine HasCompactSupport.intro hK fun p hp ↦ ?_
  apply hvan p
  by_contra hall
  push Not at hall
  apply hp
  refine ⟨fun k _ ↦ abs_le.mp (hall k).1.le, fun k _ ↦ abs_le.mp (hall k).2.le⟩

private lemma deriv_vanish_outside_expanded_cube {n : ℕ} (i : Fin n) {R : ℝ}
    {Φ dΦ : (Fin n → ℝ) → ℝ}
    (hvan : ∀ x : Fin n → ℝ, (∃ k : Fin n, R ≤ |x k|) → Φ x = 0)
    (hderiv : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ Φ (Function.update x i s)) (dΦ (Function.update x i t)) t) :
    ∀ x : Fin n → ℝ, (∃ k : Fin n, R + 1 ≤ |x k|) → dΦ x = 0 := by
  intro x ⟨k₀, hk₀⟩
  have h0_ev : (fun s : ℝ ↦ Φ (Function.update x i s)) =ᶠ[𝓝 (x i)] fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun s hs ↦ hvan (Function.update x i s) ⟨k₀, ?_⟩⟩
    rw [Real.dist_eq] at hs
    by_cases hki : k₀ = i
    · subst hki
      rw [Function.update_self]
      have htri := abs_sub_le (x k₀) s 0
      simp only [sub_zero, abs_sub_comm] at htri
      linarith
    · rw [Function.update_of_ne hki]
      linarith
  have hd0 : HasDerivAt (fun s ↦ Φ (Function.update x i s)) 0 (x i) :=
    (hasDerivAt_const (x i) (0 : ℝ)).congr_of_eventuallyEq h0_ev
  have hd1 := hderiv x (x i)
  rw [Function.update_eq_self] at hd1
  exact hd1.unique hd0

private lemma integral_coord_deriv_eq_zero {n : ℕ} (i : Fin n) {R : ℝ} (hR : 0 < R)
    {Φ dΦ : (Fin n → ℝ) → ℝ} (hΦ_cont : Continuous Φ) (hdΦ_cont : Continuous dΦ)
    (hvan : ∀ x : Fin n → ℝ, (∃ k : Fin n, R ≤ |x k|) → Φ x = 0)
    (hderiv : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ Φ (Function.update x i s)) (dΦ (Function.update x i t)) t) :
    (∫ x : Fin n → ℝ, dΦ x) = 0 := by
  have hd_van := deriv_vanish_outside_expanded_cube i hvan hderiv
  have hd_int : Integrable dΦ volume :=
    hdΦ_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_cube_vanish hd_van)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving me.symm (volume.prod volume) volume :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
  have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ dΦ (me.symm p)) (volume.prod volume) := by
    change Integrable (dΦ ∘ me.symm) (volume.prod volume)
    rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
  rw [MeasureTheory.integral_prod_symm _ hint_p]
  have hinner_zero : ∀ y : Fin m → ℝ, (∫ s : ℝ, dΦ (me.symm (s, y))) = 0 := by
    intro y
    let x₀ : Fin (m + 1) → ℝ := me.symm (0, y)
    have hsym_upd : ∀ s : ℝ, me.symm (s, y) = Function.update x₀ i s := by
      intro s
      funext k
      by_cases hki : k = i
      · subst hki
        simp [me, x₀, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [me, x₀, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
    simp_rw [hsym_upd]
    set B := R + 1
    have hB_pos : 0 < B := by linarith
    have hle_B : -B ≤ B := by linarith
    have hcompl_zero : ∀ s : ℝ, s ∉ Set.Ioc (-B) B → dΦ (Function.update x₀ i s) = 0 := by
      intro s hs
      refine hd_van (Function.update x₀ i s) ⟨i, ?_⟩
      rw [Function.update_self]
      by_contra hlt
      rcases abs_lt.mp (not_le.mp hlt) with ⟨h1, h2⟩
      exact hs ⟨h1, h2.le⟩
    have hupd_cont : Continuous (fun s : ℝ ↦ dΦ (Function.update x₀ i s)) :=
      hdΦ_cont.comp (continuous_pi fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact continuous_id'
        · simp only [Function.update_of_ne hk]; exact continuous_const)
    have hΦ_upd_cont : Continuous (fun s : ℝ ↦ Φ (Function.update x₀ i s)) :=
      hΦ_cont.comp (continuous_pi fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact continuous_id'
        · simp only [Function.update_of_ne hk]; exact continuous_const)
    have h1d_int : Integrable (fun s : ℝ ↦ dΦ (Function.update x₀ i s)) volume := by
      refine hupd_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := -B) (b := B)) fun s hs ↦ ?_
      refine hd_van (Function.update x₀ i s) ⟨i, ?_⟩
      rw [Function.update_self]
      by_contra hlt
      exact hs (abs_le.mp (not_le.mp hlt).le)
    have hset_eq : (∫ s : ℝ, dΦ (Function.update x₀ i s)) =
        ∫ s in Set.Ioc (-B) B, dΦ (Function.update x₀ i s) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Ioc (-B) B
      · simp [hs]
      · simp [hs, hcompl_zero s hs]
    rw [hset_eq, ← intervalIntegral.integral_of_le hle_B]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_B
      hΦ_upd_cont.continuousOn (fun s _ ↦ hderiv x₀ s) h1d_int.intervalIntegrable
    have htop0 : Φ (Function.update x₀ i B) = 0 :=
      hvan _ ⟨i, by rw [Function.update_self, abs_of_pos hB_pos]; dsimp [B]; linarith⟩
    have hbot0 : Φ (Function.update x₀ i (-B)) = 0 :=
      hvan _ ⟨i, by rw [Function.update_self, abs_neg, abs_of_pos hB_pos]; dsimp [B]; linarith⟩
    rw [hftc, htop0, hbot0, sub_self]
  simp_rw [hinner_zero, MeasureTheory.integral_zero]

private lemma frobInner_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  rw [frobInner_apply_sum, frobInner_apply_sum, frobInner_apply_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]; ring

private lemma frobInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_apply_sum, frobInner_apply_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobNorm_sq_eq_frobInner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A ^ 2 = frobInner A A := by
  unfold frobNorm
  refine Real.sq_sqrt ?_
  rw [frobInner_apply_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma frobNorm_smul_add_sq_of_ortho {d : ℕ} (a : ℝ)
    (V Z : Matrix (Fin d) (Fin d) ℂ) (horth : frobInner V Z = 0) :
    frobNorm (a • V + Z) ^ 2 = a ^ 2 * frobNorm V ^ 2 + frobNorm Z ^ 2 := by
  have h1 : frobInner (a • V) (a • V + Z) = a ^ 2 * frobInner V V := by
    rw [frobInner_smul_left, frobInner_symm V _, frobInner_add_left, frobInner_smul_left,
      frobInner_symm Z V, horth]
    ring
  have h2 : frobInner Z (a • V + Z) = frobInner Z Z := by
    rw [frobInner_symm Z _, frobInner_add_left, frobInner_smul_left, horth]
    ring
  rw [frobNorm_sq_eq_frobInner, frobInner_add_left, h1, h2,
    ← frobNorm_sq_eq_frobInner V, ← frobNorm_sq_eq_frobInner Z]

private lemma izComm_inner_Y_slice
    {d n : ℕ} (hn_ge3 : 3 ≤ n)
    (e : Fin n → Matrix (Fin d) (Fin d) ℂ)
    {κ_kill g_ym R : ℝ} (hκ_pos : 0 < κ_kill) (hg_pos : 0 < g_ym) (hR : 0 < R)
    (hcas_lb : ∀ X : Fin n → ℝ,
      κ_kill * (∑ i : Fin n, (X i) ^ 2) ≤
        ∑ j : Fin n, frobNorm ((∑ i : Fin n, X i • e i) * e j -
          e j * (∑ i : Fin n, X i • e i)) ^ 2)
    (ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (dψY : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdY_cont : ∀ i, Continuous (dψY i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivY : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
        (dψY i (X, Function.update Y i t)) t)
    (X : Fin n → ℝ) :
    (g_ym * Real.sqrt (κ_kill / (n : ℝ))) * Real.sqrt (∑ i : Fin n, (X i) ^ 2) *
      (∫ Y : Fin n → ℝ, (ψ (X, Y)) ^ 2) ≤
      ∫ Y : Fin n → ℝ,
        ((∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
          g_ym ^ 2 * frobNorm
            ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
              (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
            (ψ (X, Y)) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set κ_eff : ℝ := g_ym * Real.sqrt (κ_kill / (n : ℝ))
  set normX := Real.sqrt (∑ i : Fin n, (X i) ^ 2)
  have hψX_cont : Continuous (fun Y : Fin n → ℝ ↦ ψ (X, Y)) :=
    hψ_cont.comp (continuous_const.prodMk continuous_id)
  have hψX_van : ∀ Y : Fin n → ℝ, (∃ k : Fin n, R ≤ |Y k|) → ψ (X, Y) = 0 :=
    fun Y ⟨k, hk⟩ ↦ hsupp (X, Y) ⟨k, Or.inr hk⟩
  have hψX2_int : Integrable (fun Y : Fin n → ℝ ↦ (ψ (X, Y)) ^ 2) volume :=
    (hψX_cont.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_cube_vanish (B := R) fun Y hY ↦ by simp [hψX_van Y hY])
  have hrhs_cont : Continuous (fun Y : Fin n → ℝ ↦
      (∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
            (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
          (ψ (X, Y)) ^ 2) := by
    refine (continuous_finsetSum Finset.univ fun i _ ↦
        ((hdY_cont i).comp (continuous_const.prodMk continuous_id)).pow 2).add ?_
    have hlinY : Continuous (fun Y : Fin n → ℝ ↦ ∑ j : Fin n, Y j • e j) :=
      continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
    have hcomm_c : Continuous (fun Y : Fin n → ℝ ↦
        (∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
          (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) :=
      (continuous_const.mul hlinY).sub (hlinY.mul continuous_const)
    exact ((continuous_const.mul ((continuous_frobNorm.comp hcomm_c).pow 2)).mul
      (hψX_cont.pow 2))
  have hrhs_int : Integrable (fun Y : Fin n → ℝ ↦
      (∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
            (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
          (ψ (X, Y)) ^ 2) volume := by
    refine hrhs_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_cube_vanish (B := R + 1) fun Y ⟨k₀, hk₀⟩ ↦ ?_)
    have hψ0 : ψ (X, Y) = 0 := hψX_van Y ⟨k₀, by linarith⟩
    have hdY0 : ∀ i : Fin n, dψY i (X, Y) = 0 := fun i ↦
      deriv_vanish_outside_expanded_cube i (dΦ := fun Y' ↦ dψY i (X, Y'))
        hψX_van (fun Y' t ↦ hderivY i X Y' t) Y ⟨k₀, hk₀⟩
    simp [hψ0, hdY0]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i : Fin n, (X i) ^ 2)) with hX0 | hX_pos
  · change 0 = normX at hX0
    rw [← hX0, mul_zero, zero_mul]
    exact MeasureTheory.integral_nonneg fun Y ↦ add_nonneg
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  · let Xhat : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin n, X i • e i
    have hsum_comm : κ_kill * normX ^ 2 ≤
        ∑ j : Fin n, frobNorm (Xhat * e j - e j * Xhat) ^ 2 := by
      dsimp [normX, Xhat]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcas_lb X
    have hex_j : ∃ b₀ ∈ (Finset.univ : Finset (Fin n)),
        κ_kill * normX ^ 2 / (n : ℝ) ≤
          frobNorm (Xhat * e b₀ - e b₀ * Xhat) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : (∑ j : Fin n, frobNorm (Xhat * e j - e j * Xhat) ^ 2) <
          ∑ _j : Fin n, (κ_kill * normX ^ 2 / (n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hall
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne'] at hlt
      linarith
    obtain ⟨b₀, _, hb₀⟩ := hex_j
    set V₀ := Xhat * e b₀ - e b₀ * Xhat
    have hfv_nn : 0 ≤ frobNorm V₀ := by unfold frobNorm; exact Real.sqrt_nonneg _
    have hV₀_pos : 0 < frobNorm V₀ := by
      have hpos_sq : 0 < κ_kill * normX ^ 2 / (n : ℝ) :=
        div_pos (mul_pos hκ_pos (sq_pos_of_pos hX_pos)) hn_pos
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr hpos_sq)
        ((Real.sqrt_le_sqrt hb₀).trans_eq (Real.sqrt_sq hfv_nn))
    set ω₀ : ℝ := g_ym * frobNorm V₀
    have hκ_le_ω₀ : κ_eff * normX ≤ ω₀ := by
      dsimp [κ_eff, ω₀]
      have h1 : Real.sqrt (κ_kill / (n : ℝ)) * normX =
          Real.sqrt (κ_kill * normX ^ 2 / (n : ℝ)) := by
        rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg hκ_pos.le hn_pos.le),
          Real.sqrt_sq hX_pos.le]
      rw [mul_assoc, h1]
      refine mul_le_mul_of_nonneg_left ?_ hg_pos.le
      exact (Real.sqrt_le_sqrt hb₀).trans_eq (Real.sqrt_sq hfv_nn)
    let Wperp : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℂ := fun Y ↦
      ∑ j ∈ Finset.univ.erase b₀, Y j • (Xhat * e j - e j * Xhat)
    let tStar : (Fin n → ℝ) → ℝ := fun Y ↦
      -(frobInner V₀ (Wperp Y) / frobNorm V₀ ^ 2)
    have htStar_indep : ∀ (Y : Fin n → ℝ) (s : ℝ),
        tStar (Function.update Y b₀ s) = tStar Y := by
      intro Y s
      dsimp [tStar, Wperp]
      congr 2
      exact congrArg (frobInner V₀) (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have htStar_cont : Continuous tStar := by
      have hW_cont : Continuous Wperp :=
        continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
      have hfI_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦
          frobInner V₀ M) := by
        have hpt : (fun M ↦ frobInner V₀ M) = fun M ↦ ∑ a, ∑ b,
            ((V₀ a b).re * (M a b).re + (V₀ a b).im * (M a b).im) :=
          funext fun M ↦ frobInner_apply_sum V₀ M
        rw [hpt]
        refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
        have hMab : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b) :=
          (continuous_apply b).comp (continuous_apply a)
        exact (continuous_const.mul (Complex.continuous_re.comp hMab)).add
          (continuous_const.mul (Complex.continuous_im.comp hMab))
      exact ((hfI_cont.comp hW_cont).div_const _).neg
    have hcomm_split : ∀ Y : Fin n → ℝ,
        (∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
          (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i) =
        Y b₀ • V₀ + Wperp Y := by
      intro Y
      have hXh : (∑ i : Fin n, X i • e i) = Xhat := rfl
      rw [hXh, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n,
          Xhat * (Y j • e j) - (Y j • e j) * Xhat =
            Y j • (Xhat * e j - e j * Xhat) := fun j ↦ by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      simp_rw [hterm]
      exact (Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ Y j • (Xhat * e j - e j * Xhat)) (Finset.mem_univ b₀)).symm
    have hpot_lb : ∀ Y : Fin n → ℝ,
        ω₀ ^ 2 * (Y b₀ - tStar Y) ^ 2 ≤
          g_ym ^ 2 * frobNorm
            ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
              (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 := by
      intro Y
      rw [hcomm_split Y]
      dsimp [ω₀, tStar]
      set cstar := -(frobInner V₀ (Wperp Y) / frobNorm V₀ ^ 2)
      let Z₀ := Wperp Y + cstar • V₀
      have hdec : Y b₀ • V₀ + Wperp Y = (Y b₀ - cstar) • V₀ + Z₀ := by
        dsimp [Z₀]; rw [sub_smul, add_comm (Wperp Y)]; abel
      have horth : frobInner V₀ Z₀ = 0 := by
        dsimp [Z₀, cstar]
        rw [frobInner_symm V₀ _, frobInner_add_left, frobInner_smul_left,
          frobInner_symm (Wperp Y) V₀, ← frobNorm_sq_eq_frobInner V₀]
        have hne : frobNorm V₀ ^ 2 ≠ 0 := (sq_pos_of_pos hV₀_pos).ne'
        field_simp [hne]; ring
      have hfn := frobNorm_smul_add_sq_of_ortho (Y b₀ - cstar) V₀ Z₀ horth
      rw [hdec, hfn]
      nlinarith [sq_nonneg (frobNorm Z₀), sq_nonneg g_ym]
    let ΦY : (Fin n → ℝ) → ℝ := fun Y ↦ ω₀ * (Y b₀ - tStar Y) * (ψ (X, Y)) ^ 2
    let dΦY : (Fin n → ℝ) → ℝ := fun Y ↦
      ω₀ * (ψ (X, Y)) ^ 2 +
        2 * ω₀ * (Y b₀ - tStar Y) * ψ (X, Y) * dψY b₀ (X, Y)
    have hΦY_cont : Continuous ΦY :=
      (continuous_const.mul ((continuous_apply b₀).sub htStar_cont)).mul (hψX_cont.pow 2)
    have hdΦY_cont : Continuous dΦY :=
      (continuous_const.mul (hψX_cont.pow 2)).add
        (((continuous_const.mul ((continuous_apply b₀).sub htStar_cont)).mul hψX_cont).mul
          ((hdY_cont b₀).comp (continuous_const.prodMk continuous_id)))
    have hΦY_van : ∀ Y : Fin n → ℝ, (∃ k : Fin n, R ≤ |Y k|) → ΦY Y = 0 :=
      fun Y hY ↦ by dsimp [ΦY]; rw [hψX_van Y hY]; ring
    have hΦY_deriv : ∀ (Y : Fin n → ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ ΦY (Function.update Y b₀ s))
          (dΦY (Function.update Y b₀ t)) t := by
      intro Y t
      have hfn : (fun s : ℝ ↦ ΦY (Function.update Y b₀ s)) =
          fun s : ℝ ↦ (ω₀ * (s - tStar Y)) * (ψ (X, Function.update Y b₀ s)) ^ 2 := by
        funext s; dsimp [ΦY]; rw [Function.update_self, htStar_indep Y s]
      rw [hfn]
      have hd1 : HasDerivAt (fun s : ℝ ↦ ω₀ * (s - tStar Y)) ω₀ t :=
        (((hasDerivAt_id t).sub_const (tStar Y)).const_mul ω₀).congr_deriv (mul_one ω₀)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (ψ (X, Function.update Y b₀ s)) ^ 2)
          (2 * ψ (X, Function.update Y b₀ t) * dψY b₀ (X, Function.update Y b₀ t)) t :=
        ((hderivY b₀ X Y t).pow 2).congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by
        dsimp [dΦY]; rw [Function.update_self, htStar_indep Y t]; ring)
    have hint_dΦY_zero := integral_coord_deriv_eq_zero b₀ hR hΦY_cont hdΦY_cont hΦY_van hΦY_deriv
    have hdΦY_int : Integrable dΦY volume :=
      hdΦY_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_cube_vanish
        (deriv_vanish_outside_expanded_cube b₀ hΦY_van hΦY_deriv))
    have hpt_sq : ∀ Y : Fin n → ℝ,
        ω₀ * (ψ (X, Y)) ^ 2 ≤
          ((∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
            g_ym ^ 2 * frobNorm
              ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
                (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
              (ψ (X, Y)) ^ 2) + dΦY Y := by
      intro Y
      have hb0_le : (dψY b₀ (X, Y)) ^ 2 ≤ ∑ i : Fin n, (dψY i (X, Y)) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (dψY i (X, Y)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀)
      have hp_le := mul_le_mul_of_nonneg_right (hpot_lb Y) (sq_nonneg (ψ (X, Y)))
      have hsos : 0 ≤ (dψY b₀ (X, Y) + ω₀ * (Y b₀ - tStar Y) * ψ (X, Y)) ^ 2 := sq_nonneg _
      dsimp [dΦY]
      nlinarith
    have hint_mono := MeasureTheory.integral_mono (hψX2_int.const_mul ω₀)
      (hrhs_int.add hdΦY_int) hpt_sq
    dsimp only [Pi.add_apply] at hint_mono
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hrhs_int hdΦY_int, hint_dΦY_zero, add_zero] at hint_mono
    have hψ_nn : 0 ≤ ∫ Y : Fin n → ℝ, (ψ (X, Y)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hκ_le_ω₀ hψ_nn).trans hint_mono

private lemma izComm_outer_X_pointwise
    {n : ℕ} (hn_ge3 : 3 ≤ n)
    {γ κ_eff : ℝ} (hγ_pos : 0 < γ) (hκ_eff_pos : 0 < κ_eff)
    (hγ3 : γ ^ 3 = (n : ℝ) * κ_eff / 32)
    (v : ℝ) (dx : Fin n → ℝ) (X : Fin n → ℝ) :
    let r₀ : ℝ := 2 * γ ^ 2 / κ_eff
    let S_rad : ℝ := Real.sqrt ((∑ k : Fin n, (X k) ^ 2) + r₀ ^ 2)
    γ ^ 2 * v ^ 2 ≤
      ((∑ i : Fin n, (dx i) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * v ^ 2) +
      ∑ i : Fin n,
        ((γ * (S_rad ^ 2 - (X i) ^ 2) / S_rad ^ 3) * v ^ 2 +
          2 * (γ * X i / S_rad) * v * dx i) := by
  intro r₀ S_rad
  have hr₀_pos : 0 < r₀ := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hγ_pos)) hκ_eff_pos
  have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hr₀_pos))
  have hS_sq : S_rad ^ 2 = (∑ k : Fin n, (X k) ^ 2) + r₀ ^ 2 :=
    Real.sq_sqrt (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_pos_of_pos hr₀_pos)).le
  set nx2 := ∑ i : Fin n, (X i) ^ 2
  have hnx2_nn : 0 ≤ nx2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set nx := Real.sqrt nx2
  have hnx_nn : 0 ≤ nx := Real.sqrt_nonneg _
  let dΦ : Fin n → ℝ := fun i ↦
    (γ * (S_rad ^ 2 - (X i) ^ 2) / S_rad ^ 3) * v ^ 2 + 2 * (γ * X i / S_rad) * v * dx i
  have hsos_sum : 0 ≤ ∑ i : Fin n, (dx i + (γ * X i / S_rad) * v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp_sum : (∑ i : Fin n, (dx i + (γ * X i / S_rad) * v) ^ 2) =
      (∑ i : Fin n, (dx i) ^ 2) + (γ ^ 2 * nx2 / S_rad ^ 2) * v ^ 2 +
        (∑ i : Fin n, dΦ i) -
        (γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3) * v ^ 2 := by
    have hterm : ∀ i : Fin n,
        (dx i + (γ * X i / S_rad) * v) ^ 2 =
          ((dx i) ^ 2 + (X i) ^ 2 * (γ ^ 2 / S_rad ^ 2 * v ^ 2) + dΦ i) -
            (S_rad ^ 2 - (X i) ^ 2) * (γ / S_rad ^ 3 * v ^ 2) := by
      intro i; dsimp [dΦ]; ring
    have hsum_s2 : (∑ i : Fin n, (S_rad ^ 2 - (X i) ^ 2)) = (n : ℝ) * S_rad ^ 2 - nx2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    calc (∑ i : Fin n, (dx i + (γ * X i / S_rad) * v) ^ 2)
        = ∑ i : Fin n, (((dx i) ^ 2 + (X i) ^ 2 * (γ ^ 2 / S_rad ^ 2 * v ^ 2) + dΦ i) -
            (S_rad ^ 2 - (X i) ^ 2) * (γ / S_rad ^ 3 * v ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin n, (dx i) ^ 2) +
            (∑ i : Fin n, (X i) ^ 2) * (γ ^ 2 / S_rad ^ 2 * v ^ 2) +
            (∑ i : Fin n, dΦ i) -
            (∑ i : Fin n, (S_rad ^ 2 - (X i) ^ 2)) * (γ / S_rad ^ 3 * v ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ i : Fin n, (dx i) ^ 2) + (γ ^ 2 * nx2 / S_rad ^ 2) * v ^ 2 +
            (∑ i : Fin n, dΦ i) -
            (γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3) * v ^ 2 := by
          rw [hsum_s2, hS_sq]; dsimp [nx2]; ring
  have hw2_le : γ ^ 2 * nx2 / S_rad ^ 2 ≤ γ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hS_pos), hS_sq]
    nlinarith [sq_nonneg γ, sq_nonneg r₀]
  have hpot_sum_ge : 2 * γ ^ 2 ≤
      κ_eff * nx + γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3 := by
    rcases le_or_gt r₀ nx with hbig | hsmall
    · have h1 : 2 * γ ^ 2 ≤ κ_eff * nx := by
        calc 2 * γ ^ 2 = κ_eff * r₀ := by dsimp [r₀]; field_simp [hκ_eff_pos.ne']
          _ ≤ κ_eff * nx := mul_le_mul_of_nonneg_left hbig hκ_eff_pos.le
      have h2 : 0 ≤ γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3 := by
        refine div_nonneg (mul_nonneg hγ_pos.le ?_) (pow_pos hS_pos 3).le
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [hnx2_nn, sq_nonneg r₀]
      linarith
    · have hnx2_lt : nx2 ≤ r₀ ^ 2 := by
        calc nx2 = nx ^ 2 := (Real.sq_sqrt hnx2_nn).symm
          _ ≤ r₀ ^ 2 := pow_le_pow_left₀ hnx_nn hsmall.le 2
      have hS_le : S_rad ≤ 2 * r₀ := by
        have hle4 : S_rad ^ 2 ≤ (2 * r₀) ^ 2 := by rw [hS_sq]; nlinarith [sq_nonneg r₀]
        nlinarith [hS_pos, hr₀_pos, hle4]
      have hS3_le : S_rad ^ 3 ≤ 8 * r₀ ^ 3 := by
        calc S_rad ^ 3 ≤ (2 * r₀) ^ 3 := pow_le_pow_left₀ hS_pos.le hS_le 3
          _ = 8 * r₀ ^ 3 := by ring
      have hnum_ge : (n : ℝ) * r₀ ^ 2 ≤ ((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [hnx2_nn]
      have hdiv_ge : 2 * γ ^ 2 ≤
          γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3 := by
        rw [le_div_iff₀ (pow_pos hS_pos 3)]
        have h32 : 32 * γ ^ 3 = (n : ℝ) * κ_eff := by linarith [hγ3]
        have h16 : 16 * γ ^ 2 * r₀ = γ * (n : ℝ) := by
          dsimp [r₀]
          rw [mul_div_assoc', div_eq_iff hκ_eff_pos.ne']
          calc 16 * γ ^ 2 * (2 * γ ^ 2) = γ * (32 * γ ^ 3) := by ring
            _ = γ * ((n : ℝ) * κ_eff) := by rw [h32]
            _ = γ * (n : ℝ) * κ_eff := by ring
        have h2γ_eq : 2 * γ ^ 2 * (8 * r₀ ^ 3) = γ * ((n : ℝ) * r₀ ^ 2) := by
          calc 2 * γ ^ 2 * (8 * r₀ ^ 3) = (16 * γ ^ 2 * r₀) * r₀ ^ 2 := by ring
            _ = (γ * (n : ℝ)) * r₀ ^ 2 := by rw [h16]
            _ = γ * ((n : ℝ) * r₀ ^ 2) := by ring
        calc 2 * γ ^ 2 * S_rad ^ 3
            ≤ 2 * γ ^ 2 * (8 * r₀ ^ 3) := mul_le_mul_of_nonneg_left hS3_le (by positivity)
          _ = γ * ((n : ℝ) * r₀ ^ 2) := h2γ_eq
          _ ≤ γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hnum_ge hγ_pos.le
      have hkx_nn : 0 ≤ κ_eff * nx := mul_nonneg hκ_eff_pos.le hnx_nn
      linarith
  rw [hexp_sum] at hsos_sum
  change γ ^ 2 * v ^ 2 ≤ ((∑ i : Fin n, (dx i) ^ 2) + κ_eff * nx * v ^ 2) + ∑ i : Fin n, dΦ i
  have h1 : 0 ≤ γ ^ 2 * v ^ 2 - (γ ^ 2 * nx2 / S_rad ^ 2) * v ^ 2 :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right hw2_le (sq_nonneg v))
  have h2 : 0 ≤ (κ_eff * nx +
      γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3) * v ^ 2 - 2 * γ ^ 2 * v ^ 2 :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right hpot_sum_ge (sq_nonneg v))
  have hsum := add_nonneg (add_nonneg hsos_sum h1) h2
  have hid : ((∑ i : Fin n, (dx i) ^ 2) + (γ ^ 2 * nx2 / S_rad ^ 2) * v ^ 2 +
      (∑ i : Fin n, dΦ i) -
      (γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3) * v ^ 2) +
      (γ ^ 2 * v ^ 2 - (γ ^ 2 * nx2 / S_rad ^ 2) * v ^ 2) +
      ((κ_eff * nx +
        γ * (((n : ℝ) - 1) * nx2 + (n : ℝ) * r₀ ^ 2) / S_rad ^ 3) * v ^ 2 - 2 * γ ^ 2 * v ^ 2) =
      (((∑ i : Fin n, (dx i) ^ 2) + κ_eff * nx * v ^ 2) + ∑ i : Fin n, dΦ i) - γ ^ 2 * v ^ 2 := by
    ring
  rw [hid] at hsum
  exact sub_nonneg.mp hsum

private lemma izComm_outer_X_slice
    {n : ℕ} (hn_ge3 : 3 ≤ n)
    {γ κ_eff R : ℝ} (hγ_pos : 0 < γ) (hκ_eff_pos : 0 < κ_eff) (hR : 0 < R)
    (hγ3 : γ ^ 3 = (n : ℝ) * κ_eff / 32)
    (ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (dψX : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdX_cont : ∀ i, Continuous (dψX i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivX : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
        (dψX i (Function.update X i t, Y)) t)
    (Y : Fin n → ℝ) :
    γ ^ 2 * (∫ X : Fin n → ℝ, (ψ (X, Y)) ^ 2) ≤
      ∫ X : Fin n → ℝ,
        ((∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
          κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) := by
  set r₀ : ℝ := 2 * γ ^ 2 / κ_eff
  have hr₀_pos : 0 < r₀ := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hγ_pos)) hκ_eff_pos
  let S_rad : (Fin n → ℝ) → ℝ := fun X ↦ Real.sqrt ((∑ k : Fin n, (X k) ^ 2) + r₀ ^ 2)
  have hS_pos : ∀ X : Fin n → ℝ, 0 < S_rad X := fun X ↦
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_pos_of_pos hr₀_pos))
  have hS_cont : Continuous S_rad :=
    Real.continuous_sqrt.comp
      ((continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).pow 2).add
        continuous_const)
  have hψY_cont : Continuous (fun X : Fin n → ℝ ↦ ψ (X, Y)) :=
    hψ_cont.comp (continuous_id.prodMk continuous_const)
  have hψY_van : ∀ X : Fin n → ℝ, (∃ k : Fin n, R ≤ |X k|) → ψ (X, Y) = 0 :=
    fun X ⟨k, hk⟩ ↦ hsupp (X, Y) ⟨k, Or.inl hk⟩
  have hψY2_int : Integrable (fun X : Fin n → ℝ ↦ (ψ (X, Y)) ^ 2) volume :=
    (hψY_cont.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_cube_vanish (B := R) fun X hX ↦ by simp [hψY_van X hX])
  let ΦX : Fin n → (Fin n → ℝ) → ℝ := fun i X ↦
    (γ * X i / S_rad X) * (ψ (X, Y)) ^ 2
  let dΦX : Fin n → (Fin n → ℝ) → ℝ := fun i X ↦
    (γ * (S_rad X ^ 2 - (X i) ^ 2) / S_rad X ^ 3) * (ψ (X, Y)) ^ 2 +
      2 * (γ * X i / S_rad X) * ψ (X, Y) * dψX i (X, Y)
  have hdΦX_cont : ∀ i : Fin n, Continuous (dΦX i) := fun i ↦ by
    have hden_ne : ∀ X, S_rad X ^ 3 ≠ 0 := fun X ↦ (pow_pos (hS_pos X) 3).ne'
    have hdiv1 : Continuous (fun X ↦ γ * (S_rad X ^ 2 - (X i) ^ 2) / S_rad X ^ 3) :=
      (continuous_const.mul ((hS_cont.pow 2).sub ((continuous_apply i).pow 2))).div
        (hS_cont.pow 3) hden_ne
    have hdiv2 : Continuous (fun X ↦ γ * X i / S_rad X) :=
      (continuous_const.mul (continuous_apply i)).div hS_cont (fun X ↦ (hS_pos X).ne')
    exact (hdiv1.mul (hψY_cont.pow 2)).add
      (((continuous_const.mul hdiv2).mul hψY_cont).mul
        ((hdX_cont i).comp (continuous_id.prodMk continuous_const)))
  have hΦX_van : ∀ (i : Fin n) (X : Fin n → ℝ), (∃ k : Fin n, R ≤ |X k|) → ΦX i X = 0 :=
    fun i X hX ↦ by dsimp [ΦX]; rw [hψY_van X hX]; ring
  have hΦX_deriv : ∀ (i : Fin n) (X : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ ΦX i (Function.update X i s))
        (dΦX i (Function.update X i t)) t := by
    intro i X t
    set c_rest : ℝ := (∑ k ∈ Finset.univ.erase i, (X k) ^ 2) + r₀ ^ 2
    have hc_pos : 0 < c_rest := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_pos_of_pos hr₀_pos)
    have hS_upd : ∀ s : ℝ, S_rad (Function.update X i s) = Real.sqrt (s ^ 2 + c_rest) := by
      intro s
      dsimp [S_rad, c_rest]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (Function.update X i s k) ^ 2)
        (Finset.mem_univ i), Function.update_self, add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hfn : (fun s : ℝ ↦ ΦX i (Function.update X i s)) =
        fun s : ℝ ↦ (γ * s / Real.sqrt (s ^ 2 + c_rest)) *
          (ψ (Function.update X i s, Y)) ^ 2 := by
      funext s; dsimp [ΦX]; rw [Function.update_self, hS_upd s]
    rw [hfn]
    have hsum_pos : 0 < t ^ 2 + c_rest := add_pos_of_nonneg_of_pos (sq_nonneg t) hc_pos
    have hsq_pos : 0 < Real.sqrt (t ^ 2 + c_rest) := Real.sqrt_pos.mpr hsum_pos
    have hd_in : HasDerivAt (fun s : ℝ ↦ s ^ 2 + c_rest) (2 * t) t :=
      ((hasDerivAt_pow 2 t).add_const c_rest).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + c_rest))
        (2 * t / (2 * Real.sqrt (t ^ 2 + c_rest))) t := hd_in.sqrt hsum_pos.ne'
    have hd_quot : HasDerivAt (fun s : ℝ ↦ (γ * s) / Real.sqrt (s ^ 2 + c_rest))
        ((γ * Real.sqrt (t ^ 2 + c_rest) -
          (γ * t) * (2 * t / (2 * Real.sqrt (t ^ 2 + c_rest)))) /
          (Real.sqrt (t ^ 2 + c_rest)) ^ 2) t :=
      (((hasDerivAt_id t).const_mul γ).congr_deriv (mul_one γ)).div hd_sqrt hsq_pos.ne'
    have hd_psi2 : HasDerivAt (fun s : ℝ ↦ (ψ (Function.update X i s, Y)) ^ 2)
        (2 * ψ (Function.update X i t, Y) * dψX i (Function.update X i t, Y)) t :=
      ((hderivX i X Y t).pow 2).congr_deriv (by ring)
    refine (hd_quot.mul hd_psi2).congr_deriv ?_
    dsimp [dΦX]
    rw [Function.update_self, hS_upd t]
    have hsn : Real.sqrt (t ^ 2 + c_rest) ≠ 0 := hsq_pos.ne'
    field_simp [hsn]
  have hdΦX_zero : ∀ i : Fin n, (∫ X : Fin n → ℝ, dΦX i X) = 0 := fun i ↦ by
    have hΦi_cont : Continuous (ΦX i) :=
      ((continuous_const.mul (continuous_apply i)).div hS_cont
        (fun X ↦ (hS_pos X).ne')).mul (hψY_cont.pow 2)
    exact integral_coord_deriv_eq_zero i hR hΦi_cont (hdΦX_cont i) (hΦX_van i) (hΦX_deriv i)
  have hdΦX_int : ∀ i : Fin n, Integrable (dΦX i) volume := fun i ↦
    (hdΦX_cont i).integrable_of_hasCompactSupport (hasCompactSupport_of_cube_vanish
      (deriv_vanish_outside_expanded_cube i (hΦX_van i) (hΦX_deriv i)))
  have hrhsX_cont : Continuous (fun X : Fin n → ℝ ↦
      (∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      ((hdX_cont i).comp (continuous_id.prodMk continuous_const)).pow 2).add
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2))).mul
        (hψY_cont.pow 2))
  have hrhsX_int : Integrable (fun X : Fin n → ℝ ↦
      (∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) volume := by
    refine hrhsX_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_of_cube_vanish (B := R + 1) fun X ⟨k₀, hk₀⟩ ↦ ?_)
    have hψ0 : ψ (X, Y) = 0 := hψY_van X ⟨k₀, by linarith⟩
    have hdX0 : ∀ i : Fin n, dψX i (X, Y) = 0 := fun i ↦
      deriv_vanish_outside_expanded_cube i (dΦ := fun X' ↦ dψX i (X', Y))
        hψY_van (fun X' t ↦ hderivX i X' Y t) X ⟨k₀, hk₀⟩
    simp [hψ0, hdX0]
  have hpt_X : ∀ X : Fin n → ℝ,
      γ ^ 2 * (ψ (X, Y)) ^ 2 ≤
        ((∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
          κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) +
        ∑ i : Fin n, dΦX i X :=
    fun X ↦ izComm_outer_X_pointwise hn_ge3 hγ_pos hκ_eff_pos hγ3
      (ψ (X, Y)) (fun i ↦ dψX i (X, Y)) X
  have hsum_dΦX_int : Integrable (fun X ↦ ∑ i : Fin n, dΦX i X) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hdΦX_int i
  have hint_mono := MeasureTheory.integral_mono (hψY2_int.const_mul (γ ^ 2))
    (hrhsX_int.add hsum_dΦX_int) hpt_X
  have hsum_zero : (∫ X : Fin n → ℝ, ∑ i : Fin n, dΦX i X) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hdΦX_int i]
    simp_rw [hdΦX_zero, Finset.sum_const_zero]
  dsimp only [Pi.add_apply] at hint_mono
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hrhsX_int hsum_dΦX_int, hsum_zero, add_zero] at hint_mono
  exact hint_mono

private lemma izComm_groundState_floor_of_casimir
    {d n : ℕ} (hn_ge3 : 3 ≤ n)
    (e : Fin n → Matrix (Fin d) (Fin d) ℂ)
    {κ_kill g_ym R : ℝ} (hκ_pos : 0 < κ_kill) (hg_pos : 0 < g_ym) (hR : 0 < R)
    (hcas_lb : ∀ X : Fin n → ℝ,
      κ_kill * (∑ i : Fin n, (X i) ^ 2) ≤
        ∑ j : Fin n, frobNorm ((∑ i : Fin n, X i • e i) * e j -
          e j * (∑ i : Fin n, X i • e i)) ^ 2)
    (ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (dψX dψY : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdX_cont : ∀ i, Continuous (dψX i))
    (hdY_cont : ∀ i, Continuous (dψY i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivX : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
        (dψX i (Function.update X i t, Y)) t)
    (hderivY : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
        (dψY i (X, Function.update Y i t)) t) :
    0 < izCommFloor n κ_kill g_ym ∧
    izCommFloor n κ_kill g_ym * (∫ p, (ψ p) ^ 2) ≤
      izCommEnergy e g_ym ψ dψX dψY := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbase_pos : 0 < Real.sqrt ((n : ℝ) * κ_kill) * g_ym / 32 :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hn_pos hκ_pos)) hg_pos) (by norm_num)
  set γ : ℝ := (Real.sqrt ((n : ℝ) * κ_kill) * g_ym / 32) ^ (1 / 3 : ℝ)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hbase_pos _
  have hfloor_pos : 0 < izCommFloor n κ_kill g_ym :=
    mul_pos (by norm_num) (sq_pos_of_pos hγ_pos)
  refine ⟨hfloor_pos, ?_⟩
  set κ_eff : ℝ := g_ym * Real.sqrt (κ_kill / (n : ℝ))
  have hκ_eff_pos : 0 < κ_eff :=
    mul_pos hg_pos (Real.sqrt_pos.mpr (div_pos hκ_pos hn_pos))
  have hn_κ_eff : (n : ℝ) * κ_eff = Real.sqrt ((n : ℝ) * κ_kill) * g_ym := by
    dsimp [κ_eff]
    have h1 : (n : ℝ) * Real.sqrt (κ_kill / (n : ℝ)) =
        Real.sqrt ((n : ℝ) * κ_kill) := by
      have hsq : ((n : ℝ) * Real.sqrt (κ_kill / (n : ℝ))) ^ 2 =
          (n : ℝ) * κ_kill := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hκ_pos.le hn_pos.le)]
        field_simp [hn_pos.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hn_pos.le (Real.sqrt_nonneg _))]
    nlinarith [h1]
  have hγ3 : γ ^ 3 = (n : ℝ) * κ_eff / 32 := by
    dsimp [γ]
    rw [hn_κ_eff, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]
    norm_num
  have hY_slice : ∀ X : Fin n → ℝ,
      κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (∫ Y : Fin n → ℝ, (ψ (X, Y)) ^ 2) ≤
        ∫ Y : Fin n → ℝ,
          ((∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
            g_ym ^ 2 * frobNorm
              ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
                (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
              (ψ (X, Y)) ^ 2) :=
    izComm_inner_Y_slice hn_ge3 e hκ_pos hg_pos hR hcas_lb ψ dψY hψ_cont hdY_cont hsupp hderivY
  have hX_slice : ∀ Y : Fin n → ℝ,
      γ ^ 2 * (∫ X : Fin n → ℝ, (ψ (X, Y)) ^ 2) ≤
        ∫ X : Fin n → ℝ,
          ((∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
            κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) :=
    izComm_outer_X_slice hn_ge3 hγ_pos hκ_eff_pos hR hγ3 ψ dψX hψ_cont hdX_cont hsupp hderivX
  -- Step 3: Combine Fubini over `X` and `Y`.
  have hψ2_joint_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (ψ p) ^ 2) volume :=
    (hψ_cont.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := R) fun p hp ↦ by simp [hsupp p hp])
  have hfull_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
            (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 *
          (ψ p) ^ 2) := by
    refine ((continuous_finsetSum Finset.univ fun i _ ↦ (hdX_cont i).pow 2).add
      (continuous_finsetSum Finset.univ fun i _ ↦ (hdY_cont i).pow 2)).add ?_
    have hlinX : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i : Fin n, p.1 i • e i) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).smul continuous_const
    have hlinY : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ j : Fin n, p.2 j • e j) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_snd).smul continuous_const
    exact (continuous_const.mul
      ((continuous_frobNorm.comp ((hlinX.mul hlinY).sub (hlinY.mul hlinX))).pow 2)).mul
      (hψ_cont.pow 2)
  have hfull_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
            (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 *
          (ψ p) ^ 2) volume := by
    refine hfull_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := R + 1) fun p ⟨k₀, hk₀⟩ ↦ ?_)
    have hψ0 : ψ p = 0 := hsupp p ⟨k₀, by
      rcases hk₀ with h1 | h2
      · left; linarith
      · right; linarith⟩
    have hdX0 : ∀ i : Fin n, dψX i p = 0 := fun i ↦ by
      rcases hk₀ with h1 | h2
      · exact deriv_vanish_outside_expanded_cube i (dΦ := fun X ↦ dψX i (X, p.2))
          (fun X ⟨k, hk⟩ ↦ hsupp (X, p.2) ⟨k, Or.inl hk⟩)
          (fun X t ↦ hderivX i X p.2 t) p.1 ⟨k₀, h1⟩
      · have h0_ev : (fun s : ℝ ↦ ψ (Function.update p.1 i s, p.2)) =ᶠ[𝓝 (p.1 i)] fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hsupp _ ⟨k₀, Or.inr (by linarith)⟩
        have hd0 := (hasDerivAt_const (p.1 i) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hderivX i p.1 p.2 (p.1 i)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
    have hdY0 : ∀ i : Fin n, dψY i p = 0 := fun i ↦ by
      rcases hk₀ with h1 | h2
      · have h0_ev : (fun s : ℝ ↦ ψ (p.1, Function.update p.2 i s)) =ᶠ[𝓝 (p.2 i)] fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hsupp _ ⟨k₀, Or.inl (by linarith)⟩
        have hd0 := (hasDerivAt_const (p.2 i) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hderivY i p.1 p.2 (p.2 i)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
      · exact deriv_vanish_outside_expanded_cube i (dΦ := fun Y ↦ dψY i (p.1, Y))
          (fun Y ⟨k, hk⟩ ↦ hsupp (p.1, Y) ⟨k, Or.inr hk⟩)
          (fun Y t ↦ hderivY i p.1 Y t) p.2 ⟨k₀, h2⟩
    simp [hψ0, hdX0, hdY0]
  have hmid_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, (dψX i p) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2) :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (hdX_cont i).pow 2).add
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).comp continuous_fst).pow 2))).mul (hψ_cont.pow 2))
  have hmid_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∑ i : Fin n, (dψX i p) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2) volume := by
    refine hmid_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := R + 1) fun p ⟨k₀, hk₀⟩ ↦ ?_)
    have hψ0 : ψ p = 0 := hsupp p ⟨k₀, by
      rcases hk₀ with h1 | h2
      · left; linarith
      · right; linarith⟩
    have hdX0 : ∀ i : Fin n, dψX i p = 0 := fun i ↦ by
      rcases hk₀ with h1 | h2
      · exact deriv_vanish_outside_expanded_cube i (dΦ := fun X ↦ dψX i (X, p.2))
          (fun X ⟨k, hk⟩ ↦ hsupp (X, p.2) ⟨k, Or.inl hk⟩)
          (fun X t ↦ hderivX i X p.2 t) p.1 ⟨k₀, h1⟩
      · have h0_ev : (fun s : ℝ ↦ ψ (Function.update p.1 i s, p.2)) =ᶠ[𝓝 (p.1 i)] fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hsupp _ ⟨k₀, Or.inr (by linarith)⟩
        have hd0 := (hasDerivAt_const (p.1 i) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hderivX i p.1 p.2 (p.1 i)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
    simp [hψ0, hdX0]
  have hstep_A : γ ^ 2 * (∫ p : (Fin n → ℝ) × (Fin n → ℝ), (ψ p) ^ 2) ≤
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        ((∑ i : Fin n, (dψX i p) ^ 2) +
          κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2) := by
    change γ ^ 2 * (∫ p, (ψ p) ^ 2 ∂(volume.prod volume)) ≤
      ∫ p, ((∑ i : Fin n, (dψX i p) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod_symm _ hψ2_joint_int,
      MeasureTheory.integral_prod_symm _ hmid_int, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono
      (hψ2_joint_int.integral_prod_right.const_mul (γ ^ 2))
      hmid_int.integral_prod_right hX_slice
  have hstep_B : (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      ((∑ i : Fin n, (dψX i p) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2)) ≤
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        ((∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
          g_ym ^ 2 * frobNorm
            ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
              (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 *
            (ψ p) ^ 2) := by
    change (∫ p, ((∑ i : Fin n, (dψX i p) ^ 2) +
        κ_eff * Real.sqrt (∑ i : Fin n, (p.1 i) ^ 2) * (ψ p) ^ 2) ∂(volume.prod volume)) ≤
      ∫ p, ((∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
            (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 *
          (ψ p) ^ 2) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ hmid_int, MeasureTheory.integral_prod _ hfull_int]
    refine MeasureTheory.integral_mono hmid_int.integral_prod_left hfull_int.integral_prod_left
      fun X ↦ ?_
    have hX_dX_int : Integrable (fun Y : Fin n → ℝ ↦ ∑ i : Fin n, (dψX i (X, Y)) ^ 2) volume := by
      have hc_dX : Continuous (fun Y : Fin n → ℝ ↦ ∑ i : Fin n, (dψX i (X, Y)) ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          ((hdX_cont i).comp (continuous_const.prodMk continuous_id)).pow 2
      refine hc_dX.integrable_of_hasCompactSupport
        (hasCompactSupport_of_cube_vanish (B := R + 1) fun Y ⟨k₀, hk₀⟩ ↦ ?_)
      have hdX0 : ∀ i : Fin n, dψX i (X, Y) = 0 := fun i ↦ by
        have h0_ev : (fun s : ℝ ↦ ψ (Function.update X i s, Y)) =ᶠ[𝓝 (X i)] fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hsupp _ ⟨k₀, Or.inr (by linarith)⟩
        have hd0 := (hasDerivAt_const (X i) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hderivX i X Y (X i)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
      simp [hdX0]
    have hX_pot_int : Integrable (fun Y : Fin n → ℝ ↦
        κ_eff * Real.sqrt (∑ i : Fin n, (X i) ^ 2) * (ψ (X, Y)) ^ 2) volume := by
      have hc_ψX : Continuous (fun Y : Fin n → ℝ ↦ (ψ (X, Y)) ^ 2) :=
        (hψ_cont.comp (continuous_const.prodMk continuous_id)).pow 2
      exact (hc_ψX.integrable_of_hasCompactSupport
        (hasCompactSupport_of_cube_vanish (B := R) fun Y ⟨k₀, hk₀⟩ ↦ by
          simp [hsupp (X, Y) ⟨k₀, Or.inr hk₀⟩])).const_mul _
    have hX_Yfull_int : Integrable (fun Y : Fin n → ℝ ↦
        (∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
          g_ym ^ 2 * frobNorm
            ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
              (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
            (ψ (X, Y)) ^ 2) volume := by
      have hlinY : Continuous (fun Y : Fin n → ℝ ↦ ∑ j : Fin n, Y j • e j) :=
        continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
      have hc : Continuous (fun Y : Fin n → ℝ ↦
          (∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
            g_ym ^ 2 * frobNorm
              ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
                (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
              (ψ (X, Y)) ^ 2) :=
        (continuous_finsetSum Finset.univ fun i _ ↦
          ((hdY_cont i).comp (continuous_const.prodMk continuous_id)).pow 2).add
          ((continuous_const.mul ((continuous_frobNorm.comp
            ((continuous_const.mul hlinY).sub (hlinY.mul continuous_const))).pow 2)).mul
            (((hψ_cont.comp (continuous_const.prodMk continuous_id)).pow 2)))
      refine hc.integrable_of_hasCompactSupport
        (hasCompactSupport_of_cube_vanish (B := R + 1) fun Y ⟨k₀, hk₀⟩ ↦ ?_)
      have hψ0 : ψ (X, Y) = 0 := hsupp (X, Y) ⟨k₀, Or.inr (by linarith)⟩
      have hdY0 : ∀ i : Fin n, dψY i (X, Y) = 0 := fun i ↦
        deriv_vanish_outside_expanded_cube i (dΦ := fun Y' ↦ dψY i (X, Y'))
          (fun Y' ⟨k, hk⟩ ↦ hsupp (X, Y') ⟨k, Or.inr hk⟩)
          (fun Y' t ↦ hderivY i X Y' t) Y ⟨k₀, hk₀⟩
      simp [hψ0, hdY0]
    have hsplitR : (fun Y : Fin n → ℝ ↦
        (∑ i : Fin n, (dψX i (X, Y)) ^ 2) + (∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
          g_ym ^ 2 * frobNorm
            ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
              (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
            (ψ (X, Y)) ^ 2) =
        fun Y : Fin n → ℝ ↦ (∑ i : Fin n, (dψX i (X, Y)) ^ 2) +
          ((∑ i : Fin n, (dψY i (X, Y)) ^ 2) +
            g_ym ^ 2 * frobNorm
              ((∑ i : Fin n, X i • e i) * (∑ j : Fin n, Y j • e j) -
                (∑ j : Fin n, Y j • e j) * (∑ i : Fin n, X i • e i)) ^ 2 *
              (ψ (X, Y)) ^ 2) := by funext Y; ring
    rw [MeasureTheory.integral_add hX_dX_int hX_pot_int, hsplitR,
      MeasureTheory.integral_add hX_dX_int hX_Yfull_int, MeasureTheory.integral_const_mul]
    linarith [hY_slice X]
  have hcomb := hstep_A.trans hstep_B
  change ((1 / 2 : ℝ) * γ ^ 2) * (∫ p : (Fin n → ℝ) × (Fin n → ℝ), (ψ p) ^ 2) ≤
    (1 / 2 : ℝ) * ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      ((∑ i : Fin n, (dψX i p) ^ 2) + (∑ i : Fin n, (dψY i p) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
            (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i)) ^ 2 *
          (ψ p) ^ 2)
  rw [mul_assoc (1 / 2 : ℝ) (γ ^ 2)]
  exact mul_le_mul_of_nonneg_left hcomb (by norm_num)

/-- **KHIC2a (`simpleLie_izComm_groundState_floor` — Campaign `69.71` Theorem `IZ-COMM`):**
    For every compact connected simple Lie group `(G, L)` (`H := carrierRange L`), every
    `0 < g_ym`, every `0 < R`, and every compactly supported `C¹` wavefunction `(ψ, dψX, dψY)`
    vanishing outside `[-R, R]^n × [-R, R]^n`, `izCommFloor` is strictly positive and lower-bounds
    `izCommEnergy` in `L²(ℝ^n × ℝ^n)`. -/
theorem simpleLie_izComm_groundState_floor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {g_ym R : ℝ} (hg_pos : 0 < g_ym) (hR : 0 < R)
    (ψ : (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) ×
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) → ℝ)
    (dψX dψY : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) →
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) ×
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdX_cont : ∀ i, Continuous (dψX i))
    (hdY_cont : ∀ i, Continuous (dψY i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivX : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
        (dψX i (Function.update X i t, Y)) t)
    (hderivY : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
        (dψY i (X, Function.update Y i t)) t) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let n := lieDimSubgroup H hCl
    let e := lieBasis H hCl
    0 < izCommFloor n (killingRatio L) g_ym ∧
    izCommFloor n (killingRatio L) g_ym * (∫ p, (ψ p) ^ 2) ≤
      izCommEnergy (fun i ↦ (e i).1) g_ym ψ dψX dψY := by
  intro H hCl n e
  have hn_ge3 : 3 ≤ n := three_le_finrank_lieTangent L
  have hkill_coerc := killingCasimir_coercive L e (span_lieBasis H hCl)
  have he_ortho : IsFrobOrthonormal e := isFrobOrthonormal_lieBasis H hCl
  have hcas_lb : ∀ X : Fin n → ℝ,
      killingRatio L * (∑ i : Fin n, (X i) ^ 2) ≤
        ∑ j : Fin n,
          frobNorm ((∑ i : Fin n, X i • (e i).1) * (e j).1 -
            (e j).1 * (∑ i : Fin n, X i • (e i).1)) ^ 2 := by
    intro X
    let Xhat : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := linComb e X
    have hXhat_mem : Xhat ∈ lieTangent H hCl :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (X i) (e i).2
    have hXhat_norm : frobNorm Xhat ^ 2 = ∑ i : Fin n, (X i) ^ 2 :=
      frobNorm_linComb_sq he_ortho X
    have hcas := hkill_coerc.2 Xhat hXhat_mem
    rw [hXhat_norm] at hcas
    unfold adjointCasimirSq at hcas
    have heq_f : ∀ j : Fin n,
        frobNorm ((e j).1 * Xhat - Xhat * (e j).1) ^ 2 =
          frobNorm (Xhat * (e j).1 - (e j).1 * Xhat) ^ 2 := fun j ↦ by
      rw [frobNorm_sq_eq_frobInner, frobNorm_sq_eq_frobInner]
      have hneg : (e j).1 * Xhat - Xhat * (e j).1 =
          (-1 : ℝ) • (Xhat * (e j).1 - (e j).1 * Xhat) := by ext a b; simp
      rw [hneg, frobInner_smul_left, frobInner_symm, frobInner_smul_left, frobInner_symm]
      ring
    change killingRatio L * (∑ i : Fin n, (X i) ^ 2) ≤
      ∑ j : Fin n, frobNorm (Xhat * (e j).1 - (e j).1 * Xhat) ^ 2
    simpa only [heq_f] using hcas
  exact izComm_groundState_floor_of_casimir hn_ge3 (fun i ↦ (e i).1) hkill_coerc.1
    hg_pos hR hcas_lb ψ dψX dψY hψ_cont hdX_cont hdY_cont hsupp hderivX hderivY

/-! ### Smooth compactly supported `C¹` polynomial bumps and two-sided `U(1)` / `U(2)` falsifiers -/

private def bumpEven (L t : ℝ) : ℝ :=
  if |t| ≤ L then (L ^ 2 - t ^ 2) ^ 2 else 0

private def bumpEvenDeriv (L t : ℝ) : ℝ :=
  if |t| ≤ L then -4 * t * (L ^ 2 - t ^ 2) else 0

private def bumpOdd (L t : ℝ) : ℝ :=
  if |t| ≤ L then t * (L ^ 2 - t ^ 2) ^ 2 else 0

private def bumpOddDeriv (L t : ℝ) : ℝ :=
  if |t| ≤ L then (L ^ 2 - t ^ 2) * (L ^ 2 - 5 * t ^ 2) else 0

private lemma continuous_bumpEven (L : ℝ) : Continuous (bumpEven L) := by
  unfold bumpEven
  refine continuous_if_le continuous_abs continuous_const
    (((continuous_const.sub (continuous_pow 2)).pow 2).continuousOn)
    continuousOn_const fun t ht ↦ ?_
  have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, ht]
  rw [hsq, sub_self]; norm_num

private lemma continuous_bumpEvenDeriv (L : ℝ) : Continuous (bumpEvenDeriv L) := by
  unfold bumpEvenDeriv
  refine continuous_if_le continuous_abs continuous_const
    (((continuous_const.mul continuous_id').mul
      (continuous_const.sub (continuous_pow 2))).continuousOn)
    continuousOn_const fun t ht ↦ ?_
  have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, ht]
  rw [hsq, sub_self, mul_zero]

private lemma continuous_bumpOdd (L : ℝ) : Continuous (bumpOdd L) := by
  unfold bumpOdd
  refine continuous_if_le continuous_abs continuous_const
    ((continuous_id'.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).continuousOn)
    continuousOn_const fun t ht ↦ ?_
  have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, ht]
  rw [hsq, sub_self]; ring

private lemma continuous_bumpOddDeriv (L : ℝ) : Continuous (bumpOddDeriv L) := by
  unfold bumpOddDeriv
  refine continuous_if_le continuous_abs continuous_const
    (((continuous_const.sub (continuous_pow 2)).mul
      (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousOn)
    continuousOn_const fun t ht ↦ ?_
  have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, ht]
  rw [hsq, sub_self, zero_mul]

private lemma hasDerivAt_bumpEven {L : ℝ} (_hL : 0 < L) (t : ℝ) :
    HasDerivAt (bumpEven L) (bumpEvenDeriv L t) t := by
  have hp : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (L ^ 2 - u ^ 2) ^ 2)
      (-4 * s * (L ^ 2 - s ^ 2)) s := fun s ↦
    (((hasDerivAt_const s (L ^ 2)).sub (hasDerivAt_pow 2 s)).pow 2).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  rcases lt_trichotomy |t| L with hlt | heq | hgt
  · have hev : bumpEven L =ᶠ[𝓝 t] fun u ↦ (L ^ 2 - u ^ 2) ^ 2 := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with u hu
      have hle_u : |u| ≤ L := le_of_lt hu
      simp only [bumpEven, hle_u, ↓reduceIte]
    have hle_t : |t| ≤ L := hlt.le
    simp only [bumpEvenDeriv, hle_t, ↓reduceIte]
    exact (hp t).congr_of_eventuallyEq hev
  · have hle_t : |t| ≤ L := heq.le
    have hderiv0 : bumpEvenDeriv L t = 0 := by
      simp only [bumpEvenDeriv, hle_t, ↓reduceIte]
      have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, heq]
      rw [hsq]; ring
    rw [hderiv0, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun u : ℝ ↦ |u - t| * (2 * L) ^ 2) (fun u ↦ ?_) ?_
    · rw [Real.norm_eq_abs, slope_def_field]
      simp only [bumpEven, hle_t, ↓reduceIte]
      have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, heq]
      rw [hsq, sub_self, zero_pow two_ne_zero, sub_zero]
      by_cases hu : |u| ≤ L
      · simp only [hu, ↓reduceIte]
        by_cases hut : u = t
        · subst hut; simp
        · have hfac : (L ^ 2 - u ^ 2) ^ 2 / (u - t) = (u - t) * (u + t) ^ 2 := by
            rw [← hsq]; field_simp [sub_ne_zero.mpr hut]; ring
          rw [hfac, abs_mul, abs_pow]
          have hsum_le : |u + t| ≤ 2 * L := by
            calc |u + t| ≤ |u| + |t| := abs_add_le u t
              _ ≤ L + L := by linarith [hu, heq]
              _ = 2 * L := by ring
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsum_le 2) (abs_nonneg _)
      · simp only [hu, ↓reduceIte, zero_div, abs_zero]
        exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · have hcont : Continuous (fun u : ℝ ↦ |u - t| * (2 * L) ^ 2) := by continuity
      simpa using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
  · have hev : bumpEven L =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with u hu
      have hnle : ¬ |u| ≤ L := not_le.mpr hu
      simp only [bumpEven, hnle, ↓reduceIte]
    have hnle_t : ¬ |t| ≤ L := not_le.mpr hgt
    simp only [bumpEvenDeriv, hnle_t, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bumpOdd {L : ℝ} (hL : 0 < L) (t : ℝ) :
    HasDerivAt (bumpOdd L) (bumpOddDeriv L t) t := by
  have hp : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u * (L ^ 2 - u ^ 2) ^ 2)
      ((L ^ 2 - s ^ 2) * (L ^ 2 - 5 * s ^ 2)) s := fun s ↦
    ((hasDerivAt_id s).mul
      (((hasDerivAt_const s (L ^ 2)).sub (hasDerivAt_pow 2 s)).pow 2)).congr_deriv
        (by simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring)
  rcases lt_trichotomy |t| L with hlt | heq | hgt
  · have hev : bumpOdd L =ᶠ[𝓝 t] fun u ↦ u * (L ^ 2 - u ^ 2) ^ 2 := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with u hu
      have hle_u : |u| ≤ L := le_of_lt hu
      simp only [bumpOdd, hle_u, ↓reduceIte]
    have hle_t : |t| ≤ L := hlt.le
    simp only [bumpOddDeriv, hle_t, ↓reduceIte]
    exact (hp t).congr_of_eventuallyEq hev
  · have hle_t : |t| ≤ L := heq.le
    have hderiv0 : bumpOddDeriv L t = 0 := by
      simp only [bumpOddDeriv, hle_t, ↓reduceIte]
      have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, heq]
      rw [hsq]; ring
    rw [hderiv0, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun u : ℝ ↦ (L * |u - t|) * (2 * L) ^ 2) (fun u ↦ ?_) ?_
    · rw [Real.norm_eq_abs, slope_def_field]
      simp only [bumpOdd, hle_t, ↓reduceIte]
      have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, heq]
      rw [hsq, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
      by_cases hu : |u| ≤ L
      · simp only [hu, ↓reduceIte]
        by_cases hut : u = t
        · subst hut; simp
        · have hfac : u * (L ^ 2 - u ^ 2) ^ 2 / (u - t) = u * (u - t) * (u + t) ^ 2 := by
            rw [← hsq]; field_simp [sub_ne_zero.mpr hut]; ring
          rw [hfac, abs_mul, abs_mul, abs_pow]
          have hsum_le : |u + t| ≤ 2 * L := by
            calc |u + t| ≤ |u| + |t| := abs_add_le u t
              _ ≤ L + L := by linarith [hu, heq]
              _ = 2 * L := by ring
          have h1 : |u| * |u - t| ≤ L * |u - t| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
          have h2 : |u + t| ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
          exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hL.le (abs_nonneg _))
      · simp only [hu, ↓reduceIte, zero_div, abs_zero]
        positivity
    · have hcont : Continuous (fun u : ℝ ↦ (L * |u - t|) * (2 * L) ^ 2) := by continuity
      simpa using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
  · have hev : bumpOdd L =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with u hu
      have hnle : ¬ |u| ≤ L := not_le.mpr hu
      simp only [bumpOdd, hnle, ↓reduceIte]
    have hnle_t : ¬ |t| ≤ L := not_le.mpr hgt
    simp only [bumpOddDeriv, hnle_t, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma bumpEven_vanish {L t : ℝ} (ht : L ≤ |t|) : bumpEven L t = 0 := by
  unfold bumpEven
  by_cases h : |t| ≤ L
  · simp only [h, ↓reduceIte]
    have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, le_antisymm h ht]
    rw [hsq]; ring
  · simp only [h, ↓reduceIte]

private lemma bumpEvenDeriv_vanish {L t : ℝ} (ht : L ≤ |t|) : bumpEvenDeriv L t = 0 := by
  unfold bumpEvenDeriv
  by_cases h : |t| ≤ L
  · simp only [h, ↓reduceIte]
    have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, le_antisymm h ht]
    rw [hsq]; ring
  · simp only [h, ↓reduceIte]

private lemma bumpOdd_vanish {L t : ℝ} (ht : L ≤ |t|) : bumpOdd L t = 0 := by
  unfold bumpOdd
  by_cases h : |t| ≤ L
  · simp only [h, ↓reduceIte]
    have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, le_antisymm h ht]
    rw [hsq]; ring
  · simp only [h, ↓reduceIte]

private lemma bumpOddDeriv_vanish {L t : ℝ} (ht : L ≤ |t|) : bumpOddDeriv L t = 0 := by
  unfold bumpOddDeriv
  by_cases h : |t| ≤ L
  · simp only [h, ↓reduceIte]
    have hsq : t ^ 2 = L ^ 2 := by rw [← sq_abs, le_antisymm h ht]
    rw [hsq]; ring
  · simp only [h, ↓reduceIte]

private lemma bumpEven_and_odd_integrals {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ, (bumpEven L t) ^ 2) = (256 / 315 : ℝ) * L ^ 9 ∧
    (∫ t : ℝ, (bumpEvenDeriv L t) ^ 2) = (256 / 105 : ℝ) * L ^ 7 ∧
    (∫ t : ℝ, (bumpOdd L t) ^ 2) = (256 / 3465 : ℝ) * L ^ 11 ∧
    (∫ t : ℝ, (bumpOddDeriv L t) ^ 2) = (256 / 315 : ℝ) * L ^ 9 ∧
    (∫ t : ℝ, bumpEven L t * bumpOdd L t) = 0 := by
  have hle : -L ≤ L := by linarith
  have to_interval : ∀ {f : ℝ → ℝ}, (∀ t : ℝ, L ≤ |t| → f t = 0) →
      (∫ t : ℝ, f t) = ∫ t in (-L)..L, f t := by
    intro f hvan
    have hcompl : ∀ t : ℝ, t ∉ Set.Ioc (-L) L → f t = 0 := by
      intro t ht
      apply hvan t
      by_contra hlt
      rcases abs_lt.mp (not_le.mp hlt) with ⟨h1, h2⟩
      exact ht ⟨h1, h2.le⟩
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc (-L) L
    · simp [ht]
    · simp [ht, hcompl t ht]
  have h_uIcc : ∀ {t : ℝ}, t ∈ Set.uIcc (-L) L → |t| ≤ L := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact abs_le.mpr ht
  have hmon : ∀ (c : ℝ) (k : ℕ) (x : ℝ),
      HasDerivAt (fun u : ℝ ↦ c * u ^ (k + 1)) (c * ((k + 1 : ℕ) : ℝ) * x ^ k) x :=
    fun c k x ↦ ((hasDerivAt_pow (k + 1) x).const_mul c).congr_deriv (by push_cast; ring)
  have hI1 : (∫ t : ℝ, (bumpEven L t) ^ 2) = (256 / 315 : ℝ) * L ^ 9 := by
    rw [to_interval (fun t ht ↦ by rw [bumpEven_vanish ht]; ring)]
    have hcongr : (∫ t in (-L)..L, (bumpEven L t) ^ 2) =
        ∫ t in (-L)..L, (L ^ 2 - t ^ 2) ^ 4 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hle_t := h_uIcc ht
      simp only [bumpEven, hle_t, ↓reduceIte]; ring
    rw [hcongr]
    let F₁ : ℝ → ℝ := fun u ↦
      ((L ^ 8 * u ^ 1 + -(4 / 3 : ℝ) * L ^ 6 * u ^ 3) +
        ((6 / 5 : ℝ) * L ^ 4 * u ^ 5 + -(4 / 7 : ℝ) * L ^ 2 * u ^ 7)) +
        (1 / 9 : ℝ) * u ^ 9
    have hd₁ : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt F₁ ((L ^ 2 - x ^ 2) ^ 4) x := fun x _ ↦
      (((hmon (L ^ 8) 0 x).add (hmon (-(4 / 3 : ℝ) * L ^ 6) 2 x)).add
        ((hmon ((6 / 5 : ℝ) * L ^ 4) 4 x).add (hmon (-(4 / 7 : ℝ) * L ^ 2) 6 x)) |>.add
          (hmon (1 / 9 : ℝ) 8 x)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁
      ((by continuity : Continuous fun t : ℝ ↦ (L ^ 2 - t ^ 2) ^ 4).intervalIntegrable (-L) L)]
    dsimp [F₁]; ring
  have hI2 : (∫ t : ℝ, (bumpEvenDeriv L t) ^ 2) = (256 / 105 : ℝ) * L ^ 7 := by
    rw [to_interval (fun t ht ↦ by rw [bumpEvenDeriv_vanish ht]; ring)]
    have hcongr : (∫ t in (-L)..L, (bumpEvenDeriv L t) ^ 2) =
        ∫ t in (-L)..L, (-4 * t * (L ^ 2 - t ^ 2)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hle_t := h_uIcc ht
      simp only [bumpEvenDeriv, hle_t, ↓reduceIte]
    rw [hcongr]
    let F₂ : ℝ → ℝ := fun u ↦
      ((16 / 3 : ℝ) * L ^ 4 * u ^ 3 + -(32 / 5 : ℝ) * L ^ 2 * u ^ 5) + (16 / 7 : ℝ) * u ^ 7
    have hd₂ : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt F₂ ((-4 * x * (L ^ 2 - x ^ 2)) ^ 2) x := fun x _ ↦
      (((hmon ((16 / 3 : ℝ) * L ^ 4) 2 x).add (hmon (-(32 / 5 : ℝ) * L ^ 2) 4 x)).add
        (hmon (16 / 7 : ℝ) 6 x)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
      ((by continuity : Continuous fun t : ℝ ↦
        (-4 * t * (L ^ 2 - t ^ 2)) ^ 2).intervalIntegrable (-L) L)]
    dsimp [F₂]; ring
  have hI3 : (∫ t : ℝ, (bumpOdd L t) ^ 2) = (256 / 3465 : ℝ) * L ^ 11 := by
    rw [to_interval (fun t ht ↦ by rw [bumpOdd_vanish ht]; ring)]
    have hcongr : (∫ t in (-L)..L, (bumpOdd L t) ^ 2) =
        ∫ t in (-L)..L, (t * (L ^ 2 - t ^ 2) ^ 2) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hle_t := h_uIcc ht
      simp only [bumpOdd, hle_t, ↓reduceIte]
    rw [hcongr]
    let F₃ : ℝ → ℝ := fun u ↦
      (((1 / 3 : ℝ) * L ^ 8 * u ^ 3 + -(4 / 5 : ℝ) * L ^ 6 * u ^ 5) +
        ((6 / 7 : ℝ) * L ^ 4 * u ^ 7 + -(4 / 9 : ℝ) * L ^ 2 * u ^ 9)) +
        (1 / 11 : ℝ) * u ^ 11
    have hd₃ : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt F₃ ((x * (L ^ 2 - x ^ 2) ^ 2) ^ 2) x := fun x _ ↦
      (((hmon ((1 / 3 : ℝ) * L ^ 8) 2 x).add (hmon (-(4 / 5 : ℝ) * L ^ 6) 4 x)).add
        ((hmon ((6 / 7 : ℝ) * L ^ 4) 6 x).add (hmon (-(4 / 9 : ℝ) * L ^ 2) 8 x)) |>.add
          (hmon (1 / 11 : ℝ) 10 x)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₃
      ((by continuity : Continuous fun t : ℝ ↦
        (t * (L ^ 2 - t ^ 2) ^ 2) ^ 2).intervalIntegrable (-L) L)]
    dsimp [F₃]; ring
  have hI4 : (∫ t : ℝ, (bumpOddDeriv L t) ^ 2) = (256 / 315 : ℝ) * L ^ 9 := by
    rw [to_interval (fun t ht ↦ by rw [bumpOddDeriv_vanish ht]; ring)]
    have hcongr : (∫ t in (-L)..L, (bumpOddDeriv L t) ^ 2) =
        ∫ t in (-L)..L, ((L ^ 2 - t ^ 2) * (L ^ 2 - 5 * t ^ 2)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hle_t := h_uIcc ht
      simp only [bumpOddDeriv, hle_t, ↓reduceIte]
    rw [hcongr]
    let F₄ : ℝ → ℝ := fun u ↦
      ((L ^ 8 * u ^ 1 + -(4 : ℝ) * L ^ 6 * u ^ 3) +
        ((46 / 5 : ℝ) * L ^ 4 * u ^ 5 + -(60 / 7 : ℝ) * L ^ 2 * u ^ 7)) +
        (25 / 9 : ℝ) * u ^ 9
    have hd₄ : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt F₄ (((L ^ 2 - x ^ 2) * (L ^ 2 - 5 * x ^ 2)) ^ 2) x := fun x _ ↦
      (((hmon (L ^ 8) 0 x).add (hmon (-(4 : ℝ) * L ^ 6) 2 x)).add
        ((hmon ((46 / 5 : ℝ) * L ^ 4) 4 x).add (hmon (-(60 / 7 : ℝ) * L ^ 2) 6 x)) |>.add
          (hmon (25 / 9 : ℝ) 8 x)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₄
      ((by continuity : Continuous fun t : ℝ ↦
        ((L ^ 2 - t ^ 2) * (L ^ 2 - 5 * t ^ 2)) ^ 2).intervalIntegrable (-L) L)]
    dsimp [F₄]; ring
  have hI5 : (∫ t : ℝ, bumpEven L t * bumpOdd L t) = 0 := by
    rw [to_interval (fun t ht ↦ by rw [bumpEven_vanish ht, zero_mul])]
    have hcongr : (∫ t in (-L)..L, bumpEven L t * bumpOdd L t) =
        ∫ t in (-L)..L, t * (L ^ 2 - t ^ 2) ^ 4 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hle_t := h_uIcc ht
      simp only [bumpEven, bumpOdd, hle_t, ↓reduceIte]; ring
    rw [hcongr]
    let F₅ : ℝ → ℝ := fun u ↦
      (((1 / 2 : ℝ) * L ^ 8 * u ^ 2 + -(1 : ℝ) * L ^ 6 * u ^ 4) +
        ((1 : ℝ) * L ^ 4 * u ^ 6 + -(1 / 2 : ℝ) * L ^ 2 * u ^ 8)) +
        (1 / 10 : ℝ) * u ^ 10
    have hd₅ : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt F₅ (x * (L ^ 2 - x ^ 2) ^ 4) x := fun x _ ↦
      (((hmon ((1 / 2 : ℝ) * L ^ 8) 1 x).add (hmon (-(1 : ℝ) * L ^ 6) 3 x)).add
        ((hmon ((1 : ℝ) * L ^ 4) 5 x).add (hmon (-(1 / 2 : ℝ) * L ^ 2) 7 x)) |>.add
          (hmon (1 / 10 : ℝ) 9 x)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₅
      ((by continuity : Continuous fun t : ℝ ↦ t * (L ^ 2 - t ^ 2) ^ 4).intervalIntegrable (-L) L)]
    dsimp [F₅]; ring
  exact ⟨hI1, hI2, hI3, hI4, hI5⟩

private lemma integral_fin_pi_prod_real {B : ℝ} :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ),
      (∀ i, Continuous (f i)) →
      (∀ i t, B ≤ |t| → f i t = 0) →
      (∫ x : Fin n → ℝ, ∏ i : Fin n, f i (x i)) =
        ∏ i : Fin n, ∫ t : ℝ, f i t
  | 0, _, _, _ => by
    have huniv : (Set.pi Set.univ fun _ : Fin 0 ↦ (Set.univ : Set ℝ)) = Set.univ := by
      ext x; simp
    have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [← huniv, Measure.pi_pi]
      simp
    simp [Measure.real, h1]
  | m + 1, f, hf_cont, hf_van => by
    let me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving me.symm (volume.prod volume) volume :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
    let gtail : (Fin m → ℝ) → ℝ := fun y ↦ ∏ j : Fin m, f j.succ (y j)
    have hgtail_cont : Continuous gtail :=
      continuous_finsetProd _ fun j _ ↦ (hf_cont j.succ).comp (continuous_apply j)
    let F : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ f 0 p.1 * gtail p.2
    have hfun : (fun p : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1), f i (me.symm p i)) = F := by
      funext ⟨s, y⟩
      rw [Fin.prod_univ_succ]
      simp [F, me, gtail, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hF_cont : Continuous F :=
      ((hf_cont 0).comp continuous_fst).mul (hgtail_cont.comp continuous_snd)
    have hF_int : Integrable F (volume.prod volume) := by
      refine hF_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro
        (isCompact_Icc (a := -B) (b := B) |>.prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -B) (b := B)))
        fun p hp ↦ ?_
      by_cases h0 : B ≤ |p.1|
      · dsimp [F]; rw [hf_van 0 p.1 h0, zero_mul]
      · by_cases hm : ∃ j : Fin m, B ≤ |p.2 j|
        · rcases hm with ⟨j, hj⟩
          dsimp [F, gtail]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (hf_van j.succ (p.2 j) hj), mul_zero]
        · push Not at h0 hm
          exfalso
          exact hp ⟨abs_le.mp h0.le, fun j _ ↦ abs_le.mp (hm j).le⟩
    rw [hfun, MeasureTheory.integral_prod F hF_int]
    simp_rw [F, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const,
      integral_fin_pi_prod_real m (fun j ↦ f j.succ) (fun j ↦ hf_cont j.succ)
        (fun j t ht ↦ hf_van j.succ t ht)]
    exact (Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ ∫ t : ℝ, f i t)).symm

private lemma integral_central_tensor {m : ℕ} {B_c B_p : ℝ}
    {fX fY : ℝ → ℝ} {G_perp : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hfX : Continuous fX) (hfY : Continuous fY) (hGp : Continuous G_perp)
    (hvX : ∀ t, B_c ≤ |t| → fX t = 0) (hvY : ∀ t, B_c ≤ |t| → fY t = 0)
    (hvG : ∀ q, (∃ j : Fin m, B_p ≤ |q.1 j| ∨ B_p ≤ |q.2 j|) → G_perp q = 0) :
    (∫ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      fX (p.1 0) * fY (p.2 0) * G_perp (Fin.tail p.1, Fin.tail p.2)) =
    (∫ t : ℝ, fX t) * (∫ t : ℝ, fY t) *
      (∫ q : (Fin m → ℝ) × (Fin m → ℝ), G_perp q) := by
  let B := max B_c B_p
  have hBc : B_c ≤ B := le_max_left _ _
  have hBp : B_p ≤ B := le_max_right _ _
  let htail : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
    continuous_pi fun j ↦ continuous_apply j.succ
  let Φ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    fX (p.1 0) * fY (p.2 0) * G_perp (Fin.tail p.1, Fin.tail p.2)
  have hΦ_cont : Continuous Φ :=
    ((hfX.comp ((continuous_apply 0).comp continuous_fst)).mul
      (hfY.comp ((continuous_apply 0).comp continuous_snd))).mul
      (hGp.comp ((htail.comp continuous_fst).prodMk (htail.comp continuous_snd)))
  have hΦ_int : Integrable Φ volume := by
    refine hΦ_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := B) fun p ⟨k, hk⟩ ↦ ?_)
    refine Fin.cases (fun hk0 ↦ ?_) (fun j hkj ↦ ?_) k hk
    · rcases hk0 with h1 | h2
      · dsimp [Φ]; rw [hvX (p.1 0) (hBc.trans h1)]; ring
      · dsimp [Φ]; rw [hvY (p.2 0) (hBc.trans h2)]; ring
    · dsimp [Φ]
      have hG0 : G_perp (Fin.tail p.1, Fin.tail p.2) = 0 := hvG _ ⟨j, by
        rcases hkj with h1 | h2
        · left; exact hBp.trans h1
        · right; exact hBp.trans h2⟩
      rw [hG0]; ring
  have hGp_int : Integrable G_perp volume :=
    hGp.integrable_of_hasCompactSupport (hasCompactSupport_prod_of_cube_vanish hvG)
  let me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving me.symm (volume.prod volume) volume :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0).symm
  have hme_0 : ∀ (s : ℝ) (z : Fin m → ℝ), me.symm (s, z) 0 = s := fun s z ↦ by
    simp [me, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hme_tail : ∀ (s : ℝ) (z : Fin m → ℝ), Fin.tail (me.symm (s, z)) = z := fun s z ↦ by
    funext j; simp [Fin.tail, me, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hslice_int : ∀ (x_t : Fin m → ℝ),
      Integrable (fun u : ℝ × (Fin m → ℝ) ↦ fY u.1 * G_perp (x_t, u.2))
        (volume.prod volume) := fun x_t ↦ by
    have hc : Continuous (fun u : ℝ × (Fin m → ℝ) ↦ fY u.1 * G_perp (x_t, u.2)) :=
      (hfY.comp continuous_fst).mul
        (hGp.comp (continuous_const.prodMk continuous_snd))
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -B) (b := B) |>.prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -B) (b := B)))
      fun u hu ↦ ?_
    by_cases h0 : B ≤ |u.1|
    · rw [hvY u.1 (hBc.trans h0), zero_mul]
    · by_cases hm : ∃ j : Fin m, B ≤ |u.2 j|
      · rcases hm with ⟨j, hj⟩
        rw [hvG (x_t, u.2) ⟨j, Or.inr (hBp.trans hj)⟩, mul_zero]
      · push Not at h0 hm
        exfalso
        exact hu ⟨abs_le.mp h0.le, fun j _ ↦ abs_le.mp (hm j).le⟩
  have hinner_Y : ∀ X : Fin (m + 1) → ℝ,
      (∫ Y : Fin (m + 1) → ℝ, Φ (X, Y)) =
        fX (X 0) * ((∫ t : ℝ, fY t) * (∫ y_t : Fin m → ℝ, G_perp (Fin.tail X, y_t))) := by
    intro X
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
    have hpt : (fun u : ℝ × (Fin m → ℝ) ↦ Φ (X, me.symm u)) =
        fun u : ℝ × (Fin m → ℝ) ↦ fX (X 0) * (fY u.1 * G_perp (Fin.tail X, u.2)) := by
      funext ⟨s, y_t⟩
      dsimp [Φ]
      rw [hme_0, hme_tail]; ring
    rw [hpt, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_prod _ (hslice_int (Fin.tail X))]
    simp_rw [MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_mul_const]
  change (∫ p, Φ p ∂(volume.prod volume)) =
    (∫ t : ℝ, fX t) * (∫ t : ℝ, fY t) *
      (∫ q : (Fin m → ℝ) × (Fin m → ℝ), G_perp q ∂(volume.prod volume))
  rw [MeasureTheory.integral_prod Φ hΦ_int]
  simp_rw [hinner_Y]
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map]
  let H_xt : (Fin m → ℝ) → ℝ := fun x_t ↦ ∫ y_t : Fin m → ℝ, G_perp (x_t, y_t)
  have hH_int : Integrable H_xt volume := hGp_int.integral_prod_left
  have hfX_int : Integrable fX volume := by
    refine hfX.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -B_c) (b := B_c)) fun t ht ↦ ?_
    apply hvX t; by_contra hlt; exact ht (abs_le.mp (not_le.mp hlt).le)
  have hptX : (fun u : ℝ × (Fin m → ℝ) ↦
      fX (me.symm u 0) * ((∫ t : ℝ, fY t) * H_xt (Fin.tail (me.symm u)))) =
      fun u : ℝ × (Fin m → ℝ) ↦ (fX u.1 * (∫ t : ℝ, fY t)) * H_xt u.2 := by
    funext ⟨s, x_t⟩; rw [hme_0, hme_tail]; ring
  rw [hptX]
  have hprod_X_int : Integrable
      (fun u : ℝ × (Fin m → ℝ) ↦ (fX u.1 * (∫ t : ℝ, fY t)) * H_xt u.2)
      (volume.prod volume) := (hfX_int.mul_const (∫ t : ℝ, fY t)).mul_prod hH_int
  rw [MeasureTheory.integral_prod _ hprod_X_int]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
    ← MeasureTheory.integral_prod G_perp hGp_int]

private def centralTensorPsi {m : ℕ} (bX bY : ℝ → ℝ)
    (ψ_p : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : ℝ :=
  bX (p.1 0) * bY (p.2 0) * ψ_p (Fin.tail p.1, Fin.tail p.2)

private def centralTensorDX {m : ℕ} (bX dbX bY : ℝ → ℝ)
    (ψ_p : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (dX_p : Fin m → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) :
    Fin (m + 1) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
  Fin.cases
    (fun p ↦ dbX (p.1 0) * bY (p.2 0) * ψ_p (Fin.tail p.1, Fin.tail p.2))
    (fun j p ↦ bX (p.1 0) * bY (p.2 0) * dX_p j (Fin.tail p.1, Fin.tail p.2))

private def centralTensorDY {m : ℕ} (bX bY dbY : ℝ → ℝ)
    (ψ_p : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (dY_p : Fin m → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) :
    Fin (m + 1) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
  Fin.cases
    (fun p ↦ bX (p.1 0) * dbY (p.2 0) * ψ_p (Fin.tail p.1, Fin.tail p.2))
    (fun j p ↦ bX (p.1 0) * bY (p.2 0) * dY_p j (Fin.tail p.1, Fin.tail p.2))

private lemma centralTensor_props {d m : ℕ}
    (e : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ)
    (he0_cent : ∀ k : Fin (m + 1), e 0 * e k = e k * e 0)
    (g_ym : ℝ) {L R_p : ℝ} (_hL : 0 < L) (_hRp : 0 < R_p)
    {bX dbX bY dbY : ℝ → ℝ}
    (hbX : Continuous bX) (hdbX : Continuous dbX)
    (hbY : Continuous bY) (hdbY : Continuous dbY)
    (hv_bX : ∀ t, L ≤ |t| → bX t = 0) (hv_dbX : ∀ t, L ≤ |t| → dbX t = 0)
    (hv_bY : ∀ t, L ≤ |t| → bY t = 0) (hv_dbY : ∀ t, L ≤ |t| → dbY t = 0)
    (hd_bX : ∀ t, HasDerivAt bX (dbX t) t) (hd_bY : ∀ t, HasDerivAt bY (dbY t) t)
    {ψ_p : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {dX_p dY_p : Fin m → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hψp_cont : Continuous ψ_p)
    (hdXp_cont : ∀ j, Continuous (dX_p j)) (hdYp_cont : ∀ j, Continuous (dY_p j))
    (hψp_supp : ∀ q, (∃ j : Fin m, R_p ≤ |q.1 j| ∨ R_p ≤ |q.2 j|) → ψ_p q = 0)
    (hdXp : ∀ j X' Y' t,
      HasDerivAt (fun s ↦ ψ_p (Function.update X' j s, Y'))
        (dX_p j (Function.update X' j t, Y')) t)
    (hdYp : ∀ j X' Y' t,
      HasDerivAt (fun s ↦ ψ_p (X', Function.update Y' j s))
        (dY_p j (X', Function.update Y' j t)) t) :
    let Ψ := centralTensorPsi bX bY ψ_p
    let dΨX := centralTensorDX bX dbX bY ψ_p dX_p
    let dΨY := centralTensorDY bX bY dbY ψ_p dY_p
    let R := max L R_p
    Continuous Ψ ∧
    (∀ i, Continuous (dΨX i)) ∧
    (∀ i, Continuous (dΨY i)) ∧
    (∀ p, (∃ k : Fin (m + 1), R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → Ψ p = 0) ∧
    (∀ i X Y t,
      HasDerivAt (fun s ↦ Ψ (Function.update X i s, Y))
        (dΨX i (Function.update X i t, Y)) t) ∧
    (∀ i X Y t,
      HasDerivAt (fun s ↦ Ψ (X, Function.update Y i s))
        (dΨY i (X, Function.update Y i t)) t) ∧
    (∫ p, (Ψ p) ^ 2) =
      (∫ t, (bX t) ^ 2) * (∫ t, (bY t) ^ 2) * (∫ q, (ψ_p q) ^ 2) ∧
    izCommEnergy e g_ym Ψ dΨX dΨY =
      (∫ t, (bX t) ^ 2) * (∫ t, (bY t) ^ 2) *
        izCommEnergy (fun j ↦ e j.succ) g_ym ψ_p dX_p dY_p +
      (1 / 2 : ℝ) *
        ((∫ t, (dbX t) ^ 2) * (∫ t, (bY t) ^ 2) +
          (∫ t, (bX t) ^ 2) * (∫ t, (dbY t) ^ 2)) *
        (∫ q, (ψ_p q) ^ 2) := by
  intro Ψ dΨX dΨY R
  have htail_c : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
    continuous_pi fun j ↦ continuous_apply j.succ
  have hΨ_c : Continuous Ψ :=
    ((hbX.comp ((continuous_apply 0).comp continuous_fst)).mul
      (hbY.comp ((continuous_apply 0).comp continuous_snd))).mul
      (hψp_cont.comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
  have hdΨX_c : ∀ i, Continuous (dΨX i) := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ((hdbX.comp ((continuous_apply 0).comp continuous_fst)).mul
        (hbY.comp ((continuous_apply 0).comp continuous_snd))).mul
        (hψp_cont.comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
    · exact ((hbX.comp ((continuous_apply 0).comp continuous_fst)).mul
        (hbY.comp ((continuous_apply 0).comp continuous_snd))).mul
        ((hdXp_cont j).comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
  have hdΨY_c : ∀ i, Continuous (dΨY i) := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ((hbX.comp ((continuous_apply 0).comp continuous_fst)).mul
        (hdbY.comp ((continuous_apply 0).comp continuous_snd))).mul
        (hψp_cont.comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
    · exact ((hbX.comp ((continuous_apply 0).comp continuous_fst)).mul
        (hbY.comp ((continuous_apply 0).comp continuous_snd))).mul
        ((hdYp_cont j).comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
  have hΨ_supp : ∀ p, (∃ k : Fin (m + 1), R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → Ψ p = 0 := by
    intro p ⟨k, hk⟩
    refine Fin.cases (fun hk0 ↦ ?_) (fun j hkj ↦ ?_) k hk
    · rcases hk0 with h1 | h2
      · dsimp [Ψ, centralTensorPsi]; rw [hv_bX (p.1 0) ((le_max_left L R_p).trans h1)]; ring
      · dsimp [Ψ, centralTensorPsi]; rw [hv_bY (p.2 0) ((le_max_left L R_p).trans h2)]; ring
    · dsimp [Ψ, centralTensorPsi]
      have h0 : ψ_p (Fin.tail p.1, Fin.tail p.2) = 0 := hψp_supp _ ⟨j, by
        rcases hkj with h1 | h2
        · left; exact (le_max_right L R_p).trans h1
        · right; exact (le_max_right L R_p).trans h2⟩
      rw [h0]; ring
  have htail_upd0 : ∀ (Z : Fin (m + 1) → ℝ) (s : ℝ),
      Fin.tail (Function.update Z 0 s) = Fin.tail Z := fun Z s ↦ by
    funext j; simp [Fin.tail, Fin.succ_ne_zero]
  have htail_upds : ∀ (Z : Fin (m + 1) → ℝ) (j : Fin m) (s : ℝ),
      Fin.tail (Function.update Z j.succ s) = Function.update (Fin.tail Z) j s := fun Z j s ↦ by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [Fin.tail]
    · have hne : l.succ ≠ j.succ := fun h ↦ hlj (Fin.succ_injective _ h)
      simp [Fin.tail, Function.update_of_ne hne, Function.update_of_ne hlj]
  have hd_X : ∀ i X Y t,
      HasDerivAt (fun s ↦ Ψ (Function.update X i s, Y))
        (dΨX i (Function.update X i t, Y)) t := fun i X Y t ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hfn : (fun s ↦ Ψ (Function.update X 0 s, Y)) =
          fun s ↦ bX s * (bY (Y 0) * ψ_p (Fin.tail X, Fin.tail Y)) := by
        funext s; dsimp [Ψ, centralTensorPsi]
        rw [Function.update_self, htail_upd0]; ring
      rw [hfn]
      exact ((hd_bX t).mul_const _).congr_deriv (by
        dsimp [dΨX, centralTensorDX]; rw [Function.update_self, htail_upd0]; ring)
    · have hfn : (fun s ↦ Ψ (Function.update X j.succ s, Y)) =
          fun s ↦ (bX (X 0) * bY (Y 0)) *
            ψ_p (Function.update (Fin.tail X) j s, Fin.tail Y) := by
        funext s; dsimp [Ψ, centralTensorPsi]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail_upds]
      rw [hfn]
      exact ((hdXp j (Fin.tail X) (Fin.tail Y) t).const_mul _).congr_deriv (by
        dsimp [dΨX, centralTensorDX]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail_upds])
  have hd_Y : ∀ i X Y t,
      HasDerivAt (fun s ↦ Ψ (X, Function.update Y i s))
        (dΨY i (X, Function.update Y i t)) t := fun i X Y t ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hfn : (fun s ↦ Ψ (X, Function.update Y 0 s)) =
          fun s ↦ bY s * (bX (X 0) * ψ_p (Fin.tail X, Fin.tail Y)) := by
        funext s; dsimp [Ψ, centralTensorPsi]
        rw [Function.update_self, htail_upd0]; ring
      rw [hfn]
      exact ((hd_bY t).mul_const _).congr_deriv (by
        dsimp [dΨY, centralTensorDY]; rw [Function.update_self, htail_upd0]; ring)
    · have hfn : (fun s ↦ Ψ (X, Function.update Y j.succ s)) =
          fun s ↦ (bX (X 0) * bY (Y 0)) *
            ψ_p (Fin.tail X, Function.update (Fin.tail Y) j s) := by
        funext s; dsimp [Ψ, centralTensorPsi]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail_upds]
      rw [hfn]
      exact ((hdYp j (Fin.tail X) (Fin.tail Y) t).const_mul _).congr_deriv (by
        dsimp [dΨY, centralTensorDY]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, htail_upds])
  have hnorm : (∫ p, (Ψ p) ^ 2) =
      (∫ t, (bX t) ^ 2) * (∫ t, (bY t) ^ 2) * (∫ q, (ψ_p q) ^ 2) := by
    have hpt : (fun p ↦ (Ψ p) ^ 2) = fun p ↦
        (bX (p.1 0)) ^ 2 * (bY (p.2 0)) ^ 2 * (ψ_p (Fin.tail p.1, Fin.tail p.2)) ^ 2 := by
      funext p; dsimp [Ψ, centralTensorPsi]; ring
    rw [hpt]
    exact integral_central_tensor (fX := fun t ↦ (bX t) ^ 2)
      (fY := fun t ↦ (bY t) ^ 2) (G_perp := fun q ↦ (ψ_p q) ^ 2)
      (hbX.pow 2) (hbY.pow 2) (hψp_cont.pow 2)
      (fun t ht ↦ by rw [hv_bX t ht]; ring)
      (fun t ht ↦ by rw [hv_bY t ht]; ring)
      (fun q hq ↦ by rw [hψp_supp q hq]; ring)
  refine ⟨hΨ_c, hdΨX_c, hdΨY_c, hΨ_supp, hd_X, hd_Y, hnorm, ?_⟩
  have hcomm_eq : ∀ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      (∑ i : Fin (m + 1), p.1 i • e i) * (∑ k : Fin (m + 1), p.2 k • e k) -
        (∑ k : Fin (m + 1), p.2 k • e k) * (∑ i : Fin (m + 1), p.1 i • e i) =
      (∑ j : Fin m, Fin.tail p.1 j • e j.succ) * (∑ l : Fin m, Fin.tail p.2 l • e l.succ) -
        (∑ l : Fin m, Fin.tail p.2 l • e l.succ) * (∑ j : Fin m, Fin.tail p.1 j • e j.succ) := by
    intro p
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun k ↦ p.2 k • e k)]
    set S_X := ∑ j : Fin m, p.1 j.succ • e j.succ
    set S_Y := ∑ l : Fin m, p.2 l.succ • e l.succ
    have hc_Y : (p.1 0 • e 0) * S_Y = S_Y * (p.1 0 • e 0) := by
      dsimp [S_Y]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he0_cent l.succ,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]
    have hc_X : S_X * (p.2 0 • e 0) = (p.2 0 • e 0) * S_X := by
      dsimp [S_X]
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← he0_cent j.succ,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm]
    have hc_0 : (p.1 0 • e 0) * (p.2 0 • e 0) = (p.2 0 • e 0) * (p.1 0 • e 0) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc (p.2 0), Algebra.mul_smul_comm (p.1 0), smul_comm]
    calc (p.1 0 • e 0 + S_X) * (p.2 0 • e 0 + S_Y) -
          (p.2 0 • e 0 + S_Y) * (p.1 0 • e 0 + S_X)
        = S_X * S_Y - S_Y * S_X := by
          rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, hc_0, hc_Y, hc_X]
          abel
      _ = (∑ j : Fin m, Fin.tail p.1 j • e j.succ) *
            (∑ l : Fin m, Fin.tail p.2 l • e l.succ) -
          (∑ l : Fin m, Fin.tail p.2 l • e l.succ) *
            (∑ j : Fin m, Fin.tail p.1 j • e j.succ) := rfl
  let Kp : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun q ↦
    (∑ j : Fin m, (dX_p j q) ^ 2) + (∑ j : Fin m, (dY_p j q) ^ 2) +
      g_ym ^ 2 * frobNorm
        ((∑ j : Fin m, q.1 j • e j.succ) * (∑ l : Fin m, q.2 l • e l.succ) -
          (∑ l : Fin m, q.2 l • e l.succ) * (∑ j : Fin m, q.1 j • e j.succ)) ^ 2 *
        (ψ_p q) ^ 2
  have hKp_cont : Continuous Kp := by
    refine ((continuous_finsetSum Finset.univ fun j _ ↦ (hdXp_cont j).pow 2).add
      (continuous_finsetSum Finset.univ fun j _ ↦ (hdYp_cont j).pow 2)).add ?_
    have hlin1 : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ∑ j : Fin m, q.1 j • e j.succ) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).smul continuous_const
    have hlin2 : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ∑ l : Fin m, q.2 l • e l.succ) :=
      continuous_finsetSum Finset.univ fun l _ ↦
        ((continuous_apply l).comp continuous_snd).smul continuous_const
    exact (continuous_const.mul
      ((continuous_frobNorm.comp ((hlin1.mul hlin2).sub (hlin2.mul hlin1))).pow 2)).mul
      (hψp_cont.pow 2)
  have hKp_van : ∀ q, (∃ j : Fin m, (R_p + 1) ≤ |q.1 j| ∨ (R_p + 1) ≤ |q.2 j|) → Kp q = 0 := by
    intro q ⟨j₀, hj₀⟩
    have hψ0 : ψ_p q = 0 := hψp_supp q ⟨j₀, by
      rcases hj₀ with h1 | h2
      · left; linarith
      · right; linarith⟩
    have hdX0 : ∀ j : Fin m, dX_p j q = 0 := fun j ↦ by
      rcases hj₀ with h1 | h2
      · exact deriv_vanish_outside_expanded_cube j
          (dΦ := fun X' ↦ dX_p j (X', q.2))
          (fun X' ⟨l, hl⟩ ↦ hψp_supp (X', q.2) ⟨l, Or.inl hl⟩)
          (fun X' t ↦ hdXp j X' q.2 t) q.1 ⟨j₀, h1⟩
      · have h0_ev : (fun s : ℝ ↦ ψ_p (Function.update q.1 j s, q.2)) =ᶠ[𝓝 (q.1 j)]
            fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hψp_supp _ ⟨j₀, Or.inr (by linarith)⟩
        have hd0 := (hasDerivAt_const (q.1 j) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hdXp j q.1 q.2 (q.1 j)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
    have hdY0 : ∀ j : Fin m, dY_p j q = 0 := fun j ↦ by
      rcases hj₀ with h1 | h2
      · have h0_ev : (fun s : ℝ ↦ ψ_p (q.1, Function.update q.2 j s)) =ᶠ[𝓝 (q.2 j)]
            fun _ ↦ 0 :=
          Filter.Eventually.of_forall fun s ↦ hψp_supp _ ⟨j₀, Or.inl (by linarith)⟩
        have hd0 := (hasDerivAt_const (q.2 j) (0 : ℝ)).congr_of_eventuallyEq h0_ev
        have hd1 := hdYp j q.1 q.2 (q.2 j)
        rw [Function.update_eq_self] at hd1
        exact hd1.unique hd0
      · exact deriv_vanish_outside_expanded_cube j
          (dΦ := fun Y' ↦ dY_p j (q.1, Y'))
          (fun Y' ⟨l, hl⟩ ↦ hψp_supp (q.1, Y') ⟨l, Or.inr hl⟩)
          (fun Y' t ↦ hdYp j q.1 Y' t) q.2 ⟨j₀, h2⟩
    dsimp [Kp]; simp [hψ0, hdX0, hdY0]
  let TermA : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    (bX (p.1 0)) ^ 2 * (bY (p.2 0)) ^ 2 * Kp (Fin.tail p.1, Fin.tail p.2)
  let TermBX : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    (dbX (p.1 0)) ^ 2 * (bY (p.2 0)) ^ 2 * (ψ_p (Fin.tail p.1, Fin.tail p.2)) ^ 2
  let TermBY : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    (bX (p.1 0)) ^ 2 * (dbY (p.2 0)) ^ 2 * (ψ_p (Fin.tail p.1, Fin.tail p.2)) ^ 2
  have hpt_E : ∀ p,
      ((∑ i : Fin (m + 1), (dΨX i p) ^ 2) + (∑ i : Fin (m + 1), (dΨY i p) ^ 2) +
        g_ym ^ 2 * frobNorm
          ((∑ i : Fin (m + 1), p.1 i • e i) * (∑ k : Fin (m + 1), p.2 k • e k) -
            (∑ k : Fin (m + 1), p.2 k • e k) * (∑ i : Fin (m + 1), p.1 i • e i)) ^ 2 *
          (Ψ p) ^ 2) =
      TermA p + (TermBX p + TermBY p) := by
    intro p
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i ↦ (dΨY i p) ^ 2), hcomm_eq p]
    dsimp [Ψ, dΨX, dΨY, centralTensorPsi, centralTensorDX, centralTensorDY,
      TermA, TermBX, TermBY, Kp]
    have hsX : (∑ j : Fin m,
        (bX (p.1 0) * bY (p.2 0) * dX_p j (Fin.tail p.1, Fin.tail p.2)) ^ 2) =
        (bX (p.1 0)) ^ 2 * (bY (p.2 0)) ^ 2 *
          ∑ j : Fin m, (dX_p j (Fin.tail p.1, Fin.tail p.2)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsY : (∑ j : Fin m,
        (bX (p.1 0) * bY (p.2 0) * dY_p j (Fin.tail p.1, Fin.tail p.2)) ^ 2) =
        (bX (p.1 0)) ^ 2 * (bY (p.2 0)) ^ 2 *
          ∑ j : Fin m, (dY_p j (Fin.tail p.1, Fin.tail p.2)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsX, hsY]; ring
  have hTermA_int : Integrable TermA volume := by
    have hc : Continuous TermA :=
      (((hbX.pow 2).comp ((continuous_apply 0).comp continuous_fst)).mul
        ((hbY.pow 2).comp ((continuous_apply 0).comp continuous_snd))).mul
        (hKp_cont.comp ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
    refine hc.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := max L (R_p + 1)) fun p ⟨k, hk⟩ ↦ ?_)
    refine Fin.cases (fun hk0 ↦ ?_) (fun j hkj ↦ ?_) k hk
    · rcases hk0 with h1 | h2
      · dsimp [TermA]; rw [hv_bX (p.1 0) ((le_max_left L (R_p + 1)).trans h1)]; ring
      · dsimp [TermA]; rw [hv_bY (p.2 0) ((le_max_left L (R_p + 1)).trans h2)]; ring
    · dsimp [TermA]
      rw [hKp_van _ ⟨j, by
        rcases hkj with h1 | h2
        · left; exact (le_max_right L (R_p + 1)).trans h1
        · right; exact (le_max_right L (R_p + 1)).trans h2⟩]; ring
  have hTermBX_int : Integrable TermBX volume := by
    have hc : Continuous TermBX :=
      (((hdbX.pow 2).comp ((continuous_apply 0).comp continuous_fst)).mul
        ((hbY.pow 2).comp ((continuous_apply 0).comp continuous_snd))).mul
        ((hψp_cont.pow 2).comp
          ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
    refine hc.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := max L R_p) fun p ⟨k, hk⟩ ↦ ?_)
    refine Fin.cases (fun hk0 ↦ ?_) (fun j hkj ↦ ?_) k hk
    · rcases hk0 with h1 | h2
      · dsimp [TermBX]; rw [hv_dbX (p.1 0) ((le_max_left L R_p).trans h1)]; ring
      · dsimp [TermBX]; rw [hv_bY (p.2 0) ((le_max_left L R_p).trans h2)]; ring
    · dsimp [TermBX]
      rw [hψp_supp _ ⟨j, by
        rcases hkj with h1 | h2
        · left; exact (le_max_right L R_p).trans h1
        · right; exact (le_max_right L R_p).trans h2⟩]; ring
  have hTermBY_int : Integrable TermBY volume := by
    have hc : Continuous TermBY :=
      (((hbX.pow 2).comp ((continuous_apply 0).comp continuous_fst)).mul
        ((hdbY.pow 2).comp ((continuous_apply 0).comp continuous_snd))).mul
        ((hψp_cont.pow 2).comp
          ((htail_c.comp continuous_fst).prodMk (htail_c.comp continuous_snd)))
    refine hc.integrable_of_hasCompactSupport
      (hasCompactSupport_prod_of_cube_vanish (B := max L R_p) fun p ⟨k, hk⟩ ↦ ?_)
    refine Fin.cases (fun hk0 ↦ ?_) (fun j hkj ↦ ?_) k hk
    · rcases hk0 with h1 | h2
      · dsimp [TermBY]; rw [hv_bX (p.1 0) ((le_max_left L R_p).trans h1)]; ring
      · dsimp [TermBY]; rw [hv_dbY (p.2 0) ((le_max_left L R_p).trans h2)]; ring
    · dsimp [TermBY]
      rw [hψp_supp _ ⟨j, by
        rcases hkj with h1 | h2
        · left; exact (le_max_right L R_p).trans h1
        · right; exact (le_max_right L R_p).trans h2⟩]; ring
  have hTermB_int : Integrable (fun p ↦ TermBX p + TermBY p) volume :=
    hTermBX_int.add hTermBY_int
  unfold izCommEnergy
  simp_rw [hpt_E]
  rw [MeasureTheory.integral_add hTermA_int hTermB_int,
    MeasureTheory.integral_add hTermBX_int hTermBY_int]
  have hIA : (∫ p, TermA p) =
      (∫ t, (bX t) ^ 2) * (∫ t, (bY t) ^ 2) * (∫ q, Kp q) :=
    integral_central_tensor (fX := fun t ↦ (bX t) ^ 2)
      (fY := fun t ↦ (bY t) ^ 2) (G_perp := Kp)
      (hbX.pow 2) (hbY.pow 2) hKp_cont
      (fun t ht ↦ by rw [hv_bX t ht]; ring)
      (fun t ht ↦ by rw [hv_bY t ht]; ring) hKp_van
  have hIBX : (∫ p, TermBX p) =
      (∫ t, (dbX t) ^ 2) * (∫ t, (bY t) ^ 2) * (∫ q, (ψ_p q) ^ 2) :=
    integral_central_tensor (fX := fun t ↦ (dbX t) ^ 2)
      (fY := fun t ↦ (bY t) ^ 2) (G_perp := fun q ↦ (ψ_p q) ^ 2)
      (hdbX.pow 2) (hbY.pow 2) (hψp_cont.pow 2)
      (fun t ht ↦ by rw [hv_dbX t ht]; ring)
      (fun t ht ↦ by rw [hv_bY t ht]; ring)
      (fun q hq ↦ by rw [hψp_supp q hq]; ring)
  have hIBY : (∫ p, TermBY p) =
      (∫ t, (bX t) ^ 2) * (∫ t, (dbY t) ^ 2) * (∫ q, (ψ_p q) ^ 2) :=
    integral_central_tensor (fX := fun t ↦ (bX t) ^ 2)
      (fY := fun t ↦ (dbY t) ^ 2) (G_perp := fun q ↦ (ψ_p q) ^ 2)
      (hbX.pow 2) (hdbY.pow 2) (hψp_cont.pow 2)
      (fun t ht ↦ by rw [hv_bX t ht]; ring)
      (fun t ht ↦ by rw [hv_dbY t ht]; ring)
      (fun q hq ↦ by rw [hψp_supp q hq]; ring)
  rw [hIA, hIBX, hIBY]
  dsimp [Kp]
  ring

/-- **KHIC2b (`abelian_izComm_infimum_zero_and_central_zeroGap`):**
    Two-sided falsifier companion to `simpleLie_izComm_groundState_floor`:
    (1) **Abelian `U(1)` / `T^r` ground-state infimum `0`:** on any pairwise commuting matrix basis
        `e : Fin n → Matrix (Fin d) (Fin d) ℂ`, for every `g_ym : ℝ` and `0 < ε`, there exists a
        nonzero compactly supported `C¹` wavepacket `(ψ, dψX, dψY)` with
        `0 ≤ izCommEnergy e g_ym ψ dψX dψY ≤ ε * ∫ p, (ψ p) ^ 2`;
    (2) **Reductive `U(2) = 𝔲(1) ⊕ 𝔰𝔲(2)` central-boson zero excitation gap:** when `e 0` is
        central (`∀ k, e 0 * e k = e k * e 0`, witnessed concretely on `U(2)` by
        `Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewSpace 2`), above any nonzero compactly
        supported `C¹` transverse state `(ψ_p, dX_p, dY_p)` and any `0 < ε`, there exist two
        `L²`-orthogonal compactly supported `C¹` states `ψ₀, ψ₁` whose normalized Rayleigh
        quotients both lie within `ε` of the transverse Rayleigh quotient and differ by `≤ ε`;
    (3) **4D marginality arithmetic:** `(4 : ℤ) - (d_st : ℤ) = 0 ↔ d_st = 4`. -/
theorem abelian_izComm_infimum_zero_and_central_zeroGap :
    (∀ {d n : ℕ} (e : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j : Fin n, e i * e j = e j * e i) →
      ∀ (g_ym : ℝ) {ε : ℝ}, 0 < ε →
      ∃ (R : ℝ) (ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
        (dψX dψY : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ),
        0 < R ∧ Continuous ψ ∧ (∀ i, Continuous (dψX i)) ∧ (∀ i, Continuous (dψY i)) ∧
        (∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
            (dψX i (Function.update X i t, Y)) t) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
            (dψY i (X, Function.update Y i t)) t) ∧
        0 < (∫ p, (ψ p) ^ 2) ∧
        0 ≤ izCommEnergy e g_ym ψ dψX dψY ∧
        izCommEnergy e g_ym ψ dψX dψY ≤ ε * (∫ p, (ψ p) ^ 2)) ∧
    ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewSpace 2 ∧
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M =
          M * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
     ∀ {d m : ℕ} (e : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ),
      (∀ k : Fin (m + 1), e 0 * e k = e k * e 0) →
      ∀ (g_ym : ℝ) {R_p : ℝ}, 0 < R_p →
      ∀ (ψ_p : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
        (dX_p dY_p : Fin m → (Fin m → ℝ) × (Fin m → ℝ) → ℝ),
        Continuous ψ_p → (∀ j, Continuous (dX_p j)) → (∀ j, Continuous (dY_p j)) →
        (∀ q, (∃ j : Fin m, R_p ≤ |q.1 j| ∨ R_p ≤ |q.2 j|) → ψ_p q = 0) →
        (∀ j X' Y' t,
          HasDerivAt (fun s ↦ ψ_p (Function.update X' j s, Y'))
            (dX_p j (Function.update X' j t, Y')) t) →
        (∀ j X' Y' t,
          HasDerivAt (fun s ↦ ψ_p (X', Function.update Y' j s))
            (dY_p j (X', Function.update Y' j t)) t) →
        0 < (∫ q, (ψ_p q) ^ 2) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (R : ℝ)
        (ψ₀ ψ₁ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
        (dψ₀X dψ₀Y dψ₁X dψ₁Y :
          Fin (m + 1) → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ),
        0 < R ∧ Continuous ψ₀ ∧ Continuous ψ₁ ∧
        (∀ i, Continuous (dψ₀X i)) ∧ (∀ i, Continuous (dψ₀Y i)) ∧
        (∀ i, Continuous (dψ₁X i)) ∧ (∀ i, Continuous (dψ₁Y i)) ∧
        (∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ₀ p = 0) ∧
        (∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ₁ p = 0) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ₀ (Function.update X i s, Y))
            (dψ₀X i (Function.update X i t, Y)) t) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ₀ (X, Function.update Y i s))
            (dψ₀Y i (X, Function.update Y i t)) t) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ₁ (Function.update X i s, Y))
            (dψ₁X i (Function.update X i t, Y)) t) ∧
        (∀ i X Y t,
          HasDerivAt (fun s ↦ ψ₁ (X, Function.update Y i s))
            (dψ₁Y i (X, Function.update Y i t)) t) ∧
        0 < (∫ p, (ψ₀ p) ^ 2) ∧ 0 < (∫ p, (ψ₁ p) ^ 2) ∧
        (∫ p, ψ₀ p * ψ₁ p) = 0 ∧
        izCommEnergy e g_ym ψ₀ dψ₀X dψ₀Y / (∫ p, (ψ₀ p) ^ 2) ≤
          izCommEnergy (fun j ↦ e j.succ) g_ym ψ_p dX_p dY_p / (∫ q, (ψ_p q) ^ 2) + ε ∧
        izCommEnergy e g_ym ψ₁ dψ₁X dψ₁Y / (∫ p, (ψ₁ p) ^ 2) ≤
          izCommEnergy (fun j ↦ e j.succ) g_ym ψ_p dX_p dY_p / (∫ q, (ψ_p q) ^ 2) + ε ∧
        |izCommEnergy e g_ym ψ₁ dψ₁X dψ₁Y / (∫ p, (ψ₁ p) ^ 2) -
          izCommEnergy e g_ym ψ₀ dψ₀X dψ₀Y / (∫ p, (ψ₀ p) ^ 2)| ≤ ε) ∧
    (∀ d_st : ℕ, (4 : ℤ) - (d_st : ℤ) = 0 ↔ d_st = 4) := by
  refine ⟨?_, ⟨?_, ?_⟩, fun d_st ↦ by omega⟩
  · -- Part 1: Abelian U(1) / T^r infimum = 0 via product of bumpEven wavepackets
    intro d n e hcomm g_ym ε hε
    let L : ℝ := Real.sqrt (3 * (n : ℝ) / ε) + 1
    have hL : 0 < L := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    have hints := bumpEven_and_odd_integrals hL
    set I₀ := (256 / 315 : ℝ) * L ^ 9
    have hI₀_pos : 0 < I₀ := by dsimp [I₀]; positivity
    let prodB : (Fin n → ℝ) → ℝ := fun Z ↦ ∏ k : Fin n, bumpEven L (Z k)
    let dprodB : Fin n → (Fin n → ℝ) → ℝ := fun i Z ↦
      ∏ k : Fin n, (if k = i then bumpEvenDeriv L (Z k) else bumpEven L (Z k))
    let ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ prodB p.1 * prodB p.2
    let dψX : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun i p ↦ dprodB i p.1 * prodB p.2
    let dψY : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun i p ↦ prodB p.1 * dprodB i p.2
    have hprod_c : Continuous prodB :=
      continuous_finsetProd Finset.univ fun k _ ↦ (continuous_bumpEven L).comp (continuous_apply k)
    have hdprod_c : ∀ i, Continuous (dprodB i) := fun i ↦
      continuous_finsetProd Finset.univ fun k _ ↦ by
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          exact (continuous_bumpEvenDeriv L).comp (continuous_apply k)
        · simp only [hki, ↓reduceIte]
          exact (continuous_bumpEven L).comp (continuous_apply k)
    have hψ_c : Continuous ψ := (hprod_c.comp continuous_fst).mul (hprod_c.comp continuous_snd)
    have hdX_c : ∀ i, Continuous (dψX i) := fun i ↦
      ((hdprod_c i).comp continuous_fst).mul (hprod_c.comp continuous_snd)
    have hdY_c : ∀ i, Continuous (dψY i) := fun i ↦
      (hprod_c.comp continuous_fst).mul ((hdprod_c i).comp continuous_snd)
    have hsupp : ∀ p, (∃ k, L ≤ |p.1 k| ∨ L ≤ |p.2 k|) → ψ p = 0 := by
      intro p ⟨k, hk⟩
      rcases hk with h1 | h2
      · dsimp [ψ]
        rw [show prodB p.1 = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (bumpEven_vanish h1), zero_mul]
      · dsimp [ψ]
        rw [show prodB p.2 = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (bumpEven_vanish h2), mul_zero]
    have hd_prod : ∀ (i : Fin n) (Z : Fin n → ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ prodB (Function.update Z i s))
          (dprodB i (Function.update Z i t)) t := fun i Z t ↦ by
      set rest := ∏ k ∈ Finset.univ.erase i, bumpEven L (Z k)
      have hfn : (fun s ↦ prodB (Function.update Z i s)) = fun s ↦ bumpEven L s * rest := by
        funext s
        dsimp [prodB]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hdr : dprodB i (Function.update Z i t) = bumpEvenDeriv L t * rest := by
        dsimp [dprodB]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          have hne := Finset.ne_of_mem_erase hk
          simp only [hne, ↓reduceIte, Function.update_of_ne hne]
      rw [hfn, hdr]
      exact (hasDerivAt_bumpEven hL t).mul_const rest
    have hdX : ∀ i X Y t,
        HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
          (dψX i (Function.update X i t, Y)) t :=
      fun i X Y t ↦ (hd_prod i X t).mul_const (prodB Y)
    have hdY : ∀ i X Y t,
        HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
          (dψY i (X, Function.update Y i t)) t :=
      fun i X Y t ↦ (hd_prod i Y t).const_mul (prodB X)
    have hprod2_int_val : (∫ Z : Fin n → ℝ, (prodB Z) ^ 2) = I₀ ^ n := by
      have hpt : (fun Z : Fin n → ℝ ↦ (prodB Z) ^ 2) =
          fun Z ↦ ∏ k : Fin n, (bumpEven L (Z k)) ^ 2 := by
        funext Z; dsimp [prodB]; exact (Finset.prod_pow Finset.univ 2 _).symm
      rw [hpt, integral_fin_pi_prod_real (B := L) n (fun _ t ↦ (bumpEven L t) ^ 2)
        (fun _ ↦ (continuous_bumpEven L).pow 2)
        (fun _ t ht ↦ by rw [bumpEven_vanish ht]; ring)]
      simp [hints.1, I₀]
    have hdprod2_int_val : ∀ i : Fin n,
        (∫ Z : Fin n → ℝ, (dprodB i Z) ^ 2) = (3 / L ^ 2) * I₀ ^ n := fun i ↦ by
      have hpt : (fun Z : Fin n → ℝ ↦ (dprodB i Z) ^ 2) =
          fun Z ↦ ∏ k : Fin n,
            (if k = i then (bumpEvenDeriv L (Z k)) ^ 2 else (bumpEven L (Z k)) ^ 2) := by
        funext Z; dsimp [dprodB]
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> rfl
      rw [hpt, integral_fin_pi_prod_real (B := L) n
        (fun k t ↦ if k = i then (bumpEvenDeriv L t) ^ 2 else (bumpEven L t) ^ 2)
        (fun k ↦ by
          by_cases hki : k = i
          · simp only [hki, ↓reduceIte]; exact (continuous_bumpEvenDeriv L).pow 2
          · simp only [hki, ↓reduceIte]; exact (continuous_bumpEven L).pow 2)
        (fun k t ht ↦ by
          by_cases hki : k = i
          · simp only [hki, ↓reduceIte, bumpEvenDeriv_vanish ht]; ring
          · simp only [hki, ↓reduceIte, bumpEven_vanish ht]; ring)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hints.2.1]
      have herase : (∏ k ∈ Finset.univ.erase i,
          ∫ t : ℝ, (if k = i then (bumpEvenDeriv L t) ^ 2 else (bumpEven L t) ^ 2)) =
          ∏ _k ∈ Finset.univ.erase i, I₀ := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne := Finset.ne_of_mem_erase hk
        simp only [hne, ↓reduceIte, hints.1]
      rw [herase]
      have hpow_split : I₀ ^ n = I₀ * ∏ _k ∈ Finset.univ.erase i, I₀ := by
        have := (Finset.mul_prod_erase Finset.univ (fun _ : Fin n ↦ I₀) (Finset.mem_univ i)).symm
        simpa using this
      rw [hpow_split]
      dsimp [I₀]
      field_simp [hL.ne']
      ring
    have hprod2_int : Integrable (fun Z : Fin n → ℝ ↦ (prodB Z) ^ 2) volume :=
      (hprod_c.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_cube_vanish (B := L) fun Z ⟨k, hk⟩ ↦ by
          dsimp [prodB]
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (bumpEven_vanish hk)]; ring)
    have hdprod2_int : ∀ i, Integrable (fun Z : Fin n → ℝ ↦ (dprodB i Z) ^ 2) volume :=
      fun i ↦ ((hdprod_c i).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_cube_vanish (B := L) fun Z ⟨k, hk⟩ ↦ by
          dsimp [dprodB]
          have hv : (if k = i then bumpEvenDeriv L (Z k) else bumpEven L (Z k)) = 0 := by
            split_ifs
            · exact bumpEvenDeriv_vanish hk
            · exact bumpEven_vanish hk
          rw [Finset.prod_eq_zero (Finset.mem_univ k) hv]; ring)
    have hψ2_val : (∫ p, (ψ p) ^ 2) = I₀ ^ n * I₀ ^ n := by
      have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (ψ p) ^ 2) =
          fun p ↦ (prodB p.1) ^ 2 * (prodB p.2) ^ 2 := by funext p; dsimp [ψ]; ring
      rw [hpt]
      change (∫ p, (prodB p.1) ^ 2 * (prodB p.2) ^ 2 ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod_mul
        (f := fun Z ↦ (prodB Z) ^ 2) (g := fun Z ↦ (prodB Z) ^ 2), hprod2_int_val]
    have hψ2_pos : 0 < ∫ p, (ψ p) ^ 2 := by rw [hψ2_val]; positivity
    have hcomm_zero : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        (∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) -
          (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i) = 0 := by
      intro p
      have heq : (∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j) =
          (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i) := by
        calc (∑ i : Fin n, p.1 i • e i) * (∑ j : Fin n, p.2 j • e j)
            = ∑ i : Fin n, ∑ j : Fin n, (p.1 i • e i) * (p.2 j • e j) := by
                rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
          _ = ∑ i : Fin n, ∑ j : Fin n, (p.2 j • e j) * (p.1 i • e i) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hcomm i j,
                  Algebra.smul_mul_assoc (p.2 j), Algebra.mul_smul_comm (p.1 i), smul_comm]
          _ = ∑ j : Fin n, ∑ i : Fin n, (p.2 j • e j) * (p.1 i • e i) := Finset.sum_comm
          _ = (∑ j : Fin n, p.2 j • e j) * (∑ i : Fin n, p.1 i • e i) := by
                simp_rw [← Matrix.mul_sum]; rw [← Matrix.sum_mul]
      exact sub_eq_zero.mpr heq
    have hfrob_zero : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      unfold frobNorm
      rw [frobInner_apply_sum]
      simp
    have hE_val : izCommEnergy e g_ym ψ dψX dψY =
        (3 * (n : ℝ) / L ^ 2) * (∫ p, (ψ p) ^ 2) := by
      unfold izCommEnergy
      simp_rw [hcomm_zero, hfrob_zero, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
      have hdX_i : ∀ i : Fin n, Integrable (fun p ↦ (dψX i p) ^ 2) volume := fun i ↦ by
        have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (dψX i p) ^ 2) =
            fun p ↦ (dprodB i p.1) ^ 2 * (prodB p.2) ^ 2 := by funext p; dsimp [dψX]; ring
        rw [hpt]; exact (hdprod2_int i).mul_prod hprod2_int
      have hdY_i : ∀ i : Fin n, Integrable (fun p ↦ (dψY i p) ^ 2) volume := fun i ↦ by
        have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (dψY i p) ^ 2) =
            fun p ↦ (prodB p.1) ^ 2 * (dprodB i p.2) ^ 2 := by funext p; dsimp [dψY]; ring
        rw [hpt]; exact hprod2_int.mul_prod (hdprod2_int i)
      rw [MeasureTheory.integral_add
          (integrable_finsetSum Finset.univ fun i _ ↦ hdX_i i)
          (integrable_finsetSum Finset.univ fun i _ ↦ hdY_i i),
        integral_finsetSum Finset.univ fun i _ ↦ hdX_i i,
        integral_finsetSum Finset.univ fun i _ ↦ hdY_i i]
      have hvX : ∀ i : Fin n, (∫ p, (dψX i p) ^ 2) = (3 / L ^ 2) * (I₀ ^ n * I₀ ^ n) := fun i ↦ by
        have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (dψX i p) ^ 2) =
            fun p ↦ (dprodB i p.1) ^ 2 * (prodB p.2) ^ 2 := by funext p; dsimp [dψX]; ring
        rw [hpt]
        change (∫ p, (dprodB i p.1) ^ 2 * (prodB p.2) ^ 2 ∂(volume.prod volume)) = _
        rw [MeasureTheory.integral_prod_mul
          (f := fun Z ↦ (dprodB i Z) ^ 2) (g := fun Z ↦ (prodB Z) ^ 2),
          hdprod2_int_val i, hprod2_int_val]; ring
      have hvY : ∀ i : Fin n, (∫ p, (dψY i p) ^ 2) = (3 / L ^ 2) * (I₀ ^ n * I₀ ^ n) := fun i ↦ by
        have hpt : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (dψY i p) ^ 2) =
            fun p ↦ (prodB p.1) ^ 2 * (dprodB i p.2) ^ 2 := by funext p; dsimp [dψY]; ring
        rw [hpt]
        change (∫ p, (prodB p.1) ^ 2 * (dprodB i p.2) ^ 2 ∂(volume.prod volume)) = _
        rw [MeasureTheory.integral_prod_mul
          (f := fun Z ↦ (prodB Z) ^ 2) (g := fun Z ↦ (dprodB i Z) ^ 2),
          hprod2_int_val, hdprod2_int_val i]; ring
      simp_rw [hvX, hvY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hψ2_val]
      ring
    refine ⟨L, ψ, dψX, dψY, hL, hψ_c, hdX_c, hdY_c, hsupp, hdX, hdY, hψ2_pos, ?_, ?_⟩
    · rw [hE_val]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (sq_nonneg L))
        hψ2_pos.le
    · rw [hE_val]
      refine mul_le_mul_of_nonneg_right ?_ hψ2_pos.le
      rw [div_le_iff₀ (sq_pos_of_pos hL)]
      have hsq_ge : 3 * (n : ℝ) / ε ≤ L ^ 2 := by
        have h1 : Real.sqrt (3 * (n : ℝ) / ε) ≤ L := by dsimp [L]; linarith
        calc 3 * (n : ℝ) / ε
            = (Real.sqrt (3 * (n : ℝ) / ε)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (by positivity) hε.le)).symm
          _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hm := mul_le_mul_of_nonneg_right hsq_ge hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hm
      linarith
  · -- Part 2a: Concrete U(2) central witness `i • I_2 ∈ skewSpace 2`
    refine ⟨?_, ?_, fun M ↦ by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]⟩
    · change (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
        -(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
    · intro h0
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
      simp [Complex.I_ne_zero] at h00
  · -- Part 2b: Central-boson `e 0` zero orthogonal excitation gap above any transverse state
    intro d m e he0 g_ym R_p hRp ψ_p dX_p dY_p hψp_c hdXp_c hdYp_c hψp_supp hdXp hdYp hNp ε hε
    let L : ℝ := Real.sqrt (7 / ε) + 1
    have hL : 0 < L := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    have h7_le : 7 / L ^ 2 ≤ ε := by
      rw [div_le_iff₀ (sq_pos_of_pos hL)]
      have h1 : Real.sqrt (7 / ε) ≤ L := by dsimp [L]; linarith
      have hsq : 7 / ε ≤ L ^ 2 := by
        calc 7 / ε = (Real.sqrt (7 / ε)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (by norm_num) hε.le)).symm
          _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hm := mul_le_mul_of_nonneg_right hsq hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hm
      linarith
    have hints := bumpEven_and_odd_integrals hL
    have hP0 := centralTensor_props e he0 g_ym hL hRp
      (continuous_bumpEven L) (continuous_bumpEvenDeriv L)
      (continuous_bumpEven L) (continuous_bumpEvenDeriv L)
      (fun _ ht ↦ bumpEven_vanish ht) (fun _ ht ↦ bumpEvenDeriv_vanish ht)
      (fun _ ht ↦ bumpEven_vanish ht) (fun _ ht ↦ bumpEvenDeriv_vanish ht)
      (hasDerivAt_bumpEven hL) (hasDerivAt_bumpEven hL)
      hψp_c hdXp_c hdYp_c hψp_supp hdXp hdYp
    have hP1 := centralTensor_props e he0 g_ym hL hRp
      (continuous_bumpOdd L) (continuous_bumpOddDeriv L)
      (continuous_bumpEven L) (continuous_bumpEvenDeriv L)
      (fun _ ht ↦ bumpOdd_vanish ht) (fun _ ht ↦ bumpOddDeriv_vanish ht)
      (fun _ ht ↦ bumpEven_vanish ht) (fun _ ht ↦ bumpEvenDeriv_vanish ht)
      (hasDerivAt_bumpOdd hL) (hasDerivAt_bumpEven hL)
      hψp_c hdXp_c hdYp_c hψp_supp hdXp hdYp
    let ψ₀ := centralTensorPsi (bumpEven L) (bumpEven L) ψ_p
    let dψ₀X := centralTensorDX (bumpEven L) (bumpEvenDeriv L) (bumpEven L) ψ_p dX_p
    let dψ₀Y := centralTensorDY (bumpEven L) (bumpEven L) (bumpEvenDeriv L) ψ_p dY_p
    let ψ₁ := centralTensorPsi (bumpOdd L) (bumpEven L) ψ_p
    let dψ₁X := centralTensorDX (bumpOdd L) (bumpOddDeriv L) (bumpEven L) ψ_p dX_p
    let dψ₁Y := centralTensorDY (bumpOdd L) (bumpEven L) (bumpEvenDeriv L) ψ_p dY_p
    have hR_pos : 0 < max L R_p := lt_of_lt_of_le hL (le_max_left L R_p)
    rcases hP0 with ⟨h0_c, hd0X_c, hd0Y_c, h0_supp, hd0X, hd0Y, hN0_eq, hE0_eq⟩
    rcases hP1 with ⟨h1_c, hd1X_c, hd1Y_c, h1_supp, hd1X, hd1Y, hN1_eq, hE1_eq⟩
    rw [hints.1] at hN0_eq
    rw [hints.1, hints.2.1] at hE0_eq
    rw [hints.2.2.1, hints.1] at hN1_eq
    rw [hints.2.2.1, hints.1, hints.2.2.2.1, hints.2.1] at hE1_eq
    have hN0_pos : 0 < ∫ p, (ψ₀ p) ^ 2 := by rw [hN0_eq]; positivity
    have hN1_pos : 0 < ∫ p, (ψ₁ p) ^ 2 := by rw [hN1_eq]; positivity
    have horth : (∫ p, ψ₀ p * ψ₁ p) = 0 := by
      have hpt : (fun p ↦ ψ₀ p * ψ₁ p) = fun p ↦
          (bumpEven L (p.1 0) * bumpOdd L (p.1 0)) *
            (bumpEven L (p.2 0)) ^ 2 *
            (ψ_p (Fin.tail p.1, Fin.tail p.2)) ^ 2 := by
        funext p; dsimp [ψ₀, ψ₁, centralTensorPsi]; ring
      rw [hpt, integral_central_tensor (B_c := L) (B_p := R_p)
        (fX := fun t ↦ bumpEven L t * bumpOdd L t)
        (fY := fun t ↦ (bumpEven L t) ^ 2)
        (G_perp := fun q ↦ (ψ_p q) ^ 2)
        ((continuous_bumpEven L).mul (continuous_bumpOdd L))
        ((continuous_bumpEven L).pow 2) (hψp_c.pow 2)
        (fun t ht ↦ by rw [bumpEven_vanish ht, zero_mul])
        (fun t ht ↦ by rw [bumpEven_vanish ht]; ring)
        (fun q hq ↦ by rw [hψp_supp q hq]; ring),
        hints.2.2.2.2, zero_mul, zero_mul]
    set Ep := izCommEnergy (fun j ↦ e j.succ) g_ym ψ_p dX_p dY_p
    set Np := ∫ q, (ψ_p q) ^ 2
    have hR0 : izCommEnergy e g_ym ψ₀ dψ₀X dψ₀Y / (∫ p, (ψ₀ p) ^ 2) =
        Ep / Np + 3 / L ^ 2 := by
      rw [hE0_eq, hN0_eq]
      field_simp [hL.ne', hNp.ne']
      ring
    have hR1 : izCommEnergy e g_ym ψ₁ dψ₁X dψ₁Y / (∫ p, (ψ₁ p) ^ 2) =
        Ep / Np + 7 / L ^ 2 := by
      rw [hE1_eq, hN1_eq]
      field_simp [hL.ne', hNp.ne']
      ring
    refine ⟨max L R_p, ψ₀, ψ₁, dψ₀X, dψ₀Y, dψ₁X, dψ₁Y,
      hR_pos, h0_c, h1_c, hd0X_c, hd0Y_c, hd1X_c, hd1Y_c,
      h0_supp, h1_supp, hd0X, hd0Y, hd1X, hd1Y,
      hN0_pos, hN1_pos, horth, ?_, ?_, ?_⟩
    · rw [hR0]
      have h3_le : 3 / L ^ 2 ≤ 7 / L ^ 2 := by
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
      linarith
    · rw [hR1]; linarith
    · rw [hR1, hR0]
      have hdiff : Ep / Np + 7 / L ^ 2 - (Ep / Np + 3 / L ^ 2) = 4 / L ^ 2 := by ring
      rw [hdiff, abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg L))]
      have h4_le : 4 / L ^ 2 ≤ 7 / L ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
      linarith

end
end KHIC2Scope

section KHIC3Scope

open MeasureTheory Finset Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.QuotientDatumLabelGuard4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 3 (`KHIC3`): `'t Hooft` `w₂ ≠ 0` Twisted Bundles & `SO(3)` / `Spin(4k)` Controls -/

/-- Cover link configuration on `Link4D N` placing `u` on links `(x, μ₁)` with `x μ₁ = 0`,
    `v` on links `(x, μ₂)` with `x μ₂ = 0`, and `1` on all other links. -/
def twistedPlaneConfig4D {N : Fin 4 → ℕ} {G_cov : Type*} [Group G_cov]
    (u v : G_cov) (μ₁ μ₂ : Fin 4) (e : Link4D N) : G_cov :=
  if e.2 = μ₁ ∧ e.1 μ₁ = 0 then u
  else if e.2 = μ₂ ∧ e.1 μ₂ = 0 then v
  else 1

private lemma shiftSite4D_apply_of_ne {N : Fin 4 → ℕ}
    (x : Site4D N) {ν μ : Fin 4} (hne : μ ≠ ν) :
    shiftSite4D x ν μ = x μ := by
  unfold shiftSite4D
  exact Function.update_of_ne hne _ _

private lemma twistedPlaneConfig4D_holonomy_eq
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G_cov : Type*} [Group G_cov]
    (u v : G_cov) {μ₁ μ₂ : Fin 4} (hμ : μ₁ < μ₂) (p : Plaquette4D N) :
    plaquetteHolonomy4D (twistedPlaneConfig4D (N := N) u v μ₁ μ₂) p =
      if p.2.1 = (μ₁, μ₂) ∧ p.1 μ₁ = 0 ∧ p.1 μ₂ = 0 then
        u * v * u⁻¹ * v⁻¹
      else 1 := by
  rcases p with ⟨x, ⟨⟨α, β⟩, hαβ⟩⟩
  have hne_αβ : α ≠ β := ne_of_lt hαβ
  have hne_μ : μ₁ ≠ μ₂ := ne_of_lt hμ
  by_cases hpq : (α, β) = (μ₁, μ₂)
  · cases hpq
    simp only [true_and]
    unfold plaquetteHolonomy4D twistedPlaneConfig4D
    dsimp only
    have hs1 : shiftSite4D x μ₁ μ₂ = x μ₂ := shiftSite4D_apply_of_ne x hne_μ.symm
    have hs2 : shiftSite4D x μ₂ μ₁ = x μ₁ := shiftSite4D_apply_of_ne x hne_μ
    simp only [hne_μ, hne_μ.symm, false_and, true_and, ↓reduceIte, hs1, hs2]
    by_cases hx1 : x μ₁ = 0
    · by_cases hx2 : x μ₂ = 0
      · simp [hx1, hx2]
      · simp [hx1, hx2]
    · by_cases hx2 : x μ₂ = 0
      · simp [hx1, hx2]
      · simp [hx1, hx2]
  · simp only [hpq, false_and, ↓reduceIte]
    have hf2 : twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (shiftSite4D x α, β) =
        twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (x, β) := by
      unfold twistedPlaneConfig4D; dsimp only
      by_cases hβ1 : β = μ₁
      · have hne1 : μ₁ ≠ α := hβ1 ▸ hne_αβ.symm
        simp only [hβ1, hne_μ, false_and, ↓reduceIte, shiftSite4D_apply_of_ne x hne1]
      · simp only [hβ1, false_and, ↓reduceIte]
        by_cases hβ2 : β = μ₂
        · have hne2 : μ₂ ≠ α := hβ2 ▸ hne_αβ.symm
          simp only [hβ2, shiftSite4D_apply_of_ne x hne2]
        · simp only [hβ2, false_and, ↓reduceIte]
    have hf3 : twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (shiftSite4D x β, α) =
        twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (x, α) := by
      unfold twistedPlaneConfig4D; dsimp only
      by_cases hα1 : α = μ₁
      · have hne1 : μ₁ ≠ β := hα1 ▸ hne_αβ
        simp only [hα1, hne_μ, false_and, ↓reduceIte, shiftSite4D_apply_of_ne x hne1]
      · simp only [hα1, false_and, ↓reduceIte]
        by_cases hα2 : α = μ₂
        · have hne2 : μ₂ ≠ β := hα2 ▸ hne_αβ
          simp only [hα2, shiftSite4D_apply_of_ne x hne2]
        · simp only [hα2, false_and, ↓reduceIte]
    unfold plaquetteHolonomy4D; dsimp only
    rw [hf2, hf3]
    by_cases hα_out : α ≠ μ₁ ∧ α ≠ μ₂
    · have ha1 : twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (x, α) = 1 := by
        unfold twistedPlaneConfig4D; dsimp only; simp [hα_out.1, hα_out.2]
      rw [ha1]; group
    · by_cases hβ_out : β ≠ μ₁ ∧ β ≠ μ₂
      · have hb1 : twistedPlaneConfig4D (N := N) u v μ₁ μ₂ (x, β) = 1 := by
          unfold twistedPlaneConfig4D; dsimp only; simp [hβ_out.1, hβ_out.2]
        rw [hb1]; group
      · exfalso
        have hα_in : α = μ₁ ∨ α = μ₂ := by tauto
        have hβ_in : β = μ₁ ∨ β = μ₂ := by tauto
        rcases hα_in with h1 | h1 <;> rcases hβ_in with h2 | h2
        · exact hne_αβ (h1.trans h2.symm)
        · exact hpq (Prod.ext h1 h2)
        · rw [h1, h2] at hαβ; exact lt_asymm hμ hαβ
        · exact hne_αβ (h1.trans h2.symm)

private lemma prod_zmod_mul_shift_inv_eq_one {M : ℕ} [NeZero M]
    {A : Type*} [CommGroup A] (f : ZMod M → A) :
    (∏ s : ZMod M, f s * (f (s + 1))⁻¹) = 1 := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hshift : (∏ s : ZMod M, f (s + 1)) = ∏ s : ZMod M, f s :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod M)) f
  rw [hshift, mul_inv_cancel]

private lemma sliceSite_props {N : Fin 4 → ℕ}
    {μ₁ μ₂ : Fin 4} (hμ : μ₁ < μ₂) (x₀ : Site4D N) (s₁ : ZMod (N μ₁)) (s₂ : ZMod (N μ₂)) :
    let y := Function.update (Function.update x₀ μ₁ s₁) μ₂ s₂
    y μ₁ = s₁ ∧ y μ₂ = s₂ ∧
    shiftSite4D y μ₁ = Function.update (Function.update x₀ μ₁ (s₁ + 1)) μ₂ s₂ ∧
    shiftSite4D y μ₂ = Function.update (Function.update x₀ μ₁ s₁) μ₂ (s₂ + 1) := by
  have hne : μ₁ ≠ μ₂ := ne_of_lt hμ
  intro y
  have hy1 : y μ₁ = s₁ := by
    dsimp [y]; rw [Function.update_of_ne hne, Function.update_self]
  have hy2 : y μ₂ = s₂ := by
    dsimp [y]; rw [Function.update_self]
  refine ⟨hy1, hy2, ?_, ?_⟩
  · funext ρ
    by_cases hρ1 : ρ = μ₁
    · subst hρ1
      unfold shiftSite4D
      rw [Function.update_self, hy1, Function.update_of_ne hne, Function.update_self]
    · by_cases hρ2 : ρ = μ₂
      · subst hρ2
        unfold shiftSite4D
        rw [Function.update_of_ne hne.symm, hy2, Function.update_self]
      · unfold shiftSite4D
        dsimp [y]
        rw [Function.update_of_ne hρ1, Function.update_of_ne hρ2, Function.update_of_ne hρ1,
          Function.update_of_ne hρ2, Function.update_of_ne hρ1]
  · funext ρ
    by_cases hρ2 : ρ = μ₂
    · subst hρ2
      unfold shiftSite4D
      rw [Function.update_self, hy2, Function.update_self]
    · unfold shiftSite4D
      dsimp [y]
      rw [Function.update_of_ne hρ2, Function.update_of_ne hρ2, Function.update_of_ne hρ2]

@[ext]
private structure CenterGroup (G : Type*) [Group G] where
  val : G
  mem : val ∈ Subgroup.center G

private instance instCommGroupCenterGroup (G : Type*) [Group G] :
    CommGroup (CenterGroup G) where
  mul a b := ⟨a.val * b.val, (Subgroup.center G).mul_mem a.mem b.mem⟩
  one := ⟨1, (Subgroup.center G).one_mem⟩
  inv a := ⟨a.val⁻¹, (Subgroup.center G).inv_mem a.mem⟩
  mul_assoc a b c := by ext; exact mul_assoc a.val b.val c.val
  one_mul a := by ext; exact one_mul a.val
  mul_one a := by ext; exact mul_one a.val
  inv_mul_cancel a := by ext; exact inv_mul_cancel a.val
  mul_comm a b := by ext; exact Subgroup.mem_center_iff.mp b.mem a.val

private lemma lift_slice_exists_central_non_one
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G_cov G_quot : Type*} [Group G_cov] [Group G_quot]
    (π : G_cov →* G_quot) (hπ_cent : π.ker ≤ Subgroup.center G_cov)
    {u v : G_cov} (hz_ker : u * v * u⁻¹ * v⁻¹ ∈ π.ker)
    (hz_ne : u * v * u⁻¹ * v⁻¹ ≠ 1)
    {μ₁ μ₂ : Fin 4} (hμ : μ₁ < μ₂)
    (W : Link4D N → G_cov)
    (hlift : ∀ e : Link4D N, π (W e) = π (twistedPlaneConfig4D (N := N) u v μ₁ μ₂ e))
    (x₀ : Site4D N) :
    ∃ (s₁ : ZMod (N μ₁)) (s₂ : ZMod (N μ₂)),
      let p : Plaquette4D N :=
        (Function.update (Function.update x₀ μ₁ s₁) μ₂ s₂, ⟨(μ₁, μ₂), hμ⟩)
      plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1 := by
  let U₀ : Link4D N → G_cov := twistedPlaneConfig4D (N := N) u v μ₁ μ₂
  let ζ_val : Link4D N → G_cov := fun e ↦ W e * (U₀ e)⁻¹
  have hζ_ker : ∀ e : Link4D N, ζ_val e ∈ π.ker := fun e ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hlift e, mul_inv_cancel]
  have hζ_cent : ∀ e : Link4D N, ζ_val e ∈ Subgroup.center G_cov :=
    fun e ↦ hπ_cent (hζ_ker e)
  have hW_eq : ∀ e : Link4D N, W e = ζ_val e * U₀ e := fun e ↦ by
    dsimp [ζ_val]; group
  let ζ : Link4D N → CenterGroup G_cov := fun e ↦ ⟨ζ_val e, hζ_cent e⟩
  let z_c : CenterGroup G_cov := ⟨u * v * u⁻¹ * v⁻¹, hπ_cent hz_ker⟩
  let S : ZMod (N μ₁) → ZMod (N μ₂) → Site4D N :=
    fun s₁ s₂ ↦ Function.update (Function.update x₀ μ₁ s₁) μ₂ s₂
  have hU₀_hol : ∀ s₁ s₂,
      plaquetteHolonomy4D U₀ (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩) =
        if s₁ = 0 ∧ s₂ = 0 then z_c.val else 1 := by
    intro s₁ s₂
    have hsp := sliceSite_props hμ x₀ s₁ s₂
    rw [twistedPlaneConfig4D_holonomy_eq u v hμ (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩)]
    simp only [true_and]
    dsimp only [S] at hsp ⊢
    simp only [hsp.1, hsp.2.1]
    split_ifs <;> rfl
  have hW_hol : ∀ s₁ s₂,
      plaquetteHolonomy4D W (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩) =
        ((ζ (S s₁ s₂, μ₁) * (ζ (shiftSite4D (S s₁ s₂) μ₂, μ₁))⁻¹) *
          (ζ (shiftSite4D (S s₁ s₂) μ₁, μ₂) * (ζ (S s₁ s₂, μ₂))⁻¹) *
          (if s₁ = 0 ∧ s₂ = 0 then z_c else 1) : CenterGroup G_cov).val := by
    intro s₁ s₂
    set y := S s₁ s₂
    have hc2 := Subgroup.mem_center_iff.mp (hζ_cent (shiftSite4D y μ₁, μ₂))
    have hc3 := Subgroup.mem_center_iff.mp
      ((Subgroup.center G_cov).inv_mem (hζ_cent (shiftSite4D y μ₂, μ₁)))
    have hc4 := Subgroup.mem_center_iff.mp
      ((Subgroup.center G_cov).inv_mem (hζ_cent (y, μ₂)))
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hW_eq (y, μ₁), hW_eq (shiftSite4D y μ₁, μ₂),
      hW_eq (shiftSite4D y μ₂, μ₁), hW_eq (y, μ₂)]
    have hinv3 : (ζ_val (shiftSite4D y μ₂, μ₁) * U₀ (shiftSite4D y μ₂, μ₁))⁻¹ =
        (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹ := by
      rw [_root_.mul_inv_rev]
      exact hc3 (U₀ (shiftSite4D y μ₂, μ₁))⁻¹
    have hinv4 : (ζ_val (y, μ₂) * U₀ (y, μ₂))⁻¹ =
        (ζ_val (y, μ₂))⁻¹ * (U₀ (y, μ₂))⁻¹ := by
      rw [_root_.mul_inv_rev]
      exact hc4 (U₀ (y, μ₂))⁻¹
    rw [hinv3, hinv4]
    have pull2 : (ζ_val (y, μ₁) * U₀ (y, μ₁)) *
        (ζ_val (shiftSite4D y μ₁, μ₂) * U₀ (shiftSite4D y μ₁, μ₂)) =
        (ζ_val (y, μ₁) * ζ_val (shiftSite4D y μ₁, μ₂)) *
          (U₀ (y, μ₁) * U₀ (shiftSite4D y μ₁, μ₂)) := by
      calc (ζ_val (y, μ₁) * U₀ (y, μ₁)) *
            (ζ_val (shiftSite4D y μ₁, μ₂) * U₀ (shiftSite4D y μ₁, μ₂))
          = ζ_val (y, μ₁) * (U₀ (y, μ₁) * ζ_val (shiftSite4D y μ₁, μ₂)) *
              U₀ (shiftSite4D y μ₁, μ₂) := by group
        _ = ζ_val (y, μ₁) * (ζ_val (shiftSite4D y μ₁, μ₂) * U₀ (y, μ₁)) *
              U₀ (shiftSite4D y μ₁, μ₂) := by rw [← hc2 (U₀ (y, μ₁))]
        _ = (ζ_val (y, μ₁) * ζ_val (shiftSite4D y μ₁, μ₂)) *
              (U₀ (y, μ₁) * U₀ (shiftSite4D y μ₁, μ₂)) := by group
    rw [pull2]
    set A_u := U₀ (y, μ₁) * U₀ (shiftSite4D y μ₁, μ₂)
    set Z_12 := ζ_val (y, μ₁) * ζ_val (shiftSite4D y μ₁, μ₂)
    have pull3 : (Z_12 * A_u) *
        ((ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹) =
        (Z_12 * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) *
          (A_u * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹) := by
      calc (Z_12 * A_u) *
            ((ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹)
          = Z_12 * (A_u * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) *
              (U₀ (shiftSite4D y μ₂, μ₁))⁻¹ := by group
        _ = Z_12 * ((ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ * A_u) *
              (U₀ (shiftSite4D y μ₂, μ₁))⁻¹ := by rw [← hc3 A_u]
        _ = (Z_12 * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) *
              (A_u * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹) := by group
    rw [pull3]
    set B_u := A_u * (U₀ (shiftSite4D y μ₂, μ₁))⁻¹
    set Z_123 := Z_12 * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹
    have pull4 : (Z_123 * B_u) * ((ζ_val (y, μ₂))⁻¹ * (U₀ (y, μ₂))⁻¹) =
        (Z_123 * (ζ_val (y, μ₂))⁻¹) * (B_u * (U₀ (y, μ₂))⁻¹) := by
      calc (Z_123 * B_u) * ((ζ_val (y, μ₂))⁻¹ * (U₀ (y, μ₂))⁻¹)
          = Z_123 * (B_u * (ζ_val (y, μ₂))⁻¹) * (U₀ (y, μ₂))⁻¹ := by group
        _ = Z_123 * ((ζ_val (y, μ₂))⁻¹ * B_u) * (U₀ (y, μ₂))⁻¹ := by rw [← hc4 B_u]
        _ = (Z_123 * (ζ_val (y, μ₂))⁻¹) * (B_u * (U₀ (y, μ₂))⁻¹) := by group
    rw [pull4]
    have hBu_eq : B_u * (U₀ (y, μ₂))⁻¹ = plaquetteHolonomy4D U₀ (y, ⟨(μ₁, μ₂), hμ⟩) := rfl
    rw [hBu_eq, hU₀_hol s₁ s₂]
    have hZ_rearr : Z_123 * (ζ_val (y, μ₂))⁻¹ =
        (ζ_val (y, μ₁) * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) *
          (ζ_val (shiftSite4D y μ₁, μ₂) * (ζ_val (y, μ₂))⁻¹) := by
      dsimp [Z_123, Z_12]
      calc ζ_val (y, μ₁) * ζ_val (shiftSite4D y μ₁, μ₂) *
            (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ * (ζ_val (y, μ₂))⁻¹
          = ζ_val (y, μ₁) * (ζ_val (shiftSite4D y μ₁, μ₂) *
              (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) * (ζ_val (y, μ₂))⁻¹ := by group
        _ = ζ_val (y, μ₁) * ((ζ_val (shiftSite4D y μ₂, μ₁))⁻¹ *
              ζ_val (shiftSite4D y μ₁, μ₂)) * (ζ_val (y, μ₂))⁻¹ := by
            rw [← hc3 (ζ_val (shiftSite4D y μ₁, μ₂))]
        _ = (ζ_val (y, μ₁) * (ζ_val (shiftSite4D y μ₂, μ₁))⁻¹) *
              (ζ_val (shiftSite4D y μ₁, μ₂) * (ζ_val (y, μ₂))⁻¹) := by group
    rw [hZ_rearr]
    split_ifs <;> rfl
  let hol_c : ZMod (N μ₁) → ZMod (N μ₂) → CenterGroup G_cov := fun s₁ s₂ ↦
    (ζ (S s₁ s₂, μ₁) * (ζ (shiftSite4D (S s₁ s₂) μ₂, μ₁))⁻¹) *
      (ζ (shiftSite4D (S s₁ s₂) μ₁, μ₂) * (ζ (S s₁ s₂, μ₂))⁻¹) *
      (if s₁ = 0 ∧ s₂ = 0 then z_c else 1)
  have hprod_eq : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), hol_c s₁ s₂) = z_c := by
    let A : ZMod (N μ₁) → ZMod (N μ₂) → CenterGroup G_cov :=
      fun s₁ s₂ ↦ ζ (S s₁ s₂, μ₁) * (ζ (shiftSite4D (S s₁ s₂) μ₂, μ₁))⁻¹
    let B : ZMod (N μ₁) → ZMod (N μ₂) → CenterGroup G_cov :=
      fun s₁ s₂ ↦ ζ (shiftSite4D (S s₁ s₂) μ₁, μ₂) * (ζ (S s₁ s₂, μ₂))⁻¹
    let C : ZMod (N μ₁) → ZMod (N μ₂) → CenterGroup G_cov :=
      fun s₁ s₂ ↦ if s₁ = 0 ∧ s₂ = 0 then z_c else 1
    have hsplit : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), hol_c s₁ s₂) =
        (∏ s₁, ∏ s₂, A s₁ s₂) * (∏ s₁, ∏ s₂, B s₁ s₂) * (∏ s₁, ∏ s₂, C s₁ s₂) := by
      have h1 : ∀ s₁ : ZMod (N μ₁), (∏ s₂ : ZMod (N μ₂), hol_c s₁ s₂) =
          (∏ s₂, A s₁ s₂) * (∏ s₂, B s₁ s₂) * (∏ s₂, C s₁ s₂) := fun s₁ ↦ by
        change (∏ s₂, A s₁ s₂ * B s₁ s₂ * C s₁ s₂) = _
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hp1 : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), A s₁ s₂) = 1 := by
      dsimp only [A]
      refine Finset.prod_eq_one fun s₁ _ ↦ ?_
      have hsh : ∀ s₂, shiftSite4D (S s₁ s₂) μ₂ = S s₁ (s₂ + 1) :=
        fun s₂ ↦ (sliceSite_props hμ x₀ s₁ s₂).2.2.2
      simp_rw [hsh]
      exact prod_zmod_mul_shift_inv_eq_one (fun s₂ ↦ ζ (S s₁ s₂, μ₁))
    have hp2 : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), B s₁ s₂) = 1 := by
      dsimp only [B]
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun s₂ _ ↦ ?_
      have hsh : ∀ s₁, shiftSite4D (S s₁ s₂) μ₁ = S (s₁ + 1) s₂ :=
        fun s₁ ↦ (sliceSite_props hμ x₀ s₁ s₂).2.2.1
      simp_rw [hsh, mul_comm (ζ (S (_ + 1) s₂, μ₂)) _]
      have h1 := prod_zmod_mul_shift_inv_eq_one (fun s₁ ↦ (ζ (S s₁ s₂, μ₂))⁻¹)
      simpa [inv_inv] using h1
    have hp3 : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), C s₁ s₂) = z_c := by
      dsimp only [C]
      rw [Finset.prod_eq_single 0]
      · rw [Finset.prod_eq_single 0]
        · simp
        · intro s₂ _ hs₂; simp [hs₂]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro s₁ _ hs₁
        exact Finset.prod_eq_one fun s₂ _ ↦ by simp [hs₁]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsplit, hp1, hp2, hp3, one_mul, one_mul]
  have hzc_ne : z_c ≠ 1 := fun h ↦ hz_ne (congrArg CenterGroup.val h)
  have hex_pair : ∃ (s₁ : ZMod (N μ₁)) (s₂ : ZMod (N μ₂)), hol_c s₁ s₂ ≠ 1 := by
    by_contra hall
    push Not at hall
    have h1 : (∏ s₁ : ZMod (N μ₁), ∏ s₂ : ZMod (N μ₂), hol_c s₁ s₂) = 1 :=
      Finset.prod_eq_one fun s₁ _ ↦ Finset.prod_eq_one fun s₂ _ ↦ hall s₁ s₂
    exact hzc_ne (hprod_eq.symm.trans h1)
  rcases hex_pair with ⟨s₁, s₂, hne_c⟩
  refine ⟨s₁, s₂, ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    unfold plaquetteHolonomy4D
    dsimp only
    simp only [map_mul, map_inv, hlift]
    change plaquetteHolonomy4D (fun e ↦ π (U₀ e)) (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩) = 1
    have hp : plaquetteHolonomy4D (fun e ↦ π (U₀ e)) (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩) =
        π (plaquetteHolonomy4D U₀ (S s₁ s₂, ⟨(μ₁, μ₂), hμ⟩)) := by
      unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
    rw [hp, hU₀_hol s₁ s₂]
    split_ifs
    · exact hz_ker
    · exact map_one π
  · intro h1
    apply hne_c
    ext
    change (hol_c s₁ s₂).val = 1
    rw [← hW_hol s₁ s₂]
    exact h1

private instance instNeZeroBoxFullKHIC3 (L : ℕ) [NeZero L] :
    ∀ ρ : Fin 4, NeZero (boxFull4D L ρ) := fun ρ ↦ by
  fin_cases ρ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma card_transverse_sites_boxFull4D (L : ℕ) [NeZero L]
    {μ₁ μ₂ : Fin 4} (hμ : μ₁ < μ₂) :
    Fintype.card {x₀ : Site4D (boxFull4D L) // x₀ μ₁ = 0 ∧ x₀ μ₂ = 0} = 4 * L ^ 2 := by
  have hne : μ₁ ≠ μ₂ := ne_of_lt hμ
  have hdim : ∀ ρ : Fin 4, boxFull4D L ρ = 2 * L := fun ρ ↦ by fin_cases ρ <;> rfl
  let e : ({x₀ : Site4D (boxFull4D L) // x₀ μ₁ = 0 ∧ x₀ μ₂ = 0} ×
      ZMod (boxFull4D L μ₁) × ZMod (boxFull4D L μ₂)) ≃ Site4D (boxFull4D L) :=
    { toFun := fun ⟨x₀, s₁, s₂⟩ ↦ Function.update (Function.update x₀.1 μ₁ s₁) μ₂ s₂
      invFun := fun x ↦
        (⟨Function.update (Function.update x μ₁ 0) μ₂ 0,
          by rw [Function.update_of_ne hne, Function.update_self],
          by rw [Function.update_self]⟩,
         x μ₁, x μ₂)
      left_inv := fun ⟨⟨x₀, hx1, hx2⟩, s₁, s₂⟩ ↦ by
        refine Prod.ext (Subtype.ext (funext fun ρ ↦ ?_)) (Prod.ext ?_ ?_)
        · by_cases hρ2 : ρ = μ₂
          · subst hρ2; simp [hx2]
          · by_cases hρ1 : ρ = μ₁
            · subst hρ1; simp [hne, hx1]
            · simp [hρ1, hρ2]
        · dsimp only; rw [Function.update_of_ne hne, Function.update_self]
        · dsimp only; rw [Function.update_self]
      right_inv := fun x ↦ by
        funext ρ
        by_cases hρ2 : ρ = μ₂
        · subst hρ2; simp
        · by_cases hρ1 : ρ = μ₁
          · subst hρ1; simp [hne]
          · simp [hρ1, hρ2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
    Fintype.card_pi] at hcard
  have hprod4 : (∏ ρ : Fin 4, Fintype.card (ZMod (boxFull4D L ρ))) =
      (4 * L ^ 2) * (boxFull4D L μ₁ * boxFull4D L μ₂) := by
    simp_rw [ZMod.card, hdim]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hprod4] at hcard
  have hpos : 0 < boxFull4D L μ₁ * boxFull4D L μ₂ := by
    rw [hdim, hdim]
    exact Nat.mul_pos (Nat.mul_pos zero_lt_two (Nat.pos_of_ne_zero (NeZero.ne L)))
      (Nat.mul_pos zero_lt_two (Nat.pos_of_ne_zero (NeZero.ne L)))
  exact Nat.mul_right_cancel hpos hcard

open scoped Classical in
/-- **KHIC3a (`twistedPlaneConfig4D_holonomy_and_no_flat_lift`):**
    For any central homomorphism `π : G_cov →* G_quot` (`π.ker ≤ Subgroup.center G_cov`) and
    commutator `z := u * v * u⁻¹ * v⁻¹ ∈ π.ker \ {1}` (`μ₁ < μ₂`):
    (1) On every 4-torus `N`, `twistedPlaneConfig4D u v μ₁ μ₂` has holonomy `z` on the `(μ₁, μ₂)`
        plaquettes with `x μ₁ = 0 ∧ x μ₂ = 0` and `1` elsewhere, so its quotient `π ∘ U₀` is
        globally flat (`∀ p, plaquetteHolonomy4D V p = 1`);
    (2) No flat lift `W : Link4D N → G_cov` (`π ∘ W = V`) exists;
    (3) On `boxFull4D L`, **every** lift `W` (`π ∘ W = V`) carries `≥ 4 * L ^ 2` non-identity
        central plaquettes and satisfies
        `wilsonAction4D F.wilsonPlaq β W ≤ β * d_cov * |Plaquette4D| - 4 * β * δ_ker * L ^ 2`. -/
theorem twistedPlaneConfig4D_holonomy_and_no_flat_lift
    {G_cov G_quot : Type*} [Group G_cov] [TopologicalSpace G_cov]
    [Group G_quot]
    (π : G_cov →* G_quot) (hπ_cent : π.ker ≤ Subgroup.center G_cov)
    {u v : G_cov} (hz_ker : u * v * u⁻¹ * v⁻¹ ∈ π.ker)
    (hz_ne : u * v * u⁻¹ * v⁻¹ ≠ 1)
    {μ₁ μ₂ : Fin 4} (hμ : μ₁ < μ₂) :
    (∀ {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)],
      (∀ p : Plaquette4D N,
        plaquetteHolonomy4D (twistedPlaneConfig4D (N := N) u v μ₁ μ₂) p =
          if p.2.1 = (μ₁, μ₂) ∧ p.1 μ₁ = 0 ∧ p.1 μ₂ = 0 then
            u * v * u⁻¹ * v⁻¹
          else 1) ∧
      (∀ p : Plaquette4D N,
        plaquetteHolonomy4D
          (fun e : Link4D N ↦ π (twistedPlaneConfig4D (N := N) u v μ₁ μ₂ e)) p = 1) ∧
      ¬ ∃ W : Link4D N → G_cov,
          (∀ e : Link4D N, π (W e) = π (twistedPlaneConfig4D (N := N) u v μ₁ μ₂ e)) ∧
          ∀ p : Plaquette4D N, plaquetteHolonomy4D W p = 1) ∧
    (∀ (L : ℕ) [NeZero L] (W : Link4D (boxFull4D L) → G_cov),
      (∀ e : Link4D (boxFull4D L),
        π (W e) = π (twistedPlaneConfig4D (N := boxFull4D L) u v μ₁ μ₂ e)) →
      4 * L ^ 2 ≤
        (Finset.univ.filter fun p : Plaquette4D (boxFull4D L) ↦
          plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1).card ∧
      ∀ {d_cov : ℕ} (F : FaithfulGaugeCarrier G_cov d_cov) {β δ_ker : ℝ},
        0 ≤ β → 0 ≤ δ_ker →
        (∀ g ∈ π.ker, g ≠ 1 → δ_ker ≤ (d_cov : ℝ) - F.wilsonPlaq g) →
        wilsonAction4D F.wilsonPlaq β W ≤
          β * (d_cov : ℝ) * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
            4 * β * δ_ker * (L : ℝ) ^ 2) := by
  refine ⟨fun {N _} ↦ ⟨fun p ↦ twistedPlaneConfig4D_holonomy_eq u v hμ p, fun p ↦ ?_, ?_⟩,
    fun L _ W hlift ↦ ?_⟩
  · have hp : plaquetteHolonomy4D
        (fun e : Link4D N ↦ π (twistedPlaneConfig4D (N := N) u v μ₁ μ₂ e)) p =
        π (plaquetteHolonomy4D (twistedPlaneConfig4D (N := N) u v μ₁ μ₂) p) := by
      unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
    rw [hp, twistedPlaneConfig4D_holonomy_eq u v hμ p]
    split_ifs
    · exact hz_ker
    · exact map_one π
  · rintro ⟨W, hlift, hflat⟩
    obtain ⟨s₁, s₂, _, hne⟩ := lift_slice_exists_central_non_one π hπ_cent hz_ker hz_ne hμ
      W hlift (fun _ ↦ 0)
    exact hne (hflat _)
  · let Trans := {x₀ : Site4D (boxFull4D L) // x₀ μ₁ = 0 ∧ x₀ μ₂ = 0}
    have hex_slice : ∀ x₀ : Trans, ∃ s₁ s₂,
        plaquetteHolonomy4D W
          (Function.update (Function.update x₀.1 μ₁ s₁) μ₂ s₂, ⟨(μ₁, μ₂), hμ⟩) ∈ π.ker ∧
        plaquetteHolonomy4D W
          (Function.update (Function.update x₀.1 μ₁ s₁) μ₂ s₂, ⟨(μ₁, μ₂), hμ⟩) ≠ 1 :=
      fun x₀ ↦ lift_slice_exists_central_non_one π hπ_cent hz_ker hz_ne hμ W hlift x₀.1
    choose s₁_of s₂_of hbad_of using hex_slice
    let pick : Trans → Plaquette4D (boxFull4D L) := fun x₀ ↦
      (Function.update (Function.update x₀.1 μ₁ (s₁_of x₀)) μ₂ (s₂_of x₀), ⟨(μ₁, μ₂), hμ⟩)
    have hpick_inj : Function.Injective pick := by
      intro x₀ y₀ heq
      have hsite := (Prod.ext_iff.mp heq).1
      apply Subtype.ext
      funext ρ
      by_cases hρ1 : ρ = μ₁
      · subst hρ1; rw [x₀.2.1, y₀.2.1]
      · by_cases hρ2 : ρ = μ₂
        · subst hρ2; rw [x₀.2.2, y₀.2.2]
        · have hρ := congrFun hsite ρ
          simp only [pick, Function.update_of_ne hρ2, Function.update_of_ne hρ1] at hρ
          exact hρ
    let P_bad := Finset.univ.filter fun p : Plaquette4D (boxFull4D L) ↦
      plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1
    have himg_sub : Finset.univ.image pick ⊆ P_bad := by
      intro p hp
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_of x₀⟩
    have hcard_ge : 4 * L ^ 2 ≤ P_bad.card := by
      calc 4 * L ^ 2
          = Fintype.card Trans := (card_transverse_sites_boxFull4D L hμ).symm
        _ = (Finset.univ : Finset Trans).card := (Finset.card_univ).symm
        _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
        _ ≤ P_bad.card := Finset.card_le_card himg_sub
    refine ⟨hcard_ge, fun {d_cov} F {β δ_ker} hβ hδ hker_gap ↦ ?_⟩
    have hplaq_upper : ∀ p : Plaquette4D (boxFull4D L),
        F.wilsonPlaq (plaquetteHolonomy4D W p) ≤
          (d_cov : ℝ) -
            (if plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1 then
              δ_ker else 0) := by
      intro p
      split_ifs with hb
      · linarith [hker_gap _ hb.1 hb.2]
      · rw [sub_zero]
        exact (le_abs_self _).trans (abs_charPlaq_le_dim G_cov F.rep (plaquetteHolonomy4D W p))
    have hsum_le : (∑ p : Plaquette4D (boxFull4D L), F.wilsonPlaq (plaquetteHolonomy4D W p)) ≤
        (d_cov : ℝ) * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
          δ_ker * (4 * (L : ℝ) ^ 2) := by
      calc (∑ p : Plaquette4D (boxFull4D L), F.wilsonPlaq (plaquetteHolonomy4D W p))
          ≤ ∑ p : Plaquette4D (boxFull4D L),
              ((d_cov : ℝ) -
                (if plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1 then
                  δ_ker else 0)) := Finset.sum_le_sum fun p _ ↦ hplaq_upper p
        _ = (∑ _p : Plaquette4D (boxFull4D L), (d_cov : ℝ)) -
              ∑ p : Plaquette4D (boxFull4D L),
                (if plaquetteHolonomy4D W p ∈ π.ker ∧ plaquetteHolonomy4D W p ≠ 1 then
                  δ_ker else 0) := Finset.sum_sub_distrib _ _
        _ = (d_cov : ℝ) * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
              δ_ker * (P_bad.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            dsimp [P_bad]; ring
        _ ≤ (d_cov : ℝ) * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
              δ_ker * (4 * (L : ℝ) ^ 2) := by
            have hc_r : 4 * (L : ℝ) ^ 2 ≤ (P_bad.card : ℝ) := by exact_mod_cast hcard_ge
            nlinarith
    unfold wilsonAction4D
    have hmul := mul_le_mul_of_nonneg_left hsum_le hβ
    linarith

/-- **KHIC3b (`so3_and_chiralSpin4k_falsifiers_vs_simplyConnected_faithful`):**
    Two-sided structural separation of `[SimplyConnectedSpace G]` + injective
    `F : FaithfulGaugeCarrier G d` from both non-abelian falsifiers:
    (1) **Periodic `SO(3)` (`SONGroup 3`):** `¬ SimplyConnectedSpace (SONGroup 3)` while
        `so3Relabelled.quotientDatum.pi1Order = 1` with identical `swapDefect4D`; and at `(0, 1)`,
        `V_so3 := su2ToSO3 ∘ twistedPlaneConfig4D su2DiagI su2Swap 0 1` is globally flat with
        zero action deficit `wilsonAction4D F_so3.wilsonPlaq β V_so3 = 3 * β * |Plaquette4D|`,
        whereas **every** `SU2Group` lift `W` suffers a `-16 * β * L ^ 2` vortex sheet penalty;
    (2) **Non-injective chiral `Spin(4k)` (`k ≥ 2`):** on `G_sc := UnivCover L_spin`,
        `SimplyConnectedSpace G_sc` holds, `L_sc.carrier.rep.ρ` is NOT injective, and
        `swapDefect4D G_sc L_sc.carrier.wilsonPlaq` equals
        `swapDefect4D (SemiSpin4kGroup k) (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq`
        identically across all `(β, M)`, where `¬ SimplyConnectedSpace (SemiSpin4kGroup k)`. -/
theorem so3_and_chiralSpin4k_falsifiers_vs_simplyConnected_faithful :
    ((¬ SimplyConnectedSpace (SONGroup 3) ∧
      so3Relabelled.quotientDatum.pi1Order = 1 ∧
      ∀ (β : ℝ) (M : ℕ),
        swapDefect4D (SONGroup 3) so3Relabelled.carrier.wilsonPlaq β M =
          swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M) ∧
     ∀ (L : ℕ) [NeZero L] {β : ℝ}, 0 ≤ β →
      let V_so3 : Link4D (boxFull4D L) → SONGroup 3 :=
        fun e ↦ su2ToSO3
          (twistedPlaneConfig4D (N := boxFull4D L)
            Aperanton.LatticeGaugeModel4D.su2DiagI su2Swap 0 1 e)
      (∀ p : Plaquette4D (boxFull4D L), plaquetteHolonomy4D V_so3 p = 1) ∧
      wilsonAction4D (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β V_so3 =
        3 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) ∧
      ¬ (∃ W : Link4D (boxFull4D L) → SU2Group,
          (∀ e, su2ToSO3 (W e) = V_so3 e) ∧
          ∀ p, plaquetteHolonomy4D W p = 1) ∧
      ∀ W : Link4D (boxFull4D L) → SU2Group,
        (∀ e, su2ToSO3 (W e) = V_so3 e) →
        wilsonAction4D (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β W ≤
          2 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) -
            16 * β * (L : ℝ) ^ 2) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k),
      let L_spin := spin4kIsCompactConnectedSimpleLieGroup k hk
      let G_sc := UnivCover L_spin
      let L_sc := univCoverIsCompactConnectedSimpleLieGroup L_spin
      SimplyConnectedSpace G_sc ∧
      ¬ Function.Injective L_sc.carrier.rep.ρ ∧
      ¬ SimplyConnectedSpace (SemiSpin4kGroup k) ∧
      ∀ (β : ℝ) (M : ℕ),
        swapDefect4D G_sc L_sc.carrier.wilsonPlaq β M =
          swapDefect4D (SemiSpin4kGroup k)
            (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq β M) := by
  refine ⟨⟨⟨so3_not_simplyConnectedSpace_and_guard_refusal.1,
    so3_not_simplyConnectedSpace_and_guard_refusal.2,
    so3Relabelled_swapDefect4D⟩, ?_⟩, ?_⟩
  · intro L _ β hβ V_so3
    obtain ⟨hz_cent, hz_ne, hcomm_eq⟩ := su2_heisenberg_twist_eater_and_langlands_adjoint_duality.1
    have hz_ker : Aperanton.LatticeGaugeModel4D.su2DiagI * su2Swap *
        Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ * su2Swap⁻¹ ∈ su2ToSO3.ker := by
      rw [hcomm_eq, su2ToSO3_ker_eq_center]; exact hz_cent
    have hz_ne' : Aperanton.LatticeGaugeModel4D.su2DiagI * su2Swap *
        Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ * su2Swap⁻¹ ≠ 1 := by
      rwa [hcomm_eq]
    have h01 : (0 : Fin 4) < 1 := by decide
    have htw := twistedPlaneConfig4D_holonomy_and_no_flat_lift
      su2ToSO3 su2ToSO3_ker_eq_center.le hz_ker hz_ne' h01
    have hflat_so3 : ∀ p : Plaquette4D (boxFull4D L), plaquetteHolonomy4D V_so3 p = 1 :=
      htw.1.2.1
    have hact_so3 : wilsonAction4D (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β V_so3 =
        3 * β * (Fintype.card (Plaquette4D (boxFull4D L)) : ℝ) := by
      unfold wilsonAction4D
      have h1 : ∀ p : Plaquette4D (boxFull4D L),
          (sonFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq (plaquetteHolonomy4D V_so3 p) = 3 := by
        intro p
        rw [hflat_so3 p]
        change (((sonFaithfulGaugeCarrier 3 (by decide)).rep.ρ 1).trace).re = 3
        rw [(sonFaithfulGaugeCarrier 3 (by decide)).rep.ρ_one]
        simp [Matrix.trace]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hker_gap : ∀ g ∈ su2ToSO3.ker, g ≠ 1 →
        (4 : ℝ) ≤ (2 : ℝ) - (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq g := by
      intro g hg hne
      rw [su2ToSO3_ker_eq_center, su2_mem_center_iff] at hg
      rcases hg with rfl | rfl
      · exact (hne rfl).elim
      · have hval : (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq su2NegOne = -2 := by
          change (((su2NegOne.1.1 : Matrix (Fin 2) (Fin 2) ℂ)).trace).re = -2
          rw [su2NegOne_val]
          simp [Matrix.trace]
        linarith
    refine ⟨hflat_so3, hact_so3, htw.1.2.2, fun W hW ↦ ?_⟩
    have hbd := (htw.2 L W hW).2 (sunFaithfulGaugeCarrier 2 (by decide)) hβ (by norm_num) hker_gap
    push_cast at hbd
    exact hbd.trans_eq (by ring)
  · intro k hk L_spin G_sc L_sc
    have hsc : SimplyConnectedSpace G_sc := inferInstance
    obtain ⟨hker_cent, hker_card⟩ := semiSpin4kCover_ker_spec k hk
    have hcard_ge2 : 2 ≤ Nat.card (semiSpin4kCover k).ker := by omega
    have hex_ker : ∃ z₀ : Spin4kGroup k, z₀ ≠ 1 ∧ semiSpin4kCover k z₀ = 1 := by
      by_contra hall
      push Not at hall
      have hall1 : ∀ x : (semiSpin4kCover k).ker, x = 1 := fun ⟨g, hg⟩ ↦
        Subtype.ext (by by_contra hne; exact hall g hne hg)
      have hsub : Subsingleton (semiSpin4kCover k).ker :=
        ⟨fun x y ↦ (hall1 x).trans (hall1 y).symm⟩
      have hc1 : Nat.card (semiSpin4kCover k).ker = 1 :=
        @Nat.card_unique (semiSpin4kCover k).ker ⟨1⟩ hsub
      omega
    obtain ⟨z₀, hz₀_ne, hz₀_ker⟩ := hex_ker
    have hnot_sc_semi : ¬ SimplyConnectedSpace (SemiSpin4kGroup k) :=
      not_simplyConnectedSpace_of_nontrivial_centralCover L_spin
        (semiSpin4kCover k) (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k)
        hker_cent ⟨z₀, hz₀_ne, hz₀_ker⟩
    have hρ_pull : ∀ x : G_sc,
        L_sc.carrier.rep.ρ x = L_spin.carrier.rep.ρ (univProjOntoGroup L_spin x) := by
      intro x
      have hc := DFunLike.congr_fun (carrierOnto_comp_univProjOntoGroup L_spin) x
      exact (congrArg (fun u : Aperanton.SimpleLieMatrixReduction4D.carrierRange L_spin ↦
        u.1.1) hc).symm
    have hnot_inj : ¬ Function.Injective L_sc.carrier.rep.ρ := by
      intro hinj
      obtain ⟨x₀, hx₀⟩ := surjective_univProjOntoGroup L_spin z₀
      have hx₀_ne : x₀ ≠ 1 := fun h ↦ by
        rw [h, map_one] at hx₀
        exact hz₀_ne hx₀.symm
      have hz₀_plus : z₀ ∈ repKer (spin4kHalfSpinPlusCarrier k hk).rep := by
        have hker_eq : (semiSpin4kCover k).ker = spin4kPlusKer k :=
          QuotientGroup.ker_mk' (spin4kPlusKer k)
        have hd : spin4kPlusKer k = repKer (spin4kHalfSpinPlusCarrier k hk).rep := by
          unfold spin4kPlusKer; simp only [hk, ↓reduceDIte]
        rw [← hd, ← hker_eq]
        exact hz₀_ker
      have hρ_z₀ : L_spin.carrier.rep.ρ z₀ = 1 :=
        congrArg Subtype.val (MonoidHom.mem_ker.mp hz₀_plus)
      have hρ_x₀ : L_sc.carrier.rep.ρ x₀ = L_sc.carrier.rep.ρ 1 := by
        rw [hρ_pull x₀, hx₀, hρ_z₀, L_sc.carrier.rep.ρ_one]; rfl
      exact hx₀_ne (hinj hρ_x₀)
    let π_comp : G_sc →* SemiSpin4kGroup k :=
      (semiSpin4kCover k).comp (univProjOntoGroup L_spin)
    have hπ_cont : Continuous π_comp :=
      (continuous_semiSpin4kCover k).comp (continuous_univProjOntoGroup L_spin)
    have hπ_surj : Function.Surjective π_comp :=
      (surjective_semiSpin4kCover k).comp (surjective_univProjOntoGroup L_spin)
    have hplaq_comp : ((semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq ∘ π_comp) =
        L_sc.carrier.wilsonPlaq := by
      funext x
      have hsemi : (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq
          (semiSpin4kCover k (univProjOntoGroup L_spin x)) =
          L_spin.carrier.wilsonPlaq (univProjOntoGroup L_spin x) := rfl
      change (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq
          (semiSpin4kCover k (univProjOntoGroup L_spin x)) =
        ((L_sc.carrier.rep.ρ x).trace).re
      rw [hsemi, hρ_pull x]
      rfl
    refine ⟨hsc, hnot_inj, hnot_sc_semi, fun β M ↦ ?_⟩
    unfold swapDefect4D
    split_ifs with hM
    · have : NeZero M := ⟨hM.ne'⟩
      have : ∀ ρ : Fin 4, NeZero (boxHalf4D M ρ) := fun ρ ↦
        Fin.cases ⟨hM.ne'⟩
          (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero hM.ne'⟩) ρ
      have : ∀ ρ : Fin 4, NeZero (boxFull4D M ρ) := fun ρ ↦ by
        fin_cases ρ <;> exact ⟨Nat.mul_ne_zero two_ne_zero hM.ne'⟩
      have hph := (cover_pullback_wilsonAction4D_and_ymExpect4D_local π_comp hπ_cont hπ_surj
        (boxHalf4D M) (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq
        (continuous_charPlaq _ (semiSpin4kFaithfulGaugeCarrier k hk).rep) (max β 0)).2.2.2.1
      have hpf := (cover_pullback_wilsonAction4D_and_ymExpect4D_local π_comp hπ_cont hπ_surj
        (boxFull4D M) (semiSpin4kFaithfulGaugeCarrier k hk).wilsonPlaq
        (continuous_charPlaq _ (semiSpin4kFaithfulGaugeCarrier k hk).rep) (max β 0)).2.2.2.1
      rw [hplaq_comp] at hph hpf
      rw [hph, hpf]
    · rfl

end
end KHIC3Scope

section KHIC4Scope

open MeasureTheory Finset Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.UnboundedCold

noncomputable section

/-! ## Section 4 (`KHIC4`): Reflection-Positive Class Functions & All-Torus Knabe-to-Form-B Weld -/

private lemma unitary_entry_abs_le_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (i j : Fin d) :
    |(U i j).re| ≤ 1 ∧ |(U i j).im| ≤ 1 := by
  have hii := congrArg Complex.re (congrFun (congrFun hU i) i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.one_re] at hii
  have hterm : ∀ k : Fin d,
      (U i k * star (U i k)).re = (U i k).re * (U i k).re + (U i k).im * (U i k).im :=
    fun k ↦ by simp [Complex.mul_re]
  simp_rw [hterm] at hii
  have hle : (U i j).re * (U i j).re + (U i j).im * (U i j).im ≤ 1 := by
    have h1 := Finset.single_le_sum
      (f := fun k : Fin d ↦ (U i k).re * (U i k).re + (U i k).im * (U i k).im)
      (fun k _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (Finset.mem_univ j)
    linarith
  have hre_sq : (U i j).re ^ 2 ≤ 1 := by
    nlinarith [mul_self_nonneg (U i j).im]
  have him_sq : (U i j).im ^ 2 ≤ 1 := by
    nlinarith [mul_self_nonneg (U i j).re]
  exact ⟨abs_le_one_iff_mul_self_le_one.mpr (by nlinarith),
    abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)⟩

private lemma rp_scalar_feature_nonneg
    {G Ω : Type*} [MeasurableSpace G] [MeasurableSpace Ω]
    (μ : Measure G) [IsFiniteMeasure μ] (ν : Measure Ω) [IsFiniteMeasure ν]
    {ϕ : G → ℝ} (hϕ_meas : Measurable ϕ) (hϕ_bd : ∀ u : G, |ϕ u| ≤ 1)
    {Ψ : G → Ω → ℝ} (hΨ_meas : Measurable (Function.uncurry Ψ))
    {B : ℝ} (hB0 : 0 ≤ B) (hΨ_bd : ∀ (u : G) (ω : Ω), |Ψ u ω| ≤ B) :
    0 ≤ ∫ u : G,
      (∫ v : G, (ϕ u * ϕ v) * (∫ ω : Ω, Ψ u ω * Ψ v ω ∂ν) ∂μ) ∂μ := by
  have hΨ_ω_int : ∀ u v : G, Integrable (fun ω : Ω ↦ Ψ u ω * Ψ v ω) ν := fun u v ↦ by
    have hm : Measurable (fun ω : Ω ↦ Ψ u ω * Ψ v ω) :=
      (hΨ_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hΨ_meas.comp (measurable_const.prodMk measurable_id))
    refine Integrable.of_bound hm.aestronglyMeasurable (B * B)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hΨ_bd u ω) (hΨ_bd v ω) (abs_nonneg _) hB0
  let F3 : (G × G) × Ω → ℝ := fun p ↦ (ϕ p.1.1 * Ψ p.1.1 p.2) * (ϕ p.1.2 * Ψ p.1.2 p.2)
  have hF3_meas : Measurable F3 := by
    have hm1 : Measurable (fun p : (G × G) × Ω ↦ ϕ p.1.1 * Ψ p.1.1 p.2) :=
      (hϕ_meas.comp measurable_fst.fst).mul
        (hΨ_meas.comp (measurable_fst.fst.prodMk measurable_snd))
    have hm2 : Measurable (fun p : (G × G) × Ω ↦ ϕ p.1.2 * Ψ p.1.2 p.2) :=
      (hϕ_meas.comp measurable_fst.snd).mul
        (hΨ_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    exact hm1.mul hm2
  have hF3_int : Integrable F3 ((μ.prod μ).prod ν) := by
    refine Integrable.of_bound hF3_meas.aestronglyMeasurable (B * B)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    change |(ϕ p.1.1 * Ψ p.1.1 p.2) * (ϕ p.1.2 * Ψ p.1.2 p.2)| ≤ B * B
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |ϕ p.1.1| * |Ψ p.1.1 p.2| ≤ 1 * B :=
      mul_le_mul (hϕ_bd p.1.1) (hΨ_bd p.1.1 p.2) (abs_nonneg _) zero_le_one
    have h2 : |ϕ p.1.2| * |Ψ p.1.2 p.2| ≤ 1 * B :=
      mul_le_mul (hϕ_bd p.1.2) (hΨ_bd p.1.2 p.2) (abs_nonneg _) zero_le_one
    exact (mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith)).trans_eq (by ring)
  have hpt_inner : ∀ u v : G,
      (ϕ u * ϕ v) * (∫ ω : Ω, Ψ u ω * Ψ v ω ∂ν) =
        ∫ ω : Ω, F3 ((u, v), ω) ∂ν := by
    intro u v
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [F3]; ring
  simp_rw [hpt_inner]
  have hG2_int : Integrable (fun q : G × G ↦ ∫ ω : Ω, F3 (q, ω) ∂ν) (μ.prod μ) :=
    hF3_int.integral_prod_left
  rw [← MeasureTheory.integral_prod _ hG2_int,
    ← MeasureTheory.integral_prod _ hF3_int,
    MeasureTheory.integral_prod_symm _ hF3_int]
  refine MeasureTheory.integral_nonneg fun ω ↦ ?_
  have hprod_eq : (∫ q : G × G, F3 (q, ω) ∂(μ.prod μ)) =
      (∫ u : G, ϕ u * Ψ u ω ∂μ) * (∫ v : G, ϕ v * Ψ v ω ∂μ) :=
    MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u ↦ ϕ u * Ψ u ω) (fun v ↦ ϕ v * Ψ v ω)
  rw [hprod_eq]
  exact mul_self_nonneg _

/-- **KHIC4a (`rp_kernel_unitaryChar_nonneg` — Reading Log `§50.3 (c)`):**
    For any reflection-positive kernel `Z(u, v) = ∫ ω, Ψ u ω * Ψ v ω ∂ν` driven by a bounded
    jointly measurable half-space amplitude `Ψ : G → Ω → ℝ` over finite measures `(μ, ν)` and any
    continuous unitary representation `R : ContUnitaryRep G d`, the character-projected coefficient
    `∫ u, ∫ v, Re tr(R(u) R(v⁻¹)) * Z(u, v) ∂μ ∂μ` is non-negative (`≥ 0`). -/
theorem rp_kernel_unitaryChar_nonneg
    {G Ω : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableSpace Ω]
    (μ : Measure G) [IsFiniteMeasure μ] (ν : Measure Ω) [IsFiniteMeasure ν]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Ψ : G → Ω → ℝ} (hΨ_meas : Measurable (Function.uncurry Ψ))
    {B : ℝ} (hΨ_bd : ∀ (u : G) (ω : Ω), |Ψ u ω| ≤ B) :
    0 ≤ ∫ u : G,
      (∫ v : G, ((R.ρ u * R.ρ v⁻¹).trace).re * (∫ ω : Ω, Ψ u ω * Ψ v ω ∂ν) ∂μ) ∂μ := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hΨ_bd 1 ω₀)
    have hinv_conj : ∀ v : G, R.ρ v⁻¹ = (R.ρ v)ᴴ := fun v ↦ by
      have h1 : R.ρ v⁻¹ * R.ρ v = 1 := by rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
      have h2 : R.ρ v * (R.ρ v)ᴴ = 1 := R.ρ_unitary v
      calc R.ρ v⁻¹ = R.ρ v⁻¹ * (R.ρ v * (R.ρ v)ᴴ) := by rw [h2, Matrix.mul_one]
        _ = (R.ρ v⁻¹ * R.ρ v) * (R.ρ v)ᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = (R.ρ v)ᴴ := by rw [h1, Matrix.one_mul]
    have htr_exp : ∀ u v : G,
        ((R.ρ u * R.ρ v⁻¹).trace).re =
          ∑ p : Fin d × Fin d,
            ((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re +
              (R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) := by
      intro u v
      rw [hinv_conj v, Fintype.sum_prod_type, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
    let Z : G → G → ℝ := fun u v ↦ ∫ ω : Ω, Ψ u ω * Ψ v ω ∂ν
    have hZ_meas : Measurable (Function.uncurry Z) := by
      let f_prod : (G × G) × Ω → ℝ := fun p ↦ Ψ p.1.1 p.2 * Ψ p.1.2 p.2
      have hf_m : Measurable f_prod :=
        (hΨ_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (hΨ_meas.comp (measurable_fst.snd.prodMk measurable_snd))
      exact hf_m.stronglyMeasurable.integral_prod_right'.measurable
    have hZ_bd : ∀ u v : G, |Z u v| ≤ B * B * ν.real Set.univ := fun u v ↦ by
      have hm : Measurable (fun ω : Ω ↦ Ψ u ω * Ψ v ω) :=
        (hΨ_meas.comp (measurable_const.prodMk measurable_id)).mul
          (hΨ_meas.comp (measurable_const.prodMk measurable_id))
      have hint : Integrable (fun ω : Ω ↦ Ψ u ω * Ψ v ω) ν :=
        Integrable.of_bound hm.aestronglyMeasurable (B * B)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hΨ_bd u ω) (hΨ_bd v ω) (abs_nonneg _) hB_nn)
      calc |Z u v|
          ≤ ∫ ω : Ω, |Ψ u ω * Ψ v ω| ∂ν := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ _ω : Ω, (B * B) ∂ν :=
            MeasureTheory.integral_mono hint.abs (integrable_const (B * B)) fun ω ↦ by
              rw [abs_mul]; exact mul_le_mul (hΨ_bd u ω) (hΨ_bd v ω) (abs_nonneg _) hB_nn
        _ = B * B * ν.real Set.univ := by simp [mul_comm]
    set KZ := B * B * ν.real Set.univ
    have hKZ_nn : 0 ≤ KZ := by unfold KZ Measure.real; positivity
    let term : Fin d × Fin d → G → G → ℝ := fun p u v ↦
      ((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v +
        ((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v
    have hre_m : ∀ p : Fin d × Fin d, Measurable (fun u : G ↦ (R.ρ u p.1 p.2).re) :=
      fun p ↦ (Complex.continuous_re.comp (R.ρ_cont p.1 p.2)).measurable
    have him_m : ∀ p : Fin d × Fin d, Measurable (fun u : G ↦ (R.ρ u p.1 p.2).im) :=
      fun p ↦ (Complex.continuous_im.comp (R.ρ_cont p.1 p.2)).measurable
    have hterm_v_int : ∀ (p : Fin d × Fin d) (u : G),
        Integrable (fun v : G ↦ term p u v) μ := fun p u ↦ by
      have hm1 : Measurable (fun v : G ↦ ((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v) :=
        (measurable_const.mul (hre_m p)).mul
          (hZ_meas.comp (measurable_const.prodMk measurable_id))
      have hm2 : Measurable (fun v : G ↦ ((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v) :=
        (measurable_const.mul (him_m p)).mul
          (hZ_meas.comp (measurable_const.prodMk measurable_id))
      refine Integrable.of_bound (hm1.add hm2).aestronglyMeasurable (2 * KZ)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs]
      change |((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v +
        ((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v| ≤ 2 * KZ
      have hu_le := unitary_entry_abs_le_one (R.ρ_unitary u) p.1 p.2
      have hv_le := unitary_entry_abs_le_one (R.ρ_unitary v) p.1 p.2
      have hb1 : |((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v| ≤ KZ := by
        rw [abs_mul, abs_mul]
        have h1 : |(R.ρ u p.1 p.2).re| * |(R.ρ v p.1 p.2).re| ≤ 1 * 1 :=
          mul_le_mul hu_le.1 hv_le.1 (abs_nonneg _) zero_le_one
        exact (mul_le_mul h1 (hZ_bd u v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hb2 : |((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v| ≤ KZ := by
        rw [abs_mul, abs_mul]
        have h1 : |(R.ρ u p.1 p.2).im| * |(R.ρ v p.1 p.2).im| ≤ 1 * 1 :=
          mul_le_mul hu_le.2 hv_le.2 (abs_nonneg _) zero_le_one
        exact (mul_le_mul h1 (hZ_bd u v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
    have hterm_u_int : ∀ p : Fin d × Fin d,
        Integrable (fun u : G ↦ ∫ v : G, term p u v ∂μ) μ := fun p ↦ by
      have hm_uv : Measurable (Function.uncurry (term p)) := by
        have hm1 : Measurable (fun q : G × G ↦
            ((R.ρ q.1 p.1 p.2).re * (R.ρ q.2 p.1 p.2).re) * Z q.1 q.2) :=
          (((hre_m p).comp measurable_fst).mul ((hre_m p).comp measurable_snd)).mul hZ_meas
        have hm2 : Measurable (fun q : G × G ↦
            ((R.ρ q.1 p.1 p.2).im * (R.ρ q.2 p.1 p.2).im) * Z q.1 q.2) :=
          (((him_m p).comp measurable_fst).mul ((him_m p).comp measurable_snd)).mul hZ_meas
        exact hm1.add hm2
      have h_int_uv : Integrable (Function.uncurry (term p)) (μ.prod μ) := by
        refine Integrable.of_bound hm_uv.aestronglyMeasurable (2 * KZ)
          (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs]
        change |((R.ρ q.1 p.1 p.2).re * (R.ρ q.2 p.1 p.2).re) * Z q.1 q.2 +
          ((R.ρ q.1 p.1 p.2).im * (R.ρ q.2 p.1 p.2).im) * Z q.1 q.2| ≤ 2 * KZ
        have hu_le := unitary_entry_abs_le_one (R.ρ_unitary q.1) p.1 p.2
        have hv_le := unitary_entry_abs_le_one (R.ρ_unitary q.2) p.1 p.2
        have hb1 : |((R.ρ q.1 p.1 p.2).re * (R.ρ q.2 p.1 p.2).re) * Z q.1 q.2| ≤ KZ := by
          rw [abs_mul, abs_mul]
          have h1 : |(R.ρ q.1 p.1 p.2).re| * |(R.ρ q.2 p.1 p.2).re| ≤ 1 * 1 :=
            mul_le_mul hu_le.1 hv_le.1 (abs_nonneg _) zero_le_one
          exact (mul_le_mul h1 (hZ_bd q.1 q.2) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have hb2 : |((R.ρ q.1 p.1 p.2).im * (R.ρ q.2 p.1 p.2).im) * Z q.1 q.2| ≤ KZ := by
          rw [abs_mul, abs_mul]
          have h1 : |(R.ρ q.1 p.1 p.2).im| * |(R.ρ q.2 p.1 p.2).im| ≤ 1 * 1 :=
            mul_le_mul hu_le.2 hv_le.2 (abs_nonneg _) zero_le_one
          exact (mul_le_mul h1 (hZ_bd q.1 q.2) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        exact (abs_add_le _ _).trans (by linarith)
      exact h_int_uv.integral_prod_left
    have hrewrite : (∫ u : G,
        (∫ v : G, ((R.ρ u * R.ρ v⁻¹).trace).re * Z u v ∂μ) ∂μ) =
        ∑ p : Fin d × Fin d, ∫ u : G, (∫ v : G, term p u v ∂μ) ∂μ := by
      have hinner : ∀ u : G,
          (∫ v : G, ((R.ρ u * R.ρ v⁻¹).trace).re * Z u v ∂μ) =
            ∑ p : Fin d × Fin d, ∫ v : G, term p u v ∂μ := by
        intro u
        have hpt : (fun v : G ↦ ((R.ρ u * R.ρ v⁻¹).trace).re * Z u v) =
            fun v : G ↦ ∑ p : Fin d × Fin d, term p u v := by
          funext v
          rw [htr_exp u v, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by dsimp [term]; ring
        rw [hpt, integral_finsetSum Finset.univ fun p _ ↦ hterm_v_int p u]
      simp_rw [hinner]
      exact integral_finsetSum Finset.univ fun p _ ↦ hterm_u_int p
    change 0 ≤ ∫ u : G, (∫ v : G, ((R.ρ u * R.ρ v⁻¹).trace).re * Z u v ∂μ) ∂μ
    rw [hrewrite]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hsplit_p : (∫ u : G, (∫ v : G, term p u v ∂μ) ∂μ) =
        (∫ u : G, (∫ v : G, ((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v ∂μ) ∂μ) +
          (∫ u : G, (∫ v : G, ((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v ∂μ) ∂μ) := by
      let t_re : G → G → ℝ := fun u v ↦ ((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v
      let t_im : G → G → ℝ := fun u v ↦ ((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v
      have hre_uv : Integrable (Function.uncurry t_re) (μ.prod μ) := by
        have hm : Measurable (Function.uncurry t_re) :=
          (((hre_m p).comp measurable_fst).mul ((hre_m p).comp measurable_snd)).mul hZ_meas
        refine Integrable.of_bound hm.aestronglyMeasurable KZ
          (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs]
        change |((R.ρ q.1 p.1 p.2).re * (R.ρ q.2 p.1 p.2).re) * Z q.1 q.2| ≤ KZ
        rw [abs_mul, abs_mul]
        have hu_le := unitary_entry_abs_le_one (R.ρ_unitary q.1) p.1 p.2
        have hv_le := unitary_entry_abs_le_one (R.ρ_unitary q.2) p.1 p.2
        have h1 : |(R.ρ q.1 p.1 p.2).re| * |(R.ρ q.2 p.1 p.2).re| ≤ 1 * 1 :=
          mul_le_mul hu_le.1 hv_le.1 (abs_nonneg _) zero_le_one
        exact (mul_le_mul h1 (hZ_bd q.1 q.2) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have him_uv : Integrable (Function.uncurry t_im) (μ.prod μ) := by
        have hm : Measurable (Function.uncurry t_im) :=
          (((him_m p).comp measurable_fst).mul ((him_m p).comp measurable_snd)).mul hZ_meas
        refine Integrable.of_bound hm.aestronglyMeasurable KZ
          (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs]
        change |((R.ρ q.1 p.1 p.2).im * (R.ρ q.2 p.1 p.2).im) * Z q.1 q.2| ≤ KZ
        rw [abs_mul, abs_mul]
        have hu_le := unitary_entry_abs_le_one (R.ρ_unitary q.1) p.1 p.2
        have hv_le := unitary_entry_abs_le_one (R.ρ_unitary q.2) p.1 p.2
        have h1 : |(R.ρ q.1 p.1 p.2).im| * |(R.ρ q.2 p.1 p.2).im| ≤ 1 * 1 :=
          mul_le_mul hu_le.2 hv_le.2 (abs_nonneg _) zero_le_one
        exact (mul_le_mul h1 (hZ_bd q.1 q.2) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hin : ∀ u : G, (∫ v : G, term p u v ∂μ) =
          (∫ v : G, t_re u v ∂μ) + (∫ v : G, t_im u v ∂μ) := by
        intro u
        have h1 : Integrable (t_re u) μ := by
          have hm : Measurable (t_re u) :=
            (measurable_const.mul (hre_m p)).mul
              (hZ_meas.comp (measurable_const.prodMk measurable_id))
          refine Integrable.of_bound hm.aestronglyMeasurable KZ
            (Filter.Eventually.of_forall fun v ↦ ?_)
          rw [Real.norm_eq_abs]
          change |((R.ρ u p.1 p.2).re * (R.ρ v p.1 p.2).re) * Z u v| ≤ KZ
          rw [abs_mul, abs_mul]
          have hle : |(R.ρ u p.1 p.2).re| * |(R.ρ v p.1 p.2).re| ≤ 1 * 1 :=
            mul_le_mul (unitary_entry_abs_le_one (R.ρ_unitary u) p.1 p.2).1
              (unitary_entry_abs_le_one (R.ρ_unitary v) p.1 p.2).1 (abs_nonneg _) zero_le_one
          exact (mul_le_mul hle (hZ_bd u v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have h2 : Integrable (t_im u) μ := by
          have hm : Measurable (t_im u) :=
            (measurable_const.mul (him_m p)).mul
              (hZ_meas.comp (measurable_const.prodMk measurable_id))
          refine Integrable.of_bound hm.aestronglyMeasurable KZ
            (Filter.Eventually.of_forall fun v ↦ ?_)
          rw [Real.norm_eq_abs]
          change |((R.ρ u p.1 p.2).im * (R.ρ v p.1 p.2).im) * Z u v| ≤ KZ
          rw [abs_mul, abs_mul]
          have hle : |(R.ρ u p.1 p.2).im| * |(R.ρ v p.1 p.2).im| ≤ 1 * 1 :=
            mul_le_mul (unitary_entry_abs_le_one (R.ρ_unitary u) p.1 p.2).2
              (unitary_entry_abs_le_one (R.ρ_unitary v) p.1 p.2).2 (abs_nonneg _) zero_le_one
          exact (mul_le_mul hle (hZ_bd u v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        exact MeasureTheory.integral_add h1 h2
      simp_rw [hin]
      exact MeasureTheory.integral_add hre_uv.integral_prod_left him_uv.integral_prod_left
    rw [hsplit_p]
    exact add_nonneg
      (rp_scalar_feature_nonneg μ ν (hre_m p)
        (fun u ↦ (unitary_entry_abs_le_one (R.ρ_unitary u) p.1 p.2).1) hΨ_meas hB_nn hΨ_bd)
      (rp_scalar_feature_nonneg μ ν (him_m p)
        (fun u ↦ (unitary_entry_abs_le_one (R.ρ_unitary u) p.1 p.2).2) hΨ_meas hB_nn hΨ_bd)
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have h0 : ∀ u v : G, (∫ ω : Ω, Ψ u ω * Ψ v ω ∂ν) = 0 :=
      fun _ _ ↦ MeasureTheory.integral_of_isEmpty
    simp_rw [h0, mul_zero, MeasureTheory.integral_zero]
    exact le_rfl

private lemma pinned_classFunction_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i_triv : ι) (c d_rep s_z ev : ι → ℝ) {lam_odd lam_even : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 < d_rep i)
    (hZ_pos : 0 < ∑ i : ι, c i * d_rep i)
    (hs_z : ∀ i, s_z i = 1 ∨ s_z i = -1)
    (_htriv : s_z i_triv = 1)
    (hev_nn : ∀ i, 0 ≤ ev i)
    (_hlo_nn : 0 ≤ lam_odd) (hle_nn : 0 ≤ lam_even)
    (h_odd_ev : ∀ i, s_z i = -1 → lam_odd ≤ ev i)
    (h_even_ev : ∀ i, i ≠ i_triv → s_z i = 1 → lam_even ≤ ev i) :
    let Z_one := ∑ i : ι, c i * d_rep i
    let Z_z := ∑ i : ι, c i * (s_z i * d_rep i)
    let p : ι → ℝ := fun i ↦ c i * d_rep i / Z_one
    let h_odd := ∑ i ∈ Finset.univ.filter (fun i ↦ s_z i = -1), p i
    let a_even := ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ i_triv ∧ s_z i = 1), p i
    let κ := ∑ i : ι, p i * ev i
    1 - Z_z / Z_one = 2 * h_odd ∧
    lam_odd * h_odd + lam_even * a_even ≤ κ ∧
    (0 < lam_odd → 1 - Z_z / Z_one ≤ (2 / lam_odd) * κ) := by
  intro Z_one Z_z p h_odd a_even κ
  have hp_nn : ∀ i : ι, 0 ≤ p i := fun i ↦
    div_nonneg (mul_nonneg (hc i) (hd i).le) hZ_pos.le
  have hp_sum : (∑ i : ι, p i) = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hZ_ratio : Z_z / Z_one = ∑ i : ι, s_z i * p i := by
    dsimp [Z_z, p]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have htwist : 1 - Z_z / Z_one = 2 * h_odd := by
    rw [← hp_sum, hZ_ratio, ← Finset.sum_sub_distrib]
    dsimp [h_odd]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [h]; ring
    · rcases hs_z i with h1 | hm1
      · rw [h1]; ring
      · exact (h hm1).elim
  have hcas : lam_odd * h_odd + lam_even * a_even ≤ κ := by
    dsimp [h_odd, a_even, κ]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h_odd_i h_even_i h_even_i
    · linarith [h_odd_i, h_even_i.2]
    · rw [add_zero]; nlinarith [hp_nn i, h_odd_ev i h_odd_i]
    · rw [zero_add]; nlinarith [hp_nn i, h_even_ev i h_even_i.1 h_even_i.2]
    · rw [add_zero]; exact mul_nonneg (hp_nn i) (hev_nn i)
  refine ⟨htwist, hcas, fun hlo_pos ↦ ?_⟩
  have ha_nn : 0 ≤ a_even := Finset.sum_nonneg fun i _ ↦ hp_nn i
  have hle1 : lam_odd * h_odd ≤ κ := by linarith [mul_nonneg hle_nn ha_nn]
  rw [htwist, div_mul_eq_mul_div, le_div_iff₀ hlo_pos]
  linarith

/-- **KHIC4b (`pinned_classFunction_centerOdd_and_casimir_bounds` — Reading Log `§§50.3, 52.2`):**
    (1) For any positive-definite class-function expansion `Z(1) = ∑_i c_i d_i > 0` (`c_i ≥ 0`,
        `d_i > 0`) with central involution signs `s_z i ∈ {1, -1}` (`Z(z) = ∑_i c_i (s_z i * d_i)`)
        and non-negative stiffness eigenvalues `ev i ≥ 0` bounded below by `λ_odd` on `s_z i = -1`
        and by `λ_even` on non-trivial `s_z i = 1` (`i ≠ i_triv`):
        `1 - Z(z) / Z(1) = 2 * h_odd`, `λ_odd * h_odd + λ_even * a_even ≤ κ`, and (when
        `0 < λ_odd`) `1 - Z(z) / Z(1) ≤ (2 / λ_odd) * κ`;
    (2) On `SU(2)` spin-`n/2` characters (`d_n = n + 1`, `ev_n = (4/3) * (n/2) * (n/2 + 1)`),
        `(λ_odd, λ_even) = (1, 8 / 3)`, giving `1 - Z(-1) / Z(1) = 2 * h_odd`,
        `h_odd + (8 / 3) * a_even ≤ κ`, and `1 - Z(-1) / Z(1) ≤ 2 * κ`. -/
theorem pinned_classFunction_centerOdd_and_casimir_bounds :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (i_triv : ι) (c d_rep s_z ev : ι → ℝ) {lam_odd lam_even : ℝ},
      (∀ i, 0 ≤ c i) →
      (∀ i, 0 < d_rep i) →
      0 < (∑ i : ι, c i * d_rep i) →
      (∀ i, s_z i = 1 ∨ s_z i = -1) →
      s_z i_triv = 1 →
      (∀ i, 0 ≤ ev i) →
      0 ≤ lam_odd → 0 ≤ lam_even →
      (∀ i, s_z i = -1 → lam_odd ≤ ev i) →
      (∀ i, i ≠ i_triv → s_z i = 1 → lam_even ≤ ev i) →
      let Z_one := ∑ i : ι, c i * d_rep i
      let Z_z := ∑ i : ι, c i * (s_z i * d_rep i)
      let p : ι → ℝ := fun i ↦ c i * d_rep i / Z_one
      let h_odd := ∑ i ∈ Finset.univ.filter (fun i ↦ s_z i = -1), p i
      let a_even := ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ i_triv ∧ s_z i = 1), p i
      let κ := ∑ i : ι, p i * ev i
      1 - Z_z / Z_one = 2 * h_odd ∧
      lam_odd * h_odd + lam_even * a_even ≤ κ ∧
      (0 < lam_odd → 1 - Z_z / Z_one ≤ (2 / lam_odd) * κ)) ∧
    (∀ (K : ℕ) [NeZero K] (c : Fin K → ℝ),
      (∀ n : Fin K, 0 ≤ c n) →
      0 < (∑ n : Fin K, c n * ((n.1 : ℝ) + 1)) →
      let Z_one := ∑ n : Fin K, c n * ((n.1 : ℝ) + 1)
      let Z_neg1 := ∑ n : Fin K,
        c n * ((if n.1 % 2 = 1 then (-1 : ℝ) else 1) * ((n.1 : ℝ) + 1))
      let p : Fin K → ℝ := fun n ↦ c n * ((n.1 : ℝ) + 1) / Z_one
      let h_odd := ∑ n ∈ Finset.univ.filter (fun n : Fin K ↦ n.1 % 2 = 1), p n
      let a_even :=
        ∑ n ∈ Finset.univ.filter (fun n : Fin K ↦ n.1 ≠ 0 ∧ n.1 % 2 = 0), p n
      let κ := ∑ n : Fin K, p n * ((4 / 3 : ℝ) * (((n.1 : ℝ) / 2) * ((n.1 : ℝ) / 2 + 1)))
      1 - Z_neg1 / Z_one = 2 * h_odd ∧
      h_odd + (8 / 3 : ℝ) * a_even ≤ κ ∧
      1 - Z_neg1 / Z_one ≤ 2 * κ) := by
  refine ⟨by
    intro ι _ _ i_triv c d_rep s_z ev lam_odd lam_even hc hd hZ_pos hs_z htriv hev_nn hlo hle ho he
    exact pinned_classFunction_general i_triv c d_rep s_z ev hc hd hZ_pos hs_z htriv hev_nn
      hlo hle ho he, fun K _ c hc hZ_pos ↦ ?_⟩
  let d_rep : Fin K → ℝ := fun n ↦ (n.1 : ℝ) + 1
  let s_z : Fin K → ℝ := fun n ↦ if n.1 % 2 = 1 then -1 else 1
  let ev : Fin K → ℝ := fun n ↦ (4 / 3 : ℝ) * (((n.1 : ℝ) / 2) * ((n.1 : ℝ) / 2 + 1))
  let z0 : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hs_z_dich : ∀ n : Fin K, s_z n = 1 ∨ s_z n = -1 := fun n ↦ by
    dsimp [s_z]; split_ifs <;> simp
  have h_odd_ev : ∀ n : Fin K, s_z n = -1 → (1 : ℝ) ≤ ev n := by
    intro n hn
    dsimp [s_z] at hn
    by_cases hmod : n.1 % 2 = 1
    · have hn1 : (1 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.1)
      dsimp [ev]
      nlinarith
    · simp only [hmod, ↓reduceIte] at hn
      norm_num at hn
  have h_even_ev : ∀ n : Fin K, n ≠ z0 → s_z n = 1 → (8 / 3 : ℝ) ≤ ev n := by
    intro n hne hs1
    have hn_ne0 : n.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    dsimp [s_z] at hs1
    by_cases hmod : n.1 % 2 = 1
    · simp only [hmod, ↓reduceIte] at hs1
      norm_num at hs1
    · have hn2 : (2 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ n.1)
      dsimp [ev]
      nlinarith
  have hinst := pinned_classFunction_general z0 c d_rep s_z ev (lam_odd := 1) (lam_even := 8 / 3)
    hc (fun n ↦ by dsimp [d_rep]; positivity) hZ_pos hs_z_dich (by simp [s_z, z0])
    (fun n ↦ by dsimp [ev]; positivity) zero_le_one (by norm_num) h_odd_ev h_even_ev
  have hf_odd : (Finset.univ.filter fun n : Fin K ↦ s_z n = -1) =
      Finset.univ.filter (fun n : Fin K ↦ n.1 % 2 = 1) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s_z]
    by_cases h : n.1 % 2 = 1
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; norm_num
  have hf_even : (Finset.univ.filter fun n : Fin K ↦ n ≠ z0 ∧ s_z n = 1) =
      Finset.univ.filter (fun n : Fin K ↦ n.1 ≠ 0 ∧ n.1 % 2 = 0) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hs1⟩
      refine ⟨fun h0 ↦ hne (Fin.ext h0), ?_⟩
      dsimp [s_z] at hs1
      split_ifs at hs1 with hm
      · norm_num at hs1
      · omega
    · rintro ⟨hne0, hm0⟩
      refine ⟨fun h ↦ hne0 (congrArg Fin.val h), ?_⟩
      dsimp [s_z]
      have hnot1 : ¬ n.1 % 2 = 1 := by omega
      simp only [hnot1, ↓reduceIte]
  dsimp only at hinst
  rw [hf_odd, hf_even, one_mul, div_one] at hinst
  exact ⟨hinst.1, hinst.2.1, hinst.2.2 zero_lt_one⟩

/-- 4D hypercube link patch of side `m` anchored at `x₀ : Site4D N` (`4 * m ^ 4` links when
    `m ≤ N ρ` for all `ρ`). -/
def dressedCubePatch4D {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N) : Finset (Link4D N) :=
  Finset.univ.image fun p : (Fin 4 → Fin m) × Fin 4 ↦
    ((fun ρ ↦ x₀ ρ + ((p.1 ρ).val : ZMod (N ρ)), p.2) : Link4D N)

private def khicPatchLinksAt {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] (r₀ : ℕ)
    (x : Site4D N) : Finset (Link4D N) :=
  Finset.univ.image fun p : PatchLinkIdx r₀ ↦ ((offsetSite4D x p.1, p.2) : Link4D N)

private lemma khic_baseLink_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ}
    (x : Site4D N) (μ : Fin 4) :
    ((x, μ) : Link4D N) ∈ khicPatchLinksAt r₀ x := by
  refine Finset.mem_image.mpr ⟨(fun _ ↦ ⟨0, Nat.succ_pos r₀⟩, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  simp [offsetSite4D]

private lemma khic_shiftLink_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ}
    (hr1 : 1 ≤ r₀) (x : Site4D N) (α μ : Fin 4) :
    ((shiftSite4D x α, μ) : Link4D N) ∈ khicPatchLinksAt r₀ x := by
  let u : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρ : ρ = α
  · subst hρ; simp [u, offsetSite4D, shiftSite4D]
  · simp [u, hρ, offsetSite4D, shiftSite4D]

private lemma khic_shiftTwiceLink_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {r₀ : ℕ} (hr2 : 2 ≤ r₀) (x : Site4D N) (α μ : Fin 4) :
    ((shiftSite4D (shiftSite4D x α) α, μ) : Link4D N) ∈ khicPatchLinksAt r₀ x := by
  let u : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨2, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρ : ρ = α
  · subst hρ
    simp only [u, Function.update_self, offsetSite4D, shiftSite4D]
    push_cast; ring
  · simp [u, hρ, offsetSite4D, shiftSite4D]

private lemma khic_shiftTwoDistinctLink_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {r₀ : ℕ} (hr1 : 1 ≤ r₀) (x : Site4D N) {α β : Fin 4} (hne : α ≠ β) (μ : Fin 4) :
    ((shiftSite4D (shiftSite4D x α) β, μ) : Link4D N) ∈ khicPatchLinksAt r₀ x := by
  let u₀ : Fin 4 → Fin (r₀ + 1) :=
    Function.update (fun _ ↦ ⟨0, Nat.succ_pos r₀⟩) α ⟨1, by omega⟩
  let u : Fin 4 → Fin (r₀ + 1) := Function.update u₀ β ⟨1, by omega⟩
  refine Finset.mem_image.mpr ⟨(u, μ), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun ρ ↦ ?_) rfl
  by_cases hρβ : ρ = β
  · subst hρβ; simp [u, u₀, hne.symm, offsetSite4D, shiftSite4D]
  · by_cases hρα : ρ = α
    · subst hρα; simp [u, u₀, hρβ, offsetSite4D, shiftSite4D]
    · simp [u, u₀, hρβ, hρα, offsetSite4D, shiftSite4D]

private lemma khic_dressedSiteTerm_update_of_not_mem {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (x : Site4D N) {e : Link4D N} (he : e ∉ khicPatchLinksAt r₀ x)
    (U : Link4D N → G) (g : G) :
    dressedSiteTerm s β c_rect Φ x (Function.update U e g) =
      dressedSiteTerm s β c_rect Φ x U := by
  have hr1 : 1 ≤ r₀ := by omega
  have hne_of_mem : ∀ {e' : Link4D N}, e' ∈ khicPatchLinksAt r₀ x → e' ≠ e :=
    fun hmem heq ↦ he (heq ▸ hmem)
  have hpatch : patchAt4D r₀ (Function.update U e g) x = patchAt4D r₀ U x := by
    apply patchAt4D_update_of_forall_ne
    intro p
    exact hne_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
  unfold dressedSiteTerm
  rw [hpatch]
  congr 1; congr 1
  · congr 1
    refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
    unfold plaquetteHolonomy4D; dsimp only
    rw [Function.update_of_ne (hne_of_mem (khic_baseLink_mem x pq.1.1)),
      Function.update_of_ne (hne_of_mem (khic_shiftLink_mem hr1 x pq.1.1 pq.1.2)),
      Function.update_of_ne (hne_of_mem (khic_shiftLink_mem hr1 x pq.1.2 pq.1.1)),
      Function.update_of_ne (hne_of_mem (khic_baseLink_mem x pq.1.2))]
  · congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ congrArg s ?_
    have hne_μν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne (hne_of_mem (khic_baseLink_mem x μ)),
      Function.update_of_ne (hne_of_mem (khic_shiftLink_mem hr1 x μ μ)),
      Function.update_of_ne (hne_of_mem (khic_shiftTwiceLink_mem hr₀ x μ ν)),
      Function.update_of_ne (hne_of_mem (khic_shiftTwoDistinctLink_mem hr1 x hne_μν.symm μ)),
      Function.update_of_ne (hne_of_mem (khic_shiftLink_mem hr1 x ν μ)),
      Function.update_of_ne (hne_of_mem (khic_baseLink_mem x ν))]

private lemma khic_dressedCutMid_weight {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ) :
    ∃ mW MW, Measure.Weight (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) mW MW := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ (1 : G)))
  let K_st : ℝ := 6 * b * |β| + 12 * b * |c_rect| + B_Φ
  let M_exp : ℝ := (Fintype.card (Site4D N) : ℝ) * ((|τ| + |u| + 1) * K_st)
  have hcont_sum : Continuous (fun U : Link4D N → G ↦ ∑ x : Site4D N,
      (if isDressedCutSite4D L r₀ x then τ
       else if isDressedMidSite4D L r₀ x then u
       else 1) * dressedSiteTerm s β c_rect Φ x U) :=
    continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_dressedSiteTerm hs β c_rect hΦ x)
  have hW_meas : Measurable (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) :=
    (Real.continuous_exp.comp hcont_sum).measurable
  have hst_bd : ∀ (x : Site4D N) (U : Link4D N → G),
      |dressedSiteTerm s β c_rect Φ x U| ≤ K_st := by
    intro x U
    unfold dressedSiteTerm
    have hc6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
    have hp : |β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b * |β| := by
      rw [abs_mul]
      have hs6 : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
        calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
            ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
                |s (plaquetteHolonomy4D U (x, pq))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 6 * b := by rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg β]
    have hr : |c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b * |c_rect| := by
      rw [abs_mul]
      have hμ_le : ∀ μ : Fin 4,
          |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := fun μ ↦ by
        have hc3 : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
        calc |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ ν ∈ Finset.univ.erase μ, |s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν ∈ Finset.univ.erase μ, b := Finset.sum_le_sum fun _ _ ↦ hb _
          _ = 3 * b := by rw [Finset.sum_const, hc3, nsmul_eq_mul]; ring
      have hs12 : |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
        calc |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
            ≤ ∑ μ : Fin 4, |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _μ : Fin 4, (3 * b) := Finset.sum_le_sum fun μ _ ↦ hμ_le μ
          _ = 12 * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith [abs_nonneg c_rect]
    have hφ := hΦb (patchAt4D r₀ U x)
    calc |β * _ + c_rect * _ + Φ (patchAt4D r₀ U x)|
        ≤ |β * _ + c_rect * _| + |Φ (patchAt4D r₀ U x)| := abs_add_le _ _
      _ ≤ |β * _| + |c_rect * _| + |Φ (patchAt4D r₀ U x)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ K_st := by dsimp [K_st]; linarith only [hp, hr, hφ]
  have hsum_bd : ∀ U : Link4D N → G,
      |∑ x : Site4D N,
        (if isDressedCutSite4D L r₀ x then τ
         else if isDressedMidSite4D L r₀ x then u
         else 1) * dressedSiteTerm s β c_rect Φ x U| ≤ M_exp := by
    intro U
    calc |∑ x : Site4D N, _ * dressedSiteTerm s β c_rect Φ x U|
        ≤ ∑ x : Site4D N, |_ * dressedSiteTerm s β c_rect Φ x U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D N, ((|τ| + |u| + 1) * K_st) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          have hcoeff : |if isDressedCutSite4D L r₀ x then τ
              else if isDressedMidSite4D L r₀ x then u else 1| ≤ |τ| + |u| + 1 := by
            split_ifs
            · linarith [abs_nonneg u]
            · linarith [abs_nonneg τ]
            · rw [abs_one]; linarith [abs_nonneg τ, abs_nonneg u]
          exact mul_le_mul hcoeff (hst_bd x U) (abs_nonneg _) (by positivity)
      _ = M_exp := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ⟨Real.exp (-M_exp), Real.exp M_exp, hW_meas, Real.exp_pos _,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).1,
    fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).2⟩

/-- **KHIC4c (`knabe_dressedCutMid_poincare_of_patch_gap`):**
    Applies `KHIC1` (`patch_operatorSq_of_frozenBoundary_poincare` +
    `knabe_variableOverlap_poincare`) to `dressedCutMidBoltzmann4D` across the translations
    `x₀ ↦ dressedCubePatch4D m x₀` (`2 ≤ r₀ < m ≤ N ρ` for all `ρ : Fin 4`): if every `m⁴`-cube
    patch with frozen exterior satisfies the finite-volume heat-bath Poincaré inequality with
    constant `Γ_m` and `0 < Γ_m - 4 * r₀ * (4 * (r₀ + 1) ^ 8) / m`, then the **same**
    `N`-independent constant `γ₀ := Γ_m - 4 * r₀ * (4 * (r₀ + 1) ^ 8) / m` lower-bounds the global
    heat-bath Poincaré gap on `Link4D N → G`. -/
theorem knabe_dressedCutMid_poincare_of_patch_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m) (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {Γ_m : ℝ}
    (hpatch : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg →
      Γ_m * gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g)
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    (Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ)) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f := by
  classical
  let _ : Nonempty (Link4D N) := ⟨(fun _ ↦ 0, 0)⟩
  set W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
  obtain ⟨mW, MW, hW⟩ := khic_dressedCutMid_weight (N := N) L hs hb β c_rect hΦ hΦb τ u
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hΓ_nn : 0 ≤ Γ_m := by
    have hpen_nn : 0 ≤ 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) := by positivity
    linarith
  -- Step 1: Exact `m ^ 4` single-link coverage of `dressedCubePatch4D m`
  have hcov_one : ∀ e : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ dressedCubePatch4D m x₀).card = m ^ 4 := by
    intro e
    let back : (Fin 4 → Fin m) → Site4D N := fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
    have hback_inj : Function.Injective back := by
      intro v₁ v₂ heq
      funext ρ
      have hρ := congrFun heq ρ
      dsimp [back] at hρ
      have hcast : ((v₁ ρ).val : ZMod (N ρ)) = ((v₂ ρ).val : ZMod (N ρ)) :=
        sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt ((v₁ ρ).isLt.trans_le (hmN ρ)),
        ZMod.val_natCast_of_lt ((v₂ ρ).isLt.trans_le (hmN ρ))] at hv
      exact Fin.ext hv
    have hset_eq : (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ dressedCubePatch4D m x₀) =
        Finset.univ.image back := by
      ext x₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dressedCubePatch4D,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨v, μ⟩, hp⟩
        have hsite := (Prod.ext_iff.mp hp).1
        refine ⟨v, funext fun ρ ↦ ?_⟩
        have hρ := congrFun hsite ρ
        dsimp [back] at hρ ⊢
        rw [← hρ, add_sub_cancel_right]
      · rintro ⟨v, rfl⟩
        refine ⟨(v, e.2), Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [back]; exact sub_add_cancel _ _
    rw [hset_eq, Finset.card_image_of_injective _ hback_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  -- Step 2: Interacting neighbor set `N_int` of degree `≤ 4 * (r₀ + 1) ^ 8`
  let Z_of : Link4D N → Finset (Site4D N) :=
    fun e ↦ Finset.univ.filter fun z ↦ e ∈ khicPatchLinksAt r₀ z
  let N_int : Link4D N → Finset (Link4D N) :=
    fun e ↦ (Z_of e).biUnion (khicPatchLinksAt r₀)
  have hnonint_of_disj : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → e₂ ∉ N_int e₁ →
      NonInteractingPair W e₁ e₂ := by
    intro e₁ e₂ hne hnot
    refine ⟨hne, fun ω x y ↦ ?_⟩
    let term : Site4D N → (Link4D N → G) → ℝ := fun z U ↦
      (if isDressedCutSite4D L r₀ z then τ
       else if isDressedMidSite4D L r₀ z then u
       else 1) * dressedSiteTerm s β c_rect Φ z U
    let S₁ : Finset (Site4D N) := Z_of e₁
    let S₂ : Finset (Site4D N) := Finset.univ.filter fun z ↦ e₁ ∉ khicPatchLinksAt r₀ z
    have hsplit : ∀ U : Link4D N → G,
        W U = Real.exp (∑ z ∈ S₁, term z U) * Real.exp (∑ z ∈ S₂, term z U) := by
      intro U
      dsimp [W]
      unfold dressedCutMidBoltzmann4D
      rw [← Real.exp_add]
      congr 1
      have hp := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z : Site4D N ↦ e₁ ∈ khicPatchLinksAt r₀ z) (f := fun z ↦ term z U)).symm
      dsimp only [S₁, S₂, Z_of, term] at hp ⊢
      linarith only [hp]
    have hS₂_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₂, term z (Function.update U₀ e₁ g)) =
          Real.exp (∑ z ∈ S₂, term z U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      dsimp only [term]
      rw [khic_dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z
        (Finset.mem_filter.mp hz).2 U₀ g]
    have hS₁_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₁, term z (Function.update U₀ e₂ g)) =
          Real.exp (∑ z ∈ S₁, term z U₀) := by
      intro U₀ g
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_not2 : e₂ ∉ khicPatchLinksAt r₀ z := fun hm2 ↦
        hnot (Finset.mem_biUnion.mpr ⟨z, hz, hm2⟩)
      dsimp only [term]
      rw [khic_dressedSiteTerm_update_of_not_mem hr₀ s β c_rect Φ z hz_not2 U₀ g]
    have hcomm_upd : Function.update (Function.update ω e₁ x) e₂ y =
        Function.update (Function.update ω e₂ y) e₁ x :=
      Function.update_comm hne x y ω
    rw [hsplit (Function.update (Function.update ω e₁ x) e₂ y), hsplit ω,
      hsplit (Function.update ω e₁ x), hsplit (Function.update ω e₂ y),
      hS₁_inv (Function.update ω e₁ x) y, hS₁_inv ω y,
      hcomm_upd, hS₂_inv (Function.update ω e₂ y) x, hS₂_inv ω x]
    ring
  have hdeg_sub : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      e₂ ∈ N_int e₁ := by
    intro e₁ e₂ hne hni
    by_contra hnot
    exact hni (hnonint_of_disj e₁ e₂ hne hnot)
  have hdeg_card : ∀ e : Link4D N, (N_int e).card ≤ 4 * (r₀ + 1) ^ 8 := by
    intro e
    have hZ_le : (Z_of e).card ≤ (r₀ + 1) ^ 4 := by
      let back : (Fin 4 → Fin (r₀ + 1)) → Site4D N :=
        fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
      have hsub : Z_of e ⊆ Finset.univ.image back := by
        intro z hz
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).2
        have hx := (Prod.ext_iff.mp hp).1
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, funext fun ρ ↦ ?_⟩
        have hρ := congrFun hx ρ
        simp only [offsetSite4D, back] at hρ ⊢
        rw [← hρ, add_sub_cancel_right]
      calc (Z_of e).card
          ≤ (Finset.univ.image back).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 4 → Fin (r₀ + 1))).card := Finset.card_image_le
        _ = (r₀ + 1) ^ 4 := by
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hP_le : ∀ z : Site4D N, (khicPatchLinksAt r₀ z).card ≤ 4 * (r₀ + 1) ^ 4 := fun z ↦ by
      calc (khicPatchLinksAt r₀ z).card
          ≤ (Finset.univ : Finset (PatchLinkIdx r₀)).card := Finset.card_image_le
        _ = 4 * (r₀ + 1) ^ 4 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
            ring
    calc (N_int e).card
        ≤ ∑ z ∈ Z_of e, (khicPatchLinksAt r₀ z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z_of e, (4 * (r₀ + 1) ^ 4) := Finset.sum_le_sum fun z _ ↦ hP_le z
      _ = (Z_of e).card * (4 * (r₀ + 1) ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (r₀ + 1) ^ 4 * (4 * (r₀ + 1) ^ 4) := Nat.mul_le_mul_right _ hZ_le
      _ = 4 * (r₀ + 1) ^ 8 := by ring
  -- Step 3: Interacting pairs belong together to `≥ (m - r₀) ^ 4` patches
  have hcov_int_lo : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      (m - r₀) ^ 4 ≤
        (Finset.univ.filter fun x₀ : Site4D N ↦
          e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card := by
    intro e₁ e₂ hne hni
    have hmem := hdeg_sub e₁ e₂ hne hni
    obtain ⟨z, hz1, hz2⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz1).2
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hz2
    have hx1 : ∀ ρ, e₁.1 ρ = z ρ + ((p₁.1 ρ).val : ZMod (N ρ)) :=
      fun ρ ↦ (congrFun (Prod.ext_iff.mp hp₁).1 ρ).symm
    have hx2 : ∀ ρ, e₂.1 ρ = z ρ + ((p₂.1 ρ).val : ZMod (N ρ)) :=
      fun ρ ↦ (congrFun (Prod.ext_iff.mp hp₂).1 ρ).symm
    let shiftBack : (Fin 4 → Fin (m - r₀)) → Site4D N :=
      fun w ρ ↦ z ρ - ((w ρ).val : ZMod (N ρ))
    have hsb_inj : Function.Injective shiftBack := by
      intro w₁ w₂ heq
      funext ρ
      have hρ := congrFun heq ρ
      dsimp [shiftBack] at hρ
      have hcast : ((w₁ ρ).val : ZMod (N ρ)) = ((w₂ ρ).val : ZMod (N ρ)) :=
        sub_right_injective hρ
      have hv := congrArg ZMod.val hcast
      have hlt1 : (w₁ ρ).val < N ρ := lt_of_lt_of_le (w₁ ρ).isLt ((Nat.sub_le m r₀).trans (hmN ρ))
      have hlt2 : (w₂ ρ).val < N ρ := lt_of_lt_of_le (w₂ ρ).isLt ((Nat.sub_le m r₀).trans (hmN ρ))
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext hv
    have himg_sub : Finset.univ.image shiftBack ⊆
        Finset.univ.filter fun x₀ : Site4D N ↦
          e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀ := by
      intro x₀ hx₀
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · let u₁ : Fin 4 → Fin m := fun ρ ↦ ⟨(w ρ).val + (p₁.1 ρ).val, by
          have := (w ρ).isLt; have := (p₁.1 ρ).isLt; omega⟩
        refine Finset.mem_image.mpr
          ⟨(u₁, e₁.2), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [shiftBack, u₁]
        rw [hx1 ρ, Nat.cast_add]; ring
      · let u₂ : Fin 4 → Fin m := fun ρ ↦ ⟨(w ρ).val + (p₂.1 ρ).val, by
          have := (w ρ).isLt; have := (p₂.1 ρ).isLt; omega⟩
        refine Finset.mem_image.mpr
          ⟨(u₂, e₂.2), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
        dsimp [shiftBack, u₂]
        rw [hx2 ρ, Nat.cast_add]; ring
    calc (m - r₀) ^ 4
        = (Finset.univ : Finset (Fin 4 → Fin (m - r₀))).card := by
            rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      _ = (Finset.univ.image shiftBack).card := (Finset.card_image_of_injective _ hsb_inj).symm
      _ ≤ (Finset.univ.filter fun x₀ : Site4D N ↦
            e₁ ∈ dressedCubePatch4D m x₀ ∧ e₂ ∈ dressedCubePatch4D m x₀).card :=
          Finset.card_le_card himg_sub
  -- Step 4: Compare `((m^4 - (m - r₀)^4) * D_int / m^4)` against `4 * r₀ * D_int / m`
  have hdiff_pow4 : ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) ≤ 4 * (r₀ : ℝ) * (m : ℝ) ^ 3 := by
    have hle_pow : (m - r₀) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (Nat.sub_le m r₀) 4
    rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
    set a : ℝ := ((m - r₀ : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := Nat.cast_nonneg _
    have hr_nn : 0 ≤ (r₀ : ℝ) := Nat.cast_nonneg _
    have hm_sum : (m : ℝ) = a + (r₀ : ℝ) := by
      dsimp [a]; exact_mod_cast (Nat.sub_add_cancel hrm.le).symm
    have ha_le : a ≤ (m : ℝ) := by linarith
    have hfac : (m : ℝ) ^ 4 - a ^ 4 =
        (r₀ : ℝ) * ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * a + (m : ℝ) * a ^ 2 + a ^ 3) := by
      rw [hm_sum]; ring
    have ht2 : (m : ℝ) ^ 2 * a ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
    have ht3 : (m : ℝ) * a ^ 2 ≤ (m : ℝ) ^ 3 := by
      have ha2 : a ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ ha_nn ha_le 2
      nlinarith [hm_r]
    have ht4 : a ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ ha_nn ha_le 3
    rw [hfac]
    nlinarith
  set D_int : ℕ := 4 * (r₀ + 1) ^ 8
  have hD_cast : (D_int : ℝ) = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by dsimp [D_int]; push_cast; ring
  have hpen_cmp : ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) ≤
      4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) := by
    rw [Nat.cast_pow, hD_cast]
    have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos hm_r 4
    rw [div_le_div_iff₀ hm4_pos hm_r]
    have h1 := mul_le_mul_of_nonneg_right hdiff_pow4
      (by positivity : 0 ≤ 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)
    have h2 := mul_le_mul_of_nonneg_right h1 hm_r.le
    linarith [show (4 * (r₀ : ℝ) * (m : ℝ) ^ 3) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) * (m : ℝ) =
      4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) * (m : ℝ) ^ 4 by ring]
  have hγ_raw_pos : 0 < Γ_m -
      ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) := by
    linarith
  have hpatch_op : ∀ (x₀ : Site4D N) {g : (Link4D N → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg →
      Γ_m * (∑ s ∈ dressedCubePatch4D m x₀,
        Measure.gibbs (probHaar G) W (fun ω ↦ (gibbsFluctProj (probHaar G) W s g ω) ^ 2)) ≤
      Measure.gibbs (probHaar G) W
        (fun ω ↦ (∑ s ∈ dressedCubePatch4D m x₀, gibbsFluctProj (probHaar G) W s g ω) ^ 2) :=
    fun x₀ {_ _} hg ↦
      (patch_operatorSq_of_frozenBoundary_poincare (probHaar G) hW
        (dressedCubePatch4D m x₀) hΓ_nn (hpatch x₀) hg).2
  have hknabe := knabe_variableOverlap_poincare (probHaar G) hW
    (dressedCubePatch4D m) N_int (Nat.one_le_pow 4 m hm_pos)
    (Nat.pow_le_pow_left (Nat.sub_le m r₀) 4)
    hcov_one hcov_int_lo hdeg_sub hdeg_card hpatch_op hγ_raw_pos hf
  have hvar_nn : 0 ≤ gibbsVar (probHaar G) W f := by
    unfold gibbsVar
    exact gibbs_nonneg (μ := probHaar G) hW (obs_sq (obs_sub hf (obs_const _)))
      (fun _ ↦ sq_nonneg _)
  have hγ_le : Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m : ℝ) ≤
      Γ_m - ((m ^ 4 - (m - r₀) ^ 4 : ℕ) : ℝ) * (D_int : ℝ) / ((m ^ 4 : ℕ) : ℝ) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hγ_le hvar_nn).trans hknabe

/-- **KHIC4d (`exists_exitSide_for_knabe_gap`):**
    Unconditional existence of a coarse exit side `M_min` (`6 * r₀ + 1 ≤ M_min`) above which any
    positive all-torus Knabe Poincaré constant `0 < γ₀` satisfies both sublinear length and
    gap-dominance hypotheses `hlen` and `hgap_scale` of `dressedCutMid_lazyHeatBath_cold_of_gap`
    for **every** `M₀ ≥ M_min` and **every** amplitude `0 ≤ K_amp ≤ K_max`. -/
theorem exists_exitSide_for_knabe_gap
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) {K_max γ₀ : ℝ} (hK : 0 ≤ K_max) (hγ₀ : 0 < γ₀) :
    ∃ M_min : ℕ, 6 * r₀ + 1 ≤ M_min ∧
      ∀ {M₀ : ℕ}, M_min ≤ M₀ →
      ∀ {K_amp : ℝ}, 0 ≤ K_amp → K_amp ≤ K_max →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  set Δ : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  set A : ℝ := Real.exp 1 + (r₀ : ℝ) * K_max
  have hA_gt1 : 1 < A := by
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hrK : 0 ≤ (r₀ : ℝ) * K_max := mul_nonneg (Nat.cast_nonneg r₀) hK
    dsimp [A]; linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
  set C_num : ℝ := 1000 * (r₀ : ℝ) * Δ * (Real.log A + 6)
  set S_req : ℝ := max (max 1 C_num) (C_num / γ₀)
  let M_min : ℕ := max (6 * r₀ + 1) (Nat.ceil (S_req ^ 2))
  refine ⟨M_min, le_max_left _ _, fun {M₀} hM₀ {K_amp} hKamp0 hKamp_le ↦ ?_⟩
  have hM₀_ge1 : 1 ≤ M₀ := le_trans (by omega : 1 ≤ 6 * r₀ + 1)
    ((le_max_left _ _).trans hM₀)
  have hM₀_r1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := lt_of_lt_of_le zero_lt_one hM₀_r1
  have hS_sq_le : S_req ^ 2 ≤ (M₀ : ℝ) := by
    have hceil_le : Nat.ceil (S_req ^ 2) ≤ M₀ := (le_max_right _ _).trans hM₀
    exact (Nat.le_ceil (S_req ^ 2)).trans (by exact_mod_cast hceil_le)
  have hS_le_sqrt : S_req ≤ Real.sqrt (M₀ : ℝ) := Real.le_sqrt_of_sq_le hS_sq_le
  -- Bound `log(e + r₀ * K_amp * M₀^3) ≤ (log A + 6) * √M₀`
  have hlog_M₀_le : Real.log (M₀ : ℝ) ≤ 2 * Real.sqrt (M₀ : ℝ) := by
    have hexp_sq : (Real.exp (Real.log (M₀ : ℝ) / 2)) ^ 2 = (M₀ : ℝ) := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log (M₀ : ℝ) / 2) =
        Real.log (M₀ : ℝ) by ring, Real.exp_log hM₀_pos]
    have hsqrt_eq : Real.sqrt (M₀ : ℝ) = Real.exp (Real.log (M₀ : ℝ) / 2) := by
      calc Real.sqrt (M₀ : ℝ)
          = Real.sqrt ((Real.exp (Real.log (M₀ : ℝ) / 2)) ^ 2) := by rw [hexp_sq]
        _ = Real.exp (Real.log (M₀ : ℝ) / 2) := Real.sqrt_sq (Real.exp_pos _).le
    have hlin := Real.add_one_le_exp (Real.log (M₀ : ℝ) / 2)
    linarith [hsqrt_eq]
  have hsqrt_ge1 : 1 ≤ Real.sqrt (M₀ : ℝ) := by simpa using Real.sqrt_le_sqrt hM₀_r1
  have harg_pos : 0 < Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3 := by
    have hnn : 0 ≤ (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r₀) hKamp0) (pow_nonneg hM₀_pos.le 3)
    linarith [Real.exp_pos 1]
  have harg_le : Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3 ≤ A * (M₀ : ℝ) ^ 3 := by
    have hm3 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM₀_r1
    have hK_mul : (r₀ : ℝ) * K_amp ≤ (r₀ : ℝ) * K_max :=
      mul_le_mul_of_nonneg_left hKamp_le (Nat.cast_nonneg r₀)
    have h1 : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
      le_mul_of_one_le_right (Real.exp_pos 1).le hm3
    have h2 : (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3 ≤ (r₀ : ℝ) * K_max * (M₀ : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hK_mul (by positivity)
    dsimp [A]; linarith
  have hlog_le : Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) ≤
      (Real.log A + 6) * Real.sqrt (M₀ : ℝ) := by
    calc Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3)
        ≤ Real.log (A * (M₀ : ℝ) ^ 3) := Real.log_le_log harg_pos harg_le
      _ = Real.log A + 3 * Real.log (M₀ : ℝ) := by
          rw [Real.log_mul (by linarith) (pow_pos hM₀_pos 3).ne', Real.log_pow]; push_cast; ring
      _ ≤ Real.log A * Real.sqrt (M₀ : ℝ) + 3 * (2 * Real.sqrt (M₀ : ℝ)) := by
          have h1 : Real.log A ≤ Real.log A * Real.sqrt (M₀ : ℝ) :=
            le_mul_of_one_le_right hlogA_pos.le hsqrt_ge1
          linarith
      _ = (Real.log A + 6) * Real.sqrt (M₀ : ℝ) := by ring
  have h1000_le : 1000 * (r₀ : ℝ) * Δ *
      Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) ≤
      C_num * Real.sqrt (M₀ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (by dsimp [Δ]; positivity : 0 ≤ 1000 * (r₀ : ℝ) * Δ)
    exact h1.trans_eq (by dsimp [C_num]; ring)
  have hsqrt_sq : Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) :=
    Real.mul_self_sqrt hM₀_pos.le
  refine ⟨?_, ?_⟩
  · have hC_le_S : C_num ≤ S_req := (le_max_right 1 C_num).trans (le_max_left _ _)
    have hprod_le : C_num * Real.sqrt (M₀ : ℝ) ≤ (M₀ : ℝ) := by
      calc C_num * Real.sqrt (M₀ : ℝ)
          ≤ S_req * Real.sqrt (M₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hC_le_S (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hS_le_sqrt (Real.sqrt_nonneg _)
        _ = (M₀ : ℝ) := hsqrt_sq
    have hhalf : 500 * (r₀ : ℝ) * Δ *
        Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) ≤
        1000 * (r₀ : ℝ) * Δ *
          Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) := by
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one |>.le
          have : 0 ≤ (r₀ : ℝ) * K_amp * (M₀ : ℝ) ^ 3 := by positivity
          linarith)
      have hΔ_nn : 0 ≤ (r₀ : ℝ) * Δ := by dsimp [Δ]; positivity
      nlinarith
    exact hhalf.trans (h1000_le.trans hprod_le)
  · rw [div_le_iff₀ hM₀_pos]
    have hCγ_le_S : C_num / γ₀ ≤ S_req := le_max_right _ _
    have h1 : (C_num / γ₀) * Real.sqrt (M₀ : ℝ) ≤ (M₀ : ℝ) := by
      calc (C_num / γ₀) * Real.sqrt (M₀ : ℝ)
          ≤ S_req * Real.sqrt (M₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hCγ_le_S (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hS_le_sqrt (Real.sqrt_nonneg _)
        _ = (M₀ : ℝ) := hsqrt_sq
    have h2 := mul_le_mul_of_nonneg_left h1 hγ₀.le
    have hcancel : γ₀ * ((C_num / γ₀) * Real.sqrt (M₀ : ℝ)) = C_num * Real.sqrt (M₀ : ℝ) := by
      field_simp [hγ₀.ne']
    rw [hcancel] at h2
    linarith [h1000_le]

private lemma khic_pos_and_abs_log_one_add_le_two {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < 1 + x ∧ |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have h12 : (1 / 2 : ℝ) ≤ 1 + x := by linarith
  have hpos : 0 < 1 + x := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hdiv : (1 + x)⁻¹ - 1 ≤ 2 * |x| := by
      have hsub : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [hpos.ne']; ring
      rw [hsub, div_le_iff₀ hpos]
      have hneg_le : -x ≤ |x| := neg_le_abs x
      nlinarith [abs_nonneg x]
    linarith
  · have hup := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self x, abs_nonneg x]

private lemma khic_generalRange_defect_close_to_dressed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {r₀ M₀ : ℕ} [NeZero M₀]
    (T : CoupledL1SchurTheory G r₀ M₀)
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      (1 / 5120 : ℝ) * (T.z_half *
        dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
          (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U')))
    (hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) * (T.z_half ^ 2 *
        dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))) :
    |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
      dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
        (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤ 1 / 160 := by
  have : ∀ ρ : Fin 4, NeZero (boxHalf4D M₀ ρ) := fun ρ ↦
    Fin.cases inferInstance
      (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩) ρ
  have : ∀ ρ : Fin 4, NeZero (boxFull4D M₀ ρ) := fun ρ ↦ by
    fin_cases ρ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  let Kh₀ : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ localPatchAction4D T.Φ_loc U + T.R_wrap_h U
  let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ localPatchAction4D T.Φ_loc V + T.R_wrap_f V
  have hKh₀_c : Continuous Kh₀ := (continuous_localPatchAction4D T.hΦ_cont).add T.hR_h_cont
  have hKf₀_c : Continuous Kf₀ := (continuous_localPatchAction4D T.hΦ_cont).add T.hR_f_cont
  have hBh_c : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKh₀_c))
  have hBf_c : Continuous (dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀) :=
    (continuous_wilsonBoltzmann4D G T.hs_cont T.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D T.hs_cont)).add hKf₀_c))
  set Z_h₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀) Kh₀
  set Z_f₀ := dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀) Kf₀
  have hZh₀_pos : 0 < Z_h₀ := by
    unfold Z_h₀ dressedPartition4D
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBh_c.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
            dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ u₀
            ∂(linkHaar4D G (boxHalf4D M₀)) := by simp
      _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
            ∂(linkHaar4D G (boxHalf4D M₀)) :=
          MeasureTheory.integral_mono (integrable_const _)
            (integrable_continuous_linkHaar4D G hBh_c) fun U ↦ hu₀ (Set.mem_univ U)
  have hZf₀_pos : 0 < Z_f₀ := by
    unfold Z_f₀ dressedPartition4D
    obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBf_c.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxFull4D M₀) → G,
            dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ v₀
            ∂(linkHaar4D G (boxFull4D M₀)) := by simp
      _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
            ∂(linkHaar4D G (boxFull4D M₀)) :=
          MeasureTheory.integral_mono (integrable_const _)
            (integrable_continuous_linkHaar4D G hBf_c) fun V ↦ hv₀ (Set.mem_univ V)
  set I_eh := ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))
  set I_ef := ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))
  set θ_h : ℝ := I_eh / (T.z_half * Z_h₀)
  set θ_f : ℝ := I_ef / (T.z_half ^ 2 * Z_f₀)
  have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
  have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
  have hθ_h_le : |θ_h| ≤ 1 / 5120 := by
    rw [abs_div, abs_of_pos hden_h, div_le_iff₀ hden_h]
    exact MeasureTheory.abs_integral_le_integral_abs.trans hElf_h_l1
  have hθ_f_le : |θ_f| ≤ 1 / 2560 := by
    rw [abs_div, abs_of_pos hden_f, div_le_iff₀ hden_f]
    exact MeasureTheory.abs_integral_le_integral_abs.trans hElf_f_l1
  obtain ⟨h1θh_pos, hlog_θh⟩ :=
    khic_pos_and_abs_log_one_add_le_two (hθ_h_le.trans (by norm_num))
  obtain ⟨h1θf_pos, hlog_θf⟩ :=
    khic_pos_and_abs_log_one_add_le_two (hθ_f_le.trans (by norm_num))
  let R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ T.R_wrap_h U + Real.log (1 + θ_h)
  let R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ T.R_wrap_f V + Real.log (1 + θ_f)
  have hRh_bd : ∀ U, |R_tot_h U| ≤ 1 / 1280 := fun U ↦ by
    calc |T.R_wrap_h U + Real.log (1 + θ_h)|
        ≤ |T.R_wrap_h U| + |Real.log (1 + θ_h)| := abs_add_le _ _
      _ ≤ 1 / 2560 + 2 * (1 / 5120) := add_le_add (hRw_h_bd U)
          (hlog_θh.trans (mul_le_mul_of_nonneg_left hθ_h_le (by norm_num)))
      _ = 1 / 1280 := by norm_num
  have hRf_bd : ∀ V, |R_tot_f V| ≤ 2 * (1 / 1280) := fun V ↦ by
    calc |T.R_wrap_f V + Real.log (1 + θ_f)|
        ≤ |T.R_wrap_f V| + |Real.log (1 + θ_f)| := abs_add_le _ _
      _ ≤ 1 / 1280 + 2 * (1 / 2560) := add_le_add (hRw_f_bd V)
          (hlog_θf.trans (mul_le_mul_of_nonneg_left hθ_f_le (by norm_num)))
      _ = 2 * (1 / 1280) := by norm_num
  have hPh_int : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
      T.z_half * ((1 + θ_h) * Z_h₀) := by
    have h1 : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
        (∫ U, T.z_half * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U
          ∂(linkHaar4D G (boxHalf4D M₀))) + I_eh := by
      simp_rw [T.hdensity_half]
      exact MeasureTheory.integral_add
        (integrable_continuous_linkHaar4D G (continuous_const.mul hBh_c))
        (integrable_continuous_linkHaar4D G T.hE_h_cont)
    rw [h1, MeasureTheory.integral_const_mul]
    change T.z_half * Z_h₀ + I_eh = T.z_half * ((1 + θ_h) * Z_h₀)
    have hθZ : θ_h * (T.z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
    linear_combination -hθZ
  have hPf_int : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
      T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
    have h1 : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
        (∫ V, T.z_half ^ 2 * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V
          ∂(linkHaar4D G (boxFull4D M₀))) + I_ef := by
      simp_rw [T.hdensity_full]
      exact MeasureTheory.integral_add
        (integrable_continuous_linkHaar4D G (continuous_const.mul hBf_c))
        (integrable_continuous_linkHaar4D G T.hE_f_cont)
    rw [h1, MeasureTheory.integral_const_mul]
    change T.z_half ^ 2 * Z_f₀ + I_ef = T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
    have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
    linear_combination -hθZ
  have hZt_h : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxHalf4D M₀)
      (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U) = (1 + θ_h) * Z_h₀ := by
    unfold dressedPartition4D
    have hpt : ∀ U, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + R_tot_h U') U =
        (1 + θ_h) * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kh₀ U := fun U ↦ by
      unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_h, Kh₀]
      have hexp : T.c_rect * symanzikRectAction4D T.s_plaq U +
          (localPatchAction4D T.Φ_loc U + (T.R_wrap_h U + Real.log (1 + θ_h))) =
          (T.c_rect * symanzikRectAction4D T.s_plaq U +
            (localPatchAction4D T.Φ_loc U + T.R_wrap_h U)) + Real.log (1 + θ_h) := by ring
      rw [hexp, Real.exp_add, Real.exp_log h1θh_pos]; ring
    simp_rw [hpt]; exact MeasureTheory.integral_const_mul (1 + θ_h) _
  have hZt_f : dressedPartition4D G T.s_plaq T.β_eff T.c_rect (boxFull4D M₀)
      (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) = (1 + θ_f) * Z_f₀ := by
    unfold dressedPartition4D
    have hpt : ∀ V, dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + R_tot_f V') V =
        (1 + θ_f) * dressedBoltzmann4D T.s_plaq T.β_eff T.c_rect Kf₀ V := fun V ↦ by
      unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_f, Kf₀]
      have hexp : T.c_rect * symanzikRectAction4D T.s_plaq V +
          (localPatchAction4D T.Φ_loc V + (T.R_wrap_f V + Real.log (1 + θ_f))) =
          (T.c_rect * symanzikRectAction4D T.s_plaq V +
            (localPatchAction4D T.Φ_loc V + T.R_wrap_f V)) + Real.log (1 + θ_f) := by ring
      rw [hexp, Real.exp_add, Real.exp_log h1θf_pos]; ring
    simp_rw [hpt]; exact MeasureTheory.integral_const_mul (1 + θ_f) _
  have hdef_eq : GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
      dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
        (fun U ↦ localPatchAction4D T.Φ_loc U + R_tot_h U)
        (fun V ↦ localPatchAction4D T.Φ_loc V + R_tot_f V) := by
    unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.pairDefect
      dressedSwapDefect4D
    rw [hPh_int, hPf_int, hZt_h, hZt_f,
      Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
      Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne',
      Real.log_pow]
    push_cast; ring
  rw [hdef_eq]
  exact (dressedSwapDefect4D_add_wrap_le (L := M₀) T.hs_cont T.β_eff T.c_rect
    (continuous_localPatchAction4D T.hΦ_cont) (T.hR_h_cont.add continuous_const)
    (continuous_localPatchAction4D T.hΦ_cont) (T.hR_f_cont.add continuous_const)
    hRh_bd hRf_bd).trans (by norm_num)

/-- **KHIC4e (`faithfulFormB_of_generalRangeExit_and_knabe_gap`):**
    Welds general-`B_Φ` range-`r₀` (`r₀ = sharpReblockPatchRadius = 417` or any `2 ≤ r₀`)
    coupled `L¹` exit decompositions `T_exit : ℕ → CoupledL1SchurTheory G r₀ M₀` with a single
    finite-`m_patch⁴`-patch frozen-boundary heat-bath Poincaré bound
    `Γ_m > 4 * r₀ * (4 * (r₀ + 1) ^ 8) / m_patch` (`r₀ < m_patch ≤ M₀`), yielding
    `|dressedSwapDefect4D| ≤ 1 / 160`, `theoryDefect ≤ 1 / 80`, and `[SimplyConnectedSpace G]` +
    `F : FaithfulGaugeCarrier G d` Form B (`swapDefect4D ≤ 1 / 80`, `cubicDefect ≤ 1 / 120`, and
    `UnboundedCold`). -/
theorem faithfulFormB_of_generalRangeExit_and_knabe_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ m_patch M₀ : ℕ} [NeZero M₀] (hr₀ : 2 ≤ r₀)
    (hrm : r₀ < m_patch) (hmM₀ : m_patch ≤ M₀)
    {B_Φ Γ_m : ℝ} (_hBΦ : 0 ≤ B_Φ)
    (hγ₀_pos : 0 < Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (T_exit : ℕ → CoupledL1SchurTheory G r₀ M₀)
    (hT_side : ∀ m : ℕ, (T_exit m).sideTheory =
      GradedBridgeReduction4D.blockAlong G (continuous_charPlaq G F.rep) (as m)
        (GradedBridgeReduction4D.wilsonTheory G (continuous_charPlaq G F.rep)
          (faithfulTwoLoopBetaSchedule F β_cross δβ m)))
    (hT_splaq : ∀ m : ℕ, (T_exit m).s_plaq = F.wilsonPlaq)
    (hΦ_bd : ∀ (m : ℕ) (p : PatchLinkIdx r₀ → G), |(T_exit m).Φ_loc p| ≤ B_Φ)
    (hRw_h_bd : ∀ (m : ℕ) (U : Link4D (boxHalf4D M₀) → G),
      |(T_exit m).R_wrap_h U| ≤ 1 / 2560)
    (hRw_f_bd : ∀ (m : ℕ) (V : Link4D (boxFull4D M₀) → G),
      |(T_exit m).R_wrap_f V| ≤ 1 / 1280)
    (hElf_h_l1 : ∀ m : ℕ,
      ∫ U, |(T_exit m).E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        (1 / 5120 : ℝ) * ((T_exit m).z_half *
          dressedPartition4D G (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxHalf4D M₀)
            (fun U' ↦ localPatchAction4D (T_exit m).Φ_loc U' + (T_exit m).R_wrap_h U')))
    (hElf_f_l1 : ∀ m : ℕ,
      ∫ V, |(T_exit m).E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
        (1 / 2560 : ℝ) * ((T_exit m).z_half ^ 2 *
          dressedPartition4D G (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect
            (boxFull4D M₀)
            (fun V' ↦ localPatchAction4D (T_exit m).Φ_loc V' + (T_exit m).R_wrap_f V')))
    (hlen_exit : ∀ m : ℕ,
      500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
        Real.log (Real.exp 1 +
          (r₀ : ℝ) * (6 * (d : ℝ) * |(T_exit m).β_eff| +
            12 * (d : ℝ) * |(T_exit m).c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ))
    (hpatch_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxHalf4D M₀)) (ω : Link4D (boxHalf4D M₀) → G)
        {g : (dressedCubePatch4D m_patch x₀ → G) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar G)
            (fun σ : dressedCubePatch4D m_patch x₀ → G ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G)
            (fun σ : dressedCubePatch4D m_patch x₀ → G ↦
              dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g)
    (hpatch_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ (x₀ : Site4D (boxFull4D M₀)) (ω : Link4D (boxFull4D M₀) → G)
        {g : (dressedCubePatch4D m_patch x₀ → G) → ℝ} {Kg : ℝ},
        Measure.Obs g Kg →
        Γ_m * gibbsVar (probHaar G)
            (fun σ : dressedCubePatch4D m_patch x₀ → G ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g ≤
          heatBathDirichlet (probHaar G)
            (fun σ : dressedCubePatch4D m_patch x₀ → G ↦
              dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ (T_exit m).s_plaq
                (T_exit m).β_eff (T_exit m).c_rect (T_exit m).Φ_loc τ u (patchUpdate ω σ)) g) :
    let γ₀ := Γ_m - 4 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) / (m_patch : ℝ)
    0 < γ₀ ∧
    (∀ m : ℕ,
      |dressedSwapDefect4D G (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect M₀
        (localPatchAction4D (T_exit m).Φ_loc) (localPatchAction4D (T_exit m).Φ_loc)| ≤ 1 / 160 ∧
      GradedBridgeReduction4D.theoryDefect G (T_exit m).sideTheory M₀ ≤ 1 / 80) ∧
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < killingRatio L ∧
    (∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  intro γ₀
  have : ∀ ρ : Fin 4, NeZero (boxHalf4D M₀ ρ) := fun ρ ↦
    Fin.cases inferInstance
      (fun i ↦ by fin_cases i <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩) ρ
  have : ∀ ρ : Fin 4, NeZero (boxFull4D M₀ ρ) := fun ρ ↦ by
    fin_cases ρ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  have hm_half : ∀ ρ : Fin 4, m_patch ≤ boxHalf4D M₀ ρ := fun ρ ↦ by
    fin_cases ρ <;> simp [boxHalf4D] <;> omega
  have hm_full : ∀ ρ : Fin 4, m_patch ≤ boxFull4D M₀ ρ := fun ρ ↦ by
    fin_cases ρ <;> simp [boxFull4D] <;> omega
  have hgsc := simplyConnected_lie_and_dobrushin_ground G L F
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F
    (hℓ := zero_lt_one) hM₀_pos hβc hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F β_cross δβ m := hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F β_cross δβ) atTop atTop :=
    hasymp.2.2.1
  let hs_cont := continuous_charPlaq G F.rep
  have hexit_cold : ∀ m : ℕ,
      |dressedSwapDefect4D G (T_exit m).s_plaq (T_exit m).β_eff (T_exit m).c_rect M₀
        (localPatchAction4D (T_exit m).Φ_loc) (localPatchAction4D (T_exit m).Φ_loc)| ≤ 1 / 160 ∧
      GradedBridgeReduction4D.theoryDefect G (T_exit m).sideTheory M₀ ≤ 1 / 80 := by
    intro m
    have hs_conj_m : ∀ h x : G, (T_exit m).s_plaq (h * x * h⁻¹) = (T_exit m).s_plaq x := by
      rw [hT_splaq m]; exact fun h x ↦ charPlaq_conj G F.rep h x
    have hb_m : ∀ g : G, |(T_exit m).s_plaq g| ≤ (d : ℝ) := by
      rw [hT_splaq m]; exact fun g ↦ abs_charPlaq_le_dim G F.rep g
    have hdressed := dressedCutMid_lazyHeatBath_cold_of_gap (L := M₀) hr₀
      (T_exit m).hs_cont hs_conj_m hb_m
      (T_exit m).β_eff (T_exit m).c_rect (T_exit m).hΦ_cont (T_exit m).hΦ_gi
      (hΦ_bd m) hγ₀_pos.le (hlen_exit m) (hgap_exit m)
      (fun τ hτ u hu {f Kf} hf _ ↦
        knabe_dressedCutMid_poincare_of_patch_gap hr₀ hrm hm_half
          (T_exit m).hs_cont hb_m (T_exit m).β_eff (T_exit m).c_rect
          (T_exit m).hΦ_cont (hΦ_bd m) τ u (hpatch_half m τ hτ u hu) hγ₀_pos hf)
      (fun τ hτ u hu {f Kf} hf _ ↦
        knabe_dressedCutMid_poincare_of_patch_gap hr₀ hrm hm_full
          (T_exit m).hs_cont hb_m (T_exit m).β_eff (T_exit m).c_rect
          (T_exit m).hΦ_cont (hΦ_bd m) τ u (hpatch_full m τ hτ u hu) hγ₀_pos hf)
    have hclose := khic_generalRange_defect_close_to_dressed (T_exit m)
      (hRw_h_bd m) (hRw_f_bd m) (hElf_h_l1 m) (hElf_f_l1 m)
    exact ⟨hdressed, by linarith [(abs_le.mp hclose).2, (abs_le.mp hdressed).2]⟩
  have hcold_rung : ∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := by
    intro m
    have : NeZero (2 ^ (as m).length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have hside_eq : 2 ^ (as m).length * M₀ = dyadicConfBase M₀ m := by
      rw [has_len m]; rfl
    have hw_eq := theoryDefect_wilsonTheory G hs_cont (hsched_pos m).le
      (2 ^ (as m).length * M₀)
    have hb_eq := theoryDefect_blockAlong G hs_cont (as m)
      (wilsonTheory G hs_cont (faithfulTwoLoopBetaSchedule F β_cross δβ m)) M₀
    have hsw_bar : swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
      change swapDefect4D G (charPlaq G F.rep)
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80
      rw [← hside_eq, ← hw_eq, ← hb_eq, ← hT_side m]
      exact (hexit_cold m).2
    have hcub_bar : cubicDefect G F.rep
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120 :=
      (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep (hsched_pos m).le
        (dyadicConfBase_pos hM₀_pos m) hsw_bar).1
    exact ⟨hsw_bar, hcub_bar⟩
  refine ⟨hγ₀_pos, hexit_cold, hgsc.1, hgsc.2.1, hcold_rung, fun B ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hsched_top.eventually_ge_atTop B).exists
  exact ⟨faithfulTwoLoopBetaSchedule F β_cross δβ m, hm, dyadicConfBase M₀ m,
    dyadicConfBase_pos hM₀_pos m, (hcold_rung m).1⟩

end
end KHIC4Scope

end Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
