/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-!
# Static far-outside mixing reductions for the swap defect (`SFMB1`–`SFMB4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 66
(staked at `e0037ab93b`, before any file of this module existed in `LEAN/`).

## What this file proves

1. **`SFMB1`** (`cutPlaqMeanDiff4D`, `card_cutPlaquettes4D_half_le_24_L3`,
   `swapDefect4D_le_48_beta_L3_of_cutDiff`, `swapDefect4D_coldBox_of_cutDiff_bar`):
   for every compact group `G`, every continuous bounded plaquette function `s`, `2 ≤ L` and
   `0 ≤ β`: if for every cut strength `τ ∈ [0, 1]` and every cut plaquette of the half box the
   mean of that plaquette under `cutOpenedBoltzmann4D` differs between the half box
   `boxHalf4D L` and the full box `boxFull4D L` by at most `η`, then
   `swapDefect4D G s β L ≤ 48 * β * L ^ 3 * η`. With `η ≤ 1 / (3840 * β * L ^ 3)` this is the
   cold box `swapDefect4D G s β L ≤ 1 / 80`. The proof differentiates
   `2 * log Z_half - log Z_full` in the cut strength, uses the mean value theorem, the value `0`
   at `τ = 0` (`cutOpened_swapDefect_eq_zero`) and a shift by `L` in the full box.
2. **`SFMB2`** (`cutOpenedPlaqCollar4D`, `cutOpenedBoltzmann4D_markov_collar_and_tower`,
   `coverMapHalfOfFull4D`, `dlr_twoBox_localCondExp_ident_of_collar_equiv`):
   the weight `cutOpenedBoltzmann4D` factors over the plaquettes that touch a link region `R`;
   the conditional expectation `condExpSub` over `R` sees only that collar; the tower identity
   `E[condExpSub R f] = E[f]`; and the conditional expectations in the two boxes agree whenever
   the two collars are matched by a bijection of the regions.
3. **`SFMB3`** (`static_oscillation_expect_diff_le`, `typicalOutside_static_osc_expect_diff_le`,
   `propB_swapDefect4D_le_of_farOutside_osc`,
   `propBPrime_swapDefect4D_le_of_typicalOutside_osc`):
   if the conditional expectations of the cut plaquette in the two boxes lie in one interval of
   width `Ω` for every outside configuration, then `swapDefect4D G s β L ≤ 48 * β * L ^ 3 * Ω`;
   the same with a good set of outside configurations in each box and each box's own probability
   `p_bad` of its bad set: `swapDefect4D G s β L ≤ 48 * β * L ^ 3 * (Ω_G + 4 * b * p_bad)`.
4. **`SFMB4`** (`marginal_bar_maxwell_obstruction_vs_massive_unboundedCold`,
   `nonlocalDet_breaks_dlr_localCollar_foil`, `propB_group_universal_su2_su3_instantiation`,
   `propBPrime_peierls_badOutside_weld`):
   if for every `β ≥ β₀` the defect is at most `48 * β * L ^ 3 * (C * exp (-m * L))` for all
   `L ≥ 2`, then `UnboundedCold (swapDefect4D G s)`; a floor `A_inf ≤ swapDefect4D G s β L`
   forces `Ω ≥ 80 * A_inf / (3840 * β * L ^ 3)` (arithmetic); a two-point example in which a
   weight that is not a product over a collar gives two different conditional expectations;
   the instances `SU2Group` and `SUNGroup 3`; and the weld of exponentially small `Ω_G` and
   `p_bad` into `swapDefect4D G s β L ≤ 1 / 80` for all large `L` at one fixed `β`.

## Attribution (`W = 0` on classical tools)

Conditional expectations of Gibbs weights (Dobrushin, Lanford, Ruelle), the mean value theorem
on an interpolation in one coupling, and the comparison of an exponential with a power are
classical.

## What this file does not prove

* The hypotheses of `SFMB1`, `SFMB3` and `SFMB4` are not proved here for Wilson's measure at any
  coupling: no bound on the difference of the cut plaquette's mean between the two boxes, no
  bound on the oscillation of its conditional expectation given the far outside, and no bound on
  the probability of a bad outside set. The theorems are reductions; they contain no mixing
  mechanism.
* `(UNB)` is not proved. `UnboundedCold (swapDefect4D G s)` appears only as the conclusion of
  a theorem whose hypothesis is an exponential bound on the defect at every large coupling.
* The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.StaticFarOutsideMixingAndPropBColdBox4D

section SFMB1Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D

noncomputable section

/-! ## Section 1 (`SFMB1`): Exact `(C3)` Single-Coupling Cut-Derivative Bound
    `swapDefect4D G s β L ≤ 48 * β * L³ * η` & Exact `1 / (3840 * β * L³)` Cold-Box Bar -/

private lemma sfmb_plaq_obs {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (p : Plaquette4D N) :
    Measure.Obs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) b := by
  refine ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun U ↦ hb _⟩

private lemma sfmb_exp_tilt_weight {S : Type*}
    {G : Type*} [MeasurableSpace G]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (t : ℝ) :
    Measure.Weight (fun ω ↦ Real.exp (S₀ ω + t * R ω))
      (Real.exp (-(K₀ + |t| * KR))) (Real.exp (K₀ + |t| * KR)) := by
  refine ⟨Real.continuous_exp.measurable.comp (hS₀.meas.add (measurable_const.mul hR.meas)),
    Real.exp_pos _, fun ω ↦ Real.exp_le_exp.mpr ?_, fun ω ↦ Real.exp_le_exp.mpr ?_⟩
  · have h1 := (abs_le.mp (hS₀.bd ω)).1
    have h2 : -(|t| * KR) ≤ t * R ω := by
      have ha : |t * R ω| ≤ |t| * KR := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t)
      exact (abs_le.mp ha).1
    linarith
  · have h1 := (abs_le.mp (hS₀.bd ω)).2
    have h2 : t * R ω ≤ |t| * KR := by
      have ha : |t * R ω| ≤ |t| * KR := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t)
      exact (abs_le.mp ha).2
    linarith

private lemma sfmb_hasDerivAt_log_exp_tilt {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (∫ ω, Real.exp (S₀ ω + t * R ω) ∂(Measure.conf μ)))
      (Measure.gibbs μ (fun ω ↦ Real.exp (S₀ ω + t₀ * R ω)) R) t₀ := by
  classical
  have hKR_nn : 0 ≤ KR := (abs_nonneg _).trans (hR.bd (fun _ ↦ Classical.arbitrary G))
  set M_exp : ℝ := K₀ + (|t₀| + 1) * KR
  have h_meas : ∀ t : ℝ,
      AEStronglyMeasurable (fun ω : S → G ↦ Real.exp (S₀ ω + t * R ω)) (Measure.conf μ) :=
    fun t ↦ (Real.continuous_exp.measurable.comp
      (hS₀.meas.add (measurable_const.mul hR.meas))).aestronglyMeasurable
  have hW₀ := sfmb_exp_tilt_weight hS₀ hR t₀
  have h_int0 : Integrable (fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω)) (Measure.conf μ) :=
    Measure.integrable_W (μ := μ) hW₀
  have h_meas' : AEStronglyMeasurable
      (fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω) * R ω) (Measure.conf μ) :=
    (hW₀.meas.mul hR.meas).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S₀ ω + t * R ω) * R ω‖ ≤ Real.exp M_exp * KR := by
    refine Filter.Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (S₀ ω + t * R ω) ≤ Real.exp M_exp := by
      apply Real.exp_le_exp.mpr
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t * R ω ≤ (|t₀| + 1) * KR := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul ht1 (hR.bd ω) (abs_nonneg _) (by positivity))
      dsimp only [M_exp]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp (hR.bd ω) (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S₀ ω + τ * R ω))
        (Real.exp (S₀ ω + t * R ω) * R ω) t := by
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S₀ ω + τ * R ω) (R ω) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (R ω)).const_add (S₀ ω)
    exact hlin.exp
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall h_meas) h_int0 h_meas'
    h_bound (integrable_const (Real.exp M_exp * KR)) h_diff).2
  have hZpos := Measure.integral_W_pos (μ := μ) hW₀
  have hlog := hd_int.log hZpos.ne'
  exact hlog

private def sfmbSplitPlaqEquiv (L : ℕ) [NeZero L] :
    Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) ≃ Plaquette4D (boxFull4D L) :=
  (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L))
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }).symm.trans
    ((splitSiteEquiv L).prodCongr (Equiv.refl _))

/-- **SFMB1a (`cutPlaqMeanDiff4D`):**
    Single-plaquette expectation difference at cut strength `τ ∈ [0, 1]` between the half box
    `boxHalf4D L = L × (2L)³` and the full box `boxFull4D L = (2L)⁴` at cut plaquette `p`
    (`embedSite0 L` lift). -/
def cutPlaqMeanDiff4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) [NeZero L] (s : G → ℝ) (β τ : ℝ) (p : Plaquette4D (boxHalf4D L)) : ℝ :=
  |Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
      (fun U ↦ s (plaquetteHolonomy4D U p)) -
    Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
      (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))|

/-- **SFMB1b (`card_cutPlaquettes4D_half_le_24_L3`):**
    The half-box temporal cut `cutPlaquettes4D (boxHalf4D L) L` carries at most `24 * L ^ 3`
    plaquettes (`3` time-like directions × `(2L)³ = 8 L³` spatial sites). -/
theorem card_cutPlaquettes4D_half_le_24_L3 (L : ℕ) [NeZero L] :
    (cutPlaquettes4D (boxHalf4D L) L).card ≤ 24 * L ^ 3 := by
  let f : (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3 →
      Plaquette4D (boxHalf4D L) := fun q ↦
    let x : Site4D (boxHalf4D L) :=
      Fin.cases (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.1 i)
    let pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
      ⟨(0, q.2.succ), Fin.succ_pos q.2⟩
    (x, pq)
  have hsub : cutPlaquettes4D (boxHalf4D L) L ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨hmod, hp0⟩ := of_decide_eq_true (Finset.mem_filter.mp hp).2
    have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
    have hy_eq : (p.1 0).val = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt] at hmod; exact hmod
    have hp2_ne : p.2.1.2 ≠ 0 := by have := p.2.2; omega
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
    refine Finset.mem_image.mpr ⟨(fun i ↦ p.1 i.succ, j), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ (Subtype.ext (Prod.ext hp0.symm hj))
    funext ρ
    refine Fin.cases ?_ (fun _ ↦ rfl) ρ
    change (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) = p.1 0
    rw [← hy_eq, ZMod.natCast_zmod_val]
  calc (cutPlaquettes4D (boxHalf4D L) L).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3)).card :=
        Finset.card_image_le
    _ = 24 * L ^ 3 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three,
            ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
        dsimp [boxHalf4D]
        ring

/-- **SFMB1c (`swapDefect4D_le_48_beta_L3_of_cutDiff` — `Reading Log §62.13` `(C3)`):**
    For EVERY compact topological group `G`, EVERY continuous `s : G → ℝ` (`|s| ≤ b`), EVERY
    `2 ≤ L`, and EVERY `0 ≤ β`: if every cut plaquette `p ∈ cutPlaquettes4D (boxHalf4D L) L` and
    every cut strength `τ ∈ [0, 1]` satisfies `cutPlaqMeanDiff4D G L s β τ p ≤ η` (`0 ≤ η`), then
    **`swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * η`**. -/
theorem swapDefect4D_le_48_beta_L3_of_cutDiff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L, cutPlaqMeanDiff4D G L s β τ p ≤ η) :
    swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * η := by
  have : NeZero L := ⟨by omega⟩
  have hL_pos : 0 < L := by omega
  let K_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)
  let B_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ !isCutPlaq4D L p),
      s (plaquetteHolonomy4D U p)
  have hact_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : ℝ) (U : Link4D N → G),
      (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)) =
        B_act N U + τ * K_act N U := by
    intro N _ τ U
    dsimp only [B_act, K_act]
    have hB : (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ !isCutPlaq4D L p),
        s (plaquetteHolonomy4D U p)) =
        ∑ p : Plaquette4D N,
          if isCutPlaq4D L p = true then 0 else s (plaquetteHolonomy4D U p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases isCutPlaq4D L p <;> simp
    have hK : (∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)) =
        ∑ p : Plaquette4D N,
          if isCutPlaq4D L p = true then s (plaquetteHolonomy4D U p) else 0 := by
      rw [cutPlaquettes4D, Finset.sum_filter]
    rw [hB, hK, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold cutMidPlaqCoupling
    by_cases hc : isCutPlaq4D L p = true
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; ring
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; split_ifs <;> ring
  have hobs_B : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], ∃ KB, Measure.Obs (B_act N) KB := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ sfmb_plaq_obs hs hb p)⟩
  have hobs_K : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], ∃ KK, Measure.Obs (K_act N) KK := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ sfmb_plaq_obs hs hb p)⟩
  obtain ⟨KBh, hKBh⟩ := hobs_B (boxHalf4D L)
  obtain ⟨KBf, hKBf⟩ := hobs_B (boxFull4D L)
  obtain ⟨KKh, hKKh⟩ := hobs_K (boxHalf4D L)
  obtain ⟨KKf, hKKf⟩ := hobs_K (boxFull4D L)
  let Z_h : ℝ → ℝ := fun τ ↦
    ∫ U, Real.exp (B_act (boxHalf4D L) U + τ * K_act (boxHalf4D L) U) ∂(Measure.conf (probHaar G))
  let Z_f : ℝ → ℝ := fun τ ↦
    ∫ V, Real.exp (B_act (boxFull4D L) V + τ * K_act (boxFull4D L) V) ∂(Measure.conf (probHaar G))
  have hw_h : ∀ τ : ℝ, (fun U ↦ Real.exp (B_act (boxHalf4D L) U + τ * K_act (boxHalf4D L) U)) =
      cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ := fun τ ↦ by
    funext U; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D; rw [hact_eq]
  have hw_f : ∀ τ : ℝ, (fun V ↦ Real.exp (B_act (boxFull4D L) V + τ * K_act (boxFull4D L) V)) =
      cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ := fun τ ↦ by
    funext V; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D; rw [hact_eq]
  let g_τ : ℝ → ℝ := fun τ ↦ 2 * Real.log (Z_h τ) - Real.log (Z_f τ)
  let g_τ' : ℝ → ℝ := fun τ ↦
    2 * Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
          (K_act (boxHalf4D L)) -
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
          (K_act (boxFull4D L))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g_τ (g_τ' τ) τ := fun τ ↦ by
    have hd_h := sfmb_hasDerivAt_log_exp_tilt (probHaar G) hKBh hKKh τ
    have hd_f := sfmb_hasDerivAt_log_exp_tilt (probHaar G) hKBf hKKf τ
    rw [hw_h τ] at hd_h; rw [hw_f τ] at hd_f
    exact (hd_h.const_mul 2).sub hd_f
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := exists_hasDerivAt_eq_slope g_τ g_τ' zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hτ₀_eq
  have hg0 : g_τ 0 = 0 := by
    dsimp only [g_τ, Z_h, Z_f]; rw [hw_h 0, hw_f 0]
    exact cutOpened_swapDefect_eq_zero G L hs hb β
  have hg1 : g_τ 1 = swapDefect4D G s β L := by
    dsimp only [g_τ, Z_h, Z_f]; rw [hw_h 1, hw_f 1, swapDefect4D_of_nonneg G s hβ hL_pos]
    have hW1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        cutOpenedBoltzmann4D (N := N) L s β 1 = wilsonBoltzmann4D s β := fun N _ ↦ by
      funext U; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutMidPlaqCoupling
        wilsonBoltzmann4D wilsonAction4D
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
    unfold wilsonPartition4D; rw [hW1 (boxHalf4D L), hW1 (boxFull4D L)]
    rfl
  -- Fold `K_act (boxFull4D L)` onto `2 * ∑_{p ∈ cut_half} E[s(V_{embed0 p})]` via `+L` shift:
  have hWh := sfmb_exp_tilt_weight hKBh hKKh τ₀; rw [hw_h τ₀] at hWh
  have hWf := sfmb_exp_tilt_weight hKBf hKKf τ₀; rw [hw_f τ₀] at hWf
  let vL : Site4D (boxFull4D L) := Fin.cases ((L : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hvL0 : (vL 0).val = L := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
  have hWf_vL : ∀ V : Link4D (boxFull4D L) → G,
      cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ (shiftConfig vL V) =
        cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ V := by
    intro V; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D; congr 1
    rw [← Equiv.sum_comp ((Equiv.addRight vL).prodCongr (Equiv.refl _))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change cutMidPlaqCoupling L β τ₀ 1 (q.1 + vL, q.2) *
        s (plaquetteHolonomy4D (shiftConfig vL V) (q.1 + vL, q.2)) = _
    rw [plaquetteHolonomy4D_shiftConfig]; congr 1
    unfold cutMidPlaqCoupling isCutPlaq4D isMidSlabPlaq4D; dsimp only
    have hmod_vL : ((q.1 + vL) 0).val % L = (q.1 0).val % L := by
      change (q.1 0 + vL 0).val % L = (q.1 0).val % L
      rw [ZMod.val_add, hvL0]
      change ((q.1 0).val + L) % (2 * L) % L = (q.1 0).val % L
      have hq_lt : (q.1 0).val < 2 * L := ZMod.val_lt (q.1 0)
      rcases Nat.lt_or_ge ((q.1 0).val + L) (2 * L) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right]
      · have hsub : ((q.1 0).val + L) % (2 * L) = (q.1 0).val - L := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega : L ≤ (q.1 0).val),
          Nat.mod_eq_of_lt (by omega)]
    rw [hmod_vL]
  have hemb0_add_vL : ∀ y : Site4D (boxHalf4D L), embedSite0 L y + vL = embedSite1 L y := by
    intro y; funext ρ
    refine Fin.cases ?_ (fun i ↦ by change y i.succ + 0 = y i.succ; exact add_zero _) ρ
    change embedSite0 L y 0 + vL 0 = embedSite1 L y 0
    apply ZMod.val_injective
    have hy : (y 0).val < L := ZMod.val_lt (y 0)
    have hlt2L : (embedSite0 L y 0).val + L < 2 * L := by
      rw [embedSite0_val_zero]; omega
    rw [ZMod.val_add, hvL0, embedSite0_val_zero, embedSite1_val_zero]
    have h2L : boxFull4D L 0 = 2 * L := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hshift_eq : ∀ p : Plaquette4D (boxHalf4D L),
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) =
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
    intro p
    have hmp := measurePreserving_shiftConfig (G := G) (N := boxFull4D L) vL
    have hnum : ∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ V *
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)) ∂(linkHaar4D G (boxFull4D L)) =
        ∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ V *
          s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) ∂(linkHaar4D G (boxFull4D L)) := by
      rw [← hmp.integral_comp' (fun V ↦ cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ V *
        s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)))]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only
      rw [hWf_vL V, ← hemb0_add_vL p.1, plaquetteHolonomy4D_shiftConfig]
    unfold Measure.gibbs
    congr 1
  have hKh_eq : Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
        (K_act (boxHalf4D L)) =
      β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
          (fun U ↦ s (plaquetteHolonomy4D U p)) := by
    dsimp only [K_act]
    rw [gibbs_smul β _ _, gibbs_finset_sum _ hWh fun p _ ↦ sfmb_plaq_obs hs hb p]
  have hKf_eq : Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
        (K_act (boxFull4D L)) =
      2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
    have hK_split : K_act (boxFull4D L) = fun V ↦ β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        (s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) := by
      funext V; dsimp only [K_act]; congr 1
      rw [cutPlaquettes4D, cutPlaquettes4D, Finset.sum_filter,
        ← Equiv.sum_comp (sfmbSplitPlaqEquiv L), Fintype.sum_sum_type,
        ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (if isCutPlaq4D L (embedSite0 L p.1, p.2) then
            s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) else 0) +
          (if isCutPlaq4D L (embedSite1 L p.1, p.2) then
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)) else 0) = _
      have he0 : isCutPlaq4D L (embedSite0 L p.1, p.2) = isCutPlaq4D L p := by
        unfold isCutPlaq4D; dsimp only; rw [embedSite0_val_zero]
      have he1 : isCutPlaq4D L (embedSite1 L p.1, p.2) = isCutPlaq4D L p := by
        unfold isCutPlaq4D; dsimp only; rw [embedSite1_val_zero, Nat.add_mod_right]
      rw [he0, he1]; cases isCutPlaq4D L p <;> simp
    rw [hK_split, gibbs_smul β _ _,
      gibbs_finset_sum _ hWf fun p _ ↦ obs_add (sfmb_plaq_obs hs hb _) (sfmb_plaq_obs hs hb _)]
    have hsum2 : (∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)))) =
        2 * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [gibbs_add hWf (sfmb_plaq_obs hs hb _) (sfmb_plaq_obs hs hb _), hshift_eq p]; ring
    rw [hsum2]; ring
  have hdef : swapDefect4D G s β L =
      2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        (Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
            (fun U ↦ s (plaquetteHolonomy4D U p)) -
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))) := by
    have h1 : swapDefect4D G s β L = g_τ' τ₀ := by linarith
    rw [h1]; dsimp only [g_τ']; rw [hKh_eq, hKf_eq, Finset.sum_sub_distrib]; ring
  rw [hdef]
  have hsum_le : (∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      (Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
          (fun U ↦ s (plaquetteHolonomy4D U p)) -
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))))) ≤
      (24 * (L : ℝ) ^ 3) * η := by
    calc (∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          (Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
              (fun U ↦ s (plaquetteHolonomy4D U p)) -
            Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
              (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))))
        ≤ ∑ _p ∈ cutPlaquettes4D (boxHalf4D L) L, η := Finset.sum_le_sum fun p hp ↦
            (le_abs_self _).trans (hdiff τ₀ ⟨hτ₀_mem.1.le, hτ₀_mem.2.le⟩ p hp)
      _ = ((cutPlaquettes4D (boxHalf4D L) L).card : ℝ) * η := by simp
      _ ≤ (24 * (L : ℝ) ^ 3) * η := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_cutPlaquettes4D_half_le_24_L3 L) hη
  have h2β : 0 ≤ 2 * β := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le h2β
  linarith

/-- **SFMB1d (`swapDefect4D_coldBox_of_cutDiff_bar`):**
    Exact `1 / (3840 * β * L³)` cold-box discharge from `SFMB1c`:
    for `0 < β`, `2 ≤ L`, if `cutPlaqMeanDiff4D G L s β τ p ≤ 1 / (3840 * β * L³)` across
    `τ ∈ [0, 1]` and `p ∈ cutPlaquettes4D (boxHalf4D L) L`, then
    **`swapDefect4D G s β L ≤ 1 / 80`**. -/
theorem swapDefect4D_coldBox_of_cutDiff_bar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β : ℝ} (hβ : 0 < β)
    (hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        cutPlaqMeanDiff4D G L s β τ p ≤ 1 / (3840 * β * (L : ℝ) ^ 3)) :
    swapDefect4D G s β L ≤ 1 / 80 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hη_nn : 0 ≤ 1 / (3840 * β * (L : ℝ) ^ 3) := by positivity
  have hle := swapDefect4D_le_48_beta_L3_of_cutDiff hL hs hb hβ.le hη_nn hdiff
  have hcancel : 48 * β * (L : ℝ) ^ 3 * (1 / (3840 * β * (L : ℝ) ^ 3)) = 1 / 80 := by
    field_simp [hβ.ne', hL_pos.ne']; norm_num
  linarith

end

end SFMB1Scope

section SFMB2Scope

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 2 (`SFMB2`): Exact `1`-Plaquette Markov Collar Factorization, DLR Tower,
    `2-to-1` Covering Map, & Two-Box Local Conditional Expectation Identification -/

/-- **SFMB2a (`cutOpenedPlaqCollar4D`):**
    The exact distance-`1` plaquette collar of any link region `R : Finset (Link4D N)`:
    every plaquette sharing at least one of its four boundary links with `R`. -/
def cutOpenedPlaqCollar4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (R : Finset (Link4D N)) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p : Plaquette4D N ↦
    (p.1, p.2.1.1) ∈ R ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ R ∨
    (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ R ∨ (p.1, p.2.1.2) ∈ R

/-- **SFMB2b (`cutOpenedBoltzmann4D_markov_collar_and_tower`):**
    On ANY 4D torus `N`, ANY compact group `G`, continuous `s` (`|s| ≤ b`), `L, β, τ`, and ANY
    link region `R : Finset (Link4D N)`:
    1. **Exact `1`-plaquette Markov collar factorization:** Updating `R` by `σ : R → G` factors
       `cutOpenedBoltzmann4D L s β τ (patchUpdate U σ)` into the local collar Boltzmann factor over
       `cutOpenedPlaqCollar4D R` times an exterior factor independent of `σ`;
    2. **Exact exterior cancellation in `condExpSub`:**
       `condExpSub (probHaar G) (cutOpenedBoltzmann4D L s β τ) R f U` equals `condExpSub` under
       the local collar weight `exp(∑_{p ∈ cutOpenedPlaqCollar4D R} c_p s(U_p))` alone;
    3. **Exact DLR tower identity:** For every bounded measurable `f` (`Measure.Obs f Kf`),
       `Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D L s β τ)
         (condExpSub (probHaar G) (cutOpenedBoltzmann4D L s β τ) R f) =
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D L s β τ) f`. -/
theorem cutOpenedBoltzmann4D_markov_collar_and_tower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ : ℝ) (R : Finset (Link4D N)) :
    (∀ (U : Link4D N → G) (σ : R → G),
      cutOpenedBoltzmann4D (N := N) L s β τ (patchUpdate U σ) =
        Real.exp (∑ p ∈ cutOpenedPlaqCollar4D R,
            cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p)) *
          Real.exp (∑ p ∈ (cutOpenedPlaqCollar4D R)ᶜ,
            cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p))) ∧
    (∀ (f : (Link4D N → G) → ℝ) (U : Link4D N → G),
      condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R f U =
        condExpSub (probHaar G)
          (fun V ↦ Real.exp (∑ p ∈ cutOpenedPlaqCollar4D R,
            cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D V p))) R f U) ∧
    (∀ {f : (Link4D N → G) → ℝ} {Kf : ℝ}, Measure.Obs f Kf →
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ)
          (condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R f) =
        Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) f) := by
  classical
  have hfactor : ∀ (U : Link4D N → G) (σ : R → G),
      cutOpenedBoltzmann4D (N := N) L s β τ (patchUpdate U σ) =
        Real.exp (∑ p ∈ cutOpenedPlaqCollar4D R,
            cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p)) *
          Real.exp (∑ p ∈ (cutOpenedPlaqCollar4D R)ᶜ,
            cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)) := by
    intro U σ
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    have hsplit := (Finset.sum_add_sum_compl (cutOpenedPlaqCollar4D R)
      (fun p ↦ cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p))).symm
    have hcomp : (∑ p ∈ (cutOpenedPlaqCollar4D R)ᶜ,
        cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p)) =
        ∑ p ∈ (cutOpenedPlaqCollar4D R)ᶜ,
          cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hnot : ¬ ((p.1, p.2.1.1) ∈ R ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∈ R ∨
          (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∈ R ∨ (p.1, p.2.1.2) ∈ R) := by
        simpa [cutOpenedPlaqCollar4D] using hp
      push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩
      congr 2; unfold plaquetteHolonomy4D patchUpdate; simp only [h1, h2, h3, h4, ↓reduceDIte]
    rw [hsplit, hcomp, Real.exp_add]
  refine ⟨hfactor, fun f U ↦ ?_, fun {f Kf} hf ↦ ?_⟩
  · unfold condExpSub
    set C_ext : ℝ := Real.exp (∑ p ∈ (cutOpenedPlaqCollar4D R)ᶜ,
      cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p))
    have hC_ne : C_ext ≠ 0 := (Real.exp_pos _).ne'
    have hnum : (fun σ : R → G ↦ cutOpenedBoltzmann4D (N := N) L s β τ (patchUpdate U σ) *
          f (patchUpdate U σ)) =
        fun σ : R → G ↦ C_ext * (Real.exp (∑ p ∈ cutOpenedPlaqCollar4D R,
          cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p)) *
            f (patchUpdate U σ)) := funext fun σ ↦ by rw [hfactor U σ]; dsimp [C_ext]; ring
    have hden : (fun σ : R → G ↦ cutOpenedBoltzmann4D (N := N) L s β τ (patchUpdate U σ)) =
        fun σ : R → G ↦ C_ext * Real.exp (∑ p ∈ cutOpenedPlaqCollar4D R,
          cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p)) :=
      funext fun σ ↦ by rw [hfactor U σ]; dsimp [C_ext]; ring
    rw [hnum, hden, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      mul_div_mul_left _ _ hC_ne]
  · -- DLR tower identity via product splitting `R × Rᶜ`:
    set W : (Link4D N → G) → ℝ := cutOpenedBoltzmann4D (N := N) L s β τ
    have hW_cont : Continuous W := by
      unfold W cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
      exact Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p)))
    have hK_act : ∃ KW, ∀ U, |∑ p : Plaquette4D N,
        cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)| ≤ KW := by
      refine ⟨∑ p : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 p| * b, fun U ↦ ?_⟩
      calc |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D U p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 p| * b :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    obtain ⟨KW, hKW⟩ := hK_act
    have hW : Measure.Weight W (Real.exp (-KW)) (Real.exp KW) :=
      ⟨hW_cont.measurable, Real.exp_pos _,
        fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hKW U)).1,
        fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hKW U)).2⟩
    have hmp_joint : Measurable (fun p : (Link4D N → G) × (R → G) ↦ patchUpdate p.1 p.2) := by
      rw [measurable_pi_iff]; intro e; unfold patchUpdate
      by_cases he : e ∈ R
      · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply (⟨e, he⟩ : R)).comp measurable_snd
      · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply e).comp measurable_fst
    have hmp_U : ∀ U : Link4D N → G, Measurable (fun σ : R → G ↦ patchUpdate U σ) :=
      fun U ↦ hmp_joint.comp (measurable_const.prodMk measurable_id)
    have hWR : ∀ U : Link4D N → G,
        Measure.Weight (fun σ : R → G ↦ W (patchUpdate U σ)) (Real.exp (-KW)) (Real.exp KW) :=
      fun U ↦ ⟨hW.meas.comp (hmp_U U), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩
    have hces_obs : Measure.Obs (condExpSub (probHaar G) W R f) Kf := by
      have hjW := hW.meas.comp hmp_joint
      have hjf := hf.meas.comp hmp_joint
      refine ⟨((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable.div
          (hjW.stronglyMeasurable.integral_prod_right').measurable, fun U ↦ ?_⟩
      change |Measure.gibbs (probHaar G) (fun σ : R → G ↦ W (patchUpdate U σ))
          (fun σ : R → G ↦ f (patchUpdate U σ))| ≤ Kf
      exact Measure.abs_gibbs_le (μ := probHaar G) (hWR U)
        ⟨hf.meas.comp (hmp_U U), fun _ ↦ hf.bd _⟩ Kf (fun _ ↦ hf.bd _)
    unfold Measure.gibbs; congr 1
    let Pr : Link4D N → Prop := fun e ↦ e ∈ R
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ G) Pr
    let μR : Measure (Subtype Pr → G) := Measure.conf (probHaar G)
    let μRc : Measure (Subtype (fun e ↦ ¬ Pr e) → G) :=
      @Measure.pi (Subtype (fun e ↦ ¬ Pr e)) (fun _ ↦ G)
        (Subtype.fintype (fun e ↦ ¬ Pr e)) _ (fun _ ↦ probHaar G)
    have : IsProbabilityMeasure μRc :=
      @Measure.pi.instIsProbabilityMeasure (Subtype (fun e ↦ ¬ Pr e)) (fun _ ↦ G)
        (Subtype.fintype (fun e ↦ ¬ Pr e)) _ (fun _ ↦ probHaar G) _
    have hμR_eq : (@Measure.pi (Subtype Pr) (fun _ ↦ G)
        (Subtype.fintype Pr) _ (fun _ ↦ probHaar G)) = μR := by
      unfold μR Measure.conf; congr 1; exact Subsingleton.elim _ _
    have hmp : MeasurePreserving me.symm (μR.prod μRc) (Measure.conf (probHaar G)) := by
      rw [← hμR_eq]
      exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Link4D N ↦ probHaar G) Pr).symm
    let baseCfg : (Subtype (fun e ↦ ¬ Pr e) → G) → (Link4D N → G) :=
      fun η e ↦ if he : e ∈ R then (1 : G) else η ⟨e, he⟩
    have hsymm_eq : ∀ p : (R → G) × (Subtype (fun e ↦ ¬ Pr e) → G),
        me.symm p = patchUpdate (baseCfg p.2) p.1 := by
      rintro ⟨σ, η⟩; funext e
      by_cases he : e ∈ R <;>
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          patchUpdate, baseCfg, Pr, he]
    have h_idem : ∀ (U : Link4D N → G) (σ₁ σ₂ : R → G),
        patchUpdate (patchUpdate U σ₁) σ₂ = patchUpdate U σ₂ := fun U σ₁ σ₂ ↦ by
      funext e; unfold patchUpdate; by_cases he : e ∈ R <;> simp [he]
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      me.symm.measurableEmbedding.integral_map]
    have hintL_p : Integrable (fun p : (R → G) × (Subtype (fun e ↦ ¬ Pr e) → G) ↦
        W (me.symm p) * condExpSub (probHaar G) W R f (me.symm p)) (μR.prod μRc) := by
      change Integrable ((fun U ↦ W U * condExpSub (probHaar G) W R f U) ∘ me.symm) (μR.prod μRc)
      rw [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
      exact Measure.integrable_W_mul (μ := probHaar G) hW hces_obs
    have hintR_p : Integrable (fun p : (R → G) × (Subtype (fun e ↦ ¬ Pr e) → G) ↦
        W (me.symm p) * f (me.symm p)) (μR.prod μRc) := by
      change Integrable ((fun U ↦ W U * f U) ∘ me.symm) (μR.prod μRc)
      rw [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
      exact Measure.integrable_W_mul (μ := probHaar G) hW hf
    rw [MeasureTheory.integral_prod_symm _ hintL_p, MeasureTheory.integral_prod_symm _ hintR_p]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    have hces_const : ∀ σ : R → G,
        condExpSub (probHaar G) W R f (me.symm (σ, η)) =
          condExpSub (probHaar G) W R f (baseCfg η) := fun σ ↦ by
      rw [hsymm_eq (σ, η)]; unfold condExpSub; simp_rw [h_idem (baseCfg η) σ]
    simp_rw [hces_const, hsymm_eq]
    rw [MeasureTheory.integral_mul_const]; unfold condExpSub
    exact mul_div_cancel₀ _ (Measure.integral_W_pos (μ := probHaar G) (hWR (baseCfg η))).ne'

/-- **SFMB2c (`coverMapHalfOfFull4D`):**
    The `2-to-1` covering projection `π : Site4D (boxFull4D L) → Site4D (boxHalf4D L)` reducing
    coordinate `0` modulo `L` and preserving spatial coordinates `1, 2, 3`. -/
def coverMapHalfOfFull4D (L : ℕ) [NeZero L] (x : Site4D (boxFull4D L)) :
    Site4D (boxHalf4D L) :=
  Fin.cases (((x 0).val : ℕ) : ZMod (boxHalf4D L 0)) (fun i ↦ x i.succ)

/-- **SFMB2d (`dlr_twoBox_localCondExp_ident_of_collar_equiv`):**
    Exact two-box identification of the local finite-volume conditional expectation `e_τ(z)`
    (`Reading Log §62.13` `Proposition B` proof step):
    Whenever link regions `R_full` on `boxFull4D L` and `R_half` on `boxHalf4D L` carry a
    bijection `e_R : R_full ≃ R_half` such that for a pair of exterior configurations `(V, U)`,
    updating `R_full` by `σ ∘ e_R` produces identical collar weights and observable value as
    updating `R_half` by `σ`, their conditional expectations coincide identically:
    `condExpSub (probHaar G) (cutOpenedBoltzmann4D ... boxFull4D) R_full f_full V =
     condExpSub (probHaar G) (cutOpenedBoltzmann4D ... boxHalf4D) R_half f_half U`. -/
theorem dlr_twoBox_localCondExp_ident_of_collar_equiv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ : ℝ)
    (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
    (e_R : R_full ≃ R_half)
    (f_half : (Link4D (boxHalf4D L) → G) → ℝ) (f_full : (Link4D (boxFull4D L) → G) → ℝ)
    (U : Link4D (boxHalf4D L) → G) (V : Link4D (boxFull4D L) → G)
    (hcollar_eq : ∀ σ : R_half → G,
      (∑ q ∈ cutOpenedPlaqCollar4D R_full,
        cutMidPlaqCoupling L β τ 1 q * s (plaquetteHolonomy4D (patchUpdate V (σ ∘ e_R)) q)) =
      ∑ p ∈ cutOpenedPlaqCollar4D R_half,
        cutMidPlaqCoupling L β τ 1 p * s (plaquetteHolonomy4D (patchUpdate U σ) p))
    (hf_eq : ∀ σ : R_half → G, f_full (patchUpdate V (σ ∘ e_R)) = f_half (patchUpdate U σ)) :
    condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ) R_full f_full V =
      condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ) R_half f_half
        U := by
  rw [(cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_full).2.1 f_full V,
    (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_half).2.1 f_half U]
  let me : (R_half → G) ≃ᵐ (R_full → G) := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e_R.symm
  have hmp : MeasurePreserving me (Measure.conf (probHaar G)) (Measure.conf (probHaar G)) := by
    unfold Measure.conf
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e_R.symm
  have hme_apply : ∀ σ : R_half → G, me σ = σ ∘ e_R := fun σ ↦ by
    funext e; simp [me, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  unfold condExpSub
  congr 1
  · conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [Function.comp]
    rw [hme_apply σ, hcollar_eq σ, hf_eq σ]
  · conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [Function.comp]
    rw [hme_apply σ, hcollar_eq σ]

end

end SFMB2Scope

section SFMB3Scope

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 3 (`SFMB3`): `Reading Log §62.13` `PROPOSITION B` (Worst Far-Outside Oscillation)
    & `PROPOSITION B'` (Typical Far-Outside Oscillation + Separate-Box Bad-Set Probabilities) -/

/-- **SFMB3a (`static_oscillation_expect_diff_le` — Abstract `Proposition B`):**
    For ANY two probability measures `μ₁, μ₂` on `Ω₁, Ω₂` and measurable functions `e₁ : Ω₁ → ℝ`,
    `e₂ : Ω₂ → ℝ` both taking values in `[m_lo, m_hi]`,
    `|∫ x, e₁ x ∂μ₁ - ∫ y, e₂ y ∂μ₂| ≤ m_hi - m_lo`. -/
theorem static_oscillation_expect_diff_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {e₁ : Ω₁ → ℝ} {e₂ : Ω₂ → ℝ} {m_lo m_hi : ℝ}
    (he₁_m : Measurable e₁) (he₂_m : Measurable e₂)
    (he₁_bd : ∀ x, m_lo ≤ e₁ x ∧ e₁ x ≤ m_hi)
    (he₂_bd : ∀ y, m_lo ≤ e₂ y ∧ e₂ y ≤ m_hi) :
    |(∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂)| ≤ m_hi - m_lo := by
  have hint₁ : Integrable e₁ μ₁ :=
    Integrable.of_bound he₁_m.aestronglyMeasurable (max |m_lo| |m_hi|)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h := he₁_bd x
        exact ⟨by linarith [neg_abs_le m_lo, le_max_left |m_lo| |m_hi|],
          by linarith [le_abs_self m_hi, le_max_right |m_lo| |m_hi|]⟩)
  have hint₂ : Integrable e₂ μ₂ :=
    Integrable.of_bound he₂_m.aestronglyMeasurable (max |m_lo| |m_hi|)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h := he₂_bd y
        exact ⟨by linarith [neg_abs_le m_lo, le_max_left |m_lo| |m_hi|],
          by linarith [le_abs_self m_hi, le_max_right |m_lo| |m_hi|]⟩)
  have h1_lo : m_lo ≤ ∫ x, e₁ x ∂μ₁ := by
    calc m_lo = ∫ _x, m_lo ∂μ₁ := by simp
      _ ≤ ∫ x, e₁ x ∂μ₁ :=
          MeasureTheory.integral_mono (integrable_const _) hint₁ fun x ↦ (he₁_bd x).1
  have h1_hi : (∫ x, e₁ x ∂μ₁) ≤ m_hi := by
    calc (∫ x, e₁ x ∂μ₁) ≤ ∫ _x, m_hi ∂μ₁ :=
            MeasureTheory.integral_mono hint₁ (integrable_const _) fun x ↦ (he₁_bd x).2
      _ = m_hi := by simp
  have h2_lo : m_lo ≤ ∫ y, e₂ y ∂μ₂ := by
    calc m_lo = ∫ _y, m_lo ∂μ₂ := by simp
      _ ≤ ∫ y, e₂ y ∂μ₂ :=
          MeasureTheory.integral_mono (integrable_const _) hint₂ fun y ↦ (he₂_bd y).1
  have h2_hi : (∫ y, e₂ y ∂μ₂) ≤ m_hi := by
    calc (∫ y, e₂ y ∂μ₂) ≤ ∫ _y, m_hi ∂μ₂ :=
            MeasureTheory.integral_mono hint₂ (integrable_const _) fun y ↦ (he₂_bd y).2
      _ = m_hi := by simp
  rw [abs_le]; constructor <;> linarith

/-- One-measure half of `SFMB3b`: the mean of `e` is within
    `(a_hi - a_lo) / 2 + 2 * b * μ.real Gᶜ` of the midpoint `(a_lo + a_hi) / 2` when `e` lies in
    `[a_lo, a_hi]` on `G` and `|e| ≤ b` everywhere. -/
private lemma sfmb_centered_mean_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) {e : Ω → ℝ} {b a_lo a_hi : ℝ}
    (hlo_ge : -b ≤ a_lo) (hhi_le : a_hi ≤ b) (hlo_hi : a_lo ≤ a_hi)
    (he_m : Measurable e) (he_all : ∀ z, |e z| ≤ b)
    (he_good : ∀ z ∈ G, a_lo ≤ e z ∧ e z ≤ a_hi) :
    |(∫ z, e z ∂μ) - (a_lo + a_hi) / 2| ≤ (a_hi - a_lo) / 2 + 2 * b * μ.real Gᶜ := by
  have hc_bd : |(a_lo + a_hi) / 2| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
  have he_int : Integrable e μ :=
    Integrable.of_bound he_m.aestronglyMeasurable b
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact he_all z)
  have hsub_eq : (∫ z, e z ∂μ) - (a_lo + a_hi) / 2 = ∫ z, (e z - (a_lo + a_hi) / 2) ∂μ := by
    rw [MeasureTheory.integral_sub he_int (integrable_const ((a_lo + a_hi) / 2))]; simp
  rw [hsub_eq]
  let boundF : Ω → ℝ := fun z ↦ (a_hi - a_lo) / 2 + (Set.indicator Gᶜ (fun _ ↦ 2 * b) z)
  have hpt : ∀ z : Ω, |e z - (a_lo + a_hi) / 2| ≤ boundF z := fun z ↦ by
    dsimp only [boundF]
    by_cases hz : z ∈ G
    · have hnot : z ∉ Gᶜ := fun h ↦ h hz
      rw [Set.indicator_of_notMem hnot, add_zero]
      have hg := he_good z hz
      rw [abs_le]; constructor <;> linarith
    · have hmem : z ∈ Gᶜ := hz
      rw [Set.indicator_of_mem hmem]
      have htri : |e z - (a_lo + a_hi) / 2| ≤ |e z| + |(a_lo + a_hi) / 2| := abs_sub _ _
      linarith [he_all z, hc_bd]
  have hbound_int : Integrable boundF μ :=
    (integrable_const _).add ((integrable_const (2 * b)).indicator hG.compl)
  have hint_diff : Integrable (fun z ↦ |e z - (a_lo + a_hi) / 2|) μ :=
    (he_int.sub (integrable_const ((a_lo + a_hi) / 2))).abs
  calc |∫ z, (e z - (a_lo + a_hi) / 2) ∂μ|
      ≤ ∫ z, |e z - (a_lo + a_hi) / 2| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, boundF z ∂μ := MeasureTheory.integral_mono hint_diff hbound_int hpt
    _ = (a_hi - a_lo) / 2 + 2 * b * μ.real Gᶜ := by
        dsimp only [boundF]
        rw [MeasureTheory.integral_add (integrable_const _)
          ((integrable_const (2 * b)).indicator hG.compl),
          MeasureTheory.integral_const, probReal_univ, one_smul,
          MeasureTheory.integral_indicator hG.compl, MeasureTheory.integral_const,
          MeasureTheory.measureReal_restrict_apply_univ]
        simp only [smul_eq_mul]
        ring

set_option linter.unusedVariables false in
/-- **SFMB3b (`typicalOutside_static_osc_expect_diff_le` — Abstract `Proposition B'`):**
    For ANY two probability measures `μ₁, μ₂`, measurable good-outside sets `G₁, G₂`, and
    measurable `e₁, e₂` obeying `|e₁ x| ≤ b`, `|e₂ y| ≤ b` everywhere (`0 ≤ b`) and
    `a_lo ≤ e₁ x ≤ a_hi` on `G₁`, `a_lo ≤ e₂ y ≤ a_hi` on `G₂` (`-b ≤ a_lo`, `a_hi ≤ b`):
    `|(∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂)| ≤
      (a_hi - a_lo) + 2 * b * (μ₁.real G₁ᶜ + μ₂.real G₂ᶜ)`.
    Eliminates `§13.36`'s cross-box `L²` obstacle completely: each box is asked only for its OWN
    bad-outside probability `μᵢ.real Gᵢᶜ`. -/
theorem typicalOutside_static_osc_expect_diff_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {G₁ : Set Ω₁} {G₂ : Set Ω₂} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    {e₁ : Ω₁ → ℝ} {e₂ : Ω₂ → ℝ} {b a_lo a_hi : ℝ}
    (hb : 0 ≤ b) (hlo_ge : -b ≤ a_lo) (hhi_le : a_hi ≤ b) (hlo_hi : a_lo ≤ a_hi)
    (he₁_m : Measurable e₁) (he₂_m : Measurable e₂)
    (he₁_all : ∀ x, |e₁ x| ≤ b) (he₂_all : ∀ y, |e₂ y| ≤ b)
    (he₁_good : ∀ x ∈ G₁, a_lo ≤ e₁ x ∧ e₁ x ≤ a_hi)
    (he₂_good : ∀ y ∈ G₂, a_lo ≤ e₂ y ∧ e₂ y ≤ a_hi) :
    |(∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂)| ≤
      (a_hi - a_lo) + 2 * b * (μ₁.real G₁ᶜ + μ₂.real G₂ᶜ) := by
  have h1 := sfmb_centered_mean_le μ₁ hG₁ hlo_ge hhi_le hlo_hi he₁_m he₁_all he₁_good
  have h2 := sfmb_centered_mean_le μ₂ hG₂ hlo_ge hhi_le hlo_hi he₂_m he₂_all he₂_good
  have htri : |(∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂)| ≤
      |(∫ x, e₁ x ∂μ₁) - (a_lo + a_hi) / 2| + |(∫ y, e₂ y ∂μ₂) - (a_lo + a_hi) / 2| := by
    have hrw : (∫ x, e₁ x ∂μ₁) - (∫ y, e₂ y ∂μ₂) =
        ((∫ x, e₁ x ∂μ₁) - (a_lo + a_hi) / 2) - ((∫ y, e₂ y ∂μ₂) - (a_lo + a_hi) / 2) := by
      ring
    rw [hrw]; exact abs_sub _ _
  linarith

/-- Helper: Gibbs-weighted expectation of `f` equals an integral against the normalized
    probability measure `gibbsProb μ W`. -/
private lemma gibbs_eq_integral_withDensity {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w) :
    let Z := ∫ ω, W ω ∂(Measure.conf μ)
    let ν := (Measure.conf μ).withDensity (fun ω ↦ ENNReal.ofReal (W ω / Z))
    IsProbabilityMeasure ν ∧
    (∀ {f : (S → G) → ℝ} {Kf : ℝ}, Measure.Obs f Kf →
      Measure.gibbs μ W f = ∫ ω, f ω ∂ν) ∧
    (∀ {A : Set (S → G)}, MeasurableSet A →
      ν.real A = Measure.gibbs μ W (Set.indicator A (fun _ ↦ (1 : ℝ)))) := by
  classical
  dsimp only
  set Z : ℝ := ∫ ω, W ω ∂(Measure.conf μ)
  have hZpos : 0 < Z := Measure.integral_W_pos (μ := μ) hW
  let ρ : (S → G) → ENNReal := fun ω ↦ ENNReal.ofReal (W ω / Z)
  set ν : Measure (S → G) := (Measure.conf μ).withDensity ρ
  have hρ_meas : Measurable ρ := (hW.meas.div_const Z).ennreal_ofReal
  have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ (lt_of_lt_of_le hW.mpos (hW.lo ω)).le
  have hρ_int_eq : ∫⁻ ω, ρ ω ∂(Measure.conf μ) = 1 := by
    have hdiv_int : Integrable (fun ω ↦ W ω / Z) (Measure.conf μ) :=
      (Measure.integrable_W (μ := μ) hW).div_const Z
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdiv_int
      (Filter.Eventually.of_forall fun ω ↦ div_nonneg (hW_nn ω) hZpos.le)]
    rw [MeasureTheory.integral_div, div_self hZpos.ne', ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hρ_int_eq]⟩
  refine ⟨hprob, fun {f Kf} hf ↦ ?_, fun {A} hA ↦ ?_⟩
  · dsimp [ν, Measure.gibbs]
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun ω ↦ (ρ ω).toReal • f ω) = fun ω ↦ (W ω * f ω) / Z := funext fun ω ↦ by
      dsimp [ρ]; rw [ENNReal.toReal_ofReal (div_nonneg (hW_nn ω) hZpos.le)]; ring
    rw [hpt, MeasureTheory.integral_div]
  · dsimp [ν, Measure.gibbs, Measure.real]
    rw [MeasureTheory.withDensity_apply _ hA]
    have hind_int : Integrable (Set.indicator A (fun ω ↦ W ω / Z)) (Measure.conf μ) :=
      ((Measure.integrable_W (μ := μ) hW).div_const Z).indicator hA
    have hlint : ∫⁻ ω in A, ρ ω ∂(Measure.conf μ) =
        ENNReal.ofReal (∫ ω, Set.indicator A (fun ω ↦ W ω / Z) ω ∂(Measure.conf μ)) := by
      have hnn : 0 ≤ᵐ[Measure.conf μ] Set.indicator A (fun ω ↦ W ω / Z) :=
        Filter.Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ A
          · simp [hω, div_nonneg (hW_nn ω) hZpos.le]
          · simp [hω]
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hind_int hnn,
        ← MeasureTheory.lintegral_indicator hA]
      refine MeasureTheory.lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ A <;> simp [hω, ρ]
    rw [hlint, ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp [hω, div_nonneg (hW_nn ω) hZpos.le]
      · simp [hω])]
    have hpt : Set.indicator A (fun ω ↦ W ω / Z) =
        fun ω ↦ (W ω * Set.indicator A (fun _ ↦ (1 : ℝ)) ω) / Z := funext fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hpt, MeasureTheory.integral_div]

/-- **SFMB3c (`propB_swapDefect4D_le_of_farOutside_osc` — `Reading Log §62.13` `PROPOSITION B`):**
    Directly on `swapDefect4D G s β L` (`2 ≤ L`, `0 < β`, ANY compact group `G`, continuous `s`
    with `|s| ≤ b`):
    If for every `τ ∈ [0, 1]` and every cut plaquette `p ∈ cutPlaquettes4D (boxHalf4D L) L` there
    exist link regions `R_half, R_full` such that the two conditional expectations
    `e_half(U) := condExpSub (probHaar G) W_half R_half (s ∘ U_p) U` and
    `e_full(V) := condExpSub (probHaar G) W_full R_full (s ∘ V_{embed0 p}) V` both lie in a common
    interval `[m_lo, m_hi]` with `m_hi - m_lo ≤ Ω` (`0 ≤ Ω`), then:
    1. `swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * Ω`;
    2. Whenever `Ω ≤ 1 / (3840 * β * (L : ℝ) ^ 3)`, **`swapDefect4D G s β L ≤ 1 / 80`**. -/
theorem propB_swapDefect4D_le_of_farOutside_osc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β Ω : ℝ} (hβ : 0 < β) (hΩ_nn : 0 ≤ Ω)
    (hosc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (m_lo m_hi : ℝ), m_hi - m_lo ≤ Ω ∧
          (∀ U : Link4D (boxHalf4D L) → G,
            m_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ m_hi) ∧
          (∀ V : Link4D (boxFull4D L) → G,
            m_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ m_hi)) :
    swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * Ω ∧
    (Ω ≤ 1 / (3840 * β * (L : ℝ) ^ 3) → swapDefect4D G s β L ≤ 1 / 80) := by
  have : NeZero L := ⟨by omega⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmain : swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * Ω := by
    refine swapDefect4D_le_48_beta_L3_of_cutDiff hL hs hb hβ.le hΩ_nn fun τ hτ p hp ↦ ?_
    obtain ⟨R_half, R_full, m_lo, m_hi, hwid, hbd_h, hbd_f⟩ := hosc τ hτ p hp
    have hfh_obs : Measure.Obs (fun U : Link4D (boxHalf4D L) → G ↦ s (plaquetteHolonomy4D U p)) b :=
      ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun _ ↦ hb _⟩
    have hff_obs : Measure.Obs (fun V : Link4D (boxFull4D L) → G ↦
        s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) b :=
      ⟨(hs.comp (continuous_plaquetteHolonomy4D G _)).measurable, fun _ ↦ hb _⟩
    -- Build `Measure.Weight` for both `cutOpenedBoltzmann4D` weights:
    have hmkW : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        ∃ mW MW, Measure.Weight (cutOpenedBoltzmann4D (N := N) L s β τ) mW MW := fun N _ ↦ by
      have hc : Continuous (cutOpenedBoltzmann4D (N := N) L s β τ) := by
        unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
        exact Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun q _ ↦
          continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G q)))
      set KW : ℝ := ∑ q : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 q| * b
      refine ⟨Real.exp (-KW), Real.exp KW, hc.measurable, Real.exp_pos _, fun U ↦ ?_, fun U ↦ ?_⟩
      · apply Real.exp_le_exp.mpr
        have hab : |∑ q : Plaquette4D N,
            cutMidPlaqCoupling L β τ 1 q * s (plaquetteHolonomy4D U q)| ≤ KW :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
        exact (abs_le.mp hab).1
      · apply Real.exp_le_exp.mpr
        have hab : |∑ q : Plaquette4D N,
            cutMidPlaqCoupling L β τ 1 q * s (plaquetteHolonomy4D U q)| ≤ KW :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
        exact (abs_le.mp hab).2
    obtain ⟨mh, Mh, hWh⟩ := hmkW (boxHalf4D L)
    obtain ⟨mf, Mf, hWf⟩ := hmkW (boxFull4D L)
    -- `condExpSub` measurability helper:
    have hces_m : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (R : Finset (Link4D N))
        {mW MW : ℝ} (hW : Measure.Weight (cutOpenedBoltzmann4D (N := N) L s β τ) mW MW)
        {f : (Link4D N → G) → ℝ} (hf : Measure.Obs f b),
        Measure.Obs (condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R f) b := by
      intro N _ R mW MW hW f hf
      have hmp_j : Measurable (fun p : (Link4D N → G) × (R → G) ↦ patchUpdate p.1 p.2) := by
        rw [measurable_pi_iff]; intro e; unfold patchUpdate
        by_cases he : e ∈ R
        · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply (⟨e, he⟩ : R)).comp measurable_snd
        · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply e).comp measurable_fst
      have hjW := hW.meas.comp hmp_j
      have hjf := hf.meas.comp hmp_j
      refine ⟨((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable.div
          (hjW.stronglyMeasurable.integral_prod_right').measurable, fun U ↦ ?_⟩
      have hmp_U : Measurable (fun σ : R → G ↦ patchUpdate U σ) :=
        hmp_j.comp (measurable_const.prodMk measurable_id)
      exact Measure.abs_gibbs_le (μ := probHaar G)
        ⟨hW.meas.comp hmp_U, hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩
        ⟨hf.meas.comp hmp_U, fun _ ↦ hf.bd _⟩ b (fun _ ↦ hf.bd _)
    have heh_obs := hces_m R_half hWh hfh_obs
    have hef_obs := hces_m R_full hWf hff_obs
    have htw_h := (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_half).2.2 hfh_obs
    have htw_f := (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_full).2.2 hff_obs
    obtain ⟨hpr_h, hgi_h, _⟩ := gibbs_eq_integral_withDensity (probHaar G) hWh
    obtain ⟨hpr_f, hgi_f, _⟩ := gibbs_eq_integral_withDensity (probHaar G) hWf
    unfold cutPlaqMeanDiff4D
    rw [← htw_h, ← htw_f, hgi_h heh_obs, hgi_f hef_obs]
    exact (static_oscillation_expect_diff_le _ _ heh_obs.meas hef_obs.meas hbd_h hbd_f).trans hwid
  refine ⟨hmain, fun hΩ_bar ↦ ?_⟩
  have h1 : 48 * β * (L : ℝ) ^ 3 * Ω ≤ 48 * β * (L : ℝ) ^ 3 * (1 / (3840 * β * (L : ℝ) ^ 3)) :=
    mul_le_mul_of_nonneg_left hΩ_bar (by positivity)
  have h2 : 48 * β * (L : ℝ) ^ 3 * (1 / (3840 * β * (L : ℝ) ^ 3)) = 1 / 80 := by
    field_simp [hβ.ne', hL_pos.ne']; norm_num
  linarith

/-- **SFMB3d (`propBPrime_swapDefect4D_le_of_typicalOutside_osc` — `Reading Log §62.13`
    `PROPOSITION B'`):**
    Typical-outside static mixing reduction wired directly onto `swapDefect4D G s β L`
    (`2 ≤ L`, `0 < β`, `|s| ≤ b`):
    If for every `τ ∈ [0, 1]` and every cut plaquette `p` there exist measurable good-outside sets
    `G_half, G_full` such that the local conditional expectations `e_half, e_full` vary within
    `[a_lo, a_hi]` (`a_hi - a_lo ≤ Ω_G`) on `G_half, G_full` AND each box separately gives its bad
    set `G_halfᶜ, G_fullᶜ` Gibbs probability `≤ p_bad`, then:
    1. `swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * (Ω_G + 4 * b * p_bad)`;
    2. When `b = 1`, `Ω_G ≤ 1 / (7680 * β * (L : ℝ) ^ 3)`, and
       `p_bad ≤ 1 / (30720 * β * (L : ℝ) ^ 3)`, **`swapDefect4D G s β L ≤ 1 / 80`**. -/
theorem propBPrime_swapDefect4D_le_of_typicalOutside_osc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ g, |s g| ≤ b)
    {β Ω_G p_bad : ℝ} (hβ : 0 < β) (hΩ_nn : 0 ≤ Ω_G) (hp_nn : 0 ≤ p_bad)
    (htyp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (G_half : Set (Link4D (boxHalf4D L) → G)) (G_full : Set (Link4D (boxFull4D L) → G))
          (a_lo a_hi : ℝ),
          MeasurableSet G_half ∧ MeasurableSet G_full ∧
          -b ≤ a_lo ∧ a_hi ≤ b ∧ a_lo ≤ a_hi ∧ a_hi - a_lo ≤ Ω_G ∧
          (∀ U ∈ G_half,
            a_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ a_hi) ∧
          (∀ V ∈ G_full,
            a_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ a_hi) ∧
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (Set.indicator G_halfᶜ (fun _ ↦ (1 : ℝ))) ≤ p_bad ∧
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (Set.indicator G_fullᶜ (fun _ ↦ (1 : ℝ))) ≤ p_bad) :
    swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * (Ω_G + 4 * b * p_bad) ∧
    (b = 1 → Ω_G ≤ 1 / (7680 * β * (L : ℝ) ^ 3) → p_bad ≤ 1 / (30720 * β * (L : ℝ) ^ 3) →
      swapDefect4D G s β L ≤ 1 / 80) := by
  have : NeZero L := ⟨by omega⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hη_nn : 0 ≤ Ω_G + 4 * b * p_bad := by positivity
  have hmain : swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * (Ω_G + 4 * b * p_bad) := by
    refine swapDefect4D_le_48_beta_L3_of_cutDiff hL hs hb hβ.le hη_nn fun τ hτ p hp ↦ ?_
    obtain ⟨R_half, R_full, G_half, G_full, a_lo, a_hi, hGh, hGf, hlo_ge, hhi_le, hlo_hi, hwid,
      hgood_h, hgood_f, hbad_h, hbad_f⟩ := htyp τ hτ p hp
    have hfh_obs : Measure.Obs (fun U : Link4D (boxHalf4D L) → G ↦ s (plaquetteHolonomy4D U p)) b :=
      ⟨(hs.comp (continuous_plaquetteHolonomy4D G p)).measurable, fun _ ↦ hb _⟩
    have hff_obs : Measure.Obs (fun V : Link4D (boxFull4D L) → G ↦
        s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) b :=
      ⟨(hs.comp (continuous_plaquetteHolonomy4D G _)).measurable, fun _ ↦ hb _⟩
    have hmkW : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        ∃ mW MW, Measure.Weight (cutOpenedBoltzmann4D (N := N) L s β τ) mW MW := fun N _ ↦ by
      have hc : Continuous (cutOpenedBoltzmann4D (N := N) L s β τ) := by
        unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
        exact Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun q _ ↦
          continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G q)))
      set KW : ℝ := ∑ q : Plaquette4D N, |cutMidPlaqCoupling L β τ 1 q| * b
      refine ⟨Real.exp (-KW), Real.exp KW, hc.measurable, Real.exp_pos _, fun U ↦ ?_, fun U ↦ ?_⟩
      · apply Real.exp_le_exp.mpr
        have hab : |∑ q : Plaquette4D N,
            cutMidPlaqCoupling L β τ 1 q * s (plaquetteHolonomy4D U q)| ≤ KW :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
        exact (abs_le.mp hab).1
      · apply Real.exp_le_exp.mpr
        have hab : |∑ q : Plaquette4D N,
            cutMidPlaqCoupling L β τ 1 q * s (plaquetteHolonomy4D U q)| ≤ KW :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
        exact (abs_le.mp hab).2
    obtain ⟨mh, Mh, hWh⟩ := hmkW (boxHalf4D L)
    obtain ⟨mf, Mf, hWf⟩ := hmkW (boxFull4D L)
    have hces_m : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (R : Finset (Link4D N))
        {mW MW : ℝ} (hW : Measure.Weight (cutOpenedBoltzmann4D (N := N) L s β τ) mW MW)
        {f : (Link4D N → G) → ℝ} (hf : Measure.Obs f b),
        Measure.Obs (condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := N) L s β τ) R f) b := by
      intro N _ R mW MW hW f hf
      have hmp_j : Measurable (fun p : (Link4D N → G) × (R → G) ↦ patchUpdate p.1 p.2) := by
        rw [measurable_pi_iff]; intro e; unfold patchUpdate
        by_cases he : e ∈ R
        · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply (⟨e, he⟩ : R)).comp measurable_snd
        · simp only [he, ↓reduceDIte]; exact (measurable_pi_apply e).comp measurable_fst
      have hjW := hW.meas.comp hmp_j
      have hjf := hf.meas.comp hmp_j
      refine ⟨((hjW.mul hjf).stronglyMeasurable.integral_prod_right').measurable.div
          (hjW.stronglyMeasurable.integral_prod_right').measurable, fun U ↦ ?_⟩
      have hmp_U : Measurable (fun σ : R → G ↦ patchUpdate U σ) :=
        hmp_j.comp (measurable_const.prodMk measurable_id)
      exact Measure.abs_gibbs_le (μ := probHaar G)
        ⟨hW.meas.comp hmp_U, hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩
        ⟨hf.meas.comp hmp_U, fun _ ↦ hf.bd _⟩ b (fun _ ↦ hf.bd _)
    have heh_obs := hces_m R_half hWh hfh_obs
    have hef_obs := hces_m R_full hWf hff_obs
    have htw_h := (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_half).2.2 hfh_obs
    have htw_f := (cutOpenedBoltzmann4D_markov_collar_and_tower L hs hb β τ R_full).2.2 hff_obs
    obtain ⟨hpr_h, hgi_h, hreal_h⟩ := gibbs_eq_integral_withDensity (probHaar G) hWh
    obtain ⟨hpr_f, hgi_f, hreal_f⟩ := gibbs_eq_integral_withDensity (probHaar G) hWf
    unfold cutPlaqMeanDiff4D
    rw [← htw_h, ← htw_f, hgi_h heh_obs, hgi_f hef_obs]
    have hbp := @typicalOutside_static_osc_expect_diff_le _ _ _ _ _ hpr_h _ hpr_f _ _ hGh hGf
      _ _ _ _ _ hb0 hlo_ge hhi_le hlo_hi
      heh_obs.meas hef_obs.meas heh_obs.bd hef_obs.bd hgood_h hgood_f
    rw [hreal_h hGh.compl, hreal_f hGf.compl] at hbp
    nlinarith [hbp, hwid, hbad_h, hbad_f, hb0]
  refine ⟨hmain, fun hb1 hΩ_bar hp_bar ↦ ?_⟩
  subst hb1
  have hsum : Ω_G + 4 * 1 * p_bad ≤ 1 / (3840 * β * (L : ℝ) ^ 3) := by
    have h1 : 1 / (7680 * β * (L : ℝ) ^ 3) + 4 * (1 / (30720 * β * (L : ℝ) ^ 3)) =
        1 / (3840 * β * (L : ℝ) ^ 3) := by field_simp [hβ.ne', hL_pos.ne']; norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 48 * β * (L : ℝ) ^ 3)
  have hcancel : 48 * β * (L : ℝ) ^ 3 * (1 / (3840 * β * (L : ℝ) ^ 3)) = 1 / 80 := by
    field_simp [hβ.ne', hL_pos.ne']; norm_num
  linarith

end

end SFMB3Scope

section SFMB4Scope

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 4 (`SFMB4`): Marginal `1 / (3840 β L³)` Scaling Barrier, Massive Exponential
    `UnboundedCold` Discharge, `Z10` Non-Local Determinant Foil, Group-Universal `SU(2)` /
    `#P1 SU(3)` Instantiation, & Peierls + Good-Outside Mixing Weld -/

private lemma sfmb_pow4_div_exp_le {u : ℝ} (hu : 0 < u) : u ^ 4 / Real.exp u ≤ 24 := by
  have hts := Real.sum_le_exp_of_nonneg hu.le 5
  have hterm : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ i ∈ Finset.range 5, u ^ i / (Nat.factorial i) :=
    Finset.single_le_sum (f := fun i ↦ u ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hu.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by decide))
  have hle : u ^ 4 / 24 ≤ Real.exp u := by
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [← hf4]; exact hterm.trans hts
  rw [div_le_iff₀ (Real.exp_pos u)]; linarith

/-- **SFMB4a (`marginal_bar_maxwell_obstruction_vs_massive_unboundedCold` — `Reading Log §62.13`
    Marginal Scaling Contrast):**
    1. **Massless / Maxwell obstruction:** If a scale-invariant theory maintains a positive swap
       defect floor `0 < A_inf ≤ swapDefect4D G s β L` while `swapDefect4D G s β L ≤
       48 * β * L³ * Ω` (`0 < β`, `2 ≤ L`), then necessarily
       `(80 * A_inf) / (3840 * β * L³) ≤ Ω` (staying a constant factor `80 * A_inf` above the
       `1 / (3840 * β * L³)` cold-box bar at EVERY side `L`);
    2. **Massive exponential `UnboundedCold` discharge:** Conversely, if at every `β ≥ β₀`
       (`0 < β₀`) there exist `C > 0`, `m > 0` with `swapDefect4D G s β L ≤ 48 * β * L³ * (C *
       exp(-m * L))` for all `L ≥ 2`, then `swapDefect4D G s β L ≤ 1 / 80` for all sufficiently
       large `L`, discharging **`UnboundedCold (swapDefect4D G s)`**. -/
theorem marginal_bar_maxwell_obstruction_vs_massive_unboundedCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) :
    (∀ {β L : ℕ} {βr A_inf Ω : ℝ}, 2 ≤ L → 0 < βr → 0 < A_inf →
      A_inf ≤ swapDefect4D G s βr L →
      swapDefect4D G s βr L ≤ 48 * βr * (L : ℝ) ^ 3 * Ω →
      let _ := β
      (80 * A_inf) / (3840 * βr * (L : ℝ) ^ 3) ≤ Ω) ∧
    (∀ {β₀ : ℝ}, 0 < β₀ →
      (∀ β ≥ β₀, ∃ C m : ℝ, 0 < C ∧ 0 < m ∧
        ∀ L : ℕ, 2 ≤ L → swapDefect4D G s β L ≤ 48 * β * (L : ℝ) ^ 3 * (C * Real.exp (-m * L))) →
      UnboundedCold (swapDefect4D G s)) := by
  refine ⟨?_, ?_⟩
  · intro _ L βr A_inf Ω hL hβ _hA hlo hhi
    dsimp only
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hden_pos : 0 < 3840 * βr * (L : ℝ) ^ 3 := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : A_inf ≤ 48 * βr * (L : ℝ) ^ 3 * Ω := hlo.trans hhi
    linarith
  · intro β₀ hβ₀ hexp B
    set β : ℝ := max B β₀
    have hβB : B ≤ β := le_max_left B β₀
    have hβ0 : β₀ ≤ β := le_max_right B β₀
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀ hβ0
    obtain ⟨C, m, hC, hm, hbd⟩ := hexp β hβ0
    set K_big : ℝ := 80 * 48 * β * C * 24 / m ^ 4
    obtain ⟨M, hM⟩ := exists_nat_ge K_big
    let L : ℕ := max 2 (M + 1)
    have hL2 : 2 ≤ L := le_max_left 2 (M + 1)
    have hLM : M + 1 ≤ L := le_max_right 2 (M + 1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hu_pos : 0 < m * (L : ℝ) := mul_pos hm hL_pos
    have hpow := sfmb_pow4_div_exp_le hu_pos
    have hexp_le : Real.exp (-m * (L : ℝ)) ≤ 24 / (m * (L : ℝ)) ^ 4 := by
      rw [show -m * (L : ℝ) = -(m * (L : ℝ)) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu_pos 4), one_mul]
      exact (div_le_iff₀ (Real.exp_pos _)).mp hpow
    have hK_le_L : K_big ≤ (L : ℝ) := hM.trans (by exact_mod_cast (by omega : M ≤ L))
    have hle80 : 48 * β * (L : ℝ) ^ 3 * (C * Real.exp (-m * (L : ℝ))) ≤ 1 / 80 := by
      calc 48 * β * (L : ℝ) ^ 3 * (C * Real.exp (-m * (L : ℝ)))
          ≤ 48 * β * (L : ℝ) ^ 3 * (C * (24 / (m * (L : ℝ)) ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC.le) (by positivity)
        _ = (K_big / (L : ℝ)) / 80 := by
            dsimp [K_big]; rw [mul_pow]; field_simp [hm.ne', hL_pos.ne']
        _ ≤ 1 / 80 := by
            have hd : K_big / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hK_le_L
            linarith
    exact ⟨β, hβB, L, by omega, (hbd L hL2).trans hle80⟩

/-- **SFMB4b (`nonlocalDet_breaks_dlr_localCollar_foil` — `Z10` Pure-Gauge vs Fermion-Determinant
    Separation):**
    Explicit `Z10` separation foil for Falsifiers `#8a` (`N_W = 5`) and `#8b` (`N_W = 2`):
    On two configurations sharing the EXACT same local collar factor `W_loc = 1` on `R`, multiplying
    by a non-local determinant `det(x_in, z_far)` depending on `x_in ∈ R` yields two strictly
    different conditional expectations (`1 / 3 ≠ 2 / 3`) at identical local boundary conditions —
    explaining why `Proposition B`'s exact DLR local-collar identification separates pure-gauge
    finite-range Wilson theories from non-local fermion determinants. -/
theorem nonlocalDet_breaks_dlr_localCollar_foil :
    let W_loc : Bool → ℝ := fun _ ↦ 1
    let det₁ : Bool → ℝ := fun x ↦ if x then 1 else 2
    let det₂ : Bool → ℝ := fun x ↦ if x then 2 else 1
    let f : Bool → ℝ := fun x ↦ if x then 1 else 0
    (∀ x, 0 < W_loc x * det₁ x ∧ 0 < W_loc x * det₂ x) ∧
    (∑ x : Bool, W_loc x * det₁ x * f x) / (∑ x : Bool, W_loc x * det₁ x) = 1 / 3 ∧
    (∑ x : Bool, W_loc x * det₂ x * f x) / (∑ x : Bool, W_loc x * det₂ x) = 2 / 3 ∧
    (∑ x : Bool, W_loc x * det₁ x * f x) / (∑ x : Bool, W_loc x * det₁ x) ≠
      (∑ x : Bool, W_loc x * det₂ x * f x) / (∑ x : Bool, W_loc x * det₂ x) := by
  dsimp only
  refine ⟨fun x ↦ by cases x <;> norm_num, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num

/-- **SFMB4c (`propB_group_universal_su2_su3_instantiation` — Positive Control Row
    `#P1 4D SU(3)`):**
    Instantiates `Proposition B` (`SFMB3c`) and `Proposition B'` (`SFMB3d`) simultaneously on BOTH
    `SU2Group` (`SU(2)`) and `SUNGroup 3` (`#P1 4D SU(3)` of `Reading Log §62.10`), certifying that
    static far-outside mixing makes zero use of quaternionic/division-algebra accidents. -/
theorem propB_group_universal_su2_su3_instantiation
    {L : ℕ} (hL : 2 ≤ L) {β Ω : ℝ} (hβ : 0 < β)
    (hΩ_nn : 0 ≤ Ω) (hΩ_bar : Ω ≤ 1 / (3840 * β * (L : ℝ) ^ 3))
    (s₂ : SU2Group → ℝ) (hs₂ : Continuous s₂) (hb₂ : ∀ g, |s₂ g| ≤ 1)
    (s₃ : SUNGroup 3 → ℝ) (hs₃ : Continuous s₃) (hb₃ : ∀ g, |s₃ g| ≤ 1)
    (hosc₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (m_lo m_hi : ℝ), m_hi - m_lo ≤ Ω ∧
          (∀ U : Link4D (boxHalf4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s₂ β τ)
              R_half (fun U' ↦ s₂ (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s₂ β τ)
              R_half (fun U' ↦ s₂ (plaquetteHolonomy4D U' p)) U ≤ m_hi) ∧
          (∀ V : Link4D (boxFull4D L) → SU2Group,
            m_lo ≤ condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s₂ β τ)
              R_full (fun V' ↦ s₂ (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar SU2Group)
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s₂ β τ)
              R_full (fun V' ↦ s₂ (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ m_hi))
    (hosc₃ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (m_lo m_hi : ℝ), m_hi - m_lo ≤ Ω ∧
          (∀ U : Link4D (boxHalf4D L) → SUNGroup 3,
            m_lo ≤ condExpSub (probHaar (SUNGroup 3))
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s₃ β τ)
              R_half (fun U' ↦ s₃ (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar (SUNGroup 3))
              (cutOpenedBoltzmann4D (N := boxHalf4D L) L s₃ β τ)
              R_half (fun U' ↦ s₃ (plaquetteHolonomy4D U' p)) U ≤ m_hi) ∧
          (∀ V : Link4D (boxFull4D L) → SUNGroup 3,
            m_lo ≤ condExpSub (probHaar (SUNGroup 3))
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s₃ β τ)
              R_full (fun V' ↦ s₃ (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar (SUNGroup 3))
              (cutOpenedBoltzmann4D (N := boxFull4D L) L s₃ β τ)
              R_full (fun V' ↦ s₃ (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ m_hi)) :
    swapDefect4D SU2Group s₂ β L ≤ 1 / 80 ∧ swapDefect4D (SUNGroup 3) s₃ β L ≤ 1 / 80 :=
  ⟨(propB_swapDefect4D_le_of_farOutside_osc hL hs₂ hb₂ hβ hΩ_nn hosc₂).2 hΩ_bar,
    (propB_swapDefect4D_le_of_farOutside_osc hL hs₃ hb₃ hβ hΩ_nn hosc₃).2 hΩ_bar⟩

/-- **SFMB4d (`propBPrime_peierls_badOutside_weld` — Single-Box Peierls + Good-Outside Mixing Weld
    into `swapDefect4D ≤ 1 / 80`):**
    Wires a single-box chessboard/Peierls bad-outside probability bound
    `p_bad(L) ≤ C_p * exp(-κ * L)`
    and good-outside static oscillation `Ω_G(L) ≤ C_g * exp(-m * L)` (`0 < m`, `0 < κ`) directly
    through `Proposition B'` (`SFMB3d`) to produce an explicit threshold `L₀ ≥ 2` such that for all
    `L ≥ L₀`, **`swapDefect4D G s β L ≤ 1 / 80`** (typing the untyped arrow of `§19.8` &
    `§62.13`). -/
theorem propBPrime_peierls_badOutside_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hb : ∀ g, |s g| ≤ 1)
    {β C_g C_p m κ : ℝ} (hβ : 0 < β) (hCg : 0 < C_g) (hCp : 0 < C_p) (hm : 0 < m) (hκ : 0 < κ)
    (htyp_L : ∀ (L : ℕ) (hL2 : 2 ≤ L), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        ∃ (R_half : Finset (Link4D (boxHalf4D L))) (R_full : Finset (Link4D (boxFull4D L)))
          (G_half : Set (Link4D (boxHalf4D L) → G)) (G_full : Set (Link4D (boxFull4D L) → G))
          (a_lo a_hi : ℝ),
          MeasurableSet G_half ∧ MeasurableSet G_full ∧
          -1 ≤ a_lo ∧ a_hi ≤ 1 ∧ a_lo ≤ a_hi ∧ a_hi - a_lo ≤ C_g * Real.exp (-m * (L : ℝ)) ∧
          (∀ U ∈ G_half,
            a_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
              R_half (fun U' ↦ s (plaquetteHolonomy4D U' p)) U ≤ a_hi) ∧
          (∀ V ∈ G_full,
            a_lo ≤ condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ∧
            condExpSub (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
              R_full (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2))) V ≤ a_hi) ∧
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
            (Set.indicator G_halfᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ)) ∧
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
            (Set.indicator G_fullᶜ (fun _ ↦ (1 : ℝ))) ≤ C_p * Real.exp (-κ * (L : ℝ))) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, swapDefect4D G s β L ≤ 1 / 80 := by
  set K₁ : ℝ := 7680 * β * C_g * 24 / m ^ 4
  set K₂ : ℝ := 30720 * β * C_p * 24 / κ ^ 4
  obtain ⟨M, hM⟩ := exists_nat_ge (max K₁ K₂)
  refine ⟨max 2 (M + 1), le_max_left 2 (M + 1), fun L hL ↦ ?_⟩
  have hL2 : 2 ≤ L := (le_max_left 2 (M + 1)).trans hL
  have hLM : M + 1 ≤ L := (le_max_right 2 (M + 1)).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hML : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : M ≤ L)
  have hΩ_bar : C_g * Real.exp (-m * (L : ℝ)) ≤ 1 / (7680 * β * (L : ℝ) ^ 3) := by
    have hu : 0 < m * (L : ℝ) := mul_pos hm hL_pos
    have hexp : Real.exp (-m * (L : ℝ)) ≤ 24 / (m * (L : ℝ)) ^ 4 := by
      rw [show -m * (L : ℝ) = -(m * (L : ℝ)) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu 4), one_mul]
      exact (div_le_iff₀ (Real.exp_pos _)).mp (sfmb_pow4_div_exp_le hu)
    have hK1 : K₁ ≤ (L : ℝ) := ((le_max_left K₁ K₂).trans hM).trans hML
    have h1 : C_g * (24 / (m * (L : ℝ)) ^ 4) = (K₁ / (L : ℝ)) / (7680 * β * (L : ℝ) ^ 3) := by
      dsimp [K₁]; rw [mul_pow]; field_simp [hm.ne', hβ.ne', hL_pos.ne']
    calc C_g * Real.exp (-m * (L : ℝ))
        ≤ C_g * (24 / (m * (L : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hexp hCg.le
      _ = (K₁ / (L : ℝ)) / (7680 * β * (L : ℝ) ^ 3) := h1
      _ ≤ 1 / (7680 * β * (L : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right ((div_le_one hL_pos).mpr hK1) (by positivity)
  have hp_bar : C_p * Real.exp (-κ * (L : ℝ)) ≤ 1 / (30720 * β * (L : ℝ) ^ 3) := by
    have hu : 0 < κ * (L : ℝ) := mul_pos hκ hL_pos
    have hexp : Real.exp (-κ * (L : ℝ)) ≤ 24 / (κ * (L : ℝ)) ^ 4 := by
      rw [show -κ * (L : ℝ) = -(κ * (L : ℝ)) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu 4), one_mul]
      exact (div_le_iff₀ (Real.exp_pos _)).mp (sfmb_pow4_div_exp_le hu)
    have hK2 : K₂ ≤ (L : ℝ) := ((le_max_right K₁ K₂).trans hM).trans hML
    have h1 : C_p * (24 / (κ * (L : ℝ)) ^ 4) = (K₂ / (L : ℝ)) / (30720 * β * (L : ℝ) ^ 3) := by
      dsimp [K₂]; rw [mul_pow]; field_simp [hκ.ne', hβ.ne', hL_pos.ne']
    calc C_p * Real.exp (-κ * (L : ℝ))
        ≤ C_p * (24 / (κ * (L : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hexp hCp.le
      _ = (K₂ / (L : ℝ)) / (30720 * β * (L : ℝ) ^ 3) := h1
      _ ≤ 1 / (30720 * β * (L : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right ((div_le_one hL_pos).mpr hK2) (by positivity)
  exact (propBPrime_swapDefect4D_le_of_typicalOutside_osc hL2 hs zero_le_one hb hβ
    (by positivity) (by positivity) (htyp_L L hL2)).2 rfl hΩ_bar hp_bar

end

end SFMB4Scope

end Aperanton.StaticFarOutsideMixingAndPropBColdBox4D
