/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-!
# `O(m⁻²)` Tapered Typical-Outside Knabe, `ΣΥΝΟΡΟΝ Θ-B13` Patch Dichotomy, `ΥΠΕΡΑΓΩΓΗ` Block
# `Theorem TB`, `ΑΚΡΩΡΕΙΑ` Coarea-Hinged Drift, & CHMP `ℤ₂³` Pinsker Bounds
# (`Aperanton.TaperedTypicalOutsideAndCoareaDrift4D`)

Implements Section 48 (`TTCD1`–`TTCD4`) of
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`:

1. **`TTCD1` (`O(m⁻²)` Tapered Knabe & `dressedCutMidBoltzmann4D` Weld):**
   - `TorusAxisNear`, `cubeLinkPatch4D`, `sineTaper4DTorus`, `parabola4DTorus`,
     `tapered_operatorSq_of_patch_fluct`, `sineTapered_torus_operatorSq_of_patch_gap`,
     `parabolaTapered_torus_operatorSq_of_patch_gap`, `tapered_dressedCutMid_poincare_of_patch_gap`,
     and `massive_yukawa_scale_pin_and_z2_choir_volume_fibre`.
2. **`TTCD2` (Lemma E, Barta Ceiling, Tapered Theorem TB, Exercised Sticky-Trap Witness, & Weld):**
   - `lyapunov_drift_dirichlet_lower`, `lyapunov_badSet_sq_le`, `lyapunov_badSet_prob_le`,
     `barta_dirichlet_ceiling_of_lyapunov_drift`, `skepe_rational_barta_drift_cert`,
     `kraspedon_rational_ldlt_gap_cert`, `taperedRootGapAvg`, `tapered_fibre_lemmaK_operatorSq`,
     `tapered_typical_outside_operatorSq_tb`,
     `outsideSigma_patch_proj_and_fibre_of_outside_poincare`,
     `boolUnifMeas`, `instIsProbabilityMeasureBoolUnif`, `z2TrueCount3`, `z2Ring3Weight`,
     `z2HarmonicOdd3`, `z2Ring3_exact_operatorSq_ratio_and_tb_ceiling`,
     `exercised_stickyTrap_tb_pos_while_worstOutside_zero`, and
     `window_dressedCutMid_poincare_of_fenced_roughSet_tb`.
3. **`TTCD3` (`ΣΥΝΟΡΟΝ Θ-B13` Codimension-`p` Dichotomy, Block `Theorem TB`, & Coarea Drift):**
   - `projCellBlock`, `synoron_gluing_residue_intersection_iff`,
     `synoron_torsion_residue_cycle_intersection_iff`, `torusCubePatchD`, `torusSubtorusChain`,
     `torus_codim_patch_obstruction_dichotomy`, `GibbsProjFamily`, `blockDirichlet`,
     `blockTaperedRootGapAvg`, `block_lyapunov_drift_dirichlet_lower`,
     `block_tapered_typical_outside_operatorSq_tb`, `hyperagogeGlassWeight2`,
     `hyperagoge_glass_single_vs_pair_escape`, `coareaHingedWeight`,
     `coarea_hinged_lyapunov_drift`, `phthisis_farkas_metastable_drift_ceiling`,
     `su2MixedClassPotential`, `su2Mixed_minusOne_localMax_iff_lt_two_mul`,
     `nielsenOlesen_charged_tachyon_vs_abelian_pos`, and
     `dividedSheet_noncritical_vs_uniformFlux_critical_and_rate_fence`.
4. **`TTCD4` (CHMP Entropic Certainty, `ℤ₂³` Pinsker Bound, `G1`/`G2`, & Analytic Guards):**
   - `klDivFin`, `shannonEntFin`, `entropic_certainty_dpi_flux_upper_bound`,
     `eightTwist_entropy_add_kl_and_pinsker_flux_upper`,
     `spectral_swapDefect_participation_and_wedge2`, `z2TwistChar3`,
     `eightTwist_flux_tightFrame_parseval`, `SU2Quat4`, `su2QuatMul4`, `su2QuatConj4`,
     `su2_quaternion_commutator_halfTrace_and_quarterTurn_iff`,
     `su2_pinnedPlaq_zeroCurl_shift_action_secondDeriv`,
     `fluxRatio_firstDeriv_intervalIntegral_and_abs_le`, and
     `hadamard_zeroFree_expCos_deconfinement_guard`.

## What this file does not prove

- In `TTCD2`, `window_dressedCutMid_poincare_of_fenced_roughSet_tb` takes the fenced good-outside
  (`ω ∉ R_b`) patch Poincaré floor `σ_bar > 0` and rough-set (`ω ∈ R_b`) Lyapunov drift
  `θ > 4 * D_int + 2 * v` on `dressedCutMidBoltzmann4D` as explicit hypotheses; unconditional
  verification of those quantitative bounds on 4D non-abelian `dressedCutMidBoltzmann4D` across
  `[β_floor, β_target]` is not proved here.
- Per Reading Log `§59.1(a),(c),(d)`, `§59.6`, `§59.9`, and `bh_check/free_defect{2,3}.txt`:
  1. Classical uniform-flux critical-point instabilities (`F4`, `F7`) also occur in `5D` and do not
     separate `4D` from `5D` without `4D` logarithmic running and `p = 4 = d` in `TTCD3c`.
  2. In `TTCD1e`, the `"6"` in `6 * exp(-(N * m_gap)) < 1 / 80` (`8 ≤ N * m_gap`) counts the **6
     nearest momentum modes (`|n| = 1`) of 1 field** in `N × (2N)³` (`free_defect3.txt`), NOT 6
     species (`free_defect2.txt`: 6 degenerate species with box momentum sums cross `1 / 80` at
     `N · m ≈ 9.7–9.8`, vs `7.69` for 1 species), and bounds only those 6 oscillators (`23.1%` of
     the 1-species momentum sum `0.009614` at `N · m = 8`) rather than the full lattice defect.
  3. `(3 * m ^ 3 + 3 * m ^ 2) - m ^ 3 = 2 * m ^ 3 + 3 * m ^ 2` in `TTCD1e` is the `𝔽₂` rank count
     of the `ℤ₂` lattice gauge fibre (`§58.3 (S6)`), not an `SU(2)` Yang–Mills entropy bound.
  4. `8 * π * m² / L² < 72` (`= 4 * 18` at bare-Wilson link degree `D_int = 18`, `§57.3` / `§59.6`)
     in `TTCD3k` is an algebraic constraint on how `R_b` must be fenced rather than a proof of the
     good-outside hypothesis with uniform fluxes inside `R_bᶜ`.
- `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

section TTCD1Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 1 (`TTCD1`): `O(m⁻²)` Tapered Knabe, `dressedCutMidBoltzmann4D` Weld, & `S6` Law -/

private lemma ttcd_obs_fluct {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (fun ω ↦ f ω - Measure.condExp μ W s f ω) (Kf + Kf) := by
  let _ : Fintype S := Fintype.ofFinite S
  exact obs_sub hf (Measure.condExp_obs (μ := μ) hW s hf)

/-- **TTCD1a (`tapered_operatorSq_of_patch_fluct`):**
    Given unweighted patch fluctuation witnesses `Q_patch i` (`Q_patch i = g - condExpSub μ W (B i)
    g`) with conditional Poincaré constant `Γ ≥ 0`, site coverage multiplicity `≤ n_cov`, and any
    nonnegative patch-supported weight profile `w : ι → S → ℝ` with uniform 1st moment `A₁ > 0`,
    uniform 2nd moment `A₂ > 0`, and interacting-pair second difference
    `∑_i (w i s - w i t)² ≤ 2 * A₂ * ε_tap`, the global fluctuation sum satisfies
    `((A₁² / (n_cov * A₂)) * Γ - ε_tap * D_int) * heatBathDirichlet μ W g ≤ ‖∑_s P_s g‖_W²`. -/
theorem tapered_operatorSq_of_patch_fluct
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ)
    {n_cov D_int : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap Γ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap) (hΓ_nn : 0 ≤ Γ)
    (hw_supp : ∀ (i : ι) (s : S), s ∉ B i → w i s = 0)
    (hw_sum1 : ∀ s : S, (∑ i : ι, w i s) = A₁)
    (hw_sum2 : ∀ s : S, (∑ i : ι, (w i s) ^ 2) = A₂)
    (hw_diff : ∀ s t : S, s ≠ t → ¬ NI s t →
      (∑ i : ι, (w i s - w i t) ^ 2) ≤ 2 * A₂ * ε_tap)
    (hcov_le : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : S, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) *
        (g ω - Measure.condExp μ W t g ω)))
    (Q_patch : ι → (S → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (hQ_proj : ∀ (i : ι), ∀ s ∈ B i,
      Measure.gibbs μ W (fun ω ↦ Q_patch i ω * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2))
    (hQ_poinc : ∀ i : ι,
      Γ * Measure.gibbs μ W (fun ω ↦ (Q_patch i ω) ^ 2) ≤
        ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :
    ((A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * Γ - ε_tap * (D_int : ℝ)) * heatBathDirichlet μ W g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) := by
  classical
  let P : S → (S → G) → ℝ := fun s ω ↦ g ω - Measure.condExp μ W s g ω
  have hP_obs : ∀ s : S, Measure.Obs (P s) (Kg + Kg) := fun s ↦ ttcd_obs_fluct μ hW s hg
  let Ip : S → S → ℝ := fun s t ↦ Measure.gibbs μ W (fun ω ↦ P s ω * P t ω)
  set D : ℝ := heatBathDirichlet μ W g
  have hD_eq : D = ∑ s : S, Ip s s := by
    unfold D heatBathDirichlet Ip P; simp_rw [sq]
  have hIp_diag_nn : ∀ s : S, 0 ≤ Ip s s := fun s ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg (μ := μ) hW (obs_sq (hP_obs s)) fun _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ D := hD_eq ▸ Finset.sum_nonneg fun s _ ↦ hIp_diag_nn s
  let Hw : ι → (S → G) → ℝ := fun i ω ↦ ∑ s : S, w i s * P s ω
  have hHw_obs : ∀ i : ι, Measure.Obs (Hw i) (∑ s : S, |w i s| * (Kg + Kg)) := fun i ↦ by
    refine ⟨Finset.measurable_sum Finset.univ fun s _ ↦ measurable_const.mul (hP_obs s).meas,
      fun ω ↦ ?_⟩
    calc |∑ s : S, w i s * P s ω|
        ≤ ∑ s : S, |w i s * P s ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, |w i s| * |P s ω| := Finset.sum_congr rfl fun s _ ↦ abs_mul (w i s) (P s ω)
      _ ≤ ∑ s : S, |w i s| * (Kg + Kg) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ((hP_obs s).bd ω) (abs_nonneg _)
  set U_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Q_patch i ω) ^ 2)
  set V_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2)
  have hU_nn : 0 ≤ U_sum := Finset.sum_nonneg fun i _ ↦
    gibbs_nonneg (μ := μ) hW (obs_sq (hQ_obs i)) fun _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V_sum := Finset.sum_nonneg fun i _ ↦
    gibbs_nonneg (μ := μ) hW (obs_sq (hHw_obs i)) fun _ ↦ sq_nonneg _
  have hcross_i : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ Q_patch i ω * Hw i ω) = ∑ s : S, w i s * Ip s s := by
    intro i
    have hpt : (fun ω ↦ Q_patch i ω * Hw i ω) =
        fun ω ↦ ∑ s : S, w i s * (Q_patch i ω * P s ω) := by
      funext ω; dsimp [Hw]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hpt, gibbs_finset_sum Finset.univ hW
      (fun s _ ↦ obs_smul (w i s) (obs_mul (hQ_obs i) (hP_obs s)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [gibbs_smul (w i s) W _]
    by_cases hs : s ∈ B i
    · have hp := hQ_proj i s hs
      dsimp [Ip, P]; simp_rw [← sq]; rw [hp]
    · rw [hw_supp i s hs, zero_mul, zero_mul]
  have hcross_tot : (∑ i : ι, Measure.gibbs μ W (fun ω ↦ Q_patch i ω * Hw i ω)) = A₁ * D := by
    simp_rw [hcross_i]; rw [Finset.sum_comm]
    have h1 : (∑ s : S, ∑ i : ι, w i s * Ip s s) = ∑ s : S, A₁ * Ip s s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_mul, hw_sum1 s]
    rw [h1, ← Finset.mul_sum, ← hD_eq]
  have hquad_nn : ∀ t : ℝ, 0 ≤ t ^ 2 * U_sum - 2 * t * (A₁ * D) + V_sum := by
    intro t
    have hterm : ∀ i : ι, 0 ≤ t ^ 2 * Measure.gibbs μ W (fun ω ↦ (Q_patch i ω) ^ 2) -
        2 * t * Measure.gibbs μ W (fun ω ↦ Q_patch i ω * Hw i ω) +
        Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) := by
      intro i
      have hsq_nn := gibbs_nonneg (μ := μ) hW
        (obs_sq (obs_sub (obs_smul t (hQ_obs i)) (hHw_obs i))) fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (t * Q_patch i ω - Hw i ω) ^ 2) =
          fun ω ↦ (t ^ 2 * (Q_patch i ω) ^ 2 + (-2 * t) * (Q_patch i ω * Hw i ω)) +
            (Hw i ω) ^ 2 := by
        funext ω; ring
      rw [hexp,
        gibbs_add hW
          (obs_add (obs_smul (t ^ 2) (obs_sq (hQ_obs i)))
            (obs_smul (-2 * t) (obs_mul (hQ_obs i) (hHw_obs i))))
          (obs_sq (hHw_obs i)),
        gibbs_add hW (obs_smul (t ^ 2) (obs_sq (hQ_obs i)))
          (obs_smul (-2 * t) (obs_mul (hQ_obs i) (hHw_obs i))),
        gibbs_smul (t ^ 2) W _, gibbs_smul (-2 * t) W _] at hsq_nn
      linarith
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hcross_tot] at hsum; linarith
  have hcs_global : (A₁ * D) ^ 2 ≤ U_sum * V_sum := by
    rcases eq_or_lt_of_le hU_nn with hU0 | hU_pos
    · have hAD0 : A₁ * D = 0 := by
        by_contra hne
        have hD_ne : D ≠ 0 := right_ne_zero_of_mul hne
        have ht := hquad_nn ((V_sum + 1) / (2 * (A₁ * D)))
        rw [← hU0, mul_zero, zero_sub] at ht
        have hmul : 2 * ((V_sum + 1) / (2 * (A₁ * D))) * (A₁ * D) = V_sum + 1 := by
          field_simp [hA₁.ne', hD_ne]
        linarith
      rw [hAD0, ← hU0]; norm_num
    · have ht := hquad_nn ((A₁ * D) / U_sum)
      have hmul : ((A₁ * D) / U_sum) ^ 2 * U_sum - 2 * ((A₁ * D) / U_sum) * (A₁ * D) =
          -((A₁ * D) ^ 2 / U_sum) := by
        field_simp [hU_pos.ne']; ring
      rw [hmul] at ht
      have hle : (A₁ * D) ^ 2 / U_sum ≤ V_sum := by linarith
      rw [div_le_iff₀ hU_pos, mul_comm V_sum U_sum] at hle
      exact hle
  have hΓU_le : Γ * U_sum ≤ (n_cov : ℝ) * D := by
    calc Γ * U_sum
        = ∑ i : ι, Γ * Measure.gibbs μ W (fun ω ↦ (Q_patch i ω) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (P s ω) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hQ_poinc i
      _ = ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [sq]; rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := Finset.sum_comm
      _ ≤ ∑ s : S, (n_cov : ℝ) * Ip s s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov_le s) (hIp_diag_nn s)
      _ = (n_cov : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
  have hn_pos_r : (0 : ℝ) < (n_cov : ℝ) := by exact_mod_cast hn_pos
  have hlow_V : (A₁ ^ 2 / (n_cov : ℝ)) * Γ * D ≤ V_sum := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · rw [← hD0, mul_zero]; exact hV_nn
    · have h1 : Γ * (A₁ * D) ^ 2 ≤ (Γ * U_sum) * V_sum := by
        have := mul_le_mul_of_nonneg_left hcs_global hΓ_nn; linarith
      have h2 : (Γ * U_sum) * V_sum ≤ ((n_cov : ℝ) * D) * V_sum :=
        mul_le_mul_of_nonneg_right hΓU_le hV_nn
      have h3 : D * (A₁ ^ 2 * Γ * D) ≤ D * ((n_cov : ℝ) * V_sum) := by linarith
      have h4 : A₁ ^ 2 * Γ * D ≤ (n_cov : ℝ) * V_sum := le_of_mul_le_mul_left h3 hD_pos
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hn_pos_r]; linarith
  have hV_expand : V_sum = ∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t := by
    have h_each : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) =
        ∑ s : S, ∑ t : S, (w i s * w i t) * Ip s t := by
      intro i
      have hpt : (fun ω ↦ (Hw i ω) ^ 2) =
          fun ω ↦ ∑ s : S, ∑ t : S, (w i s * w i t) * (P s ω * P t ω) := by
        funext ω; dsimp [Hw]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [gibbs_finset_sum Finset.univ hW (fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t)))]
      exact Finset.sum_congr rfl fun t _ ↦ gibbs_smul (w i s * w i t) W _
    unfold V_sum; simp_rw [h_each]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul Finset.univ _ (Ip s t)).symm
  have hw_gap_id : ∀ s t : S,
      A₂ - (∑ i : ι, w i s * w i t) = (1 / 2 : ℝ) * ∑ i : ι, (w i s - w i t) ^ 2 := by
    intro s t
    have hsq : (∑ i : ι, (w i s - w i t) ^ 2) =
        (∑ i : ι, (w i s) ^ 2) + (∑ i : ι, (w i t) ^ 2) - 2 * ∑ i : ι, w i s * w i t := by
      have hpt : ∀ i : ι, (w i s - w i t) ^ 2 =
          (w i s) ^ 2 + (w i t) ^ 2 - 2 * (w i s * w i t) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hw_sum2 s, hw_sum2 t]; ring
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := by
    intro s t
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs s) (hP_obs t))) fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (P s ω + P t ω) ^ 2) =
        fun ω ↦ (P s ω * P s ω + P t ω * P t ω) + 2 * (P s ω * P t ω) := by
      funext ω; ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)))
        (obs_smul 2 (obs_mul (hP_obs s) (hP_obs t))),
      gibbs_add hW (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  have hpair_upper : ∀ s t : S,
      (∑ i : ι, w i s * w i t) * Ip s t ≤
        A₂ * Ip s t +
          if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := by
    intro s t
    have hgap_nn : 0 ≤ A₂ - ∑ i : ι, w i s * w i t := by
      rw [hw_gap_id s t]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hst : s = t
    · subst hst
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      simp_rw [← sq]; rw [hw_sum2 s]
    · by_cases hni : NI s t
      · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        nlinarith [hni_ip s t hst hni]
      · simp only [hst, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        have hdiff_le : A₂ - (∑ i : ι, w i s * w i t) ≤ A₂ * ε_tap := by
          rw [hw_gap_id s t]; linarith [hw_diff s t hst hni]
        have hdiag_nn : 0 ≤ (Ip s s + Ip t t) / 2 := by
          linarith [hIp_diag_nn s, hIp_diag_nn t]
        nlinarith [hIp_cs s t]
  have hpen_sum : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) ≤
      A₂ * ε_tap * (D_int : ℝ) * D := by
    have hsplit : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) =
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) +
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
    have heq_st : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) =
        ∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hc : s ≠ t ∧ ¬ NI s t
      · have hc' : t ≠ s ∧ ¬ NI t s := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm t s h)⟩
        simp [hc, hc']
      · have hc' : ¬ (t ≠ s ∧ ¬ NI t s) := fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm s t h')⟩
        simp [hc, hc']
    rw [hsplit, heq_st]
    have hrow : ∀ s : S, (∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * Ip s s := by
      intro s
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn s)
      have hsub : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NI s t) ⊆ N_int s :=
        fun t ht ↦ hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card s)
    have hsum_le : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * D := by
      calc (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0)
          ≤ ∑ s : S, (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow s
        _ = (D_int : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
    have hcoeff_nn : 0 ≤ A₂ * ε_tap := mul_nonneg hA₂.le hε_nn
    nlinarith
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
      ∑ s : S, ∑ t : S, Ip s t := by
    have hpt : (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
        fun ω ↦ ∑ s : S, ∑ t : S, P s ω * P t ω := by
      funext ω; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum Finset.univ hW fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t)
  have hV_upper : V_sum ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) +
        A₂ * ε_tap * (D_int : ℝ) * D := by
    rw [hV_expand, htot_sq, Finset.mul_sum]
    have h1 : (∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t) ≤
        (∑ s : S, ∑ t : S, A₂ * Ip s t) +
          ∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ ↦ hpair_upper s t
    have h2 : (∑ s : S, ∑ t : S, A₂ * Ip s t) = ∑ s : S, A₂ * ∑ t : S, Ip s t :=
      Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum Finset.univ (Ip s) A₂).symm
    linarith
  have hcomb : (A₁ ^ 2 / (n_cov : ℝ)) * Γ * D ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) +
        A₂ * ε_tap * (D_int : ℝ) * D := hlow_V.trans hV_upper
  have hmul_A2 : A₂ * (((A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * Γ - ε_tap * (D_int : ℝ)) * D) ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) := by
    have hrew : A₂ * (((A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * Γ - ε_tap * (D_int : ℝ)) * D) =
        (A₁ ^ 2 / (n_cov : ℝ)) * Γ * D - A₂ * ε_tap * (D_int : ℝ) * D := by
      field_simp [hn_pos_r.ne', hA₂.ne']
    linarith
  exact le_of_mul_le_mul_left hmul_A2 hA₂

/-- Torus axis separation predicate `dist_{ZMod L}(z, z') ≤ r₀`. -/
def TorusAxisNear (L r₀ : ℕ) (z z' : ZMod L) : Prop :=
  (∃ k : ℕ, k ≤ r₀ ∧ z' = z + (k : ZMod L)) ∨ (∃ k : ℕ, k ≤ r₀ ∧ z = z' + (k : ZMod L))

/-- 4-link cube patch of side `m` anchored at `x₀ : Site4D N`. -/
def cubeLinkPatch4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (m : ℕ)
    (x₀ : Site4D N) : Finset (Link4D N) :=
  Finset.univ.filter fun s : Link4D N ↦ ∀ μ : Fin 4, (s.1 μ - x₀ μ).val < m

private lemma card_filter_cubeLinkPatch4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {m : ℕ} (hmN : ∀ μ : Fin 4, m ≤ N μ) (s : Link4D N) :
    (Finset.univ.filter fun x₀ : Site4D N ↦ s ∈ cubeLinkPatch4D m x₀).card = m ^ 4 := by
  have heq : (Finset.univ.filter fun x₀ : Site4D N ↦ s ∈ cubeLinkPatch4D m x₀).card =
      (Finset.univ.filter fun w : Site4D N ↦ ∀ μ : Fin 4, (w μ).val < m).card := by
    refine Finset.card_bij (fun x₀ _ ↦ fun μ ↦ s.1 μ - x₀ μ)
      (fun x₀ hx₀ ↦ by
        have hm := (Finset.mem_filter.mp hx₀).2
        simp only [cubeLinkPatch4D, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm)
      (fun x₁ _ x₂ _ h ↦ by
        funext μ; have hμ := congrFun h μ; linear_combination -hμ)
      (fun w hw ↦ by
        have hw' := (Finset.mem_filter.mp hw).2
        refine ⟨fun μ ↦ s.1 μ - w μ, ?_, by funext μ; exact sub_sub_cancel _ _⟩
        simp only [cubeLinkPatch4D, Finset.mem_filter, Finset.mem_univ, true_and]
        intro μ; rw [sub_sub_cancel]; exact hw' μ)
  rw [heq]
  have hpi : (Finset.univ.filter fun w : Site4D N ↦ ∀ μ : Fin 4, (w μ).val < m) =
      Fintype.piFinset fun μ : Fin 4 ↦
        (Finset.univ.filter fun z : ZMod (N μ) ↦ z.val < m) := by
    ext w; simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  have h1d : ∀ μ : Fin 4, (Finset.univ.filter fun z : ZMod (N μ) ↦ z.val < m).card = m := by
    intro μ
    have hbij : (Finset.univ.filter fun z : ZMod (N μ) ↦ z.val < m).card =
        (Finset.range m).card :=
      Finset.card_bij (fun (z : ZMod (N μ)) _ ↦ z.val)
        (fun z hz ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h ↦ ZMod.val_injective (N μ) h)
        (fun u hu ↦
          have hu_m : u < m := Finset.mem_range.mp hu
          have hu_N : u < N μ := lt_of_lt_of_le hu_m (hmN μ)
          ⟨(u : ZMod (N μ)), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hu_N]; exact hu_m⟩,
            ZMod.val_natCast_of_lt hu_N⟩)
    rw [hbij, Finset.card_range]
  simp [h1d]

private lemma zmod_sum_profile_eq {L m : ℕ} [NeZero L] (hmL : m ≤ L)
    (ϕ : ℕ → ℝ) (hϕ_out : ∀ u : ℕ, ¬ u < m → ϕ u = 0)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (z : ZMod L) :
    (∑ x₀ : ZMod L, F (ϕ (z - x₀).val)) = ∑ u ∈ Finset.range m, F (ϕ u) := by
  have hshift : (∑ x₀ : ZMod L, F (ϕ (z - x₀).val)) = ∑ w : ZMod L, F (ϕ w.val) :=
    Equiv.sum_comp (Equiv.subLeft z) (fun w : ZMod L ↦ F (ϕ w.val))
  rw [hshift]
  have hbij : (∑ w : ZMod L, F (ϕ w.val)) = ∑ u ∈ Finset.range L, F (ϕ u) :=
    Finset.sum_bij (fun (w : ZMod L) _ ↦ w.val)
      (fun w _ ↦ Finset.mem_range.mpr (ZMod.val_lt w))
      (fun w₁ _ w₂ _ h ↦ ZMod.val_injective L h)
      (fun u hu ↦ ⟨(u : ZMod L), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]; symm
  refine Finset.sum_subset (Finset.range_mono hmL) fun u _ hum ↦ ?_
  rw [hϕ_out u (fun hlt ↦ hum (Finset.mem_range.mpr hlt)), hF0]

private lemma zmod_shift_diff_sq_le_mul_unit {L : ℕ} [NeZero L] (g : ZMod L → ℝ)
    {r₀ : ℕ} {z z' : ZMod L} (hnear : TorusAxisNear L r₀ z z') :
    (∑ x₀ : ZMod L, (g (z - x₀) - g (z' - x₀)) ^ 2) ≤
      (r₀ : ℝ) ^ 2 * ∑ w : ZMod L, (g (w + 1) - g w) ^ 2 := by
  have hunit_nn : 0 ≤ ∑ w : ZMod L, (g (w + 1) - g w) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep : ∀ (a : ZMod L) (k : ℕ),
      (∑ x₀ : ZMod L, (g ((a + (k : ZMod L)) - x₀) - g (a - x₀)) ^ 2) ≤
        (k : ℝ) ^ 2 * ∑ w : ZMod L, (g (w + 1) - g w) ^ 2 := by
    intro a k
    have hsh : (∑ x₀ : ZMod L, (g ((a + (k : ZMod L)) - x₀) - g (a - x₀)) ^ 2) =
        ∑ w : ZMod L, (g (w + (k : ZMod L)) - g w) ^ 2 := by
      have hcongr : ∀ x₀ : ZMod L, (a + (k : ZMod L)) - x₀ = (a - x₀) + (k : ZMod L) :=
        fun _ ↦ by ring
      simp_rw [hcongr]
      exact Equiv.sum_comp (Equiv.subLeft a) (fun w : ZMod L ↦ (g (w + (k : ZMod L)) - g w) ^ 2)
    rw [hsh]
    have hpt : ∀ w : ZMod L,
        (g (w + (k : ZMod L)) - g w) ^ 2 ≤
          (k : ℝ) * ∑ j ∈ Finset.range k,
            (g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L))) ^ 2 := by
      intro w
      have htel : g (w + (k : ZMod L)) - g w =
          ∑ j ∈ Finset.range k, (g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L))) := by
        have h := Finset.sum_range_sub (fun j : ℕ ↦ g (w + (j : ZMod L))) k
        simpa using h.symm
      rw [htel]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range k)
        (f := fun j : ℕ ↦ g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L)))
      simpa using hcs
    calc (∑ w : ZMod L, (g (w + (k : ZMod L)) - g w) ^ 2)
        ≤ ∑ w : ZMod L, (k : ℝ) * ∑ j ∈ Finset.range k,
            (g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L))) ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ hpt w
      _ = (k : ℝ) * ∑ j ∈ Finset.range k, ∑ w : ZMod L,
            (g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (k : ℝ) ^ 2 * ∑ w : ZMod L, (g (w + 1) - g w) ^ 2 := by
          have hj_eq : ∀ j : ℕ, (∑ w : ZMod L,
              (g (w + ((j + 1 : ℕ) : ZMod L)) - g (w + (j : ZMod L))) ^ 2) =
              ∑ u : ZMod L, (g (u + 1) - g u) ^ 2 := by
            intro j
            have hadd1 : ∀ w : ZMod L, w + ((j + 1 : ℕ) : ZMod L) = (w + (j : ZMod L)) + 1 :=
              fun _ ↦ by push_cast; ring
            simp_rw [hadd1]
            exact Equiv.sum_comp (Equiv.addRight (j : ZMod L)) (fun u ↦ (g (u + 1) - g u) ^ 2)
          simp_rw [hj_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rcases hnear with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hsym : (∑ x₀ : ZMod L, (g (z - x₀) - g ((z + (k : ZMod L)) - x₀)) ^ 2) =
        ∑ x₀ : ZMod L, (g ((z + (k : ZMod L)) - x₀) - g (z - x₀)) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsym]
    exact (hstep z k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k)
        (by exact_mod_cast hk) 2) hunit_nn)
  · exact (hstep z' k).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k)
        (by exact_mod_cast hk) 2) hunit_nn)

private lemma prod_four_diff_sq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (f g : ∀ μ : Fin 4, ZMod (N μ) → ℝ) {s₂ c₁ : ℝ} (hs₂ : 0 ≤ s₂) (_hc₁ : 0 ≤ c₁)
    (hf_nn : ∀ μ w, 0 ≤ f μ w) (hg_nn : ∀ μ w, 0 ≤ g μ w)
    (hf_sq : ∀ μ, (∑ w : ZMod (N μ), (f μ w) ^ 2) = s₂)
    (hg_sq : ∀ μ, (∑ w : ZMod (N μ), (g μ w) ^ 2) = s₂)
    (hdiff : ∀ μ, (∑ w : ZMod (N μ), (f μ w - g μ w) ^ 2) ≤ c₁ * s₂) :
    (∑ x₀ : Site4D N, ((∏ μ : Fin 4, f μ (x₀ μ)) - (∏ μ : Fin 4, g μ (x₀ μ))) ^ 2) ≤
      4 * c₁ * s₂ ^ 4 := by
  let I : Fin 4 → ℝ := fun μ ↦ ∑ w : ZMod (N μ), f μ w * g μ w
  have hI_nn : ∀ μ, 0 ≤ I μ := fun μ ↦
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (hf_nn μ w) (hg_nn μ w)
  have hI_gap : ∀ μ, s₂ - I μ = (1 / 2 : ℝ) * ∑ w : ZMod (N μ), (f μ w - g μ w) ^ 2 := by
    intro μ
    have h1 : (∑ w : ZMod (N μ), (f μ w - g μ w) ^ 2) =
        (∑ w, (f μ w) ^ 2) + (∑ w, (g μ w) ^ 2) - 2 * I μ := by
      dsimp [I]
      have hpt : ∀ w, (f μ w - g μ w) ^ 2 = (f μ w) ^ 2 + (g μ w) ^ 2 - 2 * (f μ w * g μ w) :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hf_sq μ, hg_sq μ]; ring
  have hI_le : ∀ μ, I μ ≤ s₂ := fun μ ↦ by
    have : 0 ≤ s₂ - I μ := by
      rw [hI_gap μ]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hI_def_le : ∀ μ, s₂ - I μ ≤ (c₁ / 2) * s₂ := fun μ ↦ by
    rw [hI_gap μ]; linarith [hdiff μ]
  have hF2 : (∑ x₀ : Site4D N, (∏ μ : Fin 4, f μ (x₀ μ)) ^ 2) = s₂ ^ 4 := by
    simp_rw [← Finset.prod_pow]
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ), ∏ μ : Fin 4, (f μ (x₀ μ)) ^ 2) = s₂ ^ 4
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (w : ZMod (N μ)) ↦ (f μ w) ^ 2)).symm]
    simp [hf_sq]
  have hG2 : (∑ x₀ : Site4D N, (∏ μ : Fin 4, g μ (x₀ μ)) ^ 2) = s₂ ^ 4 := by
    simp_rw [← Finset.prod_pow]
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ), ∏ μ : Fin 4, (g μ (x₀ μ)) ^ 2) = s₂ ^ 4
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (w : ZMod (N μ)) ↦ (g μ w) ^ 2)).symm]
    simp [hg_sq]
  have hFG : (∑ x₀ : Site4D N, (∏ μ : Fin 4, f μ (x₀ μ)) * (∏ μ : Fin 4, g μ (x₀ μ))) =
      ∏ μ : Fin 4, I μ := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun μ w ↦ f μ w * g μ w).symm
  have hexp : (∑ x₀ : Site4D N, ((∏ μ : Fin 4, f μ (x₀ μ)) - (∏ μ : Fin 4, g μ (x₀ μ))) ^ 2) =
      2 * (s₂ ^ 4 - ∏ μ : Fin 4, I μ) := by
    have hpt : ∀ x₀ : Site4D N, ((∏ μ, f μ (x₀ μ)) - (∏ μ, g μ (x₀ μ))) ^ 2 =
        (∏ μ, f μ (x₀ μ)) ^ 2 + (∏ μ, g μ (x₀ μ)) ^ 2 -
          2 * ((∏ μ, f μ (x₀ μ)) * (∏ μ, g μ (x₀ μ))) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hF2, hG2, hFG]; ring
  rw [hexp, Fin.prod_univ_four]
  have ht0 : (s₂ - I 0) * s₂ ^ 3 ≤ (c₁ / 2) * s₂ * s₂ ^ 3 :=
    mul_le_mul_of_nonneg_right (hI_def_le 0) (pow_nonneg hs₂ 3)
  have ht1 : I 0 * (s₂ - I 1) * s₂ ^ 2 ≤ s₂ * ((c₁ / 2) * s₂) * s₂ ^ 2 := by
    have h01 : I 0 * (s₂ - I 1) ≤ s₂ * ((c₁ / 2) * s₂) :=
      mul_le_mul (hI_le 0) (hI_def_le 1) (sub_nonneg.mpr (hI_le 1)) hs₂
    exact mul_le_mul_of_nonneg_right h01 (sq_nonneg s₂)
  have ht2 : I 0 * I 1 * (s₂ - I 2) * s₂ ≤ s₂ * s₂ * ((c₁ / 2) * s₂) * s₂ := by
    have h01 : I 0 * I 1 ≤ s₂ * s₂ := mul_le_mul (hI_le 0) (hI_le 1) (hI_nn 1) hs₂
    have h012 : I 0 * I 1 * (s₂ - I 2) ≤ s₂ * s₂ * ((c₁ / 2) * s₂) :=
      mul_le_mul h01 (hI_def_le 2) (sub_nonneg.mpr (hI_le 2)) (mul_nonneg hs₂ hs₂)
    exact mul_le_mul_of_nonneg_right h012 hs₂
  have ht3 : I 0 * I 1 * I 2 * (s₂ - I 3) ≤ s₂ * s₂ * s₂ * ((c₁ / 2) * s₂) := by
    have h01 : I 0 * I 1 ≤ s₂ * s₂ := mul_le_mul (hI_le 0) (hI_le 1) (hI_nn 1) hs₂
    have h012 : I 0 * I 1 * I 2 ≤ s₂ * s₂ * s₂ :=
      mul_le_mul h01 (hI_le 2) (hI_nn 2) (mul_nonneg hs₂ hs₂)
    exact mul_le_mul h012 (hI_def_le 3) (sub_nonneg.mpr (hI_le 3))
      (mul_nonneg (mul_nonneg hs₂ hs₂) hs₂)
  have hid : s₂ ^ 4 - I 0 * I 1 * I 2 * I 3 =
      (s₂ - I 0) * s₂ ^ 3 + I 0 * (s₂ - I 1) * s₂ ^ 2 +
        I 0 * I 1 * (s₂ - I 2) * s₂ + I 0 * I 1 * I 2 * (s₂ - I 3) := by ring
  linarith

private def sineTaper1D (m u : ℕ) : ℝ :=
  if u < m then Real.sin (((u : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1))) else 0

/-- 4D torus sine-tapered patch weight anchored at `x₀ : Site4D N` evaluated on `s : Link4D N`. -/
def sineTaper4DTorus (N : Fin 4 → ℕ) (m : ℕ) (x₀ : Site4D N) (s : Link4D N) : ℝ :=
  ∏ μ : Fin 4, sineTaper1D m (s.1 μ - x₀ μ).val

private lemma sineTaper1D_nonneg (m u : ℕ) : 0 ≤ sineTaper1D m u := by
  unfold sineTaper1D
  split_ifs with hu
  · apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hu_le : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu.le
      have hle : (u : ℝ) + 1 ≤ (m : ℝ) + 1 := by linarith
      calc ((u : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (Real.pi / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg Real.pi_pos.le hm1.le)
        _ = Real.pi := mul_div_cancel₀ _ hm1.ne'
  · exact le_rfl

private lemma sineTaper1D_sum_range (m : ℕ) :
    let θ := Real.pi / ((m : ℝ) + 1)
    (∑ u ∈ Finset.range m, sineTaper1D m u) = Real.cos (θ / 2) / Real.sin (θ / 2) := by
  intro θ
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hθ_lt_pi : θ / 2 < Real.pi := by
    dsimp [θ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hsum_eq : (∑ u ∈ Finset.range m, sineTaper1D m u) =
      ∑ u ∈ Finset.range m, Real.sin (((u : ℝ) + 1) * θ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [sineTaper1D, Finset.mem_range.mp hu, θ]
  rw [hsum_eq, eq_div_iff hsin_ne]
  let f : ℕ → ℝ := fun u ↦ Real.cos (((u : ℝ) + 1 / 2) * θ)
  have htel : ∀ u : ℕ,
      Real.sin (((u : ℝ) + 1) * θ) * (2 * Real.sin (θ / 2)) = f u - f (u + 1) := by
    intro u; dsimp [f]
    have h1 : ((u : ℝ) + 1 / 2) * θ = ((u : ℝ) + 1) * θ - θ / 2 := by ring
    have h2 : (((u + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((u : ℝ) + 1) * θ + θ / 2 := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hmul : (∑ u ∈ Finset.range m, Real.sin (((u : ℝ) + 1) * θ)) * (2 * Real.sin (θ / 2)) =
      ∑ u ∈ Finset.range m, (f u - f (u + 1)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ htel u
  rw [Finset.sum_range_sub' f m] at hmul
  have hf0 : f 0 = Real.cos (θ / 2) := by dsimp [f]; ring_nf
  have hfm : f m = -Real.cos (θ / 2) := by
    dsimp [f]
    have harg : ((m : ℝ) + 1 / 2) * θ = Real.pi - θ / 2 := by
      dsimp [θ]; field_simp [hm1.ne']; ring
    rw [harg, Real.cos_pi_sub]
  linarith

private lemma sineTaper1D_sum_sq_range {m : ℕ} (hm : 1 ≤ m) :
    (∑ u ∈ Finset.range m, (sineTaper1D m u) ^ 2) = ((m : ℝ) + 1) / 2 := by
  set θ := Real.pi / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum_eq : (∑ u ∈ Finset.range m, (sineTaper1D m u) ^ 2) =
      ∑ u ∈ Finset.range m, (Real.sin (((u : ℝ) + 1) * θ)) ^ 2 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [sineTaper1D, Finset.mem_range.mp hu, θ]
  rw [hsum_eq]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_mul,
      Nat.cast_one]
    have hθ : θ = Real.pi / 2 := by dsimp [θ]; ring
    rw [hθ, Real.sin_pi_div_two]; norm_num
  · have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_pi : θ < Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ hm1]
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
    have hhalf : ∀ u : ℕ, (Real.sin (((u : ℝ) + 1) * θ)) ^ 2 =
        (1 - Real.cos ((2 * (u : ℝ) + 2) * θ)) / 2 := by
      intro u
      have harg : (2 * (u : ℝ) + 2) * θ = 2 * (((u : ℝ) + 1) * θ) := by ring
      rw [harg, Real.cos_two_mul, Real.sin_sq]; ring
    simp_rw [hhalf]
    let g : ℕ → ℝ := fun u ↦ Real.sin ((2 * (u : ℝ) + 1) * θ)
    have htel : ∀ u : ℕ,
        2 * Real.cos ((2 * (u : ℝ) + 2) * θ) * Real.sin θ = g (u + 1) - g u := by
      intro u; dsimp [g]
      have h1 : (2 * ((u + 1 : ℕ) : ℝ) + 1) * θ = (2 * (u : ℝ) + 2) * θ + θ := by
        push_cast; ring
      have h2 : (2 * (u : ℝ) + 1) * θ = (2 * (u : ℝ) + 2) * θ - θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hcos_sum : (∑ u ∈ Finset.range m, Real.cos ((2 * (u : ℝ) + 2) * θ)) = -1 := by
      have hmul : 2 * (∑ u ∈ Finset.range m, Real.cos ((2 * (u : ℝ) + 2) * θ)) * Real.sin θ =
          ∑ u ∈ Finset.range m, (g (u + 1) - g u) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ htel u
      rw [Finset.sum_range_sub g m] at hmul
      have hg0 : g 0 = Real.sin θ := by dsimp [g]; ring_nf
      have hgm : g m = -Real.sin θ := by
        dsimp [g]
        have harg : (2 * (m : ℝ) + 1) * θ = 2 * Real.pi - θ := by
          dsimp [θ]; field_simp [hm1.ne']; ring
        rw [harg, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      rw [hg0, hgm] at hmul
      have hlin : (∑ u ∈ Finset.range m, Real.cos ((2 * (u : ℝ) + 2) * θ) + 1) *
          (2 * Real.sin θ) = 0 := by linarith
      rcases mul_eq_zero.mp hlin with h0 | h0
      · linarith
      · exfalso; exact hsin_ne (by linarith)
    have hsplit : (∑ u ∈ Finset.range m, (1 - Real.cos ((2 * (u : ℝ) + 2) * θ)) / 2) =
        ((m : ℝ) - ∑ u ∈ Finset.range m, Real.cos ((2 * (u : ℝ) + 2) * θ)) / 2 := by
      simp_rw [sub_div]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]; ring
    rw [hsplit, hcos_sum]; ring

private lemma sineTaper1D_ratio_ge_eight_div_pi_sq {m : ℕ} (hm : 1 ≤ m) :
    (8 / Real.pi ^ 2) * ((m : ℝ) * (∑ u ∈ Finset.range m, (sineTaper1D m u) ^ 2)) ≤
      (∑ u ∈ Finset.range m, sineTaper1D m u) ^ 2 := by
  rw [sineTaper1D_sum_range m, sineTaper1D_sum_sq_range hm]
  set θ := Real.pi / ((m : ℝ) + 1)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp only [Nat.cast_one]
    have hθ : θ / 2 = Real.pi / 4 := by dsimp [θ]; ring
    rw [hθ, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hgoal : (8 / Real.pi ^ 2) * (1 * ((1 + 1) / 2)) = 8 / Real.pi ^ 2 := by ring
    rw [hgoal, one_pow, div_le_one (by positivity)]; linarith
  · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hθ2_pos : 0 < θ / 2 := by dsimp [θ]; positivity
    have hθ2_lt : θ / 2 < Real.pi := by
      dsimp [θ]; rw [div_div, div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ2_pos hθ2_lt
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hθ2_pos.le
    have hθ2_eq : (θ / 2) ^ 2 = Real.pi ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) := by
      dsimp [θ]; field_simp [hm1.ne']; ring
    have hsin_sq_le : (Real.sin (θ / 2)) ^ 2 ≤ Real.pi ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) :=
      (pow_le_pow_left₀ hsin_pos.le hsin_le 2).trans_eq hθ2_eq
    have hcos_ge : 1 - (θ / 2) ^ 2 / 2 ≤ Real.cos (θ / 2) := Real.one_sub_sq_div_two_le_cos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, hpi_lt]
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hθ2_sq_small : (θ / 2) ^ 2 ≤ 1 / 3 := by
      rw [hθ2_eq, div_le_iff₀ (by positivity)]; nlinarith
    have hcos_sq_ge : 1 - (θ / 2) ^ 2 ≤ (Real.cos (θ / 2)) ^ 2 := by
      have hsq : (1 - (θ / 2) ^ 2 / 2) ^ 2 ≤ (Real.cos (θ / 2)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hcos_ge 2
      exact (by nlinarith : 1 - (θ / 2) ^ 2 ≤ (1 - (θ / 2) ^ 2 / 2) ^ 2).trans hsq
    have hcos_m : (m : ℝ) / ((m : ℝ) + 1) ≤ (Real.cos (θ / 2)) ^ 2 := by
      have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 - Real.pi ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) := by
        rw [le_sub_iff_add_le, div_add_div _ _ hm1.ne' (by positivity),
          div_le_one (by positivity)]; nlinarith
      exact h1.trans (hθ2_eq ▸ hcos_sq_ge)
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hsin_pos)]
    calc (8 / Real.pi ^ 2) * ((m : ℝ) * (((m : ℝ) + 1) / 2)) * (Real.sin (θ / 2)) ^ 2
        ≤ (8 / Real.pi ^ 2) * ((m : ℝ) * (((m : ℝ) + 1) / 2)) *
            (Real.pi ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsin_sq_le (by positivity)
      _ = (m : ℝ) / ((m : ℝ) + 1) := by field_simp [Real.pi_pos.ne', hm1.ne']; ring
      _ ≤ (Real.cos (θ / 2)) ^ 2 := hcos_m

private lemma sineTaper1D_zmod_unit_diff_sq_le {L m : ℕ} [NeZero L] (hm : 1 ≤ m) (hmL : m < L) :
    (∑ w : ZMod L, (sineTaper1D m (w + 1).val - sineTaper1D m w.val) ^ 2) ≤
      (Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2) * ∑ u ∈ Finset.range m, (sineTaper1D m u) ^ 2 := by
  set θ := Real.pi / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm0 : 0 < m := hm
  have hbij : (∑ w : ZMod L, (sineTaper1D m (w + 1).val - sineTaper1D m w.val) ^ 2) =
      ∑ u ∈ Finset.range L,
        (sineTaper1D m (((u : ZMod L) + 1).val) - sineTaper1D m u) ^ 2 :=
    Finset.sum_bij (fun (w : ZMod L) _ ↦ w.val)
      (fun w _ ↦ Finset.mem_range.mpr (ZMod.val_lt w))
      (fun w₁ _ w₂ _ h ↦ ZMod.val_injective L h)
      (fun u hu ↦ ⟨(u : ZMod L), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
      (fun w _ ↦ by rw [ZMod.natCast_zmod_val w])
  rw [hbij, sineTaper1D_sum_sq_range hm]
  let d : ℕ → ℝ := fun j ↦ Real.sin (((j + 1 : ℕ) : ℝ) * θ) - Real.sin ((j : ℝ) * θ)
  have hterm_eq : ∀ u ∈ Finset.range L,
      (sineTaper1D m (((u : ZMod L) + 1).val) - sineTaper1D m u) ^ 2 =
        if u < m then (d (u + 1)) ^ 2
        else if u = L - 1 then (d 0) ^ 2
        else 0 := by
    intro u hu
    have huL : u < L := Finset.mem_range.mp hu
    by_cases hum : u < m
    · simp only [hum, ↓reduceIte, d]
      have hu1_lt_L : u + 1 < L := by omega
      have hcast_u1 : ((u : ZMod L) + 1) = ((u + 1 : ℕ) : ZMod L) := by push_cast; rfl
      have hval : ((u : ZMod L) + 1).val = u + 1 := by
        rw [hcast_u1]; exact ZMod.val_natCast_of_lt hu1_lt_L
      rw [hval]
      by_cases hu1_m : u + 1 < m
      · unfold sineTaper1D
        simp only [hu1_m, hum, ↓reduceIte, θ]; push_cast; ring_nf
      · have heq_m : u + 1 = m := by omega
        unfold sineTaper1D
        simp only [hu1_m, hum, ↓reduceIte]
        have hpi_eq : ((u + 1 + 1 : ℕ) : ℝ) * θ = Real.pi := by
          rw [heq_m]; push_cast; dsimp [θ]; exact mul_div_cancel₀ _ hm1.ne'
        rw [hpi_eq, Real.sin_pi]; dsimp [θ]; push_cast; ring_nf
    · simp only [hum, ↓reduceIte]
      by_cases hu_last : u = L - 1
      · simp only [hu_last, ↓reduceIte, d]
        have hwrap : (((L - 1 : ℕ) : ZMod L) + 1) = 0 := by
          have hL1 : L - 1 + 1 = L := by omega
          calc (((L - 1 : ℕ) : ZMod L) + 1) = ((L - 1 + 1 : ℕ) : ZMod L) := by push_cast; rfl
            _ = (L : ZMod L) := by rw [hL1]
            _ = 0 := ZMod.natCast_self L
        have hge : ¬ (L - 1 < m) := by omega
        rw [hwrap, ZMod.val_zero]; unfold sineTaper1D; simp [hm0, hge, θ]
      · simp only [hu_last, ↓reduceIte]
        have hu1_lt_L : u + 1 < L := by omega
        have hcast_u1 : ((u : ZMod L) + 1) = ((u + 1 : ℕ) : ZMod L) := by push_cast; rfl
        have hval : ((u : ZMod L) + 1).val = u + 1 := by
          rw [hcast_u1]; exact ZMod.val_natCast_of_lt hu1_lt_L
        have hge1 : ¬ (u + 1 < m) := by omega
        rw [hval]; unfold sineTaper1D; simp [hum, hge1]
  have hsum_d : (∑ u ∈ Finset.range L,
      (sineTaper1D m (((u : ZMod L) + 1).val) - sineTaper1D m u) ^ 2) =
      ∑ j ∈ Finset.range (m + 1), (d j) ^ 2 := by
    rw [Finset.sum_congr rfl hterm_eq]
    have hsplitL : Finset.range L = Finset.range m ∪ (Finset.range L \ Finset.range m) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hmL.le)).symm
    rw [hsplitL, Finset.sum_union Finset.disjoint_sdiff]
    have hs1 : (∑ u ∈ Finset.range m,
        if u < m then (d (u + 1)) ^ 2 else if u = L - 1 then (d 0) ^ 2 else 0) =
        ∑ u ∈ Finset.range m, (d (u + 1)) ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by simp [Finset.mem_range.mp hu]
    have hs2 : (∑ u ∈ Finset.range L \ Finset.range m,
        if u < m then (d (u + 1)) ^ 2 else if u = L - 1 then (d 0) ^ 2 else 0) = (d 0) ^ 2 := by
      have hmem : L - 1 ∈ Finset.range L \ Finset.range m := by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmem)]
      · simp [show ¬ (L - 1 < m) by omega]
      · intro u hu hne
        have hum : ¬ u < m := fun hlt ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr hlt)
        have hul : u ≠ L - 1 := by simpa using hne
        simp [hum, hul]
    rw [hs1, hs2, Finset.sum_range_succ']
  rw [hsum_d]
  have hd_half : ∀ j : ℕ, (d j) ^ 2 =
      4 * (Real.sin (θ / 2)) ^ 2 * (Real.cos (((j : ℝ) + 1 / 2) * θ)) ^ 2 := by
    intro j
    have h1 : d j = 2 * Real.sin (θ / 2) * Real.cos (((j : ℝ) + 1 / 2) * θ) := by
      dsimp [d]
      have ha : ((j + 1 : ℕ) : ℝ) * θ = ((j : ℝ) + 1 / 2) * θ + θ / 2 := by push_cast; ring
      have hb : (j : ℝ) * θ = ((j : ℝ) + 1 / 2) * θ - θ / 2 := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    rw [h1]; ring
  simp_rw [hd_half, ← Finset.mul_sum]
  have hcos2_sum : (∑ j ∈ Finset.range (m + 1), (Real.cos (((j : ℝ) + 1 / 2) * θ)) ^ 2) =
      ((m : ℝ) + 1) / 2 := by
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_pi : θ < Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ hm1]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
    have hhalf : ∀ j : ℕ, (Real.cos (((j : ℝ) + 1 / 2) * θ)) ^ 2 =
        (1 + Real.cos ((2 * (j : ℝ) + 1) * θ)) / 2 := by
      intro j
      have harg : (2 * (j : ℝ) + 1) * θ = 2 * (((j : ℝ) + 1 / 2) * θ) := by ring
      rw [harg, Real.cos_two_mul]; ring
    simp_rw [hhalf]
    let g : ℕ → ℝ := fun j ↦ Real.sin (2 * (j : ℝ) * θ)
    have htel : ∀ j : ℕ,
        2 * Real.cos ((2 * (j : ℝ) + 1) * θ) * Real.sin θ = g (j + 1) - g j := by
      intro j; dsimp [g]
      have h1 : 2 * ((j + 1 : ℕ) : ℝ) * θ = (2 * (j : ℝ) + 1) * θ + θ := by push_cast; ring
      have h2 : 2 * (j : ℝ) * θ = (2 * (j : ℝ) + 1) * θ - θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hcos_zero : (∑ j ∈ Finset.range (m + 1), Real.cos ((2 * (j : ℝ) + 1) * θ)) = 0 := by
      have hmul : 2 * (∑ j ∈ Finset.range (m + 1), Real.cos ((2 * (j : ℝ) + 1) * θ)) *
          Real.sin θ = ∑ j ∈ Finset.range (m + 1), (g (j + 1) - g j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ htel j
      rw [Finset.sum_range_sub g (m + 1)] at hmul
      have hg0 : g 0 = 0 := by dsimp [g]; simp
      have hgm1 : g (m + 1) = 0 := by
        dsimp [g]
        have harg : 2 * ((m + 1 : ℕ) : ℝ) * θ = 2 * Real.pi := by
          push_cast; dsimp [θ]; field_simp [hm1.ne']
        rw [harg, Real.sin_two_pi]
      rw [hg0, hgm1, sub_self] at hmul
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exfalso; exact hsin_ne h0
    have hsplit : (∑ j ∈ Finset.range (m + 1), (1 + Real.cos ((2 * (j : ℝ) + 1) * θ)) / 2) =
        (((m : ℝ) + 1) + ∑ j ∈ Finset.range (m + 1), Real.cos ((2 * (j : ℝ) + 1) * θ)) / 2 := by
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_div]
      push_cast; ring
    rw [hsplit, hcos_zero]; ring
  rw [hcos2_sum]
  have hθ2_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hθ2_lt : θ / 2 < Real.pi := by
    dsimp [θ]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ2_pos hθ2_lt
  have hsin_sq : 4 * (Real.sin (θ / 2)) ^ 2 ≤ Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    have hle : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 :=
      pow_le_pow_left₀ hsin_pos.le (Real.sin_le hθ2_pos.le) 2
    have heq : 4 * (θ / 2) ^ 2 = Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      dsimp [θ]; field_simp [hm1.ne']; ring
    linarith
  exact mul_le_mul_of_nonneg_right hsin_sq (by positivity)

private lemma sineTaper4DTorus_moments_and_diff_bounds
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m r₀ : ℕ}
    (hm : 1 ≤ m) (hmN : ∀ μ : Fin 4, m < N μ) :
    let θ := Real.pi / ((m : ℝ) + 1)
    let A₁ := (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 4
    let A₂ := (((m : ℝ) + 1) / 2) ^ 4
    0 < A₁ ∧ 0 < A₂ ∧
    (∀ x₀ s, 0 ≤ sineTaper4DTorus N m x₀ s) ∧
    (∀ x₀ s, s ∉ cubeLinkPatch4D m x₀ → sineTaper4DTorus N m x₀ s = 0) ∧
    (∀ s : Link4D N, (∑ x₀ : Site4D N, sineTaper4DTorus N m x₀ s) = A₁) ∧
    (∀ s : Link4D N, (∑ x₀ : Site4D N, (sineTaper4DTorus N m x₀ s) ^ 2) = A₂) ∧
    ((8 / Real.pi ^ 2) ^ 4 ≤ A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂)) ∧
    (∀ s t : Link4D N, (∀ μ : Fin 4, TorusAxisNear (N μ) r₀ (s.1 μ) (t.1 μ)) →
      (∑ x₀ : Site4D N, (sineTaper4DTorus N m x₀ s - sineTaper4DTorus N m x₀ t) ^ 2) ≤
        (4 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * A₂) := by
  intro θ A₁ A₂
  have hθ2_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hθ2_le : θ / 2 ≤ Real.pi / 4 := by
    dsimp [θ]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hθ2_pos (hθ2_le.trans_lt (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      hθ2_le.trans_lt (by linarith [Real.pi_pos])⟩
  have hA₁_pos : 0 < A₁ := pow_pos (div_pos hcos_pos hsin_pos) 4
  have hA₂_pos : 0 < A₂ := pow_pos (by positivity) 4
  have hout : ∀ u : ℕ, ¬ u < m → sineTaper1D m u = 0 := fun u h ↦ by simp [sineTaper1D, h]
  have hsum1 : ∀ s : Link4D N, (∑ x₀ : Site4D N, sineTaper4DTorus N m x₀ s) = A₁ := by
    intro s; unfold sineTaper4DTorus
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ), ∏ μ : Fin 4, sineTaper1D m (s.1 μ - x₀ μ).val) = A₁
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (z : ZMod (N μ)) ↦
      sineTaper1D m (s.1 μ - z).val)).symm]
    have h1d : ∀ μ : Fin 4, (∑ z : ZMod (N μ), sineTaper1D m (s.1 μ - z).val) =
        Real.cos (θ / 2) / Real.sin (θ / 2) := fun μ ↦ by
      rw [zmod_sum_profile_eq (hmN μ).le (sineTaper1D m) hout (fun x ↦ x) rfl (s.1 μ)]
      exact sineTaper1D_sum_range m
    simp_rw [h1d]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hsum2 : ∀ s : Link4D N, (∑ x₀ : Site4D N, (sineTaper4DTorus N m x₀ s) ^ 2) = A₂ := by
    intro s; unfold sineTaper4DTorus; simp_rw [← Finset.prod_pow]
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ),
      ∏ μ : Fin 4, (sineTaper1D m (s.1 μ - x₀ μ).val) ^ 2) = A₂
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (z : ZMod (N μ)) ↦
      (sineTaper1D m (s.1 μ - z).val) ^ 2)).symm]
    have h1d : ∀ μ : Fin 4, (∑ z : ZMod (N μ), (sineTaper1D m (s.1 μ - z).val) ^ 2) =
        ((m : ℝ) + 1) / 2 := fun μ ↦ by
      rw [zmod_sum_profile_eq (hmN μ).le (sineTaper1D m) hout (fun x ↦ x ^ 2) (by norm_num)
        (s.1 μ)]
      exact sineTaper1D_sum_sq_range hm
    simp_rw [h1d]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hrat : (8 / Real.pi ^ 2) ^ 4 ≤ A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂) := by
    have h1d := sineTaper1D_ratio_ge_eight_div_pi_sq hm
    rw [sineTaper1D_sum_range m, sineTaper1D_sum_sq_range hm] at h1d
    set q₁ := Real.cos (θ / 2) / Real.sin (θ / 2)
    set s₂ := ((m : ℝ) + 1) / 2
    have hden1 : (0 : ℝ) < (m : ℝ) * s₂ := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      dsimp [s₂]; positivity
    have hle1 : 8 / Real.pi ^ 2 ≤ q₁ ^ 2 / ((m : ℝ) * s₂) := (le_div_iff₀ hden1).mpr h1d
    have hp4 := pow_le_pow_left₀ (by positivity) hle1 4
    have heq4 : (q₁ ^ 2 / ((m : ℝ) * s₂)) ^ 4 = A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂) := by
      rw [div_pow, ← pow_mul, mul_pow]
      dsimp [A₁, A₂, q₁, s₂]; rw [← pow_mul]; push_cast; rfl
    exact hp4.trans_eq heq4
  refine ⟨hA₁_pos, hA₂_pos,
    fun x₀ s ↦ Finset.prod_nonneg fun μ _ ↦ sineTaper1D_nonneg m _,
    fun x₀ s hs ↦ ?_, hsum1, hsum2, hrat, fun s t hnear ↦ ?_⟩
  · have hnot : ¬ ∀ μ : Fin 4, (s.1 μ - x₀ μ).val < m := fun hall ↦
      hs (by simp [cubeLinkPatch4D, hall])
    obtain ⟨μ₀, hμ₀⟩ := Classical.not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [sineTaper1D, hμ₀])
  · set s₂ := ((m : ℝ) + 1) / 2
    set c₁ := Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2
    have hdiff_μ : ∀ μ : Fin 4,
        (∑ z : ZMod (N μ), (sineTaper1D m (s.1 μ - z).val - sineTaper1D m (t.1 μ - z).val) ^ 2) ≤
          c₁ * s₂ := by
      intro μ
      have hsh := zmod_shift_diff_sq_le_mul_unit (fun w : ZMod (N μ) ↦ sineTaper1D m w.val)
        (hnear μ)
      have hunit := sineTaper1D_zmod_unit_diff_sq_le (L := N μ) hm (hmN μ)
      rw [sineTaper1D_sum_sq_range hm] at hunit
      calc (∑ z : ZMod (N μ),
            (sineTaper1D m (s.1 μ - z).val - sineTaper1D m (t.1 μ - z).val) ^ 2)
          ≤ (r₀ : ℝ) ^ 2 * ((Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2) * s₂) :=
            hsh.trans (mul_le_mul_of_nonneg_left hunit (sq_nonneg _))
        _ = c₁ * s₂ := by dsimp [c₁, s₂]; ring
    have hprod := prod_four_diff_sq_le (N := N)
      (fun μ w ↦ sineTaper1D m (s.1 μ - w).val)
      (fun μ w ↦ sineTaper1D m (t.1 μ - w).val)
      (by dsimp [s₂]; positivity) (by dsimp [c₁]; positivity)
      (fun _ _ ↦ sineTaper1D_nonneg m _) (fun _ _ ↦ sineTaper1D_nonneg m _)
      (fun μ ↦ by
        rw [zmod_sum_profile_eq (hmN μ).le (sineTaper1D m) hout (fun x ↦ x ^ 2) (by norm_num) _]
        exact sineTaper1D_sum_sq_range hm)
      (fun μ ↦ by
        rw [zmod_sum_profile_eq (hmN μ).le (sineTaper1D m) hout (fun x ↦ x ^ 2) (by norm_num) _]
        exact sineTaper1D_sum_sq_range hm)
      hdiff_μ
    calc (∑ x₀ : Site4D N, (sineTaper4DTorus N m x₀ s - sineTaper4DTorus N m x₀ t) ^ 2)
        ≤ 4 * c₁ * s₂ ^ 4 := hprod
      _ = (4 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * A₂ := by
          dsimp [c₁, s₂, A₂]; ring

private def parabola1D (m u : ℕ) : ℝ :=
  if u < m then ((u : ℝ) + 1) * ((m : ℝ) - (u : ℝ)) else 0

/-- 4D torus parabolic-tapered patch weight anchored at `x₀ : Site4D N` on `s : Link4D N`. -/
def parabola4DTorus (N : Fin 4 → ℕ) (m : ℕ) (x₀ : Site4D N) (s : Link4D N) : ℝ :=
  ∏ μ : Fin 4, parabola1D m (s.1 μ - x₀ μ).val

private lemma sum_range_pow1 (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow2 (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow3 (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 3) = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_pow4 (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 4) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) *
        (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma parabola1D_nonneg (m u : ℕ) : 0 ≤ parabola1D m u := by
  unfold parabola1D
  split_ifs with hu
  · have hle : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu.le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  · exact le_rfl

private lemma parabola1D_moments_eq (m : ℕ) :
    (∑ u ∈ Finset.range m, parabola1D m u) =
      (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6 ∧
    (∑ u ∈ Finset.range m, (parabola1D m u) ^ 2) =
      (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
        ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30 := by
  refine ⟨?_, ?_⟩
  · have h1 : (∑ u ∈ Finset.range m, parabola1D m u) =
        ∑ u ∈ Finset.range m, ((m : ℝ) + ((m : ℝ) - 1) * (u : ℝ) - (u : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [parabola1D, Finset.mem_range.mp hu, ↓reduceIte]; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, sum_range_pow1, sum_range_pow2]; ring
  · have h2 : (∑ u ∈ Finset.range m, (parabola1D m u) ^ 2) =
        ∑ u ∈ Finset.range m,
          ((m : ℝ) ^ 2 + 2 * (m : ℝ) * ((m : ℝ) - 1) * (u : ℝ) +
            ((m : ℝ) ^ 2 - 4 * (m : ℝ) + 1) * (u : ℝ) ^ 2 -
            2 * ((m : ℝ) - 1) * (u : ℝ) ^ 3 + (u : ℝ) ^ 4) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [parabola1D, Finset.mem_range.mp hu, ↓reduceIte]; ring
    rw [h2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, sum_range_pow1, sum_range_pow2, sum_range_pow3,
      sum_range_pow4]; ring

private lemma parabola1D_zmod_unit_diff_sq_le {L m : ℕ} [NeZero L] (hm : 1 ≤ m) (hmL : m < L) :
    (∑ w : ZMod L, (parabola1D m (w + 1).val - parabola1D m w.val) ^ 2) ≤
      (10 / ((m : ℝ) + 1) ^ 2) * ∑ u ∈ Finset.range m, (parabola1D m u) ^ 2 := by
  have hm0 : 0 < m := hm
  have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; push_cast; rfl
  have hbij : (∑ w : ZMod L, (parabola1D m (w + 1).val - parabola1D m w.val) ^ 2) =
      ∑ u ∈ Finset.range L,
        (parabola1D m (((u : ZMod L) + 1).val) - parabola1D m u) ^ 2 :=
    Finset.sum_bij (fun (w : ZMod L) _ ↦ w.val)
      (fun w _ ↦ Finset.mem_range.mpr (ZMod.val_lt w))
      (fun w₁ _ w₂ _ h ↦ ZMod.val_injective L h)
      (fun u hu ↦ ⟨(u : ZMod L), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
      (fun w _ ↦ by rw [ZMod.natCast_zmod_val w])
  rw [hbij, (parabola1D_moments_eq m).2]
  have hterm : ∀ u ∈ Finset.range L,
      (parabola1D m (((u : ZMod L) + 1).val) - parabola1D m u) ^ 2 =
        if u < m - 1 then ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2
        else if u = m - 1 then (m : ℝ) ^ 2
        else if u = L - 1 then (m : ℝ) ^ 2
        else 0 := by
    intro u hu
    have huL : u < L := Finset.mem_range.mp hu
    by_cases hu1 : u < m - 1
    · simp only [hu1, ↓reduceIte]
      have hum : u < m := by omega
      have hu1_m : u + 1 < m := by omega
      have hcast_u1 : ((u : ZMod L) + 1) = ((u + 1 : ℕ) : ZMod L) := by push_cast; rfl
      have hval : ((u : ZMod L) + 1).val = u + 1 := by
        rw [hcast_u1]; exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]; unfold parabola1D; simp only [hu1_m, hum, ↓reduceIte]; push_cast; ring
    · simp only [hu1, ↓reduceIte]
      by_cases hu_m1 : u = m - 1
      · simp only [hu_m1, ↓reduceIte]
        have hm1_lt_m : m - 1 < m := by omega
        have hm1_add : m - 1 + 1 = m := by omega
        have hcast_mm : (((m - 1 : ℕ) : ZMod L) + 1) = ((m - 1 + 1 : ℕ) : ZMod L) := by
          push_cast; rfl
        have hval : (((m - 1 : ℕ) : ZMod L) + 1).val = m := by
          rw [hcast_mm, hm1_add]; exact ZMod.val_natCast_of_lt hmL
        rw [hval]; unfold parabola1D
        simp only [lt_irrefl m, hm1_lt_m, ↓reduceIte]; rw [hcast_m1]; ring
      · simp only [hu_m1, ↓reduceIte]
        by_cases hu_last : u = L - 1
        · simp only [hu_last, ↓reduceIte]
          have hwrap : (((L - 1 : ℕ) : ZMod L) + 1) = 0 := by
            have hL1 : L - 1 + 1 = L := by omega
            calc (((L - 1 : ℕ) : ZMod L) + 1) = ((L - 1 + 1 : ℕ) : ZMod L) := by push_cast; rfl
              _ = (L : ZMod L) := by rw [hL1]
              _ = 0 := ZMod.natCast_self L
          have hge : ¬ (L - 1 < m) := by omega
          rw [hwrap, ZMod.val_zero]; unfold parabola1D; simp [hm0, hge]
        · simp only [hu_last, ↓reduceIte]
          have hge0 : ¬ u < m := by omega
          have hge1 : ¬ (u + 1 < m) := by omega
          have hcast_u1 : ((u : ZMod L) + 1) = ((u + 1 : ℕ) : ZMod L) := by push_cast; rfl
          have hval : ((u : ZMod L) + 1).val = u + 1 := by
            rw [hcast_u1]; exact ZMod.val_natCast_of_lt (by omega)
          rw [hval]; unfold parabola1D; simp [hge0, hge1]
  have hd2_eq : (∑ u ∈ Finset.range L,
      (parabola1D m (((u : ZMod L) + 1).val) - parabola1D m u) ^ 2) =
      (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3 := by
    rw [Finset.sum_congr rfl hterm]
    have hsplit1 : Finset.range L = Finset.range m ∪ (Finset.range L \ Finset.range m) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hmL.le)).symm
    rw [hsplit1, Finset.sum_union Finset.disjoint_sdiff]
    have hs_tail : (∑ u ∈ Finset.range L \ Finset.range m,
        if u < m - 1 then ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2
        else if u = m - 1 then (m : ℝ) ^ 2
        else if u = L - 1 then (m : ℝ) ^ 2 else 0) = (m : ℝ) ^ 2 := by
      have hmem : L - 1 ∈ Finset.range L \ Finset.range m := by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmem)]
      · simp [show ¬ (L - 1 < m - 1) by omega, show L - 1 ≠ m - 1 by omega]
      · intro u hu hne
        have _hum : ¬ u < m := fun hlt ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr hlt)
        have hul : u ≠ L - 1 := by simpa using hne
        simp [show ¬ u < m - 1 by omega, show u ≠ m - 1 by omega, hul]
    have hm_succ : m = (m - 1) + 1 := by omega
    have hs_head : (∑ u ∈ Finset.range m,
        if u < m - 1 then ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2
        else if u = m - 1 then (m : ℝ) ^ 2
        else if u = L - 1 then (m : ℝ) ^ 2 else 0) =
        (∑ u ∈ Finset.range (m - 1), ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2) + (m : ℝ) ^ 2 := by
      let f_in : ℕ → ℝ := fun u ↦
        if u < m - 1 then ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2
        else if u = m - 1 then (m : ℝ) ^ 2
        else if u = L - 1 then (m : ℝ) ^ 2 else 0
      change (∑ u ∈ Finset.range m, f_in u) = _
      rw [hm_succ, Finset.sum_range_succ, ← hm_succ]
      congr 1
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        dsimp [f_in]; simp [Finset.mem_range.mp hu]
      · dsimp [f_in]; simp
    rw [hs_head, hs_tail]
    have hpoly : (∑ u ∈ Finset.range (m - 1), ((m : ℝ) - 2 - 2 * (u : ℝ)) ^ 2) =
        ∑ u ∈ Finset.range (m - 1),
          (((m : ℝ) - 2) ^ 2 - 4 * ((m : ℝ) - 2) * (u : ℝ) + 4 * (u : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_pow1, sum_range_pow2, hcast_m1]; ring
  rw [hd2_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma parabola4DTorus_moments_and_diff_bounds
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m r₀ : ℕ}
    (hm : 1 ≤ m) (hmN : ∀ μ : Fin 4, m < N μ) :
    let A₁ := ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) ^ 4
    let A₂ := ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
      ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30) ^ 4
    0 < A₁ ∧ 0 < A₂ ∧
    (∀ x₀ s, 0 ≤ parabola4DTorus N m x₀ s) ∧
    (∀ x₀ s, s ∉ cubeLinkPatch4D m x₀ → parabola4DTorus N m x₀ s = 0) ∧
    (∀ s : Link4D N, (∑ x₀ : Site4D N, parabola4DTorus N m x₀ s) = A₁) ∧
    (∀ s : Link4D N, (∑ x₀ : Site4D N, (parabola4DTorus N m x₀ s) ^ 2) = A₂) ∧
    ((5 / 6 : ℝ) ^ 4 ≤ A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂)) ∧
    (∀ s t : Link4D N, (∀ μ : Fin 4, TorusAxisNear (N μ) r₀ (s.1 μ) (t.1 μ)) →
      (∑ x₀ : Site4D N, (parabola4DTorus N m x₀ s - parabola4DTorus N m x₀ t) ^ 2) ≤
        (40 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * A₂) := by
  intro A₁ A₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hA₁_pos : 0 < A₁ := pow_pos (by positivity) 4
  have hA₂_pos : 0 < A₂ := pow_pos (by positivity) 4
  have hout : ∀ u : ℕ, ¬ u < m → parabola1D m u = 0 := fun u h ↦ by simp [parabola1D, h]
  have hsum1 : ∀ s : Link4D N, (∑ x₀ : Site4D N, parabola4DTorus N m x₀ s) = A₁ := by
    intro s; unfold parabola4DTorus
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ), ∏ μ : Fin 4, parabola1D m (s.1 μ - x₀ μ).val) = A₁
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (z : ZMod (N μ)) ↦
      parabola1D m (s.1 μ - z).val)).symm]
    have h1d : ∀ μ : Fin 4, (∑ z : ZMod (N μ), parabola1D m (s.1 μ - z).val) =
        (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6 := fun μ ↦ by
      rw [zmod_sum_profile_eq (hmN μ).le (parabola1D m) hout (fun x ↦ x) rfl (s.1 μ)]
      exact (parabola1D_moments_eq m).1
    simp_rw [h1d]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hsum2 : ∀ s : Link4D N, (∑ x₀ : Site4D N, (parabola4DTorus N m x₀ s) ^ 2) = A₂ := by
    intro s; unfold parabola4DTorus; simp_rw [← Finset.prod_pow]
    change (∑ x₀ : ∀ μ : Fin 4, ZMod (N μ),
      ∏ μ : Fin 4, (parabola1D m (s.1 μ - x₀ μ).val) ^ 2) = A₂
    rw [(Fintype.prod_sum (fun (μ : Fin 4) (z : ZMod (N μ)) ↦
      (parabola1D m (s.1 μ - z).val) ^ 2)).symm]
    have h1d : ∀ μ : Fin 4, (∑ z : ZMod (N μ), (parabola1D m (s.1 μ - z).val) ^ 2) =
        (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
          ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30 := fun μ ↦ by
      rw [zmod_sum_profile_eq (hmN μ).le (parabola1D m) hout (fun x ↦ x ^ 2) (by norm_num)
        (s.1 μ)]
      exact (parabola1D_moments_eq m).2
    simp_rw [h1d]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hrat : (5 / 6 : ℝ) ^ 4 ≤ A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂) := by
    set s₁ := (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6
    set s₂ := (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
      ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30
    have hs₂_pos : 0 < s₂ := by dsimp [s₂]; positivity
    have hle1 : (5 / 6 : ℝ) ≤ s₁ ^ 2 / ((m : ℝ) * s₂) := by
      rw [le_div_iff₀ (mul_pos hm_pos hs₂_pos)]; dsimp [s₁, s₂]; nlinarith [sq_nonneg (m : ℝ)]
    have hp4 := pow_le_pow_left₀ (by norm_num) hle1 4
    have heq4 : (s₁ ^ 2 / ((m : ℝ) * s₂)) ^ 4 = A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂) := by
      rw [div_pow, ← pow_mul, mul_pow]
      dsimp [A₁, A₂, s₁, s₂]; rw [← pow_mul]; push_cast; rfl
    exact hp4.trans_eq heq4
  refine ⟨hA₁_pos, hA₂_pos,
    fun x₀ s ↦ Finset.prod_nonneg fun μ _ ↦ parabola1D_nonneg m _,
    fun x₀ s hs ↦ ?_, hsum1, hsum2, hrat, fun s t hnear ↦ ?_⟩
  · have hnot : ¬ ∀ μ : Fin 4, (s.1 μ - x₀ μ).val < m := fun hall ↦
      hs (by simp [cubeLinkPatch4D, hall])
    obtain ⟨μ₀, hμ₀⟩ := Classical.not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [parabola1D, hμ₀])
  · set s₂ := (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
      ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30
    set c₁ := 10 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2
    have hdiff_μ : ∀ μ : Fin 4,
        (∑ z : ZMod (N μ), (parabola1D m (s.1 μ - z).val - parabola1D m (t.1 μ - z).val) ^ 2) ≤
          c₁ * s₂ := by
      intro μ
      have hsh := zmod_shift_diff_sq_le_mul_unit (fun w : ZMod (N μ) ↦ parabola1D m w.val)
        (hnear μ)
      have hunit := parabola1D_zmod_unit_diff_sq_le (L := N μ) hm (hmN μ)
      rw [(parabola1D_moments_eq m).2] at hunit
      calc (∑ z : ZMod (N μ),
            (parabola1D m (s.1 μ - z).val - parabola1D m (t.1 μ - z).val) ^ 2)
          ≤ (r₀ : ℝ) ^ 2 * ((10 / ((m : ℝ) + 1) ^ 2) * s₂) :=
            hsh.trans (mul_le_mul_of_nonneg_left hunit (sq_nonneg _))
        _ = c₁ * s₂ := by dsimp [c₁, s₂]; ring
    have hprod := prod_four_diff_sq_le (N := N)
      (fun μ w ↦ parabola1D m (s.1 μ - w).val)
      (fun μ w ↦ parabola1D m (t.1 μ - w).val)
      (by dsimp [s₂]; positivity) (by dsimp [c₁]; positivity)
      (fun _ _ ↦ parabola1D_nonneg m _) (fun _ _ ↦ parabola1D_nonneg m _)
      (fun μ ↦ by
        rw [zmod_sum_profile_eq (hmN μ).le (parabola1D m) hout (fun x ↦ x ^ 2) (by norm_num) _]
        exact (parabola1D_moments_eq m).2)
      (fun μ ↦ by
        rw [zmod_sum_profile_eq (hmN μ).le (parabola1D m) hout (fun x ↦ x ^ 2) (by norm_num) _]
        exact (parabola1D_moments_eq m).2)
      hdiff_μ
    calc (∑ x₀ : Site4D N, (parabola4DTorus N m x₀ s - parabola4DTorus N m x₀ t) ^ 2)
        ≤ 4 * c₁ * s₂ ^ 4 := hprod
      _ = (40 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * A₂ := by
          dsimp [c₁, s₂, A₂]; ring

/-- **TTCD1b (`sineTapered_torus_operatorSq_of_patch_gap`):**
    4D torus sine-tapered `O(r₀² / (m + 1)²)` operator-square bound with zero translation-invariance
    hypothesis on `W`. -/
theorem sineTapered_torus_operatorSq_of_patch_gap
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (Link4D N → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (NI : Link4D N → Link4D N → Prop) (N_int : Link4D N → Finset (Link4D N))
    {m r₀ D_int : ℕ} (hm : 1 ≤ m) (hmN : ∀ μ : Fin 4, m < N μ)
    {Γ : ℝ} (hΓ_nn : 0 ≤ Γ)
    (hni_symm : ∀ s t, NI s t → NI t s)
    (hnear_of_int : ∀ s t : Link4D N, s ≠ t → ¬ NI s t →
      ∀ μ : Fin 4, TorusAxisNear (N μ) r₀ (s.1 μ) (t.1 μ))
    (hdeg_sub : ∀ s t : Link4D N, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : Link4D N, (N_int s).card ≤ D_int)
    {g : (Link4D N → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : Link4D N, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) *
        (g ω - Measure.condExp μ W t g ω)))
    (Q_patch : Site4D N → (Link4D N → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ x₀ : Site4D N, Measure.Obs (Q_patch x₀) KQ)
    (hQ_proj : ∀ (x₀ : Site4D N), ∀ s ∈ cubeLinkPatch4D m x₀,
      Measure.gibbs μ W (fun ω ↦ Q_patch x₀ ω * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2))
    (hQ_poinc : ∀ x₀ : Site4D N,
      Γ * Measure.gibbs μ W (fun ω ↦ (Q_patch x₀ ω) ^ 2) ≤
        ∑ s ∈ cubeLinkPatch4D m x₀,
          Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :
    (((8 / Real.pi ^ 2) ^ 4 * Γ) -
        (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * (D_int : ℝ)) *
      heatBathDirichlet μ W g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : Link4D N, (g ω - Measure.condExp μ W s g ω)) ^ 2) := by
  obtain ⟨hA₁, hA₂, _hnn, hsupp, hsum1, hsum2, hrat, hdiff⟩ :=
    sineTaper4DTorus_moments_and_diff_bounds (N := N) (r₀ := r₀) hm hmN
  set θ := Real.pi / ((m : ℝ) + 1)
  set A₁ := (Real.cos (θ / 2) / Real.sin (θ / 2)) ^ 4
  set A₂ := (((m : ℝ) + 1) / 2) ^ 4
  set ε_tap := 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2
  have hn_pos : 1 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hcov : ∀ s : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ s ∈ cubeLinkPatch4D m x₀).card ≤ m ^ 4 :=
    fun s ↦ (card_filter_cubeLinkPatch4D (fun μ ↦ (hmN μ).le) s).le
  have hop := tapered_operatorSq_of_patch_fluct μ hW (cubeLinkPatch4D m) NI N_int
    (sineTaper4DTorus N m) (A₁ := A₁) (A₂ := A₂) (ε_tap := ε_tap) (Γ := Γ)
    hn_pos hA₁ hA₂ (by positivity) hΓ_nn
    hsupp hsum1 hsum2
    (fun s t hst hni ↦ (hdiff s t (hnear_of_int s t hst hni)).trans_eq (by ring))
    hcov hni_symm hdeg_sub hdeg_card hg hni_ip Q_patch hQ_obs hQ_proj hQ_poinc
  have hD_nn : 0 ≤ heatBathDirichlet μ W g :=
    Finset.sum_nonneg fun s _ ↦
      gibbs_nonneg (μ := μ) hW (obs_sq (ttcd_obs_fluct μ hW s hg)) fun _ ↦ sq_nonneg _
  have hcoef_le : ((8 / Real.pi ^ 2) ^ 4 * Γ - ε_tap * (D_int : ℝ)) ≤
      ((A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂)) * Γ - ε_tap * (D_int : ℝ)) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hrat hΓ_nn) _
  exact (mul_le_mul_of_nonneg_right hcoef_le hD_nn).trans hop

/-- **TTCD1c (`parabolaTapered_torus_operatorSq_of_patch_gap`):**
    4D torus parabolic-tapered `(5 / 6)⁴ Γ - 20 r₀² D_int / (m + 1)²` operator-square bound. -/
theorem parabolaTapered_torus_operatorSq_of_patch_gap
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (Link4D N → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (NI : Link4D N → Link4D N → Prop) (N_int : Link4D N → Finset (Link4D N))
    {m r₀ D_int : ℕ} (hm : 1 ≤ m) (hmN : ∀ μ : Fin 4, m < N μ)
    {Γ : ℝ} (hΓ_nn : 0 ≤ Γ)
    (hni_symm : ∀ s t, NI s t → NI t s)
    (hnear_of_int : ∀ s t : Link4D N, s ≠ t → ¬ NI s t →
      ∀ μ : Fin 4, TorusAxisNear (N μ) r₀ (s.1 μ) (t.1 μ))
    (hdeg_sub : ∀ s t : Link4D N, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : Link4D N, (N_int s).card ≤ D_int)
    {g : (Link4D N → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : Link4D N, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) *
        (g ω - Measure.condExp μ W t g ω)))
    (Q_patch : Site4D N → (Link4D N → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ x₀ : Site4D N, Measure.Obs (Q_patch x₀) KQ)
    (hQ_proj : ∀ (x₀ : Site4D N), ∀ s ∈ cubeLinkPatch4D m x₀,
      Measure.gibbs μ W (fun ω ↦ Q_patch x₀ ω * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2))
    (hQ_poinc : ∀ x₀ : Site4D N,
      Γ * Measure.gibbs μ W (fun ω ↦ (Q_patch x₀ ω) ^ 2) ≤
        ∑ s ∈ cubeLinkPatch4D m x₀,
          Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :
    (((5 / 6 : ℝ) ^ 4 * Γ) -
        (20 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * (D_int : ℝ)) *
      heatBathDirichlet μ W g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : Link4D N, (g ω - Measure.condExp μ W s g ω)) ^ 2) := by
  obtain ⟨hA₁, hA₂, _hnn, hsupp, hsum1, hsum2, hrat, hdiff⟩ :=
    parabola4DTorus_moments_and_diff_bounds (N := N) (r₀ := r₀) hm hmN
  set A₁ := ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) ^ 4
  set A₂ := ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) *
    ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 2) / 30) ^ 4
  set ε_tap := 20 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2
  have hn_pos : 1 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hcov : ∀ s : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ s ∈ cubeLinkPatch4D m x₀).card ≤ m ^ 4 :=
    fun s ↦ (card_filter_cubeLinkPatch4D (fun μ ↦ (hmN μ).le) s).le
  have hop := tapered_operatorSq_of_patch_fluct μ hW (cubeLinkPatch4D m) NI N_int
    (parabola4DTorus N m) (A₁ := A₁) (A₂ := A₂) (ε_tap := ε_tap) (Γ := Γ)
    hn_pos hA₁ hA₂ (by positivity) hΓ_nn
    hsupp hsum1 hsum2
    (fun s t hst hni ↦ (hdiff s t (hnear_of_int s t hst hni)).trans_eq (by ring))
    hcov hni_symm hdeg_sub hdeg_card hg hni_ip Q_patch hQ_obs hQ_proj hQ_poinc
  have hD_nn : 0 ≤ heatBathDirichlet μ W g :=
    Finset.sum_nonneg fun s _ ↦
      gibbs_nonneg (μ := μ) hW (obs_sq (ttcd_obs_fluct μ hW s hg)) fun _ ↦ sq_nonneg _
  have hcoef_le : ((5 / 6 : ℝ) ^ 4 * Γ - ε_tap * (D_int : ℝ)) ≤
      ((A₁ ^ 2 / (((m ^ 4 : ℕ) : ℝ) * A₂)) * Γ - ε_tap * (D_int : ℝ)) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hrat hΓ_nn) _
  exact (mul_le_mul_of_nonneg_right hcoef_le hD_nn).trans hop

/-! ### Shared `dressedCutMidBoltzmann4D` Range-`r₀` Interaction & `condExpSub` Helpers -/

private def ttcdPatchLinksAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ) (z : Site4D N) :
    Finset (Link4D N) :=
  Finset.univ.image fun p : PatchLinkIdx r₀ ↦ (offsetSite4D z p.1, p.2)

private lemma ttcd_dressedCutMid_graph
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ) :
    let W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
    (∃ mW MW : ℝ, Measure.Weight W mW MW) ∧
    ∃ N_int : Link4D N → Finset (Link4D N),
      (∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ → e₂ ∈ N_int e₁) ∧
      (∀ e : Link4D N, (N_int e).card ≤ 4 * (r₀ + 1) ^ 8) ∧
      (∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
        ∀ ρ : Fin 4, TorusAxisNear (N ρ) r₀ (e₁.1 ρ) (e₂.1 ρ)) := by
  classical
  dsimp only
  set W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
  -- 1. `Measure.Weight W`
  have hst_cont : ∀ z : Site4D N, Continuous (dressedSiteTerm s β c_rect Φ z) :=
    fun z ↦ continuous_dressedSiteTerm hs β c_rect hΦ z
  have hW_meas : Measurable W := by
    unfold W dressedCutMidBoltzmann4D
    exact (Real.continuous_exp.comp
      (continuous_finsetSum _ fun z _ ↦ continuous_const.mul (hst_cont z))).measurable
  set K_st : ℝ := |β| * (16 * |b|) + |c_rect| * (16 * |b|) + |B_Φ|
  set M_exp : ℝ := (Fintype.card (Site4D N) : ℝ) * ((|τ| + |u| + 1) * K_st)
  have hst_bd : ∀ (z : Site4D N) (U : Link4D N → G),
      |dressedSiteTerm s β c_rect Φ z U| ≤ K_st := fun z U ↦ by
    unfold dressedSiteTerm
    have hb_nn : 0 ≤ |b| := abs_nonneg b
    have hcard_pq : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≤ 16 := by
      calc Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }
          ≤ Fintype.card (Fin 4 × Fin 4) := Fintype.card_subtype_le _
        _ = 16 := by decide
    set S_p : ℝ := ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (z, pq))
    set S_r : ℝ := ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      s (KoteckyPreissSymanzikDress4D.rect1x2Holonomy4D U z μ ν)
    have h1 : |S_p| ≤ 16 * |b| := by
      calc |S_p|
          ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, |s (plaquetteHolonomy4D U (z, pq))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, |b| :=
            Finset.sum_le_sum fun _ _ ↦ (hb _).trans (le_abs_self b)
        _ = (Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } : ℝ) * |b| := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ 16 * |b| := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pq) hb_nn
    have h2 : |S_r| ≤ 16 * |b| := by
      calc |S_r|
          ≤ ∑ μ : Fin 4, |∑ ν ∈ Finset.univ.erase μ,
              s (KoteckyPreissSymanzikDress4D.rect1x2Holonomy4D U z μ ν)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, |b| :=
            Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ (hb _).trans (le_abs_self b))
        _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, |b| :=
            Finset.sum_le_sum fun μ _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset μ Finset.univ)
                fun _ _ _ ↦ hb_nn
        _ = 16 * |b| := by simp; ring
    have hp : |β * S_p| ≤ |β| * (16 * |b|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have hr : |c_rect * S_r| ≤ |c_rect| * (16 * |b|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c_rect)
    have hφ : |Φ (patchAt4D r₀ U z)| ≤ |B_Φ| := (hΦb _).trans (le_abs_self B_Φ)
    calc |β * S_p + c_rect * S_r + Φ (patchAt4D r₀ U z)|
        ≤ |β * S_p + c_rect * S_r| + |Φ (patchAt4D r₀ U z)| := abs_add_le _ _
      _ ≤ |β * S_p| + |c_rect * S_r| + |Φ (patchAt4D r₀ U z)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ K_st := by dsimp [K_st]; linarith only [hp, hr, hφ]
  have hsum_bd : ∀ U : Link4D N → G,
      |∑ z : Site4D N,
        (if isDressedCutSite4D L r₀ z then τ
         else if isDressedMidSite4D L r₀ z then u
         else 1) * dressedSiteTerm s β c_rect Φ z U| ≤ M_exp := fun U ↦ by
    calc |∑ z : Site4D N, _ * dressedSiteTerm s β c_rect Φ z U|
        ≤ ∑ z : Site4D N, |_ * dressedSiteTerm s β c_rect Φ z U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : Site4D N, ((|τ| + |u| + 1) * K_st) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [abs_mul]
          have hcoeff : |if isDressedCutSite4D L r₀ z then τ
              else if isDressedMidSite4D L r₀ z then u else 1| ≤ |τ| + |u| + 1 := by
            split_ifs
            · linarith [abs_nonneg u]
            · linarith [abs_nonneg τ]
            · rw [abs_one]; linarith [abs_nonneg τ, abs_nonneg u]
          exact mul_le_mul hcoeff (hst_bd z U) (abs_nonneg _) (by positivity)
      _ = M_exp := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW_wt : Measure.Weight W (Real.exp (-M_exp)) (Real.exp M_exp) :=
    ⟨hW_meas, Real.exp_pos _,
      fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).1,
      fun U ↦ Real.exp_le_exp.mpr (abs_le.mp (hsum_bd U)).2⟩
  -- 2. Locality of `dressedSiteTerm` in `ttcdPatchLinksAt r₀ z`
  have hmem_shift : ∀ (z : Site4D N) (k : ℕ) (hk : k ≤ r₀) (μ dir : Fin 4),
      (fun ρ ↦ z ρ + if ρ = μ then (k : ZMod (N ρ)) else 0, dir) ∈ ttcdPatchLinksAt r₀ z := by
    intro z k hk μ dir
    let v : Fin 4 → Fin (r₀ + 1) := fun ρ ↦ if ρ = μ then ⟨k, by omega⟩ else ⟨0, by omega⟩
    refine Finset.mem_image.mpr ⟨(v, dir), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
    simp only [offsetSite4D, v]
    by_cases hρ : ρ = μ <;> simp [hρ]
  have hmem_shift2 : ∀ (z : Site4D N) (μ ν dir : Fin 4), μ ≠ ν →
      (shiftSite4D (shiftSite4D z μ) ν, dir) ∈ ttcdPatchLinksAt r₀ z := by
    intro z μ ν dir hne
    let v : Fin 4 → Fin (r₀ + 1) := fun ρ ↦
      if ρ = μ then ⟨1, by omega⟩ else if ρ = ν then ⟨1, by omega⟩ else ⟨0, by omega⟩
    refine Finset.mem_image.mpr ⟨(v, dir), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
    simp only [offsetSite4D, shiftSite4D, v]
    by_cases hρμ : ρ = μ
    · subst hρμ; simp [hne]
    · by_cases hρν : ρ = ν
      · subst hρν; simp [hρμ]
      · simp [hρμ, hρν]
  have hmem_shift2_same : ∀ (z : Site4D N) (μ dir : Fin 4),
      (shiftSite4D (shiftSite4D z μ) μ, dir) ∈ ttcdPatchLinksAt r₀ z := by
    intro z μ dir
    have heq : (shiftSite4D (shiftSite4D z μ) μ, dir) =
        (fun ρ ↦ z ρ + if ρ = μ then ((2 : ℕ) : ZMod (N ρ)) else 0, dir) := by
      refine Prod.ext (funext fun ρ ↦ ?_) rfl
      simp only [shiftSite4D]
      by_cases hρ : ρ = μ
      · subst hρ; simp; ring
      · simp [hρ]
    rw [heq]; exact hmem_shift z 2 hr₀ μ dir
  have hsite_inv : ∀ (z : Site4D N) {e : Link4D N} (he : e ∉ ttcdPatchLinksAt r₀ z)
      (U : Link4D N → G) (g : G),
      dressedSiteTerm s β c_rect Φ z (Function.update U e g) =
        dressedSiteTerm s β c_rect Φ z U := by
    intro z e he U g
    have hne_of_mem : ∀ e' ∈ ttcdPatchLinksAt r₀ z, e' ≠ e := fun e' hm h ↦ he (h ▸ hm)
    have h0 : ∀ dir : Fin 4, (z, dir) ∈ ttcdPatchLinksAt r₀ z := fun dir ↦ by
      simpa using hmem_shift z 0 (Nat.zero_le r₀) 0 dir
    have h1 : ∀ μ dir : Fin 4, (shiftSite4D z μ, dir) ∈ ttcdPatchLinksAt r₀ z := fun μ dir ↦ by
      have heq : (shiftSite4D z μ, dir) =
          (fun ρ ↦ z ρ + if ρ = μ then ((1 : ℕ) : ZMod (N ρ)) else 0, dir) := by
        refine Prod.ext (funext fun ρ ↦ ?_) rfl
        by_cases hρ : ρ = μ
        · subst hρ; simp [shiftSite4D]
        · simp [shiftSite4D, hρ]
      rw [heq]; exact hmem_shift z 1 (by omega) μ dir
    unfold dressedSiteTerm
    congr 1
    · congr 1
      · congr 1; refine Finset.sum_congr rfl fun pq _ ↦ ?_
        congr 1; unfold plaquetteHolonomy4D; dsimp only
        rw [Function.update_of_ne (hne_of_mem _ (h0 pq.1.1)),
          Function.update_of_ne (hne_of_mem _ (h1 pq.1.1 pq.1.2)),
          Function.update_of_ne (hne_of_mem _ (h1 pq.1.2 pq.1.1)),
          Function.update_of_ne (hne_of_mem _ (h0 pq.1.2))]
      · congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
        congr 1; unfold KoteckyPreissSymanzikDress4D.rect1x2Holonomy4D
        dsimp only
        rw [Function.update_of_ne (hne_of_mem _ (h0 μ)),
          Function.update_of_ne (hne_of_mem _ (h1 μ μ)),
          Function.update_of_ne (hne_of_mem _ (hmem_shift2_same z μ ν)),
          Function.update_of_ne (hne_of_mem _ (hmem_shift2 z ν μ μ hne)),
          Function.update_of_ne (hne_of_mem _ (h1 ν μ)),
          Function.update_of_ne (hne_of_mem _ (h0 ν))]
    · congr 1; funext p; unfold patchAt4D
      exact Function.update_of_ne
        (hne_of_mem _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)) g U
  let Z_of : Link4D N → Finset (Site4D N) :=
    fun e ↦ Finset.univ.filter fun z ↦ e ∈ ttcdPatchLinksAt r₀ z
  let N_int : Link4D N → Finset (Link4D N) :=
    fun e ↦ (Z_of e).biUnion (ttcdPatchLinksAt r₀)
  have hnonint_of_disj : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → e₂ ∉ N_int e₁ →
      NonInteractingPair W e₁ e₂ := by
    intro e₁ e₂ hne hnot
    refine ⟨hne, fun ω x y ↦ ?_⟩
    let term : Site4D N → (Link4D N → G) → ℝ := fun z U ↦
      (if isDressedCutSite4D L r₀ z then τ
       else if isDressedMidSite4D L r₀ z then u
       else 1) * dressedSiteTerm s β c_rect Φ z U
    let S₁ : Finset (Site4D N) := Z_of e₁
    let S₂ : Finset (Site4D N) := Finset.univ.filter fun z ↦ e₁ ∉ ttcdPatchLinksAt r₀ z
    have hsplit : ∀ U : Link4D N → G,
        W U = Real.exp (∑ z ∈ S₁, term z U) * Real.exp (∑ z ∈ S₂, term z U) := fun U ↦ by
      dsimp [W]; unfold dressedCutMidBoltzmann4D; rw [← Real.exp_add]; congr 1
      have hp := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun z : Site4D N ↦ e₁ ∈ ttcdPatchLinksAt r₀ z) (f := fun z ↦ term z U)).symm
      dsimp only [S₁, S₂, Z_of, term] at hp ⊢
      linarith only [hp]
    have hS₂_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₂, term z (Function.update U₀ e₁ g)) =
          Real.exp (∑ z ∈ S₂, term z U₀) := fun U₀ g ↦ by
      congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
      dsimp only [term]; rw [hsite_inv z (Finset.mem_filter.mp hz).2 U₀ g]
    have hS₁_inv : ∀ (U₀ : Link4D N → G) (g : G),
        Real.exp (∑ z ∈ S₁, term z (Function.update U₀ e₂ g)) =
          Real.exp (∑ z ∈ S₁, term z U₀) := fun U₀ g ↦ by
      congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_not2 : e₂ ∉ ttcdPatchLinksAt r₀ z := fun hm2 ↦
        hnot (Finset.mem_biUnion.mpr ⟨z, hz, hm2⟩)
      dsimp only [term]; rw [hsite_inv z hz_not2 U₀ g]
    rw [hsplit (Function.update (Function.update ω e₁ x) e₂ y), hsplit ω,
      hsplit (Function.update ω e₁ x), hsplit (Function.update ω e₂ y),
      hS₁_inv (Function.update ω e₁ x) y, hS₁_inv ω y,
      Function.update_comm hne x y ω, hS₂_inv (Function.update ω e₂ y) x, hS₂_inv ω x]; ring
  have hdeg_sub : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      e₂ ∈ N_int e₁ := fun e₁ e₂ hne hni ↦ by
    by_contra hnot; exact hni (hnonint_of_disj e₁ e₂ hne hnot)
  have hdeg_card : ∀ e : Link4D N, (N_int e).card ≤ 4 * (r₀ + 1) ^ 8 := fun e ↦ by
    have hZ_le : (Z_of e).card ≤ (r₀ + 1) ^ 4 := by
      let back : (Fin 4 → Fin (r₀ + 1)) → Site4D N :=
        fun v ρ ↦ e.1 ρ - ((v ρ).val : ZMod (N ρ))
      have hsub : Z_of e ⊆ Finset.univ.image back := fun z hz ↦ by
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
    have hP_le : ∀ z : Site4D N, (ttcdPatchLinksAt r₀ z).card ≤ 4 * (r₀ + 1) ^ 4 := fun z ↦ by
      calc (ttcdPatchLinksAt r₀ z).card
          ≤ (Finset.univ : Finset (PatchLinkIdx r₀)).card := Finset.card_image_le
        _ = 4 * (r₀ + 1) ^ 4 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; ring
    calc (N_int e).card
        ≤ ∑ z ∈ Z_of e, (ttcdPatchLinksAt r₀ z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z_of e, (4 * (r₀ + 1) ^ 4) := Finset.sum_le_sum fun z _ ↦ hP_le z
      _ = (Z_of e).card * (4 * (r₀ + 1) ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (r₀ + 1) ^ 4 * (4 * (r₀ + 1) ^ 4) := Nat.mul_le_mul_right _ hZ_le
      _ = 4 * (r₀ + 1) ^ 8 := by ring
  have hnear : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → ¬ NonInteractingPair W e₁ e₂ →
      ∀ ρ : Fin 4, TorusAxisNear (N ρ) r₀ (e₁.1 ρ) (e₂.1 ρ) := by
    intro e₁ e₂ hne hni ρ
    obtain ⟨z, hz1, hz2⟩ := Finset.mem_biUnion.mp (hdeg_sub e₁ e₂ hne hni)
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz1).2
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hz2
    have hx1 : e₁.1 ρ = z ρ + ((p₁.1 ρ).val : ZMod (N ρ)) :=
      (congrFun (Prod.ext_iff.mp hp₁).1 ρ).symm
    have hx2 : e₂.1 ρ = z ρ + ((p₂.1 ρ).val : ZMod (N ρ)) :=
      (congrFun (Prod.ext_iff.mp hp₂).1 ρ).symm
    have hv1 : (p₁.1 ρ).val ≤ r₀ := Nat.lt_succ_iff.mp (p₁.1 ρ).isLt
    have hv2 : (p₂.1 ρ).val ≤ r₀ := Nat.lt_succ_iff.mp (p₂.1 ρ).isLt
    rcases le_or_gt (p₁.1 ρ).val (p₂.1 ρ).val with hle | hgt
    · left
      refine ⟨(p₂.1 ρ).val - (p₁.1 ρ).val, by omega, ?_⟩
      have hadd : (p₁.1 ρ).val + ((p₂.1 ρ).val - (p₁.1 ρ).val) = (p₂.1 ρ).val := by omega
      rw [hx1, hx2, add_assoc, ← Nat.cast_add, hadd]
    · right
      refine ⟨(p₁.1 ρ).val - (p₂.1 ρ).val, by omega, ?_⟩
      have hadd : (p₂.1 ρ).val + ((p₁.1 ρ).val - (p₂.1 ρ).val) = (p₁.1 ρ).val := by omega
      rw [hx1, hx2, add_assoc, ← Nat.cast_add, hadd]
  exact ⟨⟨_, _, hW_wt⟩, N_int, hdeg_sub, hdeg_card, hnear⟩

private lemma ttcd_condExpSub_fluct_proj
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : Finset S) {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    Measure.Obs (fun ω ↦ g ω - condExpSub μ W B g ω) (Kg + Kg) ∧
    ∀ s ∈ B,
      Measure.gibbs μ W
        (fun ω ↦ (g ω - condExpSub μ W B g ω) * (g ω - Measure.condExp μ W s g ω)) =
      Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := by
  have hmp_joint : Measurable (fun p : (S → G) × (B → G) ↦ patchUpdate p.1 p.2) := by
    rw [measurable_pi_iff]; intro s; unfold patchUpdate
    by_cases hs : s ∈ B
    · simp only [hs, ↓reduceDIte]; exact (measurable_pi_apply (⟨s, hs⟩ : B)).comp measurable_snd
    · simp only [hs, ↓reduceDIte]; exact (measurable_pi_apply s).comp measurable_fst
  have hmp_ω : ∀ ω : S → G, Measurable (fun τ : B → G ↦ patchUpdate ω τ) := fun ω ↦
    hmp_joint.comp (measurable_const.prodMk measurable_id)
  have hces_obs : Measure.Obs (condExpSub μ W B g) Kg := by
    have hjW := hW.meas.comp hmp_joint
    have hjg := hg.meas.comp hmp_joint
    refine ⟨((hjW.mul hjg).stronglyMeasurable.integral_prod_right').measurable.div
        (hjW.stronglyMeasurable.integral_prod_right').measurable, fun ω ↦ ?_⟩
    change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ g (patchUpdate ω τ))| ≤ Kg
    exact Measure.abs_gibbs_le (μ := μ)
      ⟨hW.meas.comp (hmp_ω ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩
      ⟨hg.meas.comp (hmp_ω ω), fun _ ↦ hg.bd _⟩ Kg (fun _ ↦ hg.bd _)
  set Q : (S → G) → ℝ := fun ω ↦ g ω - condExpSub μ W B g ω
  have hQ_obs : Measure.Obs Q (Kg + Kg) := obs_sub hg hces_obs
  refine ⟨hQ_obs, fun s hs ↦ ?_⟩
  have hces_inv : ∀ (ω : S → G) (x : G),
      condExpSub μ W B g (Function.update ω s x) = condExpSub μ W B g ω := fun ω x ↦ by
    unfold condExpSub
    have hp : ∀ τ : B → G, patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := fun τ ↦ by
      funext r; unfold patchUpdate
      by_cases hr : r ∈ B
      · simp [hr]
      · simp only [hr, ↓reduceDIte]
        exact Function.update_of_ne (fun h : r = s ↦ hr (h.symm ▸ hs)) _ _
    simp_rw [hp]
  have hce_ces : ∀ ω : S → G,
      Measure.condExp μ W s (condExpSub μ W B g) ω = condExpSub μ W B g ω := fun ω ↦ by
    unfold Measure.condExp
    simp_rw [hces_inv ω]
    rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
  let Ps_g : (S → G) → ℝ := fun ω ↦ g ω - Measure.condExp μ W s g ω
  have hPs_obs : Measure.Obs Ps_g (Kg + Kg) := ttcd_obs_fluct μ hW s hg
  have hce_Ps0 : ∀ ω : S → G, Measure.condExp μ W s Ps_g ω = 0 := fun ω ↦ by
    have h1 : Measure.condExp μ W s (Measure.condExp μ W s g) ω =
        Measure.condExp μ W s g ω := by
      change (∫ x, Measure.cond μ W s ω x *
          Measure.condExp μ W s g (Function.update ω s x) ∂μ) = _
      simp_rw [Measure.condExp_update W s g ω]
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    unfold Measure.condExp Ps_g
    have hi1 := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
    have hcg := Measure.condExp_obs (μ := μ) hW s hg
    have hi2 := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hcg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hcg.bd _)
    have hpt : (fun x ↦ Measure.cond μ W s ω x *
        (g (Function.update ω s x) - Measure.condExp μ W s g (Function.update ω s x))) =
        fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x) -
          Measure.cond μ W s ω x * Measure.condExp μ W s g (Function.update ω s x) := by
      funext x; ring
    have hdiff := MeasureTheory.integral_sub hi1 hi2
    dsimp [Function.comp] at hdiff
    rw [hpt, hdiff]
    exact sub_eq_zero.mpr h1.symm
  -- `E_W[condExpSub * Ps_g] = 0` by `gibbs_condExp_mul_eq` / tower property:
  have hces_orth : Measure.gibbs μ W (fun ω ↦ condExpSub μ W B g ω * Ps_g ω) = 0 := by
    have hpull : ∀ ω : S → G,
        Measure.condExp μ W s (fun ω' ↦ condExpSub μ W B g ω' * Ps_g ω') ω = 0 := fun ω ↦ by
      unfold Measure.condExp
      simp_rw [hces_inv ω]
      have hpt : (fun x ↦ Measure.cond μ W s ω x * (condExpSub μ W B g ω *
          Ps_g (Function.update ω s x))) =
          fun x ↦ condExpSub μ W B g ω *
            (Measure.cond μ W s ω x * Ps_g (Function.update ω s x)) := by funext x; ring
      rw [hpt, MeasureTheory.integral_const_mul]
      change condExpSub μ W B g ω * Measure.condExp μ W s Ps_g ω = 0
      rw [hce_Ps0 ω, mul_zero]
    rw [← Measure.gibbs_condExp (μ := μ) hW s (obs_mul hces_obs hPs_obs)]
    rw [show Measure.condExp μ W s (fun ω' ↦ condExpSub μ W B g ω' * Ps_g ω') = fun _ ↦ 0 from
      funext hpull]
    simp only [Measure.gibbs, mul_zero, MeasureTheory.integral_zero, zero_div]
  -- `E_W[Measure.condExp s g * Ps_g] = 0`:
  have hceg_orth : Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s g ω * Ps_g ω) = 0 := by
    have hcg := Measure.condExp_obs (μ := μ) hW s hg
    have hpull : ∀ ω : S → G,
        Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s g ω' * Ps_g ω') ω = 0 := fun ω ↦ by
      change (∫ x, Measure.cond μ W s ω x *
          (Measure.condExp μ W s g (Function.update ω s x) * Ps_g (Function.update ω s x)) ∂μ) = 0
      simp_rw [Measure.condExp_update W s g ω]
      have hpt : (fun x ↦ Measure.cond μ W s ω x * (Measure.condExp μ W s g ω *
          Ps_g (Function.update ω s x))) =
          fun x ↦ Measure.condExp μ W s g ω *
            (Measure.cond μ W s ω x * Ps_g (Function.update ω s x)) := by funext x; ring
      rw [hpt, MeasureTheory.integral_const_mul]
      change Measure.condExp μ W s g ω * Measure.condExp μ W s Ps_g ω = 0
      rw [hce_Ps0 ω, mul_zero]
    rw [← Measure.gibbs_condExp (μ := μ) hW s (obs_mul hcg hPs_obs)]
    rw [show Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s g ω' * Ps_g ω') = fun _ ↦ 0 from
      funext hpull]
    simp only [Measure.gibbs, mul_zero, MeasureTheory.integral_zero, zero_div]
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have hexpL : (fun ω ↦ (g ω - condExpSub μ W B g ω) * Ps_g ω) =
      fun ω ↦ g ω * Ps_g ω - condExpSub μ W B g ω * Ps_g ω := by funext _; ring
  have hexpR : (fun ω ↦ (Ps_g ω) ^ 2) =
      fun ω ↦ g ω * Ps_g ω - Measure.condExp μ W s g ω * Ps_g ω := by
    funext ω; dsimp [Ps_g]; ring
  change Measure.gibbs μ W (fun ω ↦ (g ω - condExpSub μ W B g ω) * Ps_g ω) =
    Measure.gibbs μ W (fun ω ↦ (Ps_g ω) ^ 2)
  rw [hexpL, hexpR,
    Measure.gibbs_sub (μ := μ) hW (obs_mul hg hPs_obs) (obs_mul hces_obs hPs_obs),
    Measure.gibbs_sub (μ := μ) hW (obs_mul hg hPs_obs) (obs_mul hcg hPs_obs),
    hces_orth, hceg_orth]

/-- **TTCD1d (`tapered_dressedCutMid_poincare_of_patch_gap`):**
    Welds `sineTapered_torus_operatorSq_of_patch_gap` + `KHIC1`
    (`patch_operatorSq_of_frozenBoundary_poincare`, `knabe_heatBath_poincare_of_operatorSq`)
    directly onto `dressedCutMidBoltzmann4D` (`2 ≤ r₀`, `1 ≤ m < N ρ`, arbitrary `τ, u ∈ ℝ`),
    upgrading `KHIC4`'s `O(m⁻¹)` boundary overlap penalty to **`O(r₀² / (m + 1)²)`**. -/
theorem tapered_dressedCutMid_poincare_of_patch_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hm : 1 ≤ m) (hmN : ∀ ρ : Fin 4, m < N ρ)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {Γ_m : ℝ}
    (hpatch : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {g : (cubeLinkPatch4D m x₀ → G) → ℝ} {Kg : ℝ},
      Measure.Obs g Kg →
      Γ_m * gibbsVar (probHaar G)
          (fun σ : cubeLinkPatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g ≤
        heatBathDirichlet (probHaar G)
          (fun σ : cubeLinkPatch4D m x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω σ)) g)
    (hγ_pos : 0 < (8 / Real.pi ^ 2) ^ 4 * Γ_m -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    ((8 / Real.pi ^ 2) ^ 4 * Γ_m -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f := by
  classical
  let _ : Nonempty (Link4D N) := ⟨(fun _ ↦ 0, 0)⟩
  set W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
  obtain ⟨⟨mW, MW, hW⟩, N_int, hdeg_sub, hdeg_card, hnear⟩ :=
    ttcd_dressedCutMid_graph (N := N) (L := L) hr₀ hs hb β c_rect hΦ hΦb τ u
  have hΓ_nn : 0 ≤ Γ_m := by
    have hpen_nn : 0 ≤ (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) := by positivity
    have h8_pos : 0 < (8 / Real.pi ^ 2) ^ 4 := by positivity
    nlinarith
  have hni_symm : ∀ s₁ s₂ : Link4D N, NonInteractingPair W s₁ s₂ →
      NonInteractingPair W s₂ s₁ := fun s₁ s₂ h ↦ by
    refine ⟨h.1.symm, fun ω y x ↦ ?_⟩
    rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm (W (Function.update ω s₁ x))]
  set γ_tap : ℝ := (8 / Real.pi ^ 2) ^ 4 * Γ_m -
    (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)
  have hD_cast : ((4 * (r₀ + 1) ^ 8 : ℕ) : ℝ) = 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8 := by
    push_cast; ring
  have hop_all : ∀ {g : (Link4D N → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      γ_tap * heatBathDirichlet (probHaar G) W g ≤
        Measure.gibbs (probHaar G) W
          (fun ω ↦ (∑ e : Link4D N, gibbsFluctProj (probHaar G) W e g ω) ^ 2) := by
    intro g Kg hg
    let Q_patch : Site4D N → (Link4D N → G) → ℝ :=
      fun x₀ ω ↦ g ω - condExpSub (probHaar G) W (cubeLinkPatch4D m x₀) g ω
    have hQ_obs : ∀ x₀ : Site4D N, Measure.Obs (Q_patch x₀) (Kg + Kg) :=
      fun x₀ ↦ (ttcd_condExpSub_fluct_proj (probHaar G) hW (cubeLinkPatch4D m x₀) hg).1
    have hQ_proj : ∀ (x₀ : Site4D N), ∀ e ∈ cubeLinkPatch4D m x₀,
        Measure.gibbs (probHaar G) W
          (fun ω ↦ Q_patch x₀ ω * (g ω - Measure.condExp (probHaar G) W e g ω)) =
        Measure.gibbs (probHaar G) W
          (fun ω ↦ (g ω - Measure.condExp (probHaar G) W e g ω) ^ 2) :=
      fun x₀ e he ↦ (ttcd_condExpSub_fluct_proj (probHaar G) hW (cubeLinkPatch4D m x₀) hg).2 e he
    have hQ_poinc : ∀ x₀ : Site4D N,
        Γ_m * Measure.gibbs (probHaar G) W (fun ω ↦ (Q_patch x₀ ω) ^ 2) ≤
          ∑ e ∈ cubeLinkPatch4D m x₀,
            Measure.gibbs (probHaar G) W
              (fun ω ↦ (g ω - Measure.condExp (probHaar G) W e g ω) ^ 2) :=
      fun x₀ ↦ (patch_operatorSq_of_frozenBoundary_poincare (probHaar G) hW
        (cubeLinkPatch4D m x₀) hΓ_nn (hpatch x₀) hg).1
    have hni_ip : ∀ e₁ e₂ : Link4D N, e₁ ≠ e₂ → NonInteractingPair W e₁ e₂ →
        0 ≤ Measure.gibbs (probHaar G) W
          (fun ω ↦ (g ω - Measure.condExp (probHaar G) W e₁ g ω) *
            (g ω - Measure.condExp (probHaar G) W e₂ g ω)) := by
      intro e₁ e₂ _ hni
      change 0 ≤ Measure.gibbs (probHaar G) W
        (fun ω ↦ gibbsFluctProj (probHaar G) W e₁ g ω * gibbsFluctProj (probHaar G) W e₂ g ω)
      rw [(gibbsFluctProj_comm_and_inner_nonneg (probHaar G) hW hni hg).2.2]
      exact gibbs_nonneg (μ := probHaar G) hW
        (obs_sq (ttcd_obs_fluct (probHaar G) hW e₁ (ttcd_obs_fluct (probHaar G) hW e₂ hg)))
        fun _ ↦ sq_nonneg _
    have hsine := sineTapered_torus_operatorSq_of_patch_gap (probHaar G) hW
      (NonInteractingPair W) N_int (D_int := 4 * (r₀ + 1) ^ 8) hm hmN hΓ_nn
      hni_symm hnear hdeg_sub hdeg_card hg hni_ip Q_patch hQ_obs hQ_proj hQ_poinc
    rw [hD_cast] at hsine
    exact hsine
  exact knabe_heatBath_poincare_of_operatorSq (probHaar G) hW hγ_pos hop_all hf

/-- **TTCD1e (`massive_yukawa_scale_pin_and_z2_choir_volume_fibre`):**
    1. **Linear-in-`ξ` sine-taper patch side (`O(m⁻²)`):** When `0 < ξ`, `ξ⁻¹ ≤ Γ_m`, and
       `6 * π³ * (r + 1) * √(D_int * ξ) ≤ m + 1`, the sine-tapered rate achieves at least half
       the interior gap `(1 / 2) * (8 / π²)⁴ * ξ⁻¹ > 0`.
    2. **Free massless cube non-trigger foil:** When `Γ_m ≤ C₀ / (m + 1)²` and
       `(8 / π²)⁴ * C₀ ≤ 2 * π² * (r + 1)² * D_int` (holding in particular for `C₀ = π²`,
       `1 ≤ D_int`), the sine-tapered lower bound is `≤ 0` at every `m`.
    3. **`free_defect3.txt` massive 6-nearest-mode Yukawa scale pin (`§59.9`):** Counting the 6
       nearest momentum modes (`|n| = 1`) of 1 field (NOT 6 species, `free_defect2.txt`),
       `6 * exp(-(N * m_gap)) < 1 / 80` whenever `8 ≤ N * m_gap`, failing at massless `m_gap = 0`
       (`6 * exp 0 = 6 > 1 / 80`).
    4. **`run3.txt` `S6` exterior gauge-invariant block choir volume-fibre law:** On an `(m + 2)³`
       cubic lattice (`3 * m³ + 3 * m²` interior-incident links, `m³` interior vertex gauge
       generators, `6 * m²` boundary-collar links), `(3 * m ^ 3 + 3 * m ^ 2) - m ^ 3 =
       2 * m ^ 3 + 3 * m ^ 2` (`= 5, 28, 81, 176` at `m = 1, 2, 3, 4`), failing area dominance at
       `m = 1` (`5 < 6`) and strictly exceeding boundary area `6 * m ^ 2 < 2 * m ^ 3 + 3 * m ^ 2`
       for every `2 ≤ m`. -/
theorem massive_yukawa_scale_pin_and_z2_choir_volume_fibre :
    (∀ {m r D_int : ℕ} {ξ Γ_m : ℝ}, 0 < ξ → ξ⁻¹ ≤ Γ_m →
      6 * Real.pi ^ 3 * ((r + 1 : ℕ) : ℝ) * Real.sqrt ((D_int : ℝ) * ξ) ≤ ((m + 1 : ℕ) : ℝ) →
      (1 / 2 : ℝ) * (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹ ≤
        (8 / Real.pi ^ 2) ^ 4 * Γ_m -
          (2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * (D_int : ℝ)) ∧
    (∀ {m r D_int : ℕ} {C₀ Γ_m : ℝ},
      Γ_m ≤ C₀ / ((m + 1 : ℕ) : ℝ) ^ 2 →
      (8 / Real.pi ^ 2) ^ 4 * C₀ ≤ 2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (D_int : ℝ) →
      (8 / Real.pi ^ 2) ^ 4 * Γ_m -
        (2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * (D_int : ℝ) ≤ 0) ∧
    ((∀ {N m_gap : ℝ}, 8 ≤ N * m_gap → 6 * Real.exp (-(N * m_gap)) < 1 / 80) ∧
      ¬ (6 * Real.exp 0 < (1 / 80 : ℝ))) ∧
    (∀ m : ℕ, (3 * m ^ 3 + 3 * m ^ 2) - m ^ 3 = 2 * m ^ 3 + 3 * m ^ 2) ∧
    (2 * 1 ^ 3 + 3 * 1 ^ 2 = 5 ∧ 2 * 2 ^ 3 + 3 * 2 ^ 2 = 28 ∧
      2 * 3 ^ 3 + 3 * 3 ^ 2 = 81 ∧ 2 * 4 ^ 3 + 3 * 4 ^ 2 = 176 ∧
      ¬ (6 * 1 ^ 2 < 2 * 1 ^ 3 + 3 * 1 ^ 2)) ∧
    (∀ {m : ℕ}, 2 ≤ m → 6 * m ^ 2 < 2 * m ^ 3 + 3 * m ^ 2) := by
  refine ⟨fun {m r D_int ξ Γ_m} hξ hΓ hm_lin ↦ ?_,
    fun {m r D_int C₀ Γ_m} hΓ hC₀ ↦ ?_, ⟨fun {N m_gap} h8 ↦ ?_, ?_⟩,
    fun m ↦ by omega, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun {m} hm2 ↦ ?_⟩
  · have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnn_lhs : 0 ≤ 6 * Real.pi ^ 3 * ((r + 1 : ℕ) : ℝ) * Real.sqrt ((D_int : ℝ) * ξ) := by
      positivity
    have hsq_lin := pow_le_pow_left₀ hnn_lhs hm_lin 2
    have hrew_sq : (6 * Real.pi ^ 3 * ((r + 1 : ℕ) : ℝ) * Real.sqrt ((D_int : ℝ) * ξ)) ^ 2 =
        36 * Real.pi ^ 6 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((D_int : ℝ) * ξ) := by
      have hmul_sq : (6 * Real.pi ^ 3 * ((r + 1 : ℕ) : ℝ) * Real.sqrt ((D_int : ℝ) * ξ)) ^ 2 =
          36 * Real.pi ^ 6 * ((r + 1 : ℕ) : ℝ) ^ 2 * (Real.sqrt ((D_int : ℝ) * ξ)) ^ 2 := by ring
      rw [hmul_sq, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg D_int) hξ.le)]
    rw [hrew_sq] at hsq_lin
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, hpi_lt]
    have hpi4_lt : Real.pi ^ 4 < 100 := by nlinarith [sq_nonneg (Real.pi ^ 2), hpi2_lt]
    have hpi6_nn : 0 ≤ Real.pi ^ 6 := pow_nonneg Real.pi_pos.le 6
    have hpi10_le : Real.pi ^ 10 ≤ 1024 * (36 * Real.pi ^ 6) := by
      have h10 : Real.pi ^ 10 = Real.pi ^ 4 * Real.pi ^ 6 := by ring
      rw [h10]; nlinarith
    have hpen_le : (2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) *
        (D_int : ℝ) ≤ (1 / 2 : ℝ) * (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hm1_pos)]
      have hcoef : 2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (D_int : ℝ) ≤
          ((1 / 2 : ℝ) * (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹) *
            (36 * Real.pi ^ 6 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((D_int : ℝ) * ξ)) := by
        have hfac : ((1 / 2 : ℝ) * (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹) *
            (36 * Real.pi ^ 6 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((D_int : ℝ) * ξ)) =
            (2048 * (36 * Real.pi ^ 6) / Real.pi ^ 8) *
              (((r + 1 : ℕ) : ℝ) ^ 2 * (D_int : ℝ)) := by
          field_simp [Real.pi_pos.ne', hξ.ne']; ring
        rw [hfac]
        have hrd_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (D_int : ℝ) := by positivity
        have h2pi_le : 2 * Real.pi ^ 2 ≤ 2048 * (36 * Real.pi ^ 6) / Real.pi ^ 8 := by
          rw [le_div_iff₀ (pow_pos Real.pi_pos 8)]
          have h10 : 2 * Real.pi ^ 2 * Real.pi ^ 8 = 2 * Real.pi ^ 10 := by ring
          rw [h10]; linarith
        linarith [mul_le_mul_of_nonneg_right h2pi_le hrd_nn]
      exact hcoef.trans
        (mul_le_mul_of_nonneg_left hsq_lin
          (by positivity : 0 ≤ (1 / 2 : ℝ) * (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹))
    have hmain : (8 / Real.pi ^ 2) ^ 4 * ξ⁻¹ ≤ (8 / Real.pi ^ 2) ^ 4 * Γ_m :=
      mul_le_mul_of_nonneg_left hΓ (by positivity)
    linarith
  · have hm1_sq_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h1 : (8 / Real.pi ^ 2) ^ 4 * Γ_m ≤
        ((8 / Real.pi ^ 2) ^ 4 * C₀) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      calc (8 / Real.pi ^ 2) ^ 4 * Γ_m
          ≤ (8 / Real.pi ^ 2) ^ 4 * (C₀ / ((m + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hΓ (by positivity)
        _ = ((8 / Real.pi ^ 2) ^ 4 * C₀) / ((m + 1 : ℕ) : ℝ) ^ 2 := (mul_div_assoc _ _ _).symm
    have h2 : ((8 / Real.pi ^ 2) ^ 4 * C₀) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        (2 * Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) * (D_int : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hC₀ hm1_sq_pos.le
    linarith
  · have he2_gt6 : (6 : ℝ) < Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      have hval : (∑ i ∈ Finset.range 4, (2 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 19 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    have he8_gt : (480 : ℝ) < Real.exp 8 := by
      have hpow : (6 : ℝ) ^ 4 < (Real.exp 2) ^ 4 :=
        pow_lt_pow_left₀ he2_gt6 (by norm_num) (by norm_num)
      have hexp8 : (Real.exp 2) ^ 4 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp8] at hpow; norm_num at hpow; linarith
    have hexp_le : Real.exp (-(N * m_gap)) ≤ Real.exp (-8) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlt8 : 6 * Real.exp (-8) < 1 / 80 := by
      have hprod : Real.exp (-8) * Real.exp 8 = 1 := by rw [← Real.exp_add]; norm_num
      have he8_pos : 0 < Real.exp 8 := Real.exp_pos 8
      have hm : (6 * Real.exp (-8)) * Real.exp 8 < (1 / 80 : ℝ) * Real.exp 8 := by
        calc (6 * Real.exp (-8)) * Real.exp 8
            = 6 * (Real.exp (-8) * Real.exp 8) := by ring
          _ = 6 := by rw [hprod]; ring
          _ < (1 / 80 : ℝ) * Real.exp 8 := by linarith
      exact lt_of_mul_lt_mul_right hm he8_pos.le
    exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans_lt hlt8
  · rw [Real.exp_zero]; norm_num
  · have hm_pos : 0 < m ^ 2 := pow_pos (by omega : 0 < m) 2
    have hcube : 2 * m ^ 2 ≤ m ^ 3 := by
      calc 2 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm2
        _ = m ^ 3 := by ring
    nlinarith

end

end TTCD1Scope

section TTCD2Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 2 (`TTCD2`): Lemma E, Barta Ceiling, Tapered Theorem TB, Sticky-Trap Witness,
    `ℤ₂` Ring Ceiling, & Fenced `dressedCutMidBoltzmann4D` Window Weld -/

private lemma ttcd_obs_inv_weight {S : Type*} [Finite S]
    {G : Type*} [MeasurableSpace G] [Nonempty G]
    {V : (S → G) → ℝ} {m_v M_v : ℝ} (hV : Measure.Weight V m_v M_v) :
    Measure.Obs (fun ω ↦ (V ω)⁻¹) m_v⁻¹ := by
  refine ⟨hV.meas.inv, fun ω ↦ ?_⟩
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hV.mpos (hV.lo ω)))]
  exact inv_anti₀ hV.mpos (hV.lo ω)

private lemma ttcd_condExp_sq_le_mul_weight {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    (s : S) {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) (ω : S → G) :
    (Measure.condExp μ W s g ω) ^ 2 ≤
      Measure.condExp μ W s V ω *
        Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω := by
  let _ : Fintype S := Fintype.ofFinite S
  have hV_obs : Measure.Obs V M_v := ⟨hV.meas, hV.abs_le⟩
  have hrat_obs : Measure.Obs (fun ω' ↦ (g ω') ^ 2 / V ω') (Kg * Kg * m_v⁻¹) := by
    have hpt : (fun ω' ↦ (g ω') ^ 2 / V ω') = fun ω' ↦ (g ω') ^ 2 * (V ω')⁻¹ := by
      funext ω'; exact div_eq_mul_inv _ _
    rw [hpt]; exact obs_mul (obs_sq hg) (ttcd_obs_inv_weight hV)
  have hEV_pos : 0 < Measure.condExp μ W s V ω := by
    unfold Measure.condExp
    have hlo : ∀ x : G, Measure.cond μ W s ω x * m_v ≤
        Measure.cond μ W s ω x * V (Function.update ω s x) :=
      fun x ↦ mul_le_mul_of_nonneg_left (hV.lo _) (Measure.cond_nonneg (μ := μ) hW s ω x)
    have hint_V : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hV_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hV_obs.bd _)
    have hm := MeasureTheory.integral_mono
      ((Measure.cond_integrable (μ := μ) hW s ω).mul_const m_v) hint_V hlo
    rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul] at hm
    exact lt_of_lt_of_le hV.mpos hm
  set t : ℝ := Measure.condExp μ W s g ω / Measure.condExp μ W s V ω
  have hint_V : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hV_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hV_obs.bd _)
  have hint_g : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
  have hint_r : Integrable (fun x ↦ Measure.cond μ W s ω x *
      ((g (Function.update ω s x)) ^ 2 / V (Function.update ω s x))) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hrat_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hrat_obs.bd _)
  have hquad_int : 0 ≤ t ^ 2 * Measure.condExp μ W s V ω -
      2 * t * Measure.condExp μ W s g ω +
      Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω := by
    unfold Measure.condExp; dsimp only
    have h1 : t ^ 2 * (∫ x, Measure.cond μ W s ω x * V (Function.update ω s x) ∂μ) =
        ∫ x, t ^ 2 * (Measure.cond μ W s ω x * V (Function.update ω s x)) ∂μ :=
      (MeasureTheory.integral_const_mul _ _).symm
    have h2 : 2 * t * (∫ x, Measure.cond μ W s ω x * g (Function.update ω s x) ∂μ) =
        ∫ x, (2 * t) * (Measure.cond μ W s ω x * g (Function.update ω s x)) ∂μ :=
      (MeasureTheory.integral_const_mul _ _).symm
    have hint_d : Integrable (fun x ↦
        t ^ 2 * (Measure.cond μ W s ω x * V (Function.update ω s x)) -
          (2 * t) * (Measure.cond μ W s ω x * g (Function.update ω s x))) μ :=
      (hint_V.const_mul (t ^ 2)).sub (hint_g.const_mul (2 * t))
    have hsub_i := MeasureTheory.integral_sub (hint_V.const_mul (t ^ 2)) (hint_g.const_mul (2 * t))
    have hadd_i := MeasureTheory.integral_add hint_d hint_r
    have hsum_int :
        t ^ 2 * (∫ x, Measure.cond μ W s ω x * V (Function.update ω s x) ∂μ) -
          2 * t * (∫ x, Measure.cond μ W s ω x * g (Function.update ω s x) ∂μ) +
          ∫ x, Measure.cond μ W s ω x *
            ((g (Function.update ω s x)) ^ 2 / V (Function.update ω s x)) ∂μ =
        ∫ x, (t ^ 2 * (Measure.cond μ W s ω x * V (Function.update ω s x)) -
          (2 * t) * (Measure.cond μ W s ω x * g (Function.update ω s x)) +
          Measure.cond μ W s ω x *
            ((g (Function.update ω s x)) ^ 2 / V (Function.update ω s x))) ∂μ := by
      rw [h1, h2, ← hsub_i, ← hadd_i]
    rw [hsum_int]
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    dsimp only
    have hVx : 0 < V (Function.update ω s x) := hV.pos _
    have hc_nn : 0 ≤ Measure.cond μ W s ω x := Measure.cond_nonneg (μ := μ) hW s ω x
    have hrew : t ^ 2 * (Measure.cond μ W s ω x * V (Function.update ω s x)) -
        (2 * t) * (Measure.cond μ W s ω x * g (Function.update ω s x)) +
        Measure.cond μ W s ω x * ((g (Function.update ω s x)) ^ 2 / V (Function.update ω s x)) =
        Measure.cond μ W s ω x *
          ((t * V (Function.update ω s x) - g (Function.update ω s x)) ^ 2 /
            V (Function.update ω s x)) := by
      field_simp [hVx.ne']; ring
    rw [hrew]; exact mul_nonneg hc_nn (div_nonneg (sq_nonneg _) hVx.le)
  have hsub : t ^ 2 * Measure.condExp μ W s V ω - 2 * t * Measure.condExp μ W s g ω =
      -((Measure.condExp μ W s g ω) ^ 2 / Measure.condExp μ W s V ω) := by
    dsimp [t]; field_simp [hEV_pos.ne']; ring
  rw [hsub] at hquad_int
  rw [mul_comm]
  exact (div_le_iff₀ hEV_pos).mp (by linarith)

private lemma ttcd_gibbs_fluct_sq_eq {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) ∧
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcross := gibbs_condExp_mul_eq μ hW s hf hf
  have hexp1 : (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 + (Measure.condExp μ W s f ω) ^ 2) -
        2 * (Measure.condExp μ W s f ω * f ω) := by funext _; ring
  have h1 : Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) := by
    rw [hexp1,
      Measure.gibbs_sub (μ := μ) hW (obs_add (obs_sq hf) (obs_sq hcf))
        (obs_smul 2 (obs_mul hcf hf)),
      gibbs_add hW (obs_sq hf) (obs_sq hcf), gibbs_smul 2 W _, hcross.1]
    simp_rw [← sq]; ring
  have hexp2 : (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) =
      fun ω ↦ (f ω) ^ 2 - f ω * Measure.condExp μ W s f ω := by funext _; ring
  have h2 : Measure.gibbs μ W (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) =
      Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) := by
    rw [hexp2, Measure.gibbs_sub (μ := μ) hW (obs_sq hf) (obs_mul hf hcf),
      ← hcross.2, hcross.1]
    simp_rw [← sq]
  exact ⟨h1, h1.trans h2.symm⟩

private lemma ttcd_gibbs_fluct_self_adj {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) *
        (g ω - Measure.condExp μ W s g ω)) =
      Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω) ∧
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * (g ω - Measure.condExp μ W s g ω)) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have hc := gibbs_condExp_mul_eq μ hW s hf hg
  have hexpL : (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω) =
      fun ω ↦ f ω * g ω - Measure.condExp μ W s f ω * g ω := by funext _; ring
  have hexpR : (fun ω ↦ f ω * (g ω - Measure.condExp μ W s g ω)) =
      fun ω ↦ f ω * g ω - f ω * Measure.condExp μ W s g ω := by funext _; ring
  have hsa : Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * (g ω - Measure.condExp μ W s g ω)) := by
    rw [hexpL, hexpR,
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hcf hg),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hf hg) (obs_mul hf hcg), hc.2]
  have hfl : Measure.Obs (fun ω ↦ f ω - Measure.condExp μ W s f ω) (Kf + Kf) :=
    obs_sub hf hcf
  have hexpP : (fun ω ↦ (f ω - Measure.condExp μ W s f ω) *
      (g ω - Measure.condExp μ W s g ω)) =
      fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω -
        (f ω - Measure.condExp μ W s f ω) * Measure.condExp μ W s g ω := by funext _; ring
  have hzero : Measure.gibbs μ W
      (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * Measure.condExp μ W s g ω) = 0 := by
    have hexpZ : (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * Measure.condExp μ W s g ω) =
        fun ω ↦ f ω * Measure.condExp μ W s g ω -
          Measure.condExp μ W s f ω * Measure.condExp μ W s g ω := by funext _; ring
    rw [hexpZ, Measure.gibbs_sub (μ := μ) hW (obs_mul hf hcg) (obs_mul hcf hcg),
      ← hc.2, hc.1, sub_self]
  have hidem : Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) *
      (g ω - Measure.condExp μ W s g ω)) =
      Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) * g ω) := by
    rw [hexpP, Measure.gibbs_sub (μ := μ) hW (obs_mul hfl hg) (obs_mul hfl hcg), hzero, sub_zero]
  exact ⟨hidem, hsa⟩

/-- **TTCD2a (`lyapunov_drift_dirichlet_lower` — `Reading Log §56.6` Lemma E):**
    `E_W[((H V) / V) g²] ≤ heatBathDirichlet μ W g` for any positive weight `V`. -/
theorem lyapunov_drift_dirichlet_lower
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W
      (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (g ω) ^ 2) ≤
      heatBathDirichlet μ W g := by
  classical
  have hV_obs : Measure.Obs V M_v := ⟨hV.meas, hV.abs_le⟩
  have hinv_obs : Measure.Obs (fun ω ↦ (V ω)⁻¹) m_v⁻¹ := ttcd_obs_inv_weight hV
  have hrat_obs : Measure.Obs (fun ω ↦ (g ω) ^ 2 / V ω) (Kg * Kg * m_v⁻¹) := by
    have hpt : (fun ω ↦ (g ω) ^ 2 / V ω) = fun ω ↦ (g ω) ^ 2 * (V ω)⁻¹ := by
      funext ω; exact div_eq_mul_inv _ _
    rw [hpt]; exact obs_mul (obs_sq hg) hinv_obs
  have hterm : ∀ s : S,
      Measure.gibbs μ W (fun ω ↦ ((V ω - Measure.condExp μ W s V ω) / V ω) * (g ω) ^ 2) ≤
        Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := by
    intro s
    have hEV_obs := Measure.condExp_obs (μ := μ) hW s hV_obs
    have hEg_obs := Measure.condExp_obs (μ := μ) hW s hg
    have hEr_obs := Measure.condExp_obs (μ := μ) hW s hrat_obs
    have hcs_int : Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s g ω) ^ 2) ≤
        Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s V ω *
          Measure.condExp μ W s (fun ω' ↦ (g ω') ^ 2 / V ω') ω) := by
      have hnn := gibbs_nonneg (μ := μ) hW
        (obs_sub (obs_mul hEV_obs hEr_obs) (obs_sq hEg_obs))
        (fun ω ↦ sub_nonneg.mpr (ttcd_condExp_sq_le_mul_weight μ hW hV s hg ω))
      rw [Measure.gibbs_sub (μ := μ) hW (obs_mul hEV_obs hEr_obs) (obs_sq hEg_obs)] at hnn
      linarith
    have htower := (gibbs_condExp_mul_eq μ hW s hV_obs hrat_obs).1.symm
    have hcs_tower := hcs_int.trans_eq htower
    have hfl := (ttcd_gibbs_fluct_sq_eq μ hW s hg).1
    have hrew : (fun ω ↦ ((V ω - Measure.condExp μ W s V ω) / V ω) * (g ω) ^ 2) =
        fun ω ↦ (g ω) ^ 2 - Measure.condExp μ W s V ω * ((g ω) ^ 2 / V ω) := by
      funext ω; field_simp [(hV.pos ω).ne']
    rw [hrew, Measure.gibbs_sub (μ := μ) hW (obs_sq hg) (obs_mul hEV_obs hrat_obs), hfl]
    linarith
  have hsum_pt : (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (g ω) ^ 2) =
      fun ω ↦ ∑ s : S, ((V ω - Measure.condExp μ W s V ω) / V ω) * (g ω) ^ 2 := by
    funext ω; rw [Finset.sum_div, Finset.sum_mul]
  have hobs_s : ∀ s : S, Measure.Obs
      (fun ω ↦ ((V ω - Measure.condExp μ W s V ω) / V ω) * (g ω) ^ 2)
      ((M_v + M_v) * m_v⁻¹ * (Kg * Kg)) := fun s ↦ by
    have hpt : (fun ω ↦ ((V ω - Measure.condExp μ W s V ω) / V ω) * (g ω) ^ 2) =
        fun ω ↦ ((V ω - Measure.condExp μ W s V ω) * (V ω)⁻¹) * (g ω) ^ 2 := by
      funext _; ring
    rw [hpt]
    exact obs_mul (obs_mul (obs_sub hV_obs (Measure.condExp_obs (μ := μ) hW s hV_obs)) hinv_obs)
      (obs_sq hg)
  rw [hsum_pt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ hobs_s s)]
  unfold heatBathDirichlet
  exact Finset.sum_le_sum fun s _ ↦ hterm s

/-- **TTCD2b (`lyapunov_badSet_sq_le`):**
    `(θ + v) * E_W[1_R h²] ≤ heatBathDirichlet μ W h + v * E_W[h²]`. -/
theorem lyapunov_badSet_sq_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v θ v : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    {R : Set (S → G)} (hR_meas : MeasurableSet R) [DecidablePred (· ∈ R)]
    (hdrift_R : ∀ ω ∈ R, θ * V ω ≤ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
    (hdrift_all : ∀ ω : S → G, -v * V ω ≤ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    (θ + v) * Measure.gibbs μ W (fun ω ↦ if ω ∈ R then (h ω) ^ 2 else 0) ≤
      heatBathDirichlet μ W h + v * Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) ∧
    (0 ≤ v → θ * Measure.gibbs μ W (fun ω ↦ if ω ∈ R then (h ω) ^ 2 else 0) ≤
      heatBathDirichlet μ W h + v * Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2)) := by
  have hV_obs : Measure.Obs V M_v := ⟨hV.meas, hV.abs_le⟩
  have hinv_obs : Measure.Obs (fun ω ↦ (V ω)⁻¹) m_v⁻¹ := ttcd_obs_inv_weight hV
  have hHV_obs : Measure.Obs (fun ω ↦ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
      (∑ _s : S, (M_v + M_v)) :=
    obs_finset_sum Finset.univ fun s _ ↦ obs_sub hV_obs (Measure.condExp_obs (μ := μ) hW s hV_obs)
  have hrat_obs : Measure.Obs
      (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (h ω) ^ 2)
      (((∑ _s : S, (M_v + M_v)) * m_v⁻¹) * (Kh * Kh)) := by
    have hpt : (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (h ω) ^ 2) =
        fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) * (V ω)⁻¹) * (h ω) ^ 2 := by
      funext _; ring
    rw [hpt]; exact obs_mul (obs_mul hHV_obs hinv_obs) (obs_sq hh)
  have hind_obs : Measure.Obs (fun ω ↦ if ω ∈ R then (h ω) ^ 2 else 0) (Kh * Kh) := by
    refine ⟨Measurable.ite hR_meas (obs_sq hh).meas measurable_const, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ R
    · simp only [hω, ↓reduceIte]; exact (obs_sq hh).bd ω
    · simp only [hω, ↓reduceIte, abs_zero]; exact (obs_sq hh).nonneg_K
  have hlow_obs := obs_sub (obs_smul (θ + v) hind_obs) (obs_smul v (obs_sq hh))
  have hpt_le : ∀ ω : S → G,
      (θ + v) * (if ω ∈ R then (h ω) ^ 2 else 0) - v * (h ω) ^ 2 ≤
        ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (h ω) ^ 2 := by
    intro ω
    have hVp : 0 < V ω := hV.pos ω
    by_cases hω : ω ∈ R
    · simp only [hω, ↓reduceIte]
      have h1 : θ ≤ (∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω :=
        (le_div_iff₀ hVp).mpr (hdrift_R ω hω)
      have heq : (θ + v) * (h ω) ^ 2 - v * (h ω) ^ 2 = θ * (h ω) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · simp only [hω, ↓reduceIte, mul_zero, zero_sub]
      have h1 : -v ≤ (∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω :=
        (le_div_iff₀ hVp).mpr (hdrift_all ω)
      have heq : -(v * (h ω) ^ 2) = (-v) * (h ω) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hrat_obs hlow_obs)
    (fun ω ↦ sub_nonneg.mpr (hpt_le ω))
  rw [Measure.gibbs_sub (μ := μ) hW hrat_obs hlow_obs,
    Measure.gibbs_sub (μ := μ) hW (obs_smul (θ + v) hind_obs) (obs_smul v (obs_sq hh)),
    gibbs_smul (θ + v) W _, gibbs_smul v W _] at hnn
  have hlemE := lyapunov_drift_dirichlet_lower μ hW hV hh
  have hsharp : (θ + v) * Measure.gibbs μ W (fun ω ↦ if ω ∈ R then (h ω) ^ 2 else 0) ≤
      heatBathDirichlet μ W h + v * Measure.gibbs μ W (fun ω ↦ (h ω) ^ 2) := by linarith
  refine ⟨hsharp, fun hv_nn ↦ ?_⟩
  have hind_nn : 0 ≤ Measure.gibbs μ W (fun ω ↦ if ω ∈ R then (h ω) ^ 2 else 0) :=
    gibbs_nonneg (μ := μ) hW hind_obs fun _ ↦ by split_ifs <;> positivity
  nlinarith

/-- **TTCD2c (`lyapunov_badSet_prob_le`):**
    `μ_W(R) ≤ v / (θ + v)` whenever `0 < θ + v`. -/
theorem lyapunov_badSet_prob_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v θ v : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    {R : Set (S → G)} (hR_meas : MeasurableSet R) [DecidablePred (· ∈ R)]
    (hdrift_R : ∀ ω ∈ R, θ * V ω ≤ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
    (hdrift_all : ∀ ω : S → G, -v * V ω ≤ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
    (hθv : 0 < θ + v) :
    Measure.gibbs μ W (fun ω ↦ if ω ∈ R then (1 : ℝ) else 0) ≤ v / (θ + v) := by
  have h1 := (lyapunov_badSet_sq_le μ hW hV hR_meas hdrift_R hdrift_all
    (obs_const (S := S) (G := G) 1)).1
  have hdir0 : heatBathDirichlet μ W (fun _ ↦ (1 : ℝ)) = 0 := by
    unfold heatBathDirichlet
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hc : (fun ω : S → G ↦ (1 - Measure.condExp μ W s (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      funext ω
      have hce : Measure.condExp μ W s (fun _ ↦ (1 : ℝ)) ω = 1 := by
        unfold Measure.condExp
        rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
      rw [hce]; norm_num
    rw [hc]; exact gibbs_const μ hW 0
  have hsq1 : (fun _ : S → G ↦ ((1 : ℝ)) ^ 2) = fun _ ↦ (1 : ℝ) := by funext _; norm_num
  have hind1 : (fun ω : S → G ↦ if ω ∈ R then ((1 : ℝ)) ^ 2 else 0) =
      fun ω ↦ if ω ∈ R then (1 : ℝ) else 0 := by funext _; split_ifs <;> norm_num
  rw [hdir0, zero_add, hsq1, gibbs_const μ hW 1, mul_one, hind1] at h1
  rw [le_div_iff₀ hθv, mul_comm]; exact h1

/-- **TTCD2d (`barta_dirichlet_ceiling_of_lyapunov_drift` — `Reading Log §57.3`):**
    If `θ * V ω ≤ H V ω` on `R`, then for every bounded `g` vanishing outside `R`,
    `θ * E_W[g²] ≤ heatBathDirichlet μ W g` (`θ ≤ λ_D(R)`, independent of `v`). -/
theorem barta_dirichlet_ceiling_of_lyapunov_drift
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v θ : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    {R : Set (S → G)}
    (hdrift_R : ∀ ω ∈ R, θ * V ω ≤ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hsupp : ∀ ω : S → G, ω ∉ R → g ω = 0) :
    θ * Measure.gibbs μ W (fun ω ↦ (g ω) ^ 2) ≤ heatBathDirichlet μ W g := by
  have hV_obs : Measure.Obs V M_v := ⟨hV.meas, hV.abs_le⟩
  have hinv_obs : Measure.Obs (fun ω ↦ (V ω)⁻¹) m_v⁻¹ := ttcd_obs_inv_weight hV
  have hHV_obs : Measure.Obs (fun ω ↦ ∑ s : S, (V ω - Measure.condExp μ W s V ω))
      (∑ _s : S, (M_v + M_v)) :=
    obs_finset_sum Finset.univ fun s _ ↦ obs_sub hV_obs (Measure.condExp_obs (μ := μ) hW s hV_obs)
  have hrat_obs : Measure.Obs
      (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (g ω) ^ 2)
      (((∑ _s : S, (M_v + M_v)) * m_v⁻¹) * (Kg * Kg)) := by
    have hpt : (fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (g ω) ^ 2) =
        fun ω ↦ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) * (V ω)⁻¹) * (g ω) ^ 2 := by
      funext _; ring
    rw [hpt]; exact obs_mul (obs_mul hHV_obs hinv_obs) (obs_sq hg)
  have hpt : ∀ ω : S → G,
      θ * (g ω) ^ 2 ≤ ((∑ s : S, (V ω - Measure.condExp μ W s V ω)) / V ω) * (g ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ R
    · exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (hV.pos ω)).mpr (hdrift_R ω hω)) (sq_nonneg _)
    · simp [hsupp ω hω]
  have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hrat_obs (obs_smul θ (obs_sq hg)))
    fun ω ↦ sub_nonneg.mpr (hpt ω)
  rw [Measure.gibbs_sub (μ := μ) hW hrat_obs (obs_smul θ (obs_sq hg)),
    gibbs_smul θ W _] at hnn
  linarith [lyapunov_drift_dirichlet_lower μ hW hV hg]

/-- **TTCD2e (`skepe_rational_barta_drift_cert` — `#183` Item 3):**
    Exact integer cross-multiplied Collatz–Wielandt / Barta ratio certificate. -/
theorem skepe_rational_barta_drift_cert
    {Ω : Type*} (R : Set Ω)
    (p q : Ω → ℤ) {θ_num θ_den v_num v_den : ℤ}
    (hθ_den : 0 < θ_den) (hv_den : 0 < v_den)
    (hp_pos : ∀ ω : Ω, 0 < p ω)
    (hR_int : ∀ ω ∈ R, θ_num * p ω ≤ θ_den * q ω)
    (hall_int : ∀ ω : Ω, -(v_num * p ω) ≤ v_den * q ω) :
    (∀ ω ∈ R, ((θ_num : ℝ) / (θ_den : ℝ)) * (p ω : ℝ) ≤ (q ω : ℝ)) ∧
    (∀ ω : Ω, -((v_num : ℝ) / (v_den : ℝ)) * (p ω : ℝ) ≤ (q ω : ℝ)) := by
  have _ := hp_pos
  have hθd_r : (0 : ℝ) < (θ_den : ℝ) := by exact_mod_cast hθ_den
  have hvd_r : (0 : ℝ) < (v_den : ℝ) := by exact_mod_cast hv_den
  refine ⟨fun ω hω ↦ ?_, fun ω ↦ ?_⟩
  · have hi : (θ_num : ℝ) * (p ω : ℝ) ≤ (θ_den : ℝ) * (q ω : ℝ) := by
      exact_mod_cast hR_int ω hω
    rw [div_mul_eq_mul_div, div_le_iff₀ hθd_r]; linarith
  · have hi : -((v_num : ℝ) * (p ω : ℝ)) ≤ (v_den : ℝ) * (q ω : ℝ) := by
      exact_mod_cast hall_int ω
    have hneg : -((v_num : ℝ) / (v_den : ℝ)) * (p ω : ℝ) =
        -((v_num : ℝ) * (p ω : ℝ)) / (v_den : ℝ) := by ring
    rw [hneg, div_le_iff₀ hvd_r]; linarith

/-- **TTCD2f (`kraspedon_rational_ldlt_gap_cert` — `#183` Item 3):**
    Root-free `L - c • P = Bᵀ D B` (`d j ≥ 0`) rational spectral-gap certificate. -/
theorem kraspedon_rational_ldlt_gap_cert
    {n m : Type*} [Fintype n] [Fintype m]
    (L P : n → n → ℝ) (B : m → n → ℝ) (d : m → ℝ) (c : ℝ)
    (hd_nn : ∀ j : m, 0 ≤ d j)
    (hcert : ∀ i k : n, L i k - c * P i k = ∑ j : m, d j * B j i * B j k)
    (x : n → ℝ) :
    c * (∑ i : n, ∑ k : n, x i * P i k * x k) ≤
      ∑ i : n, ∑ k : n, x i * L i k * x k := by
  have hdiff : (∑ i : n, ∑ k : n, x i * L i k * x k) -
      c * (∑ i : n, ∑ k : n, x i * P i k * x k) =
      ∑ j : m, d j * (∑ i : n, B j i * x i) ^ 2 := by
    have h1 : c * (∑ i : n, ∑ k : n, x i * P i k * x k) =
        ∑ i : n, ∑ k : n, x i * (c * P i k) * x k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, ← Finset.sum_sub_distrib]
    have h2 : (∑ i : n, (∑ k : n, x i * L i k * x k - ∑ k : n, x i * (c * P i k) * x k)) =
        ∑ i : n, ∑ k : n, ∑ j : m, d j * (B j i * x i) * (B j k * x k) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc x i * L i k * x k - x i * (c * P i k) * x k
          = x i * (L i k - c * P i k) * x k := by ring
        _ = x i * (∑ j : m, d j * B j i * B j k) * x k := by rw [hcert i k]
        _ = ∑ j : m, d j * (B j i * x i) * (B j k * x k) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i : n, ∑ k : n, ∑ j : m, d j * (B j i * x i) * (B j k * x k)) =
        ∑ j : m, ∑ i : n, ∑ k : n, d j * (B j i * x i) * (B j k * x k) := by
      have ha : (∑ i : n, ∑ k : n, ∑ j : m, d j * (B j i * x i) * (B j k * x k)) =
          ∑ i : n, ∑ j : m, ∑ k : n, d j * (B j i * x i) * (B j k * x k) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [ha]; exact Finset.sum_comm
    rw [h2, h3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : 0 ≤ ∑ j : m, d j * (∑ i : n, B j i * x i) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd_nn j) (sq_nonneg _)
  linarith

private lemma ttcd_sum_fluct_dirichlet_le_operatorSq
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (NI : S → S → Prop) (N_int : S → Finset S) {D_int : ℕ}
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_comm : ∀ s t : S, s ≠ t → NI s t → ∀ ω : S → G,
      Measure.condExp μ W t (Measure.condExp μ W s g) ω =
        Measure.condExp μ W s (Measure.condExp μ W t g) ω) :
    (∑ s : S, heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) +
        2 * (D_int : ℝ) * heatBathDirichlet μ W g := by
  classical
  have hce_sub : ∀ (a : S) {u v : (S → G) → ℝ} {Ku Kv : ℝ}
      (hu : Measure.Obs u Ku) (hv : Measure.Obs v Kv) (ω : S → G),
      Measure.condExp μ W a (fun ω' ↦ u ω' - v ω') ω =
        Measure.condExp μ W a u ω - Measure.condExp μ W a v ω := by
    intro a u v Ku Kv hu hv ω; unfold Measure.condExp
    have hiu := (Measure.cond_integrable (μ := μ) hW a ω).mul_bdd
      (hu.meas.comp (Measure.measurable_update_spin ω a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hu.bd _)
    have hiv := (Measure.cond_integrable (μ := μ) hW a ω).mul_bdd
      (hv.meas.comp (Measure.measurable_update_spin ω a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hv.bd _)
    have hpt : (fun x ↦ Measure.cond μ W a ω x *
        (u (Function.update ω a x) - v (Function.update ω a x))) =
        fun x ↦ Measure.cond μ W a ω x * u (Function.update ω a x) -
          Measure.cond μ W a ω x * v (Function.update ω a x) := by funext _; ring
    have hdiff := MeasureTheory.integral_sub hiu hiv
    dsimp [Function.comp] at hdiff
    rw [hpt, hdiff]
  let P : S → (S → G) → ℝ := fun s ω ↦ g ω - Measure.condExp μ W s g ω
  have hP_obs : ∀ s : S, Measure.Obs (P s) (Kg + Kg) :=
    fun s ↦ obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)
  have hP_idem : ∀ (s : S) (ω : S → G),
      P s ω - Measure.condExp μ W s (P s) ω = P s ω := fun s ω ↦ by
    dsimp [P]
    rw [hce_sub s hg (Measure.condExp_obs (μ := μ) hW s hg) ω]
    have hce_id : Measure.condExp μ W s (Measure.condExp μ W s g) ω =
        Measure.condExp μ W s g ω := by
      change (∫ x, Measure.cond μ W s ω x *
          Measure.condExp μ W s g (Function.update ω s x) ∂μ) = _
      simp_rw [Measure.condExp_update W s g ω]
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    rw [hce_id, sub_self, sub_zero]
  let Ip : S → S → ℝ := fun s t ↦ Measure.gibbs μ W (fun ω ↦ P s ω * P t ω)
  let Qp : S → S → ℝ :=
    fun s t ↦ Measure.gibbs μ W (fun ω ↦ (P s ω - Measure.condExp μ W t (P s) ω) ^ 2)
  set D : ℝ := heatBathDirichlet μ W g
  have hD_eq : D = ∑ s : S, Ip s s := by unfold D heatBathDirichlet Ip P; simp_rw [sq]
  have hIp_diag_nn : ∀ s : S, 0 ≤ Ip s s := fun s ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg (μ := μ) hW (obs_sq (hP_obs s)) fun _ ↦ sq_nonneg _
  have hQp_le_diag : ∀ s t : S, Qp s t ≤ Ip s s := fun s t ↦ by
    have hfl := (ttcd_gibbs_fluct_sq_eq μ hW t (hP_obs s)).1
    have hce_nn := gibbs_nonneg (μ := μ) hW
      (obs_sq (Measure.condExp_obs (μ := μ) hW t (hP_obs s))) fun _ ↦ sq_nonneg _
    dsimp [Qp, Ip]; simp_rw [← sq]; linarith
  have hQp_self : ∀ s : S, Qp s s = Ip s s := fun s ↦ by
    dsimp [Qp, Ip]; simp_rw [hP_idem s, sq]
  have hQp_ni : ∀ s t : S, s ≠ t → NI s t → Qp s t = Ip s t := by
    intro s t hst hni
    have hcomm : ∀ ω : S → G, P s ω - Measure.condExp μ W t (P s) ω =
        P t ω - Measure.condExp μ W s (P t) ω := fun ω ↦ by
      dsimp [P]
      rw [hce_sub t hg (Measure.condExp_obs (μ := μ) hW s hg) ω,
        hce_sub s hg (Measure.condExp_obs (μ := μ) hW t hg) ω, hni_comm s t hst hni ω]; ring
    dsimp [Qp]
    rw [(ttcd_gibbs_fluct_sq_eq μ hW t (hP_obs s)).2]
    simp_rw [hcomm]
    rw [(ttcd_gibbs_fluct_self_adj μ hW s (hP_obs s) (hP_obs t)).2.symm]
    simp_rw [hP_idem s]; rfl
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := fun s t ↦ by
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs s) (hP_obs t))) fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (P s ω + P t ω) ^ 2) =
        fun ω ↦ (P s ω * P s ω + P t ω * P t ω) + 2 * (P s ω * P t ω) := by funext _; ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)))
        (obs_smul 2 (obs_mul (hP_obs s) (hP_obs t))),
      gibbs_add hW (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  have hpair_le : ∀ s t : S,
      Qp s t ≤ Ip s t + if s ≠ t ∧ ¬ NI s t then Ip s s + (Ip s s + Ip t t) / 2 else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp [hQp_self s]
    · by_cases hni : NI s t
      · simp [hst, hni, hQp_ni s t hst hni]
      · simp only [hst, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        linarith [hQp_le_diag s t, hIp_cs s t]
  have hpen_le : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NI s t then Ip s s + (Ip s s + Ip t t) / 2 else 0) ≤
      2 * (D_int : ℝ) * D := by
    have hsplit : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NI s t then Ip s s + (Ip s s + Ip t t) / 2 else 0) =
        (3 / 2 : ℝ) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) +
        (1 / 2 : ℝ) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    have heq_st : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) =
        ∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hc : s ≠ t ∧ ¬ NI s t
      · have hc' : t ≠ s ∧ ¬ NI t s := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm t s h)⟩
        simp [hc, hc']
      · have hc' : ¬ (t ≠ s ∧ ¬ NI t s) := fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm s t h')⟩
        simp [hc, hc']
    have hrow : ∀ s : S, (∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * Ip s s := fun s ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn s)
      have hsub : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NI s t) ⊆ N_int s :=
        fun t ht ↦ hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card s)
    have hsum_le : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * D := by
      calc (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0)
          ≤ ∑ s : S, (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow s
        _ = (D_int : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
    rw [hsplit, heq_st]; linarith
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
      ∑ s : S, ∑ t : S, Ip s t := by
    have hpt : (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
        fun ω ↦ ∑ s : S, ∑ t : S, P s ω * P t ω := by
      funext _; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum Finset.univ hW fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t)
  have hlhs_eq : (∑ s : S, heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω)) =
      ∑ s : S, ∑ t : S, Qp s t := rfl
  dsimp [P] at htot_sq
  rw [hlhs_eq, htot_sq]
  have hsum_pair : (∑ s : S, ∑ t : S, Qp s t) ≤
      (∑ s : S, ∑ t : S, Ip s t) +
        ∑ s : S, ∑ t : S,
          if s ≠ t ∧ ¬ NI s t then Ip s s + (Ip s s + Ip t t) / 2 else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ ↦ hpair_le s t
  linarith

/-- Taper-weighted root-gap average `S^tap_s(ω) := A₁⁻¹ * ∑_i w i s * σ i ω`. -/
def taperedRootGapAvg {S ι : Type*} [Fintype ι] {G : Type*}
    (w : ι → S → ℝ) (A₁ : ℝ) (σ : ι → (S → G) → ℝ)
    (s : S) (ω : S → G) : ℝ :=
  A₁⁻¹ * ∑ i : ι, w i s * σ i ω

/-- **TTCD2g (`tapered_fibre_lemmaK_operatorSq` — `Reading Log §56.9(7)(b)`):**
    Tapered Fibre-Multiplier Lemma K (`0` commutator penalty on `σ_i`, `0` upper cap). -/
theorem tapered_fibre_lemmaK_operatorSq
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ)
    {n_cov D_int : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap σ_bar : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap) (hσ_nn : 0 ≤ σ_bar)
    (hw_nn : ∀ (i : ι) (s : S), 0 ≤ w i s)
    (hw_supp : ∀ (i : ι) (s : S), s ∉ B i → w i s = 0)
    (hw_sum1 : ∀ s : S, (∑ i : ι, w i s) = A₁)
    (hw_sum2 : ∀ s : S, (∑ i : ι, (w i s) ^ 2) = A₂)
    (hw_diff : ∀ s t : S, s ≠ t → ¬ NI s t →
      (∑ i : ι, (w i s - w i t) ^ 2) ≤ 2 * A₂ * ε_tap)
    (hcov_le : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : S, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) *
        (g ω - Measure.condExp μ W t g ω)))
    (Q_patch : ι → (S → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (σ : ι → (S → G) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ i : ι, Measure.Obs (σ i) Kσ)
    (hσ_pos_nn : ∀ (i : ι) (ω : S → G), 0 ≤ σ i ω)
    (hQ_proj_σ : ∀ (i : ι), ∀ s ∈ B i,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ σ i ω * (g ω - Measure.condExp μ W s g ω) ^ 2))
    (hQ_fibre : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) ^ 2) ≤
        ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :
    let c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
    (c_tap * σ_bar ^ 2 - ε_tap * (D_int : ℝ)) * heatBathDirichlet μ W g -
      2 * c_tap * σ_bar ^ 2 *
        (∑ s : S, Measure.gibbs μ W
          (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
            (g ω - Measure.condExp μ W s g ω) ^ 2 else 0)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) := by
  classical
  have _ := hw_sum1
  dsimp only
  have hn_pos_r : (0 : ℝ) < (n_cov : ℝ) := by exact_mod_cast hn_pos
  let P : S → (S → G) → ℝ := fun s ω ↦ g ω - Measure.condExp μ W s g ω
  have hP_obs : ∀ s : S, Measure.Obs (P s) (Kg + Kg) :=
    fun s ↦ obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)
  let Ip : S → S → ℝ := fun s t ↦ Measure.gibbs μ W (fun ω ↦ P s ω * P t ω)
  set D : ℝ := heatBathDirichlet μ W g
  have hD_eq : D = ∑ s : S, Ip s s := by unfold D heatBathDirichlet Ip P; simp_rw [sq]
  have hIp_diag_nn : ∀ s : S, 0 ≤ Ip s s := fun s ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg (μ := μ) hW (obs_sq (hP_obs s)) fun _ ↦ sq_nonneg _
  let Qσ : ι → (S → G) → ℝ := fun i ω ↦ σ i ω * Q_patch i ω
  have hQσ_obs : ∀ i : ι, Measure.Obs (Qσ i) (Kσ * KQ) := fun i ↦ obs_mul (hσ_obs i) (hQ_obs i)
  let Hw : ι → (S → G) → ℝ := fun i ω ↦ ∑ s : S, w i s * P s ω
  have hHw_obs : ∀ i : ι, Measure.Obs (Hw i) (∑ s : S, |w i s| * (Kg + Kg)) := fun i ↦ by
    refine ⟨Finset.measurable_sum Finset.univ fun s _ ↦ measurable_const.mul (hP_obs s).meas,
      fun ω ↦ ?_⟩
    calc |∑ s : S, w i s * P s ω|
        ≤ ∑ s : S, |w i s * P s ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : S, |w i s| * |P s ω| := Finset.sum_congr rfl fun s _ ↦ abs_mul _ _
      _ ≤ ∑ s : S, |w i s| * (Kg + Kg) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ((hP_obs s).bd ω) (abs_nonneg _)
  set U_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Qσ i ω) ^ 2)
  set V_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2)
  have hU_le : U_sum ≤ (n_cov : ℝ) * D := by
    calc U_sum
        ≤ ∑ i : ι, ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (P s ω) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hQ_fibre i
      _ = ∑ i : ι, ∑ s : S, if s ∈ B i then Ip s s else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [sq]; rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = ∑ s : S, ∑ i : ι, if s ∈ B i then Ip s s else 0 := Finset.sum_comm
      _ ≤ ∑ s : S, (n_cov : ℝ) * Ip s s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov_le s) (hIp_diag_nn s)
      _ = (n_cov : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
  have hcross_tot : (∑ i : ι, Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω)) =
      A₁ * ∑ s : S, Measure.gibbs μ W (fun ω ↦ taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2) := by
    have hcross_i : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω) =
        ∑ s : S, w i s * Measure.gibbs μ W (fun ω ↦ σ i ω * (P s ω) ^ 2) := by
      intro i
      have hpt : (fun ω ↦ Qσ i ω * Hw i ω) =
          fun ω ↦ ∑ s : S, w i s * (Qσ i ω * P s ω) := by
        funext ω; dsimp [Hw]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW
        (fun s _ ↦ obs_smul (w i s) (obs_mul (hQσ_obs i) (hP_obs s)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [gibbs_smul (w i s) W _]
      by_cases hs : s ∈ B i
      · exact congrArg (w i s * ·) (hQ_proj_σ i s hs)
      · rw [hw_supp i s hs, zero_mul, zero_mul]
    simp_rw [hcross_i]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpt : (fun ω ↦ A₁ * (taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2)) =
        fun ω ↦ ∑ i : ι, w i s * (σ i ω * (P s ω) ^ 2) := by
      funext ω; dsimp [taperedRootGapAvg]
      have hm : A₁ * (A₁⁻¹ * ∑ i : ι, w i s * σ i ω) = ∑ i : ι, w i s * σ i ω := by
        field_simp [hA₁.ne']
      calc A₁ * ((A₁⁻¹ * ∑ i : ι, w i s * σ i ω) * (P s ω) ^ 2)
          = (A₁ * (A₁⁻¹ * ∑ i : ι, w i s * σ i ω)) * (P s ω) ^ 2 := by ring
        _ = (∑ i : ι, w i s * σ i ω) * (P s ω) ^ 2 := by rw [hm]
        _ = ∑ i : ι, w i s * (σ i ω * (P s ω) ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← gibbs_smul A₁ W _, hpt, gibbs_finset_sum Finset.univ hW
      (fun i _ ↦ obs_smul (w i s) (obs_mul (hσ_obs i) (obs_sq (hP_obs s))))]
    exact Finset.sum_congr rfl fun i _ ↦ (gibbs_smul (μ := μ) (w i s) W _).symm
  set t₀ : ℝ := A₁ * σ_bar / (n_cov : ℝ)
  have hquad_nn : 0 ≤ t₀ ^ 2 * U_sum -
      2 * t₀ * (A₁ * ∑ s : S,
        Measure.gibbs μ W (fun ω ↦ taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2)) + V_sum := by
    have hterm : ∀ i : ι, 0 ≤ t₀ ^ 2 * Measure.gibbs μ W (fun ω ↦ (Qσ i ω) ^ 2) -
        2 * t₀ * Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω) +
        Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) := by
      intro i
      have hsq_nn := gibbs_nonneg (μ := μ) hW
        (obs_sq (obs_sub (obs_smul t₀ (hQσ_obs i)) (hHw_obs i))) fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (t₀ * Qσ i ω - Hw i ω) ^ 2) =
          fun ω ↦ (t₀ ^ 2 * (Qσ i ω) ^ 2 + (-2 * t₀) * (Qσ i ω * Hw i ω)) + (Hw i ω) ^ 2 := by
        funext _; ring
      rw [hexp,
        gibbs_add hW
          (obs_add (obs_smul (t₀ ^ 2) (obs_sq (hQσ_obs i)))
            (obs_smul (-2 * t₀) (obs_mul (hQσ_obs i) (hHw_obs i))))
          (obs_sq (hHw_obs i)),
        gibbs_add hW (obs_smul (t₀ ^ 2) (obs_sq (hQσ_obs i)))
          (obs_smul (-2 * t₀) (obs_mul (hQσ_obs i) (hHw_obs i))),
        gibbs_smul (t₀ ^ 2) W _, gibbs_smul (-2 * t₀) W _] at hsq_nn
      linarith
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hcross_tot] at hsum; linarith
  have hS_obs : ∀ s : S, Measure.Obs (taperedRootGapAvg w A₁ σ s)
      (|A₁⁻¹| * ∑ i : ι, |w i s| * Kσ) := fun s ↦ by
    unfold taperedRootGapAvg
    exact obs_smul _ (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i s) (hσ_obs i))
  have hS_nn : ∀ (s : S) (ω : S → G), 0 ≤ taperedRootGapAvg w A₁ σ s ω := fun s ω ↦
    mul_nonneg (inv_nonneg.mpr hA₁.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i s) (hσ_pos_nn i ω))
  have hS_lower : ∀ s : S,
      σ_bar * Ip s s -
        σ_bar * Measure.gibbs μ W
          (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then (P s ω) ^ 2 else 0) ≤
        Measure.gibbs μ W (fun ω ↦ taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2) := by
    intro s
    have hR_m : MeasurableSet {ω : S → G | taperedRootGapAvg w A₁ σ s ω < σ_bar} :=
      measurableSet_lt (hS_obs s).meas measurable_const
    have hPs2 := obs_sq (hP_obs s)
    have hind : Measure.Obs
        (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then (P s ω) ^ 2 else 0)
        ((Kg + Kg) * (Kg + Kg)) := by
      refine ⟨Measurable.ite hR_m hPs2.meas measurable_const, fun ω ↦ ?_⟩
      by_cases hc : taperedRootGapAvg w A₁ σ s ω < σ_bar
      · simp only [hc, ↓reduceIte]; exact hPs2.bd ω
      · simp only [hc, ↓reduceIte, abs_zero]; exact hPs2.nonneg_K
    have hlhs := obs_sub (obs_smul σ_bar hPs2) (obs_smul σ_bar hind)
    have hrhs := obs_mul (hS_obs s) hPs2
    have hpt : ∀ ω : S → G,
        σ_bar * (P s ω) ^ 2 -
          σ_bar * (if taperedRootGapAvg w A₁ σ s ω < σ_bar then (P s ω) ^ 2 else 0) ≤
          taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2 := by
      intro ω
      by_cases hc : taperedRootGapAvg w A₁ σ s ω < σ_bar
      · simp only [hc, ↓reduceIte, sub_self]; exact mul_nonneg (hS_nn s ω) (sq_nonneg _)
      · simp only [hc, ↓reduceIte, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hc) (sq_nonneg _)
    have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hrhs hlhs) fun ω ↦ sub_nonneg.mpr (hpt ω)
    rw [Measure.gibbs_sub (μ := μ) hW hrhs hlhs,
      Measure.gibbs_sub (μ := μ) hW (obs_smul σ_bar hPs2) (obs_smul σ_bar hind),
      gibbs_smul σ_bar W _, gibbs_smul σ_bar W _] at hnn
    dsimp [Ip]; simp_rw [← sq]; linarith
  set R_bad_sum := ∑ s : S, Measure.gibbs μ W
    (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then (P s ω) ^ 2 else 0)
  have hS_sum : σ_bar * D - σ_bar * R_bad_sum ≤
      ∑ s : S, Measure.gibbs μ W (fun ω ↦ taperedRootGapAvg w A₁ σ s ω * (P s ω) ^ 2) := by
    rw [hD_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s _ ↦ hS_lower s
  have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; positivity
  have hlow_V : (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
      2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * R_bad_sum ≤ V_sum := by
    have hm1 := mul_le_mul_of_nonneg_left hU_le (sq_nonneg t₀)
    have hm2 := mul_le_mul_of_nonneg_left hS_sum
      (mul_nonneg (mul_nonneg two_pos.le ht₀_nn) hA₁.le)
    have halg : 2 * t₀ * A₁ * (σ_bar * D - σ_bar * R_bad_sum) - t₀ ^ 2 * ((n_cov : ℝ) * D) =
        (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
          2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * R_bad_sum := by
      dsimp [t₀]; field_simp [hn_pos_r.ne']; ring
    linarith [hquad_nn, hm1, hm2, halg]
  have hV_expand : V_sum = ∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t := by
    have h_each : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) =
        ∑ s : S, ∑ t : S, (w i s * w i t) * Ip s t := fun i ↦ by
      have hpt : (fun ω ↦ (Hw i ω) ^ 2) =
          fun ω ↦ ∑ s : S, ∑ t : S, (w i s * w i t) * (P s ω * P t ω) := by
        funext ω; dsimp [Hw]; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [gibbs_finset_sum Finset.univ hW (fun t _ ↦
        obs_smul (w i s * w i t) (obs_mul (hP_obs s) (hP_obs t)))]
      exact Finset.sum_congr rfl fun t _ ↦ gibbs_smul (w i s * w i t) W _
    unfold V_sum; simp_rw [h_each]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul Finset.univ _ (Ip s t)).symm
  have hw_gap_id : ∀ s t : S,
      A₂ - (∑ i : ι, w i s * w i t) = (1 / 2 : ℝ) * ∑ i : ι, (w i s - w i t) ^ 2 := by
    intro s t
    have hsq : (∑ i : ι, (w i s - w i t) ^ 2) =
        (∑ i : ι, (w i s) ^ 2) + (∑ i : ι, (w i t) ^ 2) - 2 * ∑ i : ι, w i s * w i t := by
      have hpt : ∀ i : ι, (w i s - w i t) ^ 2 =
          (w i s) ^ 2 + (w i t) ^ 2 - 2 * (w i s * w i t) := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq, hw_sum2 s, hw_sum2 t]; ring
  have hIp_cs : ∀ s t : S, -((Ip s s + Ip t t) / 2) ≤ Ip s t := fun s t ↦ by
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs s) (hP_obs t))) fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (P s ω + P t ω) ^ 2) =
        fun ω ↦ (P s ω * P s ω + P t ω * P t ω) + 2 * (P s ω * P t ω) := by funext _; ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)))
        (obs_smul 2 (obs_mul (hP_obs s) (hP_obs t))),
      gibbs_add hW (obs_mul (hP_obs s) (hP_obs s)) (obs_mul (hP_obs t) (hP_obs t)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  have hpair_upper : ∀ s t : S,
      (∑ i : ι, w i s * w i t) * Ip s t ≤
        A₂ * Ip s t +
          if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := by
    intro s t
    have hgap_nn : 0 ≤ A₂ - ∑ i : ι, w i s * w i t := by
      rw [hw_gap_id s t]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hst : s = t
    · subst hst; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      simp_rw [← sq]; rw [hw_sum2 s]
    · by_cases hni : NI s t
      · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        nlinarith [hni_ip s t hst hni]
      · simp only [hst, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
        have hdiff_le : A₂ - (∑ i : ι, w i s * w i t) ≤ A₂ * ε_tap := by
          rw [hw_gap_id s t]; linarith [hw_diff s t hst hni]
        have hdiag_nn : 0 ≤ (Ip s s + Ip t t) / 2 := by linarith [hIp_diag_nn s, hIp_diag_nn t]
        nlinarith [hIp_cs s t]
  have hpen_sum : (∑ s : S, ∑ t : S,
      if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) ≤
      A₂ * ε_tap * (D_int : ℝ) * D := by
    have hsplit : (∑ s : S, ∑ t : S,
        if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0) =
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) +
        (A₂ * ε_tap / 2) * (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
    have heq_st : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip t t else 0) =
        ∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hc : s ≠ t ∧ ¬ NI s t
      · have hc' : t ≠ s ∧ ¬ NI t s := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm t s h)⟩
        simp [hc, hc']
      · have hc' : ¬ (t ≠ s ∧ ¬ NI t s) := fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm s t h')⟩
        simp [hc, hc']
    rw [hsplit, heq_st]
    have hrow : ∀ s : S, (∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * Ip s s := fun s ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn s)
      have hsub : (Finset.univ.filter fun t : S ↦ s ≠ t ∧ ¬ NI s t) ⊆ N_int s :=
        fun t ht ↦ hdeg_sub s t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card s)
    have hsum_le : (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0) ≤
        (D_int : ℝ) * D := by
      calc (∑ s : S, ∑ t : S, if s ≠ t ∧ ¬ NI s t then Ip s s else 0)
          ≤ ∑ s : S, (D_int : ℝ) * Ip s s := Finset.sum_le_sum fun s _ ↦ hrow s
        _ = (D_int : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
    have hcoeff_nn : 0 ≤ A₂ * ε_tap := mul_nonneg hA₂.le hε_nn
    nlinarith
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
      ∑ s : S, ∑ t : S, Ip s t := by
    have hpt : (fun ω ↦ (∑ s : S, P s ω) ^ 2) =
        fun ω ↦ ∑ s : S, ∑ t : S, P s ω * P t ω := by
      funext _; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun s _ ↦ obs_finset_sum Finset.univ fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t))]
    exact Finset.sum_congr rfl fun s _ ↦ gibbs_finset_sum Finset.univ hW fun t _ ↦
      obs_mul (hP_obs s) (hP_obs t)
  have hV_upper : V_sum ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) +
        A₂ * ε_tap * (D_int : ℝ) * D := by
    rw [hV_expand, htot_sq, Finset.mul_sum]
    have h1 : (∑ s : S, ∑ t : S, (∑ i : ι, w i s * w i t) * Ip s t) ≤
        (∑ s : S, ∑ t : S, A₂ * Ip s t) +
          ∑ s : S, ∑ t : S,
            if s ≠ t ∧ ¬ NI s t then A₂ * ε_tap * ((Ip s s + Ip t t) / 2) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ ↦ hpair_upper s t
    have h2 : (∑ s : S, ∑ t : S, A₂ * Ip s t) = ∑ s : S, A₂ * ∑ t : S, Ip s t :=
      Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum Finset.univ (Ip s) A₂).symm
    linarith
  have hcomb := hlow_V.trans hV_upper
  have hmul_A2 : A₂ * (((A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * σ_bar ^ 2 - ε_tap * (D_int : ℝ)) * D -
      2 * (A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * σ_bar ^ 2 * R_bad_sum) ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ s : S, P s ω) ^ 2) := by
    have hrew : A₂ * (((A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * σ_bar ^ 2 - ε_tap * (D_int : ℝ)) * D -
        2 * (A₁ ^ 2 / ((n_cov : ℝ) * A₂)) * σ_bar ^ 2 * R_bad_sum) =
        (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
          2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * R_bad_sum -
          A₂ * ε_tap * (D_int : ℝ) * D := by
      field_simp [hn_pos_r.ne', hA₂.ne']; ring
    linarith
  exact le_of_mul_le_mul_left hmul_A2 hA₂

/-- **TTCD2h (`tapered_typical_outside_operatorSq_tb` — `Reading Log §§56.9(7)(b), 57.2`):**
    Tapered Theorem TB (`O(ε_tap * D_int)` typical-outside operator-square inequality). -/
theorem tapered_typical_outside_operatorSq_tb
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ)
    {n_cov D_int : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap σ_bar θ v : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap)
    (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (hw_nn : ∀ (i : ι) (s : S), 0 ≤ w i s)
    (hw_supp : ∀ (i : ι) (s : S), s ∉ B i → w i s = 0)
    (hw_sum1 : ∀ s : S, (∑ i : ι, w i s) = A₁)
    (hw_sum2 : ∀ s : S, (∑ i : ι, (w i s) ^ 2) = A₂)
    (hw_diff : ∀ s t : S, s ≠ t → ¬ NI s t →
      (∑ i : ι, (w i s - w i t) ^ 2) ≤ 2 * A₂ * ε_tap)
    (hcov_le : ∀ s : S, (Finset.univ.filter fun i : ι ↦ s ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ s t : S, NI s t → NI t s)
    (hdeg_sub : ∀ s t : S, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : S, (N_int s).card ≤ D_int)
    (V : S → (S → G) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ s : S, Measure.Weight (V s) m_v M_v)
    (σ : ι → (S → G) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ i : ι, Measure.Obs (σ i) Kσ)
    (hσ_pos_nn : ∀ (i : ι) (ω : S → G), 0 ≤ σ i ω)
    (hdrift_R : ∀ (s : S) (ω : S → G), taperedRootGapAvg w A₁ σ s ω < σ_bar →
      θ * V s ω ≤ ∑ t : S, (V s ω - Measure.condExp μ W t (V s) ω))
    (hdrift_all : ∀ (s : S) (ω : S → G),
      -v * V s ω ≤ ∑ t : S, (V s ω - Measure.condExp μ W t (V s) ω))
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_comm : ∀ s t : S, s ≠ t → NI s t → ∀ ω : S → G,
      Measure.condExp μ W t (Measure.condExp μ W s g) ω =
        Measure.condExp μ W s (Measure.condExp μ W t g) ω)
    (Q_patch : ι → (S → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (hQ_proj_σ : ∀ (i : ι), ∀ s ∈ B i,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ σ i ω * (g ω - Measure.condExp μ W s g ω) ^ 2))
    (hQ_fibre : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) ^ 2) ≤
        ∑ s ∈ B i, Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :
    let c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
    ((c_tap * σ_bar ^ 2 * (1 - (4 * (D_int : ℝ) + 2 * v) / θ) - ε_tap * (D_int : ℝ)) /
        (1 + 2 * c_tap * σ_bar ^ 2 / θ)) * heatBathDirichlet μ W g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) := by
  classical
  have _ := hw_sum1
  dsimp only
  have hn_pos_r : (0 : ℝ) < (n_cov : ℝ) := by exact_mod_cast hn_pos
  set c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
  have hc_pos : 0 < c_tap := by dsimp [c_tap]; positivity
  have hni_ip : ∀ s t : S, s ≠ t → NI s t →
      0 ≤ Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) *
        (g ω - Measure.condExp μ W t g ω)) := by
    intro s t hst hni
    have hPs : Measure.Obs (fun ω ↦ g ω - Measure.condExp μ W s g ω) (Kg + Kg) :=
      obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)
    have hPt : Measure.Obs (fun ω ↦ g ω - Measure.condExp μ W t g ω) (Kg + Kg) :=
      obs_sub hg (Measure.condExp_obs (μ := μ) hW t hg)
    have hce_sub : ∀ (a : S) {u u' : (S → G) → ℝ} {Ku Ku' : ℝ}
        (hu : Measure.Obs u Ku) (hu' : Measure.Obs u' Ku') (ω : S → G),
        Measure.condExp μ W a (fun ω' ↦ u ω' - u' ω') ω =
          Measure.condExp μ W a u ω - Measure.condExp μ W a u' ω := by
      intro a u u' Ku Ku' hu hu' ω; unfold Measure.condExp
      have hiu := (Measure.cond_integrable (μ := μ) hW a ω).mul_bdd
        (hu.meas.comp (Measure.measurable_update_spin ω a)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hu.bd _)
      have hiu' := (Measure.cond_integrable (μ := μ) hW a ω).mul_bdd
        (hu'.meas.comp (Measure.measurable_update_spin ω a)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hu'.bd _)
      have hpt : (fun x ↦ Measure.cond μ W a ω x *
          (u (Function.update ω a x) - u' (Function.update ω a x))) =
          fun x ↦ Measure.cond μ W a ω x * u (Function.update ω a x) -
            Measure.cond μ W a ω x * u' (Function.update ω a x) := by funext _; ring
      have hdiff := MeasureTheory.integral_sub hiu hiu'
      dsimp [Function.comp] at hdiff
      rw [hpt, hdiff]
    have hcomm : ∀ ω : S → G,
        (g ω - Measure.condExp μ W s g ω) -
          Measure.condExp μ W t (fun ω' ↦ g ω' - Measure.condExp μ W s g ω') ω =
        (g ω - Measure.condExp μ W t g ω) -
          Measure.condExp μ W s (fun ω' ↦ g ω' - Measure.condExp μ W t g ω') ω := fun ω ↦ by
      rw [hce_sub t hg (Measure.condExp_obs (μ := μ) hW s hg) ω,
        hce_sub s hg (Measure.condExp_obs (μ := μ) hW t hg) ω, hni_comm s t hst hni ω]; ring
    have hidem_s : ∀ ω : S → G,
        (g ω - Measure.condExp μ W s g ω) -
          Measure.condExp μ W s (fun ω' ↦ g ω' - Measure.condExp μ W s g ω') ω =
        g ω - Measure.condExp μ W s g ω := fun ω ↦ by
      rw [hce_sub s hg (Measure.condExp_obs (μ := μ) hW s hg) ω]
      have hce_id : Measure.condExp μ W s (Measure.condExp μ W s g) ω =
          Measure.condExp μ W s g ω := by
        change (∫ x, Measure.cond μ W s ω x *
            Measure.condExp μ W s g (Function.update ω s x) ∂μ) = _
        simp_rw [Measure.condExp_update W s g ω]
        rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
      rw [hce_id, sub_self, sub_zero]
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_sub hPs (Measure.condExp_obs (μ := μ) hW t hPs))) fun _ ↦ sq_nonneg _
    rw [(ttcd_gibbs_fluct_sq_eq μ hW t hPs).2] at hnn
    simp_rw [hcomm] at hnn
    rw [(ttcd_gibbs_fluct_self_adj μ hW s hPs hPt).2.symm] at hnn
    simp_rw [hidem_s] at hnn
    exact hnn
  have hlemK := tapered_fibre_lemmaK_operatorSq μ hW B NI N_int w hn_pos hA₁ hA₂ hε_nn hσ_pos.le
    hw_nn hw_supp hw_sum1 hw_sum2 hw_diff hcov_le hni_symm hdeg_sub hdeg_card hg hni_ip
    Q_patch hQ_obs σ hσ_obs hσ_pos_nn hQ_proj_σ hQ_fibre
  dsimp only at hlemK
  have hS_obs : ∀ s : S, Measure.Obs (taperedRootGapAvg w A₁ σ s)
      (|A₁⁻¹| * ∑ i : ι, |w i s| * Kσ) := fun s ↦ by
    unfold taperedRootGapAvg
    exact obs_smul _ (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i s) (hσ_obs i))
  have hR_meas : ∀ s : S, MeasurableSet {ω : S → G | taperedRootGapAvg w A₁ σ s ω < σ_bar} :=
    fun s ↦ measurableSet_lt (hS_obs s).meas measurable_const
  have hbad_each : ∀ s : S,
      θ * Measure.gibbs μ W
        (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
          (g ω - Measure.condExp μ W s g ω) ^ 2 else 0) ≤
        heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω) +
          v * Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := fun s ↦
    (lyapunov_badSet_sq_le μ hW (hV s) (hR_meas s)
      (fun ω hω ↦ hdrift_R s ω hω) (hdrift_all s)
      (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg))).2 hv_nn
  have hbad_sum : θ * (∑ s : S, Measure.gibbs μ W
      (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
        (g ω - Measure.condExp μ W s g ω) ^ 2 else 0)) ≤
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) +
        (2 * (D_int : ℝ) + v) * heatBathDirichlet μ W g := by
    have h1 : θ * (∑ s : S, Measure.gibbs μ W
        (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
          (g ω - Measure.condExp μ W s g ω) ^ 2 else 0)) ≤
        (∑ s : S, heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω)) +
          v * heatBathDirichlet μ W g := by
      rw [Finset.mul_sum]
      calc (∑ s : S, θ * Measure.gibbs μ W
            (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
              (g ω - Measure.condExp μ W s g ω) ^ 2 else 0))
          ≤ ∑ s : S, (heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω) +
              v * Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2)) :=
            Finset.sum_le_sum fun s _ ↦ hbad_each s
        _ = (∑ s : S, heatBathDirichlet μ W (fun ω ↦ g ω - Measure.condExp μ W s g ω)) +
              v * heatBathDirichlet μ W g := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have h2 := ttcd_sum_fluct_dirichlet_le_operatorSq μ hW NI N_int hni_symm hdeg_sub hdeg_card
      hg hni_comm
    linarith
  set H2 := Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2)
  set D := heatBathDirichlet μ W g
  set Rsum := ∑ s : S, Measure.gibbs μ W
    (fun ω ↦ if taperedRootGapAvg w A₁ σ s ω < σ_bar then
      (g ω - Measure.condExp μ W s g ω) ^ 2 else 0)
  have hden_pos : 0 < 1 + 2 * c_tap * σ_bar ^ 2 / θ := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hm_bad := mul_le_mul_of_nonneg_left hbad_sum
    (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hc_pos.le) (sq_nonneg σ_bar)) hθ_pos.le)
  have hrew1 : (2 * c_tap * σ_bar ^ 2 / θ) * (θ * Rsum) = 2 * c_tap * σ_bar ^ 2 * Rsum := by
    field_simp [hθ_pos.ne']
  rw [hrew1] at hm_bad
  have hrew2 : (c_tap * σ_bar ^ 2 * (1 - (4 * (D_int : ℝ) + 2 * v) / θ) -
      ε_tap * (D_int : ℝ)) * D =
      (c_tap * σ_bar ^ 2 - ε_tap * (D_int : ℝ)) * D -
        (2 * c_tap * σ_bar ^ 2 / θ) * ((2 * (D_int : ℝ) + v) * D) := by
    field_simp [hθ_pos.ne']; ring
  have hrew3 : H2 * (1 + 2 * c_tap * σ_bar ^ 2 / θ) =
      H2 + (2 * c_tap * σ_bar ^ 2 / θ) * H2 := by ring
  rw [hrew2, hrew3]
  change (c_tap * σ_bar ^ 2 - ε_tap * (D_int : ℝ)) * D -
      2 * c_tap * σ_bar ^ 2 * Rsum ≤ H2 at hlemK
  linarith

/-! ### Outside-Dependent `condExpSub` Fibre Lift -/

/-- **TTCD2i (`outsideSigma_patch_proj_and_fibre_of_outside_poincare`):**
    Lifts outside-dependent frozen-boundary Poincaré bounds `(σ ω)² * gibbsVar ≤ heatBathDirichlet`
    on `B : Finset S` (where `σ (patchUpdate ω τ) = σ ω`) directly to the two `Q_patch` hypotheses
    `hQ_proj_σ` and `hQ_fibre` of `tapered_typical_outside_operatorSq_tb` via `KHIC1`'s
    `condExpSub`. -/
theorem outsideSigma_patch_proj_and_fibre_of_outside_poincare
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : Finset S)
    (σ : (S → G) → ℝ) {Kσ : ℝ} (hσ_obs : Measure.Obs σ Kσ)
    (hσ_out : ∀ (ω : S → G) (τ : B → G), σ (patchUpdate ω τ) = σ ω)
    (hpoinc_out : ∀ (ω : S → G) {h : (B → G) → ℝ} {Kh : ℝ}, Measure.Obs h Kh →
      (σ ω) ^ 2 * gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ)) h ≤
        heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ)) h)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    let Q : (S → G) → ℝ := fun ω ↦ g ω - condExpSub μ W B g ω
    Measure.Obs Q (Kg + Kg) ∧
    (∀ s ∈ B,
      Measure.gibbs μ W (fun ω ↦ (σ ω * Q ω) * (g ω - Measure.condExp μ W s g ω)) =
        Measure.gibbs μ W (fun ω ↦ σ ω * (g ω - Measure.condExp μ W s g ω) ^ 2)) ∧
    Measure.gibbs μ W (fun ω ↦ (σ ω * Q ω) ^ 2) ≤
      ∑ s ∈ B, Measure.gibbs μ W (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := by
  classical
  dsimp only
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  have hmp_joint : Measurable (fun p : (S → G) × (B → G) ↦ patchUpdate p.1 p.2) := by
    rw [measurable_pi_iff]; intro s; unfold patchUpdate
    by_cases hs : s ∈ B
    · simp only [hs, ↓reduceDIte]; exact (measurable_pi_apply (⟨s, hs⟩ : B)).comp measurable_snd
    · simp only [hs, ↓reduceDIte]; exact (measurable_pi_apply s).comp measurable_fst
  have hmp_ω : ∀ ω : S → G, Measurable (fun τ : B → G ↦ patchUpdate ω τ) :=
    fun ω ↦ hmp_joint.comp (measurable_const.prodMk measurable_id)
  have hWB : ∀ ω : S → G, Measure.Weight (fun τ : B → G ↦ W (patchUpdate ω τ)) m_w M_w :=
    fun ω ↦ ⟨hW.meas.comp (hmp_ω ω), hW.mpos, fun _ ↦ hW.lo _, fun _ ↦ hW.hi _⟩
  have hces_obs_fn : ∀ {u : (S → G) → ℝ} {Ku : ℝ}, Measure.Obs u Ku →
      Measure.Obs (condExpSub μ W B u) Ku := by
    intro u Ku hu
    have hjW := hW.meas.comp hmp_joint
    have hju := hu.meas.comp hmp_joint
    refine ⟨((hjW.mul hju).stronglyMeasurable.integral_prod_right').measurable.div
        (hjW.stronglyMeasurable.integral_prod_right').measurable, fun ω ↦ ?_⟩
    change |Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
        (fun τ : B → G ↦ u (patchUpdate ω τ))| ≤ Ku
    exact Measure.abs_gibbs_le (μ := μ) (hWB ω) ⟨hu.meas.comp (hmp_ω ω), fun _ ↦ hu.bd _⟩
      Ku (fun _ ↦ hu.bd _)
  have hces_tower : ∀ {u : (S → G) → ℝ} {Ku : ℝ} (hu : Measure.Obs u Ku),
      Measure.gibbs μ W (condExpSub μ W B u) = Measure.gibbs μ W u := by
    intro u Ku hu
    unfold Measure.gibbs; congr 1
    let Pr : S → Prop := fun s ↦ s ∈ B
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ G) Pr
    let μB : Measure (Subtype Pr → G) := Measure.conf μ
    let μBc : Measure (Subtype (fun s ↦ ¬ Pr s) → G) :=
      @Measure.pi (Subtype (fun s ↦ ¬ Pr s)) (fun _ ↦ G)
        (Subtype.fintype (fun s ↦ ¬ Pr s)) _ (fun _ ↦ μ)
    have : IsProbabilityMeasure μBc :=
      @Measure.pi.instIsProbabilityMeasure (Subtype (fun s ↦ ¬ Pr s)) (fun _ ↦ G)
        (Subtype.fintype (fun s ↦ ¬ Pr s)) _ (fun _ ↦ μ) _
    have hμB_eq : (@Measure.pi (Subtype Pr) (fun _ ↦ G)
        (Subtype.fintype Pr) _ (fun _ ↦ μ)) = μB := by
      unfold μB Measure.conf; congr 1; exact Subsingleton.elim _ _
    have hmp : MeasurePreserving me.symm (μB.prod μBc) (Measure.conf μ) := by
      rw [← hμB_eq]
      exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : S ↦ μ) Pr).symm
    let baseCfg : (Subtype (fun s ↦ ¬ Pr s) → G) → (S → G) :=
      fun η s ↦ if hs : s ∈ B then g₀ else η ⟨s, hs⟩
    have hsymm_eq : ∀ p : (B → G) × (Subtype (fun s ↦ ¬ Pr s) → G),
        me.symm p = patchUpdate (baseCfg p.2) p.1 := by
      rintro ⟨τ, η⟩; funext s
      by_cases hs : s ∈ B <;>
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          patchUpdate, baseCfg, Pr, hs]
    have hces_u := hces_obs_fn hu
    have hintL := Measure.integrable_W_mul (μ := μ) hW hces_u
    have hintR := Measure.integrable_W_mul (μ := μ) hW hu
    rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
      me.symm.measurableEmbedding.integral_map]
    have hintL_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ Pr s) → G) ↦
        W (me.symm p) * condExpSub μ W B u (me.symm p)) (μB.prod μBc) := by
      change Integrable ((fun ω ↦ W ω * condExpSub μ W B u ω) ∘ me.symm) (μB.prod μBc)
      rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
    have hintR_p : Integrable (fun p : (B → G) × (Subtype (fun s ↦ ¬ Pr s) → G) ↦
        W (me.symm p) * u (me.symm p)) (μB.prod μBc) := by
      change Integrable ((fun ω ↦ W ω * u ω) ∘ me.symm) (μB.prod μBc)
      rwa [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
    rw [MeasureTheory.integral_prod_symm _ hintL_p, MeasureTheory.integral_prod_symm _ hintR_p]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    have hces_const : ∀ τ : B → G,
        condExpSub μ W B u (me.symm (τ, η)) = condExpSub μ W B u (baseCfg η) := fun τ ↦ by
      rw [hsymm_eq (τ, η)]; unfold condExpSub
      have hidem : ∀ τ₁ τ₂ : B → G, patchUpdate (patchUpdate (baseCfg η) τ₁) τ₂ =
          patchUpdate (baseCfg η) τ₂ := fun τ₁ τ₂ ↦ by
        funext s; unfold patchUpdate; by_cases hs : s ∈ B <;> simp [hs]
      simp_rw [hidem τ]
    simp_rw [hces_const, hsymm_eq]
    rw [MeasureTheory.integral_mul_const]; unfold condExpSub
    exact mul_div_cancel₀ _ (Measure.integral_W_pos (μ := μ) (hWB (baseCfg η))).ne'
  set Q : (S → G) → ℝ := fun ω ↦ g ω - condExpSub μ W B g ω
  have hces_g := hces_obs_fn hg
  have hQ_obs : Measure.Obs Q (Kg + Kg) := obs_sub hg hces_g
  -- `σ` and `condExpSub` are both invariant under `Function.update ω s x` for `s ∈ B`:
  have hσ_upd : ∀ {s : S}, s ∈ B → ∀ (ω : S → G) (x : G),
      σ (Function.update ω s x) = σ ω := by
    intro s hs ω x
    let τ_x : B → G := fun b ↦ if b.1 = s then x else ω b.1
    have heq : Function.update ω s x = patchUpdate ω τ_x := by
      funext r; unfold patchUpdate τ_x
      by_cases hrs : r = s
      · subst hrs; simp [hs]
      · rw [Function.update_of_ne hrs]
        by_cases hr : r ∈ B <;> simp [hr, hrs]
    rw [heq, hσ_out ω τ_x]
  have hces_upd : ∀ {s : S}, s ∈ B → ∀ (ω : S → G) (x : G),
      condExpSub μ W B g (Function.update ω s x) = condExpSub μ W B g ω := by
    intro s hs ω x; unfold condExpSub
    have hp : ∀ τ : B → G, patchUpdate (Function.update ω s x) τ = patchUpdate ω τ := fun τ ↦ by
      funext r; unfold patchUpdate
      by_cases hr : r ∈ B
      · simp [hr]
      · simp only [hr, ↓reduceDIte]
        exact Function.update_of_ne (fun h : r = s ↦ hr (h.symm ▸ hs)) _ _
    simp_rw [hp]
  refine ⟨hQ_obs, fun s hs ↦ ?_, ?_⟩
  · -- `hQ_proj_σ`:
    let Ps_g : (S → G) → ℝ := fun ω ↦ g ω - Measure.condExp μ W s g ω
    have hPs_obs : Measure.Obs Ps_g (Kg + Kg) :=
      obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)
    have hce_Ps0 : ∀ ω : S → G, Measure.condExp μ W s Ps_g ω = 0 := fun ω ↦ by
      have h1 : Measure.condExp μ W s (Measure.condExp μ W s g) ω =
          Measure.condExp μ W s g ω := by
        change (∫ x, Measure.cond μ W s ω x *
            Measure.condExp μ W s g (Function.update ω s x) ∂μ) = _
        simp_rw [Measure.condExp_update W s g ω]
        rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
      unfold Measure.condExp Ps_g
      have hi1 := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
      have hcg := Measure.condExp_obs (μ := μ) hW s hg
      have hi2 := (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hcg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hcg.bd _)
      have hpt : (fun x ↦ Measure.cond μ W s ω x *
          (g (Function.update ω s x) - Measure.condExp μ W s g (Function.update ω s x))) =
          fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x) -
            Measure.cond μ W s ω x * Measure.condExp μ W s g (Function.update ω s x) := by
        funext _; ring
      have hdiff := MeasureTheory.integral_sub hi1 hi2
      dsimp [Function.comp] at hdiff
      rw [hpt, hdiff]
      exact sub_eq_zero.mpr h1.symm
    have horth_inv : ∀ {φ : (S → G) → ℝ} {Kφ : ℝ} (hφ : Measure.Obs φ Kφ)
        (hφ_inv : ∀ (ω : S → G) (x : G), φ (Function.update ω s x) = φ ω),
        Measure.gibbs μ W (fun ω ↦ φ ω * Ps_g ω) = 0 := by
      intro φ Kφ hφ hφ_inv
      have hpull : ∀ ω : S → G, Measure.condExp μ W s (fun ω' ↦ φ ω' * Ps_g ω') ω = 0 := fun ω ↦ by
        unfold Measure.condExp; simp_rw [hφ_inv ω]
        have hpt : (fun x ↦ Measure.cond μ W s ω x * (φ ω * Ps_g (Function.update ω s x))) =
            fun x ↦ φ ω * (Measure.cond μ W s ω x * Ps_g (Function.update ω s x)) := by
          funext _; ring
        rw [hpt, MeasureTheory.integral_const_mul]
        change φ ω * Measure.condExp μ W s Ps_g ω = 0
        rw [hce_Ps0 ω, mul_zero]
      rw [← Measure.gibbs_condExp (μ := μ) hW s (obs_mul hφ hPs_obs)]
      rw [show Measure.condExp μ W s (fun ω' ↦ φ ω' * Ps_g ω') = fun _ ↦ 0 from funext hpull]
      simp only [Measure.gibbs, mul_zero, MeasureTheory.integral_zero, zero_div]
    have h1 := horth_inv (obs_mul hσ_obs hces_g) fun ω x ↦ by
      simp only [hσ_upd hs ω x, hces_upd hs ω x]
    have hcg := Measure.condExp_obs (μ := μ) hW s hg
    have h2 := horth_inv (obs_mul hσ_obs hcg) fun ω x ↦ by
      simp only [hσ_upd hs ω x, Measure.condExp_update W s g ω x]
    have hexpL : (fun ω ↦ (σ ω * Q ω) * Ps_g ω) =
        fun ω ↦ (σ ω * g ω * Ps_g ω) - ((σ ω * condExpSub μ W B g ω) * Ps_g ω) := by
      funext ω; dsimp [Q]; ring
    have hexpR : (fun ω ↦ σ ω * (Ps_g ω) ^ 2) =
        fun ω ↦ (σ ω * g ω * Ps_g ω) - ((σ ω * Measure.condExp μ W s g ω) * Ps_g ω) := by
      funext ω; dsimp [Ps_g]; ring
    change Measure.gibbs μ W (fun ω ↦ (σ ω * Q ω) * Ps_g ω) =
      Measure.gibbs μ W (fun ω ↦ σ ω * (Ps_g ω) ^ 2)
    rw [hexpL, hexpR,
      Measure.gibbs_sub (μ := μ) hW (obs_mul (obs_mul hσ_obs hg) hPs_obs)
        (obs_mul (obs_mul hσ_obs hces_g) hPs_obs),
      Measure.gibbs_sub (μ := μ) hW (obs_mul (obs_mul hσ_obs hg) hPs_obs)
        (obs_mul (obs_mul hσ_obs hcg) hPs_obs),
      h1, h2]
  · -- `hQ_fibre`:
    have hp_upd_mem : ∀ (ω : S → G) (τ : B → G) (b : B) (x : G),
        Function.update (patchUpdate ω τ) b.1 x = patchUpdate ω (Function.update τ b x) := by
      intro ω τ b x; funext r
      by_cases hrs : r = b.1
      · subst hrs; simp [patchUpdate, b.2]
      · unfold patchUpdate; rw [Function.update_of_ne hrs]
        by_cases hr : r ∈ B
        · simp only [hr, ↓reduceDIte]
          exact (Function.update_of_ne (fun h : (⟨r, hr⟩ : B) = b ↦ hrs (congrArg Subtype.val h))
            x τ).symm
        · simp [hr]
    have hcond_s : ∀ (ω : S → G) (b : B) (τ : B → G),
        Measure.condExp μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b
          (fun τ' : B → G ↦ g (patchUpdate ω τ')) τ =
        Measure.condExp μ W b.1 g (patchUpdate ω τ) := by
      intro ω b τ
      have hz : Measure.zsite μ (fun τ' : B → G ↦ W (patchUpdate ω τ')) b τ =
          Measure.zsite μ W b.1 (patchUpdate ω τ) := by
        unfold Measure.zsite
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [hp_upd_mem ω τ b x])
      unfold Measure.condExp Measure.cond
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hz, hp_upd_mem ω τ b x])
    have hpt_ineq : ∀ ω : S → G,
        condExpSub μ W B (fun ω' ↦ (σ ω' * Q ω') ^ 2) ω ≤
          condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (g ω' - Measure.condExp μ W s g ω') ^ 2) ω := by
      intro ω
      have hp := hpoinc_out ω (h := fun τ : B → G ↦ g (patchUpdate ω τ))
        ⟨hg.meas.comp (hmp_ω ω), fun _ ↦ hg.bd _⟩
      have hidem : ∀ τ₁ τ₂ : B → G, patchUpdate (patchUpdate ω τ₁) τ₂ = patchUpdate ω τ₂ :=
        fun τ₁ τ₂ ↦ by funext s; unfold patchUpdate; by_cases hs : s ∈ B <;> simp [hs]
      have hvar_eq : (σ ω) ^ 2 * gibbsVar μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ : B → G ↦ g (patchUpdate ω τ)) =
          condExpSub μ W B (fun ω' ↦ (σ ω' * Q ω') ^ 2) ω := by
        dsimp only [Q]
        unfold gibbsVar Measure.gibbs condExpSub
        rw [← mul_div_assoc, ← MeasureTheory.integral_const_mul]
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        simp_rw [hidem τ, hσ_out ω τ]
        ring
      have hdir_eq : heatBathDirichlet μ (fun τ : B → G ↦ W (patchUpdate ω τ))
          (fun τ : B → G ↦ g (patchUpdate ω τ)) =
          condExpSub μ W B (fun ω' ↦ ∑ s ∈ B, (g ω' - Measure.condExp μ W s g ω') ^ 2) ω := by
        unfold heatBathDirichlet
        have hterm : ∀ b : B,
            Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
              (fun τ ↦ (g (patchUpdate ω τ) -
                Measure.condExp μ (fun τ' ↦ W (patchUpdate ω τ')) b
                  (fun τ' ↦ g (patchUpdate ω τ')) τ) ^ 2) =
            condExpSub μ W B (fun ω' ↦ (g ω' - Measure.condExp μ W b.1 g ω') ^ 2) ω := by
          intro b; unfold Measure.gibbs condExpSub; congr 1
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ by
            dsimp only; rw [hcond_s ω b τ])
        simp_rw [hterm]
        rw [Finset.sum_coe_sort B (fun s ↦
          condExpSub μ W B (fun ω' ↦ (g ω' - Measure.condExp μ W s g ω') ^ 2) ω)]
        change (∑ s ∈ B, Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
            (fun τ ↦ (g (patchUpdate ω τ) - Measure.condExp μ W s g (patchUpdate ω τ)) ^ 2)) =
          Measure.gibbs μ (fun τ : B → G ↦ W (patchUpdate ω τ))
            (fun τ ↦ ∑ s ∈ B, (g (patchUpdate ω τ) -
              Measure.condExp μ W s g (patchUpdate ω τ)) ^ 2)
        exact (gibbs_finset_sum B (hWB ω) fun s _ ↦
          ⟨(obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg))).meas.comp (hmp_ω ω),
            fun _ ↦ (obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg))).bd _⟩).symm
      rwa [hvar_eq, hdir_eq] at hp
    have hQσ_sq := obs_sq (obs_mul hσ_obs hQ_obs)
    have hsum_sq := obs_finset_sum B fun s _ ↦
      obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg))
    rw [← hces_tower hQσ_sq,
      ← gibbs_finset_sum B hW (fun s _ ↦
        obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg))),
      ← hces_tower hsum_sq]
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sub (hces_obs_fn hsum_sq) (hces_obs_fn hQσ_sq))
      fun ω ↦ sub_nonneg.mpr (hpt_ineq ω)
    rw [Measure.gibbs_sub (μ := μ) hW (hces_obs_fn hsum_sq) (hces_obs_fn hQσ_sq)] at hnn
    linarith

/-! ### `Bool` Uniform Measure, `ℤ₂` 3-Ring Ceiling, & `2^26`-State Exercised Sticky-Trap Witness -/

/-- Uniform `(1/2, 1/2)` probability measure on `Bool` (`ℤ₂`). -/
def boolUnifMeas : Measure Bool :=
  ((2 : ENNReal)⁻¹) • (Measure.dirac true + Measure.dirac false)

instance instIsProbabilityMeasureBoolUnif : IsProbabilityMeasure boolUnifMeas where
  measure_univ := by
    simp only [boolUnifMeas, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    have h11 : (1 : ENNReal) + 1 = 2 := one_add_one_eq_two
    rw [h11]
    exact ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)

private lemma integral_boolUnifMeas (f : Bool → ℝ) :
    ∫ b, f b ∂boolUnifMeas = (f true + f false) / 2 := by
  have hmeas : Measurable f := measurable_of_finite f
  have hint_t : Integrable f (Measure.dirac true) := integrable_dirac (f := f) (by simp)
  have hint_f : Integrable f (Measure.dirac false) := integrable_dirac (f := f) (by simp)
  simp only [boolUnifMeas]
  rw [integral_smul_measure, integral_add_measure hint_t hint_f,
    integral_dirac' f true hmeas.stronglyMeasurable,
    integral_dirac' f false hmeas.stronglyMeasurable, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

/-- Number of `true` spins in `ω : Fin 3 → Bool`. -/
def z2TrueCount3 (ω : Fin 3 → Bool) : ℕ :=
  (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0)

/-- Ferromagnetic 3-site `ℤ₂` ring Boltzmann weight. -/
def z2Ring3Weight (β : ℝ) (ω : Fin 3 → Bool) : ℝ :=
  if z2TrueCount3 ω = 3 ∨ z2TrueCount3 ω = 0 then Real.exp (3 * β) else Real.exp (-β)

/-- Exact quasistationary odd mode on `Fin 3 → Bool`. -/
def z2HarmonicOdd3 (β : ℝ) (ω : Fin 3 → Bool) : ℝ :=
  let α := Real.exp (3 * β) / (3 * Real.exp (3 * β) + 2 * Real.exp (-β))
  if z2TrueCount3 ω = 3 then 1
  else if z2TrueCount3 ω = 2 then α
  else if z2TrueCount3 ω = 1 then -α
  else -1

/-- **TTCD2j (`z2Ring3_exact_operatorSq_ratio_and_tb_ceiling` — `Reading Log §56.9(7)(a)`):**
    Exact 3-spin `ℤ₂` ferromagnetic ring eigenfunction identity `‖H g‖_W² =
    (6 / (3 e^{4β} + 2)) * D(g) < 2 e^{-4β} * D(g)` and Theorem TB ceiling. -/
theorem z2Ring3_exact_operatorSq_ratio_and_tb_ceiling
    {β : ℝ} (hβ : 0 ≤ β) :
    let W := z2Ring3Weight β
    let g := z2HarmonicOdd3 β
    let lam_β : ℝ := 6 / (3 * Real.exp (4 * β) + 2)
    Measure.Weight W (Real.exp (-β)) (Real.exp (3 * β)) ∧
    0 < heatBathDirichlet boolUnifMeas W g ∧
    Measure.gibbs boolUnifMeas W
      (fun ω ↦ (∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω)) ^ 2) =
      lam_β * heatBathDirichlet boolUnifMeas W g ∧
    lam_β < 2 * Real.exp (-4 * β) ∧
    (∀ γ_TB : ℝ,
      (∀ {h : (Fin 3 → Bool) → ℝ} {Kh : ℝ}, Measure.Obs h Kh →
        γ_TB * heatBathDirichlet boolUnifMeas W h ≤
          Measure.gibbs boolUnifMeas W
            (fun ω ↦ (∑ s : Fin 3, (h ω - Measure.condExp boolUnifMeas W s h ω)) ^ 2)) →
      γ_TB ≤ lam_β ∧ γ_TB < 2 * Real.exp (-4 * β)) := by
  dsimp only
  set W := z2Ring3Weight β
  set g := z2HarmonicOdd3 β
  set e3 : ℝ := Real.exp (3 * β)
  set em : ℝ := Real.exp (-β)
  set α : ℝ := e3 / (3 * e3 + 2 * em)
  set lam_β : ℝ := 6 / (3 * Real.exp (4 * β) + 2)
  have he3_pos : 0 < e3 := Real.exp_pos _
  have hem_pos : 0 < em := Real.exp_pos _
  have hden_pos : 0 < 3 * e3 + 2 * em := by positivity
  have hsum1 : e3 + em ≠ 0 := (add_pos he3_pos hem_pos).ne'
  have hsum2 : em + e3 ≠ 0 := (add_pos hem_pos he3_pos).ne'
  have hsum3 : em + em ≠ 0 := (add_pos hem_pos hem_pos).ne'
  have h3e4_pos : 0 < 3 * Real.exp (4 * β) + 2 := by positivity
  have hle_em_e3 : em ≤ e3 := Real.exp_le_exp.mpr (by linarith)
  have hW_wt : Measure.Weight W em e3 := by
    refine ⟨measurable_of_finite W, hem_pos, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · dsimp [W, z2Ring3Weight]; split_ifs <;> [exact hle_em_e3; exact le_rfl]
    · dsimp [W, z2Ring3Weight]; split_ifs <;> [exact le_rfl; exact hle_em_e3]
  have hg_obs : Measure.Obs g 1 := by
    refine ⟨measurable_of_finite g, fun ω ↦ ?_⟩
    have hα_pos : 0 < α := div_pos he3_pos hden_pos
    have hα_le1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    dsimp [g, z2HarmonicOdd3]
    change |if z2TrueCount3 ω = 3 then 1 else if z2TrueCount3 ω = 2 then α
      else if z2TrueCount3 ω = 1 then -α else -1| ≤ 1
    split_ifs <;> simp [abs_of_pos hα_pos, hα_le1]
  have he4_id : e3 / em = Real.exp (4 * β) := by
    dsimp [e3, em]; rw [← Real.exp_sub]; congr 1; ring
  have hlam_eq : 6 * em / (3 * e3 + 2 * em) = lam_β := by
    dsimp [lam_β]; rw [← he4_id]; field_simp [hem_pos.ne', hden_pos.ne']
  have hce_bool : ∀ (s : Fin 3) (ω : Fin 3 → Bool),
      Measure.condExp boolUnifMeas W s g ω =
        (W (Function.update ω s true) * g (Function.update ω s true) +
          W (Function.update ω s false) * g (Function.update ω s false)) /
          (W (Function.update ω s true) + W (Function.update ω s false)) := by
    intro s ω; unfold Measure.condExp Measure.cond Measure.zsite
    rw [integral_boolUnifMeas, integral_boolUnifMeas]
    have hW_pos := add_pos (hW_wt.pos (Function.update ω s true))
      (hW_wt.pos (Function.update ω s false))
    field_simp [hW_pos.ne']
  let mk3 : Bool → Bool → Bool → Fin 3 → Bool :=
    fun a b c i ↦ if i = 0 then a else if i = 1 then b else c
  have hmk_eta : ∀ ω : Fin 3 → Bool, ω = mk3 (ω 0) (ω 1) (ω 2) := by
    intro ω; funext i; fin_cases i <;> rfl
  have hupd0 : ∀ a b c v : Bool, Function.update (mk3 a b c) 0 v = mk3 v b c := by
    intro a b c v; funext i; fin_cases i <;> rfl
  have hupd1 : ∀ a b c v : Bool, Function.update (mk3 a b c) 1 v = mk3 a v c := by
    intro a b c v; funext i; fin_cases i <;> rfl
  have hupd2 : ∀ a b c v : Bool, Function.update (mk3 a b c) 2 v = mk3 a b v := by
    intro a b c v; funext i; fin_cases i <;> rfl
  have h8_triple : ∀ b0 b1 b2 : Bool,
      let ω := mk3 b0 b1 b2
      (∑ s : Fin 3, (g ω -
        (W (Function.update ω s true) * g (Function.update ω s true) +
          W (Function.update ω s false) * g (Function.update ω s false)) /
          (W (Function.update ω s true) + W (Function.update ω s false)))) ^ 2 =
      lam_β * (g ω * ∑ s : Fin 3, (g ω -
        (W (Function.update ω s true) * g (Function.update ω s true) +
          W (Function.update ω s false) * g (Function.update ω s false)) /
          (W (Function.update ω s true) + W (Function.update ω s false)))) ∧
      (∑ s : Fin 3, (g ω -
        (W (Function.update ω s true) * g (Function.update ω s true) +
          W (Function.update ω s false) * g (Function.update ω s false)) /
          (W (Function.update ω s true) + W (Function.update ω s false))) ^ 2) =
      if z2TrueCount3 ω = 3 ∨ z2TrueCount3 ω = 0 then
        12 * em ^ 2 / (3 * e3 + 2 * em) ^ 2
      else
        6 * e3 ^ 2 / (3 * e3 + 2 * em) ^ 2 := by
    intro b0 b1 b2
    have hb3 : Real.exp (β * 3) = e3 := by dsimp [e3]; ring_nf
    dsimp only; simp_rw [Fin.sum_univ_three]; simp only [hupd0, hupd1, hupd2]
    cases b0 <;> cases b1 <;> cases b2
    all_goals
      dsimp [W, g, z2Ring3Weight, z2HarmonicOdd3, z2TrueCount3, mk3]
      norm_num
      rw [← hlam_eq]
      change _ = _ ∧ _ = _
      refine ⟨?_, ?_⟩
      · field_simp [hsum1, hsum2, hsum3, hden_pos.ne']; try simp only [hb3]
        dsimp [e3, em]; ring
      · field_simp [hsum1, hsum2, hsum3, hden_pos.ne']; try simp only [hb3]
        dsimp [e3, em]; ring
  have hpt_ident : ∀ ω : Fin 3 → Bool,
      (∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω)) ^ 2 =
        lam_β * (g ω * ∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω)) := fun ω ↦ by
    simp_rw [hce_bool]; rw [hmk_eta ω]; exact (h8_triple (ω 0) (ω 1) (ω 2)).1
  have hpt_pos : ∀ ω : Fin 3 → Bool,
      6 * em ^ 2 / (3 * e3 + 2 * em) ^ 2 ≤
        ∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω) ^ 2 := fun ω ↦ by
    simp_rw [hce_bool]
    have heq := (h8_triple (ω 0) (ω 1) (ω 2)).2
    rw [← hmk_eta ω] at heq; rw [heq]
    split_ifs
    · exact div_le_div_of_nonneg_right (by linarith [sq_nonneg em]) (sq_nonneg _)
    · have hsq_le : em ^ 2 ≤ e3 ^ 2 := pow_le_pow_left₀ hem_pos.le hle_em_e3 2
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hD_pos : 0 < heatBathDirichlet boolUnifMeas W g := by
    have hc_pos : 0 < 6 * em ^ 2 / (3 * e3 + 2 * em) ^ 2 := by positivity
    have hobs_s : ∀ s : Fin 3, Measure.Obs
        (fun ω ↦ (g ω - Measure.condExp boolUnifMeas W s g ω) ^ 2) ((1 + 1) * (1 + 1)) :=
      fun s ↦ obs_sq (obs_sub hg_obs (Measure.condExp_obs (μ := boolUnifMeas) hW_wt s hg_obs))
    have hsum_obs := obs_finset_sum Finset.univ fun s _ ↦ hobs_s s
    have hlo := Measure.le_gibbs_of_le (μ := boolUnifMeas) hW_wt hsum_obs _ hpt_pos
    rw [gibbs_finset_sum Finset.univ hW_wt (fun s _ ↦ hobs_s s)] at hlo
    exact lt_of_lt_of_le hc_pos hlo
  have hratio_eq : Measure.gibbs boolUnifMeas W
      (fun ω ↦ (∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω)) ^ 2) =
      lam_β * heatBathDirichlet boolUnifMeas W g := by
    have hpt_fn : (fun ω ↦ (∑ s : Fin 3, (g ω - Measure.condExp boolUnifMeas W s g ω)) ^ 2) =
        fun ω ↦ lam_β * ∑ s : Fin 3, g ω * (g ω - Measure.condExp boolUnifMeas W s g ω) := by
      funext ω; rw [hpt_ident ω, Finset.mul_sum]
    have hobs_mul : ∀ s : Fin 3, Measure.Obs
        (fun ω ↦ g ω * (g ω - Measure.condExp boolUnifMeas W s g ω)) (1 * (1 + 1)) :=
      fun s ↦ obs_mul hg_obs
        (obs_sub hg_obs (Measure.condExp_obs (μ := boolUnifMeas) hW_wt s hg_obs))
    rw [hpt_fn, gibbs_smul lam_β W _,
      gibbs_finset_sum Finset.univ hW_wt (fun s _ ↦ hobs_mul s)]
    congr 1; unfold heatBathDirichlet
    exact Finset.sum_congr rfl fun s _ ↦ (ttcd_gibbs_fluct_sq_eq boolUnifMeas hW_wt s hg_obs).2.symm
  have hlam_lt : lam_β < 2 * Real.exp (-4 * β) := by
    dsimp [lam_β]; rw [div_lt_iff₀ h3e4_pos]
    have hprod : Real.exp (-4 * β) * Real.exp (4 * β) = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_pos : 0 < Real.exp (-4 * β) := Real.exp_pos _
    nlinarith
  refine ⟨hW_wt, hD_pos, hratio_eq, hlam_lt, fun γ_TB hTB ↦ ?_⟩
  have h1 := hTB hg_obs; rw [hratio_eq] at h1
  have hle : γ_TB ≤ lam_β := le_of_mul_le_mul_right h1 hD_pos
  exact ⟨hle, hle.trans_lt hlam_lt⟩

/-! ### `Reading Log §§57.8, 58.8` Exercised `2^26`-State Interacting Sticky-Dimer Witness -/

private def stickyDimer2 (a b : Bool) : ℝ :=
  if a then
    if b then 1 else 1 / 200
  else
    if b then 1 / 200 else 1 / 80000

private def stickyDimerWeight13 (ω : Fin 13 × Bool → Bool) : ℝ :=
  ∏ j : Fin 13, stickyDimer2 (ω (j, false)) (ω (j, true))

private lemma stickyDimer2_four_point_poincare
    {B : Finset (Fin 13 × Bool)} {j : Fin 13}
    (hB : B = {(j, false), (j, true)})
    (ω : Fin 13 × Bool → Bool)
    {h : (B → Bool) → ℝ} {Kh : ℝ} (_hh : Measure.Obs h Kh) :
    (1 / 4 : ℝ) * gibbsVar boolUnifMeas
      (fun τ : B → Bool ↦ stickyDimerWeight13 (patchUpdate ω τ)) h ≤
      heatBathDirichlet boolUnifMeas
        (fun τ : B → Bool ↦ stickyDimerWeight13 (patchUpdate ω τ)) h := by
  classical
  have hmem_f : (j, false) ∈ B := by rw [hB]; simp
  have hmem_t : (j, true) ∈ B := by rw [hB]; simp
  let mkB : Bool → Bool → (B → Bool) := fun a b u ↦ if u.1.2 then b else a
  let eB : (Bool × Bool) ≃ (B → Bool) :=
    { toFun := fun p ↦ mkB p.1 p.2
      invFun := fun τ ↦ (τ ⟨(j, false), hmem_f⟩, τ ⟨(j, true), hmem_t⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun τ ↦ by
        funext ⟨u, hu⟩
        have huj : u = (j, false) ∨ u = (j, true) := by simpa [hB] using hu
        rcases huj with rfl | rfl <;> simp [mkB] }
  -- Factor `stickyDimerWeight13 (patchUpdate ω τ) = C_out * stickyDimer2 ...`:
  set C_out : ℝ := ∏ j' ∈ Finset.univ.erase j, stickyDimer2 (ω (j', false)) (ω (j', true))
  have hCout_pos : 0 < C_out := Finset.prod_pos fun j' _ ↦ by
    dsimp [stickyDimer2]; cases ω (j', false) <;> cases ω (j', true) <;> norm_num
  have hW_fac : ∀ τ : B → Bool,
      stickyDimerWeight13 (patchUpdate ω τ) =
        C_out * stickyDimer2 (τ ⟨(j, false), hmem_f⟩) (τ ⟨(j, true), hmem_t⟩) := by
    intro τ; unfold stickyDimerWeight13
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j' hj' ↦ ?_
      have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
      have hnf : (j', false) ∉ B := by rw [hB]; simp [hne]
      have hnt : (j', true) ∉ B := by rw [hB]; simp [hne]
      simp [patchUpdate, hnf, hnt]
    · simp [patchUpdate, hmem_f, hmem_t]
  -- Evaluate `Measure.conf boolUnifMeas` integral over `B → Bool` as 1/4 sum over `Bool × Bool`:
  let bf : B := ⟨(j, false), hmem_f⟩
  let bt : B := ⟨(j, true), hmem_t⟩
  have hbf_ne_bt : bf ≠ bt := fun heq ↦ by
    have := congrArg (fun q : B ↦ q.1.2) heq; simp [bf, bt] at this
  have hB_univ : (Finset.univ : Finset B) = {bf, bt} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simpa [hB, bf, bt] using hv
  have hconf_int : ∀ φ : (B → Bool) → ℝ,
      (∫ τ : B → Bool, φ τ ∂(Measure.conf boolUnifMeas)) =
        (φ (mkB true true) + φ (mkB true false) +
          φ (mkB false true) + φ (mkB false false)) / 4 := by
    intro φ
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    have hpt_wt : ∀ τ : B → Bool,
        Measure.real (Measure.conf boolUnifMeas) {τ} = (1 / 4 : ℝ) := by
      intro τ
      rw [Measure.real_def]
      unfold Measure.conf
      have hsub : (@Measure.pi B (fun _ ↦ Bool) _ _ (fun _ ↦ boolUnifMeas)) =
          Measure.pi (fun _ : B ↦ boolUnifMeas) := rfl
      have hsing : ({τ} : Set (B → Bool)) = Set.univ.pi fun u : B ↦ {τ u} := by
        ext σ_b; simp [funext_iff]
      rw [hsub, hsing, Measure.pi_pi, hB_univ, Finset.prod_pair hbf_ne_bt]
      have hb : ∀ b : Bool, boolUnifMeas {b} = (2 : ENNReal)⁻¹ := fun b ↦ by
        cases b <;> simp [boolUnifMeas]
      rw [hb (τ bf), hb (τ bt), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hsum_rew : (∑ τ : B → Bool, Measure.real (Measure.conf boolUnifMeas) {τ} • φ τ) =
        (1 / 4 : ℝ) * ∑ τ : B → Bool, φ τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [hpt_wt τ, smul_eq_mul]
    rw [hsum_rew, ← Equiv.sum_comp eB, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    dsimp [eB]
    ring
  set x := h (mkB true true)
  set y := h (mkB true false)
  set z := h (mkB false true)
  set u := h (mkB false false)
  set WB : (B → Bool) → ℝ := fun τ ↦ stickyDimerWeight13 (patchUpdate ω τ)
  have hWB_mk : WB (mkB true true) = C_out * 1 ∧
      WB (mkB true false) = C_out * (1 / 200) ∧
      WB (mkB false true) = C_out * (1 / 200) ∧
      WB (mkB false false) = C_out * (1 / 80000) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [WB, hW_fac, mkB, stickyDimer2]
  have hZ_eq : (∫ τ : B → Bool, WB τ ∂(Measure.conf boolUnifMeas)) =
      C_out * (80801 / 320000) := by
    rw [hconf_int, hWB_mk.1, hWB_mk.2.1, hWB_mk.2.2.1, hWB_mk.2.2.2]; ring
  have hZ_ne : C_out * (80801 / 320000 : ℝ) ≠ 0 := by positivity
  -- Compute `gibbsVar` explicitly in `x, y, z, u`:
  have hvar_val : gibbsVar boolUnifMeas WB h =
      ((1 / 200) * (x - y) ^ 2 + (1 / 200) * (x - z) ^ 2 + (1 / 80000) * (x - u) ^ 2 +
        (1 / 40000) * (y - z) ^ 2 + (1 / 16000000) * (y - u) ^ 2 +
        (1 / 16000000) * (z - u) ^ 2) / (80801 / 80000) ^ 2 := by
    unfold gibbsVar Measure.gibbs
    rw [hZ_eq, hconf_int, hconf_int]
    simp only [hWB_mk.1, hWB_mk.2.1, hWB_mk.2.2.1, hWB_mk.2.2.2]
    field_simp [hCout_pos.ne']
    ring
  -- Compute `heatBathDirichlet` over the two coordinates `bf` and `bt`:
  have hupd_bf : ∀ a b v : Bool, Function.update (mkB a b) bf v = mkB v b := by
    intro a b v; funext ⟨w, hw⟩
    have hwj : w = (j, false) ∨ w = (j, true) := by simpa [hB] using hw
    rcases hwj with rfl | rfl
    · simp [bf, mkB]
    · have hne : (⟨(j, true), hw⟩ : B) ≠ bf := fun h ↦ by
        have := congrArg (fun q : B ↦ q.1.2) h; simp [bf] at this
      rw [Function.update_of_ne hne]; simp [mkB]
  have hupd_bt : ∀ a b v : Bool, Function.update (mkB a b) bt v = mkB a v := by
    intro a b v; funext ⟨w, hw⟩
    have hwj : w = (j, false) ∨ w = (j, true) := by simpa [hB] using hw
    rcases hwj with rfl | rfl
    · have hne : (⟨(j, false), hw⟩ : B) ≠ bt := fun h ↦ by
        have := congrArg (fun q : B ↦ q.1.2) h; simp [bt] at this
      rw [Function.update_of_ne hne]; simp [mkB]
    · simp [bt, mkB]
  have hce_B : ∀ (b_coord : B) (τ : B → Bool),
      Measure.condExp boolUnifMeas WB b_coord h τ =
        (WB (Function.update τ b_coord true) * h (Function.update τ b_coord true) +
          WB (Function.update τ b_coord false) * h (Function.update τ b_coord false)) /
          (WB (Function.update τ b_coord true) + WB (Function.update τ b_coord false)) := by
    intro b_coord τ; unfold Measure.condExp Measure.cond Measure.zsite
    rw [integral_boolUnifMeas, integral_boolUnifMeas]
    have hp1 : 0 < WB (Function.update τ b_coord true) := by
      dsimp only [WB]; rw [hW_fac]; refine mul_pos hCout_pos ?_
      dsimp [stickyDimer2]; cases (Function.update τ b_coord true ⟨(j, false), hmem_f⟩) <;>
        cases (Function.update τ b_coord true ⟨(j, true), hmem_t⟩) <;> norm_num
    have hp2 : 0 < WB (Function.update τ b_coord false) := by
      dsimp only [WB]; rw [hW_fac]; refine mul_pos hCout_pos ?_
      dsimp [stickyDimer2]; cases (Function.update τ b_coord false ⟨(j, false), hmem_f⟩) <;>
        cases (Function.update τ b_coord false ⟨(j, true), hmem_t⟩) <;> norm_num
    field_simp [(add_pos hp1 hp2).ne']
  have hdir_val : heatBathDirichlet boolUnifMeas WB h =
      ((1 / 201) * (x - z) ^ 2 + (1 / 201) * (x - y) ^ 2 +
        (1 / 80200) * (y - u) ^ 2 + (1 / 80200) * (z - u) ^ 2) / (80801 / 80000) := by
    unfold heatBathDirichlet
    rw [hB_univ, Finset.sum_pair hbf_ne_bt]
    unfold Measure.gibbs
    rw [hZ_eq, hconf_int, hconf_int]
    simp only [hce_B, hupd_bf, hupd_bt, hWB_mk.1, hWB_mk.2.1, hWB_mk.2.2.1, hWB_mk.2.2.2]
    field_simp [hCout_pos.ne']
    ring
  rw [hvar_val, hdir_val]
  -- Pure sum-of-squares in `d1 = x - y`, `d2 = x - z`, `d3 = y - u`, `d4 = z - u`:
  set d1 : ℝ := x - y
  set d2 : ℝ := x - z
  set d3 : ℝ := y - u
  set d4 : ℝ := z - u
  have hyz : y - z = d2 - d1 := by dsimp [d1, d2]; ring
  have hxu : x - u = d1 + d3 := by dsimp [d1, d3]; ring
  rw [hyz, hxu]
  have hsos1 : -2 * (d1 * d2) ≤ d1 ^ 2 + d2 ^ 2 := by nlinarith [sq_nonneg (d1 + d2)]
  have hsos2 : 2 * (d1 * d3) ≤ d1 ^ 2 + d3 ^ 2 := by nlinarith [sq_nonneg (d1 - d3)]
  have h1 := sq_nonneg d1
  have h2 := sq_nonneg d2
  have h3 := sq_nonneg d3
  have h4 := sq_nonneg d4
  ring_nf
  linarith

/-- **TTCD2k (`exercised_stickyTrap_tb_pos_while_worstOutside_zero` — `Reading Log §§57.8, 58.8`):**
    Exercises `tapered_typical_outside_operatorSq_tb`,
    `outsideSigma_patch_proj_and_fibre_of_outside_poincare`,
    + `knabe_heatBath_poincare_of_operatorSq` end-to-end on the `2^26 = 67,108,864`-state genuinely
    interacting (`D_int = 1`, `¬ NonInteractingPair`) sticky-dimer system on `Fin 13 × Bool`:
    1. Worst-outside root gap vanishes (`σ 0 (fun _ ↦ false) = 0`, so worst-outside Knabe gives
       `0`), and the bad set `{ω | taperedRootGapAvg ... < 1 / 2}` is both **non-empty** (`fun _ ↦
       false` belongs to it) and **proper** (`fun _ ↦ true` lies outside it);
    2. `12` parallel spin exits outrun `4 * D_int + 2 * v` (`θ = 1174 / 201 > 856 / 201`),
       certifying the **strictly positive** global heat-bath Poincaré constant `159 / 2549 > 0`! -/
theorem exercised_stickyTrap_tb_pos_while_worstOutside_zero :
    ∃ (W : (Fin 13 × Bool → Bool) → ℝ)
      (_B : Fin 13 → Finset (Fin 13 × Bool))
      (w : Fin 13 → (Fin 13 × Bool) → ℝ)
      (σ : Fin 13 → (Fin 13 × Bool → Bool) → ℝ),
      Fintype.card (Fin 13 × Bool → Bool) = 67108864 ∧
      (∃ mW MW : ℝ, Measure.Weight W mW MW) ∧
      ¬ NonInteractingPair W (0, false) (0, true) ∧
      σ 0 (fun _ ↦ false) = 0 ∧
      taperedRootGapAvg w 1 σ (0, false) (fun _ ↦ false) < 1 / 2 ∧
      ¬ (taperedRootGapAvg w 1 σ (0, false) (fun _ ↦ true) < 1 / 2) ∧
      ∀ {f : (Fin 13 × Bool → Bool) → ℝ} {Kf : ℝ}, Measure.Obs f Kf →
        (159 / 2549 : ℝ) * gibbsVar boolUnifMeas W f ≤
          heatBathDirichlet boolUnifMeas W f := by
  classical
  let W := stickyDimerWeight13
  let B : Fin 13 → Finset (Fin 13 × Bool) := fun j ↦ {(j, false), (j, true)}
  let w : Fin 13 → (Fin 13 × Bool) → ℝ := fun j s ↦ if s.1 = j then 1 else 0
  let σ : Fin 13 → (Fin 13 × Bool → Bool) → ℝ := fun j ω ↦
    if 12 ≤ (Finset.univ.filter fun s : Fin 13 × Bool ↦ s.1 ≠ j ∧ ω s = false).card then 0
    else 1 / 2
  have hcard : Fintype.card (Fin 13 × Bool → Bool) = 67108864 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hW_wt : Measure.Weight W ((1 / 80000 : ℝ) ^ 13) 1 := by
    have hbd : ∀ (ω : Fin 13 × Bool → Bool) (S : Finset (Fin 13)),
        (1 / 80000 : ℝ) ^ S.card ≤ ∏ j ∈ S, stickyDimer2 (ω (j, false)) (ω (j, true)) ∧
          (∏ j ∈ S, stickyDimer2 (ω (j, false)) (ω (j, true))) ≤ 1 := by
      intro ω S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        have hpt : (1 / 80000 : ℝ) ≤ stickyDimer2 (ω (a, false)) (ω (a, true)) ∧
            stickyDimer2 (ω (a, false)) (ω (a, true)) ≤ 1 := by
          dsimp [stickyDimer2]
          cases ω (a, false) <;> cases ω (a, true) <;> constructor <;> norm_num
        refine ⟨mul_le_mul hpt.1 ih.1 (by positivity) (by linarith), ?_⟩
        have hnn : 0 ≤ ∏ j ∈ s, stickyDimer2 (ω (j, false)) (ω (j, true)) :=
          le_trans (by positivity) ih.1
        calc stickyDimer2 (ω (a, false)) (ω (a, true)) *
              ∏ j ∈ s, stickyDimer2 (ω (j, false)) (ω (j, true))
            ≤ 1 * 1 := mul_le_mul hpt.2 ih.2 hnn zero_le_one
          _ = 1 := one_mul 1
    refine ⟨measurable_of_finite W, by positivity, fun ω ↦ ?_, fun ω ↦ (hbd ω Finset.univ).2⟩
    unfold W stickyDimerWeight13
    have h1 := (hbd ω Finset.univ).1
    simpa only [Finset.card_univ, Fintype.card_fin] using h1
  have hnot_ni : ¬ NonInteractingPair W (0, false) (0, true) := by
    intro hni
    have h := hni.2 (fun _ ↦ false) true true
    let zf : Fin 13 × Bool → Bool := fun _ ↦ false
    have hupd_tt : W (Function.update (Function.update zf (0, false) true)
        (0, true) true) = (1 / 80000 : ℝ) ^ 12 := by
      unfold W stickyDimerWeight13
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 13))]
      have h0a : Function.update (Function.update zf (0, false) true) (0, true) true (0, false) =
          true := by
        rw [Function.update_of_ne (by decide), Function.update_self]
      have h0b : Function.update (Function.update zf (0, false) true) (0, true) true (0, true) =
          true := Function.update_self _ _ _
      have hrest : (∏ x ∈ Finset.univ.erase (0 : Fin 13), stickyDimer2
          (Function.update (Function.update zf (0, false) true) (0, true) true (x, false))
          (Function.update (Function.update zf (0, false) true) (0, true) true (x, true))) =
          (1 / 80000 : ℝ) ^ 12 := by
        have hp : ∀ x ∈ Finset.univ.erase (0 : Fin 13),
            stickyDimer2
              (Function.update (Function.update zf (0, false) true) (0, true) true (x, false))
              (Function.update (Function.update zf (0, false) true) (0, true) true (x, true)) =
              1 / 80000 := by
          intro x hx
          have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
          have hf1 : Function.update (Function.update zf (0, false) true) (0, true) true
              (x, false) = false := by
            rw [Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc)),
              Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc))]
          have hf2 : Function.update (Function.update zf (0, false) true) (0, true) true
              (x, true) = false := by
            rw [Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc)),
              Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc))]
          rw [hf1, hf2]; rfl
        rw [Finset.prod_congr rfl hp, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [h0a, h0b, hrest]; dsimp [stickyDimer2]; ring
    have hff : W zf = (1 / 80000 : ℝ) ^ 13 := by
      unfold W stickyDimerWeight13; simp [zf, stickyDimer2]
    have htf : W (Function.update zf (0, false) true) =
        (1 / 200 : ℝ) * (1 / 80000 : ℝ) ^ 12 := by
      unfold W stickyDimerWeight13
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 13))]
      have h1 : Function.update zf (0, false) true (0, false) = true := Function.update_self _ _ _
      have h2 : Function.update zf (0, false) true (0, true) = false :=
        Function.update_of_ne (by decide) true zf
      have hp : ∀ x ∈ Finset.univ.erase (0 : Fin 13),
          stickyDimer2 (Function.update zf (0, false) true (x, false))
            (Function.update zf (0, false) true (x, true)) = 1 / 80000 := by
        intro x hx; have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
        rw [Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc)),
          Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc))]
        rfl
      rw [h1, h2, Finset.prod_congr rfl hp, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    have hft : W (Function.update zf (0, true) true) =
        (1 / 200 : ℝ) * (1 / 80000 : ℝ) ^ 12 := by
      unfold W stickyDimerWeight13
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 13))]
      have h1 : Function.update zf (0, true) true (0, false) = false :=
        Function.update_of_ne (by decide) true zf
      have h2 : Function.update zf (0, true) true (0, true) = true := Function.update_self _ _ _
      have hp : ∀ x ∈ Finset.univ.erase (0 : Fin 13),
          stickyDimer2 (Function.update zf (0, true) true (x, false))
            (Function.update zf (0, true) true (x, true)) = 1 / 80000 := by
        intro x hx; have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
        rw [Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc)),
          Function.update_of_ne (fun hc ↦ hne (congrArg Prod.fst hc))]
        rfl
      rw [h1, h2, Finset.prod_congr rfl hp, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    change W (Function.update (Function.update zf (0, false) true) (0, true) true) * W zf =
      W (Function.update zf (0, false) true) * W (Function.update zf (0, true) true) at h
    rw [hupd_tt, hff, htf, hft] at h
    norm_num at h
  have hσ_bad : σ 0 (fun _ ↦ false) = 0 := by
    dsimp [σ]
    have hc : (Finset.univ.filter fun s : Fin 13 × Bool ↦ s.1 ≠ 0).card = 24 := by decide
    simp [hc]
  have havg_eq : ∀ (s : Fin 13 × Bool) (ω : Fin 13 × Bool → Bool),
      taperedRootGapAvg w 1 σ s ω = σ s.1 ω := by
    intro s ω; unfold taperedRootGapAvg; simp [w]
  have hbad_mem : taperedRootGapAvg w 1 σ (0, false) (fun _ ↦ false) < 1 / 2 := by
    rw [havg_eq, hσ_bad]; norm_num
  have hgood_out : ¬ (taperedRootGapAvg w 1 σ (0, false) (fun _ ↦ true) < 1 / 2) := by
    rw [havg_eq]; dsimp [σ]; simp
  -- Non-interacting pair when `s.1 ≠ t.1`:
  let N_int : (Fin 13 × Bool) → Finset (Fin 13 × Bool) := fun s ↦ {(s.1, !s.2)}
  have hni_of_ne : ∀ s t : Fin 13 × Bool, s.1 ≠ t.1 → NonInteractingPair W s t := by
    intro s t hne1
    have hst : s ≠ t := fun h ↦ hne1 (congrArg Prod.fst h)
    refine ⟨hst, fun ω x y ↦ ?_⟩
    unfold W stickyDimerWeight13
    have h1 := (Finset.mul_prod_erase Finset.univ
      (fun j ↦ stickyDimer2 (Function.update (Function.update ω s x) t y (j, false))
        (Function.update (Function.update ω s x) t y (j, true))) (Finset.mem_univ s.1)).symm
    have ht_er : t.1 ∈ Finset.univ.erase s.1 := Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩
    rw [h1, ← Finset.mul_prod_erase (Finset.univ.erase s.1) _ ht_er,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ stickyDimer2 (ω (j, false)) (ω (j, true)))
        (Finset.mem_univ s.1),
      ← Finset.mul_prod_erase (Finset.univ.erase s.1)
        (fun j ↦ stickyDimer2 (ω (j, false)) (ω (j, true))) ht_er,
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ stickyDimer2 (Function.update ω s x (j, false))
          (Function.update ω s x (j, true))) (Finset.mem_univ s.1),
      ← Finset.mul_prod_erase (Finset.univ.erase s.1)
        (fun j ↦ stickyDimer2 (Function.update ω s x (j, false))
          (Function.update ω s x (j, true))) ht_er,
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ stickyDimer2 (Function.update ω t y (j, false))
          (Function.update ω t y (j, true))) (Finset.mem_univ s.1),
      ← Finset.mul_prod_erase (Finset.univ.erase s.1)
        (fun j ↦ stickyDimer2 (Function.update ω t y (j, false))
          (Function.update ω t y (j, true))) ht_er]
    have hs_y : ∀ b : Bool, Function.update (Function.update ω s x) t y (s.1, b) =
        Function.update ω s x (s.1, b) := fun b ↦
      Function.update_of_ne (fun h : (s.1, b) = t ↦ hne1 (by simpa using congrArg Prod.fst h)) y
        (Function.update ω s x)
    have ht_x : ∀ b : Bool, Function.update (Function.update ω s x) t y (t.1, b) =
        Function.update ω t y (t.1, b) := by
      intro b
      by_cases hb : (t.1, b) = t
      · rw [hb]; simp
      · rw [Function.update_of_ne hb, Function.update_of_ne hb,
          Function.update_of_ne
            (fun h : (t.1, b) = s ↦ hne1.symm (by simpa using congrArg Prod.fst h))]
    have hs_t0 : ∀ b : Bool, Function.update ω t y (s.1, b) = ω (s.1, b) := fun b ↦
      Function.update_of_ne (fun h : (s.1, b) = t ↦ hne1 (by simpa using congrArg Prod.fst h)) y ω
    have ht_s0 : ∀ b : Bool, Function.update ω s x (t.1, b) = ω (t.1, b) := fun b ↦
      Function.update_of_ne
        (fun h : (t.1, b) = s ↦ hne1.symm (by simpa using congrArg Prod.fst h)) x ω
    have hrest_eq : ∀ (u : Fin 13 × Bool) (v_u : Bool) {j : Fin 13}
        (_hj : j ∈ (Finset.univ.erase s.1).erase t.1),
        (u.1 = s.1 ∨ u.1 = t.1) →
        ∀ b : Bool, Function.update ω u v_u (j, b) = ω (j, b) := by
      intro u v_u j hj hu b
      have hjs : j ≠ s.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hjt : j ≠ t.1 := Finset.ne_of_mem_erase hj
      rcases hu with hs1 | ht1
      · exact Function.update_of_ne (fun h ↦ hjs (hs1 ▸ congrArg Prod.fst h)) _ _
      · exact Function.update_of_ne (fun h ↦ hjt (ht1 ▸ congrArg Prod.fst h)) _ _
    have hp1 : (∏ j ∈ (Finset.univ.erase s.1).erase t.1,
        stickyDimer2 (Function.update (Function.update ω s x) t y (j, false))
          (Function.update (Function.update ω s x) t y (j, true))) =
        ∏ j ∈ (Finset.univ.erase s.1).erase t.1,
          stickyDimer2 (ω (j, false)) (ω (j, true)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjs : j ≠ s.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hjt : j ≠ t.1 := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne (fun h ↦ hjt (congrArg Prod.fst h)),
        Function.update_of_ne (fun h ↦ hjs (congrArg Prod.fst h)),
        Function.update_of_ne (fun h ↦ hjt (congrArg Prod.fst h)),
        Function.update_of_ne (fun h ↦ hjs (congrArg Prod.fst h))]
    have hp2 : (∏ j ∈ (Finset.univ.erase s.1).erase t.1,
        stickyDimer2 (Function.update ω s x (j, false))
          (Function.update ω s x (j, true))) =
        ∏ j ∈ (Finset.univ.erase s.1).erase t.1,
          stickyDimer2 (ω (j, false)) (ω (j, true)) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [hrest_eq s x hj (Or.inl rfl) false, hrest_eq s x hj (Or.inl rfl) true]
    have hp3 : (∏ j ∈ (Finset.univ.erase s.1).erase t.1,
        stickyDimer2 (Function.update ω t y (j, false))
          (Function.update ω t y (j, true))) =
        ∏ j ∈ (Finset.univ.erase s.1).erase t.1,
          stickyDimer2 (ω (j, false)) (ω (j, true)) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [hrest_eq t y hj (Or.inr rfl) false, hrest_eq t y hj (Or.inr rfl) true]
    rw [hs_y false, hs_y true, ht_x false, ht_x true, hs_t0 false, hs_t0 true,
      ht_s0 false, ht_s0 true, hp1, hp2, hp3]; ring
  -- Lyapunov weight `V ω := 2 ^ (k_def ω - 11 : ℕ)`:
  let k_def : (Fin 13 × Bool → Bool) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun s : Fin 13 × Bool ↦ ω s = false).card
  let V : (Fin 13 × Bool → Bool) → ℝ := fun ω ↦ (2 : ℝ) ^ (k_def ω - 11 : ℕ)
  have hV_wt : Measure.Weight V 1 ((2 : ℝ) ^ 26) := by
    refine ⟨measurable_of_finite V, zero_lt_one, fun ω ↦ one_le_pow₀ (by norm_num), fun ω ↦ ?_⟩
    dsimp [V]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have hk26 : k_def ω ≤ 26 := by
      calc k_def ω ≤ (Finset.univ : Finset (Fin 13 × Bool)).card := Finset.card_filter_le _ _
        _ = 26 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  -- Single-spin drift of `V`:
  have hV_link : ∀ (ω : Fin 13 × Bool → Bool) (s : Fin 13 × Bool),
      (if ω s = false ∧ 12 ≤ k_def ω then (100 / 201 : ℝ) * V ω
       else -(1 / 201 : ℝ) * V ω) ≤
        V ω - Measure.condExp boolUnifMeas W s V ω := by
    intro ω s
    unfold Measure.condExp Measure.cond Measure.zsite
    rw [integral_boolUnifMeas, integral_boolUnifMeas]
    set wt := W (Function.update ω s true)
    set wf := W (Function.update ω s false)
    have hwt_pos : 0 < wt := hW_wt.pos _
    have hwf_pos : 0 < wf := hW_wt.pos _
    -- Ratio `wt ≥ 200 * wf`:
    have hwt_ge : 200 * wf ≤ wt := by
      dsimp [wt, wf, W, stickyDimerWeight13]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s.1),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ stickyDimer2 (Function.update ω s true (j, false))
            (Function.update ω s true (j, true))) (Finset.mem_univ s.1)]
      have hrest : (∏ j ∈ Finset.univ.erase s.1,
          stickyDimer2 (Function.update ω s false (j, false))
            (Function.update ω s false (j, true))) =
          ∏ j ∈ Finset.univ.erase s.1,
            stickyDimer2 (Function.update ω s true (j, false))
              (Function.update ω s true (j, true)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ s.1 := Finset.ne_of_mem_erase hj
        rw [Function.update_of_ne (fun h ↦ hne (congrArg Prod.fst h)),
          Function.update_of_ne (fun h ↦ hne (congrArg Prod.fst h)),
          Function.update_of_ne (fun h ↦ hne (congrArg Prod.fst h)),
          Function.update_of_ne (fun h ↦ hne (congrArg Prod.fst h))]
      have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase s.1,
          stickyDimer2 (Function.update ω s true (j, false))
            (Function.update ω s true (j, true)) :=
        Finset.prod_nonneg fun j _ ↦ by
          dsimp [stickyDimer2]
          cases (Function.update ω s true (j, false)) <;>
            cases (Function.update ω s true (j, true)) <;> norm_num
      rw [hrest, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hrest_nn
      rcases s with ⟨j, b⟩
      cases b
      · simp only [Function.update_self]
        have h1 : Function.update ω (j, false) false (j, true) = ω (j, true) :=
          Function.update_of_ne (fun h ↦ by cases h) false ω
        have h2 : Function.update ω (j, false) true (j, true) = ω (j, true) :=
          Function.update_of_ne (fun h ↦ by cases h) true ω
        rw [h1, h2]; dsimp [stickyDimer2]; cases ω (j, true) <;> norm_num
      · simp only [Function.update_self]
        have h1 : Function.update ω (j, true) false (j, false) = ω (j, false) :=
          Function.update_of_ne (fun h ↦ by cases h) false ω
        have h2 : Function.update ω (j, true) true (j, false) = ω (j, false) :=
          Function.update_of_ne (fun h ↦ by cases h) true ω
        rw [h1, h2]; dsimp [stickyDimer2]; cases ω (j, false) <;> norm_num
    -- Compare `k_def` on `update ω s true` vs `update ω s false`:
    have hk_split : ∀ v : Bool,
        k_def (Function.update ω s v) =
          (Finset.univ.filter fun t : Fin 13 × Bool ↦ t ≠ s ∧ ω t = false).card +
            if v = false then 1 else 0 := by
      intro v; dsimp [k_def]
      have h1 : (Finset.univ.filter fun t : Fin 13 × Bool ↦ Function.update ω s v t = false) =
          (Finset.univ.filter fun t : Fin 13 × Bool ↦ t ≠ s ∧ ω t = false) ∪
            if v = false then {s} else ∅ := by
        ext t
        by_cases hts : t = s
        · subst hts; cases v <;> simp
        · cases v <;> simp [hts]
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin 13 × Bool ↦ t ≠ s ∧ ω t = false)
          (if v = false then {s} else ∅) := by
        cases v <;> simp
      rw [h1, Finset.card_union_of_disjoint hdisj]
      cases v <;> simp
    have hω_eta : ∀ v : Bool, ω s = v → Function.update ω s v = ω := fun v hv ↦ by
      funext t; by_cases hts : t = s <;> [ (subst hts; simp [hv]); simp [hts] ]
    have hwt_wf_pos : 0 < wt + wf := add_pos hwt_pos hwf_pos
    cases hωs : ω s
    · -- `ω s = false`: `update ω s false = ω`, `V(update ω s false) = V ω`
      have hVf : V (Function.update ω s false) = V ω := congrArg V (hω_eta false hωs)
      have hk_ω : k_def ω =
          (Finset.univ.filter fun t : Fin 13 × Bool ↦ t ≠ s ∧ ω t = false).card + 1 := by
        have := hk_split false; rwa [hω_eta false hωs] at this
      have hk_t : k_def (Function.update ω s true) + 1 = k_def ω := by
        rw [hk_split true, hk_ω]; simp
      by_cases hk12 : 12 ≤ k_def ω
      · simp only [hk12, and_self, ↓reduceIte]
        have hVt : V (Function.update ω s true) = (1 / 2 : ℝ) * V ω := by
          dsimp [V]
          have hsub : k_def ω - 11 = (k_def (Function.update ω s true) - 11) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hVf, hVt]
        have hVp : 0 < V ω := hV_wt.pos ω
        have hsimp : (wt / ((wt + wf) / 2) * (1 / 2 * V ω) +
            wf / ((wt + wf) / 2) * V ω) / 2 =
            (wt * (1 / 2 * V ω) + wf * V ω) / (wt + wf) := by
          field_simp [hwt_wf_pos.ne']
        rw [le_sub_comm, hsimp, div_le_iff₀ hwt_wf_pos]
        nlinarith only [hwt_ge, hwt_pos, hwf_pos, hVp]
      · simp only [hk12, and_false, ↓reduceIte]
        have hVt_le : V (Function.update ω s true) ≤ V ω := by
          dsimp [V]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [hVf]
        have hVp : 0 < V ω := hV_wt.pos ω
        have hsimp : (wt / ((wt + wf) / 2) * V (Function.update ω s true) +
            wf / ((wt + wf) / 2) * V ω) / 2 =
            (wt * V (Function.update ω s true) + wf * V ω) / (wt + wf) := by
          field_simp [hwt_wf_pos.ne']
        rw [le_sub_comm, hsimp, div_le_iff₀ hwt_wf_pos]
        nlinarith only [hwt_ge, hwt_pos, hwf_pos, hVp, hVt_le]
    · -- `ω s = true`: `update ω s true = ω`, `V(update ω s false) ≤ 2 * V ω`
      simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      have hVt : V (Function.update ω s true) = V ω := congrArg V (hω_eta true hωs)
      have hk_ω : k_def ω =
          (Finset.univ.filter fun t : Fin 13 × Bool ↦ t ≠ s ∧ ω t = false).card := by
        have := hk_split true; simpa [hω_eta true hωs] using this
      have hk_f : k_def (Function.update ω s false) = k_def ω + 1 := by
        rw [hk_split false, hk_ω]; simp
      have hVf_le : V (Function.update ω s false) ≤ 2 * V ω := by
        dsimp [V]
        have hsub : k_def (Function.update ω s false) - 11 ≤ (k_def ω - 11) + 1 := by omega
        calc (2 : ℝ) ^ (k_def (Function.update ω s false) - 11)
            ≤ (2 : ℝ) ^ ((k_def ω - 11) + 1) := pow_le_pow_right₀ (by norm_num) hsub
          _ = 2 * (2 : ℝ) ^ (k_def ω - 11) := by rw [pow_succ]; ring
      rw [hVt]
      have hVp : 0 < V ω := hV_wt.pos ω
      have hsimp : (wt / ((wt + wf) / 2) * V ω +
          wf / ((wt + wf) / 2) * V (Function.update ω s false)) / 2 =
          (wt * V ω + wf * V (Function.update ω s false)) / (wt + wf) := by
        field_simp [hwt_wf_pos.ne']
      rw [le_sub_comm, hsimp, div_le_iff₀ hwt_wf_pos]
      nlinarith only [hwt_ge, hwt_pos, hwf_pos, hVp, hVf_le]
  have hdrift_all : ∀ (s₀ : Fin 13 × Bool) (ω : Fin 13 × Bool → Bool),
      -(26 / 201 : ℝ) * V ω ≤
        ∑ t : Fin 13 × Bool, (V ω - Measure.condExp boolUnifMeas W t V ω) := by
    intro _ ω
    have h1 : ∀ t : Fin 13 × Bool,
        -(1 / 201 : ℝ) * V ω ≤ V ω - Measure.condExp boolUnifMeas W t V ω := fun t ↦ by
      have hl := hV_link ω t
      have hVp : 0 < V ω := hV_wt.pos ω
      split_ifs at hl <;> linarith
    calc -(26 / 201 : ℝ) * V ω
        = ∑ _t : Fin 13 × Bool, (-(1 / 201 : ℝ) * V ω) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]; ring
      _ ≤ ∑ t : Fin 13 × Bool, (V ω - Measure.condExp boolUnifMeas W t V ω) :=
          Finset.sum_le_sum fun t _ ↦ h1 t
  have hdrift_R : ∀ (s₀ : Fin 13 × Bool) (ω : Fin 13 × Bool → Bool),
      taperedRootGapAvg w 1 σ s₀ ω < 1 / 2 →
      (1186 / 201 : ℝ) * V ω ≤
        ∑ t : Fin 13 × Bool, (V ω - Measure.condExp boolUnifMeas W t V ω) := by
    intro s₀ ω hlt
    rw [havg_eq] at hlt
    have hk12_out : 12 ≤ (Finset.univ.filter fun s : Fin 13 × Bool ↦
        s.1 ≠ s₀.1 ∧ ω s = false).card := by
      dsimp [σ] at hlt; by_contra hc; simp [hc] at hlt
    have hk12 : 12 ≤ k_def ω := by
      refine hk12_out.trans (Finset.card_le_card fun t ht ↦ ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩
    let S_f := Finset.univ.filter fun t : Fin 13 × Bool ↦ ω t = false
    let S_t := Finset.univ.filter fun t : Fin 13 × Bool ↦ ¬ (ω t = false)
    have hunion : (Finset.univ : Finset (Fin 13 × Bool)) = S_f ∪ S_t := by
      ext t; by_cases h : ω t = false <;> simp [S_f, S_t, h]
    have hdisj : Disjoint S_f S_t := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard_sum : S_f.card + S_t.card = 26 := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [← hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool] at h
      omega
    have hSf_ge : 12 ≤ S_f.card := hk12
    have hSt_le : S_t.card ≤ 14 := by omega
    rw [hunion, Finset.sum_union hdisj]
    have hf_sum : (S_f.card : ℝ) * ((100 / 201 : ℝ) * V ω) ≤
        ∑ t ∈ S_f, (V ω - Measure.condExp boolUnifMeas W t V ω) := by
      calc (S_f.card : ℝ) * ((100 / 201 : ℝ) * V ω)
          = ∑ _t ∈ S_f, (100 / 201 : ℝ) * V ω := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ S_f, (V ω - Measure.condExp boolUnifMeas W t V ω) :=
            Finset.sum_le_sum fun t ht ↦ by
              have hl := hV_link ω t
              simp only [(Finset.mem_filter.mp ht).2, hk12, and_self, ↓reduceIte] at hl; exact hl
    have ht_sum : (S_t.card : ℝ) * (-(1 / 201 : ℝ) * V ω) ≤
        ∑ t ∈ S_t, (V ω - Measure.condExp boolUnifMeas W t V ω) := by
      calc (S_t.card : ℝ) * (-(1 / 201 : ℝ) * V ω)
          = ∑ _t ∈ S_t, -(1 / 201 : ℝ) * V ω := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ S_t, (V ω - Measure.condExp boolUnifMeas W t V ω) :=
            Finset.sum_le_sum fun t ht ↦ by
              have hl := hV_link ω t
              have hnf : ¬ (ω t = false ∧ 12 ≤ k_def ω) :=
                fun h ↦ (Finset.mem_filter.mp ht).2 h.1
              simp only [hnf, ↓reduceIte] at hl; exact hl
    have hSf_r : (12 : ℝ) ≤ (S_f.card : ℝ) := by exact_mod_cast hSf_ge
    have hSt_r : (S_t.card : ℝ) ≤ 14 := by exact_mod_cast hSt_le
    have hVp : 0 < V ω := hV_wt.pos ω
    have hlb1 : (12 : ℝ) * ((100 / 201 : ℝ) * V ω) ≤ (S_f.card : ℝ) * ((100 / 201 : ℝ) * V ω) :=
      mul_le_mul_of_nonneg_right hSf_r (by positivity)
    have hlb2 : (14 : ℝ) * (-(1 / 201 : ℝ) * V ω) ≤ (S_t.card : ℝ) * (-(1 / 201 : ℝ) * V ω) :=
      mul_le_mul_of_nonpos_right hSt_r (by linarith)
    linarith only [hf_sum, ht_sum, hlb1, hlb2]
  refine ⟨W, B, w, σ, hcard, ⟨_, _, hW_wt⟩, hnot_ni, hσ_bad, hbad_mem, hgood_out, ?_⟩
  -- Apply `tapered_typical_outside_operatorSq_tb` + `knabe_heatBath_poincare_of_operatorSq`:
  have hop_all : ∀ {g : (Fin 13 × Bool → Bool) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      (159 / 2549 : ℝ) * heatBathDirichlet boolUnifMeas W g ≤
        Measure.gibbs boolUnifMeas W
          (fun ω ↦ (∑ s : Fin 13 × Bool, gibbsFluctProj boolUnifMeas W s g ω) ^ 2) := by
    intro g Kg hg
    let Q_patch : Fin 13 → (Fin 13 × Bool → Bool) → ℝ :=
      fun j ω ↦ g ω - condExpSub boolUnifMeas W (B j) g ω
    have hσ_out : ∀ (j : Fin 13) (ω : Fin 13 × Bool → Bool) (τ : B j → Bool),
        σ j (patchUpdate ω τ) = σ j ω := by
      intro j ω τ
      have hfilt : (Finset.univ.filter fun s : Fin 13 × Bool ↦
            s.1 ≠ j ∧ patchUpdate ω τ s = false) =
          (Finset.univ.filter fun s : Fin 13 × Bool ↦ s.1 ≠ j ∧ ω s = false) := by
        ext s
        by_cases hsj : s.1 = j
        · simp [hsj]
        · have hnotB : s ∉ B j := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> exact hsj rfl
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [patchUpdate, hnotB, ↓reduceDIte]
      dsimp [σ]; rw [hfilt]
    have hσ_poinc : ∀ (j : Fin 13) (ω : Fin 13 × Bool → Bool)
        {h : (B j → Bool) → ℝ} {Kh : ℝ}, Measure.Obs h Kh →
        (σ j ω) ^ 2 * gibbsVar boolUnifMeas (fun τ : B j → Bool ↦ W (patchUpdate ω τ)) h ≤
          heatBathDirichlet boolUnifMeas (fun τ : B j → Bool ↦ W (patchUpdate ω τ)) h := by
      intro j ω h Kh hh
      have hp4 := stickyDimer2_four_point_poincare (B := B j) (j := j) rfl ω hh
      dsimp [σ]
      split_ifs
      · have hdir_nn : 0 ≤ heatBathDirichlet boolUnifMeas
            (fun τ : B j → Bool ↦ W (patchUpdate ω τ)) h := by
          unfold heatBathDirichlet
          refine Finset.sum_nonneg fun b_c _ ↦ ?_
          have hWB : Measure.Weight (fun τ : B j → Bool ↦ W (patchUpdate ω τ))
              ((1 / 80000 : ℝ) ^ 13) 1 :=
            ⟨measurable_of_finite _, by positivity, fun _ ↦ hW_wt.lo _, fun _ ↦ hW_wt.hi _⟩
          exact gibbs_nonneg (μ := boolUnifMeas) hWB
            (obs_sq (obs_sub hh (Measure.condExp_obs (μ := boolUnifMeas) hWB b_c hh)))
            fun _ ↦ sq_nonneg _
        norm_num; exact hdir_nn
      · norm_num; exact hp4
    have hσ_obs : ∀ j : Fin 13, Measure.Obs (σ j) 1 := fun j ↦ by
      refine ⟨measurable_of_finite _, fun ω ↦ ?_⟩
      dsimp [σ]; split_ifs <;> norm_num
    have hlift := fun j : Fin 13 ↦
      outsideSigma_patch_proj_and_fibre_of_outside_poincare boolUnifMeas hW_wt (B j)
        (σ j) (hσ_obs j) (hσ_out j) (fun ω {_ _} hh ↦ hσ_poinc j ω hh) hg
    have htb := tapered_typical_outside_operatorSq_tb boolUnifMeas hW_wt B
      (NonInteractingPair W) N_int w (n_cov := 1) (D_int := 1)
      (A₁ := 1) (A₂ := 1) (ε_tap := 0) (σ_bar := 1 / 2)
      (θ := 1174 / 201) (v := 26 / 201)
      (by decide) zero_lt_one zero_lt_one le_rfl (by norm_num) (by norm_num) (by norm_num)
      (fun j s ↦ by dsimp [w]; split_ifs <;> norm_num)
      (fun j s hs ↦ by
        have hne : s.1 ≠ j := fun heq ↦
          hs (by rcases s with ⟨a, b⟩; subst heq; cases b <;> simp [B])
        simp [w, hne])
      (fun s ↦ by simp [w])
      (fun s ↦ by dsimp [w]; simp [ite_pow])
      (fun s t hst hni ↦ by
        have heq1 : s.1 = t.1 := by by_contra hne; exact hni (hni_of_ne s t hne)
        have h0 : ∀ j : Fin 13, w j s - w j t = 0 := fun j ↦ by simp [w, heq1]
        simp [h0])
      (fun s ↦ by
        have hsub : (Finset.univ.filter fun j : Fin 13 ↦ s ∈ B j) ⊆ {s.1} := fun j hj ↦ by
          have hm := (Finset.mem_filter.mp hj).2
          rcases s with ⟨a, b⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub).trans (by simp))
      (fun s t h ↦ ⟨h.1.symm, fun ω y x ↦ by
        rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm (W (Function.update ω s x))]⟩)
      (fun s t hst hni ↦ by
        have heq1 : s.1 = t.1 := by by_contra hne; exact hni (hni_of_ne s t hne)
        rcases s with ⟨js, bs⟩; rcases t with ⟨jt, bt⟩
        dsimp at heq1; subst heq1
        have hne_b : bt ≠ bs := fun hb ↦ hst (Prod.ext rfl hb.symm)
        cases bs <;> cases bt <;> simp at hne_b ⊢ <;> simp [N_int])
      (fun s ↦ by simp [N_int])
      (fun _ ↦ V) (fun _ ↦ hV_wt) σ hσ_obs
      (fun j ω ↦ by dsimp [σ]; split_ifs <;> norm_num)
      (fun s ω hlt ↦ by
        have hd := hdrift_R s ω hlt
        have hVp : 0 < V ω := hV_wt.pos ω
        linarith)
      hdrift_all hg
      (fun s t _ hni ω ↦
        (gibbsFluctProj_comm_and_inner_nonneg boolUnifMeas hW_wt
          ⟨hni.1.symm, fun ω' y x ↦ by
            rw [Function.update_comm hni.1.symm y x ω', hni.2 ω' x y,
              mul_comm (W (Function.update ω' s x))]⟩ hg).1 ω)
      Q_patch (fun j ↦ (hlift j).1) (fun j s hs ↦ (hlift j).2.1 s hs) (fun j ↦ (hlift j).2.2)
    dsimp only at htb
    have hD_nn : 0 ≤ heatBathDirichlet boolUnifMeas W g := by
      unfold heatBathDirichlet
      exact Finset.sum_nonneg fun s _ ↦ gibbs_nonneg (μ := boolUnifMeas) hW_wt
        (obs_sq (obs_sub hg (Measure.condExp_obs (μ := boolUnifMeas) hW_wt s hg)))
        fun _ ↦ sq_nonneg _
    have hcoef_eq : (159 / 2549 : ℝ) ≤
        ((1 ^ 2 / ((1 : ℕ) * (1 : ℝ)) * (1 / 2) ^ 2 *
            (1 - (4 * ((1 : ℕ) : ℝ) + 2 * (26 / 201)) / (1174 / 201)) -
          0 * ((1 : ℕ) : ℝ)) /
          (1 + 2 * (1 ^ 2 / ((1 : ℕ) * (1 : ℝ))) * (1 / 2) ^ 2 / (1174 / 201))) := by
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef_eq hD_nn).trans htb
  exact fun {_ _} hf ↦ knabe_heatBath_poincare_of_operatorSq boolUnifMeas hW_wt
    (by norm_num : (0 : ℝ) < 159 / 2549) hop_all hf

/-! ### Fenced Rough-Set `dressedCutMidBoltzmann4D` Crossover Window Weld -/

/-- **TTCD2l (`window_dressedCutMid_poincare_of_fenced_roughSet_tb`):**
    Welds `outsideSigma_patch_proj_and_fibre_of_outside_poincare` +
    `tapered_typical_outside_operatorSq_tb` + `knabe_heatBath_poincare_of_operatorSq` directly onto
    `dressedCutMidBoltzmann4D` across `[β_floor, β_target]` (`2 ≤ r₀`, `r₀ < m_patch`, `m_patch <
    N ρ`, arbitrary `τ, u ∈ ℝ`), with `R_b` fenced above smooth/uniform-flux bands (`F4`/`F7`) so
    `σ x₀ ω` absorbs smooth outsides on `cubeLinkPatch4D m_patch x₀` while `V` supplies rough-set
    escape `θ > 4 * D_int + 2 * v`. -/
theorem window_dressedCutMid_poincare_of_fenced_roughSet_tb
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m_patch : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch)
    (hmN : ∀ ρ : Fin 4, m_patch < N ρ)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_floor β_target β : ℝ} (_hβ_mem : β ∈ Set.Icc β_floor β_target)
    (c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {σ_bar θ v : ℝ} (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (σ : Site4D N → (Link4D N → G) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ x₀ : Site4D N, Measure.Obs (σ x₀) Kσ)
    (hσ_nn : ∀ (x₀ : Site4D N) (ω : Link4D N → G), 0 ≤ σ x₀ ω)
    (hσ_out : ∀ (x₀ : Site4D N) (ω : Link4D N → G) (τ_p : cubeLinkPatch4D m_patch x₀ → G),
      σ x₀ (patchUpdate ω τ_p) = σ x₀ ω)
    (hpoinc_out : ∀ (x₀ : Site4D N) (ω : Link4D N → G)
      {h : (cubeLinkPatch4D m_patch x₀ → G) → ℝ} {Kh : ℝ},
      Measure.Obs h Kh →
      (σ x₀ ω) ^ 2 * gibbsVar (probHaar G)
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h ≤
        heatBathDirichlet (probHaar G)
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → G ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h)
    (V : Link4D N → (Link4D N → G) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ e : Link4D N, Measure.Weight (V e) m_v M_v)
    (hdrift_R : ∀ (e : Link4D N) (ω : Link4D N → G),
      taperedRootGapAvg (sineTaper4DTorus N m_patch)
        ((Real.cos ((Real.pi / ((m_patch : ℝ) + 1)) / 2) /
          Real.sin ((Real.pi / ((m_patch : ℝ) + 1)) / 2)) ^ 4) σ e ω < σ_bar →
      θ * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar G)
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hdrift_all : ∀ (e : Link4D N) (ω : Link4D N → G),
      -v * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar G)
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hγ_pos : 0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ)))
    {f : (Link4D N → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    ((((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))) *
      gibbsVar (probHaar G) (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f := by
  classical
  let _ : Nonempty (Link4D N) := ⟨(fun _ ↦ 0, 0)⟩
  have hm1 : 1 ≤ m_patch := by omega
  set W := dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u
  obtain ⟨⟨mW, MW, hW⟩, N_int, hdeg_sub, hdeg_card, hnear⟩ :=
    ttcd_dressedCutMid_graph (N := N) (L := L) hr₀ hs hb β c_rect hΦ hΦb τ u
  obtain ⟨hA₁, hA₂, hw_nn, hw_supp, hw_sum1, hw_sum2, hrat, hw_diff⟩ :=
    sineTaper4DTorus_moments_and_diff_bounds (N := N) (m := m_patch) (r₀ := r₀) hm1 hmN
  set θ_m := Real.pi / ((m_patch : ℝ) + 1)
  set A₁ := (Real.cos (θ_m / 2) / Real.sin (θ_m / 2)) ^ 4
  set A₂ := (((m_patch : ℝ) + 1) / 2) ^ 4
  set ε_tap := 2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2
  set D_r : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  have hD_cast : ((4 * (r₀ + 1) ^ 8 : ℕ) : ℝ) = D_r := by dsimp [D_r]; push_cast; ring
  set c_lo : ℝ := (8 / Real.pi ^ 2) ^ 4
  set c_tap : ℝ := A₁ ^ 2 / (((m_patch ^ 4 : ℕ) : ℝ) * A₂)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_le : c_lo ≤ c_tap := hrat
  set γ_TB : ℝ := (c_lo * σ_bar ^ 2 * (1 - (4 * D_r + 2 * v) / θ) - ε_tap * D_r) /
    (1 + 2 * c_lo * σ_bar ^ 2 / θ)
  -- Monotonicity of `t ↦ (t * a - b) / (1 + k * t)` from `c_lo ≤ c_tap`:
  have hcoef_mono : γ_TB ≤
      (c_tap * σ_bar ^ 2 * (1 - (4 * D_r + 2 * v) / θ) - ε_tap * D_r) /
        (1 + 2 * c_tap * σ_bar ^ 2 / θ) := by
    set a_c : ℝ := σ_bar ^ 2 * (1 - (4 * D_r + 2 * v) / θ)
    set b_c : ℝ := ε_tap * D_r
    set k_c : ℝ := 2 * σ_bar ^ 2 / θ
    have hb_nn : 0 ≤ b_c := by dsimp [b_c, ε_tap, D_r]; positivity
    have hk_pos : 0 < k_c := by dsimp [k_c]; positivity
    have hd1 : 0 < 1 + k_c * c_lo := by positivity
    have hd2 : 0 < 1 + k_c * c_tap := by nlinarith [hc_lo_pos, hc_le, hk_pos]
    have hnum_pos : 0 < c_lo * a_c - b_c := by
      have hg_pos : 0 < (c_lo * a_c - b_c) / (1 + k_c * c_lo) := by
        convert hγ_pos using 2 <;> [ring; ring]
      exact (div_pos_iff_of_pos_right hd1).mp hg_pos
    have ha_pos : 0 < a_c := by
      have : 0 < c_lo * a_c := by linarith
      exact pos_of_mul_pos_right this hc_lo_pos.le
    have hL : γ_TB = (c_lo * a_c - b_c) / (1 + k_c * c_lo) := by
      dsimp [γ_TB, a_c, b_c, k_c]; ring
    have hR : (c_tap * σ_bar ^ 2 * (1 - (4 * D_r + 2 * v) / θ) - ε_tap * D_r) /
        (1 + 2 * c_tap * σ_bar ^ 2 / θ) = (c_tap * a_c - b_c) / (1 + k_c * c_tap) := by
      dsimp [a_c, b_c, k_c]; ring
    rw [hL, hR, div_le_div_iff₀ hd1 hd2]
    have hdiff_id : (c_tap * a_c - b_c) * (1 + k_c * c_lo) -
        (c_lo * a_c - b_c) * (1 + k_c * c_tap) =
        (c_tap - c_lo) * (a_c + k_c * b_c) := by ring
    have hnn : 0 ≤ (c_tap - c_lo) * (a_c + k_c * b_c) :=
      mul_nonneg (sub_nonneg.mpr hc_le) (by positivity)
    linarith
  have hn_pos : 1 ≤ m_patch ^ 4 := Nat.pow_le_pow_left hm1 4
  have hcov_le : ∀ e : Link4D N,
      (Finset.univ.filter fun x₀ : Site4D N ↦ e ∈ cubeLinkPatch4D m_patch x₀).card ≤
        m_patch ^ 4 :=
    fun e ↦ (card_filter_cubeLinkPatch4D (fun ρ ↦ (hmN ρ).le) e).le
  have hni_symm : ∀ e₁ e₂ : Link4D N, NonInteractingPair W e₁ e₂ →
      NonInteractingPair W e₂ e₁ := fun e₁ e₂ h ↦
    ⟨h.1.symm, fun ω y x ↦ by
      rw [Function.update_comm h.1.symm y x ω, h.2 ω x y, mul_comm (W (Function.update ω e₁ x))]⟩
  have hop_all : ∀ {g : (Link4D N → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      γ_TB * heatBathDirichlet (probHaar G) W g ≤
        Measure.gibbs (probHaar G) W
          (fun ω ↦ (∑ e : Link4D N, gibbsFluctProj (probHaar G) W e g ω) ^ 2) := by
    intro g Kg hg
    let Q_patch : Site4D N → (Link4D N → G) → ℝ :=
      fun x₀ ω ↦ g ω - condExpSub (probHaar G) W (cubeLinkPatch4D m_patch x₀) g ω
    have hlift := fun x₀ : Site4D N ↦
      outsideSigma_patch_proj_and_fibre_of_outside_poincare (probHaar G) hW
        (cubeLinkPatch4D m_patch x₀) (σ x₀) (hσ_obs x₀) (hσ_out x₀)
        (fun ω {_ _} hh ↦ hpoinc_out x₀ ω hh) hg
    have htb := tapered_typical_outside_operatorSq_tb (probHaar G) hW
      (cubeLinkPatch4D m_patch) (NonInteractingPair W) N_int (sineTaper4DTorus N m_patch)
      (n_cov := m_patch ^ 4) (D_int := 4 * (r₀ + 1) ^ 8)
      (A₁ := A₁) (A₂ := A₂) (ε_tap := ε_tap) (σ_bar := σ_bar) (θ := θ) (v := v)
      hn_pos hA₁ hA₂ (by dsimp [ε_tap]; positivity) hσ_pos hθ_pos hv_nn
      hw_nn hw_supp hw_sum1 hw_sum2
      (fun e₁ e₂ hne hni ↦ (hw_diff e₁ e₂ (hnear e₁ e₂ hne hni)).trans_eq (by dsimp [ε_tap]; ring))
      hcov_le hni_symm hdeg_sub hdeg_card
      V hV σ hσ_obs hσ_nn hdrift_R hdrift_all hg
      (fun e₁ e₂ _ hni ω ↦
        (gibbsFluctProj_comm_and_inner_nonneg (probHaar G) hW (hni_symm e₁ e₂ hni) hg).1 ω)
      Q_patch (fun x₀ ↦ (hlift x₀).1) (fun x₀ e he ↦ (hlift x₀).2.1 e he)
      (fun x₀ ↦ (hlift x₀).2.2)
    dsimp only at htb
    rw [hD_cast] at htb
    have hD_nn : 0 ≤ heatBathDirichlet (probHaar G) W g :=
      Finset.sum_nonneg fun e _ ↦ gibbs_nonneg (μ := probHaar G) hW
        (obs_sq (obs_sub hg (Measure.condExp_obs (μ := probHaar G) hW e hg)))
        fun _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoef_mono hD_nn).trans htb
  exact knabe_heatBath_poincare_of_operatorSq (probHaar G) hW hγ_pos hop_all hf

end

end TTCD2Scope

section TTCD3Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

noncomputable section

/-! ## Section 3 (`TTCD3`): `ΣΥΝΟΡΟΝ Θ-B13` Codimension-`p` Patch Dichotomy, `ΥΠΕΡΑΓΩΓΗ` Block
    `Theorem TB` & Glass Unfreezing, `ΑΚΡΩΡΕΙΑ` Coarea-Hinged Drift, `ΦΘΙΣΙΣ` Farkas Ceiling,
    `(G10)` Mixed-Action `-I` Well Classification, & `F3`/`F4` Uniform Flux Rate Fence -/

/-- Coordinate projection `π_A : (K → ℤ) → (K → ℤ)` onto a cell block `A : Finset K`. -/
def projCellBlock {K : Type*} [DecidableEq K] (A : Finset K) (c : K → ℤ) (e : K) : ℤ :=
  if e ∈ A then c e else 0

/-- **TTCD3a (`synoron_gluing_residue_intersection_iff` — `ΣΥΝΟΡΟΝ Θ-B13(a)`):**
    `x` matches a boundary `b_i ∈ B` on every block `A i` (`x ∈ ⊕_i π_{A_i} B`) if and only if for
    every `i`, `x` differs from an off-`A i` chain `c_i ∈ C(A_i^c)` by an element of `B`
    (`Ш(𝒫) = ⋂_i (C(A_i^c) + B) / B`). -/
theorem synoron_gluing_residue_intersection_iff
    {K ι : Type*} [DecidableEq K]
    (B : AddSubgroup (K → ℤ)) (A : ι → Finset K) (x : K → ℤ) :
    (∀ i : ι, ∃ b ∈ B, projCellBlock (A i) x = projCellBlock (A i) b) ↔
      ∀ i : ι, ∃ c : K → ℤ, (∀ e ∈ A i, c e = 0) ∧ x - c ∈ B := by
  constructor
  · intro h i
    obtain ⟨b, hb, hproj⟩ := h i
    refine ⟨x - b, fun e he ↦ ?_, ?_⟩
    · have hp := congrFun hproj e
      simp only [projCellBlock, he, ↓reduceIte] at hp
      dsimp; omega
    · have heq : x - (x - b) = b := by funext _; dsimp; ring
      rwa [heq]
  · intro h i
    obtain ⟨c, hc0, hxb⟩ := h i
    refine ⟨x - c, hxb, funext fun e ↦ ?_⟩
    by_cases he : e ∈ A i
    · simp [projCellBlock, he, hc0 e he]
    · simp [projCellBlock, he]

/-- **TTCD3b (`synoron_torsion_residue_cycle_intersection_iff` — `ΣΥΝΟΡΟΝ Θ-B13(b)`):**
    When `B ≤ Z` (`Z` saturated: `0 < n → n • y ∈ Z → y ∈ Z`) and `n • x ∈ B` (`0 < n`), `x ∈ Z`
    and `x` lies in the gluing residue iff for every `i`, `[x] ∈ im(Z(A_i^c) → Z / B)`. -/
theorem synoron_torsion_residue_cycle_intersection_iff
    {K ι : Type*} [DecidableEq K]
    (B Z : AddSubgroup (K → ℤ)) (hBZ : B ≤ Z)
    (hZ_sat : ∀ {n : ℕ} {y : K → ℤ}, 0 < n → n • y ∈ Z → y ∈ Z)
    (A : ι → Finset K) {x : K → ℤ} {n : ℕ} (hn : 0 < n) (htor : n • x ∈ B) :
    x ∈ Z ∧
    ((∀ i : ι, ∃ b ∈ B, projCellBlock (A i) x = projCellBlock (A i) b) ↔
      ∀ i : ι, ∃ z ∈ Z, (∀ e ∈ A i, z e = 0) ∧ x - z ∈ B) := by
  have hxZ : x ∈ Z := hZ_sat hn (hBZ htor)
  refine ⟨hxZ, ?_⟩
  rw [synoron_gluing_residue_intersection_iff B A x]
  constructor
  · intro h i
    obtain ⟨c, hc0, hxc⟩ := h i
    have hcZ : c ∈ Z := by
      have h1 : x - (x - c) ∈ Z := Z.sub_mem hxZ (hBZ hxc)
      have heq : x - (x - c) = c := by funext _; dsimp; ring
      rwa [heq] at h1
    exact ⟨c, hcZ, hc0, hxc⟩
  · intro h i
    obtain ⟨z, _, hz0, hxz⟩ := h i
    exact ⟨z, hz0, hxz⟩

/-- Discrete side-`m` cube patch on `(Fin d → ZMod L)` anchored at `x₀`. -/
def torusCubePatchD {d L : ℕ} [NeZero L] (m : ℕ) (x₀ : Fin d → ZMod L) :
    Finset (Fin d → ZMod L) :=
  Finset.univ.filter fun x : Fin d → ZMod L ↦ ∀ μ : Fin d, (x μ - x₀ μ).val < m

/-- Indicator chain of the `(d - p)`-dimensional coordinate subtorus `{x | ∀ μ ∈ S_dirs, x μ =
    c μ}` on `(Fin d → ZMod L)`. -/
def torusSubtorusChain {d L : ℕ} [DecidableEq (ZMod L)]
    (S_dirs : Finset (Fin d)) (c : Fin d → ZMod L) (x : Fin d → ZMod L) : ℤ :=
  if ∀ μ ∈ S_dirs, x μ = c μ then 1 else 0

/-- **TTCD3c (`torus_codim_patch_obstruction_dichotomy` — `ΣΥΝΟΡΟΝ` Codimension-`p` Dichotomy):**
    For `1 ≤ m < L` on `(Fin d → ZMod L)`:
    1. **Extended Defect Survival (`1 ≤ p < d` — `4D ℤ₂`, `4D U(1)`, `4D SO(3)` `w₂` at `p = 2 <
       4`; `5D SU(2)` instanton string at `p = 4 < 5`):** For every anchor `x₀` and codimension-`p`
       direction set `S_dirs` (`S_dirs.card = p`, `1 ≤ p`, `p < d`), there exists a parallel
       `(d - p)`-subtorus chain `z` vanishing on `torusCubePatchD m x₀`, shift-invariant along all
       `ν ∉ S_dirs`, with `∑_x z x = L ^ (d - p) ≥ L`.
    2. **Top-Degree Swallowing (`p = d` — `4D` simply connected `SU(N)` with `π₃(G) = ℤ` at
       `p = 4 = d`):** Every top-dimensional `d`-cycle vanishing on `torusCubePatchD m x₀` vanishes
       identically on all of `T^d`. -/
theorem torus_codim_patch_obstruction_dichotomy
    {d L m : ℕ} [NeZero L] (hm1 : 1 ≤ m) (hmL : m < L) :
    (∀ (x₀ : Fin d → ZMod L) (S_dirs : Finset (Fin d)) {p : ℕ},
      S_dirs.card = p → 1 ≤ p → p < d →
      ∃ c : Fin d → ZMod L,
        let z := torusSubtorusChain S_dirs c
        (∀ x ∈ torusCubePatchD m x₀, z x = 0) ∧
        (∀ ν ∉ S_dirs, ∀ x : Fin d → ZMod L, z (Function.update x ν (x ν + 1)) = z x) ∧
        (∑ x : Fin d → ZMod L, z x) = (L : ℤ) ^ (d - p) ∧
        (L : ℤ) ≤ ∑ x : Fin d → ZMod L, z x) ∧
    (∀ (x₀ : Fin d → ZMod L) (z : (Fin d → ZMod L) → ℤ),
      (∀ (μ : Fin d) (x : Fin d → ZMod L), z (Function.update x μ (x μ + 1)) = z x) →
      (∀ x ∈ torusCubePatchD m x₀, z x = 0) →
      ∀ y : Fin d → ZMod L, z y = 0) := by
  refine ⟨fun x₀ S_dirs {p} hcard hp1 hpd ↦ ?_, fun x₀ z hclosed hvan y ↦ ?_⟩
  · let c : Fin d → ZMod L := fun μ ↦ x₀ μ + (m : ZMod L)
    have hsum_eq : (∑ x : Fin d → ZMod L, torusSubtorusChain S_dirs c x) =
        (L : ℤ) ^ (d - S_dirs.card) := by
      dsimp [torusSubtorusChain]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpi : (Finset.univ.filter fun x : Fin d → ZMod L ↦ ∀ μ ∈ S_dirs, x μ = c μ) =
          Fintype.piFinset fun μ : Fin d ↦
            if μ ∈ S_dirs then ({c μ} : Finset (ZMod L)) else Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        refine ⟨fun h μ ↦ by by_cases hμ : μ ∈ S_dirs <;> simp [hμ, h μ], fun h μ hμ ↦ ?_⟩
        have hm := h μ; simpa [hμ] using hm
      rw [hpi, Fintype.card_piFinset]
      have h1 : ∀ μ : Fin d,
          (if μ ∈ S_dirs then ({c μ} : Finset (ZMod L)) else Finset.univ).card =
            if μ ∈ S_dirs then 1 else L := fun μ ↦ by
        by_cases hμ : μ ∈ S_dirs <;> simp [hμ, ZMod.card]
      simp_rw [h1]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        ← Finset.sdiff_eq_filter]
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_dirs)
      rw [Finset.card_fin] at hadd
      have hc_eq : (Finset.univ \ S_dirs).card = d - S_dirs.card := by omega
      rw [hc_eq]; norm_cast
    rw [hcard] at hsum_eq
    refine ⟨c, ?_, ?_, hsum_eq, ?_⟩
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hne_empty : S_dirs.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨μ₀, hμ₀⟩ := hne_empty
      dsimp [torusSubtorusChain]
      have hnot : ¬ (∀ μ ∈ S_dirs, x μ = c μ) := fun hall ↦ by
        have hμ := hall μ₀ hμ₀
        have hsub : x μ₀ - x₀ μ₀ = (m : ZMod L) := by rw [hμ]; dsimp [c]; ring
        have hval : (x μ₀ - x₀ μ₀).val = m := by rw [hsub, ZMod.val_natCast_of_lt hmL]
        exact Nat.lt_irrefl m (hval ▸ hx' μ₀)
      simp only [hnot, ↓reduceIte]
    · intro ν hν x
      dsimp [torusSubtorusChain]
      have hiff : (∀ μ ∈ S_dirs, Function.update x ν (x ν + 1) μ = c μ) ↔
          ∀ μ ∈ S_dirs, x μ = c μ := by
        refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
        · have hne : μ ≠ ν := fun heq ↦ hν (heq ▸ hμ)
          simpa [Function.update_of_ne hne] using h μ hμ
        · have hne : μ ≠ ν := fun heq ↦ hν (heq ▸ hμ)
          simp [Function.update_of_ne hne, h μ hμ]
      exact if_congr hiff rfl rfl
    · rw [hsum_eq]
      have hL1 : 1 ≤ L := by omega
      have hdp1 : 1 ≤ d - p := by omega
      have hnat : L ^ 1 ≤ L ^ (d - p) := Nat.pow_le_pow_right hL1 hdp1
      rw [pow_one] at hnat
      exact_mod_cast hnat
  · have hstep_nat : ∀ (μ : Fin d) (k : ℕ) (x : Fin d → ZMod L),
        z (Function.update x μ (x μ + (k : ZMod L))) = z x := by
      intro μ k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        let x' := Function.update x μ (x μ + (k : ZMod L))
        have h1 := hclosed μ x'
        have hx'μ : x' μ = x μ + (k : ZMod L) := Function.update_self μ _ x
        have hupd : Function.update x' μ (x' μ + 1) =
            Function.update x μ (x μ + ((k + 1 : ℕ) : ZMod L)) := by
          rw [hx'μ, Function.update_idem]; congr 1; push_cast; ring
        rw [hupd] at h1
        exact h1.trans (ih x)
    have hupd_any : ∀ (μ : Fin d) (x : Fin d → ZMod L) (v : ZMod L),
        z (Function.update x μ v) = z x := by
      intro μ x v
      have hk := hstep_nat μ (v - x μ).val x
      have hv : x μ + ((v - x μ).val : ZMod L) = v := by
        rw [ZMod.natCast_zmod_val]; ring
      rwa [hv] at hk
    let pref : ℕ → Fin d → ZMod L := fun j μ ↦ if μ.val < j then y μ else x₀ μ
    have hpref : ∀ j ≤ d, z (pref j) = z x₀ := by
      intro j hj
      induction j with
      | zero =>
        have hp0 : pref 0 = x₀ := by funext μ; simp [pref]
        rw [hp0]
      | succ j ih =>
        let μ_j : Fin d := ⟨j, hj⟩
        have hp_step : pref (j + 1) = Function.update (pref j) μ_j (y μ_j) := by
          funext μ
          by_cases hμ : μ = μ_j
          · subst hμ; simp [pref, μ_j]
          · have hval_ne : μ.val ≠ j := fun hv ↦ hμ (Fin.ext hv)
            have hlt_iff : μ.val < j + 1 ↔ μ.val < j := by omega
            simp [pref, Function.update_of_ne hμ, hlt_iff]
        rw [hp_step, hupd_any μ_j (pref j) (y μ_j)]
        exact ih (by omega)
    have hpd : pref d = y := by funext μ; simp [pref, μ.isLt]
    have hx₀_mem : x₀ ∈ torusCubePatchD m x₀ := by
      simp only [torusCubePatchD, Finset.mem_filter, Finset.mem_univ, true_and]
      intro μ; simp; omega
    calc z y = z (pref d) := by rw [hpd]
      _ = z x₀ := hpref d le_rfl
      _ = 0 := hvan x₀ hx₀_mem

/-! ### `ΥΠΕΡΑΓΩΓΗ` Multi-Link Block Projections, Block `Theorem TB`, & Glass Unfreezing -/

/-- Reversible block conditional-expectation family `(E_op a)_{a : α}` on `L²(gibbs μ W)`. -/
structure GibbsProjFamily
    {S α : Type*} [Fintype S] [Fintype α]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (E_op : α → ((S → G) → ℝ) → (S → G) → ℝ) : Prop where
  obs : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ}, Measure.Obs f Kf → Measure.Obs (E_op a f) Kf
  const_one : ∀ (a : α) (ω : S → G), E_op a (fun _ ↦ (1 : ℝ)) ω = 1
  add : ∀ (a : α) {f g : (S → G) → ℝ} {Kf Kg : ℝ},
    Measure.Obs f Kf → Measure.Obs g Kg → ∀ ω : S → G,
      E_op a (fun ω' ↦ f ω' + g ω') ω = E_op a f ω + E_op a g ω
  smul : ∀ (a : α) (c : ℝ) {f : (S → G) → ℝ} {Kf : ℝ},
    Measure.Obs f Kf → ∀ ω : S → G, E_op a (fun ω' ↦ c * f ω') ω = c * E_op a f ω
  nonneg : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ},
    Measure.Obs f Kf → (∀ ω : S → G, 0 ≤ f ω) → ∀ ω : S → G, 0 ≤ E_op a f ω
  pull : ∀ (a : α) {f g : (S → G) → ℝ} {Kf Kg : ℝ},
    Measure.Obs f Kf → Measure.Obs g Kg → ∀ ω : S → G,
      E_op a (fun ω' ↦ E_op a f ω' * g ω') ω = E_op a f ω * E_op a g ω
  tower : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ},
    Measure.Obs f Kf → Measure.gibbs μ W (E_op a f) = Measure.gibbs μ W f

/-- Block heat-bath Dirichlet form `∑_{a : α} E_W[(f - E_op a f)²]`. -/
def blockDirichlet {S α : Type*} [Fintype S] [Fintype α]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) (W : (S → G) → ℝ)
    (E_op : α → ((S → G) → ℝ) → (S → G) → ℝ) (f : (S → G) → ℝ) : ℝ :=
  ∑ a : α, Measure.gibbs μ W (fun ω ↦ (f ω - E_op a f ω) ^ 2)

private lemma ttcd_block_sub_eq {S α : Type*} [Fintype S] [Fintype α]
    {G : Type*} [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} {hW : Measure.Weight W m_w M_w}
    {E_op : α → ((S → G) → ℝ) → (S → G) → ℝ} (hE : GibbsProjFamily μ hW E_op)
    (a : α) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    E_op a (fun ω' ↦ f ω' - g ω') ω = E_op a f ω - E_op a g ω := by
  have hpt : (fun ω' ↦ f ω' - g ω') = fun ω' ↦ f ω' + (-1 : ℝ) * g ω' := by funext _; ring
  rw [hpt, hE.add a hf (obs_smul (-1) hg) ω, hE.smul a (-1) hg ω]; ring

/-- **TTCD3d (`block_lyapunov_drift_dirichlet_lower`):**
    Block heat-bath Lemma E (`E_W[((H_ℬ V) / V) g²] ≤ blockDirichlet μ W E_op g`). -/
theorem block_lyapunov_drift_dirichlet_lower
    {S α : Type*} [Fintype S] [Fintype α]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W V : (S → G) → ℝ} {m_w M_w m_v M_v : ℝ}
    (hW : Measure.Weight W m_w M_w) (hV : Measure.Weight V m_v M_v)
    {E_op : α → ((S → G) → ℝ) → (S → G) → ℝ} (hE : GibbsProjFamily μ hW E_op)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W
      (fun ω ↦ ((∑ a : α, (V ω - E_op a V ω)) / V ω) * (g ω) ^ 2) ≤
      blockDirichlet μ W E_op g := by
  classical
  have hV_obs : Measure.Obs V M_v := ⟨hV.meas, hV.abs_le⟩
  have hinv_obs : Measure.Obs (fun ω ↦ (V ω)⁻¹) m_v⁻¹ := by
    refine ⟨hV.meas.inv, fun ω ↦ ?_⟩
    rw [abs_of_pos (inv_pos.mpr (hV.pos ω))]
    exact inv_anti₀ hV.mpos (hV.lo ω)
  have hrat_obs : Measure.Obs (fun ω ↦ (g ω) ^ 2 / V ω) (Kg * Kg * m_v⁻¹) := by
    have hpt : (fun ω ↦ (g ω) ^ 2 / V ω) = fun ω ↦ (g ω) ^ 2 * (V ω)⁻¹ := by
      funext _; exact div_eq_mul_inv _ _
    rw [hpt]; exact obs_mul (obs_sq hg) hinv_obs
  have hterm : ∀ a : α,
      Measure.gibbs μ W (fun ω ↦ ((V ω - E_op a V ω) / V ω) * (g ω) ^ 2) ≤
        Measure.gibbs μ W (fun ω ↦ (g ω - E_op a g ω) ^ 2) := by
    intro a
    have hEV_obs := hE.obs a hV_obs
    have hEg_obs := hE.obs a hg
    have hEr_obs := hE.obs a hrat_obs
    have hEV_pos : ∀ ω : S → G, 0 < E_op a V ω := fun ω ↦ by
      have hm_obs : Measure.Obs (fun _ : S → G ↦ m_v) |m_v| := obs_const m_v
      have hdiff_nn := hE.nonneg a (obs_sub hV_obs hm_obs)
        (fun ω' ↦ sub_nonneg.mpr (hV.lo ω')) ω
      rw [ttcd_block_sub_eq hE a hV_obs hm_obs ω] at hdiff_nn
      have hmc : E_op a (fun _ ↦ m_v) ω = m_v := by
        have h1 : (fun _ : S → G ↦ m_v) = fun _ ↦ m_v * (1 : ℝ) := by funext _; ring
        rw [h1, hE.smul a m_v (obs_const 1) ω, hE.const_one a ω, mul_one]
      rw [hmc] at hdiff_nn
      linarith [hV.mpos]
    have hcs_pt : ∀ ω : S → G,
        (E_op a g ω) ^ 2 ≤ E_op a V ω * E_op a (fun ω' ↦ (g ω') ^ 2 / V ω') ω := by
      intro ω
      have hEVp := hEV_pos ω
      set t : ℝ := E_op a g ω / E_op a V ω
      have hq_obs := obs_add
        (obs_sub (obs_smul (t ^ 2) hV_obs) (obs_smul (2 * t) hg)) hrat_obs
      have hq_nn : ∀ ω' : S → G,
          0 ≤ (t ^ 2 * V ω' - (2 * t) * g ω') + (g ω') ^ 2 / V ω' := fun ω' ↦ by
        have hVp := hV.pos ω'
        have hrew : (t ^ 2 * V ω' - (2 * t) * g ω') + (g ω') ^ 2 / V ω' =
            (t * V ω' - g ω') ^ 2 / V ω' := by field_simp [hVp.ne']; ring
        rw [hrew]; exact div_nonneg (sq_nonneg _) hVp.le
      have he_nn := hE.nonneg a hq_obs hq_nn ω
      rw [hE.add a (obs_sub (obs_smul (t ^ 2) hV_obs) (obs_smul (2 * t) hg)) hrat_obs ω,
        ttcd_block_sub_eq hE a (obs_smul (t ^ 2) hV_obs) (obs_smul (2 * t) hg) ω,
        hE.smul a (t ^ 2) hV_obs ω, hE.smul a (2 * t) hg ω] at he_nn
      have hsub : t ^ 2 * E_op a V ω - (2 * t) * E_op a g ω =
          -((E_op a g ω) ^ 2 / E_op a V ω) := by
        dsimp [t]; field_simp [hEVp.ne']; ring
      rw [hsub] at he_nn
      rw [mul_comm]
      exact (div_le_iff₀ hEVp).mp (by linarith)
    have hcs_int : Measure.gibbs μ W (fun ω ↦ (E_op a g ω) ^ 2) ≤
        Measure.gibbs μ W (fun ω ↦ E_op a V ω * E_op a (fun ω' ↦ (g ω') ^ 2 / V ω') ω) := by
      have hnn := gibbs_nonneg (μ := μ) hW
        (obs_sub (obs_mul hEV_obs hEr_obs) (obs_sq hEg_obs))
        fun ω ↦ sub_nonneg.mpr (hcs_pt ω)
      rw [Measure.gibbs_sub (μ := μ) hW (obs_mul hEV_obs hEr_obs) (obs_sq hEg_obs)] at hnn
      linarith
    have htower_eq : Measure.gibbs μ W
        (fun ω ↦ E_op a V ω * E_op a (fun ω' ↦ (g ω') ^ 2 / V ω') ω) =
        Measure.gibbs μ W (fun ω ↦ E_op a V ω * ((g ω) ^ 2 / V ω)) := by
      have hp := funext (hE.pull a hV_obs hrat_obs)
      rw [← hp, hE.tower a (obs_mul hEV_obs hrat_obs)]
    have hfl_eq : Measure.gibbs μ W (fun ω ↦ (g ω - E_op a g ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ (g ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ (E_op a g ω) ^ 2) := by
      have hcross : Measure.gibbs μ W (fun ω ↦ E_op a g ω * g ω) =
          Measure.gibbs μ W (fun ω ↦ (E_op a g ω) ^ 2) := by
        have hp := funext (hE.pull a hg hg)
        have h1 := (hE.tower a (obs_mul hEg_obs hg)).symm
        rw [h1, hp]; simp_rw [sq]
      have hexp : (fun ω ↦ (g ω - E_op a g ω) ^ 2) =
          fun ω ↦ ((g ω) ^ 2 + (E_op a g ω) ^ 2) - 2 * (E_op a g ω * g ω) := by
        funext _; ring
      rw [hexp,
        Measure.gibbs_sub (μ := μ) hW (obs_add (obs_sq hg) (obs_sq hEg_obs))
          (obs_smul 2 (obs_mul hEg_obs hg)),
        gibbs_add hW (obs_sq hg) (obs_sq hEg_obs), gibbs_smul 2 W _, hcross]
      ring
    have hrew : (fun ω ↦ ((V ω - E_op a V ω) / V ω) * (g ω) ^ 2) =
        fun ω ↦ (g ω) ^ 2 - E_op a V ω * ((g ω) ^ 2 / V ω) := by
      funext ω; field_simp [(hV.pos ω).ne']
    rw [hrew, Measure.gibbs_sub (μ := μ) hW (obs_sq hg) (obs_mul hEV_obs hrat_obs), hfl_eq]
    linarith [hcs_int.trans_eq htower_eq]
  have hsum_pt : (fun ω ↦ ((∑ a : α, (V ω - E_op a V ω)) / V ω) * (g ω) ^ 2) =
      fun ω ↦ ∑ a : α, ((V ω - E_op a V ω) / V ω) * (g ω) ^ 2 := by
    funext _; rw [Finset.sum_div, Finset.sum_mul]
  have hobs_a : ∀ a : α, Measure.Obs
      (fun ω ↦ ((V ω - E_op a V ω) / V ω) * (g ω) ^ 2)
      ((M_v + M_v) * m_v⁻¹ * (Kg * Kg)) := fun a ↦ by
    have hpt : (fun ω ↦ ((V ω - E_op a V ω) / V ω) * (g ω) ^ 2) =
        fun ω ↦ ((V ω - E_op a V ω) * (V ω)⁻¹) * (g ω) ^ 2 := by funext _; ring
    rw [hpt]
    exact obs_mul (obs_mul (obs_sub hV_obs (hE.obs a hV_obs)) hinv_obs) (obs_sq hg)
  rw [hsum_pt, gibbs_finset_sum Finset.univ hW (fun a _ ↦ hobs_a a)]
  exact Finset.sum_le_sum fun a _ ↦ hterm a

/-- Taper-weighted block root-gap average `A₁⁻¹ * ∑_i w i a * σ i ω` over blocks `a : α`. -/
def blockTaperedRootGapAvg {S α ι : Type*} [Fintype ι] {G : Type*}
    (w : ι → α → ℝ) (A₁ : ℝ) (σ : ι → (S → G) → ℝ)
    (a : α) (ω : S → G) : ℝ :=
  A₁⁻¹ * ∑ i : ι, w i a * σ i ω

/-- **TTCD3e (`block_tapered_typical_outside_operatorSq_tb`):**
    Multi-link block `Tapered Theorem TB` for any reversible `GibbsProjFamily`. -/
theorem block_tapered_typical_outside_operatorSq_tb
    {S α ι : Type*} [Fintype S] [Fintype α] [DecidableEq α] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {E_op : α → ((S → G) → ℝ) → (S → G) → ℝ} (hE : GibbsProjFamily μ hW E_op)
    (B : ι → Finset α) (NI_blk : α → α → Prop) (N_blk : α → Finset α)
    (w : ι → α → ℝ)
    {n_cov D_blk : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap σ_bar θ v : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap)
    (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (hw_nn : ∀ (i : ι) (a : α), 0 ≤ w i a)
    (hw_supp : ∀ (i : ι) (a : α), a ∉ B i → w i a = 0)
    (_hw_sum1 : ∀ a : α, (∑ i : ι, w i a) = A₁)
    (hw_sum2 : ∀ a : α, (∑ i : ι, (w i a) ^ 2) = A₂)
    (hw_diff : ∀ a b : α, a ≠ b → ¬ NI_blk a b →
      (∑ i : ι, (w i a - w i b) ^ 2) ≤ 2 * A₂ * ε_tap)
    (hcov_le : ∀ a : α, (Finset.univ.filter fun i : ι ↦ a ∈ B i).card ≤ n_cov)
    (hni_symm : ∀ a b : α, NI_blk a b → NI_blk b a)
    (hdeg_sub : ∀ a b : α, a ≠ b → ¬ NI_blk a b → b ∈ N_blk a)
    (hdeg_card : ∀ a : α, (N_blk a).card ≤ D_blk)
    (V : α → (S → G) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ a : α, Measure.Weight (V a) m_v M_v)
    (σ : ι → (S → G) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ i : ι, Measure.Obs (σ i) Kσ)
    (hσ_pos_nn : ∀ (i : ι) (ω : S → G), 0 ≤ σ i ω)
    (hdrift_R : ∀ (a : α) (ω : S → G), blockTaperedRootGapAvg w A₁ σ a ω < σ_bar →
      θ * V a ω ≤ ∑ b : α, (V a ω - E_op b (V a) ω))
    (hdrift_all : ∀ (a : α) (ω : S → G),
      -v * V a ω ≤ ∑ b : α, (V a ω - E_op b (V a) ω))
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_comm : ∀ a b : α, a ≠ b → NI_blk a b → ∀ ω : S → G,
      E_op b (E_op a g) ω = E_op a (E_op b g) ω)
    (Q_patch : ι → (S → G) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ i : ι, Measure.Obs (Q_patch i) KQ)
    (hQ_proj_σ : ∀ (i : ι), ∀ a ∈ B i,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) * (g ω - E_op a g ω)) =
        Measure.gibbs μ W (fun ω ↦ σ i ω * (g ω - E_op a g ω) ^ 2))
    (hQ_fibre : ∀ i : ι,
      Measure.gibbs μ W (fun ω ↦ (σ i ω * Q_patch i ω) ^ 2) ≤
        ∑ a ∈ B i, Measure.gibbs μ W (fun ω ↦ (g ω - E_op a g ω) ^ 2)) :
    let c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
    ((c_tap * σ_bar ^ 2 * (1 - (4 * (D_blk : ℝ) + 2 * v) / θ) - ε_tap * (D_blk : ℝ)) /
        (1 + 2 * c_tap * σ_bar ^ 2 / θ)) * blockDirichlet μ W E_op g ≤
      Measure.gibbs μ W (fun ω ↦ (∑ a : α, (g ω - E_op a g ω)) ^ 2) := by
  classical
  dsimp only
  have hn_pos_r : (0 : ℝ) < (n_cov : ℝ) := by exact_mod_cast hn_pos
  set c_tap : ℝ := A₁ ^ 2 / ((n_cov : ℝ) * A₂)
  have hc_pos : 0 < c_tap := by dsimp [c_tap]; positivity
  let P_blk : α → ((S → G) → ℝ) → (S → G) → ℝ := fun a f ω ↦ f ω - E_op a f ω
  have hP_obs_fn : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ}, Measure.Obs f Kf →
      Measure.Obs (P_blk a f) (Kf + Kf) := fun a {_} {_} hf ↦ obs_sub hf (hE.obs a hf)
  have hE_idem : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) (ω : S → G),
      E_op a (E_op a f) ω = E_op a f ω := by
    intro a f Kf hf ω
    have hp := hE.pull a hf (obs_const 1) ω
    have hm1 : (fun ω' : S → G ↦ E_op a f ω' * (1 : ℝ)) = E_op a f := by funext _; ring
    rw [hm1, hE.const_one a ω, mul_one] at hp
    exact hp
  have hE_sa : ∀ (a : α) {u u' : (S → G) → ℝ} {Ku Ku' : ℝ}
      (hu : Measure.Obs u Ku) (hu' : Measure.Obs u' Ku'),
      Measure.gibbs μ W (fun ω ↦ E_op a u ω * u' ω) =
        Measure.gibbs μ W (fun ω ↦ E_op a u ω * E_op a u' ω) ∧
      Measure.gibbs μ W (fun ω ↦ E_op a u ω * u' ω) =
        Measure.gibbs μ W (fun ω ↦ u ω * E_op a u' ω) := by
    intro a u u' Ku Ku' hu hu'
    have h1 : Measure.gibbs μ W (fun ω ↦ E_op a u ω * u' ω) =
        Measure.gibbs μ W (fun ω ↦ E_op a u ω * E_op a u' ω) := by
      rw [← hE.tower a (obs_mul (hE.obs a hu) hu'), funext (hE.pull a hu hu')]
    have h2 : Measure.gibbs μ W (fun ω ↦ E_op a u' ω * u ω) =
        Measure.gibbs μ W (fun ω ↦ E_op a u' ω * E_op a u ω) := by
      rw [← hE.tower a (obs_mul (hE.obs a hu') hu), funext (hE.pull a hu' hu)]
    have hc1 : (fun ω ↦ u ω * E_op a u' ω) = fun ω ↦ E_op a u' ω * u ω := by funext _; ring
    have hc2 : (fun ω ↦ E_op a u ω * E_op a u' ω) = fun ω ↦ E_op a u' ω * E_op a u ω := by
      funext _; ring
    exact ⟨h1, by rw [hc1, h2, ← hc2, ← h1]⟩
  have hP_sq_eq : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf),
      Measure.gibbs μ W (fun ω ↦ (P_blk a f ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ (E_op a f ω) ^ 2) ∧
      Measure.gibbs μ W (fun ω ↦ (P_blk a f ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ f ω * P_blk a f ω) := by
    intro a f Kf hf
    have hEf := hE.obs a hf
    have hc := hE_sa a hf hf
    have hexp1 : (fun ω ↦ (P_blk a f ω) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 + (E_op a f ω) ^ 2) - 2 * (E_op a f ω * f ω) := by
      funext _; dsimp [P_blk]; ring
    have h1 : Measure.gibbs μ W (fun ω ↦ (P_blk a f ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ (E_op a f ω) ^ 2) := by
      rw [hexp1, Measure.gibbs_sub (μ := μ) hW (obs_add (obs_sq hf) (obs_sq hEf))
          (obs_smul 2 (obs_mul hEf hf)),
        gibbs_add hW (obs_sq hf) (obs_sq hEf), gibbs_smul 2 W _, hc.1]
      simp_rw [← sq]; ring
    have hexp2 : (fun ω ↦ f ω * P_blk a f ω) =
        fun ω ↦ (f ω) ^ 2 - f ω * E_op a f ω := by funext _; dsimp [P_blk]; ring
    have h2 : Measure.gibbs μ W (fun ω ↦ f ω * P_blk a f ω) =
        Measure.gibbs μ W (fun ω ↦ (f ω) ^ 2) -
          Measure.gibbs μ W (fun ω ↦ (E_op a f ω) ^ 2) := by
      rw [hexp2, Measure.gibbs_sub (μ := μ) hW (obs_sq hf) (obs_mul hf hEf), ← hc.2, hc.1]
      simp_rw [← sq]
    exact ⟨h1, h1.trans h2.symm⟩
  have hP_idem : ∀ (a : α) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf),
      P_blk a (P_blk a f) = P_blk a f := fun a {_} {_} hf ↦ by
    funext ω; dsimp [P_blk]
    rw [ttcd_block_sub_eq hE a hf (hE.obs a hf) ω, hE_idem a hf ω, sub_self, sub_zero]
  have hP_sa : ∀ (a : α) {u u' : (S → G) → ℝ} {Ku Ku' : ℝ}
      (hu : Measure.Obs u Ku) (hu' : Measure.Obs u' Ku'),
      Measure.gibbs μ W (fun ω ↦ P_blk a u ω * u' ω) =
        Measure.gibbs μ W (fun ω ↦ u ω * P_blk a u' ω) := by
    intro a u u' Ku Ku' hu hu'
    have hc := (hE_sa a hu hu').2
    have hexpL : (fun ω ↦ P_blk a u ω * u' ω) = fun ω ↦ u ω * u' ω - E_op a u ω * u' ω := by
      funext _; dsimp [P_blk]; ring
    have hexpR : (fun ω ↦ u ω * P_blk a u' ω) = fun ω ↦ u ω * u' ω - u ω * E_op a u' ω := by
      funext _; dsimp [P_blk]; ring
    rw [hexpL, hexpR,
      Measure.gibbs_sub (μ := μ) hW (obs_mul hu hu') (obs_mul (hE.obs a hu) hu'),
      Measure.gibbs_sub (μ := μ) hW (obs_mul hu hu') (obs_mul hu (hE.obs a hu')), hc]
  let P : α → (S → G) → ℝ := fun a ↦ P_blk a g
  have hP_obs : ∀ a : α, Measure.Obs (P a) (Kg + Kg) := fun a ↦ hP_obs_fn a hg
  let Ip : α → α → ℝ := fun a b ↦ Measure.gibbs μ W (fun ω ↦ P a ω * P b ω)
  let Qp : α → α → ℝ := fun a b ↦ Measure.gibbs μ W (fun ω ↦ (P_blk b (P a) ω) ^ 2)
  set D : ℝ := blockDirichlet μ W E_op g
  have hD_eq : D = ∑ a : α, Ip a a := by
    unfold D blockDirichlet Ip P P_blk; simp_rw [sq]
  have hIp_diag_nn : ∀ a : α, 0 ≤ Ip a a := fun a ↦ by
    dsimp [Ip]; simp_rw [← sq]
    exact gibbs_nonneg (μ := μ) hW (obs_sq (hP_obs a)) fun _ ↦ sq_nonneg _
  have hQp_ni : ∀ a b : α, a ≠ b → NI_blk a b → Qp a b = Ip a b := by
    intro a b hab hni
    have hcomm : P_blk b (P a) = P_blk a (P b) := by
      funext ω; dsimp [P, P_blk]
      rw [ttcd_block_sub_eq hE b hg (hE.obs a hg) ω, ttcd_block_sub_eq hE a hg (hE.obs b hg) ω,
        hni_comm a b hab hni ω]; ring
    dsimp [Qp]
    rw [(hP_sq_eq b (hP_obs a)).2, hcomm, (hP_sa a (hP_obs a) (hP_obs b)).symm, hP_idem a hg]
  have hni_ip : ∀ a b : α, a ≠ b → NI_blk a b → 0 ≤ Ip a b := fun a b hab hni ↦ by
    rw [← hQp_ni a b hab hni]
    exact gibbs_nonneg (μ := μ) hW (obs_sq (hP_obs_fn b (hP_obs a))) fun _ ↦ sq_nonneg _
  have hIp_cs : ∀ a b : α, -((Ip a a + Ip b b) / 2) ≤ Ip a b := fun a b ↦ by
    have hnn := gibbs_nonneg (μ := μ) hW
      (obs_sq (obs_add (hP_obs a) (hP_obs b))) fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (P a ω + P b ω) ^ 2) =
        fun ω ↦ (P a ω * P a ω + P b ω * P b ω) + 2 * (P a ω * P b ω) := by funext _; ring
    rw [hexp,
      gibbs_add hW (obs_add (obs_mul (hP_obs a) (hP_obs a)) (obs_mul (hP_obs b) (hP_obs b)))
        (obs_smul 2 (obs_mul (hP_obs a) (hP_obs b))),
      gibbs_add hW (obs_mul (hP_obs a) (hP_obs a)) (obs_mul (hP_obs b) (hP_obs b)),
      gibbs_smul 2 W _] at hnn
    dsimp [Ip]; linarith
  let Qσ : ι → (S → G) → ℝ := fun i ω ↦ σ i ω * Q_patch i ω
  have hQσ_obs : ∀ i : ι, Measure.Obs (Qσ i) (Kσ * KQ) := fun i ↦ obs_mul (hσ_obs i) (hQ_obs i)
  let Hw : ι → (S → G) → ℝ := fun i ω ↦ ∑ a : α, w i a * P a ω
  have hHw_obs : ∀ i : ι, Measure.Obs (Hw i) (∑ a : α, |w i a| * (Kg + Kg)) := fun i ↦ by
    refine ⟨Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul (hP_obs a).meas,
      fun ω ↦ ?_⟩
    calc |∑ a : α, w i a * P a ω|
        ≤ ∑ a : α, |w i a * P a ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, |w i a| * |P a ω| := Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
      _ ≤ ∑ a : α, |w i a| * (Kg + Kg) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((hP_obs a).bd ω) (abs_nonneg _)
  set U_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Qσ i ω) ^ 2)
  set V_sum : ℝ := ∑ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2)
  have hU_le : U_sum ≤ (n_cov : ℝ) * D := by
    calc U_sum
        ≤ ∑ i : ι, ∑ a ∈ B i, Measure.gibbs μ W (fun ω ↦ (P a ω) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hQ_fibre i
      _ = ∑ i : ι, ∑ a : α, if a ∈ B i then Ip a a else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [sq]; rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = ∑ a : α, ∑ i : ι, if a ∈ B i then Ip a a else 0 := Finset.sum_comm
      _ ≤ ∑ a : α, (n_cov : ℝ) * Ip a a := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcov_le a) (hIp_diag_nn a)
      _ = (n_cov : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
  have hcross_tot : (∑ i : ι, Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω)) =
      A₁ * ∑ a : α, Measure.gibbs μ W
        (fun ω ↦ blockTaperedRootGapAvg w A₁ σ a ω * (P a ω) ^ 2) := by
    have hci : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω) =
        ∑ a : α, w i a * Measure.gibbs μ W (fun ω ↦ σ i ω * (P a ω) ^ 2) := by
      intro i
      have hpt : (fun ω ↦ Qσ i ω * Hw i ω) = fun ω ↦ ∑ a : α, w i a * (Qσ i ω * P a ω) := by
        funext _; dsimp [Hw]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, gibbs_finset_sum Finset.univ hW
        (fun a _ ↦ obs_smul (w i a) (obs_mul (hQσ_obs i) (hP_obs a)))]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [gibbs_smul (w i a) W _]
      by_cases ha : a ∈ B i
      · exact congrArg (w i a * ·) (hQ_proj_σ i a ha)
      · rw [hw_supp i a ha, zero_mul, zero_mul]
    simp_rw [hci]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpt : (fun ω ↦ A₁ * (blockTaperedRootGapAvg w A₁ σ a ω * (P a ω) ^ 2)) =
        fun ω ↦ ∑ i : ι, w i a * (σ i ω * (P a ω) ^ 2) := by
      funext ω; dsimp [blockTaperedRootGapAvg]
      have hm : A₁ * (A₁⁻¹ * ∑ i : ι, w i a * σ i ω) = ∑ i : ι, w i a * σ i ω := by
        field_simp [hA₁.ne']
      calc A₁ * ((A₁⁻¹ * ∑ i : ι, w i a * σ i ω) * (P a ω) ^ 2)
          = (A₁ * (A₁⁻¹ * ∑ i : ι, w i a * σ i ω)) * (P a ω) ^ 2 := by ring
        _ = (∑ i : ι, w i a * σ i ω) * (P a ω) ^ 2 := by rw [hm]
        _ = ∑ i : ι, w i a * (σ i ω * (P a ω) ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← gibbs_smul A₁ W _, hpt, gibbs_finset_sum Finset.univ hW
      (fun i _ ↦ obs_smul (w i a) (obs_mul (hσ_obs i) (obs_sq (hP_obs a))))]
    exact Finset.sum_congr rfl fun i _ ↦ (gibbs_smul (μ := μ) (w i a) W _).symm
  set t₀ : ℝ := A₁ * σ_bar / (n_cov : ℝ)
  have hquad_nn : 0 ≤ t₀ ^ 2 * U_sum -
      2 * t₀ * (A₁ * ∑ a : α,
        Measure.gibbs μ W (fun ω ↦ blockTaperedRootGapAvg w A₁ σ a ω * (P a ω) ^ 2)) + V_sum := by
    have hterm : ∀ i : ι, 0 ≤ t₀ ^ 2 * Measure.gibbs μ W (fun ω ↦ (Qσ i ω) ^ 2) -
        2 * t₀ * Measure.gibbs μ W (fun ω ↦ Qσ i ω * Hw i ω) +
        Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) := by
      intro i
      have hsq_nn := gibbs_nonneg (μ := μ) hW
        (obs_sq (obs_sub (obs_smul t₀ (hQσ_obs i)) (hHw_obs i))) fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (t₀ * Qσ i ω - Hw i ω) ^ 2) =
          fun ω ↦ (t₀ ^ 2 * (Qσ i ω) ^ 2 + (-2 * t₀) * (Qσ i ω * Hw i ω)) + (Hw i ω) ^ 2 := by
        funext _; ring
      rw [hexp,
        gibbs_add hW
          (obs_add (obs_smul (t₀ ^ 2) (obs_sq (hQσ_obs i)))
            (obs_smul (-2 * t₀) (obs_mul (hQσ_obs i) (hHw_obs i))))
          (obs_sq (hHw_obs i)),
        gibbs_add hW (obs_smul (t₀ ^ 2) (obs_sq (hQσ_obs i)))
          (obs_smul (-2 * t₀) (obs_mul (hQσ_obs i) (hHw_obs i))),
        gibbs_smul (t₀ ^ 2) W _, gibbs_smul (-2 * t₀) W _] at hsq_nn
      linarith
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hcross_tot] at hsum; linarith
  have hS_obs : ∀ a : α, Measure.Obs (blockTaperedRootGapAvg w A₁ σ a)
      (|A₁⁻¹| * ∑ i : ι, |w i a| * Kσ) := fun a ↦ by
    unfold blockTaperedRootGapAvg
    exact obs_smul _ (obs_finset_sum Finset.univ fun i _ ↦ obs_smul (w i a) (hσ_obs i))
  have hS_nn : ∀ (a : α) (ω : S → G), 0 ≤ blockTaperedRootGapAvg w A₁ σ a ω := fun a ω ↦
    mul_nonneg (inv_nonneg.mpr hA₁.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i a) (hσ_pos_nn i ω))
  have hR_meas : ∀ a : α,
      MeasurableSet {ω : S → G | blockTaperedRootGapAvg w A₁ σ a ω < σ_bar} :=
    fun a ↦ measurableSet_lt (hS_obs a).meas measurable_const
  set Rsum := ∑ a : α, Measure.gibbs μ W
    (fun ω ↦ if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0)
  have hS_sum : σ_bar * D - σ_bar * Rsum ≤
      ∑ a : α, Measure.gibbs μ W (fun ω ↦ blockTaperedRootGapAvg w A₁ σ a ω * (P a ω) ^ 2) := by
    rw [hD_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hPa2 := obs_sq (hP_obs a)
    have hind : Measure.Obs
        (fun ω ↦ if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0)
        ((Kg + Kg) * (Kg + Kg)) := by
      refine ⟨Measurable.ite (hR_meas a) hPa2.meas measurable_const, fun ω ↦ ?_⟩
      by_cases hc : blockTaperedRootGapAvg w A₁ σ a ω < σ_bar
      · simp only [hc, ↓reduceIte]; exact hPa2.bd ω
      · simp only [hc, ↓reduceIte, abs_zero]; exact hPa2.nonneg_K
    have hlhs := obs_sub (obs_smul σ_bar hPa2) (obs_smul σ_bar hind)
    have hrhs := obs_mul (hS_obs a) hPa2
    have hpt : ∀ ω : S → G,
        σ_bar * (P a ω) ^ 2 -
          σ_bar * (if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0) ≤
          blockTaperedRootGapAvg w A₁ σ a ω * (P a ω) ^ 2 := by
      intro ω
      by_cases hc : blockTaperedRootGapAvg w A₁ σ a ω < σ_bar
      · simp only [hc, ↓reduceIte, sub_self]; exact mul_nonneg (hS_nn a ω) (sq_nonneg _)
      · simp only [hc, ↓reduceIte, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hc) (sq_nonneg _)
    have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hrhs hlhs) fun ω ↦ sub_nonneg.mpr (hpt ω)
    rw [Measure.gibbs_sub (μ := μ) hW hrhs hlhs,
      Measure.gibbs_sub (μ := μ) hW (obs_smul σ_bar hPa2) (obs_smul σ_bar hind),
      gibbs_smul σ_bar W _, gibbs_smul σ_bar W _] at hnn
    dsimp [Ip]; simp_rw [← sq]; linarith
  have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; positivity
  have hlow_V : (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
      2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * Rsum ≤ V_sum := by
    have hm1 := mul_le_mul_of_nonneg_left hU_le (sq_nonneg t₀)
    have hm2 := mul_le_mul_of_nonneg_left hS_sum
      (mul_nonneg (mul_nonneg two_pos.le ht₀_nn) hA₁.le)
    have halg : 2 * t₀ * A₁ * (σ_bar * D - σ_bar * Rsum) - t₀ ^ 2 * ((n_cov : ℝ) * D) =
        (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
          2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * Rsum := by
      dsimp [t₀]; field_simp [hn_pos_r.ne']; ring
    linarith [hquad_nn, hm1, hm2, halg]
  have htot_sq : Measure.gibbs μ W (fun ω ↦ (∑ a : α, P a ω) ^ 2) =
      ∑ a : α, ∑ b : α, Ip a b := by
    have hpt : (fun ω ↦ (∑ a : α, P a ω) ^ 2) = fun ω ↦ ∑ a : α, ∑ b : α, P a ω * P b ω := by
      funext _; rw [sq, Finset.sum_mul_sum]
    rw [hpt, gibbs_finset_sum Finset.univ hW (fun a _ ↦ obs_finset_sum Finset.univ fun b _ ↦
      obs_mul (hP_obs a) (hP_obs b))]
    exact Finset.sum_congr rfl fun a _ ↦ gibbs_finset_sum Finset.univ hW fun b _ ↦
      obs_mul (hP_obs a) (hP_obs b)
  have hV_upper : V_sum ≤
      A₂ * Measure.gibbs μ W (fun ω ↦ (∑ a : α, P a ω) ^ 2) +
        A₂ * ε_tap * (D_blk : ℝ) * D := by
    have hV_exp : V_sum = ∑ a : α, ∑ b : α, (∑ i : ι, w i a * w i b) * Ip a b := by
      have heach : ∀ i : ι, Measure.gibbs μ W (fun ω ↦ (Hw i ω) ^ 2) =
          ∑ a : α, ∑ b : α, (w i a * w i b) * Ip a b := fun i ↦ by
        have hpt : (fun ω ↦ (Hw i ω) ^ 2) =
            fun ω ↦ ∑ a : α, ∑ b : α, (w i a * w i b) * (P a ω * P b ω) := by
          funext _; dsimp [Hw]; rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpt, gibbs_finset_sum Finset.univ hW (fun a _ ↦ obs_finset_sum Finset.univ fun b _ ↦
          obs_smul (w i a * w i b) (obs_mul (hP_obs a) (hP_obs b)))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [gibbs_finset_sum Finset.univ hW (fun b _ ↦
          obs_smul (w i a * w i b) (obs_mul (hP_obs a) (hP_obs b)))]
        exact Finset.sum_congr rfl fun b _ ↦ gibbs_smul (w i a * w i b) W _
      unfold V_sum; simp_rw [heach]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul Finset.univ _ (Ip a b)).symm
    have hw_gap : ∀ a b : α,
        A₂ - (∑ i : ι, w i a * w i b) = (1 / 2 : ℝ) * ∑ i : ι, (w i a - w i b) ^ 2 := by
      intro a b
      have hsq : (∑ i : ι, (w i a - w i b) ^ 2) =
          (∑ i : ι, (w i a) ^ 2) + (∑ i : ι, (w i b) ^ 2) - 2 * ∑ i : ι, w i a * w i b := by
        have hpt : ∀ i : ι, (w i a - w i b) ^ 2 =
            (w i a) ^ 2 + (w i b) ^ 2 - 2 * (w i a * w i b) := fun _ ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsq, hw_sum2 a, hw_sum2 b]; ring
    have hp_up : ∀ a b : α,
        (∑ i : ι, w i a * w i b) * Ip a b ≤
          A₂ * Ip a b +
            if a ≠ b ∧ ¬ NI_blk a b then A₂ * ε_tap * ((Ip a a + Ip b b) / 2) else 0 := by
      intro a b
      have hgnn : 0 ≤ A₂ - ∑ i : ι, w i a * w i b := by
        rw [hw_gap a b]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      by_cases hab : a = b
      · subst hab; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        simp_rw [← sq]; rw [hw_sum2 a]
      · by_cases hni : NI_blk a b
        · simp only [hni, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          nlinarith [hni_ip a b hab hni]
        · simp only [hab, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
          have hd : A₂ - (∑ i : ι, w i a * w i b) ≤ A₂ * ε_tap := by
            rw [hw_gap a b]; linarith [hw_diff a b hab hni]
          have hdnn : 0 ≤ (Ip a a + Ip b b) / 2 := by linarith [hIp_diag_nn a, hIp_diag_nn b]
          nlinarith [hIp_cs a b]
    have hrow : ∀ a : α, (∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) ≤
        (D_blk : ℝ) * Ip a a := by
      intro a; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn a)
      have hsub : (Finset.univ.filter fun b : α ↦ a ≠ b ∧ ¬ NI_blk a b) ⊆ N_blk a :=
        fun b hb ↦ hdeg_sub a b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card a)
    have hpen : (∑ a : α, ∑ b : α,
        if a ≠ b ∧ ¬ NI_blk a b then A₂ * ε_tap * ((Ip a a + Ip b b) / 2) else 0) ≤
        A₂ * ε_tap * (D_blk : ℝ) * D := by
      have hsp : (∑ a : α, ∑ b : α,
          if a ≠ b ∧ ¬ NI_blk a b then A₂ * ε_tap * ((Ip a a + Ip b b) / 2) else 0) =
          (A₂ * ε_tap / 2) * (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) +
          (A₂ * ε_tap / 2) * (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip b b else 0) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> ring
      have heq_ab : (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip b b else 0) =
          ∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hc : a ≠ b ∧ ¬ NI_blk a b
        · have hc' : b ≠ a ∧ ¬ NI_blk b a := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm b a h)⟩
          simp [hc, hc']
        · have hc' : ¬ (b ≠ a ∧ ¬ NI_blk b a) :=
            fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm a b h')⟩
          simp [hc, hc']
      have hsum_le : (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) ≤
          (D_blk : ℝ) * D := by
        calc (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0)
            ≤ ∑ a : α, (D_blk : ℝ) * Ip a a := Finset.sum_le_sum fun a _ ↦ hrow a
          _ = (D_blk : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
      have hcnn : 0 ≤ A₂ * ε_tap := mul_nonneg hA₂.le hε_nn
      rw [hsp, heq_ab]; nlinarith
    rw [hV_exp, htot_sq, Finset.mul_sum]
    have h1 : (∑ a : α, ∑ b : α, (∑ i : ι, w i a * w i b) * Ip a b) ≤
        (∑ a : α, ∑ b : α, A₂ * Ip a b) +
          ∑ a : α, ∑ b : α,
            if a ≠ b ∧ ¬ NI_blk a b then A₂ * ε_tap * ((Ip a a + Ip b b) / 2) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun b _ ↦ hp_up a b
    have h2 : (∑ a : α, ∑ b : α, A₂ * Ip a b) = ∑ a : α, A₂ * ∑ b : α, Ip a b :=
      Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum Finset.univ (Ip a) A₂).symm
    linarith
  set H2 := Measure.gibbs μ W (fun ω ↦ (∑ a : α, P a ω) ^ 2)
  have hlemK : (c_tap * σ_bar ^ 2 - ε_tap * (D_blk : ℝ)) * D -
      2 * c_tap * σ_bar ^ 2 * Rsum ≤ H2 := by
    have hm : A₂ * ((c_tap * σ_bar ^ 2 - ε_tap * (D_blk : ℝ)) * D -
        2 * c_tap * σ_bar ^ 2 * Rsum) ≤ A₂ * H2 := by
      have hrew : A₂ * ((c_tap * σ_bar ^ 2 - ε_tap * (D_blk : ℝ)) * D -
          2 * c_tap * σ_bar ^ 2 * Rsum) =
          (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * D -
            2 * (A₁ ^ 2 / (n_cov : ℝ)) * σ_bar ^ 2 * Rsum -
            A₂ * ε_tap * (D_blk : ℝ) * D := by
        dsimp [c_tap]; field_simp [hn_pos_r.ne', hA₂.ne']; ring
      linarith [hlow_V.trans hV_upper]
    exact le_of_mul_le_mul_left hm hA₂
  have hbad_each : ∀ a : α,
      θ * Measure.gibbs μ W
        (fun ω ↦ if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0) ≤
        blockDirichlet μ W E_op (P a) +
          v * Measure.gibbs μ W (fun ω ↦ (P a ω) ^ 2) := by
    intro a
    have hVa_obs : Measure.Obs (V a) M_v := ⟨(hV a).meas, (hV a).abs_le⟩
    have hinv_a : Measure.Obs (fun ω ↦ (V a ω)⁻¹) m_v⁻¹ := by
      refine ⟨(hV a).meas.inv, fun ω ↦ ?_⟩
      rw [abs_of_pos (inv_pos.mpr ((hV a).pos ω))]; exact inv_anti₀ (hV a).mpos ((hV a).lo ω)
    have hHV_obs : Measure.Obs (fun ω ↦ ∑ b : α, (V a ω - E_op b (V a) ω))
        (∑ _b : α, (M_v + M_v)) :=
      obs_finset_sum Finset.univ fun b _ ↦ obs_sub hVa_obs (hE.obs b hVa_obs)
    have hPa := hP_obs a
    have hrat_obs : Measure.Obs
        (fun ω ↦ ((∑ b : α, (V a ω - E_op b (V a) ω)) / V a ω) * (P a ω) ^ 2)
        (((∑ _b : α, (M_v + M_v)) * m_v⁻¹) * ((Kg + Kg) * (Kg + Kg))) := by
      have hpt : (fun ω ↦ ((∑ b : α, (V a ω - E_op b (V a) ω)) / V a ω) * (P a ω) ^ 2) =
          fun ω ↦ ((∑ b : α, (V a ω - E_op b (V a) ω)) * (V a ω)⁻¹) * (P a ω) ^ 2 := by
        funext _; ring
      rw [hpt]; exact obs_mul (obs_mul hHV_obs hinv_a) (obs_sq hPa)
    have hind : Measure.Obs
        (fun ω ↦ if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0)
        ((Kg + Kg) * (Kg + Kg)) := by
      refine ⟨Measurable.ite (hR_meas a) (obs_sq hPa).meas measurable_const, fun ω ↦ ?_⟩
      by_cases hc : blockTaperedRootGapAvg w A₁ σ a ω < σ_bar
      · simp only [hc, ↓reduceIte]; exact (obs_sq hPa).bd ω
      · simp only [hc, ↓reduceIte, abs_zero]; exact (obs_sq hPa).nonneg_K
    have hlow_obs := obs_sub (obs_smul (θ + v) hind) (obs_smul v (obs_sq hPa))
    have hpt : ∀ ω : S → G,
        (θ + v) * (if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0) -
          v * (P a ω) ^ 2 ≤
          ((∑ b : α, (V a ω - E_op b (V a) ω)) / V a ω) * (P a ω) ^ 2 := by
      intro ω
      have hVp := (hV a).pos ω
      by_cases hc : blockTaperedRootGapAvg w A₁ σ a ω < σ_bar
      · simp only [hc, ↓reduceIte]
        have h1 : θ ≤ (∑ b : α, (V a ω - E_op b (V a) ω)) / V a ω :=
          (le_div_iff₀ hVp).mpr (hdrift_R a ω hc)
        have heq : (θ + v) * (P a ω) ^ 2 - v * (P a ω) ^ 2 = θ * (P a ω) ^ 2 := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      · simp only [hc, ↓reduceIte, mul_zero, zero_sub]
        have h1 : -v ≤ (∑ b : α, (V a ω - E_op b (V a) ω)) / V a ω :=
          (le_div_iff₀ hVp).mpr (hdrift_all a ω)
        have heq : -(v * (P a ω) ^ 2) = (-v) * (P a ω) ^ 2 := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hnn := gibbs_nonneg (μ := μ) hW (obs_sub hrat_obs hlow_obs)
      fun ω ↦ sub_nonneg.mpr (hpt ω)
    rw [Measure.gibbs_sub (μ := μ) hW hrat_obs hlow_obs,
      Measure.gibbs_sub (μ := μ) hW (obs_smul (θ + v) hind) (obs_smul v (obs_sq hPa)),
      gibbs_smul (θ + v) W _, gibbs_smul v W _] at hnn
    have hlemE := block_lyapunov_drift_dirichlet_lower μ hW (hV a) hE hPa
    have hind_nn := gibbs_nonneg (μ := μ) hW hind fun _ ↦ by split_ifs <;> positivity
    nlinarith [hv_nn, hind_nn, hlemE, hnn]
  have hsum_fluct : (∑ a : α, blockDirichlet μ W E_op (P a)) ≤ H2 + 2 * (D_blk : ℝ) * D := by
    have hQp_le_diag : ∀ a b : α, Qp a b ≤ Ip a a := fun a b ↦ by
      have hfl := (hP_sq_eq b (hP_obs a)).1
      have hce_nn := gibbs_nonneg (μ := μ) hW (obs_sq (hE.obs b (hP_obs a))) fun _ ↦ sq_nonneg _
      dsimp [Qp, Ip]; simp_rw [← sq]; linarith
    have hQp_self : ∀ a : α, Qp a a = Ip a a := fun a ↦ by
      dsimp [Qp, Ip, P]; rw [hP_idem a hg]; simp_rw [sq]
    have hp_le : ∀ a b : α,
        Qp a b ≤ Ip a b +
          if a ≠ b ∧ ¬ NI_blk a b then Ip a a + (Ip a a + Ip b b) / 2 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [hQp_self a]
      · by_cases hni : NI_blk a b
        · simp [hab, hni, hQp_ni a b hab hni]
        · simp only [hab, ne_eq, not_false_eq_true, hni, and_self, ↓reduceIte]
          linarith [hQp_le_diag a b, hIp_cs a b]
    have hrow : ∀ a : α, (∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) ≤
        (D_blk : ℝ) * Ip a a := by
      intro a; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hIp_diag_nn a)
      have hsub : (Finset.univ.filter fun b : α ↦ a ≠ b ∧ ¬ NI_blk a b) ⊆ N_blk a :=
        fun b hb ↦ hdeg_sub a b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans (hdeg_card a)
    have hpen : (∑ a : α, ∑ b : α,
        if a ≠ b ∧ ¬ NI_blk a b then Ip a a + (Ip a a + Ip b b) / 2 else 0) ≤
        2 * (D_blk : ℝ) * D := by
      have hsp : (∑ a : α, ∑ b : α,
          if a ≠ b ∧ ¬ NI_blk a b then Ip a a + (Ip a a + Ip b b) / 2 else 0) =
          (3 / 2 : ℝ) * (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) +
          (1 / 2 : ℝ) * (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip b b else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> ring
      have heq_ab : (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip b b else 0) =
          ∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hc : a ≠ b ∧ ¬ NI_blk a b
        · have hc' : b ≠ a ∧ ¬ NI_blk b a := ⟨hc.1.symm, fun h ↦ hc.2 (hni_symm b a h)⟩
          simp [hc, hc']
        · have hc' : ¬ (b ≠ a ∧ ¬ NI_blk b a) :=
            fun h ↦ hc ⟨h.1.symm, fun h' ↦ h.2 (hni_symm a b h')⟩
          simp [hc, hc']
      have hsum_le : (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0) ≤
          (D_blk : ℝ) * D := by
        calc (∑ a : α, ∑ b : α, if a ≠ b ∧ ¬ NI_blk a b then Ip a a else 0)
            ≤ ∑ a : α, (D_blk : ℝ) * Ip a a := Finset.sum_le_sum fun a _ ↦ hrow a
          _ = (D_blk : ℝ) * D := by rw [← Finset.mul_sum, ← hD_eq]
      rw [hsp, heq_ab]; linarith
    have hlhs_eq : (∑ a : α, blockDirichlet μ W E_op (P a)) = ∑ a : α, ∑ b : α, Qp a b := rfl
    rw [hlhs_eq]
    have hH2_eq : H2 = ∑ a : α, ∑ b : α, Ip a b := htot_sq
    rw [hH2_eq]
    have hsum_p : (∑ a : α, ∑ b : α, Qp a b) ≤
        (∑ a : α, ∑ b : α, Ip a b) +
          ∑ a : α, ∑ b : α,
            if a ≠ b ∧ ¬ NI_blk a b then Ip a a + (Ip a a + Ip b b) / 2 else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun b _ ↦ hp_le a b
    linarith
  have hbad_sum : θ * Rsum ≤ H2 + (2 * (D_blk : ℝ) + v) * D := by
    have h1 : θ * Rsum ≤ (∑ a : α, blockDirichlet μ W E_op (P a)) + v * D := by
      dsimp [Rsum]; rw [Finset.mul_sum]
      calc (∑ a : α, θ * Measure.gibbs μ W
            (fun ω ↦ if blockTaperedRootGapAvg w A₁ σ a ω < σ_bar then (P a ω) ^ 2 else 0))
          ≤ ∑ a : α, (blockDirichlet μ W E_op (P a) +
              v * Measure.gibbs μ W (fun ω ↦ (P a ω) ^ 2)) :=
            Finset.sum_le_sum fun a _ ↦ hbad_each a
        _ = (∑ a : α, blockDirichlet μ W E_op (P a)) + v * D := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    linarith
  have hden_pos : 0 < 1 + 2 * c_tap * σ_bar ^ 2 / θ := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hm_bad := mul_le_mul_of_nonneg_left hbad_sum
    (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hc_pos.le) (sq_nonneg σ_bar)) hθ_pos.le)
  have hrew1 : (2 * c_tap * σ_bar ^ 2 / θ) * (θ * Rsum) = 2 * c_tap * σ_bar ^ 2 * Rsum := by
    field_simp [hθ_pos.ne']
  rw [hrew1] at hm_bad
  have hrew2 : (c_tap * σ_bar ^ 2 * (1 - (4 * (D_blk : ℝ) + 2 * v) / θ) -
      ε_tap * (D_blk : ℝ)) * D =
      (c_tap * σ_bar ^ 2 - ε_tap * (D_blk : ℝ)) * D -
        (2 * c_tap * σ_bar ^ 2 / θ) * ((2 * (D_blk : ℝ) + v) * D) := by
    field_simp [hθ_pos.ne']; ring
  have hrew3 : H2 * (1 + 2 * c_tap * σ_bar ^ 2 / θ) =
      H2 + (2 * c_tap * σ_bar ^ 2 / θ) * H2 := by ring
  change ((c_tap * σ_bar ^ 2 * (1 - (4 * (D_blk : ℝ) + 2 * v) / θ) - ε_tap * (D_blk : ℝ)) * D) ≤
    H2 * (1 + 2 * c_tap * σ_bar ^ 2 / θ)
  rw [hrew2, hrew3]
  linarith

/-- Explicit 2-spin `ℤ₂` (`Fin 2 → Bool`) energy exhibiting `ΥΠΕΡΑΓΩΓΗ H-5`'s local glass:
    `E(true, true) = 0`, `E(false, false) = 1`, `E(true, false) = E(false, true) = 3`. -/
def hyperagogeGlassWeight2 (β : ℝ) (ω : Fin 2 → Bool) : ℝ :=
  if ω 0 = true ∧ ω 1 = true then 1
  else if ω 0 = false ∧ ω 1 = false then Real.exp (-β)
  else Real.exp (-3 * β)

/-- **TTCD3f (`hyperagoge_glass_single_vs_pair_escape`):**
    Single-site heat-bath transition out of `(false, false)` is `1 / (e^{2β} + 1) < e^{-2β}`,
    while radius-2 pair resampling hits `(true, true)` with probability
    `1 / (1 + e^{-β} + 2 e^{-3β}) > 1 / 4`. -/
theorem hyperagoge_glass_single_vs_pair_escape {β : ℝ} (hβ : 0 < β) :
    let W := hyperagogeGlassWeight2 β
    let ω_glass : Fin 2 → Bool := fun _ ↦ false
    let ω_ground : Fin 2 → Bool := fun _ ↦ true
    (∀ s : Fin 2,
      W (Function.update ω_glass s true) /
        (W (Function.update ω_glass s true) + W (Function.update ω_glass s false)) =
        1 / (Real.exp (2 * β) + 1) ∧
      1 / (Real.exp (2 * β) + 1) < Real.exp (-2 * β)) ∧
    (W ω_ground / (∑ ω : Fin 2 → Bool, W ω) =
        1 / (1 + Real.exp (-β) + 2 * Real.exp (-3 * β)) ∧
      (1 / 4 : ℝ) < W ω_ground / (∑ ω : Fin 2 → Bool, W ω)) := by
  dsimp only
  set W := hyperagogeGlassWeight2 β
  let ω_glass : Fin 2 → Bool := fun _ ↦ false
  let ω_ground : Fin 2 → Bool := fun _ ↦ true
  have he_m1_lt1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he_m3_lt1 : Real.exp (-3 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨fun s ↦ ?_, ?_⟩
  · have hupd_f : Function.update ω_glass s false = ω_glass := by
      funext i; by_cases hi : i = s <;> simp [hi, ω_glass]
    have hWf : W (Function.update ω_glass s false) = Real.exp (-β) := by
      rw [hupd_f]; simp [W, hyperagogeGlassWeight2, ω_glass]
    have hWt : W (Function.update ω_glass s true) = Real.exp (-3 * β) := by
      fin_cases s <;> simp [W, hyperagogeGlassWeight2, ω_glass]
    rw [hWt, hWf]
    have hden_pos : 0 < Real.exp (-3 * β) + Real.exp (-β) := by positivity
    have hden2_pos : 0 < Real.exp (2 * β) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · rw [div_eq_div_iff hden_pos.ne' hden2_pos.ne', one_mul]
      calc Real.exp (-3 * β) * (Real.exp (2 * β) + 1)
          = Real.exp (-3 * β) * Real.exp (2 * β) + Real.exp (-3 * β) := by ring
        _ = Real.exp (-3 * β + 2 * β) + Real.exp (-3 * β) := by rw [← Real.exp_add]
        _ = Real.exp (-3 * β) + Real.exp (-β) := by
            have hb : -3 * β + 2 * β = -β := by ring
            rw [hb, add_comm]
    · rw [div_lt_iff₀ hden2_pos]
      have hprod : Real.exp (-2 * β) * Real.exp (2 * β) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hm2_pos : 0 < Real.exp (-2 * β) := Real.exp_pos _
      linarith
  · have hWg : W ω_ground = 1 := by simp [W, hyperagogeGlassWeight2, ω_ground]
    have hsum : (∑ ω : Fin 2 → Bool, W ω) =
        1 + Real.exp (-β) + 2 * Real.exp (-3 * β) := by
      let mk2 : Bool → Bool → Fin 2 → Bool := fun a b i ↦ if i = 0 then a else b
      let heqv : (Bool × Bool) ≃ (Fin 2 → Bool) :=
        { toFun := fun p ↦ mk2 p.1 p.2
          invFun := fun ω ↦ (ω 0, ω 1)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ω ↦ by funext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp heqv, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      dsimp [heqv, mk2, W, hyperagogeGlassWeight2]
      norm_num; ring
    rw [hWg, hsum]
    have hden_pos : 0 < 1 + Real.exp (-β) + 2 * Real.exp (-3 * β) := by positivity
    refine ⟨rfl, ?_⟩
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
    linarith

/-! ### `ΑΚΡΩΡΕΙΑ` Coarea-Hinged Drift, `ΦΘΙΣΙΣ` Farkas Ceiling, `(G10)`, & `F3`/`F4` Fence -/

/-- Continuous coarea-hinged Lyapunov weight `V_b(ω) = exp(η * max 0 (F_exc ω - F₁))`. -/
def coareaHingedWeight {S G : Type*} (η F₁ : ℝ) (F_exc : (S → G) → ℝ) (ω : S → G) : ℝ :=
  Real.exp (η * max 0 (F_exc ω - F₁))

/-- **TTCD3g (`coarea_hinged_lyapunov_drift` — `ΑΚΡΩΡΕΙΑ` Continuous Coarea-Hinged Drift):**
    Eliminates step-count plateaus (`max 0 (u - δ) - max 0 (u' - δ) = u - u' > 0` for `δ < u' < u`),
    vanishes identically in the cold bulk (`F_exc ω + Δ_F ≤ F₁`), and proves global entry +
    rough-interior escape bounds on `L²(gibbs μ W)`. -/
theorem coarea_hinged_lyapunov_drift
    {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    {η F₁ F_max Δ_F δ_drop p_up q_down : ℝ}
    (hη : 0 ≤ η) (_hF₁ : 0 ≤ F₁) (hΔ : 0 ≤ Δ_F) (hδ_pos : 0 < δ_drop)
    (_hp_nn : 0 ≤ p_up) (hq_nn : 0 ≤ q_down)
    {m_rep : ℕ}
    (F_exc : (S → G) → ℝ) (hF_meas : Measurable F_exc)
    (hF_nn : ∀ ω : S → G, 0 ≤ F_exc ω) (hF_max : ∀ ω : S → G, F_exc ω ≤ F_max)
    (S_loc : Finset S)
    (hF_inv : ∀ s ∉ S_loc, ∀ (ω : S → G) (x : G), F_exc (Function.update ω s x) = F_exc ω)
    (hF_step : ∀ s ∈ S_loc, ∀ (ω : S → G) (x : G),
      F_exc (Function.update ω s x) ≤ F_exc ω + Δ_F)
    (hp_up : ∀ s ∈ S_loc, ∀ ω : S → G,
      (∫ x, Measure.cond μ W s ω x *
        (if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0) ∂μ) ≤ p_up) :
    let V := coareaHingedWeight η F₁ F_exc
    (∀ {δ u' u : ℝ}, δ < u' → u' < u →
      ((if δ ≤ u then (1 : ℝ) else 0) - (if δ ≤ u' then (1 : ℝ) else 0) = 0) ∧
      max 0 (u - δ) - max 0 (u' - δ) = u - u' ∧
      0 < max 0 (u - δ) - max 0 (u' - δ)) ∧
    Measure.Weight V 1 (Real.exp (η * F_max)) ∧
    (∀ (ω : S → G) (s : S), s ∈ S_loc → F_exc ω + Δ_F ≤ F₁ →
      V ω - Measure.condExp μ W s V ω = 0) ∧
    (∀ ω : S → G,
      -((S_loc.card : ℝ) * (Real.exp (η * Δ_F) - 1) * p_up) * V ω ≤
        ∑ s : S, (V ω - Measure.condExp μ W s V ω)) ∧
    (∀ (ω : S → G) (S_rep : Finset S),
      F₁ + δ_drop ≤ F_exc ω → S_rep ⊆ S_loc → m_rep ≤ S_rep.card →
      (∀ s ∈ S_rep, q_down ≤ ∫ x, Measure.cond μ W s ω x *
        (if F_exc (Function.update ω s x) + δ_drop ≤ F_exc ω then (1 : ℝ) else 0) ∂μ) →
      ((m_rep : ℝ) * (1 - Real.exp (-η * δ_drop)) * q_down -
        (S_loc.card : ℝ) * (Real.exp (η * Δ_F) - 1) * p_up) * V ω ≤
        ∑ s : S, (V ω - Measure.condExp μ W s V ω)) := by
  classical
  dsimp only
  have hplat : ∀ {δ u' u : ℝ}, δ < u' → u' < u →
      ((if δ ≤ u then (1 : ℝ) else 0) - (if δ ≤ u' then (1 : ℝ) else 0) = 0) ∧
      max 0 (u - δ) - max 0 (u' - δ) = u - u' ∧
      0 < max 0 (u - δ) - max 0 (u' - δ) := by
    intro δ u' u h1 h2
    have hdu : δ ≤ u := (h1.trans h2).le
    have hdu' : δ ≤ u' := h1.le
    simp only [hdu, hdu', ↓reduceIte, sub_self, true_and]
    rw [max_eq_right (sub_nonneg.mpr hdu), max_eq_right (sub_nonneg.mpr hdu')]
    exact ⟨by ring, by linarith⟩
  set V := coareaHingedWeight η F₁ F_exc
  have hV_meas : Measurable V :=
    Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.max (hF_meas.sub measurable_const)))
  have hFmax_nn : 0 ≤ F_max :=
    (hF_nn (fun _ ↦ ‹Nonempty G›.some)).trans (hF_max _)
  have hV_wt : Measure.Weight V 1 (Real.exp (η * F_max)) := by
    refine ⟨hV_meas, zero_lt_one, fun _ ↦ ?_, fun ω ↦ ?_⟩
    · dsimp [V, coareaHingedWeight]
      exact Real.one_le_exp (mul_nonneg hη (le_max_left 0 _))
    · dsimp [V, coareaHingedWeight]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (max_le hFmax_nn (by linarith [hF_max ω])) hη
  have hV_obs : Measure.Obs V (Real.exp (η * F_max)) := ⟨hV_wt.meas, hV_wt.abs_le⟩
  have hinv_zero : ∀ (ω : S → G) (s : S), s ∉ S_loc →
      V ω - Measure.condExp μ W s V ω = 0 := by
    intro ω s hs; unfold Measure.condExp
    have hpt : (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) =
        fun x ↦ Measure.cond μ W s ω x * V ω := by
      funext x; dsimp [V, coareaHingedWeight]; rw [hF_inv s hs ω x]
    rw [hpt, MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul,
      sub_self]
  have hcold_zero : ∀ (ω : S → G) (s : S), s ∈ S_loc → F_exc ω + Δ_F ≤ F₁ →
      V ω - Measure.condExp μ W s V ω = 0 := by
    intro ω s hs hle
    have hVω : V ω = 1 := by
      dsimp [V, coareaHingedWeight]; rw [max_eq_left (by linarith), mul_zero, Real.exp_zero]
    unfold Measure.condExp
    have hpt : (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) =
        fun x ↦ Measure.cond μ W s ω x * 1 := by
      funext x
      have hx_le : F_exc (Function.update ω s x) ≤ F₁ := (hF_step s hs ω x).trans hle
      dsimp [V, coareaHingedWeight]; rw [max_eq_left (by linarith), mul_zero, Real.exp_zero]
    rw [hVω, hpt, MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω,
      one_mul, sub_self]
  set C_up : ℝ := Real.exp (η * Δ_F) - 1
  have hCup_nn : 0 ≤ C_up := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hη hΔ))
  set C_dn : ℝ := 1 - Real.exp (-η * δ_drop)
  have hCdn_nn : 0 ≤ C_dn := by
    dsimp [C_dn]; have hneg : -η * δ_drop ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.mpr hneg]
  have hdiff_repr : ∀ (ω : S → G) (s : S),
      V ω - Measure.condExp μ W s V ω =
        ∫ x, Measure.cond μ W s ω x * (V ω - V (Function.update ω s x)) ∂μ := by
    intro ω s; unfold Measure.condExp
    have h1 : V ω = ∫ x, Measure.cond μ W s ω x * V ω ∂μ := by
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    have hi1 := (Measure.cond_integrable (μ := μ) hW s ω).mul_const (V ω)
    have hi2 : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
        (hV_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hV_obs.bd _)
    conv_lhs => rw [h1]
    rw [← MeasureTheory.integral_sub hi1 hi2]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hup_meas : ∀ (ω : S → G) (s : S),
      Measurable (fun x : G ↦ if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0) :=
    fun ω s ↦ Measurable.ite
      (measurableSet_lt measurable_const (hF_meas.comp (Measure.measurable_update_spin ω s)))
      measurable_const measurable_const
  have hdn_meas : ∀ (ω : S → G) (s : S),
      Measurable (fun x : G ↦
        if F_exc (Function.update ω s x) + δ_drop ≤ F_exc ω then (1 : ℝ) else 0) :=
    fun ω s ↦ Measurable.ite
      (measurableSet_le
        ((hF_meas.comp (Measure.measurable_update_spin ω s)).add measurable_const) measurable_const)
      measurable_const measurable_const
  have hlink_all : ∀ (ω : S → G) (s : S), s ∈ S_loc →
      -(C_up * p_up * V ω) ≤ V ω - Measure.condExp μ W s V ω := by
    intro ω s hs
    rw [hdiff_repr ω s]
    have hi_diff : Integrable
        (fun x ↦ Measure.cond μ W s ω x * (V ω - V (Function.update ω s x))) μ := by
      have hi1 := (Measure.cond_integrable (μ := μ) hW s ω).mul_const (V ω)
      have hi2 : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
          (hV_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hV_obs.bd _)
      exact (hi1.sub hi2).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring)
    have hi_ind : Integrable
        (fun x ↦ Measure.cond μ W s ω x *
          (if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd (hup_meas ω s).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦
          show ‖if F_exc ω < F_exc (Function.update ω s _) then (1 : ℝ) else 0‖ ≤ (1 : ℝ) by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hpt : ∀ x : G,
        (-C_up * V ω) * (Measure.cond μ W s ω x *
          (if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0)) ≤
          Measure.cond μ W s ω x * (V ω - V (Function.update ω s x)) := by
      intro x
      have hc_nn := Measure.cond_nonneg (μ := μ) hW s ω x
      by_cases hlt : F_exc ω < F_exc (Function.update ω s x)
      · simp only [hlt, ↓reduceIte, mul_one]
        have hst := hF_step s hs ω x
        have hmax_le : max 0 (F_exc (Function.update ω s x) - F₁) ≤
            max 0 (F_exc ω - F₁) + Δ_F :=
          max_le (by linarith [le_max_left 0 (F_exc ω - F₁)])
            (by linarith [le_max_right 0 (F_exc ω - F₁)])
        have hVx_le : V (Function.update ω s x) ≤ Real.exp (η * Δ_F) * V ω := by
          dsimp [V, coareaHingedWeight]; rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hv_ge : -C_up * V ω ≤ V ω - V (Function.update ω s x) := by dsimp [C_up]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hv_ge hc_nn]
      · simp only [hlt, ↓reduceIte, mul_zero]
        have hle_F : F_exc (Function.update ω s x) ≤ F_exc ω := not_lt.mp hlt
        have hVx_le : V (Function.update ω s x) ≤ V ω := by
          dsimp [V, coareaHingedWeight]; apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hη
        exact mul_nonneg hc_nn (sub_nonneg.mpr hVx_le)
    have hm := MeasureTheory.integral_mono (hi_ind.const_mul (-C_up * V ω)) hi_diff hpt
    rw [MeasureTheory.integral_const_mul] at hm
    have hp := mul_le_mul_of_nonneg_right (hp_up s hs ω) (mul_nonneg hCup_nn (hV_wt.pos ω).le)
    nlinarith
  have hsum_split : ∀ ω : S → G,
      (∑ s : S, (V ω - Measure.condExp μ W s V ω)) =
        ∑ s ∈ S_loc, (V ω - Measure.condExp μ W s V ω) := fun ω ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ S_loc)]
    intro s _ hs; exact hinv_zero ω s hs
  have hall_bd : ∀ ω : S → G,
      -((S_loc.card : ℝ) * C_up * p_up) * V ω ≤
        ∑ s : S, (V ω - Measure.condExp μ W s V ω) := by
    intro ω; rw [hsum_split ω]
    calc -((S_loc.card : ℝ) * C_up * p_up) * V ω
        = ∑ _s ∈ S_loc, -(C_up * p_up * V ω) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ S_loc, (V ω - Measure.condExp μ W s V ω) :=
          Finset.sum_le_sum fun s hs ↦ hlink_all ω s hs
  refine ⟨hplat, hV_wt, hcold_zero, hall_bd, fun ω S_rep hF_hi hsub hcard hrep ↦ ?_⟩
  have hlink_rep : ∀ s ∈ S_rep,
      (C_dn * q_down - C_up * p_up) * V ω ≤ V ω - Measure.condExp μ W s V ω := by
    intro s hs_rep
    have hs_loc : s ∈ S_loc := hsub hs_rep
    rw [hdiff_repr ω s]
    have hi_diff : Integrable
        (fun x ↦ Measure.cond μ W s ω x * (V ω - V (Function.update ω s x))) μ := by
      have hi1 := (Measure.cond_integrable (μ := μ) hW s ω).mul_const (V ω)
      have hi2 : Integrable (fun x ↦ Measure.cond μ W s ω x * V (Function.update ω s x)) μ :=
        (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
          (hV_obs.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hV_obs.bd _)
      exact (hi1.sub hi2).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring)
    have hi_up : Integrable
        (fun x ↦ Measure.cond μ W s ω x *
          (if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd (hup_meas ω s).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦
          show ‖if F_exc ω < F_exc (Function.update ω s _) then (1 : ℝ) else 0‖ ≤ (1 : ℝ) by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hi_dn : Integrable
        (fun x ↦ Measure.cond μ W s ω x *
          (if F_exc (Function.update ω s x) + δ_drop ≤ F_exc ω then (1 : ℝ) else 0)) μ :=
      (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd (hdn_meas ω s).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦
          show ‖if F_exc (Function.update ω s _) + δ_drop ≤ F_exc ω then (1 : ℝ) else 0‖ ≤ (1 : ℝ)
            by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hpt : ∀ x : G,
        (C_dn * V ω) * (Measure.cond μ W s ω x *
          (if F_exc (Function.update ω s x) + δ_drop ≤ F_exc ω then (1 : ℝ) else 0)) -
        (C_up * V ω) * (Measure.cond μ W s ω x *
          (if F_exc ω < F_exc (Function.update ω s x) then (1 : ℝ) else 0)) ≤
          Measure.cond μ W s ω x * (V ω - V (Function.update ω s x)) := by
      intro x
      have hc_nn := Measure.cond_nonneg (μ := μ) hW s ω x
      by_cases hdn : F_exc (Function.update ω s x) + δ_drop ≤ F_exc ω
      · have hnot_up : ¬ (F_exc ω < F_exc (Function.update ω s x)) := by linarith
        simp only [hdn, hnot_up, ↓reduceIte, mul_one, mul_zero, sub_zero]
        have hmax_ω : max 0 (F_exc ω - F₁) = F_exc ω - F₁ := max_eq_right (by linarith)
        have hmax_x : max 0 (F_exc (Function.update ω s x) - F₁) ≤ (F_exc ω - F₁) - δ_drop :=
          max_le (by linarith) (by linarith)
        have hVx_le : V (Function.update ω s x) ≤ Real.exp (-η * δ_drop) * V ω := by
          dsimp [V, coareaHingedWeight]; rw [hmax_ω, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hv_ge : C_dn * V ω ≤ V ω - V (Function.update ω s x) := by dsimp [C_dn]; linarith
        nlinarith
      · simp only [hdn, ↓reduceIte, mul_zero, zero_sub]
        by_cases hup : F_exc ω < F_exc (Function.update ω s x)
        · simp only [hup, ↓reduceIte, mul_one]
          have hst := hF_step s hs_loc ω x
          have hmax_le : max 0 (F_exc (Function.update ω s x) - F₁) ≤
              max 0 (F_exc ω - F₁) + Δ_F :=
            max_le (by linarith [le_max_left 0 (F_exc ω - F₁)])
              (by linarith [le_max_right 0 (F_exc ω - F₁)])
          have hVx_le : V (Function.update ω s x) ≤ Real.exp (η * Δ_F) * V ω := by
            dsimp [V, coareaHingedWeight]; rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have hv_ge : -C_up * V ω ≤ V ω - V (Function.update ω s x) := by dsimp [C_up]; linarith
          nlinarith
        · simp only [hup, ↓reduceIte, mul_zero, neg_zero]
          have hle_F : F_exc (Function.update ω s x) ≤ F_exc ω := not_lt.mp hup
          have hVx_le : V (Function.update ω s x) ≤ V ω := by
            dsimp [V, coareaHingedWeight]; apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) hη
          exact mul_nonneg hc_nn (sub_nonneg.mpr hVx_le)
    have hm := MeasureTheory.integral_mono
      ((hi_dn.const_mul (C_dn * V ω)).sub (hi_up.const_mul (C_up * V ω))) hi_diff hpt
    simp only [Pi.sub_apply] at hm
    rw [MeasureTheory.integral_sub (hi_dn.const_mul _) (hi_up.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    have hq_m := mul_le_mul_of_nonneg_left (hrep s hs_rep) (mul_nonneg hCdn_nn (hV_wt.pos ω).le)
    have hp_m := mul_le_mul_of_nonneg_left (hp_up s hs_loc ω) (mul_nonneg hCup_nn (hV_wt.pos ω).le)
    nlinarith
  rw [hsum_split ω, ← Finset.sum_sdiff hsub]
  have hs1 : (S_rep.card : ℝ) * ((C_dn * q_down - C_up * p_up) * V ω) ≤
      ∑ s ∈ S_rep, (V ω - Measure.condExp μ W s V ω) := by
    calc (S_rep.card : ℝ) * ((C_dn * q_down - C_up * p_up) * V ω)
        = ∑ _s ∈ S_rep, (C_dn * q_down - C_up * p_up) * V ω := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ S_rep, (V ω - Measure.condExp μ W s V ω) :=
          Finset.sum_le_sum fun s hs ↦ hlink_rep s hs
  have hs2 : ((S_loc \ S_rep).card : ℝ) * (-(C_up * p_up * V ω)) ≤
      ∑ s ∈ S_loc \ S_rep, (V ω - Measure.condExp μ W s V ω) := by
    calc ((S_loc \ S_rep).card : ℝ) * (-(C_up * p_up * V ω))
        = ∑ _s ∈ S_loc \ S_rep, -(C_up * p_up * V ω) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ S_loc \ S_rep, (V ω - Measure.condExp μ W s V ω) :=
          Finset.sum_le_sum fun s hs ↦ hlink_all ω s (Finset.sdiff_subset hs)
  have hcard_add : ((S_loc \ S_rep).card : ℝ) + (S_rep.card : ℝ) = (S_loc.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hm_card : (m_rep : ℝ) ≤ (S_rep.card : ℝ) := by exact_mod_cast hcard
  have hm_dn : (m_rep : ℝ) * C_dn * q_down * V ω ≤ (S_rep.card : ℝ) * C_dn * q_down * V ω := by
    have hnn : 0 ≤ C_dn * q_down * V ω :=
      mul_nonneg (mul_nonneg hCdn_nn hq_nn) (hV_wt.pos ω).le
    nlinarith
  have hlin_comb : ((S_loc \ S_rep).card : ℝ) * (-(C_up * p_up * V ω)) +
      (S_rep.card : ℝ) * ((C_dn * q_down - C_up * p_up) * V ω) =
      (S_rep.card : ℝ) * C_dn * q_down * V ω -
        (S_loc.card : ℝ) * C_up * p_up * V ω := by
    rw [← hcard_add]; ring
  have hgoal_rew : ((m_rep : ℝ) * C_dn * q_down - (S_loc.card : ℝ) * C_up * p_up) * V ω =
      (m_rep : ℝ) * C_dn * q_down * V ω - (S_loc.card : ℝ) * C_up * p_up * V ω := by ring
  linarith

/-- **TTCD3h (`phthisis_farkas_metastable_drift_ceiling` — `ΦΘΙΣΙΣ` Farkas Ceiling):**
    `θ * V_min ≤ V_max * ‖μ_sub - μ_sub P‖₁` for every metastable distribution `μ_sub` on `R`. -/
theorem phthisis_farkas_metastable_drift_ceiling
    {Ω : Type*} [Fintype Ω]
    (R : Set Ω) (P : Ω → Ω → ℝ) (V μ_sub : Ω → ℝ)
    {V_min V_max θ : ℝ}
    (hV_min_pos : 0 < V_min)
    (hV_lo : ∀ x : Ω, V_min ≤ V x) (hV_hi : ∀ x : Ω, V x ≤ V_max)
    (hμ_nn : ∀ x : Ω, 0 ≤ μ_sub x)
    (hμ_sum : (∑ x : Ω, μ_sub x) = 1)
    (hμ_supp : ∀ x : Ω, x ∉ R → μ_sub x = 0)
    (hdrift_R : ∀ x ∈ R, θ * V x ≤ V x - ∑ y : Ω, P x y * V y) :
    θ * V_min ≤ V_max * ∑ y : Ω, |μ_sub y - ∑ x : Ω, μ_sub x * P x y| := by
  have hV_pos : ∀ x : Ω, 0 < V x := fun x ↦ lt_of_lt_of_le hV_min_pos (hV_lo x)
  have hne : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : (∑ x : Ω, μ_sub x) = 0 := Finset.sum_eq_zero fun x _ ↦ (IsEmpty.false x).elim
    linarith
  have hVmax_nn : 0 ≤ V_max :=
    (hV_min_pos.le.trans (hV_lo hne.some)).trans (hV_hi hne.some)
  have hstep1 : (∑ x : Ω, μ_sub x * (θ * V x)) ≤
      ∑ x : Ω, μ_sub x * (V x - ∑ y : Ω, P x y * V y) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · exact mul_le_mul_of_nonneg_left (hdrift_R x hx) (hμ_nn x)
    · rw [hμ_supp x hx, zero_mul, zero_mul]
  have hswap : (∑ x : Ω, μ_sub x * (V x - ∑ y : Ω, P x y * V y)) =
      ∑ y : Ω, (μ_sub y - ∑ x : Ω, μ_sub x * P x y) * V y := by
    have h1 : (∑ x : Ω, μ_sub x * (V x - ∑ y : Ω, P x y * V y)) =
        (∑ x : Ω, μ_sub x * V x) - ∑ x : Ω, ∑ y : Ω, (μ_sub x * P x y) * V y := by
      have hp : ∀ x : Ω, μ_sub x * (V x - ∑ y : Ω, P x y * V y) =
          μ_sub x * V x - ∑ y : Ω, (μ_sub x * P x y) * V y := fun x ↦ by
        rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hp, Finset.sum_sub_distrib]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ y : Ω, (μ_sub y - ∑ x : Ω, μ_sub x * P x y) * V y) =
        (∑ y : Ω, μ_sub y * V y) - ∑ y : Ω, (∑ x : Ω, μ_sub x * P x y) * V y := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h2]; congr 1
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul Finset.univ _ (V y)).symm
  have hupper : (∑ y : Ω, (μ_sub y - ∑ x : Ω, μ_sub x * P x y) * V y) ≤
      V_max * ∑ y : Ω, |μ_sub y - ∑ x : Ω, μ_sub x * P x y| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    calc (μ_sub y - ∑ x : Ω, μ_sub x * P x y) * V y
        ≤ |μ_sub y - ∑ x : Ω, μ_sub x * P x y| * V y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hV_pos y).le
      _ ≤ |μ_sub y - ∑ x : Ω, μ_sub x * P x y| * V_max :=
          mul_le_mul_of_nonneg_left (hV_hi y) (abs_nonneg _)
      _ = V_max * |μ_sub y - ∑ x : Ω, μ_sub x * P x y| := mul_comm _ _
  have hμV_ge : V_min ≤ ∑ x : Ω, μ_sub x * V x := by
    calc V_min = (∑ x : Ω, μ_sub x) * V_min := by rw [hμ_sum, one_mul]
      _ = ∑ x : Ω, μ_sub x * V_min := Finset.sum_mul _ _ _
      _ ≤ ∑ x : Ω, μ_sub x * V x :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hV_lo x) (hμ_nn x)
  have hθ_sum : θ * (∑ x : Ω, μ_sub x * V x) = ∑ x : Ω, μ_sub x * (θ * V x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hθ_bd : θ * (∑ x : Ω, μ_sub x * V x) ≤
      V_max * ∑ y : Ω, |μ_sub y - ∑ x : Ω, μ_sub x * P x y| := by linarith
  rcases le_or_gt 0 θ with hθ0 | hθ_neg
  · exact (mul_le_mul_of_nonneg_left hμV_ge hθ0).trans hθ_bd
  · have hneg : θ * V_min < 0 := mul_neg_of_neg_of_pos hθ_neg hV_min_pos
    have hrhs_nn : 0 ≤ V_max * ∑ y : Ω, |μ_sub y - ∑ x : Ω, μ_sub x * P x y| :=
      mul_nonneg hVmax_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith

/-- Mixed fundamental + adjoint `SU(2)` class potential `a cos φ + b cos² φ`. -/
def su2MixedClassPotential (a b φ : ℝ) : ℝ :=
  a * Real.cos φ + b * (Real.cos φ) ^ 2

/-- **TTCD3i (`su2Mixed_minusOne_localMax_iff_lt_two_mul` — `Reading Log §56.2 (G10)`):**
    `φ = π` (`U = -I₂`) is a strict local maximum of `a cos φ + b cos² φ` iff `a < 2 * b`. -/
theorem su2Mixed_minusOne_localMax_iff_lt_two_mul (a b : ℝ) :
    (a < 2 * b →
      ∃ δ > 0, ∀ φ : ℝ, 0 < |φ - Real.pi| → |φ - Real.pi| < δ →
        su2MixedClassPotential a b φ < su2MixedClassPotential a b Real.pi) ∧
    (2 * b ≤ a → 0 < a →
      (∀ φ : ℝ, Real.cos φ ≠ -1 →
        su2MixedClassPotential a b Real.pi < su2MixedClassPotential a b φ) ∧
      (0 ≤ a + 2 * b → ∀ φ : ℝ, Real.cos φ ≠ 1 →
        su2MixedClassPotential a b φ < su2MixedClassPotential a b 0)) := by
  have hcos_pi : Real.cos Real.pi = -1 := Real.cos_pi
  have hcos_zero : Real.cos 0 = 1 := Real.cos_zero
  refine ⟨fun hlt ↦ ?_, fun hge ha_pos ↦ ⟨fun φ hne ↦ ?_, fun hab φ hne1 ↦ ?_⟩⟩
  · let ε_x : ℝ := (2 * b - a) / (|b| + 1)
    have hε_pos : 0 < ε_x := div_pos (by linarith) (by positivity)
    let δ : ℝ := min 1 (Real.sqrt ε_x)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr hε_pos)
    refine ⟨δ, hδ_pos, fun φ hpos hlt_δ ↦ ?_⟩
    set θ : ℝ := φ - Real.pi
    have hφ_eq : φ = θ + Real.pi := by dsimp [θ]; ring
    have hcos_φ : Real.cos φ = -Real.cos θ := by rw [hφ_eq, Real.cos_add_pi]
    have hθ_abs_lt1 : |θ| < 1 := lt_of_lt_of_le hlt_δ (min_le_left _ _)
    have hcos_lt1 : Real.cos θ < 1 := by
      by_contra hge1
      have heq1 : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) (not_lt.mp hge1)
      have hsin0 : Real.sin (|θ| / 2) = 0 := by
        have h2 : Real.cos (|θ|) = 1 := by
          rcases le_or_gt 0 θ with h0 | h0
          · rwa [abs_of_nonneg h0]
          · rw [abs_of_neg h0, Real.cos_neg]; exact heq1
        have hhalf : Real.cos (2 * (|θ| / 2)) = 1 - 2 * Real.sin (|θ| / 2) ^ 2 := by
          rw [Real.cos_two_mul, Real.sin_sq]; ring
        have hmul2 : 2 * (|θ| / 2) = |θ| := by ring
        rw [hmul2, h2] at hhalf
        exact sq_eq_zero_iff.mp (by linarith)
      have hhalf_pos : 0 < |θ| / 2 := half_pos hpos
      have hhalf_lt_pi : |θ| / 2 < Real.pi := by linarith [Real.two_le_pi, hθ_abs_lt1]
      exact (Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt_pi).ne' hsin0
    have h1_sub_cos_pos : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt1
    have h1_sub_cos_le : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      have hhalf : 1 - Real.cos (2 * (θ / 2)) = 2 * Real.sin (θ / 2) ^ 2 := by
        rw [Real.cos_two_mul, Real.sin_sq]; ring
      have hm2 : 2 * (θ / 2) = θ := by ring
      rw [hm2] at hhalf
      have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsq_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      linarith
    have hθ2_lt : θ ^ 2 < ε_x := by
      have hlt_sq : |θ| < Real.sqrt ε_x := lt_of_lt_of_le hlt_δ (min_le_right _ _)
      have hsq := pow_lt_pow_left₀ hlt_sq (abs_nonneg θ) (by norm_num : 2 ≠ 0)
      rwa [sq_abs, Real.sq_sqrt hε_pos.le] at hsq
    have hu_lt : 1 - Real.cos θ < ε_x :=
      lt_of_le_of_lt h1_sub_cos_le (by linarith [sq_nonneg θ, hθ2_lt])
    set u : ℝ := 1 - Real.cos θ
    have hdiff : su2MixedClassPotential a b Real.pi - su2MixedClassPotential a b φ =
        u * ((2 * b - a) - b * u) := by
      unfold su2MixedClassPotential; rw [hcos_pi, hcos_φ]; dsimp [u]; ring
    have hbu_lt : b * u < 2 * b - a := by
      have habs : b * u ≤ |b| * u := mul_le_mul_of_nonneg_right (le_abs_self b) h1_sub_cos_pos.le
      have hlt2 : (|b| + 1) * u < 2 * b - a := by
        have hm := mul_lt_mul_of_pos_left hu_lt (by positivity : 0 < |b| + 1)
        have heq : (|b| + 1) * ε_x = 2 * b - a := by
          dsimp [ε_x]; field_simp [(by positivity : (|b| + 1) ≠ 0)]
        rwa [heq] at hm
      linarith [h1_sub_cos_pos, habs]
    have hpos_diff : 0 < su2MixedClassPotential a b Real.pi - su2MixedClassPotential a b φ := by
      rw [hdiff]; exact mul_pos h1_sub_cos_pos (by linarith)
    linarith
  · set x : ℝ := Real.cos φ
    have hx_gt : -1 < x := lt_of_le_of_ne (Real.neg_one_le_cos φ) hne.symm
    have hx_le1 : x ≤ 1 := Real.cos_le_one φ
    unfold su2MixedClassPotential; rw [hcos_pi]
    have hdiff : a * x + b * x ^ 2 - (a * (-1) + b * (-1) ^ 2) =
        (x + 1) * (a + b * (x - 1)) := by ring
    have hfac_pos : 0 < a + b * (x - 1) := by
      rcases le_or_gt 0 b with hb0 | hb0
      · have hx_sub : -2 < x - 1 := by linarith
        nlinarith [hge, ha_pos]
      · have hx_sub : x - 1 ≤ 0 := by linarith [hx_le1]
        nlinarith [ha_pos]
    have hpos : 0 < (x + 1) * (a + b * (x - 1)) := mul_pos (by linarith) hfac_pos
    linarith
  · set x : ℝ := Real.cos φ
    have hx_lt1 : x < 1 := lt_of_le_of_ne (Real.cos_le_one φ) hne1
    have hx_ge : -1 ≤ x := Real.neg_one_le_cos φ
    unfold su2MixedClassPotential; rw [hcos_zero]
    have hdiff : (a * 1 + b * 1 ^ 2) - (a * x + b * x ^ 2) =
        (1 - x) * (a + b * (1 + x)) := by ring
    have hfac_pos : 0 < a + b * (1 + x) := by
      rcases le_or_gt 0 b with hb0 | hb0
      · have h1x : 0 ≤ 1 + x := by linarith [hx_ge]
        nlinarith [ha_pos]
      · have h1x : 1 + x < 2 := by linarith
        nlinarith [hab]
    have hpos : 0 < (1 - x) * (a + b * (1 + x)) := mul_pos (by linarith) hfac_pos
    linarith

/-- **TTCD3j (`nielsenOlesen_charged_tachyon_vs_abelian_pos`):**
    Abelian `U(1)` Dirichlet Hessian `2 * (1 - cos(π / r)) > 0` for all `2 ≤ r`, vs non-Abelian
    `SU(2)` charged tachyon `2 * (1 - cos(π / r)) - sin θ_p < 0` for `π / √(sin θ_p) < r`. -/
theorem nielsenOlesen_charged_tachyon_vs_abelian_pos :
    (∀ {r : ℕ}, 2 ≤ r → 0 < 2 * (1 - Real.cos (Real.pi / (r : ℝ)))) ∧
    (∀ {r : ℕ} {θ_p : ℝ}, 0 < Real.sin θ_p →
      Real.pi / Real.sqrt (Real.sin θ_p) < (r : ℝ) →
      2 * (1 - Real.cos (Real.pi / (r : ℝ))) - Real.sin θ_p < 0) := by
  refine ⟨fun {r} hr ↦ ?_, fun {r θ_p} hsin hgt ↦ ?_⟩
  · have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hhalf_pos : 0 < Real.pi / (2 * (r : ℝ)) := by positivity
    have hhalf_lt : Real.pi / (2 * (r : ℝ)) < Real.pi := by
      have h4_le : Real.pi / (2 * (r : ℝ)) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (2 * (r : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
    have htrig : 1 - Real.cos (Real.pi / (r : ℝ)) =
        2 * Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2 := by
      have h2 : Real.pi / (r : ℝ) = 2 * (Real.pi / (2 * (r : ℝ))) := by ring
      rw [h2, Real.cos_two_mul, Real.sin_sq]; ring
    rw [htrig]; positivity
  · have hsqrt_pos : 0 < Real.sqrt (Real.sin θ_p) := Real.sqrt_pos.mpr hsin
    have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (div_pos Real.pi_pos hsqrt_pos) hgt
    have h1_sub : 2 * (1 - Real.cos (Real.pi / (r : ℝ))) ≤ (Real.pi / (r : ℝ)) ^ 2 := by
      have h2 : Real.pi / (r : ℝ) = 2 * (Real.pi / (2 * (r : ℝ))) := by ring
      have htrig : 2 * (1 - Real.cos (Real.pi / (r : ℝ))) =
          4 * Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2 := by
        rw [h2, Real.cos_two_mul, Real.sin_sq]; ring
      have hsin_le : |Real.sin (Real.pi / (2 * (r : ℝ)))| ≤ |Real.pi / (2 * (r : ℝ))| :=
        Real.abs_sin_le_abs
      have hsq : Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2 ≤ (Real.pi / (2 * (r : ℝ))) ^ 2 := by
        rw [← sq_abs, ← sq_abs (Real.pi / (2 * (r : ℝ)))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rw [htrig]
      calc 4 * Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2
          ≤ 4 * (Real.pi / (2 * (r : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (Real.pi / (r : ℝ)) ^ 2 := by field_simp [hr_pos.ne']; ring
    have hpi_lt : Real.pi < (r : ℝ) * Real.sqrt (Real.sin θ_p) := (div_lt_iff₀ hsqrt_pos).mp hgt
    have hsq_lt : Real.pi ^ 2 < (r : ℝ) ^ 2 * Real.sin θ_p := by
      have hp := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num : 2 ≠ 0)
      rwa [mul_pow, Real.sq_sqrt hsin.le] at hp
    have hdiv_lt : (Real.pi / (r : ℝ)) ^ 2 < Real.sin θ_p := by
      rw [div_pow, div_lt_iff₀ (pow_pos hr_pos 2)]; linarith
    linarith

/-- **TTCD3k (`dividedSheet_noncritical_vs_uniformFlux_critical_and_rate_fence` — `flux2.txt`):**
    1. **`F3` 2-row divided `π / 2` sheet non-criticality (`4⁴`):** interface gradient jump
       `sin(π / 2) - sin(-π / 2) = 2`, giving `128 * 2² = 512 > 0` (`F3` is NOT a critical point);
    2. **`F4` uniform Abelian flux `θ ∈ (0, π / 2)`:** exact zero gradient `sin θ - sin θ = 0`,
       positive `U(1)` Cartan stiffness `2 cos θ (1 - cos(π / r)) > 0` (`2 ≤ r`), and negative
       `SU(2)` `(σ₁, σ₂)` tachyonic eigenvalue `2 cos θ (1 - cos(π / r)) - sin θ < 0` above
       `π √(cos θ / sin θ) < r`;
    3. **`F4` algebraic rate envelope (`8 * π * m² / L² < 72`):** for `m ≤ 2`, `4 ≤ L`,
       `8 * π * m² / L² < 72` (`= 4 * 18`, the bare-Wilson `D_int = 18` threshold `4 * D_int` inside
       `tapered_typical_outside_operatorSq_tb`'s `1 - (4 * D_int + 2 * v) / θ > 0`); per Reading Log
       `§59.1(a),(d)`, classical critical-point instabilities also occur in `5D` and linearized
       single-link growth sums at `L = 4` are algebraic diagnostics rather than Markov Barta proofs
       without an explicit `R_b`-supported test function. -/
theorem dividedSheet_noncritical_vs_uniformFlux_critical_and_rate_fence :
    (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2)) = 2 ∧
      128 * (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))) ^ 2 = 512 ∧
      (0 : ℝ) < 128 * (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))) ^ 2) ∧
    (∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 →
      Real.sin θ - Real.sin θ = 0 ∧
      (∀ {r : ℕ}, 2 ≤ r → 0 < 2 * Real.cos θ * (1 - Real.cos (Real.pi / (r : ℝ)))) ∧
      (∀ {r : ℕ}, Real.pi * Real.sqrt (Real.cos θ / Real.sin θ) < (r : ℝ) →
        2 * Real.cos θ * (1 - Real.cos (Real.pi / (r : ℝ))) - Real.sin θ < 0)) ∧
    (∀ {m L : ℕ}, m ≤ 2 → 4 ≤ L →
      8 * Real.pi * (m : ℝ) ^ 2 / (L : ℝ) ^ 2 < 72) := by
  have hjump : Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2)) = 2 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring
  have h512 : 128 * (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))) ^ 2 = 512 := by
    rw [hjump]; norm_num
  refine ⟨⟨hjump, h512, by rw [h512]; norm_num⟩,
    fun {θ} hθ_pos hθ_lt ↦ ?_, fun {m L} hm hL ↦ ?_⟩
  · have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    refine ⟨sub_self _, fun {r} hr ↦ ?_, fun {r} hgt ↦ ?_⟩
    · have hbase := nielsenOlesen_charged_tachyon_vs_abelian_pos.1 hr
      nlinarith
    · have hrat_pos : 0 < Real.cos θ / Real.sin θ := div_pos hcos_pos hsin_pos
      have hlhs_pos : 0 < Real.pi * Real.sqrt (Real.cos θ / Real.sin θ) :=
        mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrat_pos)
      have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans hlhs_pos hgt
      have h1_sub : 2 * (1 - Real.cos (Real.pi / (r : ℝ))) ≤ (Real.pi / (r : ℝ)) ^ 2 := by
        have h2 : Real.pi / (r : ℝ) = 2 * (Real.pi / (2 * (r : ℝ))) := by ring
        have htrig : 2 * (1 - Real.cos (Real.pi / (r : ℝ))) =
            4 * Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2 := by
          rw [h2, Real.cos_two_mul, Real.sin_sq]; ring
        have hsin_le : |Real.sin (Real.pi / (2 * (r : ℝ)))| ≤ |Real.pi / (2 * (r : ℝ))| :=
          Real.abs_sin_le_abs
        have hsq : Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2 ≤ (Real.pi / (2 * (r : ℝ))) ^ 2 := by
          rw [← sq_abs, ← sq_abs (Real.pi / (2 * (r : ℝ)))]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
        rw [htrig]
        calc 4 * Real.sin (Real.pi / (2 * (r : ℝ))) ^ 2
            ≤ 4 * (Real.pi / (2 * (r : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ = (Real.pi / (r : ℝ)) ^ 2 := by field_simp [hr_pos.ne']; ring
      have hsq_lt : (Real.pi * Real.sqrt (Real.cos θ / Real.sin θ)) ^ 2 < (r : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hgt hlhs_pos.le (by norm_num : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt hrat_pos.le] at hsq_lt
      have hterm_lt : Real.cos θ * (Real.pi / (r : ℝ)) ^ 2 < Real.sin θ := by
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hr_pos 2)]
        have heq : Real.pi ^ 2 * (Real.cos θ / Real.sin θ) * Real.sin θ =
            Real.cos θ * Real.pi ^ 2 := by field_simp [hsin_pos.ne']
        have hm := mul_lt_mul_of_pos_right hsq_lt hsin_pos
        rw [heq] at hm; linarith
      have hm_le := mul_le_mul_of_nonneg_left h1_sub hcos_pos.le
      linarith
  · have hm_r : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    have hL_r : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hm_sq : (m : ℝ) ^ 2 ≤ 4 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, hm_r]
    have hL_sq : (16 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith [hL_r]
    have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := by linarith
    rw [div_lt_iff₀ hL2_pos]
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos, sq_nonneg (m : ℝ)]

end

end TTCD3Scope

section TTCD4Scope

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 4 (`TTCD4`): CHMP Entropic Certainty & `ℤ₂³` Pinsker Flux-Half Bound, `G1`/`G2`
    Identities, & Pinned-Plaquette / Flux-Ratio / Hadamard Guards -/

/-- Finite Kullback–Leibler relative entropy `∑_x p x * log(p x / q x)`. -/
def klDivFin {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x : Ω, p x * Real.log (p x / q x)

/-- Finite Shannon entropy `-∑_x p x * log(p x)`. -/
def shannonEntFin {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  -∑ x : Ω, p x * Real.log (p x)

/-- **TTCD4a (`entropic_certainty_dpi_flux_upper_bound` — CHMP Entropic Certainty + DPI):**
    For strictly positive normalized `p, q : Ω → ℝ`, `0 ≤ klDivFin p q`, and under
    `S_elec + S_mag = Real.log Z_ord` + `klDivFin p q ≤ S_mag`, `S_elec ≤ Real.log Z_ord -
    klDivFin p q`. -/
theorem entropic_certainty_dpi_flux_upper_bound
    {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ)
    (hp_pos : ∀ x : Ω, 0 < p x) (hq_pos : ∀ x : Ω, 0 < q x)
    (hp_sum : (∑ x : Ω, p x) = 1) (hq_sum : (∑ x : Ω, q x) = 1)
    {S_elec S_mag Z_ord : ℝ}
    (hcert : S_elec + S_mag = Real.log Z_ord)
    (hdpi : klDivFin p q ≤ S_mag) :
    0 ≤ klDivFin p q ∧
    S_elec ≤ Real.log Z_ord - klDivFin p q ∧
    S_elec ≤ Real.log Z_ord := by
  have hkl_nn : 0 ≤ klDivFin p q := by
    unfold klDivFin
    have hterm : ∀ x : Ω, p x - q x ≤ p x * Real.log (p x / q x) := fun x ↦ by
      have hqp_pos : 0 < q x / p x := div_pos (hq_pos x) (hp_pos x)
      have hlog := Real.log_le_sub_one_of_pos hqp_pos
      have hinv : Real.log (q x / p x) = -Real.log (p x / q x) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hm := mul_le_mul_of_nonneg_left (show 1 - q x / p x ≤ Real.log (p x / q x) by linarith)
        (hp_pos x).le
      have hmul : p x * (1 - q x / p x) = p x - q x := by
        field_simp [(hp_pos x).ne']
      rwa [hmul] at hm
    calc (0 : ℝ) = (∑ x : Ω, p x) - ∑ x : Ω, q x := by rw [hp_sum, hq_sum, sub_self]
      _ = ∑ x : Ω, (p x - q x) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ x : Ω, p x * Real.log (p x / q x) := Finset.sum_le_sum fun x _ ↦ hterm x
  exact ⟨hkl_nn, by linarith, by linarith⟩

private lemma ttcd_binary_pinsker {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hb1_pos : 0 < 1 - b := sub_pos.mpr hb1
  let φ : ℝ → ℝ := fun t ↦
    a * Real.log a - a * Real.log t + (1 - a) * Real.log (1 - a) -
      (1 - a) * Real.log (1 - t) - 2 * (a - t) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ (t - a) * (1 - 2 * t) ^ 2 / (t * (1 - t))
  have hφ_eq : φ b =
      a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) - 2 * (a - b) ^ 2 := by
    dsimp [φ]
    rw [Real.log_div ha0.ne' hb0.ne', Real.log_div ha1_pos.ne' hb1_pos.ne']
    ring
  have hφa : φ a = 0 := by dsimp [φ]; ring
  have hderiv : ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt φ (φ' t) t := by
    intro t ht0 ht1
    have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hd1 : HasDerivAt (fun s ↦ a * Real.log a - a * Real.log s) (-(a * t⁻¹)) t := by
      have h := (hasDerivAt_const t (a * Real.log a)).sub
        ((Real.hasDerivAt_log ht0.ne').const_mul a)
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ (1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - s))
        ((1 - a) * (1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t :=
        ((Real.hasDerivAt_log ht1_pos.ne').comp t hsub).congr_deriv (by ring)
      have hm := (hasDerivAt_const t ((1 - a) * Real.log (1 - a))).sub (hlog.const_mul (1 - a))
      exact hm.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * (a - s) ^ 2) (-4 * (a - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t :=
        ((hasDerivAt_const t a).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun s : ℝ ↦ (a - s) ^ 2) (-2 * (a - t)) t :=
        ((hasDerivAt_pow 2 (a - t)).comp t hsub).congr_deriv (by ring)
      exact (hsq.const_mul 2).congr_deriv (by ring)
    have hφ_fun : φ = fun s ↦
        (a * Real.log a - a * Real.log s) +
          ((1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - s)) -
          2 * (a - s) ^ 2 := by
      funext s; dsimp [φ]; ring
    rw [hφ_fun]
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    dsimp [φ']
    field_simp [ht0.ne', ht1_pos.ne']
    ring
  suffices hnn : 0 ≤ φ b by linarith [hφ_eq]
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hab
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le ha0 ht.1)
        (lt_of_le_of_lt ht.2 hb1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (lt_trans ha0 ht.1) (lt_trans ht.2 hb1))
    have hc0 : 0 < c := lt_trans ha0 hc_mem.1
    have hc1 : 0 < 1 - c := sub_pos.mpr (lt_trans hc_mem.2 hb1)
    have hca : 0 ≤ c - a := sub_nonneg.mpr hc_mem.1.le
    have hφ'c_nn : 0 ≤ φ' c :=
      div_nonneg (mul_nonneg hca (sq_nonneg _)) (mul_pos hc0 hc1).le
    rw [hφa, sub_zero] at hc_eq
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    exact (div_nonneg_iff.mp (hc_eq ▸ hφ'c_nn)).resolve_right
      (fun h ↦ absurd h.2 (not_le_of_gt hba_pos)) |>.1
  · rw [hφa]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hba
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le hb0 ht.1)
        (lt_of_le_of_lt ht.2 ha1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (lt_trans hb0 ht.1) (lt_trans ht.2 ha1))
    have hc0 : 0 < c := lt_trans hb0 hc_mem.1
    have hc1 : 0 < 1 - c := sub_pos.mpr (lt_trans hc_mem.2 ha1)
    have hca : c - a ≤ 0 := sub_nonpos.mpr hc_mem.2.le
    have hφ'c_np : φ' c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hca (sq_nonneg _)) (mul_pos hc0 hc1).le
    rw [hφa, zero_sub] at hc_eq
    have hab_pos : 0 < a - b := sub_pos.mpr hba
    have hneg_le : -(φ b) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_right (hc_eq ▸ hφ'c_np) hab_pos.le
      rwa [div_mul_cancel₀ _ hab_pos.ne', zero_mul] at hm
    linarith

private lemma ttcd_log_sum_finset {Ω : Type*}
    (A : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ x ∈ A, 0 < p x) (hq : ∀ x ∈ A, 0 < q x) (hne : A.Nonempty) :
    (∑ x ∈ A, p x) * Real.log ((∑ x ∈ A, p x) / ∑ x ∈ A, q x) ≤
      ∑ x ∈ A, p x * Real.log (p x / q x) := by
  set PA := ∑ x ∈ A, p x
  set QA := ∑ x ∈ A, q x
  have hPA : 0 < PA := Finset.sum_pos hp hne
  have hQA : 0 < QA := Finset.sum_pos hq hne
  have hterm : ∀ x ∈ A,
      p x - q x * (PA / QA) ≤
        p x * Real.log (p x / q x) - p x * Real.log (PA / QA) := by
    intro x hx
    have hpx := hp x hx
    have hqx := hq x hx
    have hu_pos : 0 < (q x / p x) * (PA / QA) :=
      mul_pos (div_pos hqx hpx) (div_pos hPA hQA)
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have hinv_log : Real.log (q x / p x) = -Real.log (p x / q x) := by
      rw [← Real.log_inv, inv_div]
    have hrew_log : Real.log ((q x / p x) * (PA / QA)) =
        Real.log (PA / QA) - Real.log (p x / q x) := by
      rw [Real.log_mul (div_pos hqx hpx).ne' (div_pos hPA hQA).ne', hinv_log]
      ring
    rw [hrew_log] at hlog
    have hm := mul_le_mul_of_nonneg_left
      (show 1 - (q x / p x) * (PA / QA) ≤
        Real.log (p x / q x) - Real.log (PA / QA) by linarith) hpx.le
    have hl : p x * (1 - (q x / p x) * (PA / QA)) = p x - q x * (PA / QA) := by
      field_simp [hpx.ne']
    have hr : p x * (Real.log (p x / q x) - Real.log (PA / QA)) =
        p x * Real.log (p x / q x) - p x * Real.log (PA / QA) := by ring
    rwa [hl, hr] at hm
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hzero : (∑ x ∈ A, p x) - (∑ x ∈ A, q x) * (PA / QA) = 0 := by
    change PA - QA * (PA / QA) = 0
    field_simp [hQA.ne']; ring
  linarith

/-- **TTCD4b (`eightTwist_entropy_add_kl_and_pinsker_flux_upper`):**
    On the 8-sector magnetic twist space `Fin 3 → Bool`, for any strictly positive normalized
    `p : (Fin 3 → Bool) → ℝ` (`∑ s, p s = 1`) and uniform reference `unif8 := fun _ ↦ 1 / 8`:
    1. `shannonEntFin p + klDivFin p unif8 = Real.log 8`;
    2. For every subset `M : Finset (Fin 3 → Bool)` (e.g. a 4-element electric/magnetic half-space
       `M.card = 4` where `M.card / 8 = 1 / 2`), Data Processing + sharp Binary Pinsker yields
       `2 * ((∑ s ∈ M, p s) - (M.card : ℝ) / 8) ^ 2 ≤ klDivFin p unif8`;
    3. Volume-slack-free upper bound:
       `shannonEntFin p ≤ Real.log 8 - 2 * ((∑ s ∈ M, p s) - (M.card : ℝ) / 8) ^ 2`. -/
theorem eightTwist_entropy_add_kl_and_pinsker_flux_upper
    (p : (Fin 3 → Bool) → ℝ)
    (hp_pos : ∀ s : Fin 3 → Bool, 0 < p s)
    (hp_sum : (∑ s : Fin 3 → Bool, p s) = 1) :
    let unif8 : (Fin 3 → Bool) → ℝ := fun _ ↦ (1 / 8 : ℝ)
    shannonEntFin p + klDivFin p unif8 = Real.log 8 ∧
    ∀ M : Finset (Fin 3 → Bool),
      2 * ((∑ s ∈ M, p s) - (M.card : ℝ) / 8) ^ 2 ≤ klDivFin p unif8 ∧
      shannonEntFin p ≤ Real.log 8 - 2 * ((∑ s ∈ M, p s) - (M.card : ℝ) / 8) ^ 2 := by
  dsimp only
  let unif8 : (Fin 3 → Bool) → ℝ := fun _ ↦ (1 / 8 : ℝ)
  have hcard8 : Fintype.card (Fin 3 → Bool) = 8 := by decide
  have hunif_pos : ∀ s : Fin 3 → Bool, 0 < unif8 s := fun _ ↦ by dsimp [unif8]; norm_num
  have hunif_sum : (∑ s : Fin 3 → Bool, unif8 s) = 1 := by
    dsimp [unif8]; rw [Finset.sum_const, Finset.card_univ, hcard8, nsmul_eq_mul]; norm_num
  have hident : shannonEntFin p + klDivFin p unif8 = Real.log 8 := by
    unfold shannonEntFin klDivFin
    have hlog_s : ∀ s : Fin 3 → Bool,
        p s * Real.log (p s / unif8 s) = p s * Real.log (p s) + p s * Real.log 8 := fun s ↦ by
      have hdiv : p s / unif8 s = p s * 8 := by dsimp [unif8]; ring
      rw [hdiv, Real.log_mul (hp_pos s).ne' (by norm_num : (8 : ℝ) ≠ 0)]
      ring
    simp_rw [hlog_s]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  have hkl_nn : 0 ≤ klDivFin p unif8 :=
    (entropic_certainty_dpi_flux_upper_bound p unif8 hp_pos hunif_pos hp_sum hunif_sum
      (S_elec := shannonEntFin p) (S_mag := klDivFin p unif8) (Z_ord := 8) hident le_rfl).1
  refine ⟨hident, fun M ↦ ?_⟩
  suffices hpinsk : 2 * ((∑ s ∈ M, p s) - (M.card : ℝ) / 8) ^ 2 ≤ klDivFin p unif8 from
    ⟨hpinsk, by linarith [hident, hpinsk]⟩
  by_cases hM_emp : M = ∅
  · subst hM_emp; simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact hkl_nn
  · by_cases hMc_emp : Mᶜ = ∅
    · have hM_univ : M = Finset.univ := by
        ext s; simp only [Finset.mem_univ, iff_true]
        by_contra hs
        have hmc : s ∈ Mᶜ := Finset.mem_compl.mpr hs
        rw [hMc_emp] at hmc; exact Finset.notMem_empty s hmc
      subst hM_univ
      rw [hp_sum, Finset.card_univ, hcard8]
      norm_num; exact hkl_nn
    · have hM_ne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_emp
      have hMc_ne : Mᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMc_emp
      set a := ∑ s ∈ M, p s
      set b := (M.card : ℝ) / 8
      have ha_compl : ∑ s ∈ Mᶜ, p s = 1 - a := by
        have h := Finset.sum_add_sum_compl M p
        rw [hp_sum] at h; dsimp [a]; linarith
      have ha0 : 0 < a := Finset.sum_pos (fun s _ ↦ hp_pos s) hM_ne
      have ha1_sub : 0 < 1 - a := by
        rw [← ha_compl]; exact Finset.sum_pos (fun s _ ↦ hp_pos s) hMc_ne
      have ha1 : a < 1 := by linarith
      have hqM : ∑ s ∈ M, unif8 s = b := by
        dsimp [unif8, b]; rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hqMc : ∑ s ∈ Mᶜ, unif8 s = 1 - b := by
        have h := Finset.sum_add_sum_compl M unif8
        rw [hunif_sum, hqM] at h; linarith
      have hb0 : 0 < b := by
        rw [← hqM]; exact Finset.sum_pos (fun s _ ↦ hunif_pos s) hM_ne
      have hb1_sub : 0 < 1 - b := by
        rw [← hqMc]; exact Finset.sum_pos (fun s _ ↦ hunif_pos s) hMc_ne
      have hb1 : b < 1 := by linarith
      have hd1 := ttcd_log_sum_finset M p unif8 (fun s _ ↦ hp_pos s)
        (fun s _ ↦ hunif_pos s) hM_ne
      have hd2 := ttcd_log_sum_finset Mᶜ p unif8 (fun s _ ↦ hp_pos s)
        (fun s _ ↦ hunif_pos s) hMc_ne
      rw [hqM] at hd1
      rw [ha_compl, hqMc] at hd2
      have hkl_split : klDivFin p unif8 =
          (∑ s ∈ M, p s * Real.log (p s / unif8 s)) +
            ∑ s ∈ Mᶜ, p s * Real.log (p s / unif8 s) :=
        (Finset.sum_add_sum_compl M _).symm
      have hbp := ttcd_binary_pinsker ha0 ha1 hb0 hb1
      linarith

/-! ### `G1` Participation Ratio, `G2a` 8-Twist Tight-Frame Parseval, & `G2c` Quarter-Turn Law -/

/-- **TTCD4c (`spectral_swapDefect_participation_and_wedge2` — `Reading Log §56.2 (G1)`):**
    Participation-ratio identity `exp D = Z₁² / Z₂`, `ς(N)` sandwich, and `∧²` identity. -/
theorem spectral_swapDefect_participation_and_wedge2
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (i₀ : ι)
    (hr_nn : ∀ i : ι, 0 ≤ r i) (hr_le1 : ∀ i : ι, r i ≤ 1) (hr0 : r i₀ = 1) :
    let Z₁ : ℝ := ∑ i : ι, r i
    let Z₂ : ℝ := ∑ i : ι, (r i) ^ 2
    let ς₁ : ℝ := Real.log Z₁
    let ς₂ : ℝ := Real.log Z₂
    let D : ℝ := 2 * ς₁ - ς₂
    1 ≤ Z₂ ∧ Z₂ ≤ Z₁ ∧
    Real.exp D = Z₁ ^ 2 / Z₂ ∧
    (0 ≤ ς₂ ∧ ς₂ ≤ ς₁ ∧ ς₁ ≤ D ∧ D ≤ 2 * ς₁) ∧
    1 - Real.exp (-D) = (∑ i : ι, ∑ j ∈ Finset.univ.erase i, r i * r j) / Z₁ ^ 2 := by
  dsimp only
  set Z₁ : ℝ := ∑ i : ι, r i
  set Z₂ : ℝ := ∑ i : ι, (r i) ^ 2
  have hZ₂_ge1 : 1 ≤ Z₂ := by
    have h1 : (r i₀) ^ 2 ≤ Z₂ :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (r i)) (Finset.mem_univ i₀)
    rwa [hr0, one_pow] at h1
  have hZ₂_le_Z₁ : Z₂ ≤ Z₁ := Finset.sum_le_sum fun i _ ↦ by nlinarith [hr_nn i, hr_le1 i]
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le zero_lt_one hZ₂_ge1
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le hZ₂_pos hZ₂_le_Z₁
  set ς₁ : ℝ := Real.log Z₁
  set ς₂ : ℝ := Real.log Z₂
  set D : ℝ := 2 * ς₁ - ς₂
  have hς₂_nn : 0 ≤ ς₂ := Real.log_nonneg hZ₂_ge1
  have hς₂_le : ς₂ ≤ ς₁ := Real.log_le_log hZ₂_pos hZ₂_le_Z₁
  have hexpD : Real.exp D = Z₁ ^ 2 / Z₂ := by
    dsimp [D, ς₁, ς₂]
    have h2 : (2 : ℝ) * Real.log Z₁ = ((2 : ℕ) : ℝ) * Real.log Z₁ := by norm_num
    rw [Real.exp_sub, h2, Real.exp_nat_mul, Real.exp_log hZ₁_pos, Real.exp_log hZ₂_pos]
  have hexp_negD : Real.exp (-D) = Z₂ / Z₁ ^ 2 := by rw [Real.exp_neg, hexpD, inv_div]
  have hwedge : Z₁ ^ 2 - Z₂ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, r i * r j := by
    have hsq : Z₁ ^ 2 = ∑ i : ι, ∑ j : ι, r i * r j := by dsimp [Z₁]; rw [sq, Finset.sum_mul_sum]
    have hsplit : ∀ i : ι, (∑ j : ι, r i * r j) =
        (r i) ^ 2 + ∑ j ∈ Finset.univ.erase i, r i * r j := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ r i * r j) (Finset.mem_univ i), sq]
    rw [hsq]; simp_rw [hsplit]; rw [Finset.sum_add_distrib]; dsimp [Z₂]; ring
  have h1_sub : 1 - Real.exp (-D) =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, r i * r j) / Z₁ ^ 2 := by
    rw [hexp_negD, ← hwedge]; field_simp [hZ₁_pos.ne']
  exact ⟨hZ₂_ge1, hZ₂_le_Z₁, hexpD,
    ⟨hς₂_nn, hς₂_le, by dsimp [D]; linarith, by dsimp [D]; linarith⟩, h1_sub⟩

/-- Multiplicative `(ℤ₂)³` character `(-1)^{⟨e, k⟩}` on `Fin 3 → Bool`. -/
def z2TwistChar3 (e k : Fin 3 → Bool) : ℝ :=
  (if e 0 && k 0 then -1 else 1) *
    (if e 1 && k 1 then -1 else 1) *
    (if e 2 && k 2 then -1 else 1)

/-- **TTCD4d (`eightTwist_flux_tightFrame_parseval` — `Reading Log §56.2 (G2a)`):**
    `8 * (∑ k, (Z k)²) / (∑ k, Z k)² = 1 + ∑_{e ≠ 0} (Tr_e / Tr_0)²`. -/
theorem eightTwist_flux_tightFrame_parseval
    (Z : (Fin 3 → Bool) → ℝ) (hZ_sum : (∑ k : Fin 3 → Bool, Z k) ≠ 0) :
    let e₀ : Fin 3 → Bool := fun _ ↦ false
    let Tr : (Fin 3 → Bool) → ℝ := fun e ↦ ∑ k : Fin 3 → Bool, z2TwistChar3 e k * Z k
    8 * (∑ k : Fin 3 → Bool, (Z k) ^ 2) / (∑ k : Fin 3 → Bool, Z k) ^ 2 =
      1 + ∑ e ∈ Finset.univ.erase e₀, (Tr e / Tr e₀) ^ 2 := by
  dsimp only
  let e₀ : Fin 3 → Bool := fun _ ↦ false
  let Tr : (Fin 3 → Bool) → ℝ := fun e ↦ ∑ k : Fin 3 → Bool, z2TwistChar3 e k * Z k
  have hTr0 : Tr e₀ = ∑ k : Fin 3 → Bool, Z k :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [e₀, z2TwistChar3]; ring
  have horth : ∀ k k' : Fin 3 → Bool,
      (∑ e : Fin 3 → Bool, z2TwistChar3 e k * z2TwistChar3 e k') =
        if k = k' then 8 else 0 := by
    intro k k'
    let s1 : Bool → Bool → ℝ := fun a b ↦ if a && b then -1 else 1
    have hs1 : ∀ x y : Bool, (∑ b : Bool, s1 b x * s1 b y) = if x = y then 2 else 0 := by
      intro x y; cases x <;> cases y <;> norm_num [s1]
    have hprod_eq : (∑ e : Fin 3 → Bool, z2TwistChar3 e k * z2TwistChar3 e k') =
        ∏ i : Fin 3, ∑ b : Bool, s1 b (k i) * s1 b (k' i) := by
      rw [Fintype.prod_sum (fun (i : Fin 3) (b : Bool) ↦ s1 b (k i) * s1 b (k' i))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Fin.prod_univ_three]; dsimp [z2TwistChar3, s1]; ring
    rw [hprod_eq, Fin.prod_univ_three, hs1 (k 0) (k' 0), hs1 (k 1) (k' 1), hs1 (k 2) (k' 2)]
    by_cases hk : k = k'
    · subst hk; simp; norm_num
    · simp only [hk, ↓reduceIte]
      by_cases h0 : k 0 = k' 0
      · by_cases h1 : k 1 = k' 1
        · have h2 : k 2 ≠ k' 2 := fun h2 ↦ hk (funext fun i ↦ by fin_cases i <;> assumption)
          simp [h0, h1, h2]
        · simp [h0, h1]
      · simp [h0]
  have hparseval : (∑ e : Fin 3 → Bool, (Tr e) ^ 2) = 8 * ∑ k : Fin 3 → Bool, (Z k) ^ 2 := by
    have hexp : ∀ e : Fin 3 → Bool, (Tr e) ^ 2 =
        ∑ k : Fin 3 → Bool, ∑ k' : Fin 3 → Bool,
          (z2TwistChar3 e k * z2TwistChar3 e k') * (Z k * Z k') := fun e ↦ by
      dsimp [Tr]; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have h1 : (∑ k : Fin 3 → Bool, ∑ e : Fin 3 → Bool, ∑ k' : Fin 3 → Bool,
        (z2TwistChar3 e k * z2TwistChar3 e k') * (Z k * Z k')) =
        ∑ k : Fin 3 → Bool, ∑ k' : Fin 3 → Bool,
          (∑ e : Fin 3 → Bool, z2TwistChar3 e k * z2TwistChar3 e k') * (Z k * Z k') := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul Finset.univ _ _).symm
    rw [h1]; simp_rw [horth]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hite : (∑ k' : Fin 3 → Bool, (if k = k' then (8 : ℝ) else 0) * (Z k * Z k')) =
        ∑ k' : Fin 3 → Bool, if k' = k then 8 * (Z k * Z k') else 0 :=
      Finset.sum_congr rfl fun k' _ ↦ by
        by_cases hkk : k = k'
        · subst hkk; simp
        · have hne : k' ≠ k := Ne.symm hkk; simp [hkk, hne]
    rw [hite]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
  have hsplit := (Finset.add_sum_erase Finset.univ (fun e ↦ (Tr e) ^ 2) (Finset.mem_univ e₀)).symm
  change 8 * (∑ k : Fin 3 → Bool, (Z k) ^ 2) / (∑ k : Fin 3 → Bool, Z k) ^ 2 =
    1 + ∑ e ∈ Finset.univ.erase e₀, (Tr e / Tr e₀) ^ 2
  have hsq_ne : (∑ k : Fin 3 → Bool, Z k) ^ 2 ≠ 0 := pow_ne_zero 2 hZ_sum
  have hdiv_sum : (∑ e ∈ Finset.univ.erase e₀, (Tr e / ∑ k : Fin 3 → Bool, Z k) ^ 2) =
      (∑ e ∈ Finset.univ.erase e₀, (Tr e) ^ 2) / (∑ k : Fin 3 → Bool, Z k) ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div]
  rw [← hparseval, hsplit, hTr0, hdiv_sum, add_div, div_self hsq_ne]

/-- Four-component real quaternion `(w, x, y, z)` (`SU(2) ≅ S³`). -/
structure SU2Quat4 where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

/-- Quaternion multiplication on `SU2Quat4`. -/
def su2QuatMul4 (p q : SU2Quat4) : SU2Quat4 where
  w := p.w * q.w - (p.x * q.x + p.y * q.y + p.z * q.z)
  x := p.w * q.x + q.w * p.x + (p.y * q.z - p.z * q.y)
  y := p.w * q.y + q.w * p.y + (p.z * q.x - p.x * q.z)
  z := p.w * q.z + q.w * p.z + (p.x * q.y - p.y * q.x)

/-- Quaternion conjugate `(w, -x, -y, -z)` on `SU2Quat4`. -/
def su2QuatConj4 (p : SU2Quat4) : SU2Quat4 where
  w := p.w
  x := -p.x
  y := -p.y
  z := -p.z

/-- **TTCD4e (`su2_quaternion_commutator_halfTrace_and_quarterTurn_iff` — `§56.2 (G2c)`):**
    For unit quaternions `q₁ = (c₁, s₁ u)` and `q₂ = (c₂, s₂ v)`, the commutator scalar part equals
    `1 - 2 * s₁² * s₂² * (1 - dot²)` and equals `-1` iff `s₁² = 1 ∧ s₂² = 1 ∧ dot = 0`. -/
theorem su2_quaternion_commutator_halfTrace_and_quarterTurn_iff
    {c₁ s₁ c₂ s₂ u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hu : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1)
    (hv : v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 = 1) :
    let q₁ : SU2Quat4 := ⟨c₁, s₁ * u₀, s₁ * u₁, s₁ * u₂⟩
    let q₂ : SU2Quat4 := ⟨c₂, s₂ * v₀, s₂ * v₁, s₂ * v₂⟩
    let dot : ℝ := u₀ * v₀ + u₁ * v₁ + u₂ * v₂
    let comm := su2QuatMul4 (su2QuatMul4 q₁ q₂) (su2QuatMul4 (su2QuatConj4 q₁) (su2QuatConj4 q₂))
    comm.w = 1 - 2 * s₁ ^ 2 * s₂ ^ 2 * (1 - dot ^ 2) ∧
    (comm.w = -1 ↔ s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧ dot = 0) := by
  dsimp only
  set dot : ℝ := u₀ * v₀ + u₁ * v₁ + u₂ * v₂
  let q₁ : SU2Quat4 := ⟨c₁, s₁ * u₀, s₁ * u₁, s₁ * u₂⟩
  let q₂ : SU2Quat4 := ⟨c₂, s₂ * v₀, s₂ * v₁, s₂ * v₂⟩
  have hpoly :
      (su2QuatMul4 (su2QuatMul4 q₁ q₂) (su2QuatMul4 (su2QuatConj4 q₁) (su2QuatConj4 q₂))).w =
      (c₁ ^ 2 + s₁ ^ 2 * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2)) *
        (c₂ ^ 2 + s₂ ^ 2 * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2)) -
      2 * s₁ ^ 2 * s₂ ^ 2 *
        ((u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2) - dot ^ 2) := by
    dsimp [q₁, q₂, dot, su2QuatMul4, su2QuatConj4]; ring
  have hlaw :
      (su2QuatMul4 (su2QuatMul4 q₁ q₂) (su2QuatMul4 (su2QuatConj4 q₁) (su2QuatConj4 q₂))).w =
      1 - 2 * s₁ ^ 2 * s₂ ^ 2 * (1 - dot ^ 2) := by
    have hc1 : c₁ ^ 2 = 1 - s₁ ^ 2 := by linarith [h1]
    have hc2 : c₂ ^ 2 = 1 - s₂ ^ 2 := by linarith [h2]
    rw [hpoly, hu, hv, hc1, hc2]; ring
  refine ⟨hlaw, ?_⟩
  rw [hlaw]
  clear hpoly hlaw q₁ q₂ hu hv
  constructor
  · intro hmin1
    have hprod1 : s₁ ^ 2 * s₂ ^ 2 * (1 - dot ^ 2) = 1 := by linarith
    have hsos : c₁ ^ 2 + (s₁ * c₂) ^ 2 + (s₁ * s₂ * dot) ^ 2 = 0 := by
      have hid : c₁ ^ 2 + (s₁ * c₂) ^ 2 + (s₁ * s₂ * dot) ^ 2 =
          (c₁ ^ 2 + s₁ ^ 2) + s₁ ^ 2 * (c₂ ^ 2 + s₂ ^ 2 - 1) -
            (s₁ ^ 2 * s₂ ^ 2 * (1 - dot ^ 2) - 1) - 1 := by ring
      rw [hid, h1, h2, hprod1]; ring
    have hc₁0 : c₁ ^ 2 = 0 := by
      linarith [sq_nonneg c₁, sq_nonneg (s₁ * c₂), sq_nonneg (s₁ * s₂ * dot), hsos]
    have hs₁_eq1 : s₁ ^ 2 = 1 := by linarith [h1, hc₁0]
    have hsc0 : s₁ ^ 2 * c₂ ^ 2 = 0 := by
      have h0 : (s₁ * c₂) ^ 2 = 0 := by
        linarith [sq_nonneg c₁, sq_nonneg (s₁ * c₂), sq_nonneg (s₁ * s₂ * dot), hsos]
      calc s₁ ^ 2 * c₂ ^ 2 = (s₁ * c₂) ^ 2 := by ring
        _ = 0 := h0
    rw [hs₁_eq1, one_mul] at hsc0
    have hs₂_eq1 : s₂ ^ 2 = 1 := by linarith [h2, hsc0]
    have hsd0 : s₁ ^ 2 * s₂ ^ 2 * dot ^ 2 = 0 := by
      have h0 : (s₁ * s₂ * dot) ^ 2 = 0 := by
        linarith [sq_nonneg c₁, sq_nonneg (s₁ * c₂), sq_nonneg (s₁ * s₂ * dot), hsos]
      calc s₁ ^ 2 * s₂ ^ 2 * dot ^ 2 = (s₁ * s₂ * dot) ^ 2 := by ring
        _ = 0 := h0
    rw [hs₁_eq1, hs₂_eq1, one_mul, one_mul] at hsd0
    exact ⟨hs₁_eq1, hs₂_eq1, sq_eq_zero_iff.mp hsd0⟩
  · rintro ⟨hs₁, hs₂, hd0⟩
    rw [hs₁, hs₂, hd0]; norm_num

/-! ### `§53.20` Pinned-Plaquette Shift Variation, `§54.3` Flux-Ratio Bound, & Hadamard Guard -/

private lemma ttcd_hasDerivAt_finset_sum {ι : Type*}
    (s : Finset ι) (u : ι → ℝ → ℝ) (u' : ι → ℝ) (x : ℝ)
    (hu : ∀ i ∈ s, HasDerivAt (u i) (u' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ s, u i y) (∑ i ∈ s, u' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- **TTCD4f (`su2_pinnedPlaq_zeroCurl_shift_action_secondDeriv` — `Reading Log §53.20`):**
    First and second variations of the plaquette deficit `β * ∑_i (1 - cos(φ i + α))` along a
    uniform angle shift `α`: zero-curl `∑_i sin(φ i) = 0` gives criticality at `α = 0` and second
    derivative `β * ∑_i cos(φ i)` (`< 0` when rough negative cosines dominate, `> 0` in the cold
    bulk `|φ i| < π / 2`). -/
theorem su2_pinnedPlaq_zeroCurl_shift_action_secondDeriv
    {ι : Type*} [Fintype ι]
    (β : ℝ) (φ : ι → ℝ) :
    let S_def : ℝ → ℝ := fun α ↦ β * ∑ i : ι, (1 - Real.cos (φ i + α))
    let S_d1 : ℝ → ℝ := fun α ↦ β * ∑ i : ι, Real.sin (φ i + α)
    let S_d2 : ℝ → ℝ := fun α ↦ β * ∑ i : ι, Real.cos (φ i + α)
    (∀ α : ℝ, HasDerivAt S_def (S_d1 α) α ∧ HasDerivAt S_d1 (S_d2 α) α) ∧
    ((∑ i : ι, Real.sin (φ i)) = 0 →
      S_d1 0 = 0 ∧
      S_d2 0 = β * ∑ i : ι, Real.cos (φ i) ∧
      (0 < β → (∑ i : ι, Real.cos (φ i)) < 0 → S_d2 0 < 0) ∧
      (0 < β → Nonempty ι → (∀ i : ι, |φ i| < Real.pi / 2) → 0 < S_d2 0)) := by
  dsimp only
  let S_def : ℝ → ℝ := fun α ↦ β * ∑ i : ι, (1 - Real.cos (φ i + α))
  let S_d1 : ℝ → ℝ := fun α ↦ β * ∑ i : ι, Real.sin (φ i + α)
  let S_d2 : ℝ → ℝ := fun α ↦ β * ∑ i : ι, Real.cos (φ i + α)
  refine ⟨fun α ↦ ⟨?_, ?_⟩, fun hcurl ↦ ?_⟩
  · have hsum := ttcd_hasDerivAt_finset_sum Finset.univ
      (fun i y ↦ 1 - Real.cos (φ i + y)) (fun i ↦ Real.sin (φ i + α)) α
      (fun i _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ φ i + y) 1 α :=
          ((hasDerivAt_const α (φ i)).add (hasDerivAt_id α)).congr_deriv (by ring)
        have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (φ i + y)) (-Real.sin (φ i + α)) α :=
          ((Real.hasDerivAt_cos (φ i + α)).comp α hlin).congr_deriv (by ring)
        exact ((hasDerivAt_const α (1 : ℝ)).sub hcos).congr_deriv (by ring))
    exact hsum.const_mul β
  · have hsum := ttcd_hasDerivAt_finset_sum Finset.univ
      (fun i y ↦ Real.sin (φ i + y)) (fun i ↦ Real.cos (φ i + α)) α
      (fun i _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ φ i + y) 1 α :=
          ((hasDerivAt_const α (φ i)).add (hasDerivAt_id α)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin (φ i + α)).comp α hlin).congr_deriv (by ring))
    exact hsum.const_mul β
  · have hd1_0 : S_d1 0 = 0 := by
      dsimp [S_d1]; simp_rw [add_zero]; rw [hcurl, mul_zero]
    have hd2_0 : S_d2 0 = β * ∑ i : ι, Real.cos (φ i) := by
      dsimp [S_d2]; simp_rw [add_zero]
    refine ⟨hd1_0, hd2_0,
      fun hβ hneg ↦ by simp_rw [add_zero]; exact mul_neg_of_pos_of_neg hβ hneg,
      fun hβ hne hcold ↦ ?_⟩
    simp_rw [add_zero]
    have hsum_pos : 0 < ∑ i : ι, Real.cos (φ i) :=
      Finset.sum_pos (fun i _ ↦ Real.cos_pos_of_mem_Ioo (abs_lt.mp (hcold i)))
        (Finset.univ_nonempty_iff.mpr hne)
    exact mul_pos hβ hsum_pos

/-- **TTCD4g (`fluxRatio_firstDeriv_intervalIntegral_and_abs_le` — `Reading Log §54.3`):**
    Fundamental-theorem-of-calculus Duhamel integration of a differentiable flux-ratio path
    `R : ℝ → ℝ` across `[0, 1]`: `∫_0^1 R'(s) ds = R 1 - R 0` and `|R 1 - R 0| ≤ B_deriv`. -/
theorem fluxRatio_firstDeriv_intervalIntegral_and_abs_le
    (R R' : ℝ → ℝ) {B_deriv : ℝ}
    (hcont : ContinuousOn R' (Set.uIcc 0 1))
    (hderiv : ∀ s ∈ Set.uIcc 0 1, HasDerivAt R (R' s) s)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |R' s| ≤ B_deriv) :
    (∫ s in (0 : ℝ)..1, R' s) = R 1 - R 0 ∧
    |R 1 - R 0| ≤ B_deriv ∧
    R 0 - B_deriv ≤ R 1 ∧
    R 1 ≤ R 0 + B_deriv := by
  have hint : IntervalIntegrable R' MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable
  have hftc : (∫ s in (0 : ℝ)..1, R' s) = R 1 - R 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := R) (f' := R') (a := 0) (b := 1)
      hderiv hint
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖R' s‖ ≤ B_deriv := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs]
    exact hbd s ⟨hs.1.le, hs.2⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hftc, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
  have habs := abs_le.mp hnorm
  exact ⟨hftc, hnorm, by linarith, by linarith⟩

/-- **TTCD4h (`hadamard_zeroFree_expCos_deconfinement_guard` — `#173` Deconfinement Guard):**
    For EVERY real coupling `β : ℝ` (including hot `4D U(1)` deconfined Coulomb phases!), the exact
    1-plaquette Bessel/partition integral satisfies `2 * π * exp(-|β|) ≤ ∫_{-π}^π exp(β cos θ) dθ`
    and `0 < ∫_{-π}^π exp(β cos θ) dθ`, witnessing why real-`β` zero-freeness of `Z_Λ` alone cannot
    rule out massless `U(1)` deconfinement without quantitative complex-strip Lee–Yang control. -/
theorem hadamard_zeroFree_expCos_deconfinement_guard (β : ℝ) :
    2 * Real.pi * Real.exp (-|β|) ≤
      (∫ θ in (-Real.pi)..Real.pi, Real.exp (β * Real.cos θ)) ∧
    0 < ∫ θ in (-Real.pi)..Real.pi, Real.exp (β * Real.cos θ) := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (β * Real.cos θ)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      Real.exp (-|β|) ≤ Real.exp (β * Real.cos θ) := by
    intro θ _
    apply Real.exp_le_exp.mpr
    have habs : |β * Real.cos θ| ≤ |β| := by
      rw [abs_mul]
      calc |β| * |Real.cos θ| ≤ |β| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg β)
        _ = |β| := mul_one _
    exact neg_le_of_abs_le habs
  have hmono := intervalIntegral.integral_mono_on hle_pi
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := Real.exp (-|β|)))
    (hcont.intervalIntegrable (-Real.pi) Real.pi)
    hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hrew : (Real.pi - -Real.pi) * Real.exp (-|β|) = 2 * Real.pi * Real.exp (-|β|) := by ring
  rw [hrew] at hmono
  have hpos : 0 < 2 * Real.pi * Real.exp (-|β|) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _)
  exact ⟨hmono, lt_of_lt_of_le hpos hmono⟩

end

end TTCD4Scope

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4D
