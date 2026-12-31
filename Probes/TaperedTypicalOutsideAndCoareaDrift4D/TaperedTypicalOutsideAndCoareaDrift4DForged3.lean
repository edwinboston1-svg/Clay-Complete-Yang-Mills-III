/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

noncomputable section

/-- Negative control 3: weakens `(hθ_pos : 0 < θ)` to `(hθ_bad : 0 ≤ θ)` in
    `tapered_typical_outside_operatorSq_tb` (reflecting `θ = 0` trapped bad-set drift). Must be
    refused by Lean (`LEAN_RC=1`, 1 error). -/
theorem forged_zero_escape_drift
    {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W m_w M_w)
    (B : ι → Finset S) (NI : S → S → Prop) (N_int : S → Finset S)
    (w : ι → S → ℝ)
    {n_cov D_int : ℕ} (hn_pos : 1 ≤ n_cov)
    {A₁ A₂ ε_tap σ_bar θ v : ℝ}
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hε_nn : 0 ≤ ε_tap)
    (hσ_pos : 0 < σ_bar) (hθ_bad : 0 ≤ θ) (hv_nn : 0 ≤ v)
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
      Measure.gibbs μ W (fun ω ↦ (∑ s : S, (g ω - Measure.condExp μ W s g ω)) ^ 2) :=
  tapered_typical_outside_operatorSq_tb μ hW B NI N_int w hn_pos hA₁ hA₂ hε_nn
    hσ_pos hθ_bad hv_nn hw_nn hw_supp hw_sum1 hw_sum2 hw_diff hcov_le hni_symm
    hdeg_sub hdeg_card V hV σ hσ_obs hσ_pos_nn hdrift_R hdrift_all hg hni_comm
    Q_patch hQ_obs hQ_proj_σ hQ_fibre

end

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4DForged3
