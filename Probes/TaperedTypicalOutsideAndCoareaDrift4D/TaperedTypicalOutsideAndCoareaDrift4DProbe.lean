/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TaperedTypicalOutsideAndCoareaDrift4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false

namespace Aperanton.TaperedTypicalOutsideAndCoareaDrift4DProbe

open MeasureTheory Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.TaperedTypicalOutsideAndCoareaDrift4D

noncomputable section

/-- `K1`: exercises `sineTapered_torus_operatorSq_of_patch_gap`,
    `parabolaTapered_torus_operatorSq_of_patch_gap`, `tapered_dressedCutMid_poincare_of_patch_gap`,
    and `massive_yukawa_scale_pin_and_z2_choir_volume_fibre`. -/
theorem probe_K1
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {L r₀ m : ℕ} (hr₀ : 2 ≤ r₀) (hm : 1 ≤ m) (hmN : ∀ μ : Fin 4, m < N μ)
    {W_su3 : (Link4D N → SUNGroup 3) → ℝ} {m_w M_w : ℝ} (hW : Measure.Weight W_su3 m_w M_w)
    (NI : Link4D N → Link4D N → Prop) (N_int : Link4D N → Finset (Link4D N))
    {D_int : ℕ} {Γ : ℝ} (hΓ_nn : 0 ≤ Γ)
    (hni_symm : ∀ s t, NI s t → NI t s)
    (hnear : ∀ s t : Link4D N, s ≠ t → ¬ NI s t →
      ∀ μ : Fin 4, TorusAxisNear (N μ) r₀ (s.1 μ) (t.1 μ))
    (hdeg_sub : ∀ s t : Link4D N, s ≠ t → ¬ NI s t → t ∈ N_int s)
    (hdeg_card : ∀ s : Link4D N, (N_int s).card ≤ D_int)
    {g : (Link4D N → SUNGroup 3) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg)
    (hni_ip : ∀ s t : Link4D N, s ≠ t → NI s t →
      0 ≤ Measure.gibbs (probHaar (SUNGroup 3)) W_su3
        (fun ω ↦ (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω) *
          (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 t g ω)))
    (Q_patch : Site4D N → (Link4D N → SUNGroup 3) → ℝ) {KQ : ℝ}
    (hQ_obs : ∀ x₀ : Site4D N, Measure.Obs (Q_patch x₀) KQ)
    (hQ_proj : ∀ (x₀ : Site4D N), ∀ s ∈ cubeLinkPatch4D m x₀,
      Measure.gibbs (probHaar (SUNGroup 3)) W_su3
        (fun ω ↦ Q_patch x₀ ω * (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω)) =
        Measure.gibbs (probHaar (SUNGroup 3)) W_su3
          (fun ω ↦ (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω) ^ 2))
    (hQ_poinc : ∀ x₀ : Site4D N,
      Γ * Measure.gibbs (probHaar (SUNGroup 3)) W_su3 (fun ω ↦ (Q_patch x₀ ω) ^ 2) ≤
        ∑ s ∈ cubeLinkPatch4D m x₀,
          Measure.gibbs (probHaar (SUNGroup 3)) W_su3
            (fun ω ↦ (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω) ^ 2))
    {s_act : SUNGroup 3 → ℝ} (hs : Continuous s_act) {b : ℝ} (hb : ∀ x, |s_act x| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → SUNGroup 3) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    (hpatch_dc : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
      {h : (cubeLinkPatch4D m x₀ → SUNGroup 3) → ℝ} {Kh : ℝ},
      Measure.Obs h Kh →
      Γ * gibbsVar (probHaar (SUNGroup 3))
          (fun σ : cubeLinkPatch4D m x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s_act β c_rect Φ τ u (patchUpdate ω σ)) h ≤
        heatBathDirichlet (probHaar (SUNGroup 3))
          (fun σ : cubeLinkPatch4D m x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s_act β c_rect Φ τ u (patchUpdate ω σ)) h)
    (hγ_pos : 0 < (8 / Real.pi ^ 2) ^ 4 * Γ -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) :
    ((((8 / Real.pi ^ 2) ^ 4 * Γ) -
        (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * (D_int : ℝ)) *
      heatBathDirichlet (probHaar (SUNGroup 3)) W_su3 g ≤
      Measure.gibbs (probHaar (SUNGroup 3)) W_su3
        (fun ω ↦ (∑ s : Link4D N,
          (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω)) ^ 2)) ∧
    ((((5 / 6 : ℝ) ^ 4 * Γ) -
        (20 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) * (D_int : ℝ)) *
      heatBathDirichlet (probHaar (SUNGroup 3)) W_su3 g ≤
      Measure.gibbs (probHaar (SUNGroup 3)) W_su3
        (fun ω ↦ (∑ s : Link4D N,
          (g ω - Measure.condExp (probHaar (SUNGroup 3)) W_su3 s g ω)) ^ 2)) ∧
    (((8 / Real.pi ^ 2) ^ 4 * Γ -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) *
      gibbsVar (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s_act β c_rect Φ τ u) g ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s_act β c_rect Φ τ u) g) ∧
    (6 * Real.exp (-(8 : ℝ)) < 1 / 80 ∧
      ¬ (6 * Real.exp 0 < (1 / 80 : ℝ)) ∧
      ¬ (6 * 1 ^ 2 < 2 * 1 ^ 3 + 3 * 1 ^ 2) ∧
      6 * 2 ^ 2 < 2 * 2 ^ 3 + 3 * 2 ^ 2) := by
  have hsine := sineTapered_torus_operatorSq_of_patch_gap (probHaar (SUNGroup 3)) hW NI N_int
    hm hmN hΓ_nn hni_symm hnear hdeg_sub hdeg_card hg hni_ip Q_patch hQ_obs hQ_proj hQ_poinc
  have hpar := parabolaTapered_torus_operatorSq_of_patch_gap (probHaar (SUNGroup 3)) hW NI N_int
    hm hmN hΓ_nn hni_symm hnear hdeg_sub hdeg_card hg hni_ip Q_patch hQ_obs hQ_proj hQ_poinc
  have hdc := tapered_dressedCutMid_poincare_of_patch_gap hr₀ hm hmN hs hb β c_rect hΦ hΦb τ u
    hpatch_dc hγ_pos hg
  have hpin := massive_yukawa_scale_pin_and_z2_choir_volume_fibre
  exact ⟨hsine, hpar, hdc,
    ⟨by simpa using hpin.2.2.1.1 (N := 8) (m_gap := 1) (by norm_num),
     hpin.2.2.1.2, hpin.2.2.2.2.1.2.2.2.2, hpin.2.2.2.2.2 (by norm_num)⟩⟩

/-- `K2`: exercises `barta_dirichlet_ceiling_of_lyapunov_drift`,
    `tapered_typical_outside_operatorSq_tb`, `exercised_stickyTrap_tb_pos_while_worstOutside_zero`,
    `z2Ring3_exact_operatorSq_ratio_and_tb_ceiling`, and
    `window_dressedCutMid_poincare_of_fenced_roughSet_tb`. -/
theorem probe_K2
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {L r₀ m_patch : ℕ} (hr₀ : 2 ≤ r₀) (hrm : r₀ < m_patch)
    (hmN : ∀ ρ : Fin 4, m_patch < N ρ)
    {s : SUNGroup 3 → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β_floor β_target β : ℝ} (hβ_mem : β ∈ Set.Icc β_floor β_target)
    (c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → SUNGroup 3) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (τ u : ℝ)
    {σ_bar θ v : ℝ} (hσ_pos : 0 < σ_bar) (hθ_pos : 0 < θ) (hv_nn : 0 ≤ v)
    (σ : Site4D N → (Link4D N → SUNGroup 3) → ℝ) {Kσ : ℝ}
    (hσ_obs : ∀ x₀ : Site4D N, Measure.Obs (σ x₀) Kσ)
    (hσ_nn : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3), 0 ≤ σ x₀ ω)
    (hσ_out : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
      (τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3),
      σ x₀ (patchUpdate ω τ_p) = σ x₀ ω)
    (hpoinc_out : ∀ (x₀ : Site4D N) (ω : Link4D N → SUNGroup 3)
      {h : (cubeLinkPatch4D m_patch x₀ → SUNGroup 3) → ℝ} {Kh : ℝ},
      Measure.Obs h Kh →
      (σ x₀ ω) ^ 2 * gibbsVar (probHaar (SUNGroup 3))
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h ≤
        heatBathDirichlet (probHaar (SUNGroup 3))
          (fun τ_p : cubeLinkPatch4D m_patch x₀ → SUNGroup 3 ↦
            dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u (patchUpdate ω τ_p)) h)
    (V : Link4D N → (Link4D N → SUNGroup 3) → ℝ) {m_v M_v : ℝ}
    (hV : ∀ e : Link4D N, Measure.Weight (V e) m_v M_v)
    (hdrift_R : ∀ (e : Link4D N) (ω : Link4D N → SUNGroup 3),
      taperedRootGapAvg (sineTaper4DTorus N m_patch)
        ((Real.cos ((Real.pi / ((m_patch : ℝ) + 1)) / 2) /
          Real.sin ((Real.pi / ((m_patch : ℝ) + 1)) / 2)) ^ 4) σ e ω < σ_bar →
      θ * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hdrift_all : ∀ (e : Link4D N) (ω : Link4D N → SUNGroup 3),
      -v * V e ω ≤ ∑ e' : Link4D N,
        (V e ω - Measure.condExp (probHaar (SUNGroup 3))
          (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) e' (V e) ω))
    (hγ_pos : 0 < (((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ)))
    {f : (Link4D N → SUNGroup 3) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    (∃ (W_st : (Fin 13 × Bool → Bool) → ℝ)
        (_B : Fin 13 → Finset (Fin 13 × Bool))
        (_w : Fin 13 → (Fin 13 × Bool) → ℝ)
        (σ_st : Fin 13 → (Fin 13 × Bool → Bool) → ℝ),
      σ_st 0 (fun _ ↦ false) = 0 ∧
      ∀ {h : (Fin 13 × Bool → Bool) → ℝ} {Kh : ℝ}, Measure.Obs h Kh →
        (159 / 2549 : ℝ) * gibbsVar boolUnifMeas W_st h ≤
          heatBathDirichlet boolUnifMeas W_st h) ∧
    6 / (3 * Real.exp (4 * (1 : ℝ)) + 2) < 2 * Real.exp (-4 * (1 : ℝ)) ∧
    θ * Measure.gibbs boolUnifMeas (z2Ring3Weight 1) (fun _ : Fin 3 → Bool ↦ (0 : ℝ) ^ 2) ≤
      heatBathDirichlet boolUnifMeas (z2Ring3Weight 1) (fun _ ↦ 0) ∧
    ((((8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 *
        (1 - (4 * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) + 2 * v) / θ) -
      (2 * Real.pi ^ 2 * (r₀ : ℝ) ^ 2 / ((m_patch : ℝ) + 1) ^ 2) *
        (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8)) /
        (1 + 2 * (8 / Real.pi ^ 2) ^ 4 * σ_bar ^ 2 / θ))) *
      gibbsVar (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f ≤
      heatBathDirichlet (probHaar (SUNGroup 3))
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) f := by
  obtain ⟨W_st, B_st, w_st, σ_st, _, _, _, hσ0, _, _, hpoinc_st⟩ :=
    exercised_stickyTrap_tb_pos_while_worstOutside_zero
  have hring := z2Ring3_exact_operatorSq_ratio_and_tb_ceiling (β := 1) zero_le_one
  have hbarta := barta_dirichlet_ceiling_of_lyapunov_drift boolUnifMeas hring.1 hring.1
    (R := ∅) (θ := θ) (fun _ h ↦ False.elim h) (obs_const 0) (fun _ _ ↦ rfl)
  have hwin := window_dressedCutMid_poincare_of_fenced_roughSet_tb
    hr₀ hrm hmN hs hb hβ_mem c_rect hΦ hΦb τ u hσ_pos hθ_pos hv_nn
    σ hσ_obs hσ_nn hσ_out hpoinc_out V hV hdrift_R hdrift_all hγ_pos hf
  exact ⟨⟨W_st, B_st, w_st, σ_st, hσ0, hpoinc_st⟩, hring.2.2.2.1, hbarta, hwin⟩

/-- `K3`: exercises `torus_codim_patch_obstruction_dichotomy` (`p = 2 < 4` vs `p = 4 = 4`),
    `block_tapered_typical_outside_operatorSq_tb`, `hyperagoge_glass_single_vs_pair_escape`,
    `coarea_hinged_lyapunov_drift`, `su2Mixed_minusOne_localMax_iff_lt_two_mul`, and
    `dividedSheet_noncritical_vs_uniformFlux_critical_and_rate_fence`. -/
theorem probe_K3 :
    ((∃ c : Fin 4 → ZMod 8,
        let z := torusSubtorusChain ({0, 1} : Finset (Fin 4)) c
        (∀ x ∈ torusCubePatchD 3 (fun _ : Fin 4 ↦ (0 : ZMod 8)), z x = 0) ∧
        (8 : ℤ) ≤ ∑ x : Fin 4 → ZMod 8, z x) ∧
      (∀ z : (Fin 4 → ZMod 8) → ℤ,
        (∀ (μ : Fin 4) (x : Fin 4 → ZMod 8), z (Function.update x μ (x μ + 1)) = z x) →
        (∀ x ∈ torusCubePatchD 3 (fun _ : Fin 4 ↦ (0 : ZMod 8)), z x = 0) →
        ∀ y : Fin 4 → ZMod 8, z y = 0)) ∧
    (1 / (Real.exp (2 * (1 : ℝ)) + 1) < Real.exp (-2 * (1 : ℝ)) ∧
      (1 / 4 : ℝ) <
        hyperagogeGlassWeight2 1 (fun _ ↦ true) /
          ∑ ω : Fin 2 → Bool, hyperagogeGlassWeight2 1 ω) ∧
    (∃ δ > 0, ∀ φ : ℝ, 0 < |φ - Real.pi| → |φ - Real.pi| < δ →
      su2MixedClassPotential 0 1 φ < su2MixedClassPotential 0 1 Real.pi) ∧
    (128 * (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))) ^ 2 = 512 ∧
      8 * Real.pi * ((2 : ℕ) : ℝ) ^ 2 / ((4 : ℕ) : ℝ) ^ 2 < 72) ∧
    (Measure.Weight (coareaHingedWeight 1 1 (fun _ : Fin 1 → Bool ↦ (0 : ℝ))) 1 (Real.exp 1)) ∧
    (((1 ^ 2 / ((1 : ℕ) * (1 : ℝ)) * (1 / 2) ^ 2 * (1 - (4 * (0 : ℕ) + 2 * 0) / 1) -
        0 * (0 : ℕ)) / (1 + 2 * (1 ^ 2 / ((1 : ℕ) * (1 : ℝ))) * (1 / 2) ^ 2 / 1)) *
      blockDirichlet boolUnifMeas (fun _ : Fin 1 → Bool ↦ (1 : ℝ))
        (fun (_ : Fin 1) (f : (Fin 1 → Bool) → ℝ) ↦ f) (fun _ ↦ 0) ≤
      Measure.gibbs boolUnifMeas (fun _ : Fin 1 → Bool ↦ (1 : ℝ))
        (fun ω ↦ (∑ a : Fin 1, ((fun _ ↦ (0 : ℝ)) ω -
          (fun (_ : Fin 1) (f : (Fin 1 → Bool) → ℝ) ↦ f) a (fun _ ↦ 0) ω)) ^ 2)) := by
  have hcodim := torus_codim_patch_obstruction_dichotomy (d := 4) (L := 8) (m := 3)
    (by norm_num) (by norm_num)
  have hcard01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  obtain ⟨c, hvan_c, _, _, hge_L⟩ :=
    hcodim.1 (fun _ ↦ 0) ({0, 1} : Finset (Fin 4)) hcard01 (by norm_num) (by norm_num)
  have hglass := hyperagoge_glass_single_vs_pair_escape (β := 1) zero_lt_one
  have hso3 := (su2Mixed_minusOne_localMax_iff_lt_two_mul 0 1).1 (by norm_num)
  have hflux := dividedSheet_noncritical_vs_uniformFlux_critical_and_rate_fence
  have hW1 : Measure.Weight (fun _ : Fin 1 → Bool ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hcoarea := coarea_hinged_lyapunov_drift boolUnifMeas hW1
    (η := 1) (F₁ := 1) (F_max := 1) (Δ_F := 0) (δ_drop := 1) (p_up := 0) (q_down := 0)
    (m_rep := 0) zero_le_one zero_le_one le_rfl zero_lt_one le_rfl le_rfl
    (fun _ ↦ 0) measurable_const (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) ∅
    (fun _ _ _ _ ↦ rfl) (fun _ hs ↦ False.elim (Finset.notMem_empty _ hs))
    (fun _ hs ↦ False.elim (Finset.notMem_empty _ hs))
  have hproj : GibbsProjFamily boolUnifMeas hW1
      (fun (_ : Fin 1) (f : (Fin 1 → Bool) → ℝ) ↦ f) :=
    { obs := fun _ {_ _} hf ↦ hf
      const_one := fun _ _ ↦ rfl
      add := fun _ {_ _ _ _} _ _ _ ↦ rfl
      smul := fun _ _ {_ _} _ _ ↦ rfl
      nonneg := fun _ {_ _} _ hnn ω ↦ hnn ω
      pull := fun _ {_ _ _ _} _ _ _ ↦ rfl
      tower := fun _ {_ _} _ ↦ rfl }
  have hblk := block_tapered_typical_outside_operatorSq_tb boolUnifMeas hW1 hproj
    (fun _ : Fin 1 ↦ Finset.univ) (fun _ _ ↦ True) (fun _ ↦ ∅)
    (fun _ _ ↦ 1) (n_cov := 1) (D_blk := 0)
    (A₁ := 1) (A₂ := 1) (ε_tap := 0) (σ_bar := 1 / 2) (θ := 1) (v := 0)
    (by decide) zero_lt_one zero_lt_one le_rfl (by norm_num) zero_lt_one le_rfl
    (fun _ _ ↦ zero_le_one) (fun _ a ha ↦ False.elim (ha (Finset.mem_univ a)))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ _ hni ↦ False.elim (hni trivial))
    (fun x ↦ by fin_cases x; simp) (fun _ _ _ ↦ trivial)
    (fun _ _ _ hni ↦ False.elim (hni trivial)) (fun _ ↦ by simp)
    (fun _ _ ↦ 1) (fun _ ↦ hW1) (fun _ _ ↦ 1) (fun _ ↦ obs_const 1)
    (fun _ _ ↦ zero_le_one)
    (fun _ _ hlt ↦ by
      unfold blockTaperedRootGapAvg at hlt; simp at hlt; norm_num at hlt)
    (fun _ _ ↦ by simp)
    (obs_const 0) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ 0) (fun _ ↦ obs_const 0)
    (fun _ _ _ ↦ by simp [Measure.gibbs])
    (fun _ ↦ by simp [Measure.gibbs])
  exact ⟨⟨⟨c, hvan_c, hge_L⟩, hcodim.2 (fun _ ↦ 0)⟩,
    ⟨(hglass.1 0).2, hglass.2.2⟩, hso3,
    ⟨hflux.1.2.1, hflux.2.2 (by norm_num) (by norm_num)⟩,
    by simpa using hcoarea.2.1, hblk⟩

/-- `K4`: exercises `eightTwist_entropy_add_kl_and_pinsker_flux_upper`,
    `spectral_swapDefect_participation_and_wedge2`, `eightTwist_flux_tightFrame_parseval`,
    `su2_quaternion_commutator_halfTrace_and_quarterTurn_iff`,
    `su2_pinnedPlaq_zeroCurl_shift_action_secondDeriv`,
    `fluxRatio_firstDeriv_intervalIntegral_and_abs_le`, and
    `hadamard_zeroFree_expCos_deconfinement_guard`. -/
theorem probe_K4 :
    (shannonEntFin (fun _ : Fin 3 → Bool ↦ (1 / 8 : ℝ)) +
        klDivFin (fun _ : Fin 3 → Bool ↦ (1 / 8 : ℝ)) (fun _ ↦ (1 / 8 : ℝ)) = Real.log 8) ∧
    (let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2;
      1 ≤ ∑ i : Fin 2, (r i) ^ 2 ∧ (∑ i : Fin 2, (r i) ^ 2) ≤ ∑ i : Fin 2, r i) ∧
    (8 * (∑ _k : Fin 3 → Bool, (1 : ℝ) ^ 2) / (∑ _k : Fin 3 → Bool, (1 : ℝ)) ^ 2 =
      1 + ∑ e ∈ Finset.univ.erase (fun _ : Fin 3 ↦ false),
        ((∑ k : Fin 3 → Bool, z2TwistChar3 e k * (1 : ℝ)) /
          (∑ k : Fin 3 → Bool, z2TwistChar3 (fun _ ↦ false) k * (1 : ℝ))) ^ 2) ∧
    ((su2QuatMul4 (su2QuatMul4 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
        (su2QuatMul4 (su2QuatConj4 ⟨0, 1, 0, 0⟩) (su2QuatConj4 ⟨0, 0, 1, 0⟩))).w = -1) ∧
    ((1 : ℝ) * ∑ _i : Fin 1, Real.cos Real.pi < 0) ∧
    (|((1 : ℝ) - 0)| ≤ (1 : ℝ)) ∧
    0 < ∫ θ in (-Real.pi)..Real.pi, Real.exp ((1 : ℝ) * Real.cos θ) := by
  have hpinsk := eightTwist_entropy_add_kl_and_pinsker_flux_upper
    (fun _ ↦ (1 / 8 : ℝ)) (fun _ ↦ by norm_num)
    (by
      have hc : Fintype.card (Fin 3 → Bool) = 8 := by decide
      rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]; norm_num)
  have hpart := spectral_swapDefect_participation_and_wedge2
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 1 / 2) 0
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (by simp)
  have hpars := eightTwist_flux_tightFrame_parseval (fun _ ↦ (1 : ℝ)) (by
    have hc : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]; norm_num)
  have hquat := su2_quaternion_commutator_halfTrace_and_quarterTurn_iff
    (c₁ := 0) (s₁ := 1) (c₂ := 0) (s₂ := 1)
    (u₀ := 1) (u₁ := 0) (u₂ := 0) (v₀ := 0) (v₁ := 1) (v₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpin_p := su2_pinnedPlaq_zeroCurl_shift_action_secondDeriv (1 : ℝ) (fun _ : Fin 1 ↦ Real.pi)
  have hp_neg : (1 : ℝ) * ∑ _i : Fin 1, Real.cos Real.pi < 0 := by
    have h0 := (hpin_p.2 (by simp [Real.sin_pi])).2.2.1 zero_lt_one (by simp [Real.cos_pi])
    simp only [add_zero] at h0
    exact h0
  have hftc := fluxRatio_firstDeriv_intervalIntegral_and_abs_le
    (fun s : ℝ ↦ s) (fun _ : ℝ ↦ (1 : ℝ)) (B_deriv := 1)
    continuousOn_const (fun s _ ↦ hasDerivAt_id s) (fun _ _ ↦ by norm_num)
  have hhad := hadamard_zeroFree_expCos_deconfinement_guard 1
  refine ⟨hpinsk.1, ⟨hpart.1, hpart.2.1⟩, hpars, ?_, hp_neg, hftc.2.1, hhad.2⟩
  have h1 := hquat.2.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  simpa using h1

end

end Aperanton.TaperedTypicalOutsideAndCoareaDrift4DProbe
