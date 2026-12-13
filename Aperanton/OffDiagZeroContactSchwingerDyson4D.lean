/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.CentreFluxEater4D

/-!
# Off-Diagonal Zero-Contact Lattice Schwinger–Dyson Identities and `hward_G` Anomaly Reduction
(`Aperanton.OffDiagZeroContactSchwingerDyson4D`, `OZSD1`–`OZSD4`)

## Honest Scope & Attribution (`Law 51`)
- **Status:** `(UNB)` is **not** proved. `52.8(2)` and `52.8(3)` (`52.5`) are **not** proved.
  `CLAY_STATEMENT_4D` remains `OPEN`. The four-dimensional continuum Yang–Mills mass gap is
  **not** proved.
- **Classical Attribution (`W = 0`):** Compact Haar left-invariance integration by parts
  (Schwinger 1951, Dyson 1949, Makeenko–Migdal 1979) and off-diagonal separation of contact
  terms in lattice Ward/Dyson–Schwinger equations (Caracciolo et al. 1989).
- **Purpose (Wall I `JW-3` / `hward_G` in `SubExpMGFFourLayerMasterWeld4D`):**
  Composes `LatticeStressSliceAndWard4D.ymExpect4D_linkMul_schwingerDyson` and
  `ymExpect4D_linkMul_schwingerDyson_infinitesimal` with multi-point link-disjoint spectator
  products and `OffDiagSchwartzSubmodule` separation:
  1. **`OZSD1` (`ymExpect4D_linkDisjoint_schwingerDyson_zero`):**
     For any continuous spectator observable `F` invariant under `linkMul e₀ g` (`∀ g U,
     F (linkMul e₀ g U) = F U`), both the finite-step Boltzmann shift `exp(ΔS) - 1` and the
     infinitesimal link Dyson–Schwinger equation `β * ∑_{p ∈ staple(e₀)} ds_p(U)` have
     **exact zero expectation** against `F` at every `(β, N)` — with **zero contact term**!
  2. **`OZSD2` (`finsetProd_linkMul_inv_and_schwingerDyson_zero`):**
     Extends `OZSD1` to arbitrary finite products `∏ i ∈ I, Φ i U` of `linkMul e₀`-invariant
     spectator observables (including multi-point off-diagonal channel insertions).
  3. **`OZSD3` (`offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff`):**
     Direct consumer bridge for `hward_G` on `OffDiagSchwartzSubmodule (m_ord + 1)`: whenever
     a localized lattice equation-of-motion operator `E_sd k` has zero correlation with
     separated spectators on `offDiagShell4D (m_ord + 1) δ` once `R_loc * a_lat k < δ`,
     replacing `D_ward k` (such as `latRenormSymDivStress`) by `D_ward k - E_sd k` leaves
     `latticeMixedSchwinger ... G_s.1` **identically unchanged** for all large `k`, reducing
     `hward_G` (`Tendsto ... (𝓝 0)`) to the pure local operator anomaly `D_ward k - E_sd k`.
  4. **`OZSD4` (`su2_offDiag_plaq_zero_vs_onDiag_shift_pos`):**
     Two-sided genuine 4D `SU2Group` (`cube4 L`, `2 ≤ L`) control proving exact vanishing
     (`= 0` for all `β : ℝ`) on a link-disjoint magnetic plaquette `(0, (1, 2))` versus strict
     positivity (`> 0` for all `β ≠ 0`) when the observable depends on the flipped link `e₀`!

## What this file does not prove

- `OZSD3` is a reduction: it takes the vanishing of the lattice mixed site correlation of the
  equation-of-motion operator off the diagonal (`hzero_offDiag`) as a hypothesis and does not prove
  it; it does not prove the Ward hypothesis `hward_G`.
- `(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
  is not proved.
-/

set_option autoImplicit false

namespace Aperanton.OffDiagZeroContactSchwingerDyson4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.CentreFluxEater4D
open Aperanton.Psychrotes
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ClayMillenniumSpec4D (OffDiagSchwartzSubmodule)
open Aperanton.ClayCompleteJaffeWittenTarget4D (latticeMixedSchwinger latticeMixedSiteCorr)
open Aperanton.ClayCompleteJaffeWittenTarget4D (latticeMixedSiteCorrSites)

noncomputable section

/-! ## Section 1 (`OZSD1`): Single-Link Zero-Contact Dyson–Schwinger Identity -/

/-- **`OZSD1` (`ymExpect4D_linkDisjoint_schwingerDyson_zero`, zero open hypotheses):**
    Whenever a continuous spectator `F : (Link4D N → G) → ℝ` does not depend on link
    `e₀` (`∀ g U, F (linkMul e₀ g U) = F U`), the Schwinger–Dyson contact term vanishes
    identically:
    1. Finite-step: `E_β[F(U) * (exp(ΔS_{β, e₀, g}(U)) - 1)] = 0` for all `g : G`;
    2. Infinitesimal: `E_β[F(U) * (β * ∑_{p ∈ linkStaplePlaquettes N e₀} ds_p p U)] = 0`. -/
theorem ymExpect4D_linkDisjoint_schwingerDyson_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (g : G) (U : Link4D N → G), F (linkMul e₀ g U) = F U) :
    (∀ g : G,
      ymExpect4D G s β N
        (fun U ↦ F U * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ (γ : ℝ → G), γ 0 = 1 →
      ∀ (ds_p : Plaquette4D N → (Link4D N → G) → ℝ),
      (∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p)) →
      ∀ {δ Ks : ℝ}, 0 < δ →
      (∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
        ∀ t ∈ Metric.ball 0 δ,
        ∃ dst : ℝ,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
          |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U)) →
      ymExpect4D G s β N
        (fun U ↦ F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0) := by
  refine ⟨?_, ?_⟩
  · intro g
    have hsd := (ymExpect4D_linkMul_schwingerDyson G (N := N) hs β e₀ g hF).2.1
    have hpt : (fun U : Link4D N → G ↦
        F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (F (linkMul e₀ g U) - F U)) =
        fun U ↦ F U * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) := by
      funext U
      rw [hF_inv g U, sub_self, add_zero]
    rwa [hpt] at hsd
  · intro γ hγ0 ds_p hds_cont δ Ks hδ hs_deriv
    have hF_deriv : ∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ →
        ∃ dFt : ℝ, HasDerivAt (fun τ ↦ F (linkMul e₀ (γ τ) U)) dFt t ∧
          |dFt| ≤ (0 : ℝ) ∧ (t = 0 → dFt = (fun _ : Link4D N → G ↦ (0 : ℝ)) U) := by
      intro U t _
      refine ⟨0, ?_, by norm_num, fun _ ↦ rfl⟩
      have hconst : (fun τ : ℝ ↦ F (linkMul e₀ (γ τ) U)) = fun _ ↦ F U :=
        funext fun τ ↦ hF_inv (γ τ) U
      rw [hconst]
      exact hasDerivAt_const t (F U)
    have hγ_cont : ∀ t : ℝ, Continuous (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U *
          (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U))) := by
      intro t
      exact (continuous_wilsonBoltzmann4D G hs β).mul
        ((hF.comp (continuous_linkMul_config e₀ (γ t))).mul
          (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hs β e₀ (γ t))))
    have hinf := ymExpect4D_linkMul_schwingerDyson_infinitesimal G (N := N) hs β e₀
      γ hγ0 hF continuous_const ds_p hds_cont hδ hF_deriv hs_deriv hγ_cont
    have hzero_add : (fun U : Link4D N → G ↦
        (0 : ℝ) + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) =
        fun U ↦ F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U) := by
      funext U; exact zero_add _
    rwa [hzero_add] at hinf

/-! ## Section 2 (`OZSD2`): Multi-Point Spectator Product Zero-Contact Dyson–Schwinger -/

/-- **`OZSD2` (`finsetProd_linkMul_inv_and_schwingerDyson_zero`, zero open hypotheses):**
    Any finite product `∏ i ∈ I, Φ i U` of continuous `linkMul e₀`-invariant spectator
    observables is continuous and `linkMul e₀`-invariant, and has exact zero finite-step and
    infinitesimal Dyson–Schwinger expectation at link `e₀` across every `(β, N)`. -/
theorem finsetProd_linkMul_inv_and_schwingerDyson_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    {ι : Type*} (I : Finset ι) (Φ : ι → (Link4D N → G) → ℝ)
    (hΦ_cont : ∀ i ∈ I, Continuous (Φ i))
    (hΦ_inv : ∀ i ∈ I, ∀ (g : G) (U : Link4D N → G), Φ i (linkMul e₀ g U) = Φ i U) :
    (∀ (g : G) (U : Link4D N → G),
      (∏ i ∈ I, Φ i (linkMul e₀ g U)) = ∏ i ∈ I, Φ i U) ∧
    (∀ g : G,
      ymExpect4D G s β N
        (fun U ↦ (∏ i ∈ I, Φ i U) *
          (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ (γ : ℝ → G), γ 0 = 1 →
      ∀ (ds_p : Plaquette4D N → (Link4D N → G) → ℝ),
      (∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p)) →
      ∀ {δ Ks : ℝ}, 0 < δ →
      (∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
        ∀ t ∈ Metric.ball 0 δ,
        ∃ dst : ℝ,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
          |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U)) →
      ymExpect4D G s β N
        (fun U ↦ (∏ i ∈ I, Φ i U) *
          (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0) := by
  have hprod_cont : Continuous (fun U : Link4D N → G ↦ ∏ i ∈ I, Φ i U) :=
    continuous_finsetProd I hΦ_cont
  have hprod_inv : ∀ (g : G) (U : Link4D N → G),
      (∏ i ∈ I, Φ i (linkMul e₀ g U)) = ∏ i ∈ I, Φ i U := fun g U ↦
    Finset.prod_congr rfl fun i hi ↦ hΦ_inv i hi g U
  have hoz := ymExpect4D_linkDisjoint_schwingerDyson_zero hs β e₀ hprod_cont hprod_inv
  exact ⟨hprod_inv, hoz.1, hoz.2⟩

/-! ## Section 3 (`OZSD3`): Off-Diagonal `latticeMixedSchwinger` Anomaly Reduction (`hward_G`) -/

/-- **`OZSD3` (`offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff`):**
    On `OffDiagSchwartzSubmodule (m_ord + 1)`, whenever a localized zero-contact lattice
    Dyson–Schwinger operator `E_sd k` has vanishing `(m_ord + 1)`-point `latticeMixedSiteCorr`
    on `offDiagShell4D (m_ord + 1) δ ∩ ballN (m_ord + 1) (N_lat k * a_lat k / 4)` once
    `R_loc * a_lat k < δ`, subtracting `E_sd k` from `D_ward k` (such as
    `latRenormSymDivStress`) leaves `latticeMixedSchwinger ... G_s.1` **identically equal**
    for all sufficiently large `k`, so `Tendsto ... D_ward ... (𝓝 0)` holds iff the pure local
    anomaly `D_ward k - E_sd k` tends to `0`! -/
theorem offDiag_latticeMixedSchwinger_eq_anomDiff_and_tendsto_iff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G : ℕ → ℝ)
    (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    {m_ord : ℕ} (i₀ : Fin (m_ord + 1))
    (base_φ : ∀ k : ℕ, Fin (m_ord + 1) →
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hbase_cont : ∀ (k : ℕ) (j : Fin (m_ord + 1)) (x : Site4D (cube4 (N_lat k))),
      Continuous (base_φ k j x))
    (D_ward E_sd : ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hD_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (D_ward k x))
    (hE_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (E_sd k x))
    {R_loc : ℝ} (hR_loc : 0 ≤ R_loc)
    (hzero_offDiag : ∀ {δ : ℝ}, 0 < δ → ∀ k : ℕ, R_loc * a_lat k < δ →
      ∀ y ∈ offDiagShell4D (m_ord + 1) δ,
        y ∈ ballN (m_ord + 1) ((N_lat k : ℝ) * a_lat k / 4) →
        latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (E_sd k)) y = 0)
    (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    (∀ᶠ k : ℕ in atTop,
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (D_ward k)) G_s.1 =
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1) ∧
    (Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (D_ward k)) G_s.1)
        atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
          (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1)
        atTop (𝓝 0)) := by
  have _ := ha_pos
  have _ := hR_loc
  obtain ⟨δ, R, hsep⟩ := G_s.2
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  have hev_a : ∀ᶠ k : ℕ in atTop, R_loc * a_lat k < δ := by
    have hlim : Tendsto (fun k : ℕ ↦ R_loc * a_lat k) atTop (𝓝 (R_loc * 0)) :=
      ha_zero.const_mul R_loc
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hδ)
  have hev_IR : ∀ᶠ k : ℕ in atTop, 4 * R ≤ (N_lat k : ℝ) * a_lat k :=
    hIR.eventually (eventually_ge_atTop (4 * R))
  have hev_eq : ∀ᶠ k : ℕ in atTop,
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (D_ward k)) G_s.1 =
      latticeMixedSchwinger s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1)
        (Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)) G_s.1 := by
    filter_upwards [hev_a, hev_IR] with k hk_a hk_IR
    rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy0 : G_s.1 y = 0
    · simp [hy0]
    · have hy_mem := hsep.2.2 y hy0
      have hy_qball : y ∈ ballN (m_ord + 1) ((N_lat k : ℝ) * a_lat k / 4) := fun i ↦
        (hy_mem.1 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)
      -- Pointwise linearity of `latticeMixedSiteCorr` in slot `i₀`:
      let φ_D := Function.update (base_φ k) i₀ (D_ward k)
      let φ_E := Function.update (base_φ k) i₀ (E_sd k)
      let φ_sub := Function.update (base_φ k) i₀ (fun x U ↦ D_ward k x U - E_sd k x U)
      have hcorr_sub :
          latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1) φ_sub y =
            latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1) φ_D y -
              latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1) φ_E y := by
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        let z := fun j ↦ idxSite (cube4 (N_lat k)) (cellIdx (a_lat k) (m_ord + 1) y j)
        let O_rest : (Link4D (cube4 (N_lat k)) → G) → ℝ :=
          fun U ↦ ∏ j ∈ Finset.univ.erase i₀, base_φ k j (z j) U
        have hO_cont : Continuous O_rest :=
          continuous_finsetProd _ fun j _ ↦ hbase_cont k j (z j)
        have hp_sub : (fun U : Link4D (cube4 (N_lat k)) → G ↦
            ∏ j : Fin (m_ord + 1), φ_sub j (z j) U) =
            fun U ↦ D_ward k (z i₀) U * O_rest U - E_sd k (z i₀) U * O_rest U := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : φ_sub i₀ (z i₀) U = D_ward k (z i₀) U - E_sd k (z i₀) U := by
            simp [φ_sub]
          have hr : (∏ j ∈ Finset.univ.erase i₀, φ_sub j (z j) U) = O_rest U :=
            Finset.prod_congr rfl fun j hj ↦ by simp [φ_sub, Finset.ne_of_mem_erase hj]
          rw [h0, hr, sub_mul]
        have hp_D : (fun U : Link4D (cube4 (N_lat k)) → G ↦
            ∏ j : Fin (m_ord + 1), φ_D j (z j) U) =
            fun U ↦ D_ward k (z i₀) U * O_rest U := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : φ_D i₀ (z i₀) U = D_ward k (z i₀) U := by simp [φ_D]
          have hr : (∏ j ∈ Finset.univ.erase i₀, φ_D j (z j) U) = O_rest U :=
            Finset.prod_congr rfl fun j hj ↦ by simp [φ_D, Finset.ne_of_mem_erase hj]
          rw [h0, hr]
        have hp_E : (fun U : Link4D (cube4 (N_lat k)) → G ↦
            ∏ j : Fin (m_ord + 1), φ_E j (z j) U) =
            fun U ↦ E_sd k (z i₀) U * O_rest U := by
          funext U
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have h0 : φ_E i₀ (z i₀) U = E_sd k (z i₀) U := by simp [φ_E]
          have hr : (∏ j ∈ Finset.univ.erase i₀, φ_E j (z j) U) = O_rest U :=
            Finset.prod_congr rfl fun j hj ↦ by simp [φ_E, Finset.ne_of_mem_erase hj]
          rw [h0, hr]
        rw [hp_sub, hp_D, hp_E]
        exact Aperanton.Peristrophe.ymExpect4D_sub hs (β_G k)
          ((hD_cont k (z i₀)).mul hO_cont) ((hE_cont k (z i₀)).mul hO_cont)
      have hzE := hzero_offDiag hδ k hk_a y hy_mem.2 hy_qball
      change _ = G_s.1 y *
        ((latticeMixedSiteCorr s (β_G k) (cube4 (N_lat k)) (a_lat k) (m_ord + 1) φ_sub y :
          ℝ) : ℂ)
      rw [hcorr_sub, hzE, sub_zero]
  refine ⟨hev_eq, ?_⟩
  constructor
  · exact fun h ↦ h.congr' hev_eq
  · exact fun h ↦ h.congr' (hev_eq.mono fun _ hk ↦ hk.symm)

/-! ## Section 4 (`OZSD4`): Two-Sided Genuine 4D `SU2Group` Disjoint vs On-Link Control -/

/-- **`OZSD4` (`su2_offDiag_plaq_zero_vs_onDiag_shift_pos`, zero open hypotheses):**
    Genuine 4D `SU2Group` (`cube4 L`, `2 ≤ L`) two-sided verification of `OZSD1`:
    1. **Off-diagonal (`p_mag = (0, (1, 2)) ∉ linkStaplePlaquettes (cube4 L) (0, 0)`):**
       At **every** `β : ℝ` and `g : SU2Group`, the magnetic `(1, 2)`-plaquette holonomy trace
       has **exact zero** expectation against `exp(linkMulDeltaAction ... (0, 0) g) - 1`!
    2. **On-diagonal (`F_on U = 1 - exp(-linkMulDeltaAction ... (0, 0) su2NegOne U)`):**
       Whenever `β ≠ 0`, `F_on` depends nontrivially on link `(0, 0)` (`ΔS(1) = -24 β ≠ 0`),
       and its expectation against `exp(linkMulDeltaAction ... (0, 0) su2NegOne) - 1` is
       **strictly positive (`> 0`)** — proving that `hF_inv` in `OZSD1` is load-bearing! -/
theorem su2_offDiag_plaq_zero_vs_onDiag_shift_pos
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let s := su2GaugeCarrier.wilsonPlaq
    let e₀ : Link4D (cube4 L) := (0, 0)
    let p_mag : Plaquette4D (cube4 L) := (0, ⟨(1, 2), by decide⟩)
    (∀ (β : ℝ) (g : SU2Group),
      ymExpect4D SU2Group s β (cube4 L)
        (fun U ↦ s (plaquetteHolonomy4D U p_mag) *
          (Real.exp (linkMulDeltaAction s β e₀ g U) - 1)) = 0) ∧
    (∀ {β : ℝ}, β ≠ 0 →
      0 < ymExpect4D SU2Group s β (cube4 L)
        (fun U ↦ (1 - Real.exp (-linkMulDeltaAction s β e₀ su2NegOne U)) *
          (Real.exp (linkMulDeltaAction s β e₀ su2NegOne U) - 1))) := by
  intro s e₀ p_mag
  have hs : Continuous s := su2GaugeCarrier.continuous_wilsonPlaq
  refine ⟨?_, ?_⟩
  · intro β g
    have hnot : p_mag ∉ linkStaplePlaquettes (cube4 L) e₀ := by
      unfold linkStaplePlaquettes
      rw [Finset.mem_filter]
      rintro ⟨_, h1 | h2 | h3 | h4⟩
      · exact absurd (Prod.ext_iff.mp h1).2 (by simp [p_mag, e₀])
      · exact absurd (Prod.ext_iff.mp h2).2 (by simp [p_mag, e₀])
      · exact absurd (Prod.ext_iff.mp h3).2 (by simp [p_mag, e₀])
      · exact absurd (Prod.ext_iff.mp h4).2 (by simp [p_mag, e₀])
    have hF_cont : Continuous (fun U : Link4D (cube4 L) → SU2Group ↦
        s (plaquetteHolonomy4D U p_mag)) :=
      hs.comp (continuous_plaquetteHolonomy4D SU2Group p_mag)
    have hF_inv : ∀ (h : SU2Group) (U : Link4D (cube4 L) → SU2Group),
        s (plaquetteHolonomy4D (linkMul e₀ h U) p_mag) =
          s (plaquetteHolonomy4D U p_mag) := fun h U ↦ by
      rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple e₀ h U hnot]
    exact (ymExpect4D_linkDisjoint_schwingerDyson_zero hs β e₀ hF_cont hF_inv).1 g
  · intro β hβ_ne
    let μ := linkHaar4D SU2Group (cube4 L)
    let _ : μ.IsOpenPosMeasure := isOpenPosMeasure_linkHaar4D SU2Group (N := cube4 L)
    let H : (Link4D (cube4 L) → SU2Group) → ℝ := fun U ↦
      wilsonBoltzmann4D s β U *
        ((1 - Real.exp (-linkMulDeltaAction s β e₀ su2NegOne U)) *
          (Real.exp (linkMulDeltaAction s β e₀ su2NegOne U) - 1))
    have hdel_cont : Continuous (fun U : Link4D (cube4 L) → SU2Group ↦
        linkMulDeltaAction s β e₀ su2NegOne U) :=
      continuous_linkMulDeltaAction_config hs β e₀ su2NegOne
    have hH_cont : Continuous H :=
      (continuous_wilsonBoltzmann4D SU2Group hs β).mul
        ((continuous_const.sub (Real.continuous_exp.comp hdel_cont.neg)).mul
          ((Real.continuous_exp.comp hdel_cont).sub continuous_const))
    have hpt_sq : ∀ x : ℝ,
        (1 - Real.exp (-x)) * (Real.exp x - 1) =
          Real.exp (-x) * (Real.exp x - 1) ^ 2 := fun x ↦ by
      have hexp : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (1 - Real.exp (-x)) * (Real.exp x - 1)
          = Real.exp x - 1 - Real.exp (-x) * Real.exp x + Real.exp (-x) := by ring
        _ = Real.exp x + Real.exp (-x) - 2 := by rw [hexp]; ring
        _ = Real.exp (-x) * (Real.exp x) ^ 2 - 2 * (Real.exp (-x) * Real.exp x) +
              Real.exp (-x) := by
              have h2 : Real.exp (-x) * (Real.exp x) ^ 2 = Real.exp x := by
                rw [sq, ← mul_assoc, hexp, one_mul]
              rw [h2, hexp]; ring
        _ = Real.exp (-x) * (Real.exp x - 1) ^ 2 := by ring
    have hH_nn : ∀ U : Link4D (cube4 L) → SU2Group, 0 ≤ H U := fun U ↦ by
      dsimp only [H]
      rw [hpt_sq]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    let U₁ : Link4D (cube4 L) → SU2Group := fun _ ↦ 1
    have hdel1 : linkMulDeltaAction s β e₀ su2NegOne U₁ = -24 * β :=
      (kat_su2Aniso_slice_torus_staple_and_div L hL β).2.2.2.2.1
    have hH_pos1 : 0 < H U₁ := by
      dsimp only [H]
      rw [hpt_sq, hdel1]
      have hne1 : Real.exp (-24 * β) - 1 ≠ 0 := by
        intro heq
        have hexp1 : Real.exp (-24 * β) = 1 := sub_eq_zero.mp heq
        have hz : -24 * β = 0 := (Real.exp_eq_one_iff _).mp hexp1
        exact hβ_ne (by linarith)
      exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne1))
    -- Integrate on open neighborhood `{U | H U₁ / 2 < H U}` via `IsOpenPosMeasure`:
    let O_set : Set (Link4D (cube4 L) → SU2Group) := {U | H U₁ / 2 < H U}
    have hO_open : IsOpen O_set := isOpen_lt continuous_const hH_cont
    have hU₁_mem : U₁ ∈ O_set := by change H U₁ / 2 < H U₁; linarith
    have hμO : 0 < μ O_set := hO_open.measure_pos μ ⟨U₁, hU₁_mem⟩
    have hm_real : 0 < μ.real O_set := ENNReal.toReal_pos hμO.ne' (measure_ne_top μ O_set)
    have hH_int : Integrable H μ :=
      hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlow1 : (H U₁ / 2) * μ.real O_set ≤ ∫ U in O_set, H U ∂μ :=
      setIntegral_ge_of_const_le_real hO_open.measurableSet (measure_ne_top μ O_set)
        (fun U hU ↦ le_of_lt hU) hH_int.integrableOn
    have hlow2 : ∫ U in O_set, H U ∂μ ≤ ∫ U, H U ∂μ :=
      setIntegral_le_integral hH_int (Filter.Eventually.of_forall hH_nn)
    have hint_pos : 0 < ∫ U, H U ∂μ :=
      lt_of_lt_of_le (mul_pos (half_pos hH_pos1) hm_real) (hlow1.trans hlow2)
    unfold ymExpect4D
    exact div_pos hint_pos (wilsonPartition4D_pos SU2Group hs β (cube4 L))

end

end Aperanton.OffDiagZeroContactSchwingerDyson4D
