/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D

/-!
# Polchinski–Riccati potential shell MGF telescope and unconditional `SCHF1c` exterior-band tail
  (`Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D`)

`NestedBallMartingaleMGFAndShellVariance4D` (`MM1` to `MM4`, `W2A1` to `W2A3`) reduced `hmgf` and
`hoffB` above the `9AA` coupling radius `4 * A_G * (1 + log β) * R ^ 4 > c_R * C_ann₀ * d * β` to
two obligations inside `DyadicShellGoodEventMGF4D`:
1. a scalar conditional shell MGF bound on exterior shell events `E_sh r`, and
2. a complement tail bound `M_bad` on `(⋂ j, E_sh (2 ^ j * R))ᶜ` against `exp (a * |κ_R - μ|)` at
   `a = C_sh⁻¹ * R ^ 4`.

This module advances both obligations unconditionally (`W = 0`):
- **Riccati potential reverse-martingale MGF (`RP1`, `RP2`):** following Bauerschmidt–Bodineau–
  Dagallier (`arXiv:2307.07619`, Prop. `prop:V-mart`), we generalize `MM1` and `MM3` to carry a
  state-dependent potential sequence `V : ℕ → (Link4D (cube4 M) → G) → ℝ` (`ballCondExpect
  (r (j + 1)) (exp ((t * w j) * Δ_j + V j)) W ≤ exp (v j + V (j + 1) W)`), removing the requirement
  that shell cumulants be `W`-independent scalars on smooth localized magnetic wavepackets; and
- **Unconditional `SCHF1c` discharge of `M_bad ≤ 1` (`EB1`–`EB3`, `W2A4`):** we construct an
  explicit open exterior shell event `evenCollarBandGoodEvent4D F δ_band M r` summing `(d - s(U_p))`
  over `r ^ 4` even-site `(0, 1)`-plaquettes in `[2 * r + 4, 4 * r + 2] ^ 4` (all in one
  `PlaqClass24` class, strictly outside `ballLinkPred M (2 * r) 0` whenever `8 * r + 8 ≤ M`, and
  excluding `SCHF4`'s uniform magnetic foil `U_const`), and prove directly from
  `faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox` (`SCHF1c`) that along any divergent
  `(K, β_sc)` schedule the entire dyadic complement tail is eventually `≤ 1` for all `1 ≤ R`.

## What this file proves

- `RP1` (`ymExpect4D_indicator_exp_riccati_potential_le`): weighted reverse-martingale MGF on
  `⋂ j < n, E_sh j` with state-dependent potentials `V j` telescoping across all `n` shells.
- `RP2` (`ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff`): `256 / 255` dyadic shell cascade
  with state-dependent potential `V` from `R` (`V R = 0`) up to
  `2 ^ (dyadicStepsTo R hR R_cut) * R`.
- `EB1` (`evenCollarBandGoodEvent4D_open_exterior_and_constField_excl`): openness, Borel
  measurability, exteriority outside `ballLinkPred M (2 * r) 0` (`8 * r + 8 ≤ M`), and exclusion of
  uniform `(0, 1)`-deficit configurations (`SCHF4`).
- `EB2` (`evenCollarBandGoodEvent4D_compl_prob_le_evenBox`): volume-free `(r ^ 4)`-power tail bound
  on `(evenCollarBandGoodEvent4D F δ_band M r)ᶜ` on every even torus `M = 2 * n` via `SCHF1c`.
- `EB3` (`evenCollarBand_dyadic_badTail_eventually_le_one`): along any `Tendsto K atTop atTop` and
  `Tendsto β_sc atTop atTop`, for any `R_cut` with `8 * R_cut m + 8 ≤ twoLoopTorusSide M₁ K m`
  eventually (including `R_cut m = dyadicConfBase M₁ m`), the full complement integral against
  `exp ((C_sh⁻¹ * R ^ 4) * |κ_R - fieldMean|)` is eventually `≤ 1` uniformly in `1 ≤ R`.
- `W2A4` (`spanningCutSet_hmgf_and_hoffB_of_bandRiccatiShells_above_coupling`): `M_bad`-free
  reduction of `hmgf` and `SCHF3c` `hoffB` (`M_mgf ≥ max 12 (4 * M_ir + 1)`) solely to UV/mesoscopic
  Riccati shell steps on `evenCollarBandGoodEvent4D` (`r < dyadicConfBase M₁ m` above coupling) and
  the single confinement-scale MGF `≤ M_ir` at `2 ^ K_steps * R ≥ dyadicConfBase M₁ m`.

## What this file does not prove

- Neither the single-shell Riccati conditional MGF step on `evenCollarBandGoodEvent4D` above
  `(β / (1 + log β)) ^ (1 / 4)` nor the macroscopic confinement-scale bound `M_ir` at
  `dyadicConfBase M₁ m` is proved here; both remain explicit hypotheses of `W2A4`.
- `ColdPairSpanningCutSetMGFHyp`, `CoverSpanningCutSetLayer2AHyp`, and `CubeChartMGFIdentityHyp`
  are not proved unconditionally.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D

noncomputable section

/-! ## Section 1 (`RP1`, `RP2`). Polchinski–Riccati potential reverse-martingale MGF telescope -/

private lemma geom_sum_le_inv_one_sub_rp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ρ ^ j ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ h1ρ]
  have hid : (∑ j ∈ Finset.range m, ρ ^ j) * (1 - ρ) = 1 - ρ ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [hid]
  have hpow : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
  linarith

/-- **`RP1` (`ymExpect4D_indicator_exp_riccati_potential_le`).** Coupled Polchinski–Riccati
    potential reverse-martingale MGF telescope (`arXiv:2307.07619`, Prop. `prop:V-mart`): for any
    increasing ball chain `r 0 ≤ r 1 ≤ … ≤ r n`, continuous `H_out` exterior to `r n`, continuous
    potentials `V : ℕ → (Link4D (cube4 M) → G) → ℝ`, and Borel-measurable exterior shell events
    `E_sh j` (`j < n`, exterior to `r (j + 1)`), if on `W ∈ E_sh j`:
    `ballCondExpect (r (j + 1)) z (exp ((t * w j) * Δ_j + V j)) W ≤ exp (v j + V (j + 1) W)`,
    then `V j` telescopes across all `n` shells on `⋂ j ∈ Finset.range n, E_sh j`. -/
theorem ymExpect4D_indicator_exp_riccati_potential_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    ∀ (n : ℕ) (r : ℕ → ℕ) (_hr : ∀ j < n, r j ≤ r (j + 1))
      (w v : ℕ → ℝ) (t : ℝ)
      (H_out : (Link4D (cube4 M) → G) → ℝ) (_hH_cont : Continuous H_out)
      (_hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r n) z e → U₁ e = U₂ e) →
          H_out U₁ = H_out U₂)
      (V : ℕ → (Link4D (cube4 M) → G) → ℝ) (_hV_cont : ∀ j ≤ n, Continuous (V j))
      (E_sh : ℕ → Set (Link4D (cube4 M) → G))
      (_hE_meas : ∀ j < n, MeasurableSet (E_sh j))
      (_hE_ext : ∀ j < n, ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r (j + 1)) z e → U₁ e = U₂ e) →
          (U₁ ∈ E_sh j ↔ U₂ ∈ E_sh j))
      (_hshell : ∀ j < n, ∀ W ∈ E_sh j,
        ballCondExpect G s β M (r (j + 1)) z
          (fun U ↦ Real.exp ((t * w j) * ballIncrement G s β M (r j) (r (j + 1)) z Φ U +
            V j U)) W ≤ Real.exp (v j + V (j + 1) W)),
      ymExpect4D G s β (cube4 M)
          ((⋂ j ∈ Finset.range n, E_sh j).indicator
            (fun U ↦ Real.exp (t * (H_out U +
              ∑ j ∈ Finset.range n,
                w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U) + V 0 U))) ≤
        Real.exp (∑ j ∈ Finset.range n, v j) *
          ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U + V n U))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [Finset.range_zero, Finset.notMem_empty, Set.iInter_false, Set.iInter_univ,
      Set.indicator_univ, Finset.sum_empty, add_zero, Real.exp_zero, one_mul]
    exact le_refl _
  | n + 1, r, hr, w, v, t, H_out, hH_cont, hH_ext, V, hV_cont, E_sh, hE_meas, hE_ext, hshell => by
    have hmono_r : ∀ k m : ℕ, k ≤ m → m ≤ n + 1 → r k ≤ r m := by
      intro k m hkm hmn
      induction m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; exact le_refl _
      | succ m' ihm =>
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact le_refl _
        · exact (ihm (by omega) (by omega)).trans (hr m' (by omega))
    let E_all : Set (Link4D (cube4 M) → G) := ⋂ j ∈ Finset.range (n + 1), E_sh j
    let E_tail : Set (Link4D (cube4 M) → G) := ⋂ k ∈ Finset.range n, E_sh (k + 1)
    have hE_all_meas : MeasurableSet E_all :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦
        hE_meas j (Finset.mem_range.mp hj)
    have hE_tail_meas : MeasurableSet E_tail :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun k hk ↦
        hE_meas (k + 1) (by have := Finset.mem_range.mp hk; omega)
    have hE_all_ext1 : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r 1) z e → U₁ e = U₂ e) →
          (U₁ ∈ E_all ↔ U₂ ∈ E_all) := by
      intro U₁ U₂ hU
      simp only [E_all, Set.mem_iInter, Finset.mem_range]
      refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      have hr1 : r 1 ≤ r (j + 1) := hmono_r 1 (j + 1) (by omega) (by omega)
      exact hE_ext j hj U₁ U₂ fun e he ↦ hU e fun h1 ↦ he (ballLinkPred_mono hr1 z h1)
    let S_tail : (Link4D (cube4 M) → G) → ℝ := fun U ↦ H_out U +
      ∑ k ∈ Finset.range n,
        w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U
    have hS_cont : Continuous S_tail :=
      hH_cont.add (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_ballIncrement G hs β _ _ z hΦ))
    have hG_cont : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (t * S_tail U)) :=
      Real.continuous_exp.comp (continuous_const.mul hS_cont)
    have hG_ext1 : ∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r 1) z e → U₁ e = U₂ e) →
          Real.exp (t * S_tail U₁) = Real.exp (t * S_tail U₂) := by
      intro U₁ U₂ hU
      congr 1; congr 1
      dsimp only [S_tail]
      have hH_eq : H_out U₁ = H_out U₂ := hH_ext U₁ U₂ fun e he ↦
        hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (n + 1) (by omega) le_rfl) z h1)
      have hsum_eq : (∑ k ∈ Finset.range n,
            w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U₁) =
          ∑ k ∈ Finset.range n,
            w (k + 1) * ballIncrement G s β M (r (k + 1)) (r (k + 2)) z Φ U₂ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp hk
        congr 1
        unfold ballIncrement
        have ha : ballCondExpect G s β M (r (k + 1)) z Φ U₁ =
            ballCondExpect G s β M (r (k + 1)) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (k + 1) (by omega) (by omega)) z h1)
        have hb : ballCondExpect G s β M (r (k + 2)) z Φ U₁ =
            ballCondExpect G s β M (r (k + 2)) z Φ U₂ :=
          ballCondExpect_congr_exterior G s β z Φ fun e he ↦
            hU e fun h1 ↦ he (ballLinkPred_mono (hmono_r 1 (k + 2) (by omega) (by omega)) z h1)
        rw [ha, hb]
      rw [hH_eq, hsum_eq]
    let Φ_0 : (Link4D (cube4 M) → G) → ℝ :=
      fun U ↦ Real.exp ((t * w 0) * ballIncrement G s β M (r 0) (r 1) z Φ U + V 0 U)
    have hΦ0_cont : Continuous Φ_0 :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_ballIncrement G hs β _ _ z hΦ)).add
          (hV_cont 0 (by omega)))
    have hrew_prod : E_all.indicator (fun U ↦ Real.exp (t * (H_out U +
          ∑ j ∈ Finset.range (n + 1),
            w j * ballIncrement G s β M (r j) (r (j + 1)) z Φ U) + V 0 U)) =
        fun U ↦ E_all.indicator (fun U' ↦ Real.exp (t * S_tail U')) U * Φ_0 U := by
      funext U
      by_cases hU : U ∈ E_all
      · simp only [Set.indicator_of_mem hU, Φ_0, S_tail]
        rw [Finset.sum_range_succ', ← Real.exp_add]
        congr 1; ring
      · simp [hU]
    have htower := ymExpect4D_indicator_mul_ballCondExpect_eq G hs β (r := r 1) z
      hE_all_meas hE_all_ext1 hG_cont hΦ0_cont hG_ext1
    rw [show (⋂ j ∈ Finset.range (n + 1), E_sh j) = E_all from rfl, hrew_prod, htower]
    have hsub_tail : E_all ⊆ E_tail := fun U hU ↦ by
      simp only [E_all, E_tail, Set.mem_iInter, Finset.mem_range] at hU ⊢
      intro k hk
      exact hU (k + 1) (by omega)
    have hcond_cont := (continuous_ballCondExpect G hs β M (r 1) z hΦ0_cont).2
    have hrew_ind : (fun U ↦ E_all.indicator (fun U' ↦ Real.exp (t * S_tail U')) U *
          ballCondExpect G s β M (r 1) z Φ_0 U) =
        E_all.indicator (fun U ↦ Real.exp (t * S_tail U) *
          ballCondExpect G s β M (r 1) z Φ_0 U) := by
      funext U; by_cases hU : U ∈ E_all <;> simp [hU]
    rw [hrew_ind]
    have hV1_cont : Continuous (V 1) := hV_cont 1 (by omega)
    have hstep_le : ymExpect4D G s β (cube4 M)
          (E_all.indicator (fun U ↦ Real.exp (t * S_tail U) *
            ballCondExpect G s β M (r 1) z Φ_0 U)) ≤
        Real.exp (v 0) * ymExpect4D G s β (cube4 M)
          (E_tail.indicator (fun U ↦ Real.exp (t * S_tail U + V 1 U))) := by
      have hc₁ : Continuous (fun U ↦ Real.exp (t * S_tail U) *
          ballCondExpect G s β M (r 1) z Φ_0 U) := hG_cont.mul hcond_cont
      have hc₂ : Continuous (fun U ↦ Real.exp (v 0) * Real.exp (t * S_tail U + V 1 U)) :=
        continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul hS_cont).add hV1_cont))
      have hmono := ymExpect4D_indicator_mono G hs β (cube4 M) hE_all_meas hE_tail_meas hsub_tail
        hc₁ hc₂ (fun U _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (fun U hU ↦ by
          have hU0 : U ∈ E_sh 0 := by
            simp only [E_all, Set.mem_iInter, Finset.mem_range] at hU
            exact hU 0 (by omega)
          calc Real.exp (t * S_tail U) * ballCondExpect G s β M (r 1) z Φ_0 U
              ≤ Real.exp (t * S_tail U) * Real.exp (v 0 + V 1 U) :=
                mul_le_mul_of_nonneg_left (hshell 0 (by omega) U hU0) (Real.exp_pos _).le
            _ = Real.exp (v 0) * Real.exp (t * S_tail U + V 1 U) := by
                rw [Real.exp_add, Real.exp_add]; ring)
      have hconst_ind : E_tail.indicator (fun U ↦ Real.exp (v 0) *
            Real.exp (t * S_tail U + V 1 U)) =
          fun U ↦ Real.exp (v 0) *
            E_tail.indicator (fun U' ↦ Real.exp (t * S_tail U' + V 1 U')) U := by
        funext U; by_cases hU : U ∈ E_tail <;> simp [hU]
      rw [hconst_ind, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M)
        (Real.exp (v 0)) (E_tail.indicator (fun U' ↦ Real.exp (t * S_tail U' + V 1 U')))] at hmono
      exact hmono
    have hih := ymExpect4D_indicator_exp_riccati_potential_le G hs β z hΦ n
      (fun k ↦ r (k + 1)) (fun k hk ↦ hr (k + 1) (by omega))
      (fun k ↦ w (k + 1)) (fun k ↦ v (k + 1)) t H_out hH_cont hH_ext
      (fun k ↦ V (k + 1)) (fun k hk ↦ hV_cont (k + 1) (by omega))
      (fun k ↦ E_sh (k + 1)) (fun k hk ↦ hE_meas (k + 1) (by omega))
      (fun k hk ↦ hE_ext (k + 1) (by omega)) (fun k hk ↦ hshell (k + 1) (by omega))
    refine hstep_le.trans ?_
    calc Real.exp (v 0) * ymExpect4D G s β (cube4 M)
            (E_tail.indicator (fun U ↦ Real.exp (t * S_tail U + V 1 U)))
        ≤ Real.exp (v 0) * (Real.exp (∑ k ∈ Finset.range n, v (k + 1)) *
            ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U + V (n + 1) U))) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ Finset.range (n + 1), v j) *
            ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * H_out U + V (n + 1) U)) := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ']
          congr 2; ring

/-- **`RP2` (`ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff`).** Self-similar `256 / 255`
    dyadic shell cascade with state-dependent Riccati potential `V : ℕ → (Link4D (cube4 M) → G) → ℝ`
    (`V R = 0`) from `R` up to `2 ^ (dyadicStepsTo R hR R_cut) * R`, visiting only dyadic shells
    `R ≤ r < R_cut`. -/
theorem ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R R_cut : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c C_sh t : ℝ)
    (V : ℕ → (Link4D (cube4 M) → G) → ℝ)
    (hV_cont : ∀ r : ℕ, R ≤ r → Continuous (V r))
    (hV_init : ∀ U : Link4D (cube4 M) → G, V R U = 0)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V r U)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + V (2 * r) W)) :
    let K := dyadicStepsTo R hR R_cut
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range K, E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M (2 ^ K * R) z Φ U - c) +
            V (2 ^ K * R) U)) := by
  set K : ℕ := dyadicStepsTo R hR R_cut
  let r : ℕ → ℕ := fun j ↦ 2 ^ j * R
  have hr_step : ∀ j : ℕ, r (j + 1) = 2 * r j := fun j ↦ by
    dsimp [r]; rw [pow_succ]; ring
  have hr_mono : ∀ j < K, r j ≤ r (j + 1) := fun j _ ↦ by rw [hr_step]; omega
  have hr_ge : ∀ j : ℕ, R ≤ r j := fun j ↦ by
    dsimp [r]
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    calc R = 1 * R := (one_mul R).symm
      _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
  have hr_lt : ∀ j < K, r j < R_cut := fun j hj ↦
    two_pow_lt_cutoff_of_lt_dyadicStepsTo hR hj
  let H_out : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M (r K) z Φ U - c
  have hH_cont : Continuous H_out :=
    (continuous_ballCondExpect G hs β M (r K) z hΦ).2.sub continuous_const
  have hH_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (r K) z e → U₁ e = U₂ e) →
        H_out U₁ = H_out U₂ := fun U₁ U₂ hU ↦ by
    dsimp only [H_out]
    rw [ballCondExpect_congr_exterior G s β z Φ hU]
  let v : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * (C_sh / (r j : ℝ) ^ 4) ^ 2 * t ^ 2
  have h1 := ymExpect4D_indicator_exp_riccati_potential_le G hs β z hΦ K r hr_mono
    (fun _ ↦ 1) v t H_out hH_cont hH_ext (fun j ↦ V (r j))
    (fun j _ ↦ hV_cont (r j) (hr_ge j)) (fun j ↦ E_sh (r j))
    (fun j hj ↦ hE_meas (r j) (hr_ge j) (hr_lt j hj))
    (fun j hj U₁ U₂ hU ↦ by
      rw [hr_step j] at hU
      exact hE_ext (r j) (hr_ge j) (hr_lt j hj) U₁ U₂ hU)
    (fun j hj W hW ↦ by
      rw [hr_step j]
      dsimp only [v]
      simpa only [mul_one] using hshell (r j) (hr_ge j) (hr_lt j hj) W hW)
  have htele : ∀ n : ℕ, ∀ U : Link4D (cube4 M) → G,
      ∑ j ∈ Finset.range n, ballIncrement G s β M (r j) (r (j + 1)) z Φ U =
        ballCondExpect G s β M (r 0) z Φ U - ballCondExpect G s β M (r n) z Φ U := by
    intro n U
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      unfold ballIncrement; ring
  have hfun : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (H_out U + ∑ j ∈ Finset.range K,
          1 * ballIncrement G s β M (r j) (r (j + 1)) z Φ U) + V (r 0) U)) =
      fun U ↦ Real.exp (t * (ballCondExpect G s β M R z Φ U - c)) := by
    funext U
    simp only [one_mul]
    rw [htele K U]
    dsimp only [H_out, r]
    simp only [pow_zero, one_mul, hV_init U, add_zero]
    congr 1; ring
  rw [hfun] at h1
  have hsum_v : ∑ j ∈ Finset.range K, v j ≤
      (256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2 := by
    have hv_eq : ∀ j : ℕ, v j =
        ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) * (1 / 256 : ℝ) ^ j := fun j ↦ by
      dsimp only [v, r]
      push_cast
      rw [mul_pow, div_pow, div_pow, mul_pow, one_div_pow]
      have h256 : (((2 : ℝ) ^ j) ^ 4) ^ 2 = (256 : ℝ) ^ j := by
        rw [← pow_mul, ← pow_mul]
        have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
        rw [show j * (4 * 2) = 8 * j by ring, pow_mul, h28]
      rw [h256]
      ring
    simp_rw [hv_eq, ← Finset.mul_sum]
    have hg := geom_sum_le_inv_one_sub_rp (by norm_num : (0 : ℝ) ≤ 1 / 256)
      (by norm_num : (1 / 256 : ℝ) < 1) K
    have h255 : (1 : ℝ) / (1 - 1 / 256) = 256 / 255 := by norm_num
    rw [h255] at hg
    calc ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
          ∑ j ∈ Finset.range K, (1 / 256 : ℝ) ^ j
        ≤ ((1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) * (256 / 255) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2 := by ring
  have hout_nn : 0 ≤ ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (t * H_out U + V (r K) U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β (cube4 M)
      fun U ↦ (Real.exp_pos _).le
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_v) hout_nn)

/-! ## Section 2 (`EB1`–`EB3`, `W2A4`). Explicit even-site exterior band and `SCHF1c` tail -/

/-- Canonical `(0, 1)` plaquette plane. -/
def plaqPlane01 : PlaqPlane4D := ⟨(0, 1), by decide⟩

/-- Canonical even-parity `(0, 1)` plaquette class in `PlaqClass24`. -/
def evenClass01 : PlaqClass24 := (plaqPlane01, (⟨0, by decide⟩, ⟨0, by decide⟩))

/-- Even-coordinate site `2 * r + 4 + 2 * (c μ).1` in `[2 * r + 4, 4 * r + 2] ^ 4`. -/
def evenBandSite (M r : ℕ) (c : Fin 4 → Fin r) : Site4D (cube4 M) :=
  fun μ ↦ ((2 * r + 4 + 2 * (c μ).1 : ℕ) : ZMod M)

/-- Even-coordinate `(0, 1)` plaquette anchored at `evenBandSite M r c`. -/
def evenBandPlaq (M r : ℕ) (c : Fin 4 → Fin r) : Plaquette4D (cube4 M) :=
  (evenBandSite M r c, plaqPlane01)

/-- The `r ^ 4` even-site `(0, 1)` plaquettes in the exterior band `[2 * r + 4, 4 * r + 2] ^ 4`. -/
def evenBandPlaqSet (M r : ℕ) : Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.image (evenBandPlaq M r)

private lemma evenBandSite_val_eq {M r : ℕ} [NeZero M] (hM : 8 * r + 8 ≤ M)
    (c : Fin 4 → Fin r) (μ : Fin 4) :
    (evenBandSite M r c μ : ZMod M).val = 2 * r + 4 + 2 * (c μ).1 := by
  have hc : (c μ).1 < r := (c μ).2
  have hlt : 2 * r + 4 + 2 * (c μ).1 < M := by omega
  change (((2 * r + 4 + 2 * (c μ).1 : ℕ) : ZMod M)).val = _
  exact ZMod.val_natCast_of_lt hlt

lemma card_evenBandPlaqSet {M r : ℕ} [NeZero M] (hM : 8 * r + 8 ≤ M) :
    (evenBandPlaqSet M r).card = r ^ 4 := by
  unfold evenBandPlaqSet
  have hinj : Function.Injective (evenBandPlaq M r) := by
    intro c₁ c₂ heq
    have hs : evenBandSite M r c₁ = evenBandSite M r c₂ := congrArg Prod.fst heq
    funext μ
    have hμ : (evenBandSite M r c₁ μ : ZMod M) = (evenBandSite M r c₂ μ : ZMod M) :=
      congrFun hs μ
    have hv := congrArg ZMod.val hμ
    rw [evenBandSite_val_eq hM c₁ μ, evenBandSite_val_eq hM c₂ μ] at hv
    exact Fin.ext (by omega)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

lemma plaqTransverseClass_mem_evenBandPlaqSet {M r : ℕ} [NeZero M] (hM : 8 * r + 8 ≤ M)
    {p : Plaquette4D (cube4 M)} (hp : p ∈ evenBandPlaqSet M r) :
    plaqTransverseClass p = evenClass01 := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
  unfold plaqTransverseClass evenBandPlaq evenClass01
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · dsimp only
    have hv := evenBandSite_val_eq hM c
      ((Equiv.swap plaqPlane01.1.2 0 *
        Equiv.swap (Equiv.swap plaqPlane01.1.2 0 plaqPlane01.1.1) 1) 2)
    change (evenBandSite M r c _ : ZMod M).val % 2 = 0
    rw [hv]; omega
  · dsimp only
    have hv := evenBandSite_val_eq hM c
      ((Equiv.swap plaqPlane01.1.2 0 *
        Equiv.swap (Equiv.swap plaqPlane01.1.2 0 plaqPlane01.1.1) 1) 3)
    change (evenBandSite M r c _ : ZMod M).val % 2 = 0
    rw [hv]; omega

private lemma torusInfDist_evenBandSite_ge {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (hM : 8 * r + 8 ≤ M)
    (c : Fin 4 → Fin r) :
    2 * r + 4 ≤ torusInfDist M 0 (evenBandSite M r c) := by
  have hc0 : (c 0).1 < r := (c 0).2
  set val0 : ℕ := 2 * r + 4 + 2 * (c 0).1
  have hval_lt : val0 < M := by omega
  let u : ZMod M := evenBandSite M r c 0
  have hu_val : u.val = val0 := evenBandSite_val_eq hM c 0
  have hneg_eq : (-u : ZMod M) = ((M - val0 : ℕ) : ZMod M) := by
    have hu_cast : u = (val0 : ZMod M) := rfl
    have hsum : ((M - val0 : ℕ) : ZMod M) + u = 0 := by
      rw [hu_cast, ← Nat.cast_add, show M - val0 + val0 = M by omega, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  have hneg_val : (-u : ZMod M).val = M - val0 := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (by omega)
  have hcoord : 2 * r + 4 ≤ torusCoordDist M 0 u := by
    unfold torusCoordDist
    rw [zero_sub, sub_zero, hneg_val, hu_val]
    omega
  have hle_sup : torusCoordDist M ((0 : Site4D (cube4 M)) 0) (evenBandSite M r c 0) ≤
      torusInfDist M 0 (evenBandSite M r c) := by
    unfold torusInfDist
    exact Finset.le_sup (f := fun μ : Fin 4 ↦
      torusCoordDist M ((0 : Site4D (cube4 M)) μ) (evenBandSite M r c μ)) (Finset.mem_univ 0)
  exact hcoord.trans hle_sup

/-- Open exterior shell event requiring the average plaquette deficit across the `r ^ 4` even-site
    `(0, 1)` plaquettes of `evenBandPlaqSet M r` to stay below `δ_band`. -/
def evenCollarBandGoodEvent4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (δ_band : ℝ) (M r : ℕ) : Set (Link4D (cube4 M) → G) :=
  {U | ∑ p ∈ evenBandPlaqSet M r,
    ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) < δ_band * ((r : ℝ) ^ 4)}

/-- **`EB1` (`evenCollarBandGoodEvent4D_open_exterior_and_constField_excl`).**
    1. `evenCollarBandGoodEvent4D` is open and Borel measurable;
    2. for `1 ≤ r` and `8 * r + 8 ≤ M`, it depends ONLY on links outside `ballLinkPred M (2 * r) 0`;
    3. (`SCHF4` exclusion) any configuration whose `(0, 1)` plaquettes have deficit `≥ δ_band` lies
       outside `evenCollarBandGoodEvent4D`. -/
theorem evenCollarBandGoodEvent4D_open_exterior_and_constField_excl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (δ_band : ℝ) {M r : ℕ} [NeZero M] :
    IsOpen (evenCollarBandGoodEvent4D F δ_band M r) ∧
    MeasurableSet (evenCollarBandGoodEvent4D F δ_band M r) ∧
    (1 ≤ r → 8 * r + 8 ≤ M → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ evenCollarBandGoodEvent4D F δ_band M r ↔
          U₂ ∈ evenCollarBandGoodEvent4D F δ_band M r)) ∧
    (1 ≤ r → 8 * r + 8 ≤ M → ∀ U_const : Link4D (cube4 M) → G,
      (∀ x : Site4D (cube4 M),
        δ_band ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_const (x, plaqPlane01))) →
      U_const ∉ evenCollarBandGoodEvent4D F δ_band M r) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hsum_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      ∑ p ∈ evenBandPlaqSet M r, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hopen : IsOpen (evenCollarBandGoodEvent4D F δ_band M r) :=
    isOpen_lt hsum_cont continuous_const
  refine ⟨hopen, hopen.measurableSet, ?_, ?_⟩
  · intro hr hM U₁ U₂ hU
    have hplaq_eq : ∀ p ∈ evenBandPlaqSet M r,
        plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
      intro p hp
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
      set x := evenBandSite M r c
      have hx_ge : 2 * r + 4 ≤ torusInfDist M 0 x := torusInfDist_evenBandSite_ge hr hM c
      have hout_x : ∀ μ : Fin 4, ¬ ballLinkPred M (2 * r) 0 (x, μ) := fun μ hle ↦ by
        unfold ballLinkPred at hle; dsimp only at hle; omega
      have hout_shift : ∀ μ ν : Fin 4,
          ¬ ballLinkPred M (2 * r) 0 (shiftSite4D x μ, ν) := fun μ ν hle ↦ by
        unfold ballLinkPred at hle
        dsimp only at hle
        have htr := torusInfDist_triangle (M := M) 0 (shiftSite4D x μ) x
        have hs1 := torusInfDist_shiftSite4D_le_one x μ
        rw [torusInfDist_symm] at hs1
        omega
      unfold plaquetteHolonomy4D evenBandPlaq
      dsimp only
      rw [hU _ (hout_x _), hU _ (hout_shift _ _), hU _ (hout_shift _ _), hU _ (hout_x _)]
    change (∑ p ∈ evenBandPlaqSet M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₁ p))) < δ_band * ((r : ℝ) ^ 4) ↔
        (∑ p ∈ evenBandPlaqSet M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₂ p))) < δ_band * ((r : ℝ) ^ 4)
    have hsum_eq : (∑ p ∈ evenBandPlaqSet M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₁ p))) =
        ∑ p ∈ evenBandPlaqSet M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U₂ p)) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [hplaq_eq p hp]
    rw [hsum_eq]
  · intro _hr hM U_const hconst hmem
    change (∑ p ∈ evenBandPlaqSet M r,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_const p))) <
      δ_band * ((r : ℝ) ^ 4) at hmem
    have hlow : δ_band * ((r : ℝ) ^ 4) ≤
        ∑ p ∈ evenBandPlaqSet M r,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_const p)) := by
      have hp_ge : ∀ p ∈ evenBandPlaqSet M r,
          δ_band ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_const p) := by
        intro p hp
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
        exact hconst (evenBandSite M r c)
      calc δ_band * ((r : ℝ) ^ 4)
          = ((evenBandPlaqSet M r).card : ℝ) * δ_band := by
            rw [card_evenBandPlaqSet hM]; push_cast; ring
        _ = ∑ _p ∈ evenBandPlaqSet M r, δ_band := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ evenBandPlaqSet M r,
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_const p)) :=
            Finset.sum_le_sum hp_ge
    linarith

/-- **`EB2` (`evenCollarBandGoodEvent4D_compl_prob_le_evenBox`).** Volume-free `(r ^ 4)`-power tail
    bound on `(evenCollarBandGoodEvent4D F δ_band M r)ᶜ` on every even torus `M = 2 * n` from
    `SCHF1c` (`faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`). -/
theorem evenCollarBandGoodEvent4D_compl_prob_le_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n r : ℕ} [NeZero M], M = 2 * n → 8 * r + 8 ≤ M →
      ∀ {β δ_band : ℝ}, 1 ≤ β →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((evenCollarBandGoodEvent4D F δ_band M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
            Real.exp (-(β * δ_band))) ^ (r ^ 4) := by
  obtain ⟨C_rate, hC_pos, hmulti⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox (G := G) F).1
  refine ⟨C_rate, hC_pos, fun {M n r} _ hMn hM {β δ_band} hβ ↦ ?_⟩
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let J := evenBandPlaqSet M r
  have hJ_card : J.card = r ^ 4 := card_evenBandPlaqSet hM
  have hJ_cls : ∀ p ∈ J, plaqTransverseClass p = evenClass01 :=
    fun p hp ↦ plaqTransverseClass_mem_evenBandPlaqSet hM hp
  let prodFn : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    ∏ p ∈ J, Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
  have hprod_cont : Continuous prodFn :=
    continuous_finsetProd J fun p _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))))
  let majFn : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ (Real.exp (-(β * δ_band)) ^ (r ^ 4)) * prodFn U
  have hmaj_cont : Continuous majFn := continuous_const.mul hprod_cont
  have hmeas_compl : MeasurableSet (evenCollarBandGoodEvent4D F δ_band M r)ᶜ :=
    (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1.compl
  have hpt : ∀ U ∈ (evenCollarBandGoodEvent4D F δ_band M r)ᶜ, (1 : ℝ) ≤ majFn U := by
    intro U hU
    rw [Set.mem_compl_iff] at hU
    change ¬ ((∑ p ∈ evenBandPlaqSet M r,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) < δ_band * ((r : ℝ) ^ 4)) at hU
    have hmul := mul_le_mul_of_nonneg_left (not_lt.mp hU) hβ_pos.le
    have hexp_sum : Real.exp (β * (δ_band * ((r : ℝ) ^ 4))) ≤ prodFn U := by
      have hprod_eq : prodFn U = Real.exp (∑ p ∈ J,
          β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) := by
        dsimp only [prodFn]
        rw [Real.exp_sum]
      rw [hprod_eq, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr hmul
    have hcancel : (Real.exp (-(β * δ_band)) ^ (r ^ 4)) *
        Real.exp (β * (δ_band * ((r : ℝ) ^ 4))) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : ((r ^ 4 : ℕ) : ℝ) * -(β * δ_band) + β * (δ_band * (r : ℝ) ^ 4) = 0 := by
        push_cast; ring
      rw [h0, Real.exp_zero]
    dsimp only [majFn]
    calc (1 : ℝ)
        = (Real.exp (-(β * δ_band)) ^ (r ^ 4)) *
            Real.exp (β * (δ_band * ((r : ℝ) ^ 4))) := hcancel.symm
      _ ≤ (Real.exp (-(β * δ_band)) ^ (r ^ 4)) * prodFn U :=
          mul_le_mul_of_nonneg_left hexp_sum (by positivity)
  have hind_le : ymExpect4D G F.wilsonPlaq β (cube4 M)
      ((evenCollarBandGoodEvent4D F δ_band M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        ymExpect4D G F.wilsonPlaq β (cube4 M) majFn := by
    have h1 := ymExpect4D_indicator_mono G hs β (cube4 M) hmeas_compl MeasurableSet.univ
      (Set.subset_univ _)
      (show Continuous (fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)) from continuous_const) hmaj_cont
      (fun U _ ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) hpt
    rwa [Set.indicator_univ] at h1
  have hschf := hmulti (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hMn) hβ hβ_pos.le le_rfl
    evenClass01 J hJ_cls
  rw [hJ_card] at hschf
  have hconst_pull : ymExpect4D G F.wilsonPlaq β (cube4 M) majFn =
      (Real.exp (-(β * δ_band)) ^ (r ^ 4)) * ymExpect4D G F.wilsonPlaq β (cube4 M) prodFn :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G F.wilsonPlaq β (cube4 M)
      (Real.exp (-(β * δ_band)) ^ (r ^ 4)) prodFn
  refine hind_le.trans ?_
  rw [hconst_pull]
  calc (Real.exp (-(β * δ_band)) ^ (r ^ 4)) * ymExpect4D G F.wilsonPlaq β (cube4 M) prodFn
      ≤ (Real.exp (-(β * δ_band)) ^ (r ^ 4)) *
          (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg)) ^ (r ^ 4) :=
        mul_le_mul_of_nonneg_left hschf (by positivity)
    _ = (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * δ_band))) ^ (r ^ 4) := by rw [← mul_pow]; ring

private lemma ymExpect4D_compl_iInter_indicator_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K : ℕ) (E : ℕ → Set (Link4D N → G)) (hE : ∀ j < K, MeasurableSet (E j))
    {g : (Link4D N → G) → ℝ} (hg : Continuous g) {B_g : ℝ} (hBg0 : 0 ≤ B_g)
    (_hg_nn : ∀ U, 0 ≤ g U) (hg_le : ∀ U, g U ≤ B_g) :
    ymExpect4D G s β N (((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g) ≤
      ∑ j ∈ Finset.range K, B_g * ymExpect4D G s β N ((E j)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hE_all_meas : MeasurableSet (⋂ j ∈ Finset.range K, E j) :=
    MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ hE j (Finset.mem_range.mp hj)
  have hwg := Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N hg
  have hw1 := Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β N
    (show Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) from continuous_const)
  have hint_L : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U) (linkHaar4D G N) := by
    have heq : (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U) =
        ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator (fun U ↦ wilsonBoltzmann4D s β U * g U) := by
      funext U
      by_cases hU : U ∈ (⋂ j ∈ Finset.range K, E j)ᶜ
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
    rw [heq]; exact hwg.indicator hE_all_meas.compl
  have hint_j : ∀ j ∈ Finset.range K, Integrable (fun U : Link4D N → G ↦
      B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) (linkHaar4D G N) := by
    intro j hj
    have heq : (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
        (E j)ᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U * 1) := by
      funext U
      by_cases hU : U ∈ (E j)ᶜ
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
    rw [show (fun U ↦ B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
      fun U ↦ B_g * (E j)ᶜ.indicator (fun V ↦ wilsonBoltzmann4D s β V * 1) U by rw [← heq]]
    exact (hw1.indicator (hE j (Finset.mem_range.mp hj)).compl).const_mul B_g
  have hpt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U ≤
        ∑ j ∈ Finset.range K,
          B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := fun U ↦ by
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U := (wilsonBoltzmann4D_pos s β U).le
    have hterm_nn : ∀ j ∈ Finset.range K,
        0 ≤ B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := fun j _ ↦
      mul_nonneg hBg0 (mul_nonneg hw_nn (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U))
    by_cases hU : U ∈ ⋂ j ∈ Finset.range K, E j
    · have hnot : U ∉ (⋂ j ∈ Finset.range K, E j)ᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact Finset.sum_nonneg hterm_nn
    · have hmem_c : U ∈ (⋂ j ∈ Finset.range K, E j)ᶜ := hU
      simp only [Set.mem_iInter, Finset.mem_range, not_forall] at hU
      obtain ⟨j₀, hj₀_lt, hj₀_not⟩ := hU
      have hj₀_mem : j₀ ∈ Finset.range K := Finset.mem_range.mpr hj₀_lt
      have hj₀_c : U ∈ (E j₀)ᶜ := hj₀_not
      calc wilsonBoltzmann4D s β U * ((⋂ j ∈ Finset.range K, E j)ᶜ).indicator g U
          = wilsonBoltzmann4D s β U * g U := by rw [Set.indicator_of_mem hmem_c]
        _ ≤ wilsonBoltzmann4D s β U * B_g := mul_le_mul_of_nonneg_left (hg_le U) hw_nn
        _ = B_g * (wilsonBoltzmann4D s β U * (E j₀)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
            rw [Set.indicator_of_mem hj₀_c]; ring
        _ ≤ ∑ j ∈ Finset.range K,
              B_g * (wilsonBoltzmann4D s β U * (E j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) :=
            Finset.single_le_sum hterm_nn hj₀_mem
  have hint_mono := (integral_mono hint_L (integrable_finsetSum _ hint_j) hpt).trans_eq
    (integral_finsetSum _ hint_j)
  have hdiv := div_le_div_of_nonneg_right hint_mono hZ_pos.le
  unfold ymExpect4D at hdiv ⊢
  refine hdiv.trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, mul_div_assoc]

private lemma add_le_sixteen_pow_mul_pow4 {R : ℕ} (hR : 1 ≤ R) (j : ℕ) :
    R ^ 4 + j ≤ 16 ^ j * R ^ 4 := by
  have hR4 : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R hR
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 16 k]
    nlinarith

/-- **`EB3` (`evenCollarBand_dyadic_badTail_eventually_le_one`).** Unconditional `SCHF1c` discharge
    of `M_bad ≤ 1`: along any `Tendsto K atTop atTop` and `Tendsto β_sc atTop atTop`, for any
    `0 < C_sh`, `0 < δ_band`, and `R_cut : ℕ → ℕ` with `8 * R_cut m + 8 ≤ twoLoopTorusSide M₁ K m`
    eventually, the complement integral of `exp ((C_sh⁻¹ * R ^ 4) * |κ_R - fieldMean|)` across all
    dyadic shells `j < dyadicStepsTo R hR (R_cut m)` is eventually `≤ 1` uniformly in `1 ≤ R`. -/
theorem evenCollarBand_dyadic_badTail_eventually_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_band : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (R_cut : ℕ → ℕ)
    (hRcut_fit : ∀ᶠ m : ℕ in atTop, 8 * R_cut m + 8 ≤ twoLoopTorusSide M₁ K m) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (R_cut m)),
          evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 := by
  obtain ⟨C_rate, hC_pos, hEB2⟩ := evenCollarBandGoodEvent4D_compl_prob_le_evenBox (G := G) F
  set p : ℕ := 8 * Module.finrank ℝ F.lieAlg
  set E_c : ℝ := Real.exp (2 * C_sh⁻¹)
  have hhalf_pos : 0 < δ_band / 2 := half_pos hδ
  have hzero : Tendsto (fun m : ℕ ↦
      E_c * (C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * δ_band)))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-(δ_band / 2) * β_sc m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hhalf_pos) hβ_top)
    set K_p : ℝ := E_c * C_rate * ((p : ℝ) / (δ_band / 2)) ^ p
    have hmul0 : Tendsto (fun m : ℕ ↦ K_p * Real.exp (-(δ_band / 2) * β_sc m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp0.const_mul K_p
    refine squeeze_zero' ?_ ?_ hmul0
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hm p)) (Real.exp_pos _).le)
    · filter_upwards [hβ_top.eventually_ge_atTop (0 : ℝ)] with m hm
      have hsplit : Real.exp (-(β_sc m * δ_band)) =
          Real.exp (-(δ_band / 2) * β_sc m) * Real.exp (-(δ_band / 2) * β_sc m) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le hhalf_pos hm p
      rw [hsplit]
      calc E_c * (C_rate * (β_sc m) ^ p *
              (Real.exp (-(δ_band / 2) * β_sc m) * Real.exp (-(δ_band / 2) * β_sc m)))
          = E_c * C_rate * ((β_sc m) ^ p * Real.exp (-(δ_band / 2) * β_sc m)) *
              Real.exp (-(δ_band / 2) * β_sc m) := by ring
        _ ≤ E_c * C_rate * ((p : ℝ) / (δ_band / 2)) ^ p * Real.exp (-(δ_band / 2) * β_sc m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hC_pos.le))
              (Real.exp_pos _).le
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  filter_upwards [hβ_top.eventually_ge_atTop (1 : ℝ), hRcut_fit,
    hzero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hβ1 hfit hq4 R hR
  set M_m : ℕ := twoLoopTorusSide M₁ K m
  set K_st : ℕ := dyadicStepsTo R hR (R_cut m)
  set a : ℝ := C_sh⁻¹ * (R : ℝ) ^ 4
  have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hC_sh.le) (by positivity)
  have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m))) :=
    continuous_plaqCubeCellField hs 0
  have hΦ_bdd : ∀ U : Link4D (cube4 M_m) → G,
      |plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m)) U| ≤ 1 :=
    abs_plaqCubeCellField_le F.wilsonPlaq habs hs1_pos 0
  have hmean_bdd : |fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m)
      (plaqCubeCellField F.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    have hlow : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (fun _ ↦ (-1 : ℝ)) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq 0) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs (β_sc m) (cube4 M_m)
        continuous_const hψ0 fun U ↦ (abs_le.mp (hΦ_bdd U)).1
    have hhi : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq 0) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m) (fun _ ↦ (1 : ℝ)) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs (β_sc m) (cube4 M_m)
        hψ0 continuous_const fun U ↦ (abs_le.mp (hΦ_bdd U)).2
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_sc m) (cube4 M_m) (-1)] at hlow
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_sc m) (cube4 M_m) 1] at hhi
    exact abs_le.mpr ⟨hlow, hhi⟩
  let g_fn : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
    Real.exp (a * |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
        (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)|)
  have hg_cont : Continuous g_fn := Real.continuous_exp.comp
    (continuous_const.mul
      ((continuous_ballCondExpect G hs (β_sc m) M_m R 0 hψ0).2.sub continuous_const).abs)
  have hg_le : ∀ U : Link4D (cube4 M_m) → G, g_fn U ≤ Real.exp (2 * a) := fun U ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hcond_le1 : |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
        (plaqCubeCellField F.wilsonPlaq 0) U| ≤ 1 := by
      have h1 := abs_ballCondExpect_le_ballCondExpect_abs G hs (β_sc m) (r := R) 0 hψ0 U
      have hc1 : Continuous (fun _ : Link4D (cube4 M_m) → G ↦ (1 : ℝ) + 0 * (0 : ℝ)) :=
        continuous_const
      have h2 := ballCondExpect_mono G hs (β_sc m) (r := R) 0 hψ0.abs hc1
        (fun V ↦ by simpa using hΦ_bdd V) U
      have h3 := ballCondExpect_affine G hs (β_sc m) (r := R) 0
        (show Continuous (fun _ : Link4D (cube4 M_m) → G ↦ (0 : ℝ)) from continuous_const) 1 0 U
      linarith
    have hdiff : |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
          (plaqCubeCellField F.wilsonPlaq 0) U -
        fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)| ≤ 2 := by
      calc _ ≤ |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
                (plaqCubeCellField F.wilsonPlaq 0) U| +
              |fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hcond_le1 hmean_bdd
        _ = 2 := by norm_num
    calc a * |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
          fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)|
        ≤ a * 2 := mul_le_mul_of_nonneg_left hdiff ha_nn
      _ = 2 * a := by ring
  have hunion := ymExpect4D_compl_iInter_indicator_le G hs (β_sc m) (cube4 M_m) K_st
    (fun j ↦ evenCollarBandGoodEvent4D F δ_band M_m (2 ^ j * R))
    (fun j _ ↦ (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1)
    hg_cont (Real.exp_pos _).le (fun U ↦ (Real.exp_pos _).le) hg_le
  set q_β : ℝ := C_rate * (β_sc m) ^ p * Real.exp (-(β_sc m * δ_band))
  have hq0 : 0 ≤ q_β :=
    mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg (by linarith) p)) (Real.exp_pos _).le
  have hEc_ge1 : 1 ≤ E_c := Real.one_le_exp (by positivity)
  have hq_quarter : q_β ≤ 1 / 4 := by
    have h1 : 1 * q_β ≤ E_c * q_β := mul_le_mul_of_nonneg_right hEc_ge1 hq0
    linarith [show E_c * q_β ≤ 1 / 4 from hq4]
  have hq_le1 : q_β ≤ 1 := by linarith
  have hterm_j : ∀ j ∈ Finset.range K_st,
      Real.exp (2 * a) * ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        ((evenCollarBandGoodEvent4D F δ_band M_m (2 ^ j * R))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hj_lt : 2 ^ j * R < R_cut m :=
      two_pow_lt_cutoff_of_lt_dyadicStepsTo hR (Finset.mem_range.mp hj)
    have hfit_j : 8 * (2 ^ j * R) + 8 ≤ M_m := by omega
    have hprob := hEB2 (M := M_m) (n := 2 ^ K m * dyadicConfBase M₁ m) (r := 2 ^ j * R)
      (δ_band := δ_band) rfl hfit_j hβ1
    have hexp_2a : Real.exp (2 * a) = E_c ^ (R ^ 4) := by
      dsimp [a, E_c]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hrj_pow : (2 ^ j * R) ^ 4 = 16 ^ j * R ^ 4 := by
      rw [Nat.mul_pow, ← pow_mul]
      have h24 : 2 ^ 4 = 16 := by decide
      rw [show j * 4 = 4 * j by ring, pow_mul, h24]
    have hpow_mono : q_β ^ ((2 ^ j * R) ^ 4) ≤ q_β ^ (R ^ 4 + j) := by
      rw [hrj_pow]
      exact pow_le_pow_of_le_one hq0 hq_le1 (add_le_sixteen_pow_mul_pow4 hR j)
    have hR4_ge1 : 1 ≤ R ^ 4 := Nat.one_le_pow 4 R hR
    have h14_R4 : (1 / 4 : ℝ) ^ (R ^ 4) ≤ 1 / 4 := by
      calc (1 / 4 : ℝ) ^ (R ^ 4) ≤ (1 / 4 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hR4_ge1
        _ = 1 / 4 := pow_one _
    have h14_j : q_β ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ hq0 (by linarith) j
    calc Real.exp (2 * a) * ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            ((evenCollarBandGoodEvent4D F δ_band M_m (2 ^ j * R))ᶜ.indicator fun _ ↦ (1 : ℝ))
        ≤ E_c ^ (R ^ 4) * q_β ^ ((2 ^ j * R) ^ 4) := by
          rw [hexp_2a]
          exact mul_le_mul_of_nonneg_left hprob (by positivity)
      _ ≤ E_c ^ (R ^ 4) * q_β ^ (R ^ 4 + j) :=
          mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      _ = (E_c * q_β) ^ (R ^ 4) * q_β ^ j := by rw [pow_add, mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) ^ (R ^ 4) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hq0) hq4 (R ^ 4)) h14_j
            (pow_nonneg hq0 j) (by positivity)
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right h14_R4 (by positivity)
  have hsum_le : ∑ j ∈ Finset.range K_st, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j ≤ 1 := by
    rw [← Finset.mul_sum]
    have hg := geom_sum_le_inv_one_sub_rp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) K_st
    linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
  exact hunion.trans ((Finset.sum_le_sum hterm_j).trans hsum_le)

/-- **`W2A4` (`spanningCutSet_hmgf_and_hoffB_of_bandRiccatiShells_above_coupling`).**
    `M_bad`-free reduction of `hmgf` and `SCHF3c` `hoffB` (`M_mgf ≥ max 12 (4 * M_ir + 1)`):
    combining `C3`, `MJ3`, `RP2`, and `EB3` at `R_cut m = dyadicConfBase M₁ m`, the complement tail
    `M_bad ≤ 1` is discharged unconditionally by `SCHF1c`, leaving only:
    1. UV/mesoscopic Riccati shell steps on `evenCollarBandGoodEvent4D F δ_band M_m r` for
       `r < dyadicConfBase M₁ m` above `(β_sc m / (1 + log (β_sc m))) ^ (1 / 4)`; and
    2. the single macroscopic confinement-scale MGF `≤ M_ir` at
       `2 ^ K_steps * R ≥ dyadicConfBase M₁ m`. -/
theorem spanningCutSet_hmgf_and_hoffB_of_bandRiccatiShells_above_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf M_ir δ_uv ε₀ δ_band : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 0 ≤ M_ir → 12 ≤ M_mgf → 4 * M_ir + 1 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ r : ℕ, R ≤ r → r < dyadicConfBase M₁ m →
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
                ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W)) ∧
            (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
              ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ Real.exp (t * (ballCondExpect G F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m)
                    (2 ^ dyadicStepsTo R hR1 (dyadicConfBase M₁ m) * R) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U -
                  fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField F.wilsonPlaq)) +
                  V (2 ^ dyadicStepsTo R hR1 (dyadicConfBase M₁ m) * R) U)) ≤ M_ir)) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ := spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf M_ir δ_uv ε₀ δ_band}
    hℓ hC₀ hMir_nn hM12 hMir_le huv_pos huv_le1 hε₀ hδ_band {M₁} _ {K} hK_top {β_sc} hβ_top
    hriccati ↦ ?_⟩
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hM1 : 1 ≤ M_mgf := by linarith
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hfit : ∀ᶠ m : ℕ in atTop, 8 * dyadicConfBase M₁ m + 8 ≤ twoLoopTorusSide M₁ K m := by
    filter_upwards [hK_top.eventually_ge_atTop 3] with m hmK
    unfold twoLoopTorusSide
    have hN_ge1 : 1 ≤ dyadicConfBase M₁ m :=
      Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁))
    have h2K : 8 ≤ 2 ^ K m := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ K m := Nat.pow_le_pow_right (by decide) hmK
    nlinarith
  have htail := evenCollarBand_dyadic_badTail_eventually_le_one F hcR hδ_band hβ_top
    (dyadicConfBase M₁) hfit
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hriccati, htail, hfit] with m hm htm hfit_m R hR1 hbig hRa
    let M_m : ℕ := twoLoopTorusSide M₁ K m
    let R_cut : ℕ := dyadicConfBase M₁ m
    let K_st : ℕ := dyadicStepsTo R hR1 R_cut
    let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    obtain ⟨V, hV_cont, hV0, hshell, hMir⟩ := hm R hR1 hbig hRa
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hψ : ∀ z : Site4D (cube4 M_m), Continuous (plaqCubeCellField F.wilsonPlaq z) :=
      fun z ↦ continuous_plaqCubeCellField hs z
    let E_sh : ℕ → Set (Link4D (cube4 M_m) → G) :=
      fun r ↦ evenCollarBandGoodEvent4D F δ_band M_m r
    have hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut → MeasurableSet (E_sh r) :=
      fun r _ _ ↦ (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1
    have hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m (2 * r) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r) := fun r hr1 hr2 ↦
      (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.2.1
        (hR1.trans hr1) (by omega)
    let E_all : Set (Link4D (cube4 M_m) → G) := ⋂ j ∈ Finset.range K_st, E_sh (2 ^ j * R)
    have hE_all_meas : MeasurableSet E_all :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        have hge : R ≤ 2 ^ j * R := by
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          calc R = 1 * R := (one_mul R).symm
            _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
        exact hE_meas _ hge (two_pow_lt_cutoff_of_lt_dyadicStepsTo hR1 hj')
    let c_mean : ℝ := fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)
    let X : (Link4D (cube4 M_m) → G) → ℝ :=
      fun U ↦ ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0 (plaqCubeCellField F.wilsonPlaq 0) U -
        c_mean
    have hX_cont : Continuous X :=
      (continuous_ballCondExpect G hs (β_sc m) M_m R 0 (hψ 0)).2.sub continuous_const
    have hexp_abs : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * |X U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
    have hexp_pos_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have hexp_neg_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp ((-a) * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have ht_pos : ∀ r : ℕ, R ≤ r → |a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_of_nonneg ha]
      exact haC.trans (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hr) 4)
    have ht_neg : ∀ r : ℕ, R ≤ r → |-a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_neg]; exact ht_pos r hr
    have hpos_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 (hψ 0) c_mean (F.c_R * C_ann₀) a V hV_cont hV0 E_sh hE_meas hE_ext
      (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_pos r hr1) W hW)
    have hneg_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 (hψ 0) c_mean (F.c_R * C_ann₀) (-a) V hV_cont hV0 E_sh hE_meas hE_ext
      (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_neg r hr1) W hW)
    have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by exact_mod_cast hR1) 4
    have hprod_le1 : ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2 ≤ 1 := by
      have hdiv : ((F.c_R * C_ann₀) * a) / (R : ℝ) ^ 4 ≤ 1 :=
        (div_le_one hR4_pos).mpr (by linarith [haC])
      have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
      rw [one_pow] at hsq
      refine (le_of_eq ?_).trans hsq
      rw [div_pow, div_pow, mul_pow]; ring
    have hexp_128 :
        Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) *
          ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) ≤ Real.exp (128 / 255 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      calc (256 / 255 : ℝ) * (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2
          = (128 / 255 : ℝ) * (((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) := by ring
        _ ≤ (128 / 255 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
        _ = 128 / 255 := mul_one _
    have hneg_sq : (-a) ^ 2 = a ^ 2 := by ring
    dsimp only at hpos_rp hneg_rp
    rw [hneg_sq] at hneg_rp
    have hpos_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * X U))) ≤ Real.exp (128 / 255 : ℝ) * M_ir :=
      hpos_rp.trans (mul_le_mul hexp_128 (hMir (ht_pos R le_rfl))
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m)
          fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le)
    have hneg_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp ((-a) * X U))) ≤ Real.exp (128 / 255 : ℝ) * M_ir :=
      hneg_rp.trans (mul_le_mul hexp_128 (hMir (ht_neg R le_rfl))
        (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m)
          fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le)
    have hind_good : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * |X U|))) ≤ 4 * M_ir := by
      have hpt_sum : ∀ U ∈ E_all,
          Real.exp (a * |X U|) ≤ Real.exp (a * X U) + Real.exp ((-a) * X U) := fun U _ ↦ by
        rcases le_or_gt 0 (X U) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-a) * X U)]
        · rw [abs_of_neg h0, show a * (-X U) = (-a) * X U by ring]
          linarith [Real.exp_pos (a * X U)]
      have hexp_sum_cont : Continuous (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) :=
        hexp_pos_X.add hexp_neg_X
      have hmono := ymExpect4D_indicator_mono G hs (β_sc m) (cube4 M_m) hE_all_meas hE_all_meas
        (Set.Subset.refl E_all) hexp_abs hexp_sum_cont
        (fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hpt_sum
      have hind_add : E_all.indicator (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) =
          fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
            E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU]
      have hsum_int : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp (a * X V'))) +
            ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp ((-a) * X V'))) := by
        have hw1 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_pos_X).indicator hE_all_meas
        have hw2 := (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_neg_X).indicator hE_all_meas
        unfold ymExpect4D
        rw [← add_div]
        congr 1
        have hpt : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              (E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
                E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U)) =
            fun U ↦ E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) U := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU, mul_add]
        have h1 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp (a * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        have h2 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        rw [hpt, h1, h2]
        exact integral_add hw1 hw2
      rw [hind_add, hsum_int] at hmono
      have h2_4 : (2 * Real.exp (128 / 255 : ℝ)) * M_ir ≤ 4 * M_ir :=
        mul_le_mul_of_nonneg_right two_mul_exp_128_div_255_le_four hMir_nn
      linarith
    have htot_ball : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp (a * |X U|)) ≤ 4 * M_ir + 1 := by
      rw [ymExpect4D_eq_indicator_add_compl G hs (β_sc m) (cube4 M_m) hE_all_meas hexp_abs]
      exact add_le_add hind_good (htm R hR1)
    have hann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R (plaqCubeCellField F.wilsonPlaq) 0 U) :=
      continuous_annulusCondCentred G hs (β_sc m) hψ 0
    have hE_ann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
    have hind_span : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        ((spanningCutSetGoodEvent4D F ε₀ M_m R).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
      have hZ := wilsonPartition4D_pos G hs (β_sc m) (cube4 M_m)
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono_of_nonneg
        (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
        (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs (β_sc m) (cube4 M_m)
          hE_ann_cont)
        (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
          (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
          (wilsonBoltzmann4D_pos _ _ U).le)) hZ.le
    have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs (β_sc m) hR1
      (ψ := plaqCubeCellField F.wilsonPlaq) 0 (hψ 0) ha
    exact ((hind_span.trans hMJ3).trans htot_ball).trans hMir_le
  have hmgf := hC3 F hplaq hC₀_pos hM12 K β_sc (hβ_top.eventually_ge_atTop 1) hlarge
  have hoff := faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf F hℓ hC₀ hM1
    huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hmgf, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2⟩

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
