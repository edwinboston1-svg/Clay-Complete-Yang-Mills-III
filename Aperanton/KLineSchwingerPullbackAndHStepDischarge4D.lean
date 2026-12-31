/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UniqueCauchyLimitAndFlow4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# Exact Markov Blocking Observable Pullback, Scale-Free Effective-Action Log-Ratio `ymExpect4D`
  Transfer, Direct Concrete Discharge of `StepI3ContinuumInput4D.hstep` on `latticeSchwinger`,
  and `O(1 / |ln a_m|)` Bare-Reprojection Failure Foil (`UNB §107`, `KHSW1`–`KHSW4`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 107
(`16274f60a8`), directly answering Swarm Dispatch `#399` Item 3 & `#403`: bridges concrete
non-perturbative `L = 3 K_line` (or general Markov blocking) effective-action log-ratio bounds on
`linkHaar4D G N_f × linkHaar4D G N_c` straight into concrete `latticeSchwinger` step differences
and `UniqueCauchyLimitAndFlow4D.StepI3ContinuumInput4D.hstep` (`L1978–1986`, `52.8(4)`), welding
directly into `stepI3ContinuumInput_gives_unique_o4_gapped_limit` (`∃! S_cont`).

## Main Results (`9` Staked Declarations)
1. **`KHSW1`** (`markovPullbackObs4D`, `markovBlockedEffBoltzmann4D`,
   `ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer`):
   Exact Fubini pullback identity on `linkHaar4D G N_f × linkHaar4D G N_c` and **scale-free**
   non-perturbative expectation transfer (automatically cancelling any positive vacuum-energy
   normalization constant `c_0 > 0`!):
   `|ymExpect4D ... O_pb - ymExpect4D ... O| ≤
      B_O * ((Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2)`.
2. **`KHSW2`** (`norm_latticeSchwinger_step_sub_le_of_siteCorr_split`,
   `khsw_exp_two_eta_sub_one_and_tail_domination_symanzik`):
   Concrete `latticeSchwinger` step-difference bound splitting pointwise `siteCorr` increments into
   observable-smearing (`ε_obs`) and Markov blocking measure-transfer (`ε_rg`), plus elementary
   `Pass 115B` Symanzik domination `exp(2 η) - 1 ≤ 4 η` (`0 ≤ η ≤ 1 / 4`).
3. **`KHSW3`** (`stepI3ContinuumInput_of_markovBlocking_stepBound`,
   `khsw_unique_o4_gapped_limit_of_markovBlocking_hstep`):
   Constructs `StepI3ContinuumInput4D G L` discharging `hstep` verbatim from `KHSW1` + `KHSW2`
   (with concrete `C_UV n F := c_UV n * ∫ x, ‖F.1 x‖`, `C_IR n F := c_IR n * ∫ x, ‖F.1 x‖`) and
   welds straight into `stepI3ContinuumInput_gives_unique_o4_gapped_limit` (`∃! S_cont`).
4. **`KHSW4`** (`khsw_nonSummable_log_remainder_refuses_symanzik_hstep_foil`,
   `khsw_su2_su3_u1_hstep_discharge_and_foil_weld_4D`):
   Sharp `O(1 / (1 + |ln a_m|))` bare-reprojection refusal foil along `a_m = 3^{-m}` and
   simultaneous concrete `4D SU(2)` / `#P1 4D SU(3)` / `4D U(1)` weld.

## Candor (`Law 51`)
`W = 0` on Fubini's theorem, `L¹` total-variation bounds, elementary exponential inequalities,
`latticeSchwinger_apply_siteCorr`, and `stepI3ContinuumInput_gives_unique_o4_gapped_limit`.
Discharging the remaining open dynamical inputs of `StepI3ContinuumInput4D` (`hoffB`,
`hrot345_decay`, `hUrsell4_lb`), computing the explicit quantitative `η_m` and `ε_obs(m)`
constants for the full nonlinear 4D `L = 3 K_line` measure, and `(UNB)`, `52.8(2)`, `52.8(3)`,
and `CLAY_STATEMENT_4D` remain `OPEN`.
**`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**

## What this file does not prove

* The bounds on the blocked effective action.  `stepI3ContinuumInput_of_markovBlocking_stepBound`
  takes them as hypotheses at every rung (`hmatch`, `hlf_eff`, `hlf_c`, `hη_sym`, `hδ1_a`,
  `hδ2_a`), with the smearing bound `hobs_smear`.  None of them is proved here for Wilson's
  measure at any coupling, and no Markov kernel `K_step` is constructed.
* `hoffB`, `hrot345_decay`, `hUrsell4_lb`: hypotheses of the same construction.
* A limit.  `khsw_unique_o4_gapped_limit_of_markovBlocking_hstep` restates
  `stepI3ContinuumInput_gives_unique_o4_gapped_limit` for a given `StepI3ContinuumInput4D`, and
  the last theorem takes two such structures as given; none is inhabited here.
* `UnboundedCold`.  The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.KLineSchwingerPullbackAndHStepDischarge4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D Aperanton.O4Restoration
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.UniqueCauchyLimitAndFlow4D
open Aperanton.SUNCompactSimpleLieGroup4D
open MeasureTheory Set Filter Topology Finset

noncomputable section

/-! ## Section 1 (`KHSW1`): Exact Markov Pullback & Scale-Free Log-Ratio `ymExpect4D` Transfer -/

/-- Exact Markov blocking pullback of a coarse observable `O : (Link4D N_c → G) → ℝ` through
    a blocking kernel `K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ`:
    `O_pb(U) := ∫ V, K U V * O V ∂(linkHaar4D G N_c)`. -/
def markovPullbackObs4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_c μ)]
    (K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ)
    (O : (Link4D N_c → G) → ℝ) (U : Link4D N_f → G) : ℝ :=
  ∫ V : Link4D N_c → G, K U V * O V ∂(linkHaar4D G N_c)

/-- Exact blocked coarse effective Boltzmann weight induced by a blocking kernel `K`:
    `Z_eff(V) := ∫ U, wilsonBoltzmann4D s β_f U * K U V ∂(linkHaar4D G N_f)`. -/
def markovBlockedEffBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_f μ)]
    (s : G → ℝ) (β_f : ℝ)
    (K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ)
    (V : Link4D N_c → G) : ℝ :=
  ∫ U : Link4D N_f → G, wilsonBoltzmann4D s β_f U * K U V ∂(linkHaar4D G N_f)

private lemma one_sub_exp_neg_le_exp_sub_one (x : ℝ) :
    1 - Real.exp (-x) ≤ Real.exp x - 1 := by
  have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
  have h1 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : (Real.exp (-(x / 2))) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 = Real.exp x - 2 + Real.exp (-x) := by
    calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2
        = (Real.exp (x / 2)) ^ 2 - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2))) +
            (Real.exp (-(x / 2))) ^ 2 := by ring
      _ = Real.exp x - 2 + Real.exp (-x) := by rw [h1, h2, h3]; ring
  linarith

/-- **`KHSW1` (`ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer`):**
    1. **Exact Non-Perturbative Fubini Pullback Identity (`0` approximation error):**
       `ymExpect4D G s β_f N_f (markovPullbackObs4D G K O) =
          (∫ V, Z_eff V * O V ∂(linkHaar4D G N_c)) / wilsonPartition4D G s β_f N_f`;
    2. **Scale-Free Effective-Action Log-Ratio + Large-Field `L¹` Expectation Transfer:**
       For ANY positive normalization constant `c_0 > 0` (which cancels identically!), measurable
       small-field region `Ω_c`, log-ratio error `η ≥ 0`, and large-field tails
       `δ_1, δ_2 ∈ [0, 1)`:
       `|ymExpect4D G s β_f N_f O_pb - ymExpect4D G s β_c N_c O| ≤
          B_O * ((Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2)`. -/
theorem ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    {s : G → ℝ} (hs : Continuous s) (β_f β_c : ℝ)
    (K : (Link4D N_f → G) → (Link4D N_c → G) → ℝ)
    (hK_cont : Continuous (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦ K p.1 p.2))
    (hK_nn : ∀ U V, 0 ≤ K U V)
    (hK_markov : ∀ U : Link4D N_f → G, ∫ V : Link4D N_c → G, K U V ∂(linkHaar4D G N_c) = 1)
    (O : (Link4D N_c → G) → ℝ) (hO_cont : Continuous O)
    {B_O : ℝ} (hB_nn : 0 ≤ B_O) (hO_bd : ∀ V, |O V| ≤ B_O)
    (Ω_c : Set (Link4D N_c → G)) (hΩ_meas : MeasurableSet Ω_c)
    {c_0 η δ_1 δ_2 : ℝ} (hc0_pos : 0 < c_0) (hη_nn : 0 ≤ η)
    (hδ1_nn : 0 ≤ δ_1) (_hδ1_lt : δ_1 < 1) (hδ2_nn : 0 ≤ δ_2) (hδ2_lt : δ_2 < 1)
    (hmatch : ∀ V ∈ Ω_c,
      Real.exp (-η) * (c_0 * wilsonBoltzmann4D s β_c V) ≤
        markovBlockedEffBoltzmann4D G s β_f K V ∧
      markovBlockedEffBoltzmann4D G s β_f K V ≤
        Real.exp η * (c_0 * wilsonBoltzmann4D s β_c V))
    (hlf_eff : (∫ V in Ω_cᶜ, markovBlockedEffBoltzmann4D G s β_f K V ∂(linkHaar4D G N_c)) /
        wilsonPartition4D G s β_f N_f ≤ δ_1)
    (hlf_c : (∫ V in Ω_cᶜ, wilsonBoltzmann4D s β_c V ∂(linkHaar4D G N_c)) /
        wilsonPartition4D G s β_c N_c ≤ δ_2) :
    ymExpect4D G s β_f N_f (markovPullbackObs4D G K O) =
      (∫ V : Link4D N_c → G, markovBlockedEffBoltzmann4D G s β_f K V * O V
        ∂(linkHaar4D G N_c)) / wilsonPartition4D G s β_f N_f ∧
    |ymExpect4D G s β_f N_f (markovPullbackObs4D G K O) - ymExpect4D G s β_c N_c O| ≤
      B_O * ((Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2) := by
  set Z_eff := markovBlockedEffBoltzmann4D G s β_f K
  set Z_f := wilsonPartition4D G s β_f N_f
  set Z_c := wilsonPartition4D G s β_c N_c
  set W_c := wilsonBoltzmann4D (N := N_c) s β_c
  have hZf_pos : 0 < Z_f := wilsonPartition4D_pos G hs β_f N_f
  have hZc_pos : 0 < Z_c := wilsonPartition4D_pos G hs β_c N_c
  have hW_f_cont : Continuous (wilsonBoltzmann4D (N := N_f) s β_f) :=
    continuous_wilsonBoltzmann4D G hs β_f
  have hW_c_cont : Continuous W_c := continuous_wilsonBoltzmann4D G hs β_c
  have hWK_cont : Continuous (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦
      wilsonBoltzmann4D s β_f p.1 * K p.1 p.2) :=
    (hW_f_cont.comp continuous_fst).mul hK_cont
  have hWKO_cont : Continuous (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦
      wilsonBoltzmann4D s β_f p.1 * (K p.1 p.2 * O p.2)) :=
    (hW_f_cont.comp continuous_fst).mul (hK_cont.mul (hO_cont.comp continuous_snd))
  have hWK_int : Integrable (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦
      wilsonBoltzmann4D s β_f p.1 * K p.1 p.2)
      ((linkHaar4D G N_f).prod (linkHaar4D G N_c)) :=
    hWK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWKO_int : Integrable (fun p : (Link4D N_f → G) × (Link4D N_c → G) ↦
      wilsonBoltzmann4D s β_f p.1 * (K p.1 p.2 * O p.2))
      ((linkHaar4D G N_f).prod (linkHaar4D G N_c)) :=
    hWKO_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZeff_int : Integrable Z_eff (linkHaar4D G N_c) := by
    dsimp only [Z_eff, markovBlockedEffBoltzmann4D]
    exact hWK_int.integral_prod_right
  have hZeffO_int : Integrable (fun V : Link4D N_c → G ↦ Z_eff V * O V) (linkHaar4D G N_c) := by
    have heq : (fun V : Link4D N_c → G ↦ Z_eff V * O V) =
        fun V ↦ ∫ U : Link4D N_f → G, wilsonBoltzmann4D s β_f U * (K U V * O V)
          ∂(linkHaar4D G N_f) := by
      funext V
      dsimp only [Z_eff, markovBlockedEffBoltzmann4D]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
    rw [heq]
    exact hWKO_int.integral_prod_right
  have hWc_int : Integrable W_c (linkHaar4D G N_c) :=
    hW_c_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWcO_int : Integrable (fun V : Link4D N_c → G ↦ W_c V * O V) (linkHaar4D G N_c) :=
    (hW_c_cont.mul hO_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZeff_nn : ∀ V : Link4D N_c → G, 0 ≤ Z_eff V := fun V ↦ by
    dsimp only [Z_eff, markovBlockedEffBoltzmann4D]
    exact integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β_f U).le (hK_nn U V)
  have hZeff_tot : (∫ V : Link4D N_c → G, Z_eff V ∂(linkHaar4D G N_c)) = Z_f := by
    dsimp only [Z_eff, markovBlockedEffBoltzmann4D, Z_f, wilsonPartition4D]
    rw [← MeasureTheory.integral_integral_swap hWK_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [integral_const_mul, hK_markov U, mul_one]
  have hpull : ymExpect4D G s β_f N_f (markovPullbackObs4D G K O) =
      (∫ V : Link4D N_c → G, Z_eff V * O V ∂(linkHaar4D G N_c)) / Z_f := by
    unfold ymExpect4D markovPullbackObs4D
    congr 1
    have hpull_rw :
        (∫ U : Link4D N_f → G, wilsonBoltzmann4D s β_f U *
            (∫ V : Link4D N_c → G, K U V * O V ∂(linkHaar4D G N_c)) ∂(linkHaar4D G N_f)) =
        ∫ U : Link4D N_f → G, ∫ V : Link4D N_c → G,
          wilsonBoltzmann4D s β_f U * (K U V * O V) ∂(linkHaar4D G N_c) ∂(linkHaar4D G N_f) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    rw [hpull_rw, MeasureTheory.integral_integral_swap hWKO_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only [Z_eff, markovBlockedEffBoltzmann4D]
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
  refine ⟨hpull, ?_⟩
  set p_eff : (Link4D N_c → G) → ℝ := fun V ↦ Z_eff V / Z_f
  set p_c : (Link4D N_c → G) → ℝ := fun V ↦ W_c V / Z_c
  have hp_eff_int : Integrable p_eff (linkHaar4D G N_c) := hZeff_int.div_const Z_f
  have hp_c_int : Integrable p_c (linkHaar4D G N_c) := hWc_int.div_const Z_c
  have hp_eff_nn : ∀ V, 0 ≤ p_eff V := fun V ↦ div_nonneg (hZeff_nn V) hZf_pos.le
  have hp_c_nn : ∀ V, 0 ≤ p_c V := fun V ↦ div_nonneg (wilsonBoltzmann4D_pos s β_c V).le hZc_pos.le
  have hp_eff_tot : (∫ V : Link4D N_c → G, p_eff V ∂(linkHaar4D G N_c)) = 1 := by
    dsimp only [p_eff]; rw [integral_div, hZeff_tot, div_self hZf_pos.ne']
  have hWc_tot : (∫ V : Link4D N_c → G, W_c V ∂(linkHaar4D G N_c)) = Z_c := by
    dsimp only [W_c, Z_c, wilsonPartition4D]
  have hp_c_tot : (∫ V : Link4D N_c → G, p_c V ∂(linkHaar4D G N_c)) = 1 := by
    dsimp only [p_c]; rw [integral_div, hWc_tot, div_self hZc_pos.ne']
  have hp_eff_compl : (∫ V in Ω_cᶜ, p_eff V ∂(linkHaar4D G N_c)) ≤ δ_1 := by
    dsimp only [p_eff]; rw [integral_div]; exact hlf_eff
  have hp_c_compl : (∫ V in Ω_cᶜ, p_c V ∂(linkHaar4D G N_c)) ≤ δ_2 := by
    dsimp only [p_c]; rw [integral_div]; exact hlf_c
  have hp_eff_sf_lb : 1 - δ_1 ≤ ∫ V in Ω_c, p_eff V ∂(linkHaar4D G N_c) := by
    have hsplit := MeasureTheory.integral_add_compl hΩ_meas hp_eff_int
    linarith
  have hp_c_sf_lb : 1 - δ_2 ≤ ∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c) := by
    have hsplit := MeasureTheory.integral_add_compl hΩ_meas hp_c_int
    linarith
  have hp_eff_sf_ub : (∫ V in Ω_c, p_eff V ∂(linkHaar4D G N_c)) ≤ 1 := by
    have hle := setIntegral_le_integral (s := Ω_c) hp_eff_int
      (Filter.Eventually.of_forall hp_eff_nn)
    linarith
  have hp_c_sf_ub : (∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c)) ≤ 1 := by
    have hle := setIntegral_le_integral (s := Ω_c) hp_c_int
      (Filter.Eventually.of_forall hp_c_nn)
    linarith
  set r : ℝ := c_0 * Z_c / Z_f
  have hr_pos : 0 < r := div_pos (mul_pos hc0_pos hZc_pos) hZf_pos
  have hpt_ratio : ∀ V ∈ Ω_c,
      Real.exp (-η) * r * p_c V ≤ p_eff V ∧ p_eff V ≤ Real.exp η * r * p_c V := by
    intro V hV
    have hm := hmatch V hV
    dsimp only [p_eff, p_c, r]
    constructor
    · have h1 := div_le_div_of_nonneg_right hm.1 hZf_pos.le
      have heq : Real.exp (-η) * (c_0 * W_c V) / Z_f =
          Real.exp (-η) * (c_0 * Z_c / Z_f) * (W_c V / Z_c) := by
        field_simp [hZc_pos.ne', hZf_pos.ne']
      linarith
    · have h2 := div_le_div_of_nonneg_right hm.2 hZf_pos.le
      have heq : Real.exp η * (c_0 * W_c V) / Z_f =
          Real.exp η * (c_0 * Z_c / Z_f) * (W_c V / Z_c) := by
        field_simp [hZc_pos.ne', hZf_pos.ne']
      linarith
  have hr_lb : (1 - δ_1) * Real.exp (-η) ≤ r := by
    have hint_ub := MeasureTheory.setIntegral_mono_on hp_eff_int.integrableOn
      (hp_c_int.const_mul (Real.exp η * r)).integrableOn hΩ_meas
      (fun V hV ↦ (hpt_ratio V hV).2)
    rw [MeasureTheory.integral_const_mul] at hint_ub
    have h1 : 1 - δ_1 ≤ Real.exp η * r := by
      have hmul : Real.exp η * r * (∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c)) ≤ Real.exp η * r := by
        have hpos_er : 0 ≤ Real.exp η * r := mul_nonneg (Real.exp_pos _).le hr_pos.le
        calc Real.exp η * r * (∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c))
            ≤ Real.exp η * r * 1 := mul_le_mul_of_nonneg_left hp_c_sf_ub hpos_er
          _ = Real.exp η * r := mul_one _
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-η)).le
    have hcancel : Real.exp η * r * Real.exp (-η) = r := by
      calc Real.exp η * r * Real.exp (-η) = (Real.exp η * Real.exp (-η)) * r := by ring
        _ = 1 * r := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = r := one_mul r
    linarith
  have hr_ub : r ≤ Real.exp η / (1 - δ_2) := by
    have hint_lb := MeasureTheory.setIntegral_mono_on
      (hp_c_int.const_mul (Real.exp (-η) * r)).integrableOn hp_eff_int.integrableOn hΩ_meas
      (fun V hV ↦ (hpt_ratio V hV).1)
    rw [MeasureTheory.integral_const_mul] at hint_lb
    have hpos_er : 0 ≤ Real.exp (-η) * r := mul_nonneg (Real.exp_pos _).le hr_pos.le
    have h1 : Real.exp (-η) * r * (1 - δ_2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hp_c_sf_lb hpos_er
      linarith
    have h1δ2 : 0 < 1 - δ_2 := by linarith
    have h2 : Real.exp (-η) * r ≤ 1 / (1 - δ_2) := (le_div_iff₀ h1δ2).mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos η).le
    have hcancel : Real.exp η * (Real.exp (-η) * r) = r := by
      calc Real.exp η * (Real.exp (-η) * r) = (Real.exp η * Real.exp (-η)) * r := by ring
        _ = 1 * r := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = r := one_mul r
    have hrhs : Real.exp η * (1 / (1 - δ_2)) = Real.exp η / (1 - δ_2) := by ring
    linarith
  set α : ℝ := (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + δ_1
  have h1δ2_pos : 0 < 1 - δ_2 := by linarith
  have hexp2_ge : 1 ≤ Real.exp (2 * η) := Real.one_le_exp (by linarith)
  have hα_nn : 0 ≤ α := add_nonneg (div_nonneg (by linarith) h1δ2_pos.le) hδ1_nn
  have habs_sf : ∀ V ∈ Ω_c, |p_eff V - p_c V| ≤ α * p_c V := by
    intro V hV
    have hpr := hpt_ratio V hV
    have hexp_mul : Real.exp η * Real.exp η = Real.exp (2 * η) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg_mul : Real.exp (-η) * Real.exp (-η) = Real.exp (-(2 * η)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hub_fac : Real.exp η * r - 1 ≤ α := by
      have h1 : Real.exp η * r ≤ Real.exp (2 * η) / (1 - δ_2) := by
        have h := mul_le_mul_of_nonneg_left hr_ub (Real.exp_pos η).le
        have hrhs : Real.exp η * (Real.exp η / (1 - δ_2)) = Real.exp (2 * η) / (1 - δ_2) := by
          rw [← mul_div_assoc, hexp_mul]
        linarith
      have h2 : Real.exp (2 * η) / (1 - δ_2) - 1 = (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) := by
        field_simp [h1δ2_pos.ne']
        ring
      dsimp only [α]
      linarith
    have hlb_fac : 1 - Real.exp (-η) * r ≤ α := by
      have h1 : (1 - δ_1) * Real.exp (-(2 * η)) ≤ Real.exp (-η) * r := by
        have h := mul_le_mul_of_nonneg_left hr_lb (Real.exp_pos (-η)).le
        have hlhs : Real.exp (-η) * ((1 - δ_1) * Real.exp (-η)) =
            (1 - δ_1) * Real.exp (-(2 * η)) := by
          calc Real.exp (-η) * ((1 - δ_1) * Real.exp (-η))
              = (1 - δ_1) * (Real.exp (-η) * Real.exp (-η)) := by ring
            _ = (1 - δ_1) * Real.exp (-(2 * η)) := by rw [hexp_neg_mul]
        linarith
      have h2 : 1 - Real.exp (-(2 * η)) ≤ Real.exp (2 * η) - 1 :=
        one_sub_exp_neg_le_exp_sub_one (2 * η)
      have h3 : Real.exp (-(2 * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : δ_1 * Real.exp (-(2 * η)) ≤ δ_1 := by
        calc δ_1 * Real.exp (-(2 * η)) ≤ δ_1 * 1 := mul_le_mul_of_nonneg_left h3 hδ1_nn
          _ = δ_1 := mul_one _
      have h5 : Real.exp (2 * η) - 1 ≤ (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) := by
        rw [le_div_iff₀ h1δ2_pos]
        nlinarith
      dsimp only [α]
      linarith
    rw [abs_le]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hlb_fac (hp_c_nn V)
      linarith [hpr.1]
    · have h2 := mul_le_mul_of_nonneg_right hub_fac (hp_c_nn V)
      linarith [hpr.2]
  have hdiff_eq : ymExpect4D G s β_f N_f (markovPullbackObs4D G K O) - ymExpect4D G s β_c N_c O =
      ∫ V : Link4D N_c → G, (p_eff V - p_c V) * O V ∂(linkHaar4D G N_c) := by
    rw [hpull]
    unfold ymExpect4D
    have h1 : (∫ V : Link4D N_c → G, Z_eff V * O V ∂(linkHaar4D G N_c)) / Z_f =
        ∫ V : Link4D N_c → G, p_eff V * O V ∂(linkHaar4D G N_c) := by
      dsimp only [p_eff]; rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
    have h2 : (∫ V : Link4D N_c → G, W_c V * O V ∂(linkHaar4D G N_c)) / Z_c =
        ∫ V : Link4D N_c → G, p_c V * O V ∂(linkHaar4D G N_c) := by
      dsimp only [p_c]; rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
    have h1_int : Integrable (fun V : Link4D N_c → G ↦ p_eff V * O V) (linkHaar4D G N_c) := by
      have heq : (fun V : Link4D N_c → G ↦ p_eff V * O V) = fun V ↦ (Z_eff V * O V) / Z_f := by
        funext V; dsimp only [p_eff]; ring
      rw [heq]; exact hZeffO_int.div_const Z_f
    have h2_int : Integrable (fun V : Link4D N_c → G ↦ p_c V * O V) (linkHaar4D G N_c) := by
      have heq : (fun V : Link4D N_c → G ↦ p_c V * O V) = fun V ↦ (W_c V * O V) / Z_c := by
        funext V; dsimp only [p_c]; ring
      rw [heq]; exact hWcO_int.div_const Z_c
    rw [h1, h2, ← integral_sub h1_int h2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  rw [hdiff_eq]
  have h1_int : Integrable (fun V : Link4D N_c → G ↦ p_eff V * O V) (linkHaar4D G N_c) := by
    have heq : (fun V : Link4D N_c → G ↦ p_eff V * O V) = fun V ↦ (Z_eff V * O V) / Z_f := by
      funext V; dsimp only [p_eff]; ring
    rw [heq]; exact hZeffO_int.div_const Z_f
  have h2_int : Integrable (fun V : Link4D N_c → G ↦ p_c V * O V) (linkHaar4D G N_c) := by
    have heq : (fun V : Link4D N_c → G ↦ p_c V * O V) = fun V ↦ (W_c V * O V) / Z_c := by
      funext V; dsimp only [p_c]; ring
    rw [heq]; exact hWcO_int.div_const Z_c
  have hsubO_int : Integrable (fun V : Link4D N_c → G ↦ (p_eff V - p_c V) * O V)
      (linkHaar4D G N_c) := by
    have heq : (fun V : Link4D N_c → G ↦ (p_eff V - p_c V) * O V) =
        fun V ↦ p_eff V * O V - p_c V * O V := by funext V; ring
    rw [heq]; exact h1_int.sub h2_int
  have habs_int : Integrable (fun V : Link4D N_c → G ↦ |p_eff V - p_c V|) (linkHaar4D G N_c) :=
    (hp_eff_int.sub hp_c_int).abs
  have hle_B : |∫ V : Link4D N_c → G, (p_eff V - p_c V) * O V ∂(linkHaar4D G N_c)| ≤
      B_O * ∫ V : Link4D N_c → G, |p_eff V - p_c V| ∂(linkHaar4D G N_c) := by
    calc |∫ V : Link4D N_c → G, (p_eff V - p_c V) * O V ∂(linkHaar4D G N_c)|
        ≤ ∫ V : Link4D N_c → G, |(p_eff V - p_c V) * O V| ∂(linkHaar4D G N_c) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ V : Link4D N_c → G, B_O * |p_eff V - p_c V| ∂(linkHaar4D G N_c) :=
          integral_mono hsubO_int.abs (habs_int.const_mul B_O) fun V ↦ by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hO_bd V) (abs_nonneg _)
      _ = B_O * ∫ V : Link4D N_c → G, |p_eff V - p_c V| ∂(linkHaar4D G N_c) :=
          integral_const_mul B_O _
  have hL1_sf : (∫ V in Ω_c, |p_eff V - p_c V| ∂(linkHaar4D G N_c)) ≤ α := by
    have h1 := MeasureTheory.setIntegral_mono_on habs_int.integrableOn
      (hp_c_int.const_mul α).integrableOn hΩ_meas habs_sf
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 : α * (∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c)) ≤ α := by
      calc α * (∫ V in Ω_c, p_c V ∂(linkHaar4D G N_c))
          ≤ α * 1 := mul_le_mul_of_nonneg_left hp_c_sf_ub hα_nn
        _ = α := mul_one α
    linarith
  have hL1_lf : (∫ V in Ω_cᶜ, |p_eff V - p_c V| ∂(linkHaar4D G N_c)) ≤ δ_1 + δ_2 := by
    have h1 := MeasureTheory.setIntegral_mono_on habs_int.integrableOn
      (hp_eff_int.add hp_c_int).integrableOn hΩ_meas.compl fun V _ ↦ by
        calc |p_eff V - p_c V| ≤ |p_eff V| + |p_c V| := abs_sub _ _
          _ = p_eff V + p_c V := by rw [abs_of_nonneg (hp_eff_nn V), abs_of_nonneg (hp_c_nn V)]
    dsimp only [Pi.add_apply] at h1
    rw [MeasureTheory.integral_add hp_eff_int.integrableOn hp_c_int.integrableOn] at h1
    linarith
  have hL1_tot : (∫ V : Link4D N_c → G, |p_eff V - p_c V| ∂(linkHaar4D G N_c)) ≤
      (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2 := by
    have hsplit := MeasureTheory.integral_add_compl hΩ_meas habs_int
    dsimp only [α] at hL1_sf
    linarith
  exact hle_B.trans (mul_le_mul_of_nonneg_left hL1_tot hB_nn)

/-! ## Section 2 (`KHSW2`): Concrete `latticeSchwinger` Step Split & Symanzik Domination -/

/-- **`KHSW2a` (`norm_latticeSchwinger_step_sub_le_of_siteCorr_split`):**
    Concrete `latticeSchwinger` step-difference bound directly on `SchwartzMap (SpacetimeN n) ℂ`:
    splitting the pointwise `siteCorr` difference across any intermediate pullback correlator
    `mid : SpacetimeN n → ℝ` into observable-smearing error (`ε_obs`) and RG measure-transfer
    error (`ε_rg`) on `{x | F x ≠ 0}` yields
    `‖latticeSchwinger ... F - latticeSchwinger ... F‖ ≤ (ε_obs + ε_rg) * ∫ x, ‖F x‖`. -/
theorem norm_latticeSchwinger_step_sub_le_of_siteCorr_split
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β_f β_c : ℝ) (N_f N_c : Fin 4 → ℕ) [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (a_f a_c : ℝ)
    (φ_f : Site4D N_f → (Link4D N_f → G) → ℝ)
    (φ_c : Site4D N_c → (Link4D N_c → G) → ℝ)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ)
    (mid : SpacetimeN n → ℝ) {ε_obs ε_rg : ℝ}
    (hobs : ∀ x : SpacetimeN n, F x ≠ 0 → |siteCorr s β_f N_f a_f φ_f n x - mid x| ≤ ε_obs)
    (hrg : ∀ x : SpacetimeN n, F x ≠ 0 → |mid x - siteCorr s β_c N_c a_c φ_c n x| ≤ ε_rg) :
    ‖latticeSchwinger s β_f N_f a_f φ_f n F - latticeSchwinger s β_c N_c a_c φ_c n F‖ ≤
      (ε_obs + ε_rg) * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hFint : Integrable (fun x : SpacetimeN n ↦ F x) volume := F.integrable
  have hFG_f : Integrable
      (fun x : SpacetimeN n ↦ F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ)) volume := by
    have hGF : Integrable
        (fun x : SpacetimeN n ↦ ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) * F x) volume :=
      hFint.bdd_mul (c := siteCorrBound s β_f N_f φ_f n)
        (memLp_siteCorr s β_f N_f a_f φ_f n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_siteCorr_le s β_f N_f a_f φ_f n x)
    have heq : (fun x : SpacetimeN n ↦ F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ)) =
        fun x ↦ ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) * F x := by funext x; ring
    rw [heq]; exact hGF
  have hFG_c : Integrable
      (fun x : SpacetimeN n ↦ F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ)) volume := by
    have hGF : Integrable
        (fun x : SpacetimeN n ↦ ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ) * F x) volume :=
      hFint.bdd_mul (c := siteCorrBound s β_c N_c φ_c n)
        (memLp_siteCorr s β_c N_c a_c φ_c n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_siteCorr_le s β_c N_c a_c φ_c n x)
    have heq : (fun x : SpacetimeN n ↦ F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ)) =
        fun x ↦ ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ) * F x := by funext x; ring
    rw [heq]; exact hGF
  rw [← integral_sub hFG_f hFG_c]
  have hpt : ∀ x : SpacetimeN n,
      ‖F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) -
          F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ)‖ ≤
        (ε_obs + ε_rg) * ‖F x‖ := by
    intro x
    by_cases hx : F x = 0
    · simp [hx]
    · have htri : |siteCorr s β_f N_f a_f φ_f n x - siteCorr s β_c N_c a_c φ_c n x| ≤
          ε_obs + ε_rg := by
        have h := abs_sub_le (siteCorr s β_f N_f a_f φ_f n x) (mid x)
          (siteCorr s β_c N_c a_c φ_c n x)
        linarith [hobs x hx, hrg x hx]
      have hfac : F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) -
          F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ) =
          F x * (((siteCorr s β_f N_f a_f φ_f n x -
            siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ)) := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
  calc ‖∫ x : SpacetimeN n, (F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) -
          F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ))‖
      ≤ ∫ x : SpacetimeN n,
          ‖F x * ((siteCorr s β_f N_f a_f φ_f n x : ℝ) : ℂ) -
            F x * ((siteCorr s β_c N_c a_c φ_c n x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN n, (ε_obs + ε_rg) * ‖F x‖ :=
        integral_mono (hFG_f.sub hFG_c).norm (hFint.norm.const_mul (ε_obs + ε_rg)) hpt
    _ = (ε_obs + ε_rg) * ∫ x : SpacetimeN n, ‖F x‖ := integral_const_mul _ _

/-- **`KHSW2b` (`khsw_exp_two_eta_sub_one_and_tail_domination_symanzik`):**
    Elementary `Pass 115B` (`κ_* ≈ 6.8`) Symanzik UV domination of `KHSW1`'s scale-free transfer
    factor:
    1. For `0 ≤ η ≤ 1 / 4`, `Real.exp (2 * η) - 1 ≤ 4 * η`;
    2. Whenever `0 < a ≤ 1`, `0 ≤ η ≤ 1 / 4`, `η ≤ C_sf * symanzikUVWeight q a`,
       `0 ≤ δ_1`, `0 ≤ δ_2 ≤ 1 / 2`, `δ_1 ≤ C_lf1 * a ^ 2`, and `δ_2 ≤ C_lf2 * a ^ 2`:
       `(Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2 ≤
          (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) * symanzikUVWeight q a`. -/
theorem khsw_exp_two_eta_sub_one_and_tail_domination_symanzik
    (q : ℕ) {a η δ_1 δ_2 C_sf C_lf1 C_lf2 : ℝ}
    (ha_pos : 0 < a) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hη_sym : η ≤ C_sf * symanzikUVWeight q a)
    (hδ1_nn : 0 ≤ δ_1) (hδ2_nn : 0 ≤ δ_2) (hδ2_half : δ_2 ≤ 1 / 2)
    (hδ1_a : δ_1 ≤ C_lf1 * a ^ 2) (hδ2_a : δ_2 ≤ C_lf2 * a ^ 2) :
    Real.exp (2 * η) - 1 ≤ 4 * η ∧
    (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) + 2 * δ_1 + δ_2 ≤
      (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) * symanzikUVWeight q a := by
  have hexp_le : Real.exp (2 * η) - 1 ≤ 4 * η := by
    have h1 : 1 - 2 * η ≤ Real.exp (-(2 * η)) := by
      have h := Real.add_one_le_exp (-(2 * η))
      linarith
    have hpos : 0 < 1 - 2 * η := by linarith
    have hinv : Real.exp (2 * η) ≤ 1 / (1 - 2 * η) := by
      rw [le_div_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * η)).le
      have hc : Real.exp (2 * η) * Real.exp (-(2 * η)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hsub : 1 / (1 - 2 * η) - 1 ≤ 4 * η := by
      have hdiff : 1 / (1 - 2 * η) - 1 = (2 * η) / (1 - 2 * η) := by
        field_simp [hpos.ne']; ring
      rw [hdiff, div_le_iff₀ hpos]
      nlinarith
    linarith
  refine ⟨hexp_le, ?_⟩
  have h1δ2 : 1 / 2 ≤ 1 - δ_2 := by linarith
  have h1δ2_pos : 0 < 1 - δ_2 := by linarith
  have hnum_nn : 0 ≤ Real.exp (2 * η) - 1 + δ_2 := by
    have h1 : 1 ≤ Real.exp (2 * η) := Real.one_le_exp (by linarith)
    linarith
  have hdiv_le : (Real.exp (2 * η) - 1 + δ_2) / (1 - δ_2) ≤ 2 * (4 * η + δ_2) := by
    rw [div_le_iff₀ h1δ2_pos]
    nlinarith
  have hlog_ge : (1 : ℝ) ≤ (1 + |Real.log a|) ^ q :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log a)])
  have ha2_le_sym : a ^ 2 ≤ symanzikUVWeight q a := by
    unfold symanzikUVWeight
    have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
    calc a ^ 2 = a ^ 2 * 1 := (mul_one _).symm
      _ ≤ a ^ 2 * (1 + |Real.log a|) ^ q := mul_le_mul_of_nonneg_left hlog_ge ha2_nn
  have hC1_nn : 0 ≤ C_lf1 := by
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    nlinarith
  have hC2_nn : 0 ≤ C_lf2 := by
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    nlinarith
  have hδ1_sym : δ_1 ≤ C_lf1 * symanzikUVWeight q a :=
    hδ1_a.trans (mul_le_mul_of_nonneg_left ha2_le_sym hC1_nn)
  have hδ2_sym : δ_2 ≤ C_lf2 * symanzikUVWeight q a :=
    hδ2_a.trans (mul_le_mul_of_nonneg_left ha2_le_sym hC2_nn)
  linarith

/-! ## Section 3 (`KHSW3`): Direct `StepI3ContinuumInput4D.hstep` Discharge & `∃! S_cont` Weld -/

/-- **`KHSW3a` (`stepI3ContinuumInput_of_markovBlocking_stepBound`):**
    Constructs a complete `UniqueCauchyLimitAndFlow4D.StepI3ContinuumInput4D G L` discharging
    **`hstep`** (`UniqueCauchyLimitAndFlow4D.lean:1978–1986`) verbatim from per-rung concrete
    `KHSW1` scale-free Markov blocking kernels `K_step m`, small-field log-ratio bounds
    `η m ≤ C_sf * symanzikUVWeight q_log (a_lat m)`, large-field tails
    `δ_1 m, δ_2 m ≤ C_lf * a_lat m ^ 2`, and observable-smearing + IR wrapping bounds on
    concrete `linkHaar4D G (cube4 (N_lat m))`, with explicit
    `C_UV n F := c_UV n * ∫ x, ‖F.1 x‖` and `C_IR n F := c_IR n * ∫ x, ‖F.1 x‖`. -/
def stepI3ContinuumInput_of_markovBlocking_stepBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat β_lat : ℕ → ℝ) (hβ_top : Tendsto β_lat atTop atTop)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_sum : Summable a_lat)
    (q_log : ℕ) (Δ₀ : ℝ) (hΔ₀_pos : 0 < Δ₀)
    (hIR_sum : Summable (fun m : ℕ ↦ Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m))))
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ) (hr_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hφ_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hφ_cell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (hφ_perm : ∀ (m : ℕ) (σ : Equiv.Perm (Fin 4))
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (actSite (SignedPerm4.ofPerm σ)
        (by have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
            exact isoCompat (N_lat m) (SignedPerm4.ofPerm σ)) x)
        (actConfIso G (SignedPerm4.ofPerm σ) U) = φ_lat m x U)
    (ρ_lat : ℕ → ℝ) (hρ_top : Tendsto ρ_lat atTop atTop)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        ∀ x ∈ Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ,
          x ∈ Aperanton.OffDiagOSDatum.ballN n (ρ_lat m) →
          |siteCorr L.carrier.wilsonPlaq (β_lat m)
            (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
            C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))))
    (K_step : ∀ m : ℕ,
      (Link4D (cube4 (N_lat (m + 1))) → G) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hK_cont : ∀ m : ℕ, Continuous (fun p :
      (Link4D (cube4 (N_lat (m + 1))) → G) × (Link4D (cube4 (N_lat m)) → G) ↦
        K_step m p.1 p.2))
    (hK_nn : ∀ m U V, 0 ≤ K_step m U V)
    (hK_markov : ∀ m U,
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      ∫ V : Link4D (cube4 (N_lat m)) → G, K_step m U V
        ∂(linkHaar4D G (cube4 (N_lat m))) = 1)
    (Ω_c : ∀ m : ℕ, Set (Link4D (cube4 (N_lat m)) → G))
    (hΩ_meas : ∀ m : ℕ, MeasurableSet (Ω_c m))
    (c_0 η_m δ_1m δ_2m : ℕ → ℝ)
    (hc0_pos : ∀ m, 0 < c_0 m)
    (hη_nn : ∀ m, 0 ≤ η_m m) (hη_le : ∀ m, η_m m ≤ 1 / 4)
    (hδ1_nn : ∀ m, 0 ≤ δ_1m m) (hδ1_lt : ∀ m, δ_1m m < 1)
    (hδ2_nn : ∀ m, 0 ≤ δ_2m m) (hδ2_half : ∀ m, δ_2m m ≤ 1 / 2)
    (hmatch : ∀ m, ∀ V ∈ Ω_c m,
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      have : NeZero (N_lat (m + 1)) := ⟨(hN_pos (m + 1)).ne'⟩
      Real.exp (-(η_m m)) * (c_0 m * wilsonBoltzmann4D L.carrier.wilsonPlaq (β_lat m) V) ≤
        markovBlockedEffBoltzmann4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (K_step m) V ∧
      markovBlockedEffBoltzmann4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (K_step m) V ≤
        Real.exp (η_m m) * (c_0 m * wilsonBoltzmann4D L.carrier.wilsonPlaq (β_lat m) V))
    (hlf_eff : ∀ m,
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      have : NeZero (N_lat (m + 1)) := ⟨(hN_pos (m + 1)).ne'⟩
      (∫ V in (Ω_c m)ᶜ,
        markovBlockedEffBoltzmann4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (K_step m) V
          ∂(linkHaar4D G (cube4 (N_lat m)))) /
        wilsonPartition4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (cube4 (N_lat (m + 1))) ≤
          δ_1m m)
    (hlf_c : ∀ m,
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      (∫ V in (Ω_c m)ᶜ, wilsonBoltzmann4D L.carrier.wilsonPlaq (β_lat m) V
          ∂(linkHaar4D G (cube4 (N_lat m)))) /
        wilsonPartition4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) ≤ δ_2m m)
    (C_sf C_lf1 C_lf2 : ℝ)
    (hη_sym : ∀ m, η_m m ≤ C_sf * symanzikUVWeight q_log (a_lat m))
    (hδ1_a : ∀ m, δ_1m m ≤ C_lf1 * (a_lat m) ^ 2)
    (hδ2_a : ∀ m, δ_2m m ≤ C_lf2 * (a_lat m) ^ 2)
    (B_obs c_obs_uv c_ir : ℕ → ℝ)
    (hB_nn : ∀ n, 0 ≤ B_obs n) (hc_uv_nn : ∀ n, 0 ≤ c_obs_uv n) (hc_ir_nn : ∀ n, 0 ≤ c_ir n)
    (hO_bd : ∀ (m n : ℕ) (x : SpacetimeN n) (V : Link4D (cube4 (N_lat m)) → G),
      |∏ i : Fin n,
        φ_lat m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n x i)) V| ≤ B_obs n)
    (hobs_smear : ∀ (m n : ℕ) (F : OffDiagSchwartzSubmodule n) (x : SpacetimeN n),
      F.1 x ≠ 0 →
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      have : NeZero (N_lat (m + 1)) := ⟨(hN_pos (m + 1)).ne'⟩
      |siteCorr L.carrier.wilsonPlaq (β_lat (m + 1)) (cube4 (N_lat (m + 1))) (a_lat (m + 1))
          (φ_lat (m + 1)) n x -
        ymExpect4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (cube4 (N_lat (m + 1)))
          (markovPullbackObs4D G (K_step m)
            (fun V ↦ ∏ i : Fin n,
              φ_lat m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n x i)) V))| ≤
        c_obs_uv n * symanzikUVWeight q_log (a_lat m) +
          c_ir n * Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m)))
    (hrot345_decay : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n
            (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n
            F.1)
        atTop (𝓝 0))
    (T_quad : SeparatedTestQuadruple4D) (δ₄ : ℝ) (hδ₄_pos : 0 < δ₄)
    (hUrsell4_lb : ∀ᶠ m in atTop,
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      δ₄ ≤ ‖ursellCumulant4
        (fun n ↦ (latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n).toLinearMap.comp (OffDiagSchwartzSubmodule n).subtype) T_quad‖) :
    StepI3ContinuumInput4D G L where
  N_lat := N_lat
  hN_pos := hN_pos
  hN_even := hN_even
  a_lat := a_lat
  β_lat := β_lat
  hβ_top := hβ_top
  ha_pos := ha_pos
  ha_sum := ha_sum
  q_log := q_log
  Δ₀ := Δ₀
  hΔ₀_pos := hΔ₀_pos
  hIR_sum := hIR_sum
  φ_lat := φ_lat
  r_loc := r_loc
  hr_zero := hr_zero
  hφ_local := hφ_local
  hφ_cont := hφ_cont
  hφ_cov := hφ_cov
  hφ_cell := hφ_cell
  hφ_perm := hφ_perm
  ρ_lat := ρ_lat
  hρ_top := hρ_top
  C₀ := C₀
  hC₀ := hC₀
  hoffB := hoffB
  C_UV := fun n F ↦
    (c_obs_uv n + B_obs n * max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2)) *
      ∫ x : SpacetimeN n, ‖F.1 x‖
  C_IR := fun n F ↦ c_ir n * ∫ x : SpacetimeN n, ‖F.1 x‖
  hC_UV_nn := fun n F ↦
    mul_nonneg (add_nonneg (hc_uv_nn n) (mul_nonneg (hB_nn n) (le_max_left 0 _)))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  hC_IR_nn := fun n F ↦ mul_nonneg (hc_ir_nn n) (integral_nonneg fun _ ↦ norm_nonneg _)
  hstep := fun m n F ↦ by
    have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    have : NeZero (N_lat (m + 1)) := ⟨(hN_pos (m + 1)).ne'⟩
    let mid : SpacetimeN n → ℝ := fun x ↦
      ymExpect4D G L.carrier.wilsonPlaq (β_lat (m + 1)) (cube4 (N_lat (m + 1)))
        (markovPullbackObs4D G (K_step m)
          (fun V ↦ ∏ i : Fin n,
            φ_lat m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n x i)) V))
    have hdom := (khsw_exp_two_eta_sub_one_and_tail_domination_symanzik q_log
      (ha_pos m) (hη_nn m) (hη_le m) (hη_sym m) (hδ1_nn m) (hδ2_nn m) (hδ2_half m)
      (hδ1_a m) (hδ2_a m)).2
    have hsym_nn : 0 ≤ symanzikUVWeight q_log (a_lat m) := by
      unfold symanzikUVWeight
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [abs_nonneg (Real.log (a_lat m))]) _)
    have hrg : ∀ x : SpacetimeN n, F.1 x ≠ 0 →
        |mid x - siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (φ_lat m) n x| ≤
        B_obs n * max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) * symanzikUVWeight q_log (a_lat m) := by
      intro x _
      let O_x : (Link4D (cube4 (N_lat m)) → G) → ℝ := fun V ↦
        ∏ i : Fin n, φ_lat m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n x i)) V
      have hOx_cont : Continuous O_x :=
        continuous_finsetProd Finset.univ fun i _ ↦
          hφ_cont m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n x i))
      have htr := (ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer G
        L.carrier.continuous_wilsonPlaq (β_lat (m + 1)) (β_lat m) (K_step m)
        (hK_cont m) (hK_nn m) (hK_markov m) O_x hOx_cont (hB_nn n) (hO_bd m n x)
        (Ω_c m) (hΩ_meas m) (hc0_pos m) (hη_nn m) (hδ1_nn m) (hδ1_lt m) (hδ2_nn m)
        (lt_of_le_of_lt (hδ2_half m) (by norm_num)) (hmatch m) (hlf_eff m) (hlf_c m)).2
      have hsite : siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (φ_lat m) n x = ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) O_x := by
        unfold siteCorr siteCorrSites; rfl
      rw [hsite]
      calc |mid x - ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) O_x|
          ≤ B_obs n * ((Real.exp (2 * η_m m) - 1 + δ_2m m) / (1 - δ_2m m) +
              2 * δ_1m m + δ_2m m) := htr
        _ ≤ B_obs n * ((8 * C_sf + 2 * C_lf1 + 3 * C_lf2) * symanzikUVWeight q_log (a_lat m)) :=
            mul_le_mul_of_nonneg_left hdom (hB_nn n)
        _ ≤ B_obs n * (max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) *
              symanzikUVWeight q_log (a_lat m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_right 0 _) hsym_nn) (hB_nn n)
        _ = B_obs n * max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) *
              symanzikUVWeight q_log (a_lat m) := by ring
    have hsplit := norm_latticeSchwinger_step_sub_le_of_siteCorr_split G
      L.carrier.wilsonPlaq (β_lat (m + 1)) (β_lat m) (cube4 (N_lat (m + 1))) (cube4 (N_lat m))
      (a_lat (m + 1)) (a_lat m) (φ_lat (m + 1)) (φ_lat m) n F.1 mid
      (fun x hx ↦ hobs_smear m n F x hx) hrg
    have hring :
        (c_obs_uv n * symanzikUVWeight q_log (a_lat m) +
          c_ir n * Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m)) +
          B_obs n * max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2) *
            symanzikUVWeight q_log (a_lat m)) * ∫ x : SpacetimeN n, ‖F.1 x‖ =
        (c_obs_uv n + B_obs n * max 0 (8 * C_sf + 2 * C_lf1 + 3 * C_lf2)) *
          (∫ x : SpacetimeN n, ‖F.1 x‖) * symanzikUVWeight q_log (a_lat m) +
        c_ir n * (∫ x : SpacetimeN n, ‖F.1 x‖) *
          Real.exp (-Δ₀ * ((N_lat m : ℝ) * a_lat m)) := by ring
    exact hsplit.trans hring.le
  hrot345_decay := hrot345_decay
  T_quad := T_quad
  δ₄ := δ₄
  hδ₄_pos := hδ₄_pos
  hUrsell4_lb := hUrsell4_lb

/-- **`KHSW3b` (`khsw_unique_o4_gapped_limit_of_markovBlocking_hstep`):**
    Direct weld of `stepI3ContinuumInput_of_markovBlocking_stepBound` into
    `UniqueCauchyLimitAndFlow4D.stepI3ContinuumInput_gives_unique_o4_gapped_limit`, yielding
    the UNIQUE full-sequence continuum Schwinger limit `∃! S_cont` with full `OffDiagLimitLaws`,
    continuous `O(4)` and `SO(4)` invariance, and `ursellCumulant4 S_cont ≠ 0`. -/
theorem khsw_unique_o4_gapped_limit_of_markovBlocking_hstep
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (I : StepI3ContinuumInput4D G L) :
    ∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ n F, Tendsto (fun m : ℕ ↦
        have : NeZero (I.N_lat m) := ⟨(I.hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) (cube4 (I.N_lat m))
          (I.a_lat m) (I.φ_lat m) n F.1) atTop (𝓝 (S_cont n F))) ∧
      Aperanton.OffDiagOSDatum.OffDiagLimitLaws I.C₀ S_cont ∧
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S_cont n (offDiagO4N n Q F) = S_cont n F) ∧
      (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S_cont n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S_cont n F) ∧
      ursellCumulant4 S_cont I.T_quad ≠ 0 :=
  stepI3ContinuumInput_gives_unique_o4_gapped_limit I

/-! ## Section 4 (`KHSW4`): `O(1 / |ln a_m|)` Failure Foil & `SU(2)/SU(3)/U(1)` Weld -/

private lemma nat_lt_three_pow (m : ℕ) : m < 3 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
    omega

/-- **`KHSW4a` (`khsw_nonSummable_log_remainder_refuses_symanzik_hstep_foil`):**
    Proves that for EVERY `q : ℕ` and EVERY constant `C > 0`, along the `L = 3` lattice spacing
    schedule `a_m = (1 / 3 : ℝ) ^ m`, an uncancelled `O(1 / (1 + |ln a_m|))` bare-reprojection
    mismatch eventually strictly exceeds `C * symanzikUVWeight q a_m`, proving why
    `O(a_m^2 |ln a_m|^q)` Symanzik / `Pass 115B` improvement is non-negotiable for
    `StepI3ContinuumInput4D.hstep`. -/
theorem khsw_nonSummable_log_remainder_refuses_symanzik_hstep_foil
    (q : ℕ) {C : ℝ} (hC_pos : 0 < C) :
    ∃ m : ℕ,
      C * symanzikUVWeight q ((1 / 3 : ℝ) ^ m) <
        1 / (1 + |Real.log ((1 / 3 : ℝ) ^ m)|) := by
  set K_q : ℝ := (max (1 : ℝ) ((q + 1 : ℕ) : ℝ)) ^ (q + 1) * Real.exp 1
  have hKq_pos : 0 < K_q := by
    dsimp only [K_q]
    exact mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _) (Real.exp_pos 1)
  let m : ℕ := Nat.ceil (C * K_q) + 1
  refine ⟨m, ?_⟩
  set x : ℝ := (1 / 3 : ℝ) ^ m
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsym := symanzik_a_sq_log_pow_le (q + 1) hx0 hx1
  have hden_pos : 0 < 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
  have hsym_split : symanzikUVWeight (q + 1) x =
      symanzikUVWeight q x * (1 + |Real.log x|) := by
    unfold symanzikUVWeight
    rw [pow_succ]
    ring
  rw [hsym_split] at hsym
  have hsym_div : symanzikUVWeight q x ≤ K_q * x / (1 + |Real.log x|) :=
    (le_div_iff₀ hden_pos).mpr hsym
  have hm_lt : C * K_q < (3 : ℝ) ^ m := by
    have h1 : C * K_q ≤ (Nat.ceil (C * K_q) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C * K_q) : ℝ) < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    have h3 : (m : ℝ) < (3 : ℝ) ^ m := by exact_mod_cast nat_lt_three_pow m
    linarith
  have hprod_lt : C * K_q * x < 1 := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hx_eq : x = ((3 : ℝ) ^ m)⁻¹ := by
      dsimp only [x]; rw [one_div, inv_pow]
    rw [hx_eq, ← div_eq_mul_inv, div_lt_one h3pos]
    exact hm_lt
  calc C * symanzikUVWeight q x
      ≤ C * (K_q * x / (1 + |Real.log x|)) := mul_le_mul_of_nonneg_left hsym_div hC_pos.le
    _ = (C * K_q * x) / (1 + |Real.log x|) := by ring
    _ < 1 / (1 + |Real.log x|) := div_lt_div_of_pos_right hprod_lt hden_pos

/-- **`KHSW4b` (`khsw_su2_su3_u1_hstep_discharge_and_foil_weld_4D`):**
    Simultaneous concrete 4D instantiation of `KHSW1`–`KHSW4a` across `SUNGroup 2`,
    `#P1 4D SU(3)` (`SUNGroup 3`, `su3IsCompactConnectedSimpleLieGroup`), and `4D U(1)` (`Circle`),
    pairing concrete scale-free `linkHaar4D` Markov pullback transfer on `Circle`, direct
    `StepI3ContinuumInput4D` unique continuum-limit welds on `SUNGroup 2` & `SUNGroup 3`, and
    the sharp `O(1 / (1 + |ln a_m|))` bare-reprojection refusal foil. -/
theorem khsw_su2_su3_u1_hstep_discharge_and_foil_weld_4D
    (I2 : StepI3ContinuumInput4D (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by norm_num)))
    (I3 : StepI3ContinuumInput4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup)
    {N_f N_c : Fin 4 → ℕ} [∀ μ, NeZero (N_f μ)] [∀ μ, NeZero (N_c μ)]
    (β_f β_c : ℝ)
    (K1 : (Link4D N_f → Circle) → (Link4D N_c → Circle) → ℝ)
    (hK1_cont : Continuous (fun p : (Link4D N_f → Circle) × (Link4D N_c → Circle) ↦ K1 p.1 p.2))
    (hK1_nn : ∀ U V, 0 ≤ K1 U V)
    (hK1_markov : ∀ U : Link4D N_f → Circle,
      ∫ V : Link4D N_c → Circle, K1 U V ∂(linkHaar4D Circle N_c) = 1)
    (O1 : (Link4D N_c → Circle) → ℝ) (hO1_cont : Continuous O1)
    {B1 : ℝ} (hB1_nn : 0 ≤ B1) (hO1_bd : ∀ V, |O1 V| ≤ B1)
    (Ω1 : Set (Link4D N_c → Circle)) (hΩ1_meas : MeasurableSet Ω1)
    {c0 η δ1 δ2 : ℝ} (hc0 : 0 < c0) (hη : 0 ≤ η)
    (hδ1_nn : 0 ≤ δ1) (hδ1_lt : δ1 < 1) (hδ2_nn : 0 ≤ δ2) (hδ2_lt : δ2 < 1)
    (hmatch1 : ∀ V ∈ Ω1,
      Real.exp (-η) * (c0 * wilsonBoltzmann4D (fun u : Circle ↦ (u : ℂ).re) β_c V) ≤
        markovBlockedEffBoltzmann4D Circle (fun u : Circle ↦ (u : ℂ).re) β_f K1 V ∧
      markovBlockedEffBoltzmann4D Circle (fun u : Circle ↦ (u : ℂ).re) β_f K1 V ≤
        Real.exp η * (c0 * wilsonBoltzmann4D (fun u : Circle ↦ (u : ℂ).re) β_c V))
    (hlf1_eff : (∫ V in Ω1ᶜ,
        markovBlockedEffBoltzmann4D Circle (fun u : Circle ↦ (u : ℂ).re) β_f K1 V
          ∂(linkHaar4D Circle N_c)) /
        wilsonPartition4D Circle (fun u : Circle ↦ (u : ℂ).re) β_f N_f ≤ δ1)
    (hlf1_c : (∫ V in Ω1ᶜ, wilsonBoltzmann4D (fun u : Circle ↦ (u : ℂ).re) β_c V
          ∂(linkHaar4D Circle N_c)) /
        wilsonPartition4D Circle (fun u : Circle ↦ (u : ℂ).re) β_c N_c ≤ δ2)
    (q : ℕ) {C_foil : ℝ} (hC_foil : 0 < C_foil) :
    (∃! S2 : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ n F, Tendsto (fun m : ℕ ↦
        have : NeZero (I2.N_lat m) := ⟨(I2.hN_pos m).ne'⟩
        latticeSchwinger (sunIsCompactConnectedSimpleLieGroup 2 (by norm_num)).carrier.wilsonPlaq
          (I2.β_lat m) (cube4 (I2.N_lat m)) (I2.a_lat m) (I2.φ_lat m) n F.1)
        atTop (𝓝 (S2 n F))) ∧
      Aperanton.OffDiagOSDatum.OffDiagLimitLaws I2.C₀ S2 ∧
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S2 n (offDiagO4N n Q F) = S2 n F) ∧
      (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S2 n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S2 n F) ∧
      ursellCumulant4 S2 I2.T_quad ≠ 0) ∧
    (∃! S3 : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ n F, Tendsto (fun m : ℕ ↦
        have : NeZero (I3.N_lat m) := ⟨(I3.hN_pos m).ne'⟩
        latticeSchwinger su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (I3.β_lat m) (cube4 (I3.N_lat m)) (I3.a_lat m) (I3.φ_lat m) n F.1)
        atTop (𝓝 (S3 n F))) ∧
      Aperanton.OffDiagOSDatum.OffDiagLimitLaws I3.C₀ S3 ∧
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S3 n (offDiagO4N n Q F) = S3 n F) ∧
      (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S3 n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S3 n F) ∧
      ursellCumulant4 S3 I3.T_quad ≠ 0) ∧
    |ymExpect4D Circle (fun u : Circle ↦ (u : ℂ).re) β_f N_f (markovPullbackObs4D Circle K1 O1) -
      ymExpect4D Circle (fun u : Circle ↦ (u : ℂ).re) β_c N_c O1| ≤
      B1 * ((Real.exp (2 * η) - 1 + δ2) / (1 - δ2) + 2 * δ1 + δ2) ∧
    (∃ m : ℕ, C_foil * symanzikUVWeight q ((1 / 3 : ℝ) ^ m) <
      1 / (1 + |Real.log ((1 / 3 : ℝ) ^ m)|)) := by
  have hre_cont : Continuous (fun u : Circle ↦ (u : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  exact ⟨khsw_unique_o4_gapped_limit_of_markovBlocking_hstep I2,
    khsw_unique_o4_gapped_limit_of_markovBlocking_hstep I3,
    (ymExpect4D_markovPullback_eq_eff_and_scaleFree_logRatio_transfer Circle hre_cont
      β_f β_c K1 hK1_cont hK1_nn hK1_markov O1 hO1_cont hB1_nn hO1_bd Ω1 hΩ1_meas hc0 hη
      hδ1_nn hδ1_lt hδ2_nn hδ2_lt hmatch1 hlf1_eff hlf1_c).2,
    khsw_nonSummable_log_remainder_refuses_symanzik_hstep_foil q hC_foil⟩

end

end Aperanton.KLineSchwingerPullbackAndHStepDischarge4D
