/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
import Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

/-!
# Nested Clean-Shell-Group Multiplicative Rough-Event Contraction, Calculus-Free Dyadic Rung Sum,
# and Exact Quartic Ball-Conditional Reduction of the UV-Window Exponential Moment

## What this file proves

* NSGR1 (`CondExpectTower`, `cleanShellGroup_centered_reduction`,
  `multiplicativeRoughStep_split_bound`).
  Formalizes nested conditional-expectation towers and proves:
  (1) the step-1 clean/rough centering reduction `|(E_M Φ - E Φ) - (E_M Ψ - E Ψ)| <= 2 * eps_1`
      with `Ψ = (Φ - c) * (1 - χ_1)` supported strictly on the rough event `1 - χ_1`;
  (2) the multiplicative nonnegative rough-pickup step: whenever `e^(-δ) μ_g <= E_m[g | χ] <=
      e^δ μ_g` and `1 / 2 <= E[χ]`, we have `μ_g <= 2 * e^δ * E[g]`, the clean variation is at
      most `4 * e^δ * (e^δ - 1) * E[g]` (proportional to `E[g]`, free of `sup g`), and the rough
      remainder splits into the two-group joint rough product `g * (1 - χ)` and `μ_g * (1 - χ)`.
* NSGR2 (`nestedRoughGroups_joint_contraction`,
  `disjointRegionGroups_iterTowerExpect4D_jointBad_pow_le`).
  Iterates `multiplicativeRoughStep_split_bound` across `K` nested shell groups so every
  unfaded survivor requires all `K` groups to be simultaneously rough, and welds Root 869
  (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`) across `K` pairwise-disjoint block
  regions of size `<= V_grp` to prove the product weight `((V_grp : Real) * C_bad *
  exp(-c_bad * β_0)) ^ K`.
* NSGR3 (`exists_dyadicCutoff_pow_le`, `dyadicRungFadingTerm`, `dyadicRungSum_le_quartic`,
  `polylogShellCount_achieves_quartic_fading`).
  Proves via Bernoulli's inequality and `θ ^ (2 ^ (d + 1)) = (θ ^ (2 ^ d)) ^ 2` that for every
  `0 <= θ < 1` there exists `m_0 : Nat` with `θ ^ (2 ^ m_0) <= 1 / 256`, and for all `C_p >= 0`,
  `ρ > 0`, and `J : Nat`,
  `sum_{j < J} (1 / 16)^j * min(1, C_p * (ρ / 2^j + 1)^3 * θ^floor(ρ / 2^j)) <= K_bound / ρ^4`
  uniformly in `J` and `ρ`, together with the polylogarithmic shell-count bound
  `θ ^ N_sh <= 1 / x^4` whenever `4 * log x <= (1 - θ) * N_sh`.
* NSGR4 (`annulusCondCentred_le_of_radiusR_cleanEvent`,
  `annulusCondCentred_le_quartic_on_subEvent`,
  `ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent`).
  Transfers radius-`R` `ballCondExpect` centering across all `R` radii `R + j` (`j < R`) via
  `ballCondExpect_tower`, and reduces the UV-window exponential moment `ymExpect4D` of
  `annulusCondCentred` on `G_span` to quartic `ballCondExpect` centering on a sub-event
  `G_sub <= G_span` (reaching `<= exp 1 <= 12` immediately when `G_sub = G_span`).

## Domain of the theorems

NSGR1 and the tower recursion of NSGR2 hold on arbitrary `CondExpectTower` instances. The
disjoint-region weight bound of NSGR2 holds on `iterTowerExpect4D` over even-side 4D coarse boxes
`Nc` at `1 <= β_0` and `512 * δ_f <= δ_w`. NSGR3 holds for all `0 <= θ < 1`, `0 <= C_p`,
`0 < ρ`, and `J : Nat`. NSGR4 holds on `ymExpect4D G s β (cube4 M)` for every compact group `G`,
continuous `s : G -> Real`, and `1 <= R`.
GRADE AT ENTRY (2026-12-08, the desk; root 891).

WHAT IT PROVES. NSGR1 and the recursion of NSGR2 are theorems on an abstract tower of
conditional expectations (the structure CondExpectTower: linear, monotone maps E m with
E M (E m f) = E M f for m <= M and a global mean); the weight bound of NSGR2 binds
iterTowerExpect4D of one block step; NSGR3 is arithmetic; NSGR4 binds ymExpect4D,
ballCondExpect and annulusCondCentred themselves.
(1) NSGR1 (CondExpectTower, cleanShellGroup_centered_reduction,
    multiplicativeRoughStep_split_bound). For |Phi| <= B, |c| <= B, 0 <= chi1 <= 1 and
    |E_1[(Phi - c) chi1]| <= eps1 at every point: the residual Psi = (Phi - c)(1 - chi1) has
    |(E_M Phi - mean Phi) - (E_M Psi - mean Psi)| <= 2 eps1 for M >= 1. For g >= 0,
    0 <= chi <= 1, mean chi >= 1/2 and the two-sided comparison
    exp(-delta) mu_g E_m[chi] <= E_m[g chi] <= exp(delta) mu_g E_m[chi] at every point:
    mu_g <= 2 exp(delta) mean g, and E_M g - mean g differs from the centred value of
    g (1 - chi) minus mu_g times the centred value of 1 - chi by at most
    4 exp(delta) (exp(delta) - 1) mean g.
(2) NSGR2 (nestedRoughGroups_joint_contraction,
    disjointRegionGroups_iterTowerExpect4D_jointBad_pow_le). The step iterated over K
    nested groups with g (k + 1) = g k (1 - chi k):
    |E_M (g 0) - mean (g 0)| <= sum over k < K of
    (4 exp(delta k)(exp(delta k) - 1) + 2 exp(delta k) r_tail k) mean (g k)
    + |E_M (g K) - mean (g K)|, where r_tail k bounds the centred value of 1 - chi k at the
    point. And, for one block step at beta0 >= 1 on a coarse box of even sides: the weight
    that EVERY one of K pairwise disjoint regions of at most V_grp blocks holds a bad cell
    (root 852's cellBadStepEvent) is at most (V_grp C_bad exp(-c_bad beta0))^K, with no
    factor of the volume (from root 869).
(3) NSGR3 (exists_dyadicCutoff_pow_le, dyadicRungFadingTerm, dyadicRungSum_le_quartic,
    polylogShellCount_achieves_quartic_fading). For 0 <= theta < 1 there is m0 with
    theta^(2^m0) <= 1/256; the sum over j < J of
    (1/16)^j min(1, C_p (rho/2^j + 1)^3 theta^floor(rho/2^j)) is at most K_bound / rho^4,
    uniformly in J and rho; theta^N <= 1/x^4 when 4 log x <= (1 - theta) N.
(4) NSGR4 (annulusCondCentred_le_of_radiusR_cleanEvent,
    annulusCondCentred_le_quartic_on_subEvent,
    ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent). If
    |ballCondExpect R - fieldMean| <= eps_R on a measurable event G_clean, then at EVERY
    configuration W: |annulusCondCentred R W| <= eps_R + (2 B_psi / R) times the sum over
    j < R of ballCondExpect (R + j) (the indicator of the complement of G_clean) W. If the
    quartic bound C_ball / (R + j)^4 holds for every j < R on G_sub, then
    |annulusCondCentred R| <= C_ball / R^4 on G_sub. If |annulusCondCentred R| <=
    C_ball / R^4 on G_span inter G_sub with C_ball <= c_R C_ann0, then the exponential
    moment of (c_R C_ann0)^-1 R^4 |annulusCondCentred R| on G_span is at most
    exp 1 + (the weight of G_span minus G_sub) exp((c_R C_ann0)^-1 R^4 2 B_psi).

HOW IT MEETS THE OTHER ROOTS. NSGR4's first statement and root 887's AWM3 are the same
step (the tower law reads the larger ball's mean through the inner ball's; the part off the
event is charged to its conditional weight over the larger ball), here with the indicator
of an event and there with a continuous weight. NSGR3's sum and root 885's are two forms of
one fact. NSGR1 and NSGR2's recursion are the recursion of the proof line's 15.6 (c) on an
abstract tower; root 884's ratio is the kind of statement their two-sided comparison asks.
THE STRENGTH OF NSGR4'S LAST STATEMENT: its second term is the weight of G_span minus G_sub
times exp(2 a B_psi) with a = (c_R C_ann0)^-1 R^4. By the bed of the proof line's 16.3 (an
exterior with a uniform field strength lies in the spanning-cut-set event and shifts the
centred mean by an amount that does not depend on R), a sub-event on which the centred mean
is at most C / R^4 leaves out a part of G_span whose weight does not fall with R, so this
statement gives a bound that is uniform in R only for radii with R^4 bounded; the proof
line since 16.2 goes through the exponential moment itself (roots 887 and 890).

THE DOMAIN OF ITS THEOREMS. NSGR1 and the recursion: every CondExpectTower. The weight
bound of NSGR2: compact connected simple Lie groups, one block step, coarse boxes of even
sides, beta0 >= 1, 512 delta_f <= delta_w, a_ker > 0. NSGR3: 0 <= theta < 1, C_p >= 0,
rho > 0, every J. NSGR4: every compact group, continuous s, every beta, boxes cube4 M,
R >= 1.

THE CONTROL WORKS: the forged file claims that the two-rung sum at C_p = 1, theta = 0,
rho = 1 is at least 10; the module's bound gives less than 10 for it and the claim is
rejected, LEAN_RC=1.

Every one of the twelve names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D

noncomputable section

/-!
## Section 1 (`NSGR1`): Conditional-Expectation Towers, Clean/Rough Centering, and Multiplicative
   Nonnegative Rough-Pickup Steps
-/

/-- Abstract conditional-expectation tower `E m` (`m : ℕ`) compatible with a global expectation
    `globalE` (`E M (E m f) = E M f` for `m ≤ M` and `globalE (E m f) = globalE f`). -/
structure CondExpectTower (Ω : Type*) where
  E : ℕ → (Ω → ℝ) → (Ω → ℝ)
  globalE : (Ω → ℝ) → ℝ
  E_const : ∀ (m : ℕ) (c : ℝ) (ω : Ω), E m (fun _ ↦ c) ω = c
  globalE_const : ∀ c : ℝ, globalE (fun _ ↦ c) = c
  E_add : ∀ (m : ℕ) (f g : Ω → ℝ) (ω : Ω),
    E m (fun x ↦ f x + g x) ω = E m f ω + E m g ω
  globalE_add : ∀ f g : Ω → ℝ,
    globalE (fun x ↦ f x + g x) = globalE f + globalE g
  E_smul : ∀ (m : ℕ) (c : ℝ) (f : Ω → ℝ) (ω : Ω),
    E m (fun x ↦ c * f x) ω = c * E m f ω
  globalE_smul : ∀ (c : ℝ) (f : Ω → ℝ),
    globalE (fun x ↦ c * f x) = c * globalE f
  E_mono : ∀ (m : ℕ) {f g : Ω → ℝ}, (∀ x, f x ≤ g x) → ∀ ω, E m f ω ≤ E m g ω
  globalE_mono : ∀ {f g : Ω → ℝ}, (∀ x, f x ≤ g x) → globalE f ≤ globalE g
  E_tower : ∀ {m M : ℕ}, m ≤ M → ∀ (f : Ω → ℝ) (ω : Ω), E M (E m f) ω = E M f ω
  globalE_tower : ∀ (m : ℕ) (f : Ω → ℝ), globalE (E m f) = globalE f

private lemma condTower_E_sub {Ω : Type*} (T : CondExpectTower Ω)
    (m : ℕ) (f g : Ω → ℝ) (ω : Ω) :
    T.E m (fun x ↦ f x - g x) ω = T.E m f ω - T.E m g ω := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x; ring
  rw [heq, T.E_add, T.E_smul]
  ring

private lemma condTower_globalE_sub {Ω : Type*} (T : CondExpectTower Ω)
    (f g : Ω → ℝ) :
    T.globalE (fun x ↦ f x - g x) = T.globalE f - T.globalE g := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x; ring
  rw [heq, T.globalE_add, T.globalE_smul]
  ring

private lemma condTower_abs_E_le {Ω : Type*} (T : CondExpectTower Ω)
    (m : ℕ) {f : Ω → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (ω : Ω) :
    |T.E m f ω| ≤ C := by
  have h1 := T.E_mono m (f := fun _ ↦ -C) (g := f) (fun x ↦ (abs_le.mp (hf x)).1) ω
  rw [T.E_const] at h1
  have h2 := T.E_mono m (f := f) (g := fun _ ↦ C) (fun x ↦ (abs_le.mp (hf x)).2) ω
  rw [T.E_const] at h2
  exact abs_le.mpr ⟨h1, h2⟩

private lemma condTower_abs_globalE_le {Ω : Type*} (T : CondExpectTower Ω)
    {f : Ω → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |T.globalE f| ≤ C := by
  have h1 := T.globalE_mono (f := fun _ ↦ -C) (g := f) (fun x ↦ (abs_le.mp (hf x)).1)
  rw [T.globalE_const] at h1
  have h2 := T.globalE_mono (f := f) (g := fun _ ↦ C) (fun x ↦ (abs_le.mp (hf x)).2)
  rw [T.globalE_const] at h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- **`NSGR1` (`cleanShellGroup_centered_reduction`).**
    Exact step-1 clean/rough centering identity: whenever `|Φ| ≤ B`, `|c| ≤ B`,
    `0 ≤ χ₁ ≤ 1`, and `|E_1[(Φ - c) * χ₁]| ≤ ε₁` everywhere (covering both clean
    exteriors and rough exteriors where `χ₁ = 0`), the rough residual
    `Ψ = (Φ - c) * (1 - χ₁)` satisfies `|Ψ| ≤ 2 B (1 - χ₁)` and
    `|(E_M Φ - globalE Φ) - (E_M Ψ - globalE Ψ)| ≤ 2 * ε₁` for every `M ≥ 1`. -/
theorem cleanShellGroup_centered_reduction {Ω : Type*} (T : CondExpectTower Ω)
    {Φ χ₁ : Ω → ℝ} {B c ε₁ : ℝ}
    (hΦ : ∀ ω, |Φ ω| ≤ B) (hc : |c| ≤ B)
    (hχ : ∀ ω, 0 ≤ χ₁ ω ∧ χ₁ ω ≤ 1)
    (hclean : ∀ ω₀, |T.E 1 (fun ω ↦ (Φ ω - c) * χ₁ ω) ω₀| ≤ ε₁) :
    let Ψ : Ω → ℝ := fun ω ↦ (Φ ω - c) * (1 - χ₁ ω)
    (∀ ω, |Ψ ω| ≤ 2 * B * (1 - χ₁ ω)) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ ω₀ : Ω,
      |((T.E M Φ ω₀ - T.globalE Φ) - (T.E M Ψ ω₀ - T.globalE Ψ))| ≤ 2 * ε₁) := by
  intro Ψ
  refine ⟨fun ω ↦ ?_, fun {M} hM ω₀ ↦ ?_⟩
  · dsimp only [Ψ]
    have h1 : 0 ≤ 1 - χ₁ ω := by linarith [(hχ ω).2]
    rw [abs_mul, abs_of_nonneg h1]
    have h2 : |Φ ω - c| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hΦ ω, hc])
    exact mul_le_mul_of_nonneg_right h2 h1
  · let g_c : Ω → ℝ := fun ω ↦ (Φ ω - c) * χ₁ ω
    have hdecomp : Φ = fun ω ↦ (c + g_c ω) + Ψ ω := by
      funext ω; dsimp only [g_c, Ψ]; ring
    have hEM : T.E M Φ ω₀ = c + T.E M g_c ω₀ + T.E M Ψ ω₀ := by
      conv_lhs => rw [hdecomp]
      rw [T.E_add, T.E_add, T.E_const]
    have hgE : T.globalE Φ = c + T.globalE g_c + T.globalE Ψ := by
      conv_lhs => rw [hdecomp]
      rw [T.globalE_add, T.globalE_add, T.globalE_const]
    have hdiff : (T.E M Φ ω₀ - T.globalE Φ) - (T.E M Ψ ω₀ - T.globalE Ψ) =
        T.E M g_c ω₀ - T.globalE g_c := by
      rw [hEM, hgE]; ring
    rw [hdiff, ← T.E_tower hM g_c ω₀, ← T.globalE_tower 1 g_c]
    have b1 : |T.E M (T.E 1 g_c) ω₀| ≤ ε₁ := condTower_abs_E_le T M hclean ω₀
    have b2 : |T.globalE (T.E 1 g_c)| ≤ ε₁ := condTower_abs_globalE_le T hclean
    exact (abs_sub _ _).trans (by linarith)

/-- **`NSGR1` (`multiplicativeRoughStep_split_bound`).**
    Multiplicative nonnegative rough-pickup step at level `m`: when `0 ≤ g`, `0 ≤ χ ≤ 1`,
    `1 / 2 ≤ globalE χ`, and `e^{-δ} μ_g E_m[χ] ≤ E_m[g * χ] ≤ e^δ μ_g E_m[χ]`,
    we obtain `μ_g ≤ 2 * e^δ * globalE g` and bound `|E_M g - globalE g|` (`m ≤ M`) by
    `4 * e^δ * (e^δ - 1) * globalE g` plus the centered joint rough product `g * (1 - χ)` and
    `μ_g`-weighted centered `(1 - χ)`. -/
theorem multiplicativeRoughStep_split_bound {Ω : Type*} (T : CondExpectTower Ω)
    (m : ℕ) {g χ : Ω → ℝ} {μ_g δ : ℝ}
    (hμ : 0 ≤ μ_g) (hδ : 0 ≤ δ)
    (hg : ∀ ω, 0 ≤ g ω) (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1)
    (hχ_half : (1 / 2 : ℝ) ≤ T.globalE χ)
    (hlo : ∀ ω₀,
      Real.exp (-δ) * μ_g * T.E m χ ω₀ ≤ T.E m (fun ω ↦ g ω * χ ω) ω₀)
    (hhi : ∀ ω₀,
      T.E m (fun ω ↦ g ω * χ ω) ω₀ ≤ Real.exp δ * μ_g * T.E m χ ω₀) :
    μ_g ≤ 2 * Real.exp δ * T.globalE g ∧
    (∀ {M : ℕ}, m ≤ M → ∀ ω₀ : Ω,
      |((T.E M g ω₀ - T.globalE g) -
          ((T.E M (fun ω ↦ g ω * (1 - χ ω)) ω₀ -
              T.globalE (fun ω ↦ g ω * (1 - χ ω))) -
            μ_g * (T.E M (fun ω ↦ 1 - χ ω) ω₀ -
              T.globalE (fun ω ↦ 1 - χ ω))))| ≤
        4 * Real.exp δ * (Real.exp δ - 1) * T.globalE g) := by
  have hμ_le : μ_g ≤ 2 * Real.exp δ * T.globalE g := by
    have h1 : (fun ω₀ ↦ (Real.exp (-δ) * μ_g) * T.E m χ ω₀) =
        fun ω₀ ↦ Real.exp (-δ) * μ_g * T.E m χ ω₀ := rfl
    have hm1 := T.globalE_mono hlo
    rw [← h1, T.globalE_smul, T.globalE_tower m χ, T.globalE_tower m] at hm1
    have hm2 : T.globalE (fun ω ↦ g ω * χ ω) ≤ T.globalE g :=
      T.globalE_mono fun ω ↦ by
        nlinarith [hg ω, (hχ ω).1, (hχ ω).2]
    have hge : (Real.exp (-δ) * μ_g) * (1 / 2 : ℝ) ≤ T.globalE g :=
      (mul_le_mul_of_nonneg_left hχ_half (by positivity)).trans (hm1.trans hm2)
    have hexp_cancel : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * Real.exp δ)
    linarith [show (2 * Real.exp δ) * ((Real.exp (-δ) * μ_g) * (1 / 2 : ℝ)) =
      (Real.exp δ * Real.exp (-δ)) * μ_g by ring,
      show (Real.exp δ * Real.exp (-δ)) * μ_g = μ_g by rw [hexp_cancel, one_mul]]
  refine ⟨hμ_le, fun {M} hmM ω₀ ↦ ?_⟩
  let g_cl : Ω → ℝ := fun ω ↦ (g ω - μ_g) * χ ω
  let g_jt : Ω → ℝ := fun ω ↦ g ω * (1 - χ ω)
  let r_ch : Ω → ℝ := fun ω ↦ 1 - χ ω
  have hpt_cl : ∀ x : Ω, |T.E m g_cl x| ≤
      2 * Real.exp δ * (Real.exp δ - 1) * T.globalE g := fun x ↦ by
    have hEχ_nn : 0 ≤ T.E m χ x := by
      have h0 := T.E_mono m (f := fun _ ↦ (0 : ℝ)) (g := χ) (fun ω ↦ (hχ ω).1) x
      rwa [T.E_const] at h0
    have hEχ_le1 : T.E m χ x ≤ 1 := by
      have h1 := T.E_mono m (f := χ) (g := fun _ ↦ (1 : ℝ)) (fun ω ↦ (hχ ω).2) x
      rwa [T.E_const] at h1
    have hexp_eq : T.E m g_cl x =
        T.E m (fun ω ↦ g ω * χ ω) x - μ_g * T.E m χ x := by
      have hsub : g_cl = fun ω ↦ g ω * χ ω - μ_g * χ ω := by
        funext ω; dsimp only [g_cl]; ring
      rw [hsub, condTower_E_sub, T.E_smul]
    have hinv_diff : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
      have hprod : Real.exp (-δ) * (Real.exp δ - 1) = 1 - Real.exp (-δ) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hle1 : Real.exp (-δ) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ Real.exp δ - 1 := by
        linarith [Real.one_le_exp hδ]
      nlinarith
    have hub : T.E m g_cl x ≤ (Real.exp δ - 1) * μ_g * T.E m χ x := by
      linarith [hhi x]
    have hlb : -((Real.exp δ - 1) * μ_g * T.E m χ x) ≤ T.E m g_cl x := by
      have hm := mul_le_mul_of_nonneg_right hinv_diff (mul_nonneg hμ hEχ_nn)
      linarith [hlo x]
    have habs1 : |T.E m g_cl x| ≤ (Real.exp δ - 1) * μ_g * T.E m χ x :=
      abs_le.mpr ⟨hlb, hub⟩
    have hnn_fac : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ]
    have habs2 : (Real.exp δ - 1) * μ_g * T.E m χ x ≤ (Real.exp δ - 1) * μ_g :=
      mul_le_of_le_one_right (mul_nonneg hnn_fac hμ) hEχ_le1
    have habs3 : (Real.exp δ - 1) * μ_g ≤
        (Real.exp δ - 1) * (2 * Real.exp δ * T.globalE g) :=
      mul_le_mul_of_nonneg_left hμ_le hnn_fac
    linarith
  have hdecomp : g = fun ω ↦ (μ_g + g_cl ω) + (g_jt ω - μ_g * r_ch ω) := by
    funext ω; dsimp only [g_cl, g_jt, r_ch]; ring
  have hEM : T.E M g ω₀ =
      μ_g + T.E M g_cl ω₀ + (T.E M g_jt ω₀ - μ_g * T.E M r_ch ω₀) := by
    conv_lhs => rw [hdecomp]
    rw [T.E_add, T.E_add, T.E_const, condTower_E_sub, T.E_smul]
  have hgE : T.globalE g =
      μ_g + T.globalE g_cl + (T.globalE g_jt - μ_g * T.globalE r_ch) := by
    conv_lhs => rw [hdecomp]
    rw [T.globalE_add, T.globalE_add, T.globalE_const, condTower_globalE_sub,
      T.globalE_smul]
  have hdiff : (T.E M g ω₀ - T.globalE g) -
      ((T.E M g_jt ω₀ - T.globalE g_jt) -
        μ_g * (T.E M r_ch ω₀ - T.globalE r_ch)) =
      T.E M g_cl ω₀ - T.globalE g_cl := by
    rw [hEM, hgE]; ring
  dsimp only [g_jt, r_ch] at hdiff
  rw [hdiff, ← T.E_tower hmM g_cl ω₀, ← T.globalE_tower m g_cl]
  have b1 := condTower_abs_E_le T M hpt_cl ω₀
  have b2 := condTower_abs_globalE_le T hpt_cl
  exact (abs_sub _ _).trans (by linarith)

/-!
## Section 2 (`NSGR2`): `K`-Group Nested Rough Product Recursion and Root-869 Disjoint-Region
   Exponential Power Weld
-/

/-- **`NSGR2` (`nestedRoughGroups_joint_contraction`).**
    Iterates `multiplicativeRoughStep_split_bound` across `K` nested shell groups
    `m, m + 1, …, m + K - 1` (`m + K ≤ M`): for `g (k + 1) ω = g k ω * (1 - χ k ω)`, every
    intermediate clean-variation and `μ_k`-tail error carries the `k`-group joint rough mean
    `T.globalE (g k)`, leaving only the `K`-group simultaneous rough product `g K`. -/
theorem nestedRoughGroups_joint_contraction {Ω : Type*} (T : CondExpectTower Ω)
    (m : ℕ) {g χ : ℕ → Ω → ℝ} {μ_seq δ r_tail : ℕ → ℝ}
    (hg0 : ∀ ω, 0 ≤ g 0 ω)
    (hstep_def : ∀ (k : ℕ) (ω : Ω), g (k + 1) ω = g k ω * (1 - χ k ω))
    (hχ : ∀ (k : ℕ) (ω : Ω), 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hμ : ∀ k, 0 ≤ μ_seq k) (hδ : ∀ k, 0 ≤ δ k)
    (hχ_half : ∀ k, (1 / 2 : ℝ) ≤ T.globalE (χ k))
    (hlo : ∀ (k : ℕ) (ω₀ : Ω),
      Real.exp (-δ k) * μ_seq k * T.E (m + k) (χ k) ω₀ ≤
        T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀)
    (hhi : ∀ (k : ℕ) (ω₀ : Ω),
      T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀ ≤
        Real.exp (δ k) * μ_seq k * T.E (m + k) (χ k) ω₀) :
    ∀ (K : ℕ) {M : ℕ}, m + K ≤ M → ∀ ω₀ : Ω,
      (∀ k < K,
        |T.E M (fun ω ↦ 1 - χ k ω) ω₀ -
          T.globalE (fun ω ↦ 1 - χ k ω)| ≤ r_tail k) →
      |T.E M (g 0) ω₀ - T.globalE (g 0)| ≤
        (∑ k ∈ Finset.range K,
          (4 * Real.exp (δ k) * (Real.exp (δ k) - 1) +
            2 * Real.exp (δ k) * r_tail k) * T.globalE (g k)) +
        |T.E M (g K) ω₀ - T.globalE (g K)| := by
  have hg_nn : ∀ (k : ℕ) (ω : Ω), 0 ≤ g k ω := by
    intro k
    induction k with
    | zero => exact hg0
    | succ k ih =>
        intro ω
        rw [hstep_def k ω]
        exact mul_nonneg (ih ω) (by linarith [(hχ k ω).2])
  intro K
  induction K with
  | zero =>
      intro M _ ω₀ _
      simp
  | succ K ih =>
      intro M hM ω₀ htail
      have hMK : m + K ≤ M := by omega
      have prev := ih hMK ω₀ (fun k hk ↦ htail k (Nat.lt_succ_of_lt hk))
      have hsp := multiplicativeRoughStep_split_bound T (m + K)
        (hμ K) (hδ K) (hg_nn K) (hχ K) (hχ_half K) (hlo K) (hhi K)
      have hK_bd := hsp.2 hMK ω₀
      have hg_next : (fun ω ↦ g K ω * (1 - χ K ω)) = g (K + 1) := by
        funext ω; exact (hstep_def K ω).symm
      rw [hg_next] at hK_bd
      have hrt_K := htail K (Nat.lt_succ_self K)
      have hμ_prod : |μ_seq K * (T.E M (fun ω ↦ 1 - χ K ω) ω₀ -
            T.globalE (fun ω ↦ 1 - χ K ω))| ≤
          (2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) := by
        rw [abs_mul, abs_of_nonneg (hμ K)]
        have hm1 := mul_le_mul hsp.1 hrt_K (abs_nonneg _) (by
          have hgK_nn : 0 ≤ T.globalE (g K) := by
            have h0 := T.globalE_mono (f := fun _ ↦ (0 : ℝ)) (g := g K) (hg_nn K)
            rwa [T.globalE_const] at h0
          positivity)
        linarith [show (2 * Real.exp (δ K) * T.globalE (g K)) * r_tail K =
          (2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) by ring]
      have htri : |T.E M (g K) ω₀ - T.globalE (g K)| ≤
          (4 * Real.exp (δ K) * (Real.exp (δ K) - 1) +
            2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) +
          |T.E M (g (K + 1)) ω₀ - T.globalE (g (K + 1))| := by
        set X := T.E M (g K) ω₀ - T.globalE (g K)
        set Y := T.E M (g (K + 1)) ω₀ - T.globalE (g (K + 1))
        set Z := μ_seq K * (T.E M (fun ω ↦ 1 - χ K ω) ω₀ -
          T.globalE (fun ω ↦ 1 - χ K ω))
        have hid : X = (X - (Y - Z)) + Y - Z := by ring
        have h1 : |X| ≤ |X - (Y - Z)| + |Y| + |Z| := by
          conv_lhs => rw [hid]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      rw [Finset.sum_range_succ]
      linarith

/-- **`NSGR2` (`disjointRegionGroups_iterTowerExpect4D_jointBad_pow_le`).**
    Across `K` pairwise-disjoint block regions `A : Fin K → Finset (Site4D Nc)` with
    `(A i).card ≤ V_grp`, the one-step `iterTowerExpect4D` weight that **every** region `A i`
    simultaneously contains at least one Root-852 bad cell (`cellBadStepEvent`) is at most
    `((V_grp : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ K`, free of `|Nc|`. -/
theorem disjointRegionGroups_iterTowerExpect4D_jointBad_pow_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker δ_f δ_w : ℝ} (ha : 0 < a_ker) (hδf : 0 < δ_f) (hδw : 0 < δ_w)
    (h512 : 512 * δ_f ≤ δ_w) :
    ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (n' : Fin 4 → ℕ),
        (∀ μ, Nc μ = 2 * n' μ) →
        ∀ {β₀ : ℝ}, 1 ≤ β₀ →
        ∀ {K V_grp : ℕ} (A : Fin K → Finset (Site4D Nc)),
          (∀ i j : Fin K, i ≠ j → Disjoint (A i) (A j)) →
          (∀ i : Fin K, (A i).card ≤ V_grp) →
          iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ a_ker * β₀) β₀ Nc 1
              ({ tr : ScaleTower4D G Nc 1 |
                ∀ i : Fin K, ∃ z ∈ A i,
                  tr ∈ cellBadStepEvent L (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl)
                    δ_f δ_w z }.indicator fun _ ↦ (1 : ℝ)) ≤
            ((V_grp : ℝ) * (C_bad * Real.exp (-c_bad * β₀))) ^ K := by
  obtain ⟨C_bad, c_bad, hCb, hcb, h869⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L ha hδf hδw h512
  refine ⟨C_bad, c_bad, hCb, hcb,
    fun Nc _ n' hn' {β₀} hβ1 {K V_grp} A hdisj hcard ↦ ?_⟩
  classical
  let Nf := scaleBox4D 1 Nc
  let s := L.carrier.wilsonPlaq
  let aSeq : ℕ → ℝ := fun _ ↦ a_ker * β₀
  have hs_cont : Continuous s := L.carrier.continuous_wilsonPlaq
  let badZ : Site4D Nc → Set (ScaleTower4D G Nc 1) :=
    fun z ↦ cellBadStepEvent L (Nf := Nf) (fun _ ↦ rfl) δ_f δ_w z
  have hbad_m : ∀ z : Site4D Nc, MeasurableSet (badZ z) := fun z ↦ by
    have heq := (cellBadStepEvent_eq_iUnion_and_badCellSet_indicator_le L
      (Nc := Nc) (Nf := Nf) (fun _ ↦ rfl) δ_f δ_w).1 z
    dsimp only [badZ]
    rw [heq]
    exact MeasurableSet.iUnion fun a ↦
      measurableSet_cellAtomEvent L (fun _ ↦ rfl) δ_f δ_w z a
  let E_all : Set (ScaleTower4D G Nc 1) :=
    { tr | ∀ i : Fin K, ∃ z ∈ A i, tr ∈ badZ z }
  have hEall_eq : E_all = ⋂ i : Fin K, ⋃ z ∈ A i, badZ z := by
    ext tr
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
    rfl
  have hEall_m : MeasurableSet E_all := by
    rw [hEall_eq]
    exact MeasurableSet.iInter fun i ↦
      Finset.measurableSet_biUnion (A i) fun z _ ↦ hbad_m z
  let tupSet : Finset (Fin K → Site4D Nc) := Fintype.piFinset A
  let setOfTup : (Fin K → Site4D Nc) → Finset (Site4D Nc) :=
    fun f ↦ Finset.univ.image f
  let E_P : Finset (Site4D Nc) → Set (ScaleTower4D G Nc 1) :=
    fun P ↦ ⋂ z ∈ P, badZ z
  have hEP_m : ∀ P : Finset (Site4D Nc), MeasurableSet (E_P P) :=
    fun P ↦ Finset.measurableSet_biInter P fun z _ ↦ hbad_m z
  have hpt : ∀ tr : ScaleTower4D G Nc 1,
      E_all.indicator (fun _ ↦ (1 : ℝ)) tr ≤
        ∑ f ∈ tupSet, (E_P (setOfTup f)).indicator (fun _ ↦ (1 : ℝ)) tr := fun tr ↦ by
    by_cases htr : tr ∈ E_all
    · rw [Set.indicator_of_mem htr]
      choose f hf_mem hf_bad using htr
      have hf_tup : f ∈ tupSet := Fintype.mem_piFinset.mpr hf_mem
      have htr_f : tr ∈ E_P (setOfTup f) := by
        simp only [E_P, setOfTup, Set.mem_iInter, Finset.mem_image, Finset.mem_univ,
          true_and]
        rintro z ⟨i, rfl⟩
        exact hf_bad i
      refine le_trans ?_ (Finset.single_le_sum
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) tr) hf_tup)
      rw [Set.indicator_of_mem htr_f]
    · rw [Set.indicator_of_notMem htr]
      exact Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) tr
  have hprob : IsProbabilityMeasure (towerHaar4D G Nc 1) :=
    instIsProbTowerHaar4D G Nc 1
  have hB_c : Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) :=
    (continuous_iterTowerKerProd G hs_cont aSeq Nc 1).mul
      ((continuous_wilsonBoltzmann4D G hs_cont β₀).comp (continuous_towerTopConfig 1))
  have hint_ind : ∀ {S : Set (ScaleTower4D G Nc 1)}, MeasurableSet S →
      Integrable (fun tr : ScaleTower4D G Nc 1 ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
          S.indicator (fun _ ↦ (1 : ℝ)) tr) (towerHaar4D G Nc 1) :=
    fun {S} hS ↦ by
      have heq : (fun tr : ScaleTower4D G Nc 1 ↦
            iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr *
              S.indicator (fun _ ↦ (1 : ℝ)) tr) =
          S.indicator (iterTowerBoltzmann4D G s aSeq β₀ Nc 1) := by
        funext tr
        by_cases h : tr ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      rw [heq]
      exact (hB_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hS
  have hZ_pos : 0 < ∫ tr : ScaleTower4D G Nc 1,
      iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr ∂(towerHaar4D G Nc 1) := by
    rw [iterTowerBoltzmann4D_partition_eq G hs_cont aSeq β₀ Nc 1]
    exact wilsonPartition4D_pos G hs_cont β₀ Nf
  have hle_sum : iterTowerExpect4D G s aSeq β₀ Nc 1
        (E_all.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ f ∈ tupSet,
        iterTowerExpect4D G s aSeq β₀ Nc 1
          ((E_P (setOfTup f)).indicator fun _ ↦ (1 : ℝ)) := by
    unfold iterTowerExpect4D
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    have hmono := MeasureTheory.integral_mono (hint_ind hEall_m)
      (MeasureTheory.integrable_finsetSum _ fun f _ ↦ hint_ind (hEP_m (setOfTup f)))
      fun tr ↦ by
        have hB_nn : 0 ≤ iterTowerBoltzmann4D G s aSeq β₀ Nc 1 tr :=
          (mul_pos (iterTowerKerProd_pos G hs_cont aSeq Nc 1 tr) (Real.exp_pos _)).le
        have hm := mul_le_mul_of_nonneg_left (hpt tr) hB_nn
        rwa [Finset.mul_sum] at hm
    exact hmono.trans_eq
      (MeasureTheory.integral_finsetSum _ fun f _ ↦ hint_ind (hEP_m (setOfTup f)))
  let p_bad : ℝ := C_bad * Real.exp (-c_bad * β₀)
  have hp_nn : 0 ≤ p_bad := by dsimp [p_bad]; positivity
  have hterm : ∀ f ∈ tupSet,
      iterTowerExpect4D G s aSeq β₀ Nc 1
        ((E_P (setOfTup f)).indicator fun _ ↦ (1 : ℝ)) ≤ p_bad ^ K := by
    intro f hf
    have hf_mem : ∀ i : Fin K, f i ∈ A i := Fintype.mem_piFinset.mp hf
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (hf_mem i) (hij ▸ hf_mem j)
    have hcard_K : (setOfTup f).card = K := by
      dsimp only [setOfTup]
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
        Fintype.card_fin]
    have hbd := h869 Nc n' hn' hβ1 (setOfTup f)
    rwa [hcard_K] at hbd
  refine hle_sum.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have htup_card : (tupSet.card : ℝ) ≤ (V_grp : ℝ) ^ K := by
    have hnat : tupSet.card ≤ V_grp ^ K := by
      dsimp only [tupSet]
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_prod fun i _ ↦ hcard i).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  refine (mul_le_mul_of_nonneg_right htup_card (pow_nonneg hp_nn K)).trans_eq ?_
  rw [← mul_pow]

/-!
## Section 3 (`NSGR3`): Calculus-Free Dyadic Rung Sum `K(θ) / ρ^4` and Polylogarithmic Shell Count
-/

private lemma one_add_nat_mul_le_pow_nsgr {η : ℝ} (hη : 0 ≤ η) :
    ∀ N : ℕ, 1 + (N : ℝ) * η ≤ (1 + η) ^ N
  | 0 => by simp
  | N + 1 => by
      have ih := one_add_nat_mul_le_pow_nsgr hη N
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + η)
      rw [pow_succ]
      push_cast
      nlinarith [sq_nonneg η]

private lemma nat_le_two_pow_nsgr : ∀ m : ℕ, m ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := nat_le_two_pow_nsgr m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ]
      omega

/-- **`NSGR3` (`exists_dyadicCutoff_pow_le`).**
    For every contraction base `0 ≤ θ < 1`, there exists `m₀ : ℕ` with
    `θ ^ (2 ^ m₀) ≤ 1 / 256` (proved via Bernoulli's inequality with zero calculus). -/
theorem exists_dyadicCutoff_pow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ m₀ : ℕ, θ ^ (2 ^ m₀) ≤ (1 / 256 : ℝ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · exact ⟨0, by norm_num⟩
  · set η : ℝ := (1 - θ) / θ
    have hη_pos : 0 < η := div_pos (by linarith) hpos
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (256 / η)
    refine ⟨m₀, ?_⟩
    have hm_le : (m₀ : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
      exact_mod_cast nat_le_two_pow_nsgr m₀
    have h256 : (256 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) * η := by
      have h1 : 256 < (m₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm₀
      nlinarith
    have hbern := one_add_nat_mul_le_pow_nsgr hη_pos.le (2 ^ m₀)
    have hpow_ge : (256 : ℝ) ≤ (1 + η) ^ (2 ^ m₀) := by linarith
    have hprod1 : θ * (1 + η) = 1 := by
      dsimp only [η]; field_simp [hpos.ne']; ring
    have hpow1 : θ ^ (2 ^ m₀) * (1 + η) ^ (2 ^ m₀) = 1 := by
      rw [← mul_pow, hprod1, one_pow]
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hθ0 (2 ^ m₀))
    rw [hpow1] at hmul
    linarith

private def floorLog2Nsgr (n : ℕ) : ℕ :=
  if _ : 2 ≤ n then floorLog2Nsgr (n / 2) + 1 else 0
termination_by n
decreasing_by omega

private lemma pow_floorLog2Nsgr_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ floorLog2Nsgr n ≤ n ∧ n < 2 ^ (floorLog2Nsgr n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold floorLog2Nsgr
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceDIte]
        obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
        rw [pow_succ, pow_succ]
        omega
      · simp only [h2, ↓reduceDIte]
        have hn1 : n = 1 := by omega
        subst hn1
        decide

private lemma le_floorLog2Nsgr_of_pow_le {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ^ k ≤ n) :
    k ≤ floorLog2Nsgr n := by
  by_contra hlt
  have hle : floorLog2Nsgr n + 1 ≤ k := by omega
  have hpow : 2 ^ (floorLog2Nsgr n + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) hle
  have hhi := (pow_floorLog2Nsgr_bounds hn).2
  omega

private lemma geom_sum_range_le_inv_sub_nsgr {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    (∑ m ∈ Finset.range N, q ^ m) ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  have hid : (∑ m ∈ Finset.range N, q ^ m) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
  rw [hid]
  linarith [pow_nonneg hq0 N]

/-- Per-rung polynomial-exponential fading factor at dyadic shell ratio `x_j = ρ / 2^j`. -/
def dyadicRungFadingTerm (C_p θ ρ : ℝ) (j : ℕ) : ℝ :=
  min 1 (C_p * (ρ / (2 : ℝ) ^ j + 1) ^ 3 * θ ^ ⌊ρ / (2 : ℝ) ^ j⌋₊)

/-- **`NSGR3` (`dyadicRungSum_le_quartic`).**
    Calculus-free `§15.3` dyadic rung sum theorem: whenever `0 ≤ θ ≤ 1`, `0 ≤ C_p`, and
    `θ ^ (2 ^ m₀) ≤ 1 / 256`, for **every** radius `0 < ρ` and **every** rung count `J : ℕ`:
    `∑_{j < J} (1 / 16)^j * dyadicRungFadingTerm C_p θ ρ j ≤
      ((16 / 15) * (2 ^ m₀)^4 + 8 * C_p * 128 ^ m₀) / ρ^4`. -/
theorem dyadicRungSum_le_quartic {C_p θ ρ : ℝ} {m₀ : ℕ}
    (hCp : 0 ≤ C_p) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hm₀ : θ ^ (2 ^ m₀) ≤ (1 / 256 : ℝ))
    (hρ : 0 < ρ) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((1 / 16 : ℝ) ^ j) * dyadicRungFadingTerm C_p θ ρ j) ≤
      ((16 / 15 : ℝ) * (((2 : ℝ) ^ m₀) ^ 4) + 8 * C_p * ((128 : ℝ) ^ m₀)) /
        (ρ ^ 4) := by
  classical
  let f : ℕ → ℝ := fun j ↦ ((1 / 16 : ℝ) ^ j) * dyadicRungFadingTerm C_p θ ρ j
  let P_hi : ℕ → Prop := fun j ↦ ((2 ^ m₀ : ℕ) : ℝ) ≤ ρ / (2 : ℝ) ^ j
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) P_hi f]
  set S_hi := (Finset.range J).filter P_hi
  set S_lo := (Finset.range J).filter (fun j ↦ ¬ P_hi j)
  have hlo_bd : (∑ j ∈ S_lo, f j) ≤
      ((16 / 15 : ℝ) * (((2 : ℝ) ^ m₀) ^ 4)) / (ρ ^ 4) := by
    by_cases hne : S_lo.Nonempty
    · let j₀ := S_lo.min' hne
      have hj₀_mem : j₀ ∈ S_lo := Finset.min'_mem S_lo hne
      have hj₀_not : ¬ P_hi j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hxj₀ : ρ / (2 : ℝ) ^ j₀ < (2 : ℝ) ^ m₀ := by
        dsimp only [P_hi] at hj₀_not
        push_cast at hj₀_not
        linarith
      have h16_j₀ : ((1 / 16 : ℝ) ^ j₀) ≤ (((2 : ℝ) ^ m₀) ^ 4) / (ρ ^ 4) := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
        have hρ_lt : ρ < (2 : ℝ) ^ m₀ * (2 : ℝ) ^ j₀ :=
          (div_lt_iff₀ h2pos).mp hxj₀
        have hpow4 : ρ ^ 4 ≤ ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ j₀) ^ 4 :=
          pow_le_pow_left₀ hρ.le hρ_lt.le 4
        rw [le_div_iff₀ (pow_pos hρ 4)]
        refine (mul_le_mul_of_nonneg_left hpow4 (by positivity)).trans_eq ?_
        have h16_eq : ((1 / 16 : ℝ) ^ j₀) * (((2 : ℝ) ^ j₀) ^ 4) = 1 := by
          have h4 : ((2 : ℝ) ^ j₀) ^ 4 = (16 : ℝ) ^ j₀ := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4, ← mul_pow]; norm_num
        calc ((1 / 16 : ℝ) ^ j₀) * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ j₀) ^ 4
            = (((1 / 16 : ℝ) ^ j₀) * (((2 : ℝ) ^ j₀) ^ 4)) * (((2 : ℝ) ^ m₀) ^ 4) := by
                ring
          _ = (((2 : ℝ) ^ m₀) ^ 4) := by rw [h16_eq, one_mul]
      have hf_le16 : ∀ j ∈ S_lo,
          f j ≤ ((1 / 16 : ℝ) ^ j₀) * ((1 / 16 : ℝ) ^ (j - j₀)) :=
        fun j hj ↦ by
          have hj_ge : j₀ ≤ j := Finset.min'_le S_lo j hj
          have hmin1 : dyadicRungFadingTerm C_p θ ρ j ≤ 1 := min_le_left _ _
          have hj_eq : j = j₀ + (j - j₀) := (Nat.add_sub_of_le hj_ge).symm
          dsimp only [f]
          calc ((1 / 16 : ℝ) ^ j) * dyadicRungFadingTerm C_p θ ρ j
              ≤ ((1 / 16 : ℝ) ^ j) * 1 :=
                mul_le_mul_of_nonneg_left hmin1 (by positivity)
            _ = ((1 / 16 : ℝ) ^ j₀) * ((1 / 16 : ℝ) ^ (j - j₀)) := by
                rw [mul_one, ← pow_add, ← hj_eq]
      have himg_sub : S_lo.image (fun j ↦ j - j₀) ⊆ Finset.range (J - j₀) := by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have hjJ : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hj_ge : j₀ ≤ j := Finset.min'_le S_lo j hj
        exact Finset.mem_range.mpr (by omega)
      have hinj_lo : Set.InjOn (fun j ↦ j - j₀) (↑S_lo : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 : j₀ ≤ j₁ := Finset.min'_le S_lo j₁ hj₁
        have h2 : j₀ ≤ j₂ := Finset.min'_le S_lo j₂ hj₂
        omega
      have hsum_lo1 : (∑ j ∈ S_lo, f j) ≤
          ((1 / 16 : ℝ) ^ j₀) * ∑ m ∈ Finset.range (J - j₀), ((1 / 16 : ℝ) ^ m) := by
        refine (Finset.sum_le_sum hf_le16).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_image hinj_lo]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
      have hgeom16 : (∑ m ∈ Finset.range (J - j₀), ((1 / 16 : ℝ) ^ m)) ≤ 16 / 15 := by
        refine (geom_sum_range_le_inv_sub_nsgr (by norm_num) (by norm_num) _).trans_eq ?_
        norm_num
      refine hsum_lo1.trans ?_
      have hm := mul_le_mul h16_j₀ hgeom16 (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity)
      linarith [show ((((2 : ℝ) ^ m₀) ^ 4) / (ρ ^ 4)) * (16 / 15 : ℝ) =
        ((16 / 15 : ℝ) * (((2 : ℝ) ^ m₀) ^ 4)) / (ρ ^ 4) by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hhi_bd : (∑ j ∈ S_hi, f j) ≤
      (8 * C_p * ((128 : ℝ) ^ m₀)) / (ρ ^ 4) := by
    let a_seq : ℕ → ℝ := fun d ↦ ((128 : ℝ) ^ d) * (θ ^ (2 ^ (m₀ + d)))
    have ha_nn : ∀ d : ℕ, 0 ≤ a_seq d := fun d ↦
      mul_nonneg (by positivity) (pow_nonneg hθ0 _)
    have hθ_step : ∀ d : ℕ, θ ^ (2 ^ (m₀ + d)) ≤ (1 / 256 : ℝ) := by
      intro d
      induction d with
      | zero => simp only [add_zero]; exact hm₀
      | succ d ih =>
          have hpow2 : 2 ^ (m₀ + (d + 1)) = 2 ^ (m₀ + d) * 2 := by
            rw [← add_assoc, pow_succ]
          rw [hpow2, pow_mul]
          have hsq : (θ ^ (2 ^ (m₀ + d))) ^ 2 ≤ (1 / 256 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hθ0 _) ih 2
          linarith [show ((1 / 256 : ℝ) ^ 2) ≤ (1 / 256 : ℝ) by norm_num]
    have ha_ratio : ∀ d : ℕ, a_seq d ≤ ((1 / 2 : ℝ) ^ d) * a_seq 0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hstep : a_seq (d + 1) ≤ (1 / 2 : ℝ) * a_seq d := by
            dsimp only [a_seq]
            have hpow2 : 2 ^ (m₀ + (d + 1)) = 2 ^ (m₀ + d) + 2 ^ (m₀ + d) := by
              rw [← add_assoc, pow_succ]; ring
            rw [pow_succ, hpow2, pow_add]
            have hm := mul_le_mul_of_nonneg_left (hθ_step d)
              (mul_nonneg (by positivity : (0 : ℝ) ≤ (128 : ℝ) ^ d * 128)
                (pow_nonneg hθ0 (2 ^ (m₀ + d))))
            linarith
          calc a_seq (d + 1)
              ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ d) * a_seq 0) :=
                hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
            _ = ((1 / 2 : ℝ) ^ (d + 1)) * a_seq 0 := by rw [pow_succ']; ring
    let dOf : ℕ → ℕ := fun j ↦ floorLog2Nsgr ⌊ρ / (2 : ℝ) ^ j⌋₊ - m₀
    have hd_props : ∀ j ∈ S_hi,
        m₀ ≤ floorLog2Nsgr ⌊ρ / (2 : ℝ) ^ j⌋₊ ∧
        f j ≤ ((8 * C_p * ((128 : ℝ) ^ (m₀ + 1))) / (ρ ^ 4)) * a_seq (dOf j) := by
      intro j hj
      have hPj : ((2 ^ m₀ : ℕ) : ℝ) ≤ ρ / (2 : ℝ) ^ j := (Finset.mem_filter.mp hj).2
      set x := ρ / (2 : ℝ) ^ j
      have hx_pos : 0 < x := div_pos hρ (by positivity)
      set n := ⌊x⌋₊
      have h2m_le_n : 2 ^ m₀ ≤ n := Nat.le_floor hPj
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow m₀ 2 (by decide)) h2m_le_n
      have hm₀_le : m₀ ≤ floorLog2Nsgr n := le_floorLog2Nsgr_of_pow_le hn1 h2m_le_n
      refine ⟨hm₀_le, ?_⟩
      set k := floorLog2Nsgr n
      have hk_eq : k = m₀ + dOf j := (Nat.add_sub_of_le hm₀_le).symm
      obtain ⟨hn_lo, hn_hi⟩ := pow_floorLog2Nsgr_bounds hn1
      have hx_lt : x < (2 : ℝ) ^ (m₀ + dOf j + 1) := by
        have hlt1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
        have hn_succ : n + 1 ≤ 2 ^ (k + 1) := hn_hi
        have hcast : (n : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn_succ
        rw [Nat.cast_pow, Nat.cast_ofNat, hk_eq] at hcast
        linarith
      have hx_ge1 : (1 : ℝ) ≤ x := by
        have h1 : (1 : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow m₀ 2 (by decide)
        linarith
      have h16_eq : ((1 / 16 : ℝ) ^ j) = (x ^ 4) / (ρ ^ 4) := by
        dsimp only [x]
        have h4 : ((2 : ℝ) ^ j) ^ 4 = (16 : ℝ) ^ j := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h16 : ((1 / 16 : ℝ) ^ j) * ((16 : ℝ) ^ j) = 1 := by
          rw [← mul_pow]; norm_num
        have h2p : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 4 := by positivity
        have hx4 : (ρ / (2 : ℝ) ^ j) ^ 4 = ρ ^ 4 / ((2 : ℝ) ^ j) ^ 4 :=
          div_pow _ _ _
        rw [hx4, eq_div_iff (pow_pos hρ 4).ne']
        calc ((1 / 16 : ℝ) ^ j) * (ρ ^ 4)
            = ((1 / 16 : ℝ) ^ j) *
                ((ρ ^ 4 / ((2 : ℝ) ^ j) ^ 4) * (((2 : ℝ) ^ j) ^ 4)) := by
                rw [div_mul_cancel₀ _ h2p.ne']
          _ = (ρ ^ 4 / ((2 : ℝ) ^ j) ^ 4) *
                (((1 / 16 : ℝ) ^ j) * ((16 : ℝ) ^ j)) := by
                rw [h4]; ring
          _ = ρ ^ 4 / ((2 : ℝ) ^ j) ^ 4 := by rw [h16, mul_one]
      have hpoly : (x ^ 4) * ((x + 1) ^ 3) ≤
          8 * ((128 : ℝ) ^ (m₀ + 1)) * ((128 : ℝ) ^ dOf j) := by
        have hxp1 : x + 1 ≤ 2 * x := by linarith
        have hcube : (x + 1) ^ 3 ≤ (2 * x) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hxp1 3
        have hx_le : x ≤ (2 : ℝ) ^ (m₀ + dOf j + 1) := hx_lt.le
        have hx7 : x ^ 7 ≤ ((2 : ℝ) ^ (m₀ + dOf j + 1)) ^ 7 :=
          pow_le_pow_left₀ hx_pos.le hx_le 7
        have h7_128 : ((2 : ℝ) ^ (m₀ + dOf j + 1)) ^ 7 =
            ((128 : ℝ) ^ (m₀ + 1)) * ((128 : ℝ) ^ dOf j) := by
          have h27 : ((2 : ℝ) ^ 7) = 128 := by norm_num
          rw [← pow_mul, mul_comm _ 7, pow_mul, h27]
          have hadd : m₀ + dOf j + 1 = (m₀ + 1) + dOf j := by omega
          rw [hadd, pow_add]
        calc (x ^ 4) * ((x + 1) ^ 3)
            ≤ (x ^ 4) * ((2 * x) ^ 3) :=
              mul_le_mul_of_nonneg_left hcube (by positivity)
          _ = 8 * (x ^ 7) := by ring
          _ ≤ 8 * (((2 : ℝ) ^ (m₀ + dOf j + 1)) ^ 7) :=
              mul_le_mul_of_nonneg_left hx7 (by norm_num)
          _ = 8 * ((128 : ℝ) ^ (m₀ + 1)) * ((128 : ℝ) ^ dOf j) := by
              rw [h7_128]; ring
      have hθ_pow : θ ^ n ≤ θ ^ (2 ^ (m₀ + dOf j)) := by
        rw [← hk_eq]
        exact pow_le_pow_of_le_one hθ0 hθ1 hn_lo
      have hf_min : f j ≤ ((1 / 16 : ℝ) ^ j) * (C_p * (x + 1) ^ 3 * θ ^ n) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      refine hf_min.trans ?_
      rw [h16_eq]
      have hrew : ((x ^ 4) / (ρ ^ 4)) * (C_p * (x + 1) ^ 3 * θ ^ n) =
          (C_p / (ρ ^ 4)) * (((x ^ 4) * ((x + 1) ^ 3)) * (θ ^ n)) := by ring
      rw [hrew]
      have hm_p := mul_le_mul hpoly hθ_pow (pow_nonneg hθ0 n) (by positivity)
      have hm_c := mul_le_mul_of_nonneg_left hm_p
        (div_nonneg hCp (pow_nonneg hρ.le 4))
      refine hm_c.trans_eq ?_
      dsimp only [a_seq]
      ring
    have hinj_hi : Set.InjOn dOf (↑S_hi : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ hd_eq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have h1m := (hd_props j₁ hj₁).1
        have h2m := (hd_props j₂ hj₂).1
        set n₁ := ⌊ρ / (2 : ℝ) ^ j₁⌋₊
        set n₂ := ⌊ρ / (2 : ℝ) ^ j₂⌋₊
        have hP₂ : ((2 ^ m₀ : ℕ) : ℝ) ≤ ρ / (2 : ℝ) ^ j₂ :=
          (Finset.mem_filter.mp hj₂).2
        have hn₂_1 : 1 ≤ n₂ :=
          le_trans (Nat.one_le_pow m₀ 2 (by decide)) (Nat.le_floor hP₂)
        have hn₁_1 : 1 ≤ n₁ :=
          le_trans (Nat.one_le_pow m₀ 2 (by decide))
            (Nat.le_floor (Finset.mem_filter.mp hj₁).2)
        have hk₂_lo := (pow_floorLog2Nsgr_bounds hn₂_1).1
        have h2_ratio : 2 * (ρ / (2 : ℝ) ^ j₂) ≤ ρ / (2 : ℝ) ^ j₁ := by
          have hsub1 : 1 ≤ j₂ - j₁ := by omega
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (j₂ - j₁) := by
            have hnat : 2 ^ 1 ≤ 2 ^ (j₂ - j₁) :=
              Nat.pow_le_pow_right (by decide) hsub1
            exact_mod_cast hnat
          have hrel : ρ / (2 : ℝ) ^ j₁ =
              ((2 : ℝ) ^ (j₂ - j₁)) * (ρ / (2 : ℝ) ^ j₂) := by
            have hpow : (2 : ℝ) ^ j₂ = (2 : ℝ) ^ j₁ * (2 : ℝ) ^ (j₂ - j₁) := by
              rw [← pow_add, Nat.add_sub_of_le hlt.le]
            rw [hpow]
            field_simp
          rw [hrel]
          exact mul_le_mul_of_nonneg_right h2pow (div_nonneg hρ.le (by positivity))
        have hn₂_le : (n₂ : ℝ) ≤ ρ / (2 : ℝ) ^ j₂ :=
          Nat.floor_le (div_nonneg hρ.le (by positivity))
        have hpow_le_x₁ : ((2 ^ (floorLog2Nsgr n₂ + 1) : ℕ) : ℝ) ≤
            ρ / (2 : ℝ) ^ j₁ := by
          have hc : ((2 ^ floorLog2Nsgr n₂ : ℕ) : ℝ) ≤ (n₂ : ℝ) := by
            exact_mod_cast hk₂_lo
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
          linarith
        have hpow_le_n₁ : 2 ^ (floorLog2Nsgr n₂ + 1) ≤ n₁ :=
          Nat.le_floor hpow_le_x₁
        have hk_lt : floorLog2Nsgr n₂ + 1 ≤ floorLog2Nsgr n₁ :=
          le_floorLog2Nsgr_of_pow_le hn₁_1 hpow_le_n₁
        have h2m' : m₀ ≤ floorLog2Nsgr n₂ := h2m
        have hd_n : floorLog2Nsgr n₁ - m₀ = floorLog2Nsgr n₂ - m₀ := hd_eq
        omega
      · rfl
      · have h1m := (hd_props j₁ hj₁).1
        have h2m := (hd_props j₂ hj₂).1
        set n₁ := ⌊ρ / (2 : ℝ) ^ j₁⌋₊
        set n₂ := ⌊ρ / (2 : ℝ) ^ j₂⌋₊
        have hn₁_1 : 1 ≤ n₁ :=
          le_trans (Nat.one_le_pow m₀ 2 (by decide))
            (Nat.le_floor (Finset.mem_filter.mp hj₁).2)
        have hn₂_1 : 1 ≤ n₂ :=
          le_trans (Nat.one_le_pow m₀ 2 (by decide))
            (Nat.le_floor (Finset.mem_filter.mp hj₂).2)
        have hk₁_lo := (pow_floorLog2Nsgr_bounds hn₁_1).1
        have h2_ratio : 2 * (ρ / (2 : ℝ) ^ j₁) ≤ ρ / (2 : ℝ) ^ j₂ := by
          have hsub1 : 1 ≤ j₁ - j₂ := by omega
          have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (j₁ - j₂) := by
            have hnat : 2 ^ 1 ≤ 2 ^ (j₁ - j₂) :=
              Nat.pow_le_pow_right (by decide) hsub1
            exact_mod_cast hnat
          have hrel : ρ / (2 : ℝ) ^ j₂ =
              ((2 : ℝ) ^ (j₁ - j₂)) * (ρ / (2 : ℝ) ^ j₁) := by
            have hpow : (2 : ℝ) ^ j₁ = (2 : ℝ) ^ j₂ * (2 : ℝ) ^ (j₁ - j₂) := by
              rw [← pow_add, Nat.add_sub_of_le hgt.le]
            rw [hpow]
            field_simp
          rw [hrel]
          exact mul_le_mul_of_nonneg_right h2pow (div_nonneg hρ.le (by positivity))
        have hn₁_le : (n₁ : ℝ) ≤ ρ / (2 : ℝ) ^ j₁ :=
          Nat.floor_le (div_nonneg hρ.le (by positivity))
        have hpow_le_x₂ : ((2 ^ (floorLog2Nsgr n₁ + 1) : ℕ) : ℝ) ≤
            ρ / (2 : ℝ) ^ j₂ := by
          have hc : ((2 ^ floorLog2Nsgr n₁ : ℕ) : ℝ) ≤ (n₁ : ℝ) := by
            exact_mod_cast hk₁_lo
          rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
          linarith
        have hpow_le_n₂ : 2 ^ (floorLog2Nsgr n₁ + 1) ≤ n₂ :=
          Nat.le_floor hpow_le_x₂
        have hk_lt : floorLog2Nsgr n₁ + 1 ≤ floorLog2Nsgr n₂ :=
          le_floorLog2Nsgr_of_pow_le hn₂_1 hpow_le_n₂
        have h1m' : m₀ ≤ floorLog2Nsgr n₁ := h1m
        have hd_n : floorLog2Nsgr n₁ - m₀ = floorLog2Nsgr n₂ - m₀ := hd_eq
        omega
    let D_img := S_hi.image dOf
    let M_top : ℕ := if hD : D_img.Nonempty then D_img.max' hD + 1 else 0
    have hD_sub : D_img ⊆ Finset.range M_top := by
      intro d hd
      have hne : D_img.Nonempty := ⟨d, hd⟩
      dsimp only [M_top]
      simp only [hne, ↓reduceDIte, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' D_img d hd)
    have hsum_a : (∑ j ∈ S_hi, a_seq (dOf j)) ≤ 2 * a_seq 0 := by
      rw [← Finset.sum_image hinj_hi]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hD_sub
        (fun d _ _ ↦ ha_nn d)).trans ?_
      refine (Finset.sum_le_sum fun d _ ↦ ha_ratio d).trans ?_
      rw [← Finset.sum_mul]
      have hg2 : (∑ d ∈ Finset.range M_top, ((1 / 2 : ℝ) ^ d)) ≤ 2 := by
        refine (geom_sum_range_le_inv_sub_nsgr (by norm_num) (by norm_num) _).trans_eq ?_
        norm_num
      exact mul_le_mul_of_nonneg_right hg2 (ha_nn 0)
    have ha0_le : 2 * a_seq 0 ≤ (1 / 128 : ℝ) := by
      dsimp only [a_seq]
      simp only [pow_zero, one_mul, add_zero]
      linarith
    have hsum_hi1 : (∑ j ∈ S_hi, f j) ≤
        ((8 * C_p * ((128 : ℝ) ^ (m₀ + 1))) / (ρ ^ 4)) *
          ∑ j ∈ S_hi, a_seq (dOf j) := by
      refine (Finset.sum_le_sum fun j hj ↦ (hd_props j hj).2).trans_eq ?_
      rw [← Finset.mul_sum]
    refine hsum_hi1.trans ?_
    have hm := mul_le_mul_of_nonneg_left (hsum_a.trans ha0_le)
      (div_nonneg (by positivity : 0 ≤ 8 * C_p * ((128 : ℝ) ^ (m₀ + 1)))
        (pow_nonneg hρ.le 4))
    refine hm.trans_eq ?_
    rw [pow_succ]
    ring
  linarith [show ((16 / 15 : ℝ) * (((2 : ℝ) ^ m₀) ^ 4)) / (ρ ^ 4) +
      (8 * C_p * ((128 : ℝ) ^ m₀)) / (ρ ^ 4) =
    ((16 / 15 : ℝ) * (((2 : ℝ) ^ m₀) ^ 4) + 8 * C_p * ((128 : ℝ) ^ m₀)) /
      (ρ ^ 4) by ring]

/-- **`NSGR3` (`polylogShellCount_achieves_quartic_fading`).**
    Polylogarithmic clean-shell count bound (`§15.3`): for `0 ≤ θ < 1`, `1 ≤ x`, and
    `4 * Real.log x ≤ (1 - θ) * (N_sh : ℝ)`, `θ ^ N_sh ≤ 1 / x ^ 4`. -/
theorem polylogShellCount_achieves_quartic_fading {θ x : ℝ} {N_sh : ℕ}
    (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1) (hx : 1 ≤ x)
    (hN : 4 * Real.log x ≤ (1 - θ) * (N_sh : ℝ)) :
    θ ^ N_sh ≤ 1 / (x ^ 4) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hθ_exp : θ ≤ Real.exp (-(1 - θ)) := by
    have h := Real.add_one_le_exp (-(1 - θ))
    linarith
  have hpow : θ ^ N_sh ≤ Real.exp (-(N_sh : ℝ) * (1 - θ)) := by
    refine (pow_le_pow_left₀ hθ0 hθ_exp N_sh).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  refine hpow.trans ?_
  have hexp_le : Real.exp (-(N_sh : ℝ) * (1 - θ)) ≤ Real.exp (-(4 * Real.log x)) :=
    Real.exp_le_exp.mpr (by linarith)
  refine hexp_le.trans_eq ?_
  have h4 : Real.exp (4 * Real.log x) = x ^ 4 := by
    have hnat : (4 : ℝ) * Real.log x = ((4 : ℕ) : ℝ) * Real.log x := by norm_num
    rw [hnat, Real.exp_nat_mul, Real.exp_log hx_pos]
  rw [Real.exp_neg, h4, one_div]

/-!
## Section 4 (`NSGR4`): Tower Transfer of Radius-`R` `ballCondExpect` Centering and Quartic
   Sub-Event Reduction of the UV-Window Exponential Moment
-/

/-- **`NSGR4` (`annulusCondCentred_le_of_radiusR_cleanEvent`).**
    Transfers a clean-event bound `|ballCondExpect R (ψ 0) - fieldMean ψ| ≤ ε_R` at the single
    inner radius `R` (`1 ≤ R`) to `annulusCondCentred` across all `R` radii `R + j` (`j < R`)
    via `ballCondExpect_tower`. -/
theorem annulusCondCentred_le_of_radiusR_cleanEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ : Continuous (ψ 0)) {B_ψ ε_R : ℝ}
    (hB : ∀ U : Link4D (cube4 M) → G, |ψ 0 U| ≤ B_ψ)
    (hε_nn : 0 ≤ ε_R)
    {G_clean : Set (Link4D (cube4 M) → G)} (hG : MeasurableSet G_clean)
    (hclean : ∀ U ∈ G_clean,
      |ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ| ≤ ε_R)
    (W : Link4D (cube4 M) → G) :
    |annulusCondCentred G s β M R ψ 0 W| ≤
      ε_R + (2 * B_ψ / (R : ℝ)) *
        ∑ j : Fin R, ballCondExpect G s β M (R + j.1) 0
          ((G_clean)ᶜ.indicator fun _ ↦ (1 : ℝ)) W := by
  let f : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ
  have hf_c : Continuous f :=
    ((continuous_ballCondExpect G hs β M R 0 hψ).2).sub continuous_const
  have hm_bd : |fieldMean s β (cube4 M) ψ| ≤ B_ψ := by
    unfold fieldMean
    have hprob : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
      unfold linkHaar4D; infer_instance
    have hwB : Continuous (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ) :=
      continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
    have hint_w : Integrable (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ)
        (linkHaar4D G (cube4 M)) :=
      hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s β U * ψ 0 U) (linkHaar4D G (cube4 M)) :=
      (hwB.mul hψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ := wilsonPartition4D_pos G hs β (cube4 M)
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    have hn := MeasureTheory.norm_integral_le_integral_norm
      (f := fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * ψ 0 U)
      (μ := linkHaar4D G (cube4 M))
    rw [Real.norm_eq_abs] at hn
    refine hn.trans ((MeasureTheory.integral_mono hint_f.norm (hint_w.const_mul B_ψ)
      fun U ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB U) (wilsonBoltzmann4D_pos s β U).le
    · rw [MeasureTheory.integral_const_mul]; rfl
  have hf_pt : ∀ U : Link4D (cube4 M) → G,
      |f U| ≤ ε_R + 2 * B_ψ * (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hU : U ∈ G_clean
    · have hnot : U ∉ (G_clean)ᶜ := fun hc ↦ hc hU
      rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact hclean U hU
    · have hmem : U ∈ (G_clean)ᶜ := hU
      rw [Set.indicator_of_mem hmem, mul_one]
      have hb1 := ballCondExpect_abs_le_of_abs_le G hs β (ρ := R) 0 hψ hB U
      have htri : |f U| ≤ |ballCondExpect G s β M R 0 (ψ 0) U| +
          |fieldMean s β (cube4 M) ψ| := abs_sub _ _
      linarith
  have hj_bd : ∀ j : Fin R,
      |ballCondExpect G s β M (R + j.1) 0 (ψ 0) W - fieldMean s β (cube4 M) ψ| ≤
        ε_R + 2 * B_ψ * ballCondExpect G s β M (R + j.1) 0
          ((G_clean)ᶜ.indicator fun _ ↦ (1 : ℝ)) W := fun j ↦ by
    have hconst : ballCondExpect G s β M (R + j.1) 0
        (fun _ ↦ fieldMean s β (cube4 M) ψ) W = fieldMean s β (cube4 M) ψ := by
      unfold ballCondExpect
      have hp : (fun u_in : Subtype (ballLinkPred M (R + j.1) 0) → G ↦
          wilsonBoltzmann4D s β (patchBallLinks M (R + j.1) 0 u_in W) *
            fieldMean s β (cube4 M) ψ) =
          fun u_in ↦ fieldMean s β (cube4 M) ψ *
            wilsonBoltzmann4D s β (patchBallLinks M (R + j.1) 0 u_in W) := by
        funext u_in; ring
      rw [hp, MeasureTheory.integral_const_mul]
      change (fieldMean s β (cube4 M) ψ *
          ballCondPartition G s β M (R + j.1) 0 W) /
        ballCondPartition G s β M (R + j.1) 0 W = _
      exact mul_div_cancel_right₀ _ (ballCondPartition_pos G hs β M (R + j.1) 0 W).ne'
    have htow : ballCondExpect G s β M (R + j.1) 0 f W =
        ballCondExpect G s β M (R + j.1) 0 (ψ 0) W - fieldMean s β (cube4 M) ψ := by
      dsimp only [f]
      rw [ballCondExpect_sub G hs β 0
          (continuous_ballCondExpect G hs β M R 0 hψ).2 continuous_const W,
        ballCondExpect_tower G hs β (Nat.le_add_right R j.1) 0 hψ W, hconst]
    rw [← htow]
    let r := R + j.1
    have hprob : IsProbabilityMeasure (ballLinkHaar G M r 0) := by
      unfold ballLinkHaar; infer_instance
    have hpatch_c : Continuous
        (fun u_in : Subtype (ballLinkPred M r 0) → G ↦ patchBallLinks M r 0 u_in W) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M r 0 e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r 0))
      · simp only [he, ↓reduceDIte]; exact continuous_const
    have hw_c : Continuous (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W)) :=
      (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp hpatch_c
    have hint_w : Integrable (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W)) (ballLinkHaar G M r 0) :=
      hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_wf : Integrable (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          f (patchBallLinks M r 0 u_in W)) (ballLinkHaar G M r 0) :=
      (hw_c.mul (hf_c.comp hpatch_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let S_sub : Set (Subtype (ballLinkPred M r 0) → G) :=
      (fun u_in ↦ patchBallLinks M r 0 u_in W) ⁻¹' (G_clean)ᶜ
    have hS_m : MeasurableSet S_sub := hG.compl.preimage hpatch_c.measurable
    have hint_ind : Integrable (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W))
        (ballLinkHaar G M r 0) := by
      have heq : (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
            wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
              (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W)) =
          S_sub.indicator (fun u_in ↦
            wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W)) := by
        funext u_in
        by_cases h : u_in ∈ S_sub
        · have h' : patchBallLinks M r 0 u_in W ∈ (G_clean)ᶜ := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h', mul_one]
        · have h' : patchBallLinks M r 0 u_in W ∉ (G_clean)ᶜ := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
      rw [heq]
      exact hint_w.indicator hS_m
    have hZp := ballCondPartition_pos G hs β M r 0 W
    unfold ballCondExpect
    rw [abs_div, abs_of_pos hZp]
    have hrhs : ε_R + 2 * B_ψ *
          ((∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
              (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W)
              ∂(ballLinkHaar G M r 0)) / ballCondPartition G s β M r 0 W) =
        (ε_R * ballCondPartition G s β M r 0 W +
          (2 * B_ψ) * ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
            (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W)
            ∂(ballLinkHaar G M r 0)) / ballCondPartition G s β M r 0 W := by
      field_simp [hZp.ne']
    rw [hrhs]
    refine div_le_div_of_nonneg_right ?_ hZp.le
    have hn := MeasureTheory.norm_integral_le_integral_norm
      (f := fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
          f (patchBallLinks M r 0 u_in W))
      (μ := ballLinkHaar G M r 0)
    rw [Real.norm_eq_abs] at hn
    refine hn.trans ?_
    have hint_rhs : Integrable (fun u_in : Subtype (ballLinkPred M r 0) → G ↦
        ε_R * wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) +
          (2 * B_ψ) * (wilsonBoltzmann4D s β (patchBallLinks M r 0 u_in W) *
            (G_clean)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M r 0 u_in W)))
        (ballLinkHaar G M r 0) :=
      (hint_w.const_mul ε_R).add (hint_ind.const_mul (2 * B_ψ))
    have hmono := MeasureTheory.integral_mono hint_wf.norm hint_rhs fun u_in ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (wilsonBoltzmann4D_pos s β (patchBallLinks M r 0 u_in W))]
      have hm := mul_le_mul_of_nonneg_left
        (hf_pt (patchBallLinks M r 0 u_in W))
        (wilsonBoltzmann4D_pos s β (patchBallLinks M r 0 u_in W)).le
      linarith
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_add (hint_w.const_mul ε_R) (hint_ind.const_mul (2 * B_ψ)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold annulusCondCentred
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
  have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin R))).trans
    (Finset.sum_le_sum fun j _ ↦ hj_bd j)
  have hm := mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hR_pos).le
  refine hm.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hR_pos.ne']

/-- **`NSGR4` (`annulusCondCentred_le_quartic_on_subEvent`).**
    Whenever `|ballCondExpect (R + j) (ψ z₀) U - fieldMean ψ| ≤ C_ball / (R + j)^4` holds for
    each `j : Fin R` (`1 ≤ R`) on a sub-event `G_sub`, every `U ∈ G_sub` satisfies
    `|annulusCondCentred G s β M R ψ z₀ U| ≤ C_ball / R^4`. -/
theorem annulusCondCentred_le_quartic_on_subEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (z₀ : Site4D (cube4 M)) {C_ball : ℝ} (hC : 0 ≤ C_ball)
    {G_sub : Set (Link4D (cube4 M) → G)}
    (hball : ∀ U ∈ G_sub, ∀ j : Fin R,
      |ballCondExpect G s β M (R + j.1) z₀ (ψ z₀) U - fieldMean s β (cube4 M) ψ| ≤
        C_ball / (((R + j.1 : ℕ) : ℝ) ^ 4))
    {U : Link4D (cube4 M) → G} (hU : U ∈ G_sub) :
    |annulusCondCentred G s β M R ψ z₀ U| ≤ C_ball / ((R : ℝ) ^ 4) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_le : ∀ j : Fin R,
      |ballCondExpect G s β M (R + j.1) z₀ (ψ z₀) U - fieldMean s β (cube4 M) ψ| ≤
        C_ball / ((R : ℝ) ^ 4) := fun j ↦ by
    refine (hball U hU j).trans ?_
    have hge : (R : ℝ) ≤ ((R + j.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right R j.1
    exact div_le_div_of_nonneg_left hC (pow_pos hR_pos 4) (pow_le_pow_left₀ hR_pos.le hge 4)
  unfold annulusCondCentred
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
  have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin R))).trans
    (Finset.sum_le_sum fun j _ ↦ hj_le j)
  refine (mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hR_pos).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hR_pos.ne']

/-- **`NSGR4` (`ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent`).**
    Exact quartic sub-event reduction of the `SCHF3c`/`RBSH4` UV-window exponential moment:
    whenever `|annulusCondCentred U| ≤ C_ball / R^4` on `G_sub` (`G_sub ⊆ G_span`, or
    `G_span ∩ G_sub` vs `G_span \ G_sub`) and `|ψ z₀ U| ≤ B_ψ`, choosing
    `C_ball ≤ c_R * C_ann₀` gives
    `ymExpect4D (G_span.indicator (exp ((c_R * C_ann₀)⁻¹ * R^4 * |annulusCondCentred|))) ≤
      Real.exp 1 + ymExpect4D ((G_span \ G_sub).indicator 1) *
        Real.exp (((c_R * C_ann₀)⁻¹ * R^4) * (2 * B_ψ))`
    (which collapses to `≤ Real.exp 1 ≤ 3 ≤ 12` when `G_span ⊆ G_sub`). -/
theorem ymExpect4D_spanningCutSet_subexp_mgf_of_quartic_subEvent
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ}
    (hψ_all : ∀ z, Continuous (ψ z)) (z₀ : Site4D (cube4 M))
    {B_ψ C_ball c_R C_ann₀ : ℝ}
    (hB : ∀ U : Link4D (cube4 M) → G, |ψ z₀ U| ≤ B_ψ)
    (hB0 : ∀ U : Link4D (cube4 M) → G, |ψ 0 U| ≤ B_ψ)
    (hcR : 0 < c_R) (hCann : 1 ≤ C_ann₀)
    (hC_le : C_ball ≤ c_R * C_ann₀)
    {G_span G_sub : Set (Link4D (cube4 M) → G)}
    (hGspan : MeasurableSet G_span) (hGsub : MeasurableSet G_sub)
    (hquart : ∀ U ∈ G_span ∩ G_sub,
      |annulusCondCentred G s β M R ψ z₀ U| ≤ C_ball / ((R : ℝ) ^ 4)) :
    ymExpect4D G s β (cube4 M)
        (G_span.indicator fun U ↦
          Real.exp (((c_R * C_ann₀)⁻¹ * ((R : ℝ) ^ 4)) *
            |annulusCondCentred G s β M R ψ z₀ U|)) ≤
      Real.exp 1 +
        ymExpect4D G s β (cube4 M) ((G_span \ G_sub).indicator fun _ ↦ (1 : ℝ)) *
          Real.exp (((c_R * C_ann₀)⁻¹ * ((R : ℝ) ^ 4)) * (2 * B_ψ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcC_pos : 0 < c_R * C_ann₀ := mul_pos hcR (by linarith)
  have hm_bd : |fieldMean s β (cube4 M) ψ| ≤ B_ψ := by
    unfold fieldMean
    have hprob : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
      unfold linkHaar4D; infer_instance
    have hwB : Continuous (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ) :=
      continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
    have hint_w : Integrable (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ)
        (linkHaar4D G (cube4 M)) :=
      hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_f : Integrable (fun U : Link4D (cube4 M) → G ↦
        wilsonBoltzmann4D s β U * ψ 0 U) (linkHaar4D G (cube4 M)) :=
      (hwB.mul (hψ_all 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hZ := wilsonPartition4D_pos G hs β (cube4 M)
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    have hn := MeasureTheory.norm_integral_le_integral_norm
      (f := fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s β U * ψ 0 U)
      (μ := linkHaar4D G (cube4 M))
    rw [Real.norm_eq_abs] at hn
    refine hn.trans ((MeasureTheory.integral_mono hint_f.norm (hint_w.const_mul B_ψ)
      fun U ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB0 U) (wilsonBoltzmann4D_pos s β U).le
    · rw [MeasureTheory.integral_const_mul]; rfl
  have hann_2B : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R ψ z₀ U| ≤ 2 * B_ψ := fun U ↦ by
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    have hj_2B : ∀ j : Fin R,
        |ballCondExpect G s β M (R + j.1) z₀ (ψ z₀) U - fieldMean s β (cube4 M) ψ| ≤
          2 * B_ψ := fun j ↦ by
      have hb1 := ballCondExpect_abs_le_of_abs_le G hs β (ρ := R + j.1) z₀
        (hψ_all z₀) hB U
      exact (abs_sub _ _).trans (by linarith)
    have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin R))).trans
      (Finset.sum_le_sum fun j _ ↦ hj_2B j)
    refine (mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hR_pos).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hR_pos.ne']
  let E_obs : (Link4D (cube4 M) → G) → ℝ := fun U ↦
    Real.exp (((c_R * C_ann₀)⁻¹ * ((R : ℝ) ^ 4)) *
      |annulusCondCentred G s β M R ψ z₀ U|)
  have hE_c : Continuous E_obs :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_annulusCondCentred G hs β hψ_all z₀).abs))
  set K_big : ℝ := Real.exp (((c_R * C_ann₀)⁻¹ * ((R : ℝ) ^ 4)) * (2 * B_ψ))
  have hpt : ∀ U : Link4D (cube4 M) → G,
      G_span.indicator E_obs U ≤
        Real.exp 1 + K_big * (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hsp : U ∈ G_span
    · rw [Set.indicator_of_mem hsp]
      by_cases hsb : U ∈ G_sub
      · have hnot : U ∉ G_span \ G_sub := fun hd ↦ hd.2 hsb
        rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
        dsimp only [E_obs]
        refine Real.exp_le_exp.mpr ?_
        have hq := hquart U ⟨hsp, hsb⟩
        have hm := mul_le_mul_of_nonneg_left hq
          (mul_nonneg (inv_nonneg.mpr hcC_pos.le) (pow_nonneg hR_pos.le 4))
        refine hm.trans ?_
        have hrew : ((c_R * C_ann₀)⁻¹ * ((R : ℝ) ^ 4)) * (C_ball / ((R : ℝ) ^ 4)) =
            C_ball / (c_R * C_ann₀) := by
          field_simp [hcC_pos.ne', (pow_pos hR_pos 4).ne']
        rw [hrew, div_le_one hcC_pos]
        exact hC_le
      · have hmem : U ∈ G_span \ G_sub := ⟨hsp, hsb⟩
        rw [Set.indicator_of_mem hmem, mul_one]
        have hle_K : E_obs U ≤ K_big := by
          dsimp only [E_obs, K_big]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hann_2B U)
            (mul_nonneg (inv_nonneg.mpr hcC_pos.le) (pow_nonneg hR_pos.le 4)))
        linarith [Real.exp_pos (1 : ℝ)]
    · have hnot : U ∉ G_span \ G_sub := fun hd ↦ hsp hd.1
      rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact (Real.exp_pos 1).le
  have hprob : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hwB : Continuous (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hint_w : Integrable (wilsonBoltzmann4D s β : (Link4D (cube4 M) → G) → ℝ)
      (linkHaar4D G (cube4 M)) :=
    hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * G_span.indicator E_obs U) (linkHaar4D G (cube4 M)) := by
    have heq : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D s β U * G_span.indicator E_obs U) =
        G_span.indicator (fun U ↦ wilsonBoltzmann4D s β U * E_obs U) := by
      funext U
      by_cases h : U ∈ G_span
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact ((hwB.mul hE_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hGspan
  have hint_diff : Integrable (fun U : Link4D (cube4 M) → G ↦
      wilsonBoltzmann4D s β U * (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    have heq : (fun U : Link4D (cube4 M) → G ↦
          wilsonBoltzmann4D s β U * (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U) =
        (G_span \ G_sub).indicator (wilsonBoltzmann4D s β) := by
      funext U
      by_cases h : U ∈ G_span \ G_sub
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact hint_w.indicator (hGspan.diff hGsub)
  have hZ := wilsonPartition4D_pos G hs β (cube4 M)
  unfold ymExpect4D
  have hrhs_eq : Real.exp 1 +
        ((∫ U, wilsonBoltzmann4D s β U *
            (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U
            ∂(linkHaar4D G (cube4 M))) / wilsonPartition4D G s β (cube4 M)) * K_big =
      (Real.exp 1 * wilsonPartition4D G s β (cube4 M) +
        K_big * ∫ U, wilsonBoltzmann4D s β U *
          (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G (cube4 M))) / wilsonPartition4D G s β (cube4 M) := by
    field_simp [hZ.ne']
  rw [hrhs_eq]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have hint_rhs : Integrable (fun U : Link4D (cube4 M) → G ↦
      Real.exp 1 * wilsonBoltzmann4D s β U +
        K_big * (wilsonBoltzmann4D s β U *
          (G_span \ G_sub).indicator (fun _ ↦ (1 : ℝ)) U))
      (linkHaar4D G (cube4 M)) :=
    (hint_w.const_mul (Real.exp 1)).add (hint_diff.const_mul K_big)
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs fun U ↦ by
    dsimp only
    have hm := mul_le_mul_of_nonneg_left (hpt U) (wilsonBoltzmann4D_pos s β U).le
    linarith
  refine hmono.trans_eq ?_
  rw [MeasureTheory.integral_add (hint_w.const_mul (Real.exp 1))
      (hint_diff.const_mul K_big),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rfl

end

end Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
