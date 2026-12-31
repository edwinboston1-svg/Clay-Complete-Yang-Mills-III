/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Arity-`2` Two-Pyramid Factorization, `16^m`-Free `L^4` Good-Event Mandatory-Cover Coarse
# Transfer (`AF-1`), Fixed-Octave Running-Coupling & `16^r` Scale Weld (`URS-1`), and 4D Lattice
# Self-Dual Hofstadter–Zeeman Instability
# (`Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D`, `MCTP1`–`MCTP5`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 61, rows `MCTP1`–`MCTP5` (staked strictly prior to code at `07b156c89c`).

Pairs directly with `QuotientUrsell4AndMovingOctaveAFWeld4D` (`QUAF1`–`QUAF4`) and
`BoxAxialCoarseTwoPointAndFourCycleMatch4D` (`AF-2` + `URS-2`):
1. **`MCTP1` (`iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect`):**
   Exact zero-error arity-`2` two-pyramid factorization of `iterCoarseSiteCorr ... 2 x` into
   `jointTrajExpect` of `pyrCondExpect ... (z 0) * pyrCondExpect ... (z 1)` across ALL `r : ℕ`
   whenever `2 * R + 3 ≤ torusInfDist M_c (z 0) (z 1)`.
2. **`MCTP2` (`abs_pair_diff_le_L4_good_and_bad`, `jointTrajExpect_pair_L4_goodEvent_le`,
   `coupledCoarseDensity_twoPoint_transfer_le` — `AF-1`):**
   `MemLp`-free 3-square polynomial `L^4` good-event + Cauchy–Schwarz bound (`0` `L^8` needed for
   arity `2`!) combined with `USCC2a` Mandatory-Cover coarse transfer (`0` `M_c^4`, `0` `16^m`).
3. **`MCTP3` (`fixed_octave_twoLoop_linear_cancel_and_g_floor`,
   `canonicalCubeScale_dyadic_step_eq` — `URS-1`):**
   Proves exact cancellation of `(m - s₁) * (c₁_F * log 2)` from `faithfulTwoLoopBetaSchedule`,
   `B_hi⁻¹ ≤ |β_eff⁻¹|`, and `Z_m * 16^{-(m - s₁)} = Z_{s₁}` on `canonicalCubeScale`.
4. **`MCTP4` (`continuum_vs_lattice_selfDual_hofstadter_zeeman_instability` — `KAT 142.3`):**
   Zero-open-hypothesis proof that continuum `a + b - 2 * max a b = -|a - b|` vanishes (`= 0`)
   at `a = b`, whereas on the 4D Wilson lattice at `θ₁ = θ₂ = π / 2`,
   `4 * (1 - cos(π / 4)) - 2 * sin(π / 2) = 2 - 2 * √2 < 0`!
5. **`MCTP5` (`iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le` — `AF-1` Master Weld):**
   End-to-end `AF-1` transfer from fine `iterCoarseSiteCorr` on `scaleBox4D r (cube4 M_c)`
   directly to `ζ^2 * dressedCoarseExpect (Φ 0 * Φ 1)` on `cube4 M_c`!

## Candor (`Law 51`)
`W = 0` on Fubini/DLR conditional expectation, polynomial Young/Cauchy–Schwarz inequalities,
two-loop logarithmic schedule algebra, and trigonometric identities.
Per `Reading Log §§62.62–62.74`, `(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and `CLAY_STATEMENT_4D`
remain `OPEN`. The four-dimensional continuum Yang–Mills mass gap is not proved.
No proof hole, no custom postulate, no kernel-bypass evaluator, zero direct `Mathlib.*` imports.

## What this file does not prove
* `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
* The transfer bounds are conditional, and the file discharges none of their hypotheses.
  `iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le` takes 25: `hs`, `hφ_cont`, `hsep`,
  `hφ_loc`, `hΦ_loc_cont`, `hR_cont`, `hE_cont`, `hz_pos`, `hwrap_nn`, `hl1_nn`, `hl1_half`,
  `hB_nn`, `hdens`, `hR_bd`, `hE_l1`, `hΦ_cont`, `hΦ_bd`, `hG_meas`, `hM4`, `hε`, `hp`, `hg4`,
  `hψ4`, `hgood`, `hp_le`.
* `coupledCoarseDensity_twoPoint_transfer_le` takes `hs`, `hΦ_loc_cont`, `hR_cont`, `hE_cont`,
  `hz_pos`, `hwrap_nn`, `hl1_nn`, `hl1_half`, `hB_nn`, `hdens`, `hR_bd`, `hE_l1`, `hΦ_cont`,
  `hΦ_bd`; `jointTrajExpect_pair_L4_goodEvent_le` takes `hs`, `hg_cont`, `hψ_cont`, `hG_meas`,
  `hM4`, `hε`, `hp`, `hg4`, `hψ4`, `hgood`, `hp_le`;
  `iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect` takes `hs`, `hφ_cont`, `hsep`,
  `hφ_loc`; `abs_pair_diff_le_L4_good_and_bad` takes `hM`, `hε`, `hq`.
* `fixed_octave_twoLoop_linear_cancel_and_g_floor` (`hsm`) and
  `canonicalCubeScale_dyadic_step_eq` (`hℓ`, `hsm`) are arithmetic of the two-loop schedule, and
  `continuum_vs_lattice_selfDual_hofstadter_zeeman_instability` is three statements about real
  numbers: none of the three says anything of the measure of the lattice theory.
-/

set_option autoImplicit false

namespace Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.DressedBlockedTheory4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVSourceCarryingCumulantAndCoarseBox4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.UVCompositeOperatorLocalization4D

noncomputable section

/-! ## Section 1 (`MCTP1`): Exact Arity-`2` Two-Pyramid Factorization of `iterCoarseSiteCorr` -/

/-- **`MCTP1` (`iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect`):**
    Exact zero-error arity-`2` two-pyramid factorization across ALL `r : ℕ`: whenever `φ` is
    continuous and `R`-pyramid-localized around `z i := coarseProjSite r (σ_x i)` with
    `2 * R + 3 ≤ torusInfDist M_c (z 0) (z 1)`, `iterCoarseSiteCorr ... 2 x` equals the
    `jointTrajExpect` of the product of the two single-pyramid conditional expectations. -/
theorem iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ a : ℝ)
    {M_c r R : ℕ} [NeZero M_c]
    (φ : Site4D (scaleBox4D r (cube4 M_c)) → (Link4D (scaleBox4D r (cube4 M_c)) → G) → ℝ)
    (hφ_cont : ∀ y, Continuous (φ y))
    (x : SpacetimeN 2)
    (hsep : 2 * R + 3 ≤
      torusInfDist M_c
        (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x 0)))
        (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x 1))))
    (hφ_loc : ∀ (i : Fin 2) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M_c)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M_c)),
        torusInfDist M_c
          (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)))
          (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
      φ (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)) U₁ =
        φ (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)) U₂) :
    let σ_x : Fin 2 → Site4D (scaleBox4D r (cube4 M_c)) :=
      fun i ↦ idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)
    iterCoarseSiteCorr G s aSeq β₀ (cube4 M_c) r a φ 2 x =
      jointTrajExpect G s aSeq β₀ (cube4 M_c) r
        (fun p ↦ ∏ i : Fin 2,
          pyrCondExpect G s aSeq β₀ M_c r R (coarseProjSite r (σ_x i))
            (φ (σ_x i)) p.1 p.2) := by
  intro σ_x
  set z : Fin 2 → Site4D (cube4 M_c) := fun i ↦ coarseProjSite r (σ_x i)
  have hsep_pair : ∀ i j : Fin 2, i ≠ j → R + R + 3 ≤ torusInfDist M_c (z i) (z j) := by
    have h01 : R + R + 3 ≤ torusInfDist M_c (z 0) (z 1) := by
      dsimp only [z, σ_x]; omega
    have h10 : R + R + 3 ≤ torusInfDist M_c (z 1) (z 0) := by
      rw [torusInfDist_symm]; exact h01
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h10
    · exact absurd rfl hij
  have hg_cont : Continuous (fun p : JointTrajCfg G (cube4 M_c) r ↦
      ∏ i : Fin 2, pyrCondExpect G s aSeq β₀ M_c r R (z i) (φ (σ_x i)) p.1 p.2) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_joint_pyrCondExpect G hs aSeq β₀ M_c r R (z i) (hφ_cont (σ_x i))
  have hfub := (jointTrajExpect_fubini_laws G hs aSeq β₀ (cube4 M_c) r).1 hg_cont
  rw [hfub]
  unfold iterCoarseSiteCorr
  congr 1
  funext V
  exact iterCondExpect_disjoint_pyramids_prod_eq G hs aSeq β₀ z (fun _ ↦ R) hsep_pair
    (fun i ↦ φ (σ_x i)) (fun i ↦ hφ_cont (σ_x i)) hφ_loc V

/-! ## Section 2 (`MCTP2` / `AF-1`): `MemLp`-Free `L^4` Good-Event & Mandatory-Cover Transfer -/

/-- **`MCTP2a` (`abs_pair_diff_le_L4_good_and_bad`):**
    Purely polynomial 3-square pointwise inequalities (`0 < M`, `0 ≤ ε`, `0 < q`):
    1. `|u| ≤ u ^ 4 / (4 * M ^ 3) + (3 / 4) * M`;
    2. `|a * b| ≤ (q / (4 * M ^ 2)) * (a ^ 4 + b ^ 4) + M ^ 2 / (2 * q)` and
       `(g0 * g1 - h0 * h1) ^ 2 ≤ g0 ^ 4 + g1 ^ 4 + h0 ^ 4 + h1 ^ 4`;
    3. On `{|g0 - h0| ≤ ε, |g1 - h1| ≤ ε}`, bounds `|g0 * g1 - h0 * h1|` by
       `ε * ((g1 ^ 4 / (4 * M ^ 3) + (3 / 4) * M) + (h0 ^ 4 / (4 * M ^ 3) + (3 / 4) * M))`. -/
theorem abs_pair_diff_le_L4_good_and_bad
    {M ε q : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hq : 0 < q) :
    (∀ u : ℝ, |u| ≤ u ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) ∧
    (∀ a b : ℝ, |a * b| ≤ (q / (4 * M ^ 2)) * (a ^ 4 + b ^ 4) + M ^ 2 / (2 * q)) ∧
    (∀ g0 g1 h0 h1 : ℝ,
      (g0 * g1 - h0 * h1) ^ 2 ≤ g0 ^ 4 + g1 ^ 4 + h0 ^ 4 + h1 ^ 4) ∧
    (∀ g0 g1 h0 h1 : ℝ, |g0 - h0| ≤ ε → |g1 - h1| ≤ ε →
      |g0 * g1 - h0 * h1| ≤
        ε * ((g1 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) +
          (h0 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M))) := by
  have hM3_pos : 0 < 4 * M ^ 3 := by positivity
  have hM2q_pos : 0 < 4 * M ^ 2 * q := by positivity
  have hu_le : ∀ u : ℝ, |u| ≤ u ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M := fun u ↦ by
    have hu4 : |u| ^ 4 = u ^ 4 := by
      calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
        _ = (u ^ 2) ^ 2 := by rw [sq_abs]
        _ = u ^ 4 := by ring
    have hpoly : 0 ≤ (|u| - M) ^ 2 * (|u| ^ 2 + 2 * M * |u| + 3 * M ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    have hexp : (|u| - M) ^ 2 * (|u| ^ 2 + 2 * M * |u| + 3 * M ^ 2) =
        u ^ 4 + 3 * M ^ 4 - 4 * M ^ 3 * |u| := by
      rw [← hu4]; ring
    have hdiv := div_nonneg (by linarith : 0 ≤ u ^ 4 + 3 * M ^ 4 - 4 * M ^ 3 * |u|) hM3_pos.le
    have hring : (u ^ 4 + 3 * M ^ 4 - 4 * M ^ 3 * |u|) / (4 * M ^ 3) =
        u ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M - |u| := by
      field_simp [hM.ne']
    linarith
  have hab_le : ∀ a b : ℝ,
      |a * b| ≤ (q / (4 * M ^ 2)) * (a ^ 4 + b ^ 4) + M ^ 2 / (2 * q) := fun a b ↦ by
    have hab_amgm : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have h3sq : 0 ≤ q ^ 2 * (a ^ 2 - b ^ 2) ^ 2 +
        q ^ 2 * (a ^ 2 + b ^ 2 - 2 * M ^ 2 / q) ^ 2 := by positivity
    have hexp : q ^ 2 * (a ^ 2 - b ^ 2) ^ 2 +
          q ^ 2 * (a ^ 2 + b ^ 2 - 2 * M ^ 2 / q) ^ 2 =
        2 * q ^ 2 * (a ^ 4 + b ^ 4) + 4 * M ^ 4 -
          4 * M ^ 2 * q * (a ^ 2 + b ^ 2) := by
      field_simp [hq.ne']; ring
    have hdiv := div_nonneg
      (by linarith : 0 ≤ 2 * q ^ 2 * (a ^ 4 + b ^ 4) + 4 * M ^ 4 -
        4 * M ^ 2 * q * (a ^ 2 + b ^ 2))
      (mul_pos (by norm_num : (0 : ℝ) < 2) hM2q_pos).le
    have hring : (2 * q ^ 2 * (a ^ 4 + b ^ 4) + 4 * M ^ 4 -
          4 * M ^ 2 * q * (a ^ 2 + b ^ 2)) / (2 * (4 * M ^ 2 * q)) =
        (q / (4 * M ^ 2)) * (a ^ 4 + b ^ 4) + M ^ 2 / (2 * q) - (a ^ 2 + b ^ 2) / 2 := by
      field_simp [hM.ne', hq.ne']
    linarith
  have hsq_diff : ∀ g0 g1 h0 h1 : ℝ,
      (g0 * g1 - h0 * h1) ^ 2 ≤ g0 ^ 4 + g1 ^ 4 + h0 ^ 4 + h1 ^ 4 := fun g0 g1 h0 h1 ↦ by
    have h3sq : 0 ≤ (g0 ^ 2 - g1 ^ 2) ^ 2 + (h0 ^ 2 - h1 ^ 2) ^ 2 +
        (g0 * g1 + h0 * h1) ^ 2 := by positivity
    nlinarith
  refine ⟨hu_le, hab_le, hsq_diff, fun g0 g1 h0 h1 hd0 hd1 ↦ ?_⟩
  have hid : g0 * g1 - h0 * h1 = (g0 - h0) * g1 + h0 * (g1 - h1) := by ring
  rw [hid]
  have htri := abs_add_le ((g0 - h0) * g1) (h0 * (g1 - h1))
  rw [abs_mul, abs_mul] at htri
  have m1 : |g0 - h0| * |g1| ≤ ε * (g1 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) :=
    mul_le_mul hd0 (hu_le g1) (abs_nonneg _) hε
  have m2 : |h0| * |g1 - h1| ≤ (h0 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) * ε :=
    mul_le_mul (hu_le h0) hd1 (abs_nonneg _) (by linarith [abs_nonneg h0, hu_le h0])
  have hr : ε * (g1 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) +
      (h0 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) * ε =
      ε * ((g1 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M) +
        (h0 ^ 4 / (4 * M ^ 3) + (3 / 4 : ℝ) * M)) := by ring
  linarith

private lemma integrable_mctp_of_bdd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ : JointTrajCfg G Nc r → ℝ} (hΨ_meas : AEStronglyMeasurable Ψ (jointTrajHaar4D G Nc r))
    {C : ℝ} (hΨ_bdd : ∀ p, |Ψ p| ≤ C) :
    Integrable (fun p ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * Ψ p)
      (jointTrajHaar4D G Nc r) := by
  have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
  have hdom : Integrable
      (fun p : JointTrajCfg G Nc r ↦ iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * max C 0)
      (jointTrajHaar4D G Nc r) :=
    (hB.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hdom.mono' (hB.aestronglyMeasurable.mul hΨ_meas) (Eventually.of_forall fun p ↦ ?_)
  have hw_pos := iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
  exact mul_le_mul_of_nonneg_left ((hΨ_bdd p).trans (le_max_left C 0)) hw_pos.le

private lemma jointTrajExpect_mctp_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {Ψ₁ Ψ₂ : JointTrajCfg G Nc r → ℝ}
    (h₁_meas : AEStronglyMeasurable Ψ₁ (jointTrajHaar4D G Nc r))
    (h₂_meas : AEStronglyMeasurable Ψ₂ (jointTrajHaar4D G Nc r))
    {C₁ C₂ : ℝ} (h₁_bdd : ∀ p, |Ψ₁ p| ≤ C₁) (h₂_bdd : ∀ p, |Ψ₂ p| ≤ C₂)
    (hle : ∀ p, Ψ₁ p ≤ Ψ₂ p) :
    jointTrajExpect G s aSeq β₀ Nc r Ψ₁ ≤ jointTrajExpect G s aSeq β₀ Nc r Ψ₂ := by
  unfold jointTrajExpect
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β₀ _).le
  exact integral_mono (integrable_mctp_of_bdd G hs aSeq β₀ Nc r h₁_meas h₁_bdd)
    (integrable_mctp_of_bdd G hs aSeq β₀ Nc r h₂_meas h₂_bdd) fun p ↦
      mul_le_mul_of_nonneg_left (hle p) (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2).le

private lemma jointTrajExpect_cont_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {u v : JointTrajCfg G Nc r → ℝ} (hu : Continuous u) (hv : Continuous v) :
    jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ u p + v p) =
      jointTrajExpect G s aSeq β₀ Nc r u + jointTrajExpect G s aSeq β₀ Nc r v := by
  have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
  have iu := (hB.mul hu).integrable_of_hasCompactSupport
    (μ := jointTrajHaar4D G Nc r) (HasCompactSupport.of_compactSpace _)
  have iv := (hB.mul hv).integrable_of_hasCompactSupport
    (μ := jointTrajHaar4D G Nc r) (HasCompactSupport.of_compactSpace _)
  unfold jointTrajExpect
  rw [← add_div]
  congr 1
  refine Eq.trans ?_ (integral_add iu iv)
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp only; ring)

private lemma jointTrajExpect_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (c : ℝ) (u : JointTrajCfg G Nc r → ℝ) :
    jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ c * u p) =
      c * jointTrajExpect G s aSeq β₀ Nc r u := by
  unfold jointTrajExpect
  have hpt : (fun p : JointTrajCfg G Nc r ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * (c * u p)) =
      fun p ↦ c * (iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * u p) :=
    funext fun _ ↦ by ring
  rw [hpt, integral_const_mul, mul_div_assoc]

/-- **`MCTP2b` (`jointTrajExpect_pair_L4_goodEvent_le` — `16^m`-Free `L^4` Pair Transfer):**
    Pure `L^4` (`0` `L^8`, `0` `L^∞`, `0` `16^m`) small-field event split on `jointTrajExpect`:
    given `0 < M_4`, `E[(g i)^4] ≤ M_4^4`, `E[(ψ i)^4] ≤ M_4^4`, `|g i - ψ i| ≤ ε_good` on
    `G_good`, and `E[G_goodᶜ.indicator 1] ≤ p_bad`, proves
    `|E[g 0 * g 1] - E[ψ 0 * ψ 1]| ≤ 2 * M_4 * ε_good + 2 * M_4 ^ 2 * Real.sqrt p_bad`! -/
theorem jointTrajExpect_pair_L4_goodEvent_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {g ψ : Fin 2 → JointTrajCfg G Nc r → ℝ}
    (hg_cont : ∀ i : Fin 2, Continuous (g i))
    (hψ_cont : ∀ i : Fin 2, Continuous (ψ i))
    (G_good : Set (JointTrajCfg G Nc r)) (hG_meas : MeasurableSet G_good)
    {M_4 ε_good p_bad : ℝ} (hM4 : 0 < M_4) (hε : 0 ≤ ε_good) (hp : 0 ≤ p_bad)
    (hg4 : ∀ i : Fin 2, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g i p) ^ 4) ≤ M_4 ^ 4)
    (hψ4 : ∀ i : Fin 2, jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ i p) ^ 4) ≤ M_4 ^ 4)
    (hgood : ∀ (i : Fin 2) (p : JointTrajCfg G Nc r),
      p ∈ G_good → |g i p - ψ i p| ≤ ε_good)
    (hp_le : jointTrajExpect G s aSeq β₀ Nc r
      (G_goodᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad) :
    |jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 1 p) -
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 1 p)| ≤
      2 * M_4 * ε_good + 2 * M_4 ^ 2 * Real.sqrt p_bad := by
  have hone := (jointTrajExpect_fubini_laws G hs aSeq β₀ Nc r).2.1
  have halg := abs_pair_diff_le_L4_good_and_bad hM4 hε one_pos
  let D : JointTrajCfg G Nc r → ℝ := fun p ↦ g 0 p * g 1 p - ψ 0 p * ψ 1 p
  have hD_cont : Continuous D := ((hg_cont 0).mul (hg_cont 1)).sub ((hψ_cont 0).mul (hψ_cont 1))
  obtain ⟨CD, hCD⟩ := (isCompact_range hD_cont.abs).bddAbove
  have hCD_nn : 0 ≤ max CD 0 := le_max_right CD 0
  have hB := continuous_joint_iterTrajBoltzmann G hs aSeq β₀ Nc r
  -- 1. `|E[g0 g1] - E[ψ0 ψ1]| ≤ E[|D|]`:
  have hdiff_eq : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ g 0 p * g 1 p) -
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ ψ 0 p * ψ 1 p) =
      jointTrajExpect G s aSeq β₀ Nc r D := by
    have ig := (hB.mul ((hg_cont 0).mul (hg_cont 1))).integrable_of_hasCompactSupport
      (μ := jointTrajHaar4D G Nc r) (HasCompactSupport.of_compactSpace _)
    have iψ := (hB.mul ((hψ_cont 0).mul (hψ_cont 1))).integrable_of_hasCompactSupport
      (μ := jointTrajHaar4D G Nc r) (HasCompactSupport.of_compactSpace _)
    unfold jointTrajExpect
    rw [← sub_div]
    congr 1
    refine Eq.trans (integral_sub ig iψ).symm ?_
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      simp only [Pi.mul_apply]; dsimp only [D]; ring)
  have habs_D : |jointTrajExpect G s aSeq β₀ Nc r D| ≤
      jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ |D p|) := by
    have hZ_pos := wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
    unfold jointTrajExpect
    rw [abs_div, abs_of_pos hZ_pos]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    calc |∫ p, iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * D p ∂(jointTrajHaar4D G Nc r)|
        ≤ ∫ p, |iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * D p|
            ∂(jointTrajHaar4D G Nc r) := abs_integral_le_integral_abs
      _ = ∫ p, iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2 * |D p|
            ∂(jointTrajHaar4D G Nc r) :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by
            beta_reduce
            rw [abs_mul, abs_of_pos (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2)])
  -- 2. Event split `|D p| ≤ u_good p + |D p| * ind_c p`:
  let u_good : JointTrajCfg G Nc r → ℝ := fun p ↦
    ε_good * (((g 1 p) ^ 4 / (4 * M_4 ^ 3) + (3 / 4 : ℝ) * M_4) +
      ((ψ 0 p) ^ 4 / (4 * M_4 ^ 3) + (3 / 4 : ℝ) * M_4))
  have hu_cont : Continuous u_good :=
    continuous_const.mul
      (((((hg_cont 1).pow 4).div_const _).add continuous_const).add
        ((((hψ_cont 0).pow 4).div_const _).add continuous_const))
  obtain ⟨Cu, hCu⟩ := (isCompact_range hu_cont.abs).bddAbove
  let ind_c : JointTrajCfg G Nc r → ℝ := G_goodᶜ.indicator fun _ ↦ 1
  have hind_meas : AEStronglyMeasurable ind_c (jointTrajHaar4D G Nc r) :=
    aestronglyMeasurable_const.indicator hG_meas.compl
  have hind_bdd : ∀ p, |ind_c p| ≤ 1 := fun p ↦ by
    by_cases hp_c : p ∈ G_goodᶜ <;> simp [ind_c, hp_c]
  have hu_nn : ∀ p, 0 ≤ u_good p := fun p ↦ by
    dsimp only [u_good]
    have hg1_nn : 0 ≤ (g 1 p) ^ 4 := by positivity
    have hψ0_nn : 0 ≤ (ψ 0 p) ^ 4 := by positivity
    positivity
  have hpt_split : ∀ p, |D p| ≤ u_good p + |D p| * ind_c p := fun p ↦ by
    by_cases hp_in : p ∈ G_good
    · have hnot : p ∉ G_goodᶜ := not_not.mpr hp_in
      simp only [ind_c, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact halg.2.2.2 (g 0 p) (g 1 p) (ψ 0 p) (ψ 1 p) (hgood 0 p hp_in) (hgood 1 p hp_in)
    · have hmem : p ∈ G_goodᶜ := hp_in
      simp only [ind_c, Set.indicator_of_mem hmem, mul_one]
      linarith [hu_nn p]
  have hmaj_meas : AEStronglyMeasurable
      (fun p ↦ u_good p + |D p| * ind_c p) (jointTrajHaar4D G Nc r) :=
    hu_cont.aestronglyMeasurable.add (hD_cont.abs.aestronglyMeasurable.mul hind_meas)
  have hDind_bdd : ∀ p, |(|D p| * ind_c p)| ≤ max CD 0 := fun p ↦ by
    rw [abs_mul, abs_abs]
    calc |D p| * |ind_c p|
        ≤ max CD 0 * 1 := mul_le_mul ((hCD (Set.mem_range_self p)).trans (le_max_left CD 0))
            (hind_bdd p) (abs_nonneg _) hCD_nn
      _ = max CD 0 := mul_one _
  have hmaj_bdd : ∀ p, |u_good p + |D p| * ind_c p| ≤ max Cu 0 + max CD 0 := fun p ↦ by
    have b1 : |u_good p| ≤ max Cu 0 := (hCu (Set.mem_range_self p)).trans (le_max_left Cu 0)
    have b2 : |(|D p| * ind_c p)| ≤ max CD 0 := hDind_bdd p
    linarith [abs_add_le (u_good p) (|D p| * ind_c p)]
  have hsplit_le := jointTrajExpect_mctp_mono G hs aSeq β₀ Nc r
    hD_cont.abs.aestronglyMeasurable hmaj_meas (C₁ := CD)
    (fun p ↦ by rw [abs_abs]; exact hCD (Set.mem_range_self p)) hmaj_bdd hpt_split
  have hsplit_add : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ u_good p + |D p| * ind_c p) =
      jointTrajExpect G s aSeq β₀ Nc r u_good +
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ |D p| * ind_c p) := by
    have i1 := integrable_mctp_of_bdd G hs aSeq β₀ Nc r hu_cont.aestronglyMeasurable
      (fun p ↦ hCu (Set.mem_range_self p))
    have i2 := integrable_mctp_of_bdd G hs aSeq β₀ Nc r (Ψ := fun p ↦ |D p| * ind_c p)
      (hD_cont.abs.aestronglyMeasurable.mul hind_meas) hDind_bdd
    unfold jointTrajExpect
    rw [← add_div]
    congr 1
    refine Eq.trans ?_ (integral_add i1 i2)
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by beta_reduce; ring)
  -- 3. Good-event expectation `E[u_good] ≤ 2 * M_4 * ε_good`:
  have hu_exp_le : jointTrajExpect G s aSeq β₀ Nc r u_good ≤ 2 * M_4 * ε_good := by
    have hrew : u_good = fun p ↦
        (ε_good / (4 * M_4 ^ 3)) * ((g 1 p) ^ 4 + (ψ 0 p) ^ 4) +
          ((3 / 2 : ℝ) * M_4 * ε_good) * (1 : ℝ) := by
      funext p; dsimp only [u_good]; ring
    have hc1 : Continuous (fun p : JointTrajCfg G Nc r ↦ (g 1 p) ^ 4) := (hg_cont 1).pow 4
    have hc2 : Continuous (fun p : JointTrajCfg G Nc r ↦ (ψ 0 p) ^ 4) := (hψ_cont 0).pow 4
    have hc12 : Continuous (fun p : JointTrajCfg G Nc r ↦ (g 1 p) ^ 4 + (ψ 0 p) ^ 4) :=
      hc1.add hc2
    rw [hrew,
      jointTrajExpect_cont_add G hs aSeq β₀ Nc r
        (u := fun p ↦ (ε_good / (4 * M_4 ^ 3)) * ((g 1 p) ^ 4 + (ψ 0 p) ^ 4))
        (v := fun _ ↦ ((3 / 2 : ℝ) * M_4 * ε_good) * (1 : ℝ))
        (continuous_const.mul hc12) continuous_const,
      jointTrajExpect_const_mul, jointTrajExpect_const_mul,
      jointTrajExpect_cont_add G hs aSeq β₀ Nc r
        (u := fun p ↦ (g 1 p) ^ 4) (v := fun p ↦ (ψ 0 p) ^ 4) hc1 hc2, hone]
    have hsum4 : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g 1 p) ^ 4) +
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ 0 p) ^ 4) ≤ 2 * M_4 ^ 4 := by
      linarith [hg4 1, hψ4 0]
    have hmul := mul_le_mul_of_nonneg_left hsum4
      (div_nonneg hε (by positivity : 0 ≤ 4 * M_4 ^ 3))
    have hsimp : (ε_good / (4 * M_4 ^ 3)) * (2 * M_4 ^ 4) +
        (3 / 2 : ℝ) * M_4 * ε_good * 1 = 2 * M_4 * ε_good := by
      have h1 : (ε_good / (4 * M_4 ^ 3)) * (2 * M_4 ^ 4) = ε_good * M_4 / 2 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
        ring
      rw [h1]
      ring
    linarith
  -- 4. Bad-event Cauchy–Schwarz `E[|D| * ind_c] ≤ 2 * M_4^2 * √p_bad`:
  have hbad_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ |D p| * ind_c p) ≤
      2 * M_4 ^ 2 * Real.sqrt p_bad := by
    have hcs := jointTrajExpect_mul_sq_le G hs aSeq β₀ Nc r
      hD_cont.abs.aestronglyMeasurable hind_meas (Cf := CD)
      (fun p ↦ by rw [abs_abs]; exact hCD (Set.mem_range_self p)) hind_bdd
    have hind_sq : (fun p ↦ (ind_c p) ^ 2) = ind_c := by
      funext p; by_cases hp_c : p ∈ G_goodᶜ <;> simp [ind_c, hp_c]
    have hD_sq : (fun p ↦ |D p| ^ 2) = fun p ↦ (D p) ^ 2 := funext fun p ↦ sq_abs (D p)
    rw [hD_sq, hind_sq] at hcs
    let maj4 : JointTrajCfg G Nc r → ℝ :=
      fun p ↦ (g 0 p) ^ 4 + (g 1 p) ^ 4 + (ψ 0 p) ^ 4 + (ψ 1 p) ^ 4
    have hmaj4_cont : Continuous maj4 :=
      ((((hg_cont 0).pow 4).add ((hg_cont 1).pow 4)).add ((hψ_cont 0).pow 4)).add
        ((hψ_cont 1).pow 4)
    obtain ⟨CD2, hCD2⟩ := (isCompact_range (hD_cont.pow 2).abs).bddAbove
    obtain ⟨Cm4, hCm4⟩ := (isCompact_range hmaj4_cont.abs).bddAbove
    have hD2_mono := jointTrajExpect_mctp_mono G hs aSeq β₀ Nc r
      (Ψ₁ := fun p ↦ (D p) ^ 2) (Ψ₂ := maj4)
      (hD_cont.pow 2).aestronglyMeasurable hmaj4_cont.aestronglyMeasurable
      (fun p ↦ hCD2 (Set.mem_range_self p)) (fun p ↦ hCm4 (Set.mem_range_self p))
      (fun p ↦ halg.2.2.1 (g 0 p) (g 1 p) (ψ 0 p) (ψ 1 p))
    have hmaj4_eq : jointTrajExpect G s aSeq β₀ Nc r maj4 =
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g 0 p) ^ 4) +
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (g 1 p) ^ 4) +
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ 0 p) ^ 4) +
        jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (ψ 1 p) ^ 4) := by
      dsimp only [maj4]
      have hk0 : Continuous (fun p : JointTrajCfg G Nc r ↦ (g 0 p) ^ 4) := (hg_cont 0).pow 4
      have hk1 : Continuous (fun p : JointTrajCfg G Nc r ↦ (g 1 p) ^ 4) := (hg_cont 1).pow 4
      have hk2 : Continuous (fun p : JointTrajCfg G Nc r ↦ (ψ 0 p) ^ 4) := (hψ_cont 0).pow 4
      have hk3 : Continuous (fun p : JointTrajCfg G Nc r ↦ (ψ 1 p) ^ 4) := (hψ_cont 1).pow 4
      have hk01 : Continuous (fun p : JointTrajCfg G Nc r ↦ (g 0 p) ^ 4 + (g 1 p) ^ 4) :=
        hk0.add hk1
      have hk012 : Continuous
          (fun p : JointTrajCfg G Nc r ↦ (g 0 p) ^ 4 + (g 1 p) ^ 4 + (ψ 0 p) ^ 4) :=
        hk01.add hk2
      rw [jointTrajExpect_cont_add G hs aSeq β₀ Nc r
          (u := fun p ↦ (g 0 p) ^ 4 + (g 1 p) ^ 4 + (ψ 0 p) ^ 4) (v := fun p ↦ (ψ 1 p) ^ 4)
          hk012 hk3,
        jointTrajExpect_cont_add G hs aSeq β₀ Nc r
          (u := fun p ↦ (g 0 p) ^ 4 + (g 1 p) ^ 4) (v := fun p ↦ (ψ 0 p) ^ 4) hk01 hk2,
        jointTrajExpect_cont_add G hs aSeq β₀ Nc r
          (u := fun p ↦ (g 0 p) ^ 4) (v := fun p ↦ (g 1 p) ^ 4) hk0 hk1]
    have hD2_le : jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ (D p) ^ 2) ≤ 4 * M_4 ^ 4 := by
      linarith [hD2_mono, hmaj4_eq, hg4 0, hg4 1, hψ4 0, hψ4 1]
    have hind_nn : 0 ≤ jointTrajExpect G s aSeq β₀ Nc r ind_c := by
      unfold jointTrajExpect
      refine div_nonneg (integral_nonneg fun p ↦ mul_nonneg
        (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r p.1 p.2).le ?_)
        (wilsonPartition4D_pos G hs β₀ _).le
      by_cases hp_c : p ∈ G_goodᶜ <;> simp [ind_c, hp_c]
    have hprod_le : (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ |D p| * ind_c p)) ^ 2 ≤
        (2 * M_4 ^ 2 * Real.sqrt p_bad) ^ 2 := by
      calc (jointTrajExpect G s aSeq β₀ Nc r (fun p ↦ |D p| * ind_c p)) ^ 2
          ≤ (4 * M_4 ^ 4) * p_bad :=
            hcs.trans (mul_le_mul hD2_le hp_le hind_nn (by positivity))
        _ = 4 * M_4 ^ 4 * (Real.sqrt p_bad) ^ 2 := by rw [Real.sq_sqrt hp]
        _ = (2 * M_4 ^ 2 * Real.sqrt p_bad) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hprod_le (by positivity)).2
  rw [hdiff_eq]
  linarith [habs_D, hsplit_le, hsplit_add, hu_exp_le, hbad_le]

/-- **`MCTP2c` (`coupledCoarseDensity_twoPoint_transfer_le` — `AF-1` Coarse Transfer):**
    Arity-`2` specialization of `USCC2a.1`
    (`coupledCoarseDensity_expect_and_cumulant4_transfer_le`):
    transfers `ζ^2 * iterCoarseExpect (Φ 0 * Φ 1)` across a Mandatory-Cover coupled-`L¹` coarse
    decomposition to `ζ^2 * dressedCoarseExpect (Φ 0 * Φ 1)` within `ζ^2 * ε_tr * B_obs^2`
    with **zero `M_c⁴` coarse-volume penalty**! -/
theorem coupledCoarseDensity_twoPoint_transfer_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ β_eff c_rect ζ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r r₀ : ℕ)
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc_cont : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D Nc → G) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 B_obs : ℝ} (hz_pos : 0 < z_vac)
    (hwrap_nn : 0 ≤ η_wrap) (hl1_nn : 0 ≤ η_l1) (hl1_half : η_l1 ≤ 1 / 2)
    (hB_nn : 0 ≤ B_obs)
    (hdens : ∀ V : Link4D Nc → G,
      iterStapledBoltzmann4D G s aSeq β₀ Nc r V =
        z_vac * dressedBoltzmann4D s β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V : Link4D Nc → G, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D G Nc)) ≤
      η_l1 * (z_vac * dressedPartition4D G s β_eff c_rect Nc
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V')))
    {Φ : Fin 2 → (Link4D Nc → G) → ℝ}
    (hΦ_cont : ∀ i : Fin 2, Continuous (Φ i))
    (hΦ_bd : ∀ (i : Fin 2) (V : Link4D Nc → G), |Φ i V| ≤ B_obs) :
    let ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
    |ζ ^ 2 * iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ 0 V * Φ 1 V) -
        ζ ^ 2 * dressedCoarseExpect G s β_eff c_rect Nc Φ_loc (fun V ↦ Φ 0 V * Φ 1 V)| ≤
      ζ ^ 2 * ε_tr * B_obs ^ 2 := by
  intro ε_tr
  have htr := (coupledCoarseDensity_expect_and_cumulant4_transfer_le G hs aSeq β₀ β_eff c_rect
    Nc r r₀ hΦ_loc_cont hR_cont hE_cont hz_pos hwrap_nn hl1_nn hl1_half hdens hR_bd hE_l1).1
    (Ψ := fun V ↦ Φ 0 V * Φ 1 V) (M_Ψ := B_obs ^ 2) ((hΦ_cont 0).mul (hΦ_cont 1))
    (sq_nonneg B_obs) (fun V ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hΦ_bd 0 V) (hΦ_bd 1 V) (abs_nonneg _) hB_nn)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ζ), mul_assoc]
  exact mul_le_mul_of_nonneg_left htr (sq_nonneg ζ)

/-! ## Section 3 (`MCTP3` / `URS-1`): Fixed-Octave Slope Cancellation & `16^r` Scale Identity -/

/-- **`MCTP3a` (`fixed_octave_twoLoop_linear_cancel_and_g_floor`):**
    At any fixed coarse octave `s₁ ≤ m`, subtracting `(m - s₁) * (c₁_F * log 2)` from
    `faithfulTwoLoopBetaSchedule` cancels `(m : ℝ) * (c₁_F * log 2)` down to
    `β_sc₁ + s₁ * (c₁_F * log 2)` plus the 2-loop log term, and `0 < β_eff ≤ B_hi`
    yields `(B_hi)⁻¹ ≤ |β_eff⁻¹|`. -/
theorem fixed_octave_twoLoop_linear_cancel_and_g_floor
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ) {s₁ m : ℕ} (hsm : s₁ ≤ m) :
    let c₁_F := faithfulOneLoopSlope F_sc
    (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m -
        ((m - s₁ : ℕ) : ℝ) * (c₁_F * Real.log 2) =
      β_sc₁ + (s₁ : ℝ) * (c₁_F * Real.log 2) +
        c₁_F * (51 / 121 : ℝ) *
          Real.log (β_sc₁ / c₁_F + (m : ℝ) * Real.log 2) +
        δβ_sc₁ m) ∧
    (∀ {β_eff B_hi : ℝ}, 0 < β_eff → β_eff ≤ B_hi → B_hi⁻¹ ≤ |β_eff⁻¹|) := by
  intro c₁_F
  refine ⟨?_, fun {β_eff B_hi} hpos hle ↦ ?_⟩
  · unfold faithfulTwoLoopBetaSchedule
    dsimp only [c₁_F]
    have hsub : ((m - s₁ : ℕ) : ℝ) = (m : ℝ) - (s₁ : ℝ) := Nat.cast_sub hsm
    rw [hsub]
    ring
  · rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hpos hle

/-- **`MCTP3b` (`canonicalCubeScale_dyadic_step_eq`):**
    Exact `16^(m - s₁)` wave-function renormalization identity between fine rung `m` and coarse
    octave `s₁ ≤ m`:
    1. `twoLoopSpacing ℓ_conf M₁ m =`
         `(2 : ℝ)⁻¹ ^ (m - s₁) * twoLoopSpacing ℓ_conf M₁ s₁`,
    2. `canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m * (16 : ℝ)⁻¹ ^ (m - s₁) =
         canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₁`! -/
theorem canonicalCubeScale_dyadic_step_eq
    (c_R : ℝ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    {s₁ m : ℕ} (hsm : s₁ ≤ m) :
    twoLoopSpacing ℓ_conf M₁ m =
      (2 : ℝ)⁻¹ ^ (m - s₁) * twoLoopSpacing ℓ_conf M₁ s₁ ∧
    canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) m * (16 : ℝ)⁻¹ ^ (m - s₁) =
      canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₁) s₁ := by
  have hM₁_ne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  have h2s_ne : ((2 : ℝ) ^ s₁) ≠ 0 := pow_ne_zero s₁ two_ne_zero
  have h2r_ne : ((2 : ℝ) ^ (m - s₁)) ≠ 0 := pow_ne_zero (m - s₁) two_ne_zero
  have hexp : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - s₁) * (2 : ℝ) ^ s₁ := by
    rw [← pow_add, Nat.sub_add_cancel hsm]
  have ha_eq : twoLoopSpacing ℓ_conf M₁ m =
      (2 : ℝ)⁻¹ ^ (m - s₁) * twoLoopSpacing ℓ_conf M₁ s₁ := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    rw [hexp, inv_pow]
    field_simp [hM₁_ne, h2s_ne, h2r_ne]
  refine ⟨ha_eq, ?_⟩
  unfold canonicalCubeScale
  have h16 : (16 : ℝ)⁻¹ ^ (m - s₁) = ((2 : ℝ)⁻¹ ^ (m - s₁)) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hx : ((2 : ℝ)⁻¹ ^ (m - s₁)) ≠ 0 := pow_ne_zero _ (inv_ne_zero two_ne_zero)
  have hkey : ((2 : ℝ)⁻¹ ^ (m - s₁) * twoLoopSpacing ℓ_conf M₁ s₁)⁻¹ ^ 4 *
      ((2 : ℝ)⁻¹ ^ (m - s₁)) ^ 4 = (twoLoopSpacing ℓ_conf M₁ s₁)⁻¹ ^ 4 := by
    rw [mul_inv, mul_pow, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]
  rw [ha_eq, h16, mul_assoc, hkey]

/-! ## Section 4 (`MCTP4`): 4D Lattice Self-Dual Hofstadter vs Spin-1 Zeeman Instability -/

/-- **`MCTP4` (`continuum_vs_lattice_selfDual_hofstadter_zeeman_instability` — `KAT 142.3`):**
    Zero-open-hypothesis proof comparing `Reading Log §62.68 (6)` against the 4D Wilson lattice:
    1. In the continuum, `(a + b) - 2 * max a b = -|a - b|`, vanishing (`= 0`) at every
       self-dual field `a = b` and strictly negative iff `a ≠ b`;
    2. On the 4D Wilson lattice at the quarter-turn self-dual toron `θ₁ = θ₂ = π / 2`
       (`|θ₁ - θ₂| = 0`), softened Hofstadter orbital zero-point energy minus spin-1 Zeeman
       coupling equals `4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) =
       2 - 2 * Real.sqrt 2 < 0`! -/
theorem continuum_vs_lattice_selfDual_hofstadter_zeeman_instability :
    (∀ l₁ l₂ : ℝ, (l₁ + l₂) - 2 * max l₁ l₂ = -|l₁ - l₂|) ∧
    (∀ l : ℝ, (l + l) - 2 * max l l = 0) ∧
    (4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) =
        2 - 2 * Real.sqrt 2 ∧
      4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) < 0) := by
  refine ⟨fun l₁ l₂ ↦ ?_, fun l ↦ by rw [max_self]; ring, ?_⟩
  · rcases le_total l₁ l₂ with hle | hge
    · rw [max_eq_right hle, abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left hge, abs_of_nonneg (by linarith)]
      ring
  · have hval : 4 * (1 - Real.cos (Real.pi / 4)) - 2 * Real.sin (Real.pi / 2) =
        2 - 2 * Real.sqrt 2 := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_two]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-! ## Section 5 (`MCTP5`): End-to-End `AF-1` Master Two-Point Mandatory-Cover Weld -/

/-- **`MCTP5` (`iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le` — Full `AF-1` Weld):**
    End-to-end `AF-1` two-point transfer from `iterCoarseSiteCorr ... 2 x` on
    `scaleBox4D r (cube4 M_c)` to `ζ ^ 2 * dressedCoarseExpect ... (Φ 0 * Φ 1)` on `cube4 M_c`
    with **zero `16^m` factor, zero `M_c^4` factor, and pure `L^4` moments `M_4`**! -/
theorem iterCoarseSiteCorr_mandatoryCover_twoPoint_transfer_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ β_eff c_rect ζ a : ℝ)
    {M_c r r₀ R : ℕ} [NeZero M_c]
    (φ : Site4D (scaleBox4D r (cube4 M_c)) → (Link4D (scaleBox4D r (cube4 M_c)) → G) → ℝ)
    (hφ_cont : ∀ y, Continuous (φ y))
    (x : SpacetimeN 2)
    (hsep : 2 * R + 3 ≤
      torusInfDist M_c
        (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x 0)))
        (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x 1))))
    (hφ_loc : ∀ (i : Fin 2) (U₁ U₂ : Link4D (scaleBox4D r (cube4 M_c)) → G),
      (∀ e : Link4D (scaleBox4D r (cube4 M_c)),
        torusInfDist M_c
          (coarseProjSite r (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)))
          (coarseProjSite r e.1) ≤ R → U₁ e = U₂ e) →
      φ (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)) U₁ =
        φ (idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)) U₂)
    {Φ_loc : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_loc_cont : Continuous Φ_loc)
    {R_wrap E_lf : (Link4D (cube4 M_c) → G) → ℝ}
    (hR_cont : Continuous R_wrap) (hE_cont : Continuous E_lf)
    {z_vac η_wrap η_l1 B_obs : ℝ} (hz_pos : 0 < z_vac)
    (hwrap_nn : 0 ≤ η_wrap) (hl1_nn : 0 ≤ η_l1) (hl1_half : η_l1 ≤ 1 / 2)
    (hB_nn : 0 ≤ B_obs)
    (hdens : ∀ V : Link4D (cube4 M_c) → G,
      iterStapledBoltzmann4D G s aSeq β₀ (cube4 M_c) r V =
        z_vac * dressedBoltzmann4D s β_eff c_rect
          (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V') V + E_lf V)
    (hR_bd : ∀ V : Link4D (cube4 M_c) → G, |R_wrap V| ≤ η_wrap)
    (hE_l1 : (∫ V, |E_lf V| ∂(linkHaar4D G (cube4 M_c))) ≤
      η_l1 * (z_vac * dressedPartition4D G s β_eff c_rect (cube4 M_c)
        (fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap V')))
    {Φ : Fin 2 → (Link4D (cube4 M_c) → G) → ℝ}
    (hΦ_cont : ∀ i : Fin 2, Continuous (Φ i))
    (hΦ_bd : ∀ (i : Fin 2) (V : Link4D (cube4 M_c) → G), |Φ i V| ≤ B_obs)
    (G_good : Set (JointTrajCfg G (cube4 M_c) r)) (hG_meas : MeasurableSet G_good)
    {M_4 ε_good p_bad : ℝ} (hM4 : 0 < M_4) (hε : 0 ≤ ε_good) (hp : 0 ≤ p_bad)
    (hg4 : ∀ i : Fin 2,
      let σ_i := idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)
      jointTrajExpect G s aSeq β₀ (cube4 M_c) r
        (fun p ↦ (pyrCondExpect G s aSeq β₀ M_c r R
          (coarseProjSite r σ_i) (φ σ_i) p.1 p.2) ^ 4) ≤ M_4 ^ 4)
    (hψ4 : ∀ i : Fin 2,
      jointTrajExpect G s aSeq β₀ (cube4 M_c) r (fun p ↦ (ζ * Φ i p.1) ^ 4) ≤ M_4 ^ 4)
    (hgood : ∀ (i : Fin 2) (p : JointTrajCfg G (cube4 M_c) r), p ∈ G_good →
      let σ_i := idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)
      |pyrCondExpect G s aSeq β₀ M_c r R (coarseProjSite r σ_i) (φ σ_i) p.1 p.2 -
        ζ * Φ i p.1| ≤ ε_good)
    (hp_le : jointTrajExpect G s aSeq β₀ (cube4 M_c) r
      (G_goodᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad) :
    let ε_tr := 2 * Real.exp η_wrap * (Real.exp η_wrap - 1) + 4 * η_l1
    |iterCoarseSiteCorr G s aSeq β₀ (cube4 M_c) r a φ 2 x -
        ζ ^ 2 * dressedCoarseExpect G s β_eff c_rect (cube4 M_c) Φ_loc
          (fun V ↦ Φ 0 V * Φ 1 V)| ≤
      2 * M_4 * ε_good + 2 * M_4 ^ 2 * Real.sqrt p_bad + ζ ^ 2 * ε_tr * B_obs ^ 2 := by
  intro ε_tr
  set σ_x : Fin 2 → Site4D (scaleBox4D r (cube4 M_c)) :=
    fun i ↦ idxSite (scaleBox4D r (cube4 M_c)) (cellIdx a 2 x i)
  set g_pyr : Fin 2 → JointTrajCfg G (cube4 M_c) r → ℝ :=
    fun i p ↦ pyrCondExpect G s aSeq β₀ M_c r R
      (coarseProjSite r (σ_x i)) (φ (σ_x i)) p.1 p.2
  set ψ_c : Fin 2 → JointTrajCfg G (cube4 M_c) r → ℝ := fun i p ↦ ζ * Φ i p.1
  have hfac := iterCoarseSiteCorr_twoPoint_eq_jointTraj_pyrCondExpect G hs aSeq β₀ a φ hφ_cont
    x hsep hφ_loc
  have hprod2 : (fun p : JointTrajCfg G (cube4 M_c) r ↦ ∏ i : Fin 2, g_pyr i p) =
      fun p ↦ g_pyr 0 p * g_pyr 1 p := funext fun _ ↦ Fin.prod_univ_two _
  rw [hfac, hprod2]
  have hg_c : ∀ i : Fin 2, Continuous (g_pyr i) := fun i ↦
    continuous_joint_pyrCondExpect G hs aSeq β₀ M_c r R (coarseProjSite r (σ_x i))
      (hφ_cont (σ_x i))
  have hψ_c : ∀ i : Fin 2, Continuous (ψ_c i) := fun i ↦
    continuous_const.mul ((hΦ_cont i).comp continuous_fst)
  have hstep1 := jointTrajExpect_pair_L4_goodEvent_le G hs aSeq β₀ (cube4 M_c) r hg_c hψ_c
    G_good hG_meas hM4 hε hp hg4 hψ4 hgood hp_le
  have hcoarse_pull : jointTrajExpect G s aSeq β₀ (cube4 M_c) r (fun p ↦ ψ_c 0 p * ψ_c 1 p) =
      ζ ^ 2 * iterCoarseExpect G s aSeq β₀ (cube4 M_c) r (fun V ↦ Φ 0 V * Φ 1 V) := by
    have hpt : (fun p : JointTrajCfg G (cube4 M_c) r ↦ ψ_c 0 p * ψ_c 1 p) =
        fun p ↦ ζ ^ 2 * (Φ 0 p.1 * Φ 1 p.1) := funext fun p ↦ by dsimp only [ψ_c]; ring
    rw [hpt, jointTrajExpect_const_mul]
    congr 1
    exact (jointTrajExpect_fubini_laws G hs aSeq β₀ (cube4 M_c) r).2.2.2.1
      ((hΦ_cont 0).mul (hΦ_cont 1))
  have hstep2 := coupledCoarseDensity_twoPoint_transfer_le G hs aSeq β₀ β_eff c_rect ζ
    (cube4 M_c) r r₀ hΦ_loc_cont hR_cont hE_cont hz_pos hwrap_nn hl1_nn hl1_half hB_nn
    hdens hR_bd hE_l1 hΦ_cont hΦ_bd
  rw [hcoarse_pull] at hstep1
  have htri := abs_add_le
    (jointTrajExpect G s aSeq β₀ (cube4 M_c) r (fun p ↦ g_pyr 0 p * g_pyr 1 p) -
      ζ ^ 2 * iterCoarseExpect G s aSeq β₀ (cube4 M_c) r (fun V ↦ Φ 0 V * Φ 1 V))
    (ζ ^ 2 * iterCoarseExpect G s aSeq β₀ (cube4 M_c) r (fun V ↦ Φ 0 V * Φ 1 V) -
      ζ ^ 2 * dressedCoarseExpect G s β_eff c_rect (cube4 M_c) Φ_loc (fun V ↦ Φ 0 V * Φ 1 V))
  rw [sub_add_sub_cancel] at htri
  linarith

end

end Aperanton.MandatoryCoverTwoPointAndPyramidTransfer4D
