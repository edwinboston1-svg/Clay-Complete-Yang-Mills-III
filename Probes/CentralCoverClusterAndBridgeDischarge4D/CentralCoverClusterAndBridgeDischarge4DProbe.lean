/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralCoverClusterAndBridgeDischarge4D

/-!
# Probe and Compiled Countermodels for `Aperanton.CentralCoverClusterAndBridgeDischarge4D`

- `k1_j2_from_centralCover_clusterFree`: proves `J2` (`spanningCutSet_fourLayer_clayComplete4D`
  under `G_sc`-gauge-invariant raw cover fields) from `CC4a` by forgetting the `4` clustering data
  and `5` clustering conjuncts.
- `k2_icc4_from_centralCover_route`: recovers `IC-C4`
  (`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`) as the `MonoidHom.id G`
  instance of `CC4a` + `CC3c` + `CC6c-2`.
- `k3_compiled_countermodels_for_all_four_controls`:
  1. Control 1 (`1 / 8` vs `1 / 80`): `¬ (68 * (1 / 8 : ℝ) < 1)` vs `68 * (1 / 80 : ℝ) = 17 / 20`;
  2. Control 2 (`Tendsto K atTop atTop` vs `m ≤ K m`): `K_slow m = Nat.log 2 m` tends to `∞` and
     `B_sub m = (20 / 17) ^ m` is sub-exponential in `1 / twoLoopSpacing 1 1 m`, yet
     `(17 / 20) ^ (2 ^ K_slow m) * (B_sub m) ^ 2` does NOT tend to `0`;
  3. Control 3 (`pi1Order = 1` vs `SimplyConnectedSpace G`): `so3Relabelled` has `pi1Order = 1`
     while central cover `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3` has `sun2ToSO3Group.ker ≠ ⊥`;
  4. Control 4 (constant vs local `gaugeTransform4D`): open-link trace on `SUNGroup 2` is
     invariant under all constant `gaugeTransform4D (fun _ ↦ g₀)` yet flips sign under local
     `Function.update (fun _ ↦ 1) 0 sun2NegOne` on `cube4 2`.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. No cold box at positive coupling is proved. The
four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CentralCoverClusterAndBridgeDischarge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientDatumLabelGuard4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D

noncomputable section

/-- `K1`: Equivalence at the lattice limit between `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`
    and `Layer3BSubExpMGFAtLatticeLimitHyp` when raw cover fields are `G_sc`-gauge invariant
    (here `CC3b` gives the non-trivial cluster-discharge direction). -/
theorem k1_layer3B_atLatticeLimit_from_clusterFree
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (Δβ_1loop : ℝ)
    (hcf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Layer3BSubExpMGFAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop :=
  layer3BAtLatticeLimit_of_centralCover_clusterFree L_sc F_sc π_G L hℓ Δβ_1loop hcf

/-- `K2`: The identity-cover route `IC-C4` recovered as a special case of the general-cover
    cluster-free route `CC4a` + `CC3c` + `CC6c-2`. -/
theorem k2_icc4_from_centralCover_route
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_idc : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree L F_sc L (MonoidHom.id G)
    (monoidHom_id_ker_finite G) hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span 0
    (fun {M₁} _ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_faithful_pullback_unconditional L F_sc (MonoidHom.id G) continuous_id
        Function.surjective_id (fun u ↦ by rw [hplaq, MonoidHom.id_apply]) hcR ℓ_conf
        hβc hδ_lo hδ_zero K hK_top hcold)
    (centralCover_clusterFree_of_identityCover_clusterFree L F_sc hplaq hcR hℓ hlayer3B_idc)

/-- `K3`: Kernel-compiled countermodels for all four forged controls. -/
theorem k3_compiled_countermodels_for_all_four_controls :
    -- (1) Forged 1: `1 / 8` breaks the `< 1` `68 * A` doubling threshold, unlike `1 / 80`
    (¬ (68 * (1 / 8 : ℝ) < 1) ∧ 68 * (1 / 80 : ℝ) < 1) ∧
    -- (2) Forged 2: `K_slow m = Nat.log 2 m → ∞` with sub-exponential `B_sub m = (20 / 17)^m`,
    --     yet `(17 / 20)^(2^(K_slow m)) * (B_sub m)^2` does NOT tend to `0`
    (Tendsto (Nat.log 2) atTop atTop ∧
      (∀ {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
        (20 / 17 : ℝ) ^ m ≤ Real.exp (c / twoLoopSpacing 1 1 m)) ∧
      ¬ Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ Nat.log 2 m) * ((20 / 17 : ℝ) ^ m) ^ 2)
          atTop (𝓝 0)) ∧
    -- (3) Forged 3: `so3Relabelled.quotientDatum.pi1Order = 1`, yet central cover
    --     `sun2ToSO3Group : SUNGroup 2 →* SONGroup 3` has non-trivial kernel `sun2NegOne ≠ 1`
    (so3Relabelled.quotientDatum.pi1Order = 1 ∧
      Continuous sun2ToSO3Group ∧ Function.Surjective sun2ToSO3Group ∧
      sun2ToSO3Group.ker ≤ Subgroup.center (SUNGroup 2) ∧
      sun2ToSO3Group.ker ≠ ⊥) ∧
    -- (4) Forged 4: open-link trace on `SUNGroup 2` is invariant under every constant gauge
    --     transformation `fun _ ↦ g₀`, yet NOT invariant under local `gaugeTransform4D`
    (∃ ψ_open : Site4D (cube4 2) → (Link4D (cube4 2) → SUNGroup 2) → ℝ,
      (∀ (x : Site4D (cube4 2)) (g₀ : SUNGroup 2) (U : Link4D (cube4 2) → SUNGroup 2),
        ψ_open x (gaugeTransform4D (fun _ ↦ g₀) U) = ψ_open x U) ∧
      ∃ (γ_loc : Site4D (cube4 2) → SUNGroup 2) (U_one : Link4D (cube4 2) → SUNGroup 2),
        ψ_open 0 (gaugeTransform4D γ_loc U_one) ≠ ψ_open 0 U_one) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun m hm ↦ ?_⟩
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  · intro c hc
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually (ℓ_conf := 1) one_pos
      (M₁ := 1) 1 1 hc
    refine h1.mono fun m hm ↦ ?_
    have hsp : (twoLoopSpacing 1 1 m)⁻¹ = (2 : ℝ) ^ m := by
      unfold twoLoopSpacing dyadicConfBase
      push_cast
      simp
    have hpow : (20 / 17 : ℝ) ^ m ≤ 1 * (twoLoopSpacing 1 1 m)⁻¹ ^ 1 := by
      rw [one_mul, pow_one, hsp]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    exact hpow.trans hm
  · intro htend
    have hge1 : ∀ᶠ m : ℕ in atTop,
        (1 : ℝ) ≤ (17 / 20 : ℝ) ^ (2 ^ Nat.log 2 m) * ((20 / 17 : ℝ) ^ m) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hlog : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hm)
      have hpow17 : (17 / 20 : ℝ) ^ m ≤ (17 / 20 : ℝ) ^ (2 ^ Nat.log 2 m) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlog
      have h1_le : (1 : ℝ) ≤ (20 / 17 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hinv : (17 / 20 : ℝ) ^ m * (20 / 17 : ℝ) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      calc (1 : ℝ) ≤ (20 / 17 : ℝ) ^ m := h1_le
        _ = (17 / 20 : ℝ) ^ m * ((20 / 17 : ℝ) ^ m) ^ 2 := by
            rw [sq, ← mul_assoc, hinv, one_mul]
        _ ≤ (17 / 20 : ℝ) ^ (2 ^ Nat.log 2 m) * ((20 / 17 : ℝ) ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow17 (sq_nonneg _)
    have hlt := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨m, hm1, hm2⟩ := (hge1.and hlt).exists
    linarith
  · have hsc := sun2ToSO3Group_continuous_surjective_compat
    refine ⟨so3_not_simplyConnectedSpace_and_guard_refusal.2, hsc.1, hsc.2.1, ?_, ?_⟩
    · intro g hg
      rw [Subgroup.mem_center_iff]
      intro u
      have hg_su2 : (⟨g.1, g.2⟩ : SU2Group) ∈ su2ToSO3.ker := MonoidHom.mem_ker.mpr hg
      rw [su2ToSO3_ker_eq_center, Subgroup.mem_center_iff] at hg_su2
      have hcomm := hg_su2 ⟨u.1, u.2⟩
      exact Subtype.ext (Subtype.ext (congrArg (fun q : SU2Group ↦ (q.1 : Matrix (Fin 2) (Fin 2) ℂ))
        hcomm))
    · intro hbot
      have hmem : sun2NegOne ∈ sun2ToSO3Group.ker := by
        rw [MonoidHom.mem_ker]
        change su2ToSO3 su2NegOne = 1
        rw [← MonoidHom.mem_ker, su2ToSO3_ker_eq_center]
        exact (su2_mem_center_iff su2NegOne).mpr (Or.inr rfl)
      have hone : sun2NegOne = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
      have hmat : (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
          ((1 : SUNGroup 2).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
        congrArg (fun g : SUNGroup 2 ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hone
      have hneg : (sun2NegOne.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := su2NegOne_val
      rw [hneg] at hmat
      change (-1 : ℂ) = 1 at hmat
      norm_num at hmat
  · let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let ψ_open : Site4D (cube4 2) → (Link4D (cube4 2) → SUNGroup 2) → ℝ :=
      fun x U ↦ F₂.wilsonPlaq (U (x, 0))
    refine ⟨ψ_open, fun x g₀ U ↦ ?_,
      Function.update (fun _ ↦ 1) 0 sun2NegOne, fun _ ↦ 1, ?_⟩
    · dsimp only [ψ_open, gaugeTransform4D]
      exact (faithful_wilsonPlaq_laws F₂).2.2.1 g₀ (U (x, 0))
    · have hne_sh : shiftSite4D (0 : Site4D (cube4 2)) 0 ≠ 0 := by
        intro heq
        have h0 := congrFun heq 0
        rw [shiftSite4D_eq_add_single] at h0
        simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_same, zero_add] at h0
        exact absurd (congrArg ZMod.val h0) (by decide)
      have hgt : gaugeTransform4D (Function.update (fun _ : Site4D (cube4 2) ↦ (1 : SUNGroup 2))
          0 sun2NegOne) (fun _ ↦ 1) (0, 0) = sun2NegOne := by
        unfold gaugeTransform4D
        simp [hne_sh]
      dsimp only [ψ_open]
      rw [hgt]
      have h1 : F₂.wilsonPlaq 1 = (2 : ℝ) := (faithful_wilsonPlaq_laws F₂).2.2.2.2.1
      have hneg : F₂.wilsonPlaq sun2NegOne = -(2 : ℝ) := by
        unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
        have hm : (F₂.rep.ρ sun2NegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := su2NegOne_val
        rw [hm, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
        norm_num
      rw [hneg, h1]
      norm_num

end

end Aperanton.CentralCoverClusterAndBridgeDischarge4DProbe
