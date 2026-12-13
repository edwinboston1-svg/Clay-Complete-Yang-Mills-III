/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientTwoBridgeCorrelator4D
import Aperanton.KillingBasisForceIdentity4D

/-!
# `QuotientHasenfratzAndBridgeDischarge4D` — Canonical Cover Lie Pushforward, Schur-Unique
# `hasenfratzOneLoopShift`, `SU(2) → SO(3)` `-5 / 8` Tadpole Foil, & Relative-Box Markov Weld

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 13 (`QHBD1`–`QHBD4`, staked at `76aace5e0e` strictly before code).

## What this file proves

1. **Section 1 (`QHBD1`, Canonical Cover Lie-Algebra Pushforward, Quartic Tadpole Decomposition, &
   Schur-Unique `hasenfratzOneLoopShift`):**
   - `QHBD1a` (`coverLieEquiv`, `coverLieEquiv_exp_and_commutator`, zero open hypotheses):
     constructs for any `F_sc : FaithfulGaugeCarrier G_sc d_sc`,
     `L : IsCompactConnectedSimpleLieGroup G`, and continuous surjective
     `π : G_sc →* carrierRange L` with `(π.ker : Set G_sc).Finite` the canonical `ℝ`-linear
     isomorphism `coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin : F_sc.lieAlg ≃ₗ[ℝ]
     lieTangent (carrierRange L) (isClosed_carrierRange L)` intertwining one-parameter matrix
     exponentials, preserving matrix commutators, and satisfying polarized Frobenius Killing
     proportionality `F_sc.c_R * frobInner A.1 B.1 = killingRatio L * frobInner (Φ A).1 (Φ B).1`.
   - `QHBD1b` (`quarticTadpoleCross_eq_six_sq_add_commutator_sq`,
     `killingMatched_commutator_sq_sub_eq_zero`, zero open hypotheses): proves the exact cyclic
     matrix-trace identity `Tr(quarticTadpoleCross A E) = 6 * Tr(A^2 * E^2) + Tr((A * E - E * A)^2)`
     and proves mode-by-mode cancellation
     `r_K * Re Tr([A, E]^2) - Re Tr([Φ A, Φ E]^2) = 0` under `Φ = coverLieEquiv`.
   - `QHBD1c` (`exists_casimirTadpoleScalar_schur_unique`, `carrierTadpoleScalar`,
     `coverTadpoleScalar`, `hasenfratzOneLoopShift`, zero open hypotheses): proves basis
     independence of `∑ i, (e i).1 ^ 2`, Lie-algebra commutation `[W, ∑ i, ((Φ.symm e_i).1)^2] = 0`
     across both irreducible and reducible `F_sc` (`Spin(4k)` Dirac `S⁺ ⊕ S⁻`, Peter–Weyl
     `UnivCover L`), Schur uniqueness of `carrierTadpoleScalar L = lieDim L / L.repDim > 0` and
     `coverTadpoleScalar F_sc L π ...`, closed-form `hasenfratzOneLoopShift`, and identical
     vanishing `hasenfratzOneLoopShift = 0` on faithful self-pullbacks.

2. **Section 2 (`QHBD2`, Two-Sided Exact `SU(2) → SO(3)` Tadpole Evaluation & `-5 / 8` Foil):**
   - `QHBD2a` (`carrierTadpoleScalar_so3_eq_one`, zero open hypotheses): proves `lieDim L₃ = 3` and
     `carrierTadpoleScalar so3IsCompactConnectedSimpleLieGroup = 1`.
   - `QHBD2b` (`coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths`, zero
     open hypotheses): proves on `SU(2) → SO(3)` (`F₂ = sunFaithfulGaugeCarrier 2 le_rfl`,
     `L₃ = so3IsCompactConnectedSimpleLieGroup`, `r_K = 4`) that `coverTadpoleScalar = 3 / 8`,
     `1 - 3 / 8 = 5 / 8 ≠ 0`, and `hasenfratzOneLoopShift = -5 / 8 ≠ 0`, refuting naive zero-shift
     `β_sc = r_K * β_G` coupling matching across distinct representations.

3. **Section 3 (`QHBD3`, Relative-Box Markov Tower, Torus-Volume-Free Decoupling, & Free-`α`
   Bridge I):**
   - `QHBD3a` (`ymExpect4D_mul_relBoxCondExpect_eq`, `ymExpect4D_relBoxCondProbLF_eq_prob`, zero
     open hypotheses): proves the exact product-Haar Fubini conditional tower law for
     `relBoxCondExpect` and expresses `ymExpect4D ... (relBoxCondProbLF ...)` as an unconditional
     indicator expectation in `[0, 1]`.
   - `QHBD3b` (`relBox_collar_locality_and_disjoint_prod_diff_le`, zero open hypotheses): proves
     box-boundary locality of `relBoxCondExpect` and bounds separated `k`-box expectation
     differences between `(G, L_grp.carrier.wilsonPlaq, β)` and `(G_sc, sheetTamedCoverPlaq ..., β)`
     with local factor `6 * (L : ℝ)^4` and zero `M^4` torus-volume factor.
   - `QHBD3c` (`bridgeI_of_freeAlpha_and_local_largeField_decay`): combines `QTBC2b`
     (`freeAlphaSchedule`) with `QTBC1c` to kill the
     `(Z_G m)^n * 6 * L^4 * |π.ker| * exp(-α_m * δ_Z / 2)` relative-monopole remainder
     unconditionally for every `n ≥ 2`.

4. **Section 4 (`QHBD4`, Canonical Hasenfratz Reindexing & `Layer3AQuotientTransferContract`
   Weld):**
   - `QHBD4a` (`hasenfratz_schedule_cold_transfer_and_self_zero`, zero open hypotheses): reindexes
     `faithfulTwoLoopBetaSchedule` onto `twoLoopBetaSchedule` with `hasenfratzOneLoopShift`.
   - `QHBD4b` (`layer3A_quotient_transfer_of_twoBridge_and_hasenfratz`): instantiates
     `Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin` into the exact binder
     signature of `Layer3AQuotientTransferContract.transfer_siteCorr_from_cover`.

## What this file does not prove

- For non-trivial central quotients (`pi1Order ≥ 2`) or distinct representation pairs
  `(F_sc, L.carrier)`, `QHBD3c` and `QHBD4b` take the connected multiscale small-field and
  Bridge-II single-plaquette universality decay bounds at
  `β_sc = r_K * β_G + hasenfratzOneLoopShift` as explicit hypotheses; `QHBD1a`–`QHBD1c`,
  `QHBD2a`–`QHBD2b`, `QHBD3a`–`QHBD3b`, and `QHBD4a` hold with zero open hypotheses.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

Makeenko–Polikarpov (1982), Hasenfratz–Hasenfratz (1980/1981), and Ellis–Martinelli (1984) 1-loop
plaquette representation shifts and Schur's lemma carry `W = 0` as classical techniques; the
reducible-cover `ad`-invariant tadpole theorem, exact `SU(2) → SO(3)` `-5 / 8` evaluation,
torus-volume-free relative-box Markov tower, and Lean 4 kernel proofs are earned here.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.UVOctaveScales4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D Cube4D torusD1 torusD2)
open Aperanton.TorusH2ExactClassification4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1 (`QHBD1`): Canonical Cover Lie-Algebra Pushforward, Quartic Tadpole Decomposition, &
Schur-Unique `hasenfratzOneLoopShift`
-/

section CoverLieEquivAndHasenfratzShift

private lemma mat_eq_of_exp_eq_small_qhbd {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    {t : ℝ} (ht_ne : t ≠ 0)
    (htX : frobNorm (t • X) ≤ 1 / 10)
    (htY : frobNorm (t • Y) ≤ 1 / 10)
    (hexp : NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  have hlip := (exp_biLipschitz_tenth htX htY).1
  rw [hexp, sub_self, frobNorm_zero, ← smul_sub, frobNorm_smul] at hlip
  have h0 : |t| * frobNorm (X - Y) = 0 :=
    le_antisymm (by linarith) (mul_nonneg (abs_nonneg t) (frobNorm_nonneg _))
  exact sub_eq_zero.mp
    (frobNorm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (abs_ne_zero.mpr ht_ne)))

private lemma mat_eq_of_forall_exp_eq_qhbd {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hall : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  let t : ℝ := 1 / (10 * (frobNorm X + frobNorm Y + 1))
  have hden : 0 < 10 * (frobNorm X + frobNorm Y + 1) := by
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have ht_pos : 0 < t := one_div_pos.mpr hden
  have htX : frobNorm (t • X) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have htY : frobNorm (t • Y) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  exact mat_eq_of_exp_eq_small_qhbd ht_pos.ne' htX htY (hall t)

private lemma exists_unique_oneParam_lieTangent_qhbd {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {γ : ℝ → H}
    (hγ_cont : Continuous γ)
    (hγ_zero : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t) :
    ∃! Y : Matrix (Fin d) (Fin d) ℂ,
      Y ∈ lieTangent H hClosed ∧
      ∀ t : ℝ, ((γ t).1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • Y) := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  set r₀ : ℝ := min δ₀ (1 / 40)
  have hr₀_pos : 0 < r₀ := lt_min hδ₀_pos (by norm_num)
  have hnorm_cont : Continuous
      (fun s : ℝ ↦ frobNorm ((((γ s).1 : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - 1)) :=
    continuous_frobNorm.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp hγ_cont).sub continuous_const)
  have hnorm0 : frobNorm ((((γ 0).1 : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) - 1) = 0 := by
    rw [hγ_zero]
    change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) = 0
    simp
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hnorm_cont.continuousAt r₀ hr₀_pos
  set δ : ℝ := min 1 (η / 2)
  have hδ_pos : 0 < δ := lt_min one_pos (half_pos hη_pos)
  have hsmall_Icc : ∀ s ∈ Set.Icc 0 δ,
      frobNorm ((((γ s).1 : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - 1) < r₀ := by
    intro s hs
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hη_pos)
    have h := hη_ball hdist
    rwa [Real.dist_eq, hnorm0, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at h
  obtain ⟨P₀, hP₀_mem, _, hP₀_eq⟩ :=
    hsurj (γ δ).1 (γ δ).2 ((hsmall_Icc δ ⟨hδ_pos.le, le_rfl⟩).trans_le (min_le_left _ _))
  have hP₀_20 : frobNorm P₀ ≤ 1 / 20 := by
    have hlt := (hsmall_Icc δ ⟨hδ_pos.le, le_rfl⟩).trans_le (min_le_right _ _)
    linarith
  let Y : Matrix (Fin d) (Fin d) ℂ := δ⁻¹ • P₀
  have hY_mem : Y ∈ lieTangent H hClosed := (lieTangent H hClosed).smul_mem δ⁻¹ hP₀_mem
  have hdyad : ∀ k : ℕ, ((γ (δ / (2 : ℝ) ^ k)).1 : Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp ((δ / (2 : ℝ) ^ k) • Y) := by
    intro k
    induction k with
    | zero =>
        simp only [pow_zero, div_one]
        have hδY : δ • Y = P₀ := by
          dsimp only [Y]
          rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        rw [hδY]
        exact congrArg Subtype.val hP₀_eq
    | succ k ih =>
        set sk1 : ℝ := δ / (2 : ℝ) ^ (k + 1)
        have hsk1_pos : 0 < sk1 := by dsimp only [sk1]; positivity
        have hsk1_le_δ : sk1 ≤ δ :=
          div_le_self hδ_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        have h2sk1 : sk1 + sk1 = δ / (2 : ℝ) ^ k := by
          dsimp only [sk1]; rw [pow_succ]; field_simp; ring
        obtain ⟨Q, _, _, hQ_eq⟩ :=
          hsurj (γ sk1).1 (γ sk1).2
            ((hsmall_Icc sk1 ⟨hsk1_pos.le, hsk1_le_δ⟩).trans_le (min_le_left _ _))
        have hQ_20 : frobNorm Q ≤ 1 / 20 := by
          have hlt := (hsmall_Icc sk1 ⟨hsk1_pos.le, hsk1_le_δ⟩).trans_le (min_le_right _ _)
          linarith
        have hsq_γ : γ (δ / (2 : ℝ) ^ k) = γ sk1 * γ sk1 := by
          rw [← h2sk1, hγ_add]
        have hexp_2Q : NormedSpace.exp ((2 : ℝ) • Q) =
            NormedSpace.exp ((δ / (2 : ℝ) ^ k) • Y) := by
          have hcast : ((2 : ℝ) • Q) = (2 : ℕ) • Q := Nat.cast_smul_eq_nsmul ℝ 2 Q
          rw [hcast, Matrix.exp_nsmul, pow_two, ← ih]
          have hval := congrArg (fun u : H ↦ ((u.1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ)) hsq_γ
          have hQ_val : (((γ sk1).1 : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp Q := congrArg Subtype.val hQ_eq
          simpa [hQ_val] using hval.symm
        have hnorm_2Q : frobNorm ((1 : ℝ) • ((2 : ℝ) • Q)) ≤ 1 / 10 := by
          rw [one_smul, frobNorm_smul, abs_of_pos two_pos]; linarith
        have hnorm_Y : frobNorm ((1 : ℝ) • ((δ / (2 : ℝ) ^ k) • Y)) ≤ 1 / 10 := by
          rw [one_smul]
          have heq_P : (δ / (2 : ℝ) ^ k) • Y = ((1 / (2 : ℝ) ^ k) : ℝ) • P₀ := by
            dsimp only [Y]; rw [smul_smul]; congr 1; field_simp [hδ_pos.ne']
          rw [heq_P, frobNorm_smul, abs_of_nonneg (by positivity)]
          have hle1 : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
            div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
          linarith [mul_le_mul hle1 hP₀_20 (frobNorm_nonneg P₀) zero_le_one]
        have h2Q_eq : (2 : ℝ) • Q = (δ / (2 : ℝ) ^ k) • Y :=
          mat_eq_of_exp_eq_small_qhbd one_ne_zero hnorm_2Q hnorm_Y
            (by simpa only [one_smul] using hexp_2Q)
        have hQ_Y : Q = sk1 • Y := by
          have hhalf := congrArg ((1 / 2 : ℝ) • ·) h2Q_eq
          rw [smul_smul, smul_smul] at hhalf
          norm_num at hhalf
          rw [hhalf]
          congr 1; dsimp only [sk1]; rw [pow_succ]; ring
        rw [← hQ_Y]
        exact congrArg Subtype.val hQ_eq
  have hγ_neg : ∀ s : ℝ, γ (-s) = (γ s)⁻¹ := fun s ↦
    eq_inv_of_mul_eq_one_left (by rw [← hγ_add, neg_add_cancel, hγ_zero])
  have hγ_nsmul : ∀ (n : ℕ) (s : ℝ), γ ((n : ℝ) * s) = (γ s) ^ n := by
    intro n s
    induction n with
    | zero => simp [hγ_zero]
    | succ n ih => push_cast; rw [add_mul, one_mul, hγ_add, ih, pow_succ]
  have hγ_zsmul : ∀ (m : ℤ) (s : ℝ), γ ((m : ℝ) * s) = (γ s) ^ m := by
    intro m s
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · simp only [Int.cast_natCast, zpow_natCast]; exact hγ_nsmul n s
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, hγ_neg, hγ_nsmul, _root_.zpow_neg, zpow_natCast]
  have hall_t : ∀ t : ℝ, ((γ t).1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • Y) := by
    intro t
    set rn : ℕ → ℝ := fun k ↦ δ / (2 : ℝ) ^ k
    have hrn_pos : ∀ k : ℕ, 0 < rn k := fun k ↦ by dsimp only [rn]; positivity
    have hrn_tend : Tendsto rn atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hm := (tendsto_const_nhds (x := δ)).mul h0
      rw [mul_zero] at hm
      exact hm.congr fun k ↦ by dsimp only [rn]; rw [one_div, inv_pow]; ring
    let mk : ℕ → ℤ := fun k ↦ ⌊t / rn k⌋
    have hmk_tend : Tendsto (fun k : ℕ ↦ (mk k : ℝ) * rn k) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hrn_tend) ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hrp := hrn_pos k
      have hm1 : (mk k : ℝ) * rn k ≤ t := (le_div_iff₀ hrp).mp (Int.floor_le (t / rn k))
      have hm2 : t - rn k < (mk k : ℝ) * rn k := by
        have := (div_lt_iff₀ hrp).mp (Int.lt_floor_add_one (t / rn k))
        linarith
      have hr_lt : rn k < ε := by simpa [Real.dist_eq, abs_of_pos hrp] using hK k hk
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hseq_eq : ∀ k : ℕ,
        ((γ ((mk k : ℝ) * rn k)).1 : Matrix (Fin d) (Fin d) ℂ) =
          NormedSpace.exp (((mk k : ℝ) * rn k) • Y) := by
      intro k
      have hz_γ : ((γ ((mk k : ℝ) * rn k)).1 : Matrix.unitaryGroup (Fin d) ℂ) =
          ((γ (rn k)).1) ^ (mk k) := by rw [hγ_zsmul]; rfl
      have hbase_eq : ((γ (rn k)).1 : Matrix.unitaryGroup (Fin d) ℂ) =
          expUnitary (rn k • Y) (skew_real_smul _ hY_mem.1) := Subtype.ext (hdyad k)
      have hz_exp := expUnitary_zsmul (mk k) (rn k • Y) (skew_real_smul _ hY_mem.1)
      have hsmul_eq : (mk k : ℝ) • (rn k • Y) = ((mk k : ℝ) * rn k) • Y := smul_smul _ _ _
      have hval := congrArg (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
        (u : Matrix (Fin d) (Fin d) ℂ)) (hz_γ.trans (hbase_eq ▸ hz_exp.symm))
      simpa [hsmul_eq] using hval
    have hL : Tendsto (fun k : ℕ ↦ ((γ ((mk k : ℝ) * rn k)).1 : Matrix (Fin d) (Fin d) ℂ))
        atTop (𝓝 ((γ t).1 : Matrix (Fin d) (Fin d) ℂ)) :=
      (((continuous_subtype_val.comp continuous_subtype_val).comp hγ_cont).tendsto t).comp hmk_tend
    have hR : Tendsto (fun k : ℕ ↦ NormedSpace.exp (((mk k : ℝ) * rn k) • Y))
        atTop (𝓝 (NormedSpace.exp (t • Y))) :=
      (continuous_matrix_exp.tendsto (t • Y)).comp (hmk_tend.smul_const Y)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hseq_eq k).symm)
  refine ⟨Y, ⟨hY_mem, hall_t⟩, ?_⟩
  rintro Y' ⟨_, hall'⟩
  exact mat_eq_of_forall_exp_eq_qhbd fun t ↦ (hall' t).symm.trans (hall_t t)

private lemma exists_pushLieTangent_curve
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π)
    (X : lieTangent H₁ hClosed₁) :
    ∃! Y : Matrix (Fin d₂) (Fin d₂) ℂ,
      Y ∈ lieTangent H₂ hClosed₂ ∧
      ∀ t : ℝ, ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1 :
        Matrix (Fin d₂) (Fin d₂) ℂ) = NormedSpace.exp (t • Y) := by
  let γ : ℝ → H₂ := fun t ↦ π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩
  have hγ_cont : Continuous γ :=
    hπ_cont.comp (continuous_induced_rng.mpr (continuous_induced_rng.mpr
      (continuous_matrix_exp.comp (continuous_id.smul continuous_const))))
  have hγ_zero : γ 0 = 1 := by
    have h1 : (⟨expUnitary ((0 : ℝ) • X.1) (skew_real_smul 0 X.2.1), X.2.2 0⟩ : H₁) = 1 :=
      Subtype.ext (Subtype.ext (by simp [NormedSpace.exp_zero]))
    dsimp only [γ]; rw [h1, map_one]
  have hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
    intro s t
    have hmul :
        (⟨expUnitary ((s + t) • X.1) (skew_real_smul (s + t) X.2.1), X.2.2 (s + t)⟩ : H₁) =
        ⟨expUnitary (s • X.1) (skew_real_smul s X.2.1), X.2.2 s⟩ *
          ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩ := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((s + t) • X.1) = NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
      rw [add_smul, Matrix.exp_add_of_commute]
      exact Commute.smul_left (Commute.smul_right rfl t) s
    dsimp only [γ]; rw [hmul, map_mul]
  exact exists_unique_oneParam_lieTangent_qhbd H₂ hClosed₂ hγ_cont hγ_zero hγ_add

private def pushLieTangentFun
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π)
    (X : lieTangent H₁ hClosed₁) : lieTangent H₂ hClosed₂ :=
  ⟨Classical.choose (exists_pushLieTangent_curve H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X),
    (Classical.choose_spec (exists_pushLieTangent_curve H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X)).1.1⟩

private lemma pushLieTangentFun_exp
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π)
    (X : lieTangent H₁ hClosed₁) (t : ℝ) :
    ((π ⟨expUnitary (t • X.1) (skew_real_smul t X.2.1), X.2.2 t⟩).1 :
      Matrix (Fin d₂) (Fin d₂) ℂ) =
      NormedSpace.exp (t • (pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X).1) :=
  (Classical.choose_spec (exists_pushLieTangent_curve H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X)).1.2 t

private lemma pushLieTangentFun_smul
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π)
    (c : ℝ) (X : lieTangent H₁ hClosed₁) :
    pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont (c • X) =
      c • pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X := by
  apply Subtype.ext
  refine mat_eq_of_forall_exp_eq_qhbd fun t ↦ ?_
  change NormedSpace.exp (t • (pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont (c • X)).1) =
    NormedSpace.exp (t • (c • (pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X).1))
  rw [← pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont (c • X) t,
    smul_smul, ← pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X (t * c)]
  congr 3
  exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul t c X.1)))

private lemma pushLieTangentFun_add
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π)
    (X₁ X₂ : lieTangent H₁ hClosed₁) :
    pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont (X₁ + X₂) =
      pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X₁ +
        pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X₂ := by
  set dπ := pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont
  apply Subtype.ext
  refine mat_eq_of_forall_exp_eq_qhbd fun t ↦ ?_
  change NormedSpace.exp (t • (dπ (X₁ + X₂)).1) =
    NormedSpace.exp (t • ((dπ X₁).1 + (dπ X₂).1))
  let a₁ : ℕ → H₁ := fun n ↦
    ⟨expUnitary ((1 / (n + 1 : ℝ)) • (t • X₁.1))
        (skew_real_smul _ (skew_real_smul t X₁.2.1)),
      by
        have heq : expUnitary ((1 / (n + 1 : ℝ)) • (t • X₁.1))
            (skew_real_smul _ (skew_real_smul t X₁.2.1)) =
            expUnitary (((1 / (n + 1 : ℝ)) * t) • X₁.1) (skew_real_smul _ X₁.2.1) :=
          Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
        rw [heq]; exact X₁.2.2 _⟩
  let a₂ : ℕ → H₁ := fun n ↦
    ⟨expUnitary ((1 / (n + 1 : ℝ)) • (t • X₂.1))
        (skew_real_smul _ (skew_real_smul t X₂.2.1)),
      by
        have heq : expUnitary ((1 / (n + 1 : ℝ)) • (t • X₂.1))
            (skew_real_smul _ (skew_real_smul t X₂.2.1)) =
            expUnitary (((1 / (n + 1 : ℝ)) * t) • X₂.1) (skew_real_smul _ X₂.2.1) :=
          Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
        rw [heq]; exact X₂.2.2 _⟩
  let seq₁ : ℕ → H₁ := fun n ↦ (a₁ n * a₂ n) ^ (n + 1)
  let lim₁ : H₁ :=
    ⟨expUnitary (t • (X₁ + X₂).1) (skew_real_smul t (X₁ + X₂).2.1), (X₁ + X₂).2.2 t⟩
  have htrot₁ : Tendsto seq₁ atTop (𝓝 lim₁) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have ht := unitary_lie_trotter (skew_real_smul t X₁.2.1) (skew_real_smul t X₂.2.1)
    have hlim_eq : expUnitary (t • X₁.1 + t • X₂.1)
        (skew_add (skew_real_smul t X₁.2.1) (skew_real_smul t X₂.2.1)) = lim₁.1 :=
      Subtype.ext (congrArg NormedSpace.exp (smul_add t X₁.1 X₂.1).symm)
    rwa [hlim_eq] at ht
  have hL : Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
      atTop (𝓝 (NormedSpace.exp (t • (dπ (X₁ + X₂)).1))) := by
    have hc := (((continuous_subtype_val.comp continuous_subtype_val).comp
      hπ_cont).tendsto lim₁).comp htrot₁
    change Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
      atTop (𝓝 ((π lim₁).1 : Matrix (Fin d₂) (Fin d₂) ℂ)) at hc
    dsimp only [lim₁] at hc
    rwa [pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont (X₁ + X₂) t] at hc
  have htrot₂ := unitary_lie_trotter
    (skew_real_smul t (dπ X₁).2.1) (skew_real_smul t (dπ X₂).2.1)
  have hR : Tendsto (fun n : ℕ ↦ ((π (seq₁ n)).1 : Matrix (Fin d₂) (Fin d₂) ℂ))
      atTop (𝓝 (NormedSpace.exp (t • ((dπ X₁).1 + (dπ X₂).1)))) := by
    have hmat := (continuous_subtype_val.tendsto _).comp htrot₂
    have hlim2 : ((expUnitary (t • (dπ X₁).1 + t • (dπ X₂).1)
        (skew_add (skew_real_smul t (dπ X₁).2.1) (skew_real_smul t (dπ X₂).2.1)) :
        Matrix.unitaryGroup (Fin d₂) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ) =
        NormedSpace.exp (t • ((dπ X₁).1 + (dπ X₂).1)) :=
      congrArg NormedSpace.exp (smul_add t (dπ X₁).1 (dπ X₂).1).symm
    rw [hlim2] at hmat
    refine hmat.congr fun n ↦ ?_
    dsimp only [seq₁]
    rw [map_pow, map_mul]
    change (((expUnitary ((1 / (n + 1 : ℝ)) • (t • (dπ X₁).1)) _ *
      expUnitary ((1 / (n + 1 : ℝ)) • (t • (dπ X₂).1)) _) ^ (n + 1) :
        Matrix.unitaryGroup (Fin d₂) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ) = _
    have he1 : expUnitary ((1 / (n + 1 : ℝ)) • (t • (dπ X₁).1))
        (skew_real_smul _ (skew_real_smul t (dπ X₁).2.1)) = (π (a₁ n)).1 := by
      apply Subtype.ext
      change NormedSpace.exp ((1 / (n + 1 : ℝ)) • (t • (dπ X₁).1)) = _
      rw [smul_smul, ← pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X₁
        ((1 / (n + 1 : ℝ)) * t)]
      congr 3
      exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _).symm))
    have he2 : expUnitary ((1 / (n + 1 : ℝ)) • (t • (dπ X₂).1))
        (skew_real_smul _ (skew_real_smul t (dπ X₂).2.1)) = (π (a₂ n)).1 := by
      apply Subtype.ext
      change NormedSpace.exp ((1 / (n + 1 : ℝ)) • (t • (dπ X₂).1)) = _
      rw [smul_smul, ← pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont X₂
        ((1 / (n + 1 : ℝ)) * t)]
      congr 3
      exact Subtype.ext (Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _).symm))
    rw [he1, he2]; rfl
  exact tendsto_nhds_unique hL hR

private def pushLieTangentLinearMap
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ))
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π) :
    lieTangent H₁ hClosed₁ →ₗ[ℝ] lieTangent H₂ hClosed₂ where
  toFun := pushLieTangentFun H₁ hClosed₁ H₂ hClosed₂ π hπ_cont
  map_add' := pushLieTangentFun_add H₁ hClosed₁ H₂ hClosed₂ π hπ_cont
  map_smul' := pushLieTangentFun_smul H₁ hClosed₁ H₂ hClosed₂ π hπ_cont

private lemma pushLieTangentLinearMap_bijective
    {d₁ d₂ : ℕ}
    (H₁ : Subgroup (Matrix.unitaryGroup (Fin d₁) ℂ)) [CompactSpace H₁]
    (hClosed₁ : IsClosed (H₁ : Set (Matrix.unitaryGroup (Fin d₁) ℂ)))
    (H₂ : Subgroup (Matrix.unitaryGroup (Fin d₂) ℂ))
    (hClosed₂ : IsClosed (H₂ : Set (Matrix.unitaryGroup (Fin d₂) ℂ)))
    (π : H₁ →* H₂) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hker_fin : (π.ker : Set H₁).Finite) :
    Function.Bijective (pushLieTangentLinearMap H₁ hClosed₁ H₂ hClosed₂ π hπ_cont) := by
  set f := pushLieTangentLinearMap H₁ hClosed₁ H₂ hClosed₂ π hπ_cont
  have hinj : Function.Injective f := by
    obtain ⟨V₁, _, _, hV₁_open, h1V₁, _, _, _, _, _, _, _, hinj2, _, _, _, _, _⟩ :=
      exists_finite_ker_small_field_neighborhoods π hπ_cont hπ_surj hker_fin
    intro X₁ X₂ heq
    let D : lieTangent H₁ hClosed₁ := X₁ - X₂
    have hD_val : (f D).1 = 0 := by
      have h0 : f D = 0 := by rw [map_sub, heq, sub_self]
      exact congrArg Subtype.val h0
    let γD : ℝ → H₁ := fun t ↦ ⟨expUnitary (t • D.1) (skew_real_smul t D.2.1), D.2.2 t⟩
    have hγD_cont : Continuous γD :=
      continuous_induced_rng.mpr (continuous_induced_rng.mpr
        (continuous_matrix_exp.comp (continuous_id.smul continuous_const)))
    have hγD_0 : γD 0 = 1 :=
      Subtype.ext (Subtype.ext (by dsimp only [γD, expUnitary]; simp [NormedSpace.exp_zero]))
    have hD_ker : ∀ t : ℝ, γD t ∈ π.ker := by
      intro t
      rw [MonoidHom.mem_ker]
      apply Subtype.ext; apply Subtype.ext
      have h := pushLieTangentFun_exp H₁ hClosed₁ H₂ hClosed₂ π hπ_cont D t
      change ((π (γD t)).1 : Matrix (Fin d₂) (Fin d₂) ℂ) = NormedSpace.exp (t • (f D).1) at h
      rw [hD_val, smul_zero, NormedSpace.exp_zero] at h
      exact h
    have hmem0 : (0 : ℝ) ∈ γD ⁻¹' V₁ := by change γD 0 ∈ V₁; rw [hγD_0]; exact h1V₁
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (hV₁_open.preimage hγD_cont) 0 hmem0
    set t₁ : ℝ := min (ε / 2) (1 / (10 * (frobNorm D.1 + 1)))
    have hden : 0 < 10 * (frobNorm D.1 + 1) := by linarith [frobNorm_nonneg D.1]
    have ht₁_pos : 0 < t₁ := lt_min (half_pos hε_pos) (one_div_pos.mpr hden)
    have ht₁_V₁ : γD t₁ ∈ V₁ := by
      apply hε_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have ht₁_eq1 : γD t₁ = 1 := by
      have hπ1 : π (γD t₁ * 1) = π ((1 : H₁) * 1) := by
        rw [mul_one, mul_one, MonoidHom.mem_ker.mp (hD_ker t₁), map_one]
      simpa using hinj2 (γD t₁) ht₁_V₁ 1 h1V₁ 1 h1V₁ 1 h1V₁ hπ1
    have hexp_D0 : NormedSpace.exp (t₁ • D.1) =
        NormedSpace.exp (t₁ • (0 : Matrix (Fin d₁) (Fin d₁) ℂ)) := by
      rw [smul_zero, NormedSpace.exp_zero]
      exact congrArg (fun u : H₁ ↦ ((u.1 : Matrix.unitaryGroup (Fin d₁) ℂ) :
        Matrix (Fin d₁) (Fin d₁) ℂ)) ht₁_eq1
    have ht₁_norm : frobNorm (t₁ • D.1) ≤ 1 / 10 := by
      rw [frobNorm_smul, abs_of_pos ht₁_pos]
      have hle : t₁ ≤ 1 / (10 * (frobNorm D.1 + 1)) := min_le_right _ _
      calc t₁ * frobNorm D.1
          ≤ (1 / (10 * (frobNorm D.1 + 1))) * frobNorm D.1 :=
            mul_le_mul_of_nonneg_right hle (frobNorm_nonneg _)
        _ ≤ 1 / 10 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hden]
            linarith [frobNorm_nonneg D.1]
    have hD0 : D.1 = 0 := mat_eq_of_exp_eq_small_qhbd ht₁_pos.ne' ht₁_norm (by simp) hexp_D0
    exact sub_eq_zero.mp (Subtype.ext hD0)
  have hfin_eq := lieTangent_finrank_eq_of_finite_ker_surjective H₁ hClosed₁ H₂ hClosed₂
    π hπ_cont hπ_surj hker_fin
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩

private def faithfulRangeMulEquiv
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) :
    G_sc ≃* faithfulRange F_sc :=
  MulEquiv.ofBijective (repToUnitaryHom F_sc.rep).rangeRestrict
    ⟨fun _ _ h ↦ F_sc.faithful
        (congrArg (fun u : faithfulRange F_sc ↦ (u.1 : Matrix (Fin d_sc) (Fin d_sc) ℂ)) h),
      (repToUnitaryHom F_sc.rep).rangeRestrict_surjective⟩

private lemma continuous_faithfulRangeMulEquiv_symm
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) :
    Continuous ((faithfulRangeMulEquiv F_sc).symm : faithfulRange F_sc → G_sc) := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hcont_to : Continuous (faithfulRangeMulEquiv F_sc : G_sc → faithfulRange F_sc) :=
    (continuous_repToUnitaryHom F_sc.rep).subtype_mk _
  have heq : ((faithfulRangeMulEquiv F_sc).symm : faithfulRange F_sc → G_sc) ⁻¹' C =
      (faithfulRangeMulEquiv F_sc) '' C := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hu
      exact ⟨(faithfulRangeMulEquiv F_sc).symm u, hu,
        (faithfulRangeMulEquiv F_sc).apply_symm_apply u⟩
    · rintro ⟨g, hg, rfl⟩
      simpa using hg
  rw [heq]
  exact (hC.isCompact.image hcont_to).isClosed

/-- **`QHBD1a-def` (`coverLieEquiv` — Canonical Finite-Kernel Lie-Algebra Pushforward):**
    For any `F_sc : FaithfulGaugeCarrier G_sc d_sc`, `L : IsCompactConnectedSimpleLieGroup G`, and
    continuous surjective `π : G_sc →* carrierRange L` with `(π.ker : Set G_sc).Finite`, pushes
    one-parameter subgroups of `F_sc.lieAlg` forward along `π` to obtain the canonical `ℝ`-linear
    isomorphism `F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L)`. -/
def coverLieEquiv
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L) :=
  let eqvF := faithfulRangeMulEquiv F_sc
  let π_FL : faithfulRange F_sc →* carrierRange L := π.comp eqvF.symm.toMonoidHom
  have hπFL_cont : Continuous π_FL := hπ_cont.comp (continuous_faithfulRangeMulEquiv_symm F_sc)
  have hπFL_surj : Function.Surjective π_FL := hπ_surj.comp eqvF.symm.surjective
  have hπFL_ker : (π_FL.ker : Set (faithfulRange F_sc)).Finite :=
    (hker_fin.image eqvF).subset fun u hu ↦ ⟨eqvF.symm u, hu, eqvF.apply_symm_apply u⟩
  (LinearEquiv.ofEq F_sc.lieAlg
      (lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc))
      (faithfulGaugeCarrier_lieAlg_eq_lieTangent F_sc)).trans
    (LinearEquiv.ofBijective
      (pushLieTangentLinearMap
        (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
        (carrierRange L) (isClosed_carrierRange L) π_FL hπFL_cont)
      (pushLieTangentLinearMap_bijective
        (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
        (carrierRange L) (isClosed_carrierRange L) π_FL hπFL_cont hπFL_surj hπFL_ker))

/-- **`QHBD1a` (`coverLieEquiv_exp_and_commutator` — zero open hypotheses):**
    `Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin` satisfies:
    1. Exact one-parameter exponential intertwining: whenever `F_sc.rep.ρ g = exp(t • X.1)`,
       `((π g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = exp(t • (Φ X).1)`;
    2. Exact matrix commutator preservation `[Φ A, Φ B] = Φ [A, B]`;
    3. Polarized Frobenius-inner-product Killing proportionality
       `F_sc.c_R * frobInner A.1 B.1 = killingRatio L * frobInner (Φ A).1 (Φ B).1`. -/
theorem coverLieEquiv_exp_and_commutator
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    (∀ (X : F_sc.lieAlg) (g : G_sc) (t : ℝ),
      F_sc.rep.ρ g = NormedSpace.exp (t • X.1) →
      ((π g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (t • (Φ X).1)) ∧
    (∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1) ∧
    (∀ A B : F_sc.lieAlg,
      F_sc.c_R * frobInner A.1 B.1 = killingRatio L * frobInner (Φ A).1 (Φ B).1) := by
  intro Φ
  let eqvF := faithfulRangeMulEquiv F_sc
  let π_FL : faithfulRange F_sc →* carrierRange L := π.comp eqvF.symm.toMonoidHom
  have hπFL_cont : Continuous π_FL := hπ_cont.comp (continuous_faithfulRangeMulEquiv_symm F_sc)
  let eqSub := LinearEquiv.ofEq F_sc.lieAlg
    (lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc))
    (faithfulGaugeCarrier_lieAlg_eq_lieTangent F_sc)
  let dπ := pushLieTangentLinearMap
    (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
    (carrierRange L) (isClosed_carrierRange L) π_FL hπFL_cont
  have hΦ_eq : ∀ X : F_sc.lieAlg, Φ X = dπ (eqSub X) := fun _ ↦ rfl
  have hexp : ∀ (X : F_sc.lieAlg) (g : G_sc) (t : ℝ),
      F_sc.rep.ρ g = NormedSpace.exp (t • X.1) →
      ((π g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp (t • (Φ X).1) := by
    intro X g t hg
    let X' := eqSub X
    have hX'_val : X'.1 = X.1 := rfl
    have hcurve_eq : (⟨expUnitary (t • X'.1) (skew_real_smul t X'.2.1), X'.2.2 t⟩ :
        faithfulRange F_sc) = eqvF g := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp (t • X.1) = F_sc.rep.ρ g
      exact hg.symm
    have h1 := pushLieTangentFun_exp
      (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
      (carrierRange L) (isClosed_carrierRange L) π_FL hπFL_cont X' t
    rw [hcurve_eq] at h1
    have hπ_eq : π_FL (eqvF g) = π g := by
      dsimp only [π_FL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [eqvF.symm_apply_apply]
    rw [hπ_eq] at h1
    exact h1
  have hbrack : ∀ A B : F_sc.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1 := by
    intro A B
    have hcomm := lieTangentEquiv_map_commutator
      (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
      (carrierRange L) (isClosed_carrierRange L) π_FL dπ
      (pushLieTangentFun_exp (faithfulRange F_sc) (isClosed_faithfulRange F_sc)
        (carrierRange L) (isClosed_carrierRange L) π_FL hπFL_cont)
      (eqSub A) (eqSub B)
    exact hcomm
  have hfrob : ∀ A B : F_sc.lieAlg,
      F_sc.c_R * frobInner A.1 B.1 = killingRatio L * frobInner (Φ A).1 (Φ B).1 := by
    intro A B
    have hsq_add := killingMatched_frobNorm_sq_eq F_sc L Φ hbrack (A + B)
    have hsq_A := killingMatched_frobNorm_sq_eq F_sc L Φ hbrack A
    have hsq_B := killingMatched_frobNorm_sq_eq F_sc L Φ hbrack B
    rw [map_add] at hsq_add
    have hexp1 : frobNorm (A + B).1 ^ 2 =
        frobNorm A.1 ^ 2 + 2 * frobInner A.1 B.1 + frobNorm B.1 ^ 2 := by
      change frobNorm (A.1 + B.1) ^ 2 = _
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_symm B.1 A.1,
        frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq]
      ring
    have hexp2 : frobNorm (Φ A + Φ B).1 ^ 2 =
        frobNorm (Φ A).1 ^ 2 + 2 * frobInner (Φ A).1 (Φ B).1 + frobNorm (Φ B).1 ^ 2 := by
      change frobNorm ((Φ A).1 + (Φ B).1) ^ 2 = _
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
        frobInner_add_right, frobInner_symm (Φ B).1 (Φ A).1,
        frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq]
      ring
    rw [hexp1, hexp2] at hsq_add
    linarith
  exact ⟨hexp, hbrack, hfrob⟩

/-- Degree-`(2, 2)` quartic cross-polynomial in `(A + E)^4`:
    `A^2 E^2 + A E^2 A + E^2 A^2 + E A^2 E + A E A E + E A E A`. -/
def quarticTadpoleCross {d : ℕ} (A E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A ^ 2 * E ^ 2 + A * E ^ 2 * A + E ^ 2 * A ^ 2 + E * A ^ 2 * E +
    A * E * A * E + E * A * E * A

private lemma re_trace_sq_eq_neg_frobNorm_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hsk : Mᴴ = -M) :
    (Matrix.trace (M ^ 2)).re = -frobNorm M ^ 2 := by
  have hsq : M ^ 2 = -(Mᴴ * M) := by
    rw [sq, hsk, Matrix.neg_mul, neg_neg]
  rw [hsq, Matrix.trace_neg, trace_conjTranspose_mul_self_eq, frobInner_self_eq_frobNorm_sq,
    Complex.neg_re, Complex.ofReal_re]

/-- **`QHBD1b-1` (`quarticTadpoleCross_eq_six_sq_add_commutator_sq` — zero open hypotheses):**
    For all `d × d` complex matrices `A, E`, the trace of the `6` degree-`(2, 2)` quartic cross
    terms decomposes into `6 * Tr(A^2 * E^2) + Tr((A * E - E * A)^2)`. -/
theorem quarticTadpoleCross_eq_six_sq_add_commutator_sq
    {d : ℕ} (A E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (quarticTadpoleCross A E) =
      6 * Matrix.trace (A ^ 2 * E ^ 2) + Matrix.trace ((A * E - E * A) ^ 2) := by
  have hc1 : Matrix.trace (A * E ^ 2 * A) = Matrix.trace (A ^ 2 * E ^ 2) := by
    rw [Matrix.trace_mul_comm (A * E ^ 2) A, ← Matrix.mul_assoc, ← sq A]
  have hc2 : Matrix.trace (E ^ 2 * A ^ 2) = Matrix.trace (A ^ 2 * E ^ 2) :=
    Matrix.trace_mul_comm (E ^ 2) (A ^ 2)
  have hc3 : Matrix.trace (E * A ^ 2 * E) = Matrix.trace (A ^ 2 * E ^ 2) := by
    rw [Matrix.trace_mul_comm (E * A ^ 2) E, ← Matrix.mul_assoc, ← sq E,
      Matrix.trace_mul_comm (E ^ 2) (A ^ 2)]
  have hc4 : Matrix.trace (E * A * E * A) = Matrix.trace (A * E * A * E) := by
    rw [Matrix.trace_mul_comm (E * A * E) A]
    simp only [Matrix.mul_assoc]
  have hcomm_sq : (A * E - E * A) ^ 2 =
      (A * E * A * E + E * A * E * A) - (A * E ^ 2 * A + E * A ^ 2 * E) := by
    rw [pow_two, sub_mul, mul_sub, mul_sub, sq E, sq A]
    simp only [Matrix.mul_assoc]
    abel
  unfold quarticTadpoleCross
  simp only [Matrix.trace_add]
  rw [hcomm_sq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, hc1, hc2, hc3, hc4]
  ring

/-- **`QHBD1b-2` (`killingMatched_commutator_sq_sub_eq_zero` — zero open hypotheses):**
    Under `Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin` and
    `r_K := killingCouplingRatio F_sc L`, the commutator part of the quartic tadpole cancels
    **identically mode-by-mode** across all `A, E : F_sc.lieAlg`:
    `r_K * Re Tr([A, E]^2) - Re Tr([Φ A, Φ E]^2) = 0`. -/
theorem killingMatched_commutator_sq_sub_eq_zero
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (A E : F_sc.lieAlg) :
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    killingCouplingRatio F_sc L * (Matrix.trace ((A.1 * E.1 - E.1 * A.1) ^ 2)).re -
      (Matrix.trace (((Φ A).1 * (Φ E).1 - (Φ E).1 * (Φ A).1) ^ 2)).re = 0 := by
  intro Φ
  have hprops := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  let C_sc : F_sc.lieAlg := ⟨A.1 * E.1 - E.1 * A.1, F_sc.hLie_brack A.1 A.2 E.1 E.2⟩
  have hΦC : (Φ C_sc).1 = (Φ A).1 * (Φ E).1 - (Φ E).1 * (Φ A).1 := hprops.2.1 A E
  have hsk1 : C_sc.1ᴴ = -C_sc.1 := F_sc.hLie_skew C_sc.1 C_sc.2
  have hsk2 : (Φ C_sc).1ᴴ = -(Φ C_sc).1 := lieTangent_skew (Φ C_sc).2
  change killingCouplingRatio F_sc L * (Matrix.trace (C_sc.1 ^ 2)).re -
    (Matrix.trace (((Φ A).1 * (Φ E).1 - (Φ E).1 * (Φ A).1) ^ 2)).re = 0
  rw [← hΦC, re_trace_sq_eq_neg_frobNorm_sq hsk1, re_trace_sq_eq_neg_frobNorm_sq hsk2]
  have hmatch := killingMatched_frobNorm_sq_eq F_sc L Φ hprops.2.1 C_sc
  unfold killingCouplingRatio
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  field_simp [hk_pos.ne']
  linarith

/-- Basis independence of `∑ i, (e i).1 ^ 2` across Frobenius-orthonormal spanning families of any
    submodule `V ≤ M_d(ℂ)`. -/
theorem casimirSqSum_basis_indep {d k₁ k₂ : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e₁ : Fin k₁ → V) (he₁ : IsFrobOrthonormal e₁)
    (hspan₁ : ∀ w : V, w.1 = linComb e₁ (fun i ↦ frobInner (e₁ i).1 w.1))
    (e₂ : Fin k₂ → V) (he₂ : IsFrobOrthonormal e₂)
    (hspan₂ : ∀ w : V, w.1 = linComb e₂ (fun j ↦ frobInner (e₂ j).1 w.1)) :
    (∑ i : Fin k₁, (e₁ i).1 ^ 2) = ∑ j : Fin k₂, (e₂ j).1 ^ 2 := by
  have _ := he₁
  have hexp₁ : ∀ i : Fin k₁,
      (e₁ i).1 = ∑ j : Fin k₂, frobInner (e₂ j).1 (e₁ i).1 • (e₂ j).1 :=
    fun i ↦ hspan₂ (e₁ i)
  have horth_row : ∀ j₁ j₂ : Fin k₂,
      (∑ i : Fin k₁, frobInner (e₂ j₁).1 (e₁ i).1 * frobInner (e₂ j₂).1 (e₁ i).1) =
        if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have hsym : (∑ i : Fin k₁, frobInner (e₂ j₁).1 (e₁ i).1 * frobInner (e₂ j₂).1 (e₁ i).1) =
        ∑ i : Fin k₁, frobInner (e₁ i).1 (e₂ j₁).1 * frobInner (e₁ i).1 (e₂ j₂).1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [frobInner_symm (e₂ j₁).1 (e₁ i).1, frobInner_symm (e₂ j₂).1 (e₁ i).1]
    rw [hsym, ← frobInner_parseval hspan₁ (e₂ j₁).2 (e₂ j₂).1]
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceIte, frobInner_self_eq_frobNorm_sq, he₂.1 j₁, one_pow]
    · simp only [h, ↓reduceIte, he₂.2 j₁ j₂ h]
  calc (∑ i : Fin k₁, (e₁ i).1 ^ 2)
      = ∑ i : Fin k₁,
          (∑ j₁ : Fin k₂, frobInner (e₂ j₁).1 (e₁ i).1 • (e₂ j₁).1) *
            (∑ j₂ : Fin k₂, frobInner (e₂ j₂).1 (e₁ i).1 • (e₂ j₂).1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sq, ← hexp₁ i]
    _ = ∑ i : Fin k₁, ∑ j₁ : Fin k₂, ∑ j₂ : Fin k₂,
          (frobInner (e₂ j₁).1 (e₁ i).1 * frobInner (e₂ j₂).1 (e₁ i).1) •
            ((e₂ j₁).1 * (e₂ j₂).1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₂ _ ↦ smul_mul_smul_comm _ _ _ _
    _ = ∑ j₁ : Fin k₂, ∑ j₂ : Fin k₂,
          (∑ i : Fin k₁, frobInner (e₂ j₁).1 (e₁ i).1 * frobInner (e₂ j₂).1 (e₁ i).1) •
            ((e₂ j₁).1 * (e₂ j₂).1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₂ _ ↦ (Finset.sum_smul).symm
    _ = ∑ j₁ : Fin k₂, (e₂ j₁).1 ^ 2 := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_eq_single j₁]
        · rw [horth_row j₁ j₁]; simp only [↓reduceIte, one_smul, sq]
        · intro j₂ _ hj₂
          rw [horth_row j₁ j₂]
          simp only [Ne.symm hj₂, ↓reduceIte, zero_smul]
        · intro h; exact absurd (Finset.mem_univ j₁) h

private lemma casimirPullback_comm_of_commutator_map
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ}
    (Ψ : lieTangent (carrierRange L) (isClosed_carrierRange L) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ)
    (hΨ_brack : ∀ Z Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      Ψ ⟨Z.1 * Y.1 - Y.1 * Z.1, lieTangent_commutator_mem Z.2 Y.2⟩ =
        Ψ Z * Ψ Y - Ψ Y * Ψ Z)
    (Z : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    Ψ Z * (∑ i : Fin (lieDim L), (Ψ (canonicalLieBasis L i)) ^ 2) =
      (∑ i : Fin (lieDim L), (Ψ (canonicalLieBasis L i)) ^ 2) * Ψ Z := by
  let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  let e := canonicalLieBasis L
  let c : Fin (lieDim L) → Fin (lieDim L) → ℝ :=
    fun i j ↦ frobInner (e j).1 (Z.1 * (e i).1 - (e i).1 * Z.1)
  have hc_anti : ∀ i j : Fin (lieDim L), c j i = -c i j := by
    intro i j
    dsimp only [c]
    have h1 : Z.1 * (e j).1 - (e j).1 * Z.1 = (-1 : ℝ) • ((e j).1 * Z.1 - Z.1 * (e j).1) := by
      simp
    have h2 : Z.1 * (e i).1 - (e i).1 * Z.1 = (-1 : ℝ) • ((e i).1 * Z.1 - Z.1 * (e i).1) := by
      simp
    rw [h1, h2, frobInner_smul_right, frobInner_smul_right,
      frobInner_commutator_swap_basis (lieTangent_skew Z.2)]
    ring
  have hbr_i : ∀ i : Fin (lieDim L),
      Ψ Z * Ψ (e i) - Ψ (e i) * Ψ Z = ∑ j : Fin (lieDim L), c i j • Ψ (e j) := by
    intro i
    let B_i : 𝔤 := ⟨Z.1 * (e i).1 - (e i).1 * Z.1, lieTangent_commutator_mem Z.2 (e i).2⟩
    have hspan_B : B_i = ∑ j : Fin (lieDim L), c i j • e j := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower]
      exact span_canonicalLieBasis L B_i
    rw [← hΨ_brack Z (e i)]
    change Ψ B_i = _
    rw [hspan_B, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul Ψ (c i j) (e j)
  have hdiff : Ψ Z * (∑ i : Fin (lieDim L), (Ψ (e i)) ^ 2) -
      (∑ i : Fin (lieDim L), (Ψ (e i)) ^ 2) * Ψ Z = 0 := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    have hstep1 : (∑ i : Fin (lieDim L),
          (Ψ Z * (Ψ (e i)) ^ 2 - (Ψ (e i)) ^ 2 * Ψ Z)) =
        (∑ i : Fin (lieDim L), ∑ j : Fin (lieDim L), c i j • (Ψ (e j) * Ψ (e i))) +
          ∑ i : Fin (lieDim L), ∑ j : Fin (lieDim L), c i j • (Ψ (e i) * Ψ (e j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hleib : Ψ Z * (Ψ (e i)) ^ 2 - (Ψ (e i)) ^ 2 * Ψ Z =
          (Ψ Z * Ψ (e i) - Ψ (e i) * Ψ Z) * Ψ (e i) +
            Ψ (e i) * (Ψ Z * Ψ (e i) - Ψ (e i) * Ψ Z) := by
        rw [sq, sub_mul, mul_sub]
        simp only [Matrix.mul_assoc]
        abel
      rw [hleib, hbr_i i, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ Algebra.smul_mul_assoc _ _ _
      · exact Finset.sum_congr rfl fun j _ ↦ Algebra.mul_smul_comm _ _ _
    rw [hstep1]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← add_smul, hc_anti i j, add_neg_cancel, zero_smul]
  exact sub_eq_zero.mp hdiff

private def projPullLie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ}
    (Ψ : lieTangent (carrierRange L) (isClosed_carrierRange L) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 X • Ψ (canonicalLieBasis L i)

private lemma projPullLie_eq_of_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ}
    (Ψ : lieTangent (carrierRange L) (isClosed_carrierRange L) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ)
    {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    projPullLie L Ψ X = Ψ ⟨X, hX⟩ := by
  have hexp : (⟨X, hX⟩ : lieTangent (carrierRange L) (isClosed_carrierRange L)) =
      ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 X • canonicalLieBasis L i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower]
    exact span_canonicalLieBasis L ⟨X, hX⟩
  rw [hexp, map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ map_smul Ψ _ _).symm

/-- **`QHBD1c-1` (`exists_casimirTadpoleScalar_schur_unique` — zero open hypotheses):**
    For **every** `F_sc : FaithfulGaugeCarrier G_sc d_sc` (irreducible OR reducible, including
    `Spin(4k)` Dirac `S⁺ ⊕ S⁻` and Peter–Weyl `UnivCover L`), the Casimir sum
    `C_sc := ∑ i, ((Φ.symm (canonicalLieBasis L i)).1) ^ 2` commutes with every matrix in
    `F_sc.lieAlg`, and the symmetrized tadpole bilinear form is proportional to `frobInner` on
    `lieTangent (carrierRange L)` by a unique real scalar `κ`. -/
theorem exists_casimirTadpoleScalar_schur_unique
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    let C_sc : Matrix (Fin d_sc) (Fin d_sc) ℂ :=
      ∑ i : Fin (lieDim L), ((Φ.symm (canonicalLieBasis L i)).1) ^ 2
    (∀ W : F_sc.lieAlg, W.1 * C_sc = C_sc * W.1) ∧
    ∃ κ : ℝ, ∀ (X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
      (Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (hY : Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)),
        (killingCouplingRatio F_sc L / 2) *
          (Matrix.trace (((Φ.symm ⟨X, hX⟩).1 * (Φ.symm ⟨Y, hY⟩).1 +
            (Φ.symm ⟨Y, hY⟩).1 * (Φ.symm ⟨X, hX⟩).1) * C_sc)).re =
          κ * frobInner X Y := by
  intro Φ C_sc
  let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  let Ψ : 𝔤 →ₗ[ℝ] Matrix (Fin d_sc) (Fin d_sc) ℂ :=
    F_sc.lieAlg.subtype.comp Φ.symm.toLinearMap
  have hΨ_brack : ∀ Z Y : 𝔤,
      Ψ ⟨Z.1 * Y.1 - Y.1 * Z.1, lieTangent_commutator_mem Z.2 Y.2⟩ =
        Ψ Z * Ψ Y - Ψ Y * Ψ Z := by
    intro Z Y
    let A := Φ.symm Z
    let B := Φ.symm Y
    have hAB : (Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1 := hΦ_props.2.1 A B
    have hZA : Φ A = Z := Φ.apply_symm_apply Z
    have hYB : Φ B = Y := Φ.apply_symm_apply Y
    rw [hZA, hYB] at hAB
    have hsub_eq : (⟨Z.1 * Y.1 - Y.1 * Z.1, lieTangent_commutator_mem Z.2 Y.2⟩ : 𝔤) =
        Φ ⟨A.1 * B.1 - B.1 * A.1, F_sc.hLie_brack A.1 A.2 B.1 B.2⟩ :=
      Subtype.ext hAB.symm
    change (Φ.symm ⟨Z.1 * Y.1 - Y.1 * Z.1, lieTangent_commutator_mem Z.2 Y.2⟩).1 =
      A.1 * B.1 - B.1 * A.1
    rw [hsub_eq, Φ.symm_apply_apply]
  have hcomm_𝔤 : ∀ Z : 𝔤, Ψ Z * C_sc = C_sc * Ψ Z :=
    casimirPullback_comm_of_commutator_map L Ψ hΨ_brack
  have hcomm_W : ∀ W : F_sc.lieAlg, W.1 * C_sc = C_sc * W.1 := by
    intro W
    have h := hcomm_𝔤 (Φ W)
    change (Φ.symm (Φ W)).1 * C_sc = C_sc * (Φ.symm (Φ W)).1 at h
    rwa [Φ.symm_apply_apply] at h
  let r_K := killingCouplingRatio F_sc L
  let P := projPullLie L Ψ
  have hP_add : ∀ X₁ X₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ, P (X₁ + X₂) = P X₁ + P X₂ := by
    intro X₁ X₂
    dsimp only [P, projPullLie]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [frobInner_add_right, add_smul]
  have hP_smul : ∀ (c : ℝ) (X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ), P (c • X) = c • P X := by
    intro c X
    dsimp only [P, projPullLie]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [frobInner_smul_right, smul_smul]
  let B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ → ℝ :=
    fun X Y ↦ (r_K / 2) * (Matrix.trace ((P X * P Y + P Y * P X) * C_sc)).re
  have hB_symm : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, B X Y = B Y X := fun X _ Y _ ↦ by
    dsimp only [B]; rw [add_comm (P X * P Y) (P Y * P X)]
  have hB_add_left : ∀ X₁ ∈ 𝔤, ∀ X₂ ∈ 𝔤, ∀ Y ∈ 𝔤, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y := by
    intro X₁ _ X₂ _ Y _
    dsimp only [B]
    have hm : (P (X₁ + X₂) * P Y + P Y * P (X₁ + X₂)) * C_sc =
        (P X₁ * P Y + P Y * P X₁) * C_sc + (P X₂ * P Y + P Y * P X₂) * C_sc := by
      rw [hP_add, add_mul (P X₁) (P X₂) (P Y), mul_add (P Y) (P X₁) (P X₂),
        add_add_add_comm, add_mul]
    rw [hm, Matrix.trace_add, Complex.add_re, mul_add]
  have hB_smul_left : ∀ (c : ℝ), ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, B (c • X) Y = c * B X Y := by
    intro c X _ Y _
    dsimp only [B]
    have hm : (P (c • X) * P Y + P Y * P (c • X)) * C_sc =
        c • ((P X * P Y + P Y * P X) * C_sc) := by
      rw [hP_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add,
        Algebra.smul_mul_assoc]
    rw [hm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  have hB_mem_eq : ∀ {X Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ} (hX : X ∈ 𝔤) (hY : Y ∈ 𝔤),
      B X Y = r_K * (Matrix.trace (Ψ ⟨X, hX⟩ * Ψ ⟨Y, hY⟩ * C_sc)).re := by
    intro X Y hX hY
    dsimp only [B, P]
    rw [projPullLie_eq_of_mem L Ψ hX, projPullLie_eq_of_mem L Ψ hY, add_mul, Matrix.trace_add]
    have hcyc : Matrix.trace (Ψ ⟨Y, hY⟩ * Ψ ⟨X, hX⟩ * C_sc) =
        Matrix.trace (Ψ ⟨X, hX⟩ * Ψ ⟨Y, hY⟩ * C_sc) := by
      calc Matrix.trace (Ψ ⟨Y, hY⟩ * Ψ ⟨X, hX⟩ * C_sc)
          = Matrix.trace (Ψ ⟨Y, hY⟩ * (Ψ ⟨X, hX⟩ * C_sc)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Ψ ⟨X, hX⟩ * C_sc) * Ψ ⟨Y, hY⟩) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Ψ ⟨X, hX⟩ * (C_sc * Ψ ⟨Y, hY⟩)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Ψ ⟨X, hX⟩ * (Ψ ⟨Y, hY⟩ * C_sc)) := by rw [← hcomm_𝔤 ⟨Y, hY⟩]
        _ = Matrix.trace (Ψ ⟨X, hX⟩ * Ψ ⟨Y, hY⟩ * C_sc) := by rw [← Matrix.mul_assoc]
    rw [hcyc, Complex.add_re]
    ring
  have hB_ad : ∀ Z ∈ 𝔤, ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, B (Z * X - X * Z) Y + B X (Z * Y - Y * Z) = 0 := by
    intro Z hZ X hX Y hY
    have hZX : Z * X - X * Z ∈ 𝔤 := lieTangent_commutator_mem hZ hX
    have hZY : Z * Y - Y * Z ∈ 𝔤 := lieTangent_commutator_mem hZ hY
    rw [hB_mem_eq hZX hY, hB_mem_eq hX hZY, hΨ_brack ⟨Z, hZ⟩ ⟨X, hX⟩, hΨ_brack ⟨Z, hZ⟩ ⟨Y, hY⟩]
    let W := Ψ ⟨Z, hZ⟩
    let U := Ψ ⟨X, hX⟩
    let V := Ψ ⟨Y, hY⟩
    have htr0 : Matrix.trace ((W * U - U * W) * V * C_sc) +
        Matrix.trace (U * (W * V - V * W) * C_sc) = 0 := by
      rw [← Matrix.trace_add]
      have halg : (W * U - U * W) * V * C_sc + U * (W * V - V * W) * C_sc =
          W * (U * V * C_sc) - U * V * (W * C_sc) := by
        have h1 : (W * U - U * W) * V * C_sc = W * (U * V * C_sc) - U * (W * V * C_sc) := by
          rw [sub_mul, sub_mul]; simp only [Matrix.mul_assoc]
        have h2 : U * (W * V - V * W) * C_sc = U * (W * V * C_sc) - U * V * (W * C_sc) := by
          rw [mul_sub, sub_mul]; simp only [Matrix.mul_assoc]
        rw [h1, h2, sub_add_sub_cancel]
      rw [halg, hcomm_𝔤 ⟨Z, hZ⟩]
      have hcomm_tr : Matrix.trace (U * V * (C_sc * W)) = Matrix.trace (W * (U * V * C_sc)) := by
        calc Matrix.trace (U * V * (C_sc * W))
            = Matrix.trace ((U * V * C_sc) * W) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (W * (U * V * C_sc)) := Matrix.trace_mul_comm _ _
      rw [Matrix.trace_sub, hcomm_tr, sub_self]
    have hre0 : (Matrix.trace ((W * U - U * W) * V * C_sc)).re +
        (Matrix.trace (U * (W * V - V * W) * C_sc)).re = 0 := by
      rw [← Complex.add_re, htr0, Complex.zero_re]
    change r_K * (Matrix.trace ((W * U - U * W) * V * C_sc)).re +
        r_K * (Matrix.trace (U * (W * V - V * W) * C_sc)).re = 0
    rw [← mul_add, hre0, mul_zero]
  obtain ⟨κ, hκ⟩ := adInvariant_bilinear_schur_unique L B hB_symm hB_add_left hB_smul_left hB_ad
  refine ⟨hcomm_W, κ, fun X hX Y hY ↦ ?_⟩
  have hXY := hκ X hX Y hY
  dsimp only [B, P] at hXY
  rwa [projPullLie_eq_of_mem L Ψ hX, projPullLie_eq_of_mem L Ψ hY] at hXY

/-- Quotient carrier Casimir tadpole scalar `carrierTadpoleScalar L := lieDim L / L.repDim > 0`. -/
def carrierTadpoleScalar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  (lieDim L : ℝ) / (L.repDim : ℝ)

/-- Cover Casimir tadpole scalar `coverTadpoleScalar F_sc L π ... : ℝ` extracted via Schur
    uniqueness (`exists_casimirTadpoleScalar_schur_unique`). -/
def coverTadpoleScalar
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) : ℝ :=
  Classical.choose
    (exists_casimirTadpoleScalar_schur_unique F_sc L π hπ_cont hπ_surj hker_fin).2

/-- Canonical closed-form Makeenko–Polikarpov / Hasenfratz–Hasenfratz 1-loop coupling shift
    `Δβ_1loop = (r_K / 4) * (coverTadpoleScalar - carrierTadpoleScalar)` aligning
    `(G_sc, F_sc, r_K * β_G + Δβ_1loop)` with `(G, L.carrier, β_G)`. -/
def hasenfratzOneLoopShift
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) : ℝ :=
  (killingCouplingRatio F_sc L / 4) *
    (coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin - carrierTadpoleScalar L)

/-- **`QHBD1c-2` (`tadpoleScalars_and_hasenfratzShift_laws` — zero open hypotheses):**
    1. `0 < carrierTadpoleScalar L`, and for every `Y ∈ lieTangent (carrierRange L)`,
       `∑ i, Re Tr(Y^2 * (canonicalLieBasis L i).1 ^ 2) = carrierTadpoleScalar L * frobNorm Y ^ 2`;
    2. For every `Y : lieTangent (carrierRange L)`,
       `r_K * ∑ i, Re Tr((Φ.symm Y).1 ^ 2 * (Φ.symm e_i).1 ^ 2) =
         coverTadpoleScalar * frobNorm Y.1 ^ 2`;
    3. On any faithful pullback of `L.carrier` (`d_sc = L.repDim` and `F_sc.rep.ρ g = (π g).1.1`),
       `coverTadpoleScalar = carrierTadpoleScalar L` and `hasenfratzOneLoopShift = 0`. -/
theorem tadpoleScalars_and_hasenfratzShift_laws
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
    0 < carrierTadpoleScalar L ∧
    (∀ Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      (∑ i : Fin (lieDim L), (Matrix.trace (Y.1 ^ 2 * (canonicalLieBasis L i).1 ^ 2)).re) =
        carrierTadpoleScalar L * frobNorm Y.1 ^ 2) ∧
    (∀ Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      killingCouplingRatio F_sc L *
          (∑ i : Fin (lieDim L),
            (Matrix.trace ((Φ.symm Y).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re) =
        coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin * frobNorm Y.1 ^ 2) := by
  intro Φ
  have hm3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
  have hd2 : 2 ≤ L.repDim := L.hrepDim
  have hpos_car : 0 < carrierTadpoleScalar L := by
    unfold carrierTadpoleScalar
    exact div_pos (by exact_mod_cast (by omega : 0 < lieDim L))
      (by exact_mod_cast (by omega : 0 < L.repDim))
  have hcar_eq : ∀ Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      (∑ i : Fin (lieDim L), (Matrix.trace (Y.1 ^ 2 * (canonicalLieBasis L i).1 ^ 2)).re) =
        carrierTadpoleScalar L * frobNorm Y.1 ^ 2 := by
    intro Y
    have hsum_sq : (∑ i : Fin (lieDim L), (canonicalLieBasis L i).1 ^ 2) =
        (-(lieDim L : ℝ) / (L.repDim : ℝ)) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
      have hkf := sqSum_canonical_eq L
      unfold sqSum at hkf
      simpa only [sq] using hkf
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum_sq,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      re_trace_sq_eq_neg_frobNorm_sq (lieTangent_skew Y.2)]
    unfold carrierTadpoleScalar
    ring
  have hcov_eq : ∀ Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      killingCouplingRatio F_sc L *
          (∑ i : Fin (lieDim L),
            (Matrix.trace ((Φ.symm Y).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re) =
        coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin * frobNorm Y.1 ^ 2 := by
    intro Y
    have hspec := Classical.choose_spec
      (exists_casimirTadpoleScalar_schur_unique F_sc L π hπ_cont hπ_surj hker_fin).2
      Y.1 Y.2 Y.1 Y.2
    rw [frobInner_self_eq_frobNorm_sq] at hspec
    change (killingCouplingRatio F_sc L / 2) *
      (Matrix.trace (((Φ.symm Y).1 * (Φ.symm Y).1 + (Φ.symm Y).1 * (Φ.symm Y).1) *
        ∑ i : Fin (lieDim L), ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re =
      coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin * frobNorm Y.1 ^ 2 at hspec
    have htwo : ((Φ.symm Y).1 * (Φ.symm Y).1 + (Φ.symm Y).1 * (Φ.symm Y).1) *
          (∑ i : Fin (lieDim L), ((Φ.symm (canonicalLieBasis L i)).1) ^ 2) =
        (2 : ℝ) • ∑ i : Fin (lieDim L),
          ((Φ.symm Y).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2) := by
      rw [← two_smul ℝ ((Φ.symm Y).1 * (Φ.symm Y).1), ← sq, Algebra.smul_mul_assoc, Finset.mul_sum]
    rw [htwo, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, Matrix.trace_sum,
      Complex.re_sum] at hspec
    linarith
  exact ⟨hpos_car, hcar_eq, hcov_eq⟩

/-- Exact self-pullback vanishing: whenever `F_sc : FaithfulGaugeCarrier G_sc L.repDim` satisfies
    `∀ g : G_sc, F_sc.rep.ρ g = ((π g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)`,
    `coverTadpoleScalar = carrierTadpoleScalar L` and `hasenfratzOneLoopShift = 0`. -/
theorem hasenfratzOneLoopShift_eq_zero_of_self_pullback
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G_sc L.repDim)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (hrep : ∀ g : G_sc, F_sc.rep.ρ g = ((π g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin = carrierTadpoleScalar L ∧
    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin = 0 := by
  set Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  have hΦ_val : ∀ X : F_sc.lieAlg, (Φ X).1 = X.1 := by
    intro X
    refine (mat_eq_of_forall_exp_eq_qhbd fun t ↦ ?_).symm
    obtain ⟨g, hg⟩ := F_sc.hLie_exp X.1 X.2 t
    have hexp := hΦ_props.1 X g t hg
    rw [← hrep g, hg] at hexp
    exact hexp
  have hsymm_val : ∀ Y : lieTangent (carrierRange L) (isClosed_carrierRange L),
      (Φ.symm Y).1 = Y.1 := by
    intro Y
    have h := hΦ_val (Φ.symm Y)
    rw [Φ.apply_symm_apply] at h
    exact h.symm
  have hm3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
  let i₀ : Fin (lieDim L) := ⟨0, by omega⟩
  set Y₀ := canonicalLieBasis L i₀
  have hY₀_norm : frobNorm Y₀.1 = 1 := (isFrobOrthonormal_canonicalLieBasis L).1 i₀
  have hr_K : killingCouplingRatio F_sc L = 1 := by
    have hmatch := killingMatched_frobNorm_sq_eq F_sc L Φ hΦ_props.2.1 (Φ.symm Y₀)
    rw [Φ.apply_symm_apply, hsymm_val Y₀, hY₀_norm, one_pow, mul_one, mul_one] at hmatch
    unfold killingCouplingRatio
    rw [hmatch]
    exact div_self (killingRatio_pos L).ne'
  have hlaws := tadpoleScalars_and_hasenfratzShift_laws F_sc L π hπ_cont hπ_surj hker_fin
  have hcar := hlaws.2.1 Y₀
  have hcov := hlaws.2.2 Y₀
  rw [hY₀_norm, one_pow, mul_one] at hcar hcov
  have hsum_eq : (∑ i : Fin (lieDim L),
        (Matrix.trace ((Φ.symm Y₀).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re) =
      ∑ i : Fin (lieDim L), (Matrix.trace (Y₀.1 ^ 2 * (canonicalLieBasis L i).1 ^ 2)).re :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsymm_val Y₀, hsymm_val (canonicalLieBasis L i)]
  rw [hr_K, one_mul, hsum_eq, hcar] at hcov
  refine ⟨hcov.symm, ?_⟩
  unfold hasenfratzOneLoopShift
  rw [hcov.symm, sub_self, mul_zero]

end CoverLieEquivAndHasenfratzShift

/-!
## Section 2 (`QHBD2`): Two-Sided Exact `SU(2) → SO(3)` Tadpole Evaluation & `-5 / 8` Shift Foil
-/

section SU2SO3TadpoleEvaluation

/-- Closed-form evaluation of `coverTadpoleScalar` whenever `F_sc.lieAlg` equals the tangent Lie
    algebra of an irreducible simple-group carrier `L_sc : IsCompactConnectedSimpleLieGroup G_sc`:
    `coverTadpoleScalar = lieDim L / (L_sc.repDim * killingCouplingRatio F_sc L)`. -/
theorem coverTadpoleScalar_eq_of_simpleCover
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hd_sc : L_sc.repDim = d_sc)
    (hlie_eq : F_sc.lieAlg =
      hd_sc ▸ lieTangent (carrierRange L_sc) (isClosed_carrierRange L_sc))
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin =
      (lieDim L : ℝ) / ((d_sc : ℝ) * killingCouplingRatio F_sc L) := by
  subst hd_sc
  let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
  have hΦ_props := coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  let r_K := killingCouplingRatio F_sc L
  have hrK_pos : 0 < r_K := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  let s_K := Real.sqrt r_K
  have hsK_pos : 0 < s_K := Real.sqrt_pos.mpr hrK_pos
  have hsK_sq : s_K ^ 2 = r_K := Real.sq_sqrt hrK_pos.le
  let 𝔤_sc := lieTangent (carrierRange L_sc) (isClosed_carrierRange L_sc)
  let eqSub := LinearEquiv.ofEq F_sc.lieAlg 𝔤_sc hlie_eq
  let u : Fin (lieDim L) → 𝔤_sc :=
    fun i ↦ s_K • eqSub (Φ.symm (canonicalLieBasis L i))
  have hfrob_symm : ∀ Y₁ Y₂ : lieTangent (carrierRange L) (isClosed_carrierRange L),
      r_K * frobInner (Φ.symm Y₁).1 (Φ.symm Y₂).1 = frobInner Y₁.1 Y₂.1 := by
    intro Y₁ Y₂
    have hm := hΦ_props.2.2 (Φ.symm Y₁) (Φ.symm Y₂)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at hm
    dsimp only [r_K, killingCouplingRatio]
    have hk_ne := (killingRatio_pos L).ne'
    field_simp [hk_ne]
    linarith
  have hu_orth : IsFrobOrthonormal u := by
    have he := isFrobOrthonormal_canonicalLieBasis L
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h1 : frobNorm (u i).1 ^ 2 =
          s_K ^ 2 * frobInner (Φ.symm (canonicalLieBasis L i)).1
            (Φ.symm (canonicalLieBasis L i)).1 := by
        change frobNorm (s_K • (Φ.symm (canonicalLieBasis L i)).1) ^ 2 = _
        rw [frobNorm_smul, abs_of_pos hsK_pos, mul_pow, ← frobInner_self_eq_frobNorm_sq]
      rw [hsK_sq, hfrob_symm, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow] at h1
      nlinarith [frobNorm_nonneg (u i).1]
    · change frobInner (s_K • (Φ.symm (canonicalLieBasis L i)).1)
          (s_K • (Φ.symm (canonicalLieBasis L j)).1) = 0
      rw [frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq, hsK_sq,
        hfrob_symm, he.2 i j hij]
  have hu_span : ∀ w : 𝔤_sc, w.1 = linComb u (fun i ↦ frobInner (u i).1 w.1) := by
    intro w
    let w_F : F_sc.lieAlg := eqSub.symm w
    have hw_val : w_F.1 = w.1 := rfl
    have hΦw : Φ w_F = ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1 (Φ w_F).1 • canonicalLieBasis L i := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower]
      exact span_canonicalLieBasis L (Φ w_F)
    have hwF_eq : w_F = ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1 (Φ w_F).1 • Φ.symm (canonicalLieBasis L i) := by
      have h := congrArg Φ.symm hΦw
      rw [Φ.symm_apply_apply, map_sum] at h
      exact h.trans (Finset.sum_congr rfl fun i _ ↦ map_smul Φ.symm _ _)
    have hw_mat : w.1 = ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1 (Φ w_F).1 • (Φ.symm (canonicalLieBasis L i)).1 := by
      calc w.1 = w_F.1 := rfl
        _ = (∑ i : Fin (lieDim L),
              frobInner (canonicalLieBasis L i).1 (Φ w_F).1 •
                Φ.symm (canonicalLieBasis L i)).1 := congrArg Subtype.val hwF_eq
        _ = ∑ i : Fin (lieDim L),
              frobInner (canonicalLieBasis L i).1 (Φ w_F).1 •
                (Φ.symm (canonicalLieBasis L i)).1 := by
          simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower]
    refine hw_mat.trans ?_
    unfold linComb
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoef : frobInner (u i).1 w.1 • (u i).1 =
        (s_K ^ 2 * frobInner (Φ.symm (canonicalLieBasis L i)).1 w_F.1) •
          (Φ.symm (canonicalLieBasis L i)).1 := by
      change frobInner (s_K • (Φ.symm (canonicalLieBasis L i)).1) w_F.1 •
          (s_K • (Φ.symm (canonicalLieBasis L i)).1) = _
      rw [frobInner_smul_left, smul_smul]
      congr 1
      ring
    have hfrob_i : s_K ^ 2 * frobInner (Φ.symm (canonicalLieBasis L i)).1 w_F.1 =
        frobInner (canonicalLieBasis L i).1 (Φ w_F).1 := by
      rw [hsK_sq]
      have h := hfrob_symm (canonicalLieBasis L i) (Φ w_F)
      rwa [Φ.symm_apply_apply] at h
    exact (hcoef.trans (congrArg (· • (Φ.symm (canonicalLieBasis L i)).1) hfrob_i)).symm
  have hsq_u := sqSum_eq_of_basis L_sc u hu_orth hu_span
  have hsum_symm : (∑ i : Fin (lieDim L), ((Φ.symm (canonicalLieBasis L i)).1) ^ 2) =
      (-(lieDim L : ℝ) / ((L_sc.repDim : ℝ) * r_K)) •
        (1 : Matrix (Fin L_sc.repDim) (Fin L_sc.repDim) ℂ) := by
    have hu_sq : sqSum u =
        r_K • ∑ i : Fin (lieDim L), ((Φ.symm (canonicalLieBasis L i)).1) ^ 2 := by
      unfold sqSum
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (s_K • (Φ.symm (canonicalLieBasis L i)).1) *
          (s_K • (Φ.symm (canonicalLieBasis L i)).1) = _
      rw [smul_mul_smul_comm, ← sq s_K, hsK_sq, ← sq]
    have hinv := congrArg (r_K⁻¹ • ·) (hu_sq.symm.trans hsq_u)
    rw [smul_smul, inv_mul_cancel₀ hrK_pos.ne', one_smul, smul_smul] at hinv
    rw [hinv]
    congr 1
    field_simp [hrK_pos.ne']
  have hm3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
  let i₀ : Fin (lieDim L) := ⟨0, by omega⟩
  set Y₀ := canonicalLieBasis L i₀
  have hY₀_norm : frobNorm Y₀.1 = 1 := (isFrobOrthonormal_canonicalLieBasis L).1 i₀
  have hcov := (tadpoleScalars_and_hasenfratzShift_laws F_sc L π hπ_cont hπ_surj hker_fin).2.2 Y₀
  rw [hY₀_norm, one_pow, mul_one] at hcov
  have htr_eval : (∑ i : Fin (lieDim L),
        (Matrix.trace ((Φ.symm Y₀).1 ^ 2 * ((Φ.symm (canonicalLieBasis L i)).1) ^ 2)).re) =
      ((lieDim L : ℝ) / ((L_sc.repDim : ℝ) * r_K)) * frobNorm (Φ.symm Y₀).1 ^ 2 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum_symm,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
      re_trace_sq_eq_neg_frobNorm_sq (F_sc.hLie_skew _ (Φ.symm Y₀).2)]
    ring
  have hnorm_symm : r_K * frobNorm (Φ.symm Y₀).1 ^ 2 = 1 := by
    rw [← frobInner_self_eq_frobNorm_sq, hfrob_symm Y₀ Y₀, frobInner_self_eq_frobNorm_sq,
      hY₀_norm, one_pow]
  rw [htr_eval] at hcov
  have hd_pos : (0 : ℝ) < (L_sc.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L_sc.hrepDim)
  calc coverTadpoleScalar F_sc L π hπ_cont hπ_surj hker_fin
      = r_K * (((lieDim L : ℝ) / ((L_sc.repDim : ℝ) * r_K)) * frobNorm (Φ.symm Y₀).1 ^ 2) :=
        hcov.symm
    _ = ((lieDim L : ℝ) / ((L_sc.repDim : ℝ) * r_K)) * (r_K * frobNorm (Φ.symm Y₀).1 ^ 2) := by
        ring
    _ = (lieDim L : ℝ) / ((L_sc.repDim : ℝ) * r_K) := by rw [hnorm_symm, mul_one]

private lemma finrank_soLieAlgebra_three :
    Module.finrank ℝ (soLieAlgebra 3) = 3 := by
  have hge3 : 3 ≤ Module.finrank ℝ (soLieAlgebra 3) := three_le_finrank_soLieAlgebra 3 (by decide)
  let coords : soLieAlgebra 3 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun X ↦ ![(X.1 0 1).re, (X.1 0 2).re, (X.1 1 2).re]
      map_add' := fun X Y ↦ by
        funext i; fin_cases i <;> simp
      map_smul' := fun c X ↦ by
        funext i; fin_cases i <;> simp [Complex.real_smul] }
  have hinj : Function.Injective coords := by
    intro X Y hXY
    apply Subtype.ext
    let D : soLieAlgebra 3 := X - Y
    have hD_coords : coords D = 0 := by rw [map_sub, hXY, sub_self]
    have h01 : (D.1 0 1).re = 0 := congrFun hD_coords 0
    have h02 : (D.1 0 2).re = 0 := congrFun hD_coords 1
    have h12 : (D.1 1 2).re = 0 := congrFun hD_coords 2
    have him : ∀ i j : Fin 3, (D.1 i j).im = 0 := D.2.1
    have htr : ∀ i j : Fin 3, D.1 j i = -D.1 i j := fun i j ↦ congrFun (congrFun D.2.2 i) j
    have hd0 : ∀ i : Fin 3, (D.1 i i).re = 0 := fun i ↦ by
      have h := congrArg Complex.re (htr i i)
      rw [Complex.neg_re] at h
      linarith
    have hneg : ∀ a b : Fin 3, (D.1 a b).re = 0 → (D.1 b a).re = 0 := fun a b hab ↦ by
      have h := congrArg Complex.re (htr a b)
      rw [Complex.neg_re, hab, neg_zero] at h
      exact h
    have hD0 : D.1 = 0 := by
      ext i j
      apply Complex.ext
      · fin_cases i <;> fin_cases j
        · exact hd0 0
        · exact h01
        · exact h02
        · exact hneg 0 1 h01
        · exact hd0 1
        · exact h12
        · exact hneg 0 2 h02
        · exact hneg 1 2 h12
        · exact hd0 2
      · simp [him i j]
    exact sub_eq_zero.mp hD0
  have hle3 : Module.finrank ℝ (soLieAlgebra 3) ≤ 3 := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fin_fun] using h
  omega

/-- **`QHBD2a` (`carrierTadpoleScalar_so3_eq_one` — zero open hypotheses):**
    On `so3IsCompactConnectedSimpleLieGroup`, `lieDim = 3`,
    `-∑ i, (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1 ^ 2 = 1` (`I_3`), and
    `carrierTadpoleScalar so3IsCompactConnectedSimpleLieGroup = 1`. -/
theorem carrierTadpoleScalar_so3_eq_one :
    lieDim so3IsCompactConnectedSimpleLieGroup = 3 ∧
    -(∑ i : Fin (lieDim so3IsCompactConnectedSimpleLieGroup),
        (canonicalLieBasis so3IsCompactConnectedSimpleLieGroup i).1 ^ 2) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    carrierTadpoleScalar so3IsCompactConnectedSimpleLieGroup = 1 := by
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  let F₃ := sonFaithfulGaugeCarrier 3 (by decide)
  have hlie₃ : F₃.lieAlg = lieTangent (carrierRange L₃) (isClosed_carrierRange L₃) := by
    ext X
    constructor
    · intro hX
      refine ⟨F₃.hLie_skew X hX, fun t ↦ ?_⟩
      obtain ⟨g, hg⟩ := F₃.hLie_exp X hX t
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨hX_sk, hX_exp⟩
      refine F₃.hLie_maximal X hX_sk fun t ↦ ?_
      obtain ⟨g, hg⟩ := hX_exp t
      exact ⟨g, congrArg Subtype.val hg⟩
  have hdim3 : lieDim L₃ = 3 := by
    dsimp only [lieDim]
    rw [← hlie₃]
    exact finrank_soLieAlgebra_three
  have hrep3 : (L₃.repDim : ℝ) = 3 := rfl
  have hsq : -(∑ i : Fin (lieDim L₃), (canonicalLieBasis L₃ i).1 ^ 2) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hkf := sqSum_canonical_eq L₃
    unfold sqSum at hkf
    simp only [← sq] at hkf
    change -(∑ i : Fin (lieDim L₃), (canonicalLieBasis L₃ i).1 ^ 2) =
      (1 : Matrix (Fin L₃.repDim) (Fin L₃.repDim) ℂ)
    have hc1 : -(-(3 : ℝ) / 3) = 1 := by norm_num
    rw [hkf, hdim3, hrep3, Nat.cast_ofNat, ← neg_smul, hc1, one_smul]
  have hcar : carrierTadpoleScalar L₃ = 1 := by
    unfold carrierTadpoleScalar
    rw [hdim3, hrep3]
    norm_num
  exact ⟨hdim3, hsq, hcar⟩

/-- Canonical double-cover homomorphism `sun2ToSO3Carrier : SUNGroup 2 →* carrierRange L₃`
    composing `SUNGroup 2 ≃* SU2Group`, `su2ToSO3`, and `carrierOnto`. -/
def sun2ToSO3Carrier : SUNGroup 2 →* carrierRange so3IsCompactConnectedSimpleLieGroup :=
  (carrierOnto so3IsCompactConnectedSimpleLieGroup).comp
    (su2ToSO3.comp
      { toFun := fun g ↦ ⟨g.1, g.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl })

lemma sun2ToSO3Carrier_continuous_surjective_finiteKer :
    Continuous sun2ToSO3Carrier ∧
    Function.Surjective sun2ToSO3Carrier ∧
    (sun2ToSO3Carrier.ker : Set (SUNGroup 2)).Finite := by
  let L₃ := so3IsCompactConnectedSimpleLieGroup
  let i₂ : SUNGroup 2 →* SU2Group :=
    { toFun := fun g ↦ ⟨g.1, g.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hi₂_cont : Continuous i₂ := Continuous.subtype_mk continuous_subtype_val _
  have hi₂_surj : Function.Surjective i₂ := fun u ↦ ⟨⟨u.1, u.2⟩, rfl⟩
  have hcont : Continuous sun2ToSO3Carrier :=
    (continuous_carrierOnto L₃).comp (continuous_su2ToSO3.comp hi₂_cont)
  have hsurj : Function.Surjective sun2ToSO3Carrier :=
    (surjective_carrierOnto L₃).comp (surjective_su2ToSO3.comp hi₂_surj)
  have hker_sub : (sun2ToSO3Carrier.ker : Set (SUNGroup 2)) ⊆
      (fun u : SU2Group ↦ (⟨u.1, u.2⟩ : SUNGroup 2)) ''
        (Subgroup.center SU2Group : Set SU2Group) := by
    intro g hg
    change sun2ToSO3Carrier g = 1 at hg
    have honto_inj : Function.Injective (carrierOnto L₃) := fun a b hab ↦
      son_ext (congrArg (fun x : carrierRange L₃ ↦ (x.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) hab)
    have hsu2_ker : su2ToSO3 (i₂ g) = 1 :=
      honto_inj (hg.trans (map_one (carrierOnto L₃)).symm)
    have hcent : i₂ g ∈ Subgroup.center SU2Group := by
      rw [← su2ToSO3_ker_eq_center, MonoidHom.mem_ker]
      exact hsu2_ker
    exact ⟨i₂ g, hcent, rfl⟩
  have hZ_fin : (Subgroup.center SU2Group : Set SU2Group).Finite :=
    @Set.toFinite _ _ su2IsCompactConnectedSimpleLieGroup.hCenter_finite
  exact ⟨hcont, hsurj, (hZ_fin.image _).subset hker_sub⟩

/-- **`QHBD2b` (`coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths` —
    zero open hypotheses):**
    On the non-trivial central cover `SU(2) → SO(3)` (`F₂ = sunFaithfulGaugeCarrier 2 le_rfl`,
    `L₃ = so3IsCompactConnectedSimpleLieGroup`, `r_K = 4`):
    1. `coverTadpoleScalar F₂ L₃ sun2ToSO3Carrier ... = 3 / 8`;
    2. `carrierTadpoleScalar L₃ - coverTadpoleScalar ... = 5 / 8 ≠ 0`;
    3. `hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier ... = -5 / 8 ≠ 0` (refuting naive `Δβ = 0`
       tree-level coupling matching across `SU(2) → SO(3)`). -/
theorem coverTadpoleScalar_su2_so3_eq_three_eighths_and_shift_eq_neg_five_eighths :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let L₃ := so3IsCompactConnectedSimpleLieGroup
    let hp := sun2ToSO3Carrier_continuous_surjective_finiteKer
    killingCouplingRatio F₂ L₃ = 4 ∧
    coverTadpoleScalar F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = 3 / 8 ∧
    carrierTadpoleScalar L₃ -
        coverTadpoleScalar F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = 5 / 8 ∧
    (5 / 8 : ℝ) ≠ 0 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = -5 / 8 ∧
    hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 ≠ 0 := by
  intro F₂ L₃ hp
  let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
  have hlie₂ : F₂.lieAlg = lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) := by
    ext X
    constructor
    · intro hX
      refine ⟨F₂.hLie_skew X hX, fun t ↦ ?_⟩
      obtain ⟨g, hg⟩ := F₂.hLie_exp X hX t
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨hX_sk, hX_exp⟩
      refine F₂.hLie_maximal X hX_sk fun t ↦ ?_
      obtain ⟨g, hg⟩ := hX_exp t
      exact ⟨g, congrArg Subtype.val hg⟩
  have hso3 := so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3
  have hcR_F₂ : F₂.c_R = 4 := hso3.2.1
  have hk_L₃ : killingRatio L₃ = 1 := hso3.1
  have hrK4 : killingCouplingRatio F₂ L₃ = 4 := by
    unfold killingCouplingRatio
    rw [hcR_F₂, hk_L₃]
    norm_num
  have hcar1 := carrierTadpoleScalar_so3_eq_one
  have hdim_L₃ : lieDim L₃ = 3 := hcar1.1
  have hcar_L₃ : carrierTadpoleScalar L₃ = 1 := hcar1.2.2
  have hcov : coverTadpoleScalar F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = 3 / 8 := by
    have hraw := coverTadpoleScalar_eq_of_simpleCover L₂ F₂ (rfl : L₂.repDim = 2) hlie₂ L₃
      sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2
    have hrhs : (lieDim L₃ : ℝ) / ((L₂.repDim : ℝ) * killingCouplingRatio F₂ L₃) = 3 / 8 := by
      rw [hdim_L₃, hrK4]
      change (3 : ℝ) / ((2 : ℝ) * 4) = 3 / 8
      norm_num
    exact hraw.trans hrhs
  have hdiff : carrierTadpoleScalar L₃ -
      coverTadpoleScalar F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = 5 / 8 :=
    (congrArg₂ (· - ·) hcar_L₃ hcov).trans (by norm_num)
  have hshift : hasenfratzOneLoopShift F₂ L₃ sun2ToSO3Carrier hp.1 hp.2.1 hp.2.2 = -5 / 8 := by
    unfold hasenfratzOneLoopShift
    exact (congrArg₂ (· * ·) (congrArg (· / 4) hrK4)
      (congrArg₂ (· - ·) hcov hcar_L₃)).trans (by norm_num)
  refine ⟨hrK4, hcov, hdiff, by norm_num, hshift, ?_⟩
  exact fun h0 ↦ (by norm_num : (-5 / 8 : ℝ) ≠ 0) (hshift.symm.trans h0)

end SU2SO3TadpoleEvaluation

/-!
## Section 3 (`QHBD3`): Relative-Box Markov Tower, Torus-Volume-Free Decoupling, & Free-`α` Bridge I
-/

section RelativeBoxMarkovTowerAndBridgeI

private lemma continuous_patchRelBoxLinks_pair (G : Type*) [TopologicalSpace G]
    (M L : ℕ) (z₀ : Site4D (cube4 M)) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (relBoxLinkPred M L z₀) → G) ↦
      patchRelBoxLinks M L z₀ p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchRelBoxLinks
  by_cases he : relBoxLinkPred M L z₀ e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L z₀))).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

theorem relBoxCondPartition_pos_qhbd (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M L : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    0 < relBoxCondPartition G s β M L z₀ W := by
  have : IsProbabilityMeasure (relBoxHaar G M L z₀) := by
    unfold relBoxHaar; infer_instance
  let f : (Subtype (relBoxLinkPred M L z₀) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp
      ((continuous_patchRelBoxLinks_pair G M L z₀).comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hu₀_pos : 0 < f u₀ := Real.exp_pos _
  have hmono : (∫ _u : Subtype (relBoxLinkPred M L z₀) → G, f u₀ ∂(relBoxHaar G M L z₀)) ≤
      relBoxCondPartition G s β M L z₀ W :=
    integral_mono
      (integrable_const (f u₀) : Integrable (fun _ : Subtype (relBoxLinkPred M L z₀) → G ↦ f u₀)
        (relBoxHaar G M L z₀))
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

theorem continuous_relBoxCondExpect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M L : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (relBoxCondPartition G s β M L z₀) ∧
    Continuous (relBoxCondExpect G s β M L z₀ Φ) := by
  have : IsProbabilityMeasure (relBoxHaar G M L z₀) := by
    unfold relBoxHaar; infer_instance
  have hpatch := continuous_patchRelBoxLinks_pair G M L z₀
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) ×
      (Subtype (relBoxLinkPred M L z₀) → G) ↦
      wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := relBoxHaar G M L z₀)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (relBoxLinkPred M L z₀) → G) ↦
      wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hpart : Continuous (relBoxCondPartition G s β M L z₀) := hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := relBoxHaar G M L z₀)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (relBoxLinkPred M L z₀) → G) ↦
      wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
        Φ (patchRelBoxLinks M L z₀ u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact ⟨hpart, hnum_s.div hpart fun W ↦ (relBoxCondPartition_pos_qhbd G hs β M L z₀ W).ne'⟩

theorem abs_relBoxCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M L : ℕ) [NeZero M]
    (z₀ : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D (cube4 M) → G) :
    |relBoxCondExpect G s β M L z₀ Φ W| ≤ B := by
  have : IsProbabilityMeasure (relBoxHaar G M L z₀) := by
    unfold relBoxHaar; infer_instance
  have hZ := relBoxCondPartition_pos_qhbd G hs β M L z₀ W
  unfold relBoxCondExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hpatch : Continuous (fun u_in ↦ patchRelBoxLinks M L z₀ u_in W) :=
    (continuous_patchRelBoxLinks_pair G M L z₀).comp (continuous_const.prodMk continuous_id)
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hprod_cont := hw_cont.mul (hΦ.comp hpatch)
  calc |∫ u_in, wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
          Φ (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G M L z₀)|
      ≤ ∫ u_in, ‖wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
          Φ (patchRelBoxLinks M L z₀ u_in W)‖ ∂(relBoxHaar G M L z₀) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) * B
          ∂(relBoxHaar G M L z₀) := by
        refine integral_mono
          (hprod_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun u_in ↦ ?_
        have hw_pos : 0 < wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB _) hw_pos.le
    _ = B * relBoxCondPartition G s β M L z₀ W := by
        rw [integral_mul_const, mul_comm]; rfl

/-- **`QHBD3a-1` (`ymExpect4D_mul_relBoxCondExpect_eq` — zero open hypotheses):**
    Exact Fubini / Markov conditional tower law on `relBoxLinkPred M L z₀`: whenever `G_ext`
    depends only on exterior links `¬ relBoxLinkPred M L z₀`,
    `ymExpect4D G s β (cube4 M) (G_ext * Φ) =
      ymExpect4D G s β (cube4 M) (G_ext * relBoxCondExpect ... Φ)`. -/
theorem ymExpect4D_mul_relBoxCondExpect_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M L : ℕ} [NeZero M] (z₀ : Site4D (cube4 M))
    {G_ext Φ : (Link4D (cube4 M) → G) → ℝ}
    (hG_cont : Continuous G_ext) (hΦ_cont : Continuous Φ)
    (hG_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L z₀ e → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ G_ext U * relBoxCondExpect G s β M L z₀ Φ U) := by
  classical
  unfold ymExpect4D
  congr 1
  let P := relBoxLinkPred M L z₀
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in := relBoxHaar G M L z₀
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) :=
    Measure.pi (fun _ : {e : Link4D (cube4 M) // ¬ P e} ↦ probHaar G)
  have : IsProbabilityMeasure μ_in := by unfold μ_in relBoxHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D μ_in relBoxHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchRelBoxLinks M L z₀ u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchRelBoxLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := (continuous_relBoxCondExpect G hs β M L z₀ hΦ_cont).2
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hΦ_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (G_ext (me.symm p) * relBoxCondExpect G s β M L z₀ Φ (me.symm p))) (μ_in.prod μ_out) :=
    ((hB_cont.comp hsymm_cont).mul ((hG_cont.comp hsymm_cont).mul
      (hcond_cont.comp hsymm_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype P → G, G_ext (me.symm (u_in, w_out)) = G_ext (liftOut w_out) :=
    fun u_in ↦ hG_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchRelBoxLinks, he]
  have hC_indep : ∀ u_in : Subtype P → G,
      relBoxCondExpect G s β M L z₀ Φ (me.symm (u_in, w_out)) =
        relBoxCondExpect G s β M L z₀ Φ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype P → G,
        patchRelBoxLinks M L z₀ v_in (me.symm (u_in, w_out)) =
          patchRelBoxLinks M L z₀ v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [patchRelBoxLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchRelBoxLinks, he, ↓reduceDIte]
    unfold relBoxCondExpect relBoxCondPartition
    simp_rw [hp_eq]
  have hlhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) ∂μ_in) =
      G_ext (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) *
          Φ (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) * Φ (me.symm (u_in, w_out))) =
        G_ext (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) *
            Φ (patchRelBoxLinks M L z₀ u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs_pull : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (G_ext (me.symm (u_in, w_out)) *
          relBoxCondExpect G s β M L z₀ Φ (me.symm (u_in, w_out))) ∂μ_in) =
      (G_ext (liftOut w_out) * relBoxCondExpect G s β M L z₀ Φ (liftOut w_out)) *
        relBoxCondPartition G s β M L z₀ (liftOut w_out) := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (G_ext (me.symm (u_in, w_out)) *
            relBoxCondExpect G s β M L z₀ Φ (me.symm (u_in, w_out))) =
        (G_ext (liftOut w_out) * relBoxCondExpect G s β M L z₀ Φ (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs_pull, hrhs_pull]
  have hZ_ne := (relBoxCondPartition_pos_qhbd G hs β M L z₀ (liftOut w_out)).ne'
  unfold relBoxCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ hZ_ne]

/-- Unconditional global event on `Link4D (cube4 M) → G_sc` corresponding to
    `relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀`. -/
def relBoxGlobalLargeFieldSet
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp)
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    Set (Link4D (cube4 M) → G_sc) :=
  {U |
    (∃ c ∈ Finset.univ.filter (relBoxCubePred M L z₀), ∃ i : Fin 6,
      ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) ∧
        δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i))) ∨
    (∃ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
      δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p)))}

private lemma isClosed_relBoxGlobalLargeFieldSet
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_sc δ_lift : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    IsClosed (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀) := by
  classical
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hmat_cont : Continuous (matrixPlaq L_grp ∘ π) := by
    have heq : matrixPlaq L_grp = (carrierRangeGaugeCarrier L_grp).wilsonPlaq :=
      (carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm
    rw [heq]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq.comp hπ_cont
  have hunion : relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ =
      (⋃ (c : Cube4D (cube4 M)), ⋃ (i : Fin 6),
        if c ∈ Finset.univ.filter (relBoxCubePred M L z₀) ∧
            ¬ relBoxPlaqPred M L z₀ (cubeFacePlaq c i) then
          {U | δ_sc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeFacePlaq c i))}
        else ∅) ∪
      (⋃ (p : Plaquette4D (cube4 M)),
        if p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀) then
          {U | δ_lift ≤ (L_grp.repDim : ℝ) - matrixPlaq L_grp (π (plaquetteHolonomy4D U p))}
        else ∅) := by
    ext U
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨c, hc, i, hnp, hdef⟩ | ⟨p, hp, hdef⟩)
      · refine Or.inl ⟨c, i, ?_⟩
        split_ifs with hcond
        · exact hdef
        · exact absurd ⟨hc, hnp⟩ hcond
      · refine Or.inr ⟨p, ?_⟩
        split_ifs
        exact hdef
    · rintro (⟨c, i, hmem⟩ | ⟨p, hmem⟩)
      · split_ifs at hmem with hcond
        · exact Or.inl ⟨c, hcond.1, i, hcond.2, hmem⟩
        · cases hmem
      · split_ifs at hmem with hcond
        · exact Or.inr ⟨p, hcond, hmem⟩
        · cases hmem
  rw [hunion]
  refine IsClosed.union ?_ ?_
  · refine isClosed_iUnion_of_finite fun c ↦ isClosed_iUnion_of_finite fun i ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hlaws.2.1.comp (continuous_plaquetteHolonomy4D G_sc _)))
    · exact isClosed_empty
  · refine isClosed_iUnion_of_finite fun p ↦ ?_
    split_ifs
    · exact isClosed_le continuous_const (continuous_const.sub
        (hmat_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))
    · exact isClosed_empty

/-- **`QHBD3a-2` (`ymExpect4D_relBoxCondProbLF_eq_prob` — zero open hypotheses):**
    `relBoxCondProbLF` takes values in `[0, 1]` everywhere and its `ymExpect4D` expectation equals
    the unconditional Wilson expectation of `Set.indicator (relBoxGlobalLargeFieldSet ...) 1`. -/
theorem ymExpect4D_relBoxCondProbLF_eq_prob
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_sc δ_lift β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    let s_pull := L_grp.carrier.wilsonPlaq ∘ π_G
    (∀ W : Link4D (cube4 M) → G_sc,
      0 ≤ relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ∧
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ≤ 1) ∧
    ymExpect4D G_sc s_pull β (cube4 M)
        (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀) =
      ymExpect4D G_sc s_pull β (cube4 M)
        (Set.indicator
          (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀) (fun _ ↦ 1)) := by
  classical
  intro s_pull
  have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
  have : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
    unfold relBoxHaar; infer_instance
  let S_glob := relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀
  have hS_closed : IsClosed S_glob :=
    isClosed_relBoxGlobalLargeFieldSet F_sc L_grp π hπ_cont δ_sc δ_lift M L z₀
  have hbounds : ∀ W : Link4D (cube4 M) → G_sc,
      0 ≤ relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ∧
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W ≤ 1 := by
    intro W
    have hZ_pos := relBoxCondPartition_pos_qhbd G_sc hs_pull β M L z₀ W
    have hpatch_c : Continuous (fun u_in ↦ patchRelBoxLinks M L z₀ u_in W) :=
      (continuous_patchRelBoxLinks_pair G_sc M L z₀).comp (continuous_const.prodMk continuous_id)
    have hw_cont : Continuous
        (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) :=
      (continuous_wilsonBoltzmann4D G_sc hs_pull β).comp hpatch_c
    have hw_int : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W))
        (relBoxHaar G_sc M L z₀) :=
      hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold relBoxCondProbLF
    refine ⟨div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hZ_pos.le, ?_⟩
    rw [div_le_one hZ_pos]
    exact setIntegral_le_integral hw_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  refine ⟨hbounds, ?_⟩
  unfold ymExpect4D
  congr 1
  let P := relBoxLinkPred M L z₀
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G_sc) P
  let μ_in := relBoxHaar G_sc M L z₀
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G_sc) :=
    Measure.pi (fun _ : {e : Link4D (cube4 M) // ¬ P e} ↦ probHaar G_sc)
  have : IsProbabilityMeasure μ_out := by unfold μ_out; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G_sc (cube4 M)) := by
    unfold linkHaar4D μ_in relBoxHaar μ_out
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G_sc) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G_sc) → (Link4D (cube4 M) → G_sc) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G_sc) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G_sc),
      me.symm (u_in, w_out) = patchRelBoxLinks M L z₀ u_in (liftOut w_out) := by
    intro u_in w_out; funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchRelBoxLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G_sc) × ({e' // ¬ P e'} → G_sc) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G_sc) × ({e' // ¬ P e'} → G_sc) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := by
        funext p; simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
  obtain ⟨p_max, _, hp_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hB_cont.comp hsymm_cont).continuousOn
  set B_max := wilsonBoltzmann4D s_pull β (me.symm p_max)
  have hB_le : ∀ p, wilsonBoltzmann4D s_pull β (me.symm p) ≤ B_max :=
    fun p ↦ hp_max (Set.mem_univ p)
  have hprob_meas : StronglyMeasurable
      (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm p)) := by
    have hlft_cont : Continuous liftOut :=
      hsymm_cont.comp (continuous_const.prodMk continuous_id)
    let f_ind1 : (Subtype P → G_sc) → ({e // ¬ P e} → G_sc) → ℝ :=
      fun v_in w_out ↦
        Set.indicator (me.symm ⁻¹' S_glob)
          (fun q ↦ wilsonBoltzmann4D s_pull β (me.symm q)) (v_in, w_out)
    have hf_ind1_eq : Function.uncurry f_ind1 =
        Set.indicator (me.symm ⁻¹' S_glob)
          (fun q ↦ wilsonBoltzmann4D s_pull β (me.symm q)) :=
      funext fun ⟨_, _⟩ ↦ rfl
    have hf_ind1_sm : StronglyMeasurable (Function.uncurry f_ind1) := by
      rw [hf_ind1_eq]
      exact ((hB_cont.comp hsymm_cont).stronglyMeasurable).indicator
        (hS_closed.preimage hsymm_cont).measurableSet
    have hnum_sm : StronglyMeasurable (fun w_out : {e // ¬ P e} → G_sc ↦
        ∫ v_in : Subtype P → G_sc, f_ind1 v_in w_out ∂μ_in) :=
      hf_ind1_sm.integral_prod_left
    have hden_sm : StronglyMeasurable (fun w_out ↦
        relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) :=
      ((continuous_relBoxCondExpect G_sc hs_pull β M L z₀
        (continuous_const : Continuous fun _ : Link4D (cube4 M) → G_sc ↦ (1 : ℝ))).1.comp
          hlft_cont).stronglyMeasurable
    have hquot_sm : StronglyMeasurable
        (((fun w_out : {e // ¬ P e} → G_sc ↦
            (∫ v_in : Subtype P → G_sc, f_ind1 v_in w_out ∂μ_in) /
              relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) ∘
          Prod.snd) : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) → ℝ) :=
      (hnum_sm.div hden_sm).comp_measurable continuous_snd.measurable
    have hprob_eq : (fun p : (Subtype P → G_sc) × ({e // ¬ P e} → G_sc) ↦
          relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm p)) =
        ((fun w_out : {e // ¬ P e} → G_sc ↦
            (∫ v_in : Subtype P → G_sc, f_ind1 v_in w_out ∂μ_in) /
              relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out)) ∘
          Prod.snd) := by
      funext p
      dsimp only [Function.comp_def]
      have hp_eq : ∀ v_in : Subtype P → G_sc,
          patchRelBoxLinks M L z₀ v_in (me.symm p) =
            patchRelBoxLinks M L z₀ v_in (liftOut p.2) := by
        intro v_in; funext e
        by_cases he : relBoxLinkPred M L z₀ e
        · simp only [patchRelBoxLinks, he, ↓reduceDIte]
        · rw [← Prod.eta p, hme_patch p.1 p.2]
          simp only [patchRelBoxLinks, he, ↓reduceDIte]
      have hset_eq : relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (me.symm p) =
          relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut p.2) := by
        ext v_in
        change patchRelBoxLinks M L z₀ v_in (me.symm p) ∈ S_glob ↔
          patchRelBoxLinks M L z₀ v_in (liftOut p.2) ∈ S_glob
        rw [hp_eq v_in]
      unfold relBoxCondProbLF relBoxCondPartition
      rw [hset_eq]
      simp_rw [hp_eq]
      congr 1
      have hind_eq : (fun v_in : Subtype P → G_sc ↦ f_ind1 v_in p.2) =
          Set.indicator (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut p.2))
            (fun v_in ↦
              wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ v_in (liftOut p.2))) := by
        funext v_in
        have hmem_iff : (v_in, p.2) ∈ me.symm ⁻¹' S_glob ↔
            v_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut p.2) := by
          change me.symm (v_in, p.2) ∈ S_glob ↔ _
          rw [hme_patch v_in p.2]
          rfl
        by_cases hv : v_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut p.2)
        · have hv' : (v_in, p.2) ∈ me.symm ⁻¹' S_glob := hmem_iff.mpr hv
          simp only [f_ind1, Set.indicator_of_mem hv', Set.indicator_of_mem hv,
            hme_patch v_in p.2]
        · have hv' : (v_in, p.2) ∉ me.symm ⁻¹' S_glob := fun h ↦ hv (hmem_iff.mp h)
          simp only [f_ind1, Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
      have hmeas_lf : MeasurableSet
          (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut p.2)) :=
        (hS_closed.preimage ((continuous_patchRelBoxLinks_pair G_sc M L z₀).comp
          (continuous_const.prodMk continuous_id))).measurableSet
      exact (MeasureTheory.integral_indicator hmeas_lf).symm.trans
        (congrArg (fun g ↦ ∫ v_in, g v_in ∂μ_in) hind_eq.symm)
    rw [hprob_eq]
    exact hquot_sm
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map]
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s_pull β (me.symm p) *
      relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm p)) (μ_in.prod μ_out) := by
    refine Integrable.of_bound
      (((hB_cont.comp hsymm_cont).stronglyMeasurable.mul hprob_meas).aestronglyMeasurable)
      B_max (Eventually.of_forall fun p ↦ ?_)
    have hb := hbounds (me.symm p)
    have hw_pos : 0 < wilsonBoltzmann4D s_pull β (me.symm p) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
    calc wilsonBoltzmann4D s_pull β (me.symm p) *
            relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm p)
        ≤ wilsonBoltzmann4D s_pull β (me.symm p) * 1 := mul_le_mul_of_nonneg_left hb.2 hw_pos.le
      _ ≤ B_max := by rw [mul_one]; exact hB_le p
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s_pull β (me.symm p) *
      Set.indicator S_glob (fun _ ↦ (1 : ℝ)) (me.symm p)) (μ_in.prod μ_out) := by
    have hsm : StronglyMeasurable (fun p ↦ Set.indicator S_glob (fun _ ↦ (1 : ℝ)) (me.symm p)) :=
      (stronglyMeasurable_const.indicator hS_closed.measurableSet).comp_measurable
        hsymm_cont.measurable
    refine Integrable.of_bound
      (((hB_cont.comp hsymm_cont).stronglyMeasurable.mul hsm).aestronglyMeasurable)
      B_max (Eventually.of_forall fun p ↦ ?_)
    have hw_pos : 0 < wilsonBoltzmann4D s_pull β (me.symm p) := Real.exp_pos _
    by_cases hp : me.symm p ∈ S_glob
    · simp only [Set.indicator_of_mem hp, mul_one, Real.norm_eq_abs, abs_of_pos hw_pos]
      exact hB_le p
    · simp only [Set.indicator_of_notMem hp, mul_zero, norm_zero]
      exact hw_pos.le.trans (hB_le p)
  rw [MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hP_indep : ∀ u_in : Subtype P → G_sc,
      relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm (u_in, w_out)) =
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (liftOut w_out) := by
    intro u_in
    have hp_eq : ∀ v_in : Subtype P → G_sc,
        patchRelBoxLinks M L z₀ v_in (me.symm (u_in, w_out)) =
          patchRelBoxLinks M L z₀ v_in (liftOut w_out) := by
      intro v_in; funext e
      by_cases he : relBoxLinkPred M L z₀ e
      · simp only [patchRelBoxLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchRelBoxLinks, he, ↓reduceDIte]
    unfold relBoxCondProbLF relBoxCondPartition relBoxLargeFieldSet
    simp_rw [hp_eq]
  have hlhs : (∫ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm (u_in, w_out)) ∂μ_in) =
      ∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out),
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
          relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (me.symm (u_in, w_out)) =
        relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (liftOut w_out) *
          wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hP_indep u_in, hme_patch u_in w_out, mul_comm]
    simp_rw [hpt, integral_const_mul]
    change relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ (liftOut w_out) *
        relBoxCondPartition G_sc s_pull β M L z₀ (liftOut w_out) = _
    unfold relBoxCondProbLF
    exact div_mul_cancel₀ _
      (relBoxCondPartition_pos_qhbd G_sc hs_pull β M L z₀ (liftOut w_out)).ne'
  have hrhs : (∫ u_in, wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
        Set.indicator S_glob (fun _ ↦ (1 : ℝ)) (me.symm (u_in, w_out)) ∂μ_in) =
      ∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out),
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out)) ∂μ_in := by
    have hind : (fun u_in : Subtype P → G_sc ↦
          wilsonBoltzmann4D s_pull β (me.symm (u_in, w_out)) *
            Set.indicator S_glob (fun _ ↦ (1 : ℝ)) (me.symm (u_in, w_out))) =
        Set.indicator (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out))
          (fun u_in ↦
            wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in (liftOut w_out))) := by
      funext u_in
      rw [hme_patch u_in w_out]
      by_cases hu : u_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ (liftOut w_out)
      · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∈ S_glob := hu
        simp only [Set.indicator_of_mem hu', Set.indicator_of_mem hu, mul_one]
      · have hu' : patchRelBoxLinks M L z₀ u_in (liftOut w_out) ∉ S_glob := hu
        simp only [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu, mul_zero]
    rw [hind]
    exact MeasureTheory.integral_indicator
      ((hS_closed.preimage ((continuous_patchRelBoxLinks_pair G_sc M L z₀).comp
        (continuous_const.prodMk continuous_id))).measurableSet)
  exact hlhs.trans hrhs.symm

private lemma continuous_sheetTamedCoverPlaq_qhbd
    {G_sc H : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [Group H] [TopologicalSpace H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker]
    {s : H → ℝ} (hs_cont : Continuous (s ∘ π)) (β α : ℝ) :
    Continuous (sheetTamedCoverPlaq F_sc π s β α) := by
  have hcont_F : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
  have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
    Real.continuous_exp.comp (continuous_const.mul hcont_F)
  have hden : Continuous (fun u : G_sc ↦
      ∑ z : π.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) :=
    continuous_finsetSum Finset.univ fun z _ ↦
      Real.continuous_exp.comp
        (continuous_const.mul (hcont_F.comp (continuous_const.mul continuous_id)))
  have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π α u := fun u ↦
    div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
  have hsw_cont : Continuous (sheetWeight F_sc π α) :=
    hnum.div hden fun u ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π.ker), Finset.mem_univ 1⟩).ne'
  have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π α u)) :=
    Real.continuousOn_log.comp_continuous hsw_cont fun u ↦ (hsw_pos u).ne'
  unfold sheetTamedCoverPlaq
  exact hs_cont.add (continuous_const.mul hlog_c)

private lemma stronglyMeasurable_relBoxCondProbLF_qhbd
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π)
    (δ_sc δ_lift β : ℝ) (M L : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) :
    StronglyMeasurable
      (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀) := by
  let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
  have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
  have hS_cl := isClosed_relBoxGlobalLargeFieldSet F_sc L_grp π hπ_cont δ_sc δ_lift M L z₀
  have hp_pair := continuous_patchRelBoxLinks_pair G_sc M L z₀
  let f_ind : (Link4D (cube4 M) → G_sc) →
      (Subtype (relBoxLinkPred M L z₀) → G_sc) → ℝ :=
    fun W u_in ↦
      Set.indicator ((fun q : (Link4D (cube4 M) → G_sc) × _ ↦
          patchRelBoxLinks M L z₀ q.2 q.1) ⁻¹'
        relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
        (fun q ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ q.2 q.1))
        (W, u_in)
  have hf_ind_eq : Function.uncurry f_ind =
      Set.indicator ((fun q : (Link4D (cube4 M) → G_sc) × _ ↦
          patchRelBoxLinks M L z₀ q.2 q.1) ⁻¹'
        relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
        (fun q ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ q.2 q.1)) :=
    funext fun ⟨_, _⟩ ↦ rfl
  have hf_ind_sm : StronglyMeasurable (Function.uncurry f_ind) := by
    rw [hf_ind_eq]
    exact ((hB_cont.comp hp_pair).stronglyMeasurable).indicator
      (hS_cl.preimage hp_pair).measurableSet
  have hnum_sm : StronglyMeasurable (fun W : Link4D (cube4 M) → G_sc ↦
      ∫ u_in : Subtype (relBoxLinkPred M L z₀) → G_sc,
        f_ind W u_in ∂(relBoxHaar G_sc M L z₀)) := by
    have : IsProbabilityMeasure (relBoxHaar G_sc M L z₀) := by
      unfold relBoxHaar; infer_instance
    exact hf_ind_sm.integral_prod_right
  have hnum_pt : ∀ W : Link4D (cube4 M) → G_sc,
      (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W,
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)
          ∂(relBoxHaar G_sc M L z₀)) =
      ∫ u_in, f_ind W u_in ∂(relBoxHaar G_sc M L z₀) := by
    intro W
    have hi : Set.indicator (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W)
          (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)) =
        fun u_in ↦ f_ind W u_in := by
      funext u_in
      by_cases hu : u_in ∈ relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W
      · have hu' : (W, u_in) ∈ (fun q : (Link4D (cube4 M) → G_sc) × _ ↦
            patchRelBoxLinks M L z₀ q.2 q.1) ⁻¹'
          relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ := hu
        simp only [f_ind, Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : (W, u_in) ∉ (fun q : (Link4D (cube4 M) → G_sc) × _ ↦
            patchRelBoxLinks M L z₀ q.2 q.1) ⁻¹'
          relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ := hu
        simp only [f_ind, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    have hmeas_W : MeasurableSet (relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W) :=
      (hS_cl.preimage (hp_pair.comp (continuous_const.prodMk continuous_id))).measurableSet
    exact (MeasureTheory.integral_indicator hmeas_W).symm.trans
      (congrArg (fun g ↦ ∫ u_in, g u_in ∂(relBoxHaar G_sc M L z₀)) hi)
  change StronglyMeasurable (fun W ↦
    (∫ u_in in relBoxLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀ W,
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L z₀ u_in W)
          ∂(relBoxHaar G_sc M L z₀)) /
      relBoxCondPartition G_sc s_pull β M L z₀ W)
  simp_rw [hnum_pt]
  exact hnum_sm.div ((continuous_relBoxCondExpect G_sc hs_pull β M L z₀
    (continuous_const :
      Continuous fun _ : Link4D (cube4 M) → G_sc ↦ (1 : ℝ))).1.stronglyMeasurable)

/-- **`QHBD3b` (`relBox_collar_locality_and_disjoint_prod_diff_le` — zero open hypotheses):**
    1. **Boundary locality:** For `2 ≤ L`, `L + 2 ≤ M`, and `Φ` reading `relBoxLinkPred M L z₀`,
       `relBoxCondExpect G_sc s β M L z₀ Φ W` depends ONLY on boundary links of
       `relBoxPlaqPred M L z₀`;
    2. **Torus-volume-free single-box quotient-to-`sheetTamedCoverPlaq` decoupling:** Combining
       `QHBD3a`, `QTBC1c` (`relBoxCondExpect_quotient_sub_sheetTamed_le`), and Haar pushforward
       bounds `|ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) (fun V ↦ Φ_R (carrierOnto ∘ V)) -
         ymExpect4D G_sc (sheetTamedCoverPlaq ...) β (cube4 M) (fun U ↦ Φ_R (π ∘ U))|` by
       `4 * B_Φ * (ymExpect4D G_sc s_pull β (cube4 M) (Set.indicator S_glob 1) +
         6 * (L : ℝ)^4 * |π.ker| * exp(-α * (δ_Z / 2))) + 2 * ω_col`, with **zero `M^4` torus-volume
       factor**! -/
theorem relBox_collar_locality_and_disjoint_prod_diff_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    (∀ {s : G_sc → ℝ} (β : ℝ) {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
      ∀ (z₀ : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G_sc) → ℝ},
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), relBoxLinkPred M L z₀ e → U₁ e = U₂ e) → Φ U₁ = Φ U₂) →
      ∀ W₁ W₂ : Link4D (cube4 M) → G_sc,
        (∀ p : Plaquette4D (cube4 M), relBoxPlaqPred M L z₀ p →
          ∀ i : Fin 4, W₁ (plaqEdgeLink p i) = W₂ (plaqEdgeLink p i)) →
        relBoxCondExpect G_sc s β M L z₀ Φ W₁ = relBoxCondExpect G_sc s β M L z₀ Φ W₂) ∧
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
        ∀ (z₀ : Site4D (cube4 M)) {β α : ℝ}, 0 < β → 0 ≤ α →
        ∀ {Φ_R : (Link4D (cube4 M) → carrierRange L_grp) → ℝ}, Continuous Φ_R →
        ∀ {B_Φ ω_col : ℝ}, 0 ≤ B_Φ → (∀ R_cfg, |Φ_R R_cfg| ≤ B_Φ) →
        (∀ W₁ W₂ : Link4D (cube4 M) → G_sc,
          |relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
              β M L z₀ (fun U ↦ Φ_R (fun e ↦ π (U e))) W₁ -
            relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
              β M L z₀ (fun U ↦ Φ_R (fun e ↦ π (U e))) W₂| ≤ ω_col) →
        |ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
            (fun V ↦ Φ_R (fun e ↦ carrierOnto L_grp (V e))) -
          ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 M)
            (fun U ↦ Φ_R (fun e ↦ π (U e)))| ≤
          4 * B_Φ *
            (ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 M)
                (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                  (fun _ ↦ 1)) +
              6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
                Real.exp (-(α * (δ_Z / 2)))) + 2 * ω_col := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Exact boundary locality of `relBoxCondExpect`
    intro s β M L _ hL hM z₀ Φ hΦ_loc W₁ W₂ hW
    let intB : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
      Real.exp (β * ∑ p ∈ Finset.univ.filter (relBoxPlaqPred M L z₀),
        s (plaquetteHolonomy4D U p))
    let extB : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
      Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ relBoxPlaqPred M L z₀ p),
        s (plaquetteHolonomy4D U p))
    have hsplit : ∀ (W : Link4D (cube4 M) → G_sc)
        (u_in : Subtype (relBoxLinkPred M L z₀) → G_sc),
        wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) =
          extB W * intB (patchRelBoxLinks M L z₀ u_in W) := by
      intro W u_in
      unfold wilsonBoltzmann4D wilsonAction4D intB extB
      rw [← Real.exp_add, ← mul_add, add_comm, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (relBoxPlaqPred M L z₀)]
      congr 2
      refine add_left_cancel_iff.mpr (Finset.sum_congr rfl fun p hp ↦ ?_)
      have hnot : ¬ relBoxPlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
      have hno : ∀ i : Fin 4, ¬ relBoxLinkPred M L z₀ (plaqEdgeLink p i) :=
        fun i hi ↦ hnot ((plaq_touches_relBoxLink_iff_relBoxPlaq hL hM z₀ p).mp ⟨i, hi⟩)
      have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
      dsimp only [plaqEdgeLink] at h0 h1 h2 h3
      congr 1
      unfold plaquetteHolonomy4D patchRelBoxLinks
      simp only [h0, h1, h2, h3, ↓reduceDIte]
    have hint_eq : ∀ u_in : Subtype (relBoxLinkPred M L z₀) → G_sc,
        intB (patchRelBoxLinks M L z₀ u_in W₁) = intB (patchRelBoxLinks M L z₀ u_in W₂) := by
      intro u_in
      dsimp only [intB]
      congr 2
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_in : relBoxPlaqPred M L z₀ p := (Finset.mem_filter.mp hp).2
      have hedge : ∀ i : Fin 4,
          patchRelBoxLinks M L z₀ u_in W₁ (plaqEdgeLink p i) =
            patchRelBoxLinks M L z₀ u_in W₂ (plaqEdgeLink p i) := by
        intro i
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L z₀ (plaqEdgeLink p i)
        · simp only [he, ↓reduceDIte]
        · simp only [he, ↓reduceDIte, hW p hp_in i]
      have he0 := hedge 0; have he1 := hedge 1; have he2 := hedge 2; have he3 := hedge 3
      dsimp only [plaqEdgeLink] at he0 he1 he2 he3
      congr 1
      unfold plaquetteHolonomy4D
      dsimp only
      rw [he0, he1, he2, he3]
    have hΦ_eq : ∀ u_in : Subtype (relBoxLinkPred M L z₀) → G_sc,
        Φ (patchRelBoxLinks M L z₀ u_in W₁) = Φ (patchRelBoxLinks M L z₀ u_in W₂) :=
      fun u_in ↦ hΦ_loc _ _ fun e he ↦ by simp only [patchRelBoxLinks, he, ↓reduceDIte]
    have hcancel : ∀ W : Link4D (cube4 M) → G_sc,
        relBoxCondExpect G_sc s β M L z₀ Φ W =
          (∫ u_in, intB (patchRelBoxLinks M L z₀ u_in W) *
              Φ (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀)) /
            ∫ u_in, intB (patchRelBoxLinks M L z₀ u_in W) ∂(relBoxHaar G_sc M L z₀) := by
      intro W
      unfold relBoxCondExpect relBoxCondPartition
      have hnum : ∀ u_in, wilsonBoltzmann4D s β (patchRelBoxLinks M L z₀ u_in W) *
            Φ (patchRelBoxLinks M L z₀ u_in W) =
          extB W * (intB (patchRelBoxLinks M L z₀ u_in W) *
            Φ (patchRelBoxLinks M L z₀ u_in W)) := fun u_in ↦ by rw [hsplit W u_in]; ring
      simp_rw [hnum, hsplit W, integral_const_mul]
      have hext_ne : extB W ≠ 0 := (Real.exp_pos _).ne'
      exact mul_div_mul_left _ _ hext_ne
    rw [hcancel W₁, hcancel W₂]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun u_in ↦ by
        dsimp only; rw [hint_eq u_in, hΦ_eq u_in])
    · exact integral_congr_ae (Eventually.of_forall hint_eq)
  · -- Part 2: Torus-volume-free decoupling via `QTBC1c` + `QHBD3a` + constant reference `c₀`
    obtain ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, hqtbc⟩ :=
      relBoxCondExpect_quotient_sub_sheetTamed_le L_grp F_sc π_G hπG_cont π hπ_cont hπ_surj
        hcent hcompat
    refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, ?_⟩
    intro M L iM hL hM z₀ β α hβ hα Φ_R hΦR_cont B_Φ ω_col hB_Φ hΦ_le hosc
    have : NeZero M := iM
    set Φ_G : (Link4D (cube4 M) → G) → ℝ := fun V ↦ Φ_R (fun e ↦ carrierOnto L_grp (V e))
    set Φ_sc : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦ Φ_R (fun e ↦ π (U e))
    have hΦG_cont : Continuous Φ_G :=
      hΦR_cont.comp (continuous_pi fun e ↦ (continuous_carrierOnto L_grp).comp (continuous_apply e))
    have hΦsc_cont : Continuous Φ_sc :=
      hΦR_cont.comp (continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e))
    have hΦ_pull_eq : (fun U : Link4D (cube4 M) → G_sc ↦ Φ_G (fun e ↦ π_G (U e))) = Φ_sc := by
      funext U; dsimp only [Φ_G, Φ_sc]; congr 1; funext e; exact (hcompat (U e)).symm
    have hΦsc_inv : ∀ (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
        Φ_sc (fun e ↦ (η e).1 * U e) = Φ_sc U := by
      intro η U
      dsimp only [Φ_sc]
      congr 1; funext e
      rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
    set s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
    set s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
    have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
    have hmat_cont : Continuous (matrixPlaq L_grp) := by
      rw [(carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm]
      exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq
    have hs_tamed : Continuous s_tamed :=
      continuous_sheetTamedCoverPlaq_qhbd F_sc π (hmat_cont.comp hπ_cont) β α
    have hpull_G : ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) Φ_G =
        ymExpect4D G_sc s_pull β (cube4 M) Φ_sc := by
      have hp := (ymExpect4D_pullback_of_continuous_surjective π_G hπG_cont hπG_surj
        L_grp.carrier.continuous_wilsonPlaq β (cube4 M)).2 Φ_G hΦG_cont
      rw [hΦ_pull_eq] at hp
      exact hp
    set C_pull := relBoxCondExpect G_sc s_pull β M L z₀ Φ_sc
    set C_tamed := relBoxCondExpect G_sc s_tamed β M L z₀ Φ_sc
    have hC_pull_cont : Continuous C_pull :=
      (continuous_relBoxCondExpect G_sc hs_pull β M L z₀ hΦsc_cont).2
    have hC_tamed_cont : Continuous C_tamed :=
      (continuous_relBoxCondExpect G_sc hs_tamed β M L z₀ hΦsc_cont).2
    have htow_pull : ymExpect4D G_sc s_pull β (cube4 M) Φ_sc =
        ymExpect4D G_sc s_pull β (cube4 M) C_pull := by
      have ht := ymExpect4D_mul_relBoxCondExpect_eq G_sc hs_pull β z₀ (L := L)
        (G_ext := fun _ ↦ 1) continuous_const hΦsc_cont (fun _ _ _ ↦ rfl)
      simpa only [one_mul] using ht
    have htow_tamed : ymExpect4D G_sc s_tamed β (cube4 M) Φ_sc =
        ymExpect4D G_sc s_tamed β (cube4 M) C_tamed := by
      have ht := ymExpect4D_mul_relBoxCondExpect_eq G_sc hs_tamed β z₀ (L := L)
        (G_ext := fun _ ↦ 1) continuous_const hΦsc_cont (fun _ _ _ ↦ rfl)
      simpa only [one_mul] using ht
    set c₀ : ℝ := C_tamed 1
    have htamed_sub_c₀ : |ymExpect4D G_sc s_tamed β (cube4 M) C_tamed - c₀| ≤ ω_col := by
      have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_tamed β (cube4 M)
        (F := C_tamed) (F' := fun _ ↦ c₀) hC_tamed_cont continuous_const
      have hc := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_tamed β (cube4 M) c₀
      have heq : ymExpect4D G_sc s_tamed β (cube4 M) C_tamed - c₀ =
          ymExpect4D G_sc s_tamed β (cube4 M) (fun W ↦ C_tamed W - c₀) := by linarith
      rw [heq]
      exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hs_tamed β (cube4 M)
        (hC_tamed_cont.sub continuous_const) (fun W ↦ hosc W 1)
    set ε_mon : ℝ := 6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
    have hpt_pull : ∀ W : Link4D (cube4 M) → G_sc,
        |C_pull W - c₀| ≤
          4 * B_Φ * (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W + ε_mon) + ω_col := by
      intro W
      have h1 := hqtbc hL hM z₀ hβ hα hΦsc_cont hΦsc_inv hB_Φ (fun U ↦ hΦ_le _) W
      have h2 := hosc W 1
      calc |C_pull W - c₀|
          ≤ |C_pull W - C_tamed W| + |C_tamed W - c₀| := abs_sub_le _ _ _
        _ ≤ 4 * B_Φ * (relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀ W + ε_mon) +
              ω_col := add_le_add h1 h2
    have hpull_sub_c₀ : |ymExpect4D G_sc s_pull β (cube4 M) C_pull - c₀| ≤
        4 * B_Φ *
          (ymExpect4D G_sc s_pull β (cube4 M)
              (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                (fun _ ↦ 1)) + ε_mon) + ω_col := by
      have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_pull β (cube4 M)
        (F := C_pull) (F' := fun _ ↦ c₀) hC_pull_cont continuous_const
      have hc := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_pull β (cube4 M) c₀
      have heq : ymExpect4D G_sc s_pull β (cube4 M) C_pull - c₀ =
          ymExpect4D G_sc s_pull β (cube4 M) (fun W ↦ C_pull W - c₀) := by linarith
      rw [heq]
      have hZ_pos := wilsonPartition4D_pos G_sc hs_pull β (cube4 M)
      have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
      have hprob_eq := (ymExpect4D_relBoxCondProbLF_eq_prob F_sc L_grp π_G hπG_cont
        π hπ_cont δ_sc δ_lift β M L z₀)
      set P_lf := relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L z₀
      have hdiff_cont : Continuous (fun W ↦ C_pull W - c₀) := hC_pull_cont.sub continuous_const
      unfold ymExpect4D at hprob_eq ⊢
      rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
      obtain ⟨U_max, _, hU_max⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
      set B_w := wilsonBoltzmann4D s_pull β U_max
      have hPlf_int : Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W * P_lf W)
          (linkHaar4D G_sc (cube4 M)) := by
        have hPlf_sm : StronglyMeasurable P_lf :=
          stronglyMeasurable_relBoxCondProbLF_qhbd F_sc L_grp π_G hπG_cont
            π hπ_cont δ_sc δ_lift β M L z₀
        refine Integrable.of_bound ((hB_cont.stronglyMeasurable.mul hPlf_sm).aestronglyMeasurable)
          B_w (Eventually.of_forall fun W ↦ ?_)
        have hb := hprob_eq.1 W
        have hw_pos : 0 < wilsonBoltzmann4D s_pull β W := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
        exact (mul_le_mul_of_nonneg_left hb.2 hw_pos.le).trans
          (by rw [mul_one]; exact hU_max (Set.mem_univ W))
      have hconst_int : ∀ c : ℝ, Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W * c)
          (linkHaar4D G_sc (cube4 M)) := fun c ↦
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hrhs_int : Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W *
          (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) (linkHaar4D G_sc (cube4 M)) := by
        have hpt : (fun W ↦ wilsonBoltzmann4D s_pull β W *
              (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) =
            fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_pull β W * P_lf W) +
              wilsonBoltzmann4D s_pull β W * (4 * B_Φ * ε_mon + ω_col) := by
          funext W; ring
        rw [hpt]
        exact (hPlf_int.const_mul (4 * B_Φ)).add (hconst_int _)
      have hlhs_int : Integrable (fun W ↦ ‖wilsonBoltzmann4D s_pull β W * (C_pull W - c₀)‖)
          (linkHaar4D G_sc (cube4 M)) :=
        ((hB_cont.mul hdiff_cont).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc |∫ W, wilsonBoltzmann4D s_pull β W * (C_pull W - c₀) ∂(linkHaar4D G_sc (cube4 M))|
          ≤ ∫ W, ‖wilsonBoltzmann4D s_pull β W * (C_pull W - c₀)‖
              ∂(linkHaar4D G_sc (cube4 M)) :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ W, wilsonBoltzmann4D s_pull β W * (4 * B_Φ * (P_lf W + ε_mon) + ω_col)
              ∂(linkHaar4D G_sc (cube4 M)) := by
            refine integral_mono hlhs_int hrhs_int fun W ↦ ?_
            have hw_pos : 0 < wilsonBoltzmann4D s_pull β W := Real.exp_pos _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
            exact mul_le_mul_of_nonneg_left (hpt_pull W) hw_pos.le
        _ = (4 * B_Φ *
              ((∫ W, wilsonBoltzmann4D s_pull β W *
                  Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                    (fun _ ↦ 1) W ∂(linkHaar4D G_sc (cube4 M))) /
                wilsonPartition4D G_sc s_pull β (cube4 M) + ε_mon) + ω_col) *
              wilsonPartition4D G_sc s_pull β (cube4 M) := by
            have hpt : (fun W ↦ wilsonBoltzmann4D s_pull β W *
                  (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) =
                fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_pull β W * P_lf W) +
                  wilsonBoltzmann4D s_pull β W * (4 * B_Φ * ε_mon + ω_col) := by
              funext W; ring
            rw [hpt, integral_add (hPlf_int.const_mul (4 * B_Φ)) (hconst_int _),
              integral_const_mul, integral_mul_const]
            have hind_eq := congrArg (· * wilsonPartition4D G_sc s_pull β (cube4 M)) hprob_eq.2
            rw [div_mul_cancel₀ _ hZ_pos.ne', div_mul_cancel₀ _ hZ_pos.ne'] at hind_eq
            rw [hind_eq]
            change 4 * B_Φ * ∫ W, wilsonBoltzmann4D s_pull β W *
                  Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                    (fun _ ↦ 1) W ∂(linkHaar4D G_sc (cube4 M)) +
                wilsonPartition4D G_sc s_pull β (cube4 M) * (4 * B_Φ * ε_mon + ω_col) = _
            field_simp [hZ_pos.ne']
            ring
    rw [hpull_G, htow_pull, htow_tamed]
    calc |ymExpect4D G_sc s_pull β (cube4 M) C_pull -
            ymExpect4D G_sc s_tamed β (cube4 M) C_tamed|
        ≤ |ymExpect4D G_sc s_pull β (cube4 M) C_pull - c₀| +
            |c₀ - ymExpect4D G_sc s_tamed β (cube4 M) C_tamed| := abs_sub_le _ _ _
      _ = |ymExpect4D G_sc s_pull β (cube4 M) C_pull - c₀| +
            |ymExpect4D G_sc s_tamed β (cube4 M) C_tamed - c₀| := by rw [abs_sub_comm c₀]
      _ ≤ (4 * B_Φ *
            (ymExpect4D G_sc s_pull β (cube4 M)
                (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                  (fun _ ↦ 1)) + ε_mon) + ω_col) + ω_col :=
          add_le_add hpull_sub_c₀ htamed_sub_c₀
      _ = 4 * B_Φ *
            (ymExpect4D G_sc s_pull β (cube4 M)
                (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L z₀)
                  (fun _ ↦ 1)) + ε_mon) + 2 * ω_col := by ring

private lemma continuous_finset_prod_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | @insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_ymExpect4D_mul_le_const_mul
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {G_ext D : (Link4D (cube4 M) → G_sc) → ℝ}
    (hG_cont : Continuous G_ext) (hD_cont : Continuous D)
    {K : ℝ} (hK : 0 ≤ K) (hG_le : ∀ U, |G_ext U| ≤ K) :
    |ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * D U)| ≤
      K * ymExpect4D G_sc s β (cube4 M) (fun U ↦ |D U|) := by
  have _ := hK
  have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M)
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs β
  have hlhs_int : Integrable (fun U ↦ ‖wilsonBoltzmann4D s β U * (G_ext U * D U)‖)
      (linkHaar4D G_sc (cube4 M)) :=
    ((hB_cont.mul (hG_cont.mul hD_cont)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrhs_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (K * |D U|))
      (linkHaar4D G_sc (cube4 M)) :=
    (hB_cont.mul (continuous_const.mul hD_cont.abs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  have heq_rhs : K * ((∫ U, wilsonBoltzmann4D s β U * |D U| ∂(linkHaar4D G_sc (cube4 M))) /
        wilsonPartition4D G_sc s β (cube4 M)) * wilsonPartition4D G_sc s β (cube4 M) =
      ∫ U, wilsonBoltzmann4D s β U * (K * |D U|) ∂(linkHaar4D G_sc (cube4 M)) := by
    have h1 : K * ((∫ U, wilsonBoltzmann4D s β U * |D U| ∂(linkHaar4D G_sc (cube4 M))) /
          wilsonPartition4D G_sc s β (cube4 M)) * wilsonPartition4D G_sc s β (cube4 M) =
        K * ∫ U, wilsonBoltzmann4D s β U * |D U| ∂(linkHaar4D G_sc (cube4 M)) := by
      field_simp [hZ_pos.ne']
    rw [h1, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by ring)
  rw [heq_rhs]
  refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
    (integral_mono hlhs_int hrhs_int fun U ↦ ?_)
  have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hG_le U) (abs_nonneg _)) hw_pos.le

private lemma ymExpect4D_prod_sub_const_prod_le_of_relBox
    {G_sc : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) {M L : ℕ} [NeZero M]
    {k : ℕ} (z : Fin k → Site4D (cube4 M))
    (hdisj : ∀ i j : Fin k, i ≠ j →
      ∀ e : Link4D (cube4 M), relBoxLinkPred M L (z i) e → ¬ relBoxLinkPred M L (z j) e)
    (Φ : Fin k → (Link4D (cube4 M) → G_sc) → ℝ)
    (hΦ_cont : ∀ j : Fin k, Continuous (Φ j))
    (hΦ_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → U₁ e = U₂ e) → Φ j U₁ = Φ j U₂)
    {B_Φ : ℝ} (hB_Φ : 0 ≤ B_Φ)
    (hΦ_le : ∀ (j : Fin k) (U : Link4D (cube4 M) → G_sc), |Φ j U| ≤ B_Φ)
    (c E_step : Fin k → ℝ)
    (hc_le : ∀ j : Fin k, |c j| ≤ B_Φ)
    (hstep : ∀ j : Fin k,
      ymExpect4D G_sc s β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s β M L (z j) (Φ j) W - c j|) ≤ E_step j) :
    |ymExpect4D G_sc s β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ j U) - ∏ j : Fin k, c j| ≤
      ∑ j : Fin k, B_Φ ^ (k - 1) * E_step j := by
  let stageFn : ℕ → Fin k → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun m j U ↦ if j.1 < m then c j else Φ j U
  let H : ℕ → (Link4D (cube4 M) → G_sc) → ℝ := fun m U ↦ ∏ j : Fin k, stageFn m j U
  have hstage_cont : ∀ (m : ℕ) (j : Fin k), Continuous (stageFn m j) := fun m j ↦ by
    dsimp only [stageFn]
    split_ifs
    · exact continuous_const
    · exact hΦ_cont j
  have hrec : ∀ m : ℕ, m ≤ k →
      |ymExpect4D G_sc s β (cube4 M) (H 0) - ymExpect4D G_sc s β (cube4 M) (H m)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), B_Φ ^ (k - 1) * E_step j := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [sub_self, abs_zero]
        have hempty : Finset.univ.filter (fun j : Fin k ↦ j.1 < 0) = ∅ := by
          ext j; simp
        rw [hempty, Finset.sum_empty]
    | succ m ih =>
        intro hm1
        have hm : m < k := Nat.lt_of_succ_le hm1
        let j₀ : Fin k := ⟨m, hm⟩
        have hprev := ih hm.le
        have hflt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          change j.1 < m + 1 ↔ j.1 = m ∨ j.1 < m
          omega
        have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by simp [j₀]
        let G_ext : (Link4D (cube4 M) → G_sc) → ℝ :=
          fun U ↦ ∏ j ∈ Finset.univ.erase j₀, stageFn m j U
        have hG_cont : Continuous G_ext :=
          continuous_finset_prod_real _ _ fun j _ ↦ hstage_cont m j
        have hHm : H m = fun U ↦ G_ext U * Φ j₀ U := by
          funext U
          dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn m j U) (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn m j₀ U = Φ j₀ U := by simp [stageFn, j₀]
          rw [hj₀_eq, mul_comm]
        have hHm1 : H (m + 1) = fun U ↦ G_ext U * c j₀ := by
          funext U
          dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn (m + 1) j U)
            (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn (m + 1) j₀ U = c j₀ := by simp [stageFn, j₀]
          have her_eq : (∏ j ∈ Finset.univ.erase j₀, stageFn (m + 1) j U) =
              ∏ j ∈ Finset.univ.erase j₀, stageFn m j U := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ m := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv)
            have hiff : (j.1 < m + 1) ↔ (j.1 < m) := by omega
            dsimp only [stageFn]
            by_cases hlt : j.1 < m
            · have hlt1 : j.1 < m + 1 := hiff.mpr hlt
              simp only [hlt, hlt1, ↓reduceIte]
            · have hlt1 : ¬ j.1 < m + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hlt1, ↓reduceIte]
          rw [hj₀_eq, her_eq, mul_comm]
        have hG_le : ∀ U, |G_ext U| ≤ B_Φ ^ (k - 1) := by
          intro U
          dsimp only [G_ext]
          rw [Finset.abs_prod]
          have hcard : (Finset.univ.erase j₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          calc (∏ j ∈ Finset.univ.erase j₀, |stageFn m j U|)
              ≤ ∏ _j ∈ Finset.univ.erase j₀, B_Φ := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
                dsimp only [stageFn]
                split_ifs
                · exact hc_le j
                · exact hΦ_le j U
            _ = B_Φ ^ (k - 1) := by rw [Finset.prod_const, hcard]
        have hG_indep : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
            (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L (z j₀) e → U₁ e = U₂ e) →
              G_ext U₁ = G_ext U₂ := by
          intro U₁ U₂ hU
          dsimp only [G_ext]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          dsimp only [stageFn]
          split_ifs
          · rfl
          · exact hΦ_loc j U₁ U₂ fun e he ↦ hU e (hdisj j j₀ hne e he)
        set C_j₀ := relBoxCondExpect G_sc s β M L (z j₀) (Φ j₀)
        have hCj₀_cont : Continuous C_j₀ :=
          (continuous_relBoxCondExpect G_sc hs β M L (z j₀) (hΦ_cont j₀)).2
        have htow : ymExpect4D G_sc s β (cube4 M) (H m) =
            ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * C_j₀ U) := by
          rw [hHm]
          exact ymExpect4D_mul_relBoxCondExpect_eq G_sc hs β (z j₀) (L := L)
            hG_cont (hΦ_cont j₀) hG_indep
        have hstep_diff : ymExpect4D G_sc s β (cube4 M) (H m) -
              ymExpect4D G_sc s β (cube4 M) (H (m + 1)) =
            ymExpect4D G_sc s β (cube4 M) (fun U ↦ G_ext U * (C_j₀ U - c j₀)) := by
          rw [htow, hHm1]
          exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs β (cube4 M)
            (F := fun U ↦ G_ext U * C_j₀ U) (F' := fun U ↦ G_ext U * c j₀)
            (hG_cont.mul hCj₀_cont) (hG_cont.mul continuous_const)).symm.trans
            (congrArg (ymExpect4D G_sc s β (cube4 M))
              (funext fun U ↦ (mul_sub (G_ext U) (C_j₀ U) (c j₀)).symm))
        have hstep_abs : |ymExpect4D G_sc s β (cube4 M) (H m) -
              ymExpect4D G_sc s β (cube4 M) (H (m + 1))| ≤ B_Φ ^ (k - 1) * E_step j₀ := by
          rw [hstep_diff]
          exact (abs_ymExpect4D_mul_le_const_mul hs β hG_cont (hCj₀_cont.sub continuous_const)
            (pow_nonneg hB_Φ _) hG_le).trans
            (mul_le_mul_of_nonneg_left (hstep j₀) (pow_nonneg hB_Φ _))
        rw [hflt, Finset.sum_insert hj₀_not, add_comm (B_Φ ^ (k - 1) * E_step j₀)]
        exact (abs_sub_le _ (ymExpect4D G_sc s β (cube4 M) (H m)) _).trans
          (add_le_add hprev hstep_abs)
  have hH0 : H 0 = fun U ↦ ∏ j : Fin k, Φ j U := by
    funext U; dsimp only [H, stageFn]; simp
  have hHk : ymExpect4D G_sc s β (cube4 M) (H k) = ∏ j : Fin k, c j := by
    have hconst : H k = fun _ ↦ ∏ j : Fin k, c j := by
      funext U; dsimp only [H, stageFn]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hconst]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs β (cube4 M) _
  have hfull : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
    ext j; simp
  have hfinal := hrec k le_rfl
  rwa [hH0, hHk, hfull] at hfinal

/-- **`QHBD3b-prod` (`relBox_disjoint_prod_quotient_sub_sheetTamed_le` — zero open hypotheses):**
    Multi-box separated `k`-point product generalization of `QHBD3b`: for any `k : ℕ` pairwise
    link-disjoint relative boxes `z : Fin k → Site4D (cube4 M)` and carrier-factorized local
    observables `Φ_R : Fin k → (Link4D (cube4 M) → carrierRange L_grp) → ℝ` reading only
    `relBoxLinkPred M L (z j)` with `|Φ_R j| ≤ B_Φ` and `sheetTamedCoverPlaq` conditional
    oscillation `≤ ω_col`, the `k`-point product expectation difference between
    `(G, L_grp.carrier.wilsonPlaq, β)` and `(G_sc, sheetTamedCoverPlaq ..., β)` is bounded with
    local box factor `6 * (L : ℝ)^4` per box and **zero `M^4` torus-volume factor**. -/
theorem relBox_disjoint_prod_quotient_sub_sheetTamed_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_grp : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (π : G_sc →* carrierRange L_grp) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hcent : π.ker ≤ Subgroup.center G_sc)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L_grp (π_G u))
    [Fintype π.ker] :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L : ℕ} [NeZero M], 2 ≤ L → L + 2 ≤ M →
        ∀ {k : ℕ} (z : Fin k → Site4D (cube4 M)),
        (∀ i j : Fin k, i ≠ j →
          ∀ e : Link4D (cube4 M), relBoxLinkPred M L (z i) e → ¬ relBoxLinkPred M L (z j) e) →
        ∀ {β α : ℝ}, 0 < β → 0 ≤ α →
        ∀ {Φ_R : Fin k → (Link4D (cube4 M) → carrierRange L_grp) → ℝ},
        (∀ j : Fin k, Continuous (Φ_R j)) →
        (∀ (j : Fin k) (R₁ R₂ : Link4D (cube4 M) → carrierRange L_grp),
          (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → R₁ e = R₂ e) →
            Φ_R j R₁ = Φ_R j R₂) →
        ∀ {B_Φ ω_col : ℝ}, 0 ≤ B_Φ →
        (∀ (j : Fin k) (R_cfg : Link4D (cube4 M) → carrierRange L_grp), |Φ_R j R_cfg| ≤ B_Φ) →
        (∀ (j : Fin k) (W₁ W₂ : Link4D (cube4 M) → G_sc),
          |relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
              β M L (z j) (fun U ↦ Φ_R j (fun e ↦ π (U e))) W₁ -
            relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α)
              β M L (z j) (fun U ↦ Φ_R j (fun e ↦ π (U e))) W₂| ≤ ω_col) →
        |ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M)
            (fun V ↦ ∏ j : Fin k, Φ_R j (fun e ↦ carrierOnto L_grp (V e))) -
          ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α) β (cube4 M)
            (fun U ↦ ∏ j : Fin k, Φ_R j (fun e ↦ π (U e)))| ≤
          ∑ j : Fin k, B_Φ ^ (k - 1) *
            (4 * B_Φ *
              (ymExpect4D G_sc (L_grp.carrier.wilsonPlaq ∘ π_G) β (cube4 M)
                  (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
                    (fun _ ↦ 1)) +
                6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) *
                  Real.exp (-(α * (δ_Z / 2)))) + 2 * ω_col) := by
  obtain ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, hqtbc⟩ :=
    relBoxCondExpect_quotient_sub_sheetTamed_le L_grp F_sc π_G hπG_cont π hπ_cont hπ_surj
      hcent hcompat
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, ?_⟩
  intro M L iM hL hM k z hdisj β α hβ hα Φ_R hΦR_cont hΦR_loc B_Φ ω_col hB_Φ hΦ_le hosc
  have : NeZero M := iM
  let Φ_G : Fin k → (Link4D (cube4 M) → G) → ℝ :=
    fun j V ↦ Φ_R j (fun e ↦ carrierOnto L_grp (V e))
  let Φ_sc : Fin k → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun j U ↦ Φ_R j (fun e ↦ π (U e))
  have hΦG_cont : ∀ j : Fin k, Continuous (Φ_G j) := fun j ↦
    (hΦR_cont j).comp
      (continuous_pi fun e ↦ (continuous_carrierOnto L_grp).comp (continuous_apply e))
  have hΦsc_cont : ∀ j : Fin k, Continuous (Φ_sc j) := fun j ↦
    (hΦR_cont j).comp (continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e))
  have hΦsc_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L (z j) e → U₁ e = U₂ e) →
        Φ_sc j U₁ = Φ_sc j U₂ :=
    fun j U₁ U₂ hU ↦ hΦR_loc j _ _ fun e he ↦ congrArg π (hU e he)
  have hΦsc_inv : ∀ (j : Fin k) (η : Link4D (cube4 M) → π.ker) (U : Link4D (cube4 M) → G_sc),
      Φ_sc j (fun e ↦ (η e).1 * U e) = Φ_sc j U := fun j η U ↦ by
    dsimp only [Φ_sc]
    congr 1; funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  let s_pull : G_sc → ℝ := L_grp.carrier.wilsonPlaq ∘ π_G
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π (matrixPlaq L_grp) β α
  have hs_pull : Continuous s_pull := L_grp.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hmat_cont : Continuous (matrixPlaq L_grp) := by
    rw [(carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq L_grp).symm]
    exact (carrierRangeGaugeCarrier L_grp).continuous_wilsonPlaq
  have hs_tamed : Continuous s_tamed :=
    continuous_sheetTamedCoverPlaq_qhbd F_sc π (hmat_cont.comp hπ_cont) β α
  have hpull_G : ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) (fun V ↦ ∏ j : Fin k, Φ_G j V) =
      ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) := by
    have hp := (ymExpect4D_pullback_of_continuous_surjective π_G hπG_cont hπG_surj
      L_grp.carrier.continuous_wilsonPlaq β (cube4 M)).2
      (fun V ↦ ∏ j : Fin k, Φ_G j V)
      (continuous_finset_prod_real _ _ fun j _ ↦ hΦG_cont j)
    refine hp.trans (congrArg (ymExpect4D G_sc s_pull β (cube4 M)) ?_)
    funext U
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [Φ_G, Φ_sc]
    congr 1; funext e; exact (hcompat (U e)).symm
  let c : Fin k → ℝ := fun j ↦ relBoxCondExpect G_sc s_tamed β M L (z j) (Φ_sc j) 1
  have hc_le : ∀ j : Fin k, |c j| ≤ B_Φ := fun j ↦
    abs_relBoxCondExpect_le G_sc hs_tamed β M L (z j) (hΦsc_cont j)
      (fun U ↦ hΦ_le j _) 1
  let ε_mon : ℝ := 6 * (L : ℝ) ^ 4 * (Fintype.card π.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
  have htamed_step : ∀ j : Fin k,
      ymExpect4D G_sc s_tamed β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_tamed β M L (z j) (Φ_sc j) W - c j|) ≤ ω_col := by
    intro j
    have hCj_cont := (continuous_relBoxCondExpect G_sc hs_tamed β M L (z j) (hΦsc_cont j)).2
    have hle := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hs_tamed β (cube4 M)
      ((hCj_cont.sub continuous_const).abs) (fun W ↦ by
        rw [abs_abs]; exact hosc j W 1)
    exact (le_abs_self _).trans hle
  let E_pull : Fin k → ℝ := fun j ↦
    4 * B_Φ *
      (ymExpect4D G_sc s_pull β (cube4 M)
          (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
            (fun _ ↦ 1)) + ε_mon) + ω_col
  have hpull_step : ∀ j : Fin k,
      ymExpect4D G_sc s_pull β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j) W - c j|) ≤ E_pull j := by
    intro j
    set C_p := relBoxCondExpect G_sc s_pull β M L (z j) (Φ_sc j)
    have hCp_cont := (continuous_relBoxCondExpect G_sc hs_pull β M L (z j) (hΦsc_cont j)).2
    have hZ_pos := wilsonPartition4D_pos G_sc hs_pull β (cube4 M)
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β
    have hprob_eq := ymExpect4D_relBoxCondProbLF_eq_prob F_sc L_grp π_G hπG_cont
      π hπ_cont δ_sc δ_lift β M L (z j)
    set P_lf := relBoxCondProbLF F_sc L_grp π_G π δ_sc δ_lift β M L (z j)
    have hpt : ∀ W : Link4D (cube4 M) → G_sc,
        |C_p W - c j| ≤ 4 * B_Φ * (P_lf W + ε_mon) + ω_col := fun W ↦
      (abs_sub_le (C_p W) (relBoxCondExpect G_sc s_tamed β M L (z j) (Φ_sc j) W) (c j)).trans
        (add_le_add
          (hqtbc hL hM (z j) hβ hα (hΦsc_cont j) (hΦsc_inv j) hB_Φ (fun U ↦ hΦ_le j _) W)
          (hosc j W 1))
    unfold ymExpect4D at hprob_eq ⊢
    rw [div_le_iff₀ hZ_pos]
    obtain ⟨U_max, _, hU_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
    set B_w := wilsonBoltzmann4D s_pull β U_max
    have hPlf_int : Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W * P_lf W)
        (linkHaar4D G_sc (cube4 M)) := by
      have hPlf_sm : StronglyMeasurable P_lf :=
        stronglyMeasurable_relBoxCondProbLF_qhbd F_sc L_grp π_G hπG_cont
          π hπ_cont δ_sc δ_lift β M L (z j)
      refine Integrable.of_bound ((hB_cont.stronglyMeasurable.mul hPlf_sm).aestronglyMeasurable)
        B_w (Eventually.of_forall fun W ↦ ?_)
      have hb := hprob_eq.1 W
      have hw_pos : 0 < wilsonBoltzmann4D s_pull β W := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos, abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_left hb.2 hw_pos.le).trans
        (by rw [mul_one]; exact hU_max (Set.mem_univ W))
    have hconst_int : ∀ d : ℝ, Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W * d)
        (linkHaar4D G_sc (cube4 M)) := fun d ↦
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W *
        (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) (linkHaar4D G_sc (cube4 M)) := by
      have hpt' : (fun W ↦ wilsonBoltzmann4D s_pull β W *
            (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) =
          fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_pull β W * P_lf W) +
            wilsonBoltzmann4D s_pull β W * (4 * B_Φ * ε_mon + ω_col) := by funext W; ring
      rw [hpt']
      exact (hPlf_int.const_mul (4 * B_Φ)).add (hconst_int _)
    have hlhs_int : Integrable (fun W ↦ wilsonBoltzmann4D s_pull β W * |C_p W - c j|)
        (linkHaar4D G_sc (cube4 M)) :=
      (hB_cont.mul ((hCp_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc (∫ W, wilsonBoltzmann4D s_pull β W * |C_p W - c j| ∂(linkHaar4D G_sc (cube4 M)))
        ≤ ∫ W, wilsonBoltzmann4D s_pull β W * (4 * B_Φ * (P_lf W + ε_mon) + ω_col)
            ∂(linkHaar4D G_sc (cube4 M)) :=
          integral_mono hlhs_int hrhs_int fun W ↦
            mul_le_mul_of_nonneg_left (hpt W) (Real.exp_pos _).le
      _ = E_pull j * wilsonPartition4D G_sc s_pull β (cube4 M) := by
          have hpt' : (fun W ↦ wilsonBoltzmann4D s_pull β W *
                (4 * B_Φ * (P_lf W + ε_mon) + ω_col)) =
              fun W ↦ (4 * B_Φ) * (wilsonBoltzmann4D s_pull β W * P_lf W) +
                wilsonBoltzmann4D s_pull β W * (4 * B_Φ * ε_mon + ω_col) := by funext W; ring
          rw [hpt', integral_add (hPlf_int.const_mul (4 * B_Φ)) (hconst_int _),
            integral_const_mul, integral_mul_const]
          have hind_eq := congrArg (· * wilsonPartition4D G_sc s_pull β (cube4 M)) hprob_eq.2
          rw [div_mul_cancel₀ _ hZ_pos.ne', div_mul_cancel₀ _ hZ_pos.ne'] at hind_eq
          change (∫ W, wilsonBoltzmann4D s_pull β W * P_lf W ∂(linkHaar4D G_sc (cube4 M))) =
              ∫ W, wilsonBoltzmann4D s_pull β W *
                Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
                  (fun _ ↦ 1) W ∂(linkHaar4D G_sc (cube4 M)) at hind_eq
          rw [hind_eq]
          change 4 * B_Φ * ∫ W, wilsonBoltzmann4D s_pull β W *
                Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
                  (fun _ ↦ 1) W ∂(linkHaar4D G_sc (cube4 M)) +
              wilsonPartition4D G_sc s_pull β (cube4 M) * (4 * B_Φ * ε_mon + ω_col) =
            (4 * B_Φ *
              ((∫ W, wilsonBoltzmann4D s_pull β W *
                  Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
                    (fun _ ↦ 1) W ∂(linkHaar4D G_sc (cube4 M))) /
                wilsonPartition4D G_sc s_pull β (cube4 M) + ε_mon) + ω_col) *
              wilsonPartition4D G_sc s_pull β (cube4 M)
          field_simp [hZ_pos.ne']
          ring
  have hb_tamed := ymExpect4D_prod_sub_const_prod_le_of_relBox hs_tamed β z hdisj Φ_sc
    hΦsc_cont hΦsc_loc hB_Φ (fun j U ↦ hΦ_le j _) c (fun _ ↦ ω_col) hc_le htamed_step
  have hb_pull := ymExpect4D_prod_sub_const_prod_le_of_relBox hs_pull β z hdisj Φ_sc
    hΦsc_cont hΦsc_loc hB_Φ (fun j U ↦ hΦ_le j _) c E_pull hc_le hpull_step
  change |ymExpect4D G L_grp.carrier.wilsonPlaq β (cube4 M) (fun V ↦ ∏ j : Fin k, Φ_G j V) -
      ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U)| ≤ _
  rw [hpull_G]
  calc |ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) -
          ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U)|
      ≤ |ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) - ∏ j : Fin k, c j| +
          |(∏ j : Fin k, c j) -
            ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U)| :=
        abs_sub_le _ _ _
    _ = |ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) - ∏ j : Fin k, c j| +
          |ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) -
            ∏ j : Fin k, c j| := by rw [abs_sub_comm (∏ j : Fin k, c j)]
    _ ≤ (∑ j : Fin k, B_Φ ^ (k - 1) * E_pull j) +
          ∑ j : Fin k, B_Φ ^ (k - 1) * ω_col := add_le_add hb_pull hb_tamed
    _ = ∑ j : Fin k, B_Φ ^ (k - 1) * (E_pull j + ω_col) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin k, B_Φ ^ (k - 1) *
          (4 * B_Φ *
            (ymExpect4D G_sc s_pull β (cube4 M)
                (Set.indicator (relBoxGlobalLargeFieldSet F_sc L_grp π δ_sc δ_lift M L (z j))
                  (fun _ ↦ 1)) + ε_mon) + 2 * ω_col) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [E_pull]; ring

/-- **`QHBD3c` (`bridgeI_of_freeAlpha_and_local_largeField_decay`):**
    Instantiates `α_seq m := freeAlphaSchedule δ_Z a_lat (3 * n + 4) m` (`QTBC2b`) so that for
    every `0 < δ_Z`, positive spacing schedule `a_lat m → 0`, coupling schedule `β_G m` bounded by
    `(a_lat m)⁻¹` (`0 < β_G m ≤ (a_lat m)⁻¹`), and fixed box width `L_box`, the rescaled
    relative-monopole remainder `(Z_G m)^n * 6 * L_box^4 * |π_G.ker| * exp(-α_m * (δ_Z / 2))`
    tends to `0` **unconditionally** as `m → ∞`, reducing Bridge I (`hBridgeI` of `QTBC4b-2`) to
    connected small-field / collar remainder `ε_lf` alone. -/
theorem bridgeI_of_freeAlpha_and_local_largeField_decay
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_G : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_lt1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1)
    (hZ_le : ∀ (n : ℕ), ∀ᶠ m : ℕ in atTop,
      |canonicalCubeScale (killingRatio L) a_lat m| ^ n ≤ (a_lat m) ^ (-(3 * n + 4 : ℤ)))
    {n : ℕ} (_hn : 2 ≤ n) {δ : ℝ} (_hδ : 0 < δ)
    (ε_lf : ℕ → ℝ) (hε_lf_zero : Tendsto ε_lf atTop (𝓝 0))
    (hlf_bound : ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
      y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
      let α_m := freeAlphaSchedule δ_Z a_lat (3 * n + 4) m
      let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) α_m
      let Z_G := canonicalCubeScale (killingRatio L) a_lat m
      |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier Z_G (β_G m) (cube4 (N_lat m))) n y -
        siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
          (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
        ε_lf m +
          |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
            Real.exp (-(α_m * (δ_Z / 2))))) :
    ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        let α_m := freeAlphaSchedule δ_Z a_lat (3 * n + 4) m
        let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) α_m
        let Z_G := canonicalCubeScale (killingRatio L) a_lat m
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier Z_G (β_G m) (cube4 (N_lat m))) n y -
          siteCorr s_tamed (β_G m) (cube4 (N_lat m)) (a_lat m)
            (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (N_lat m))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε₁ m := by
  have _ := ha_lt1
  set q := 3 * n + 4
  have hfree := (free_alpha_schedule_beats_all_polynomial_scales hδ_Z a_lat ha_pos q).2
  set C_box : ℝ := 6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ)
  have hC_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
  let ε_mon : ℕ → ℝ := fun m ↦
    C_box * ((a_lat m) ^ (-(q : ℤ)) * Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2))))
  have hε_mon_zero : Tendsto ε_mon atTop (𝓝 0) := by
    have hm := hfree.const_mul C_box
    rwa [mul_zero] at hm
  refine ⟨fun m ↦ ε_lf m + ε_mon m, by simpa using hε_lf_zero.add hε_mon_zero, ?_⟩
  filter_upwards [hlf_bound, hZ_le n] with m hlf hmZ y hy_sh hy_bl
  have hb := hlf y hy_sh hy_bl
  have hmon_le : |canonicalCubeScale (killingRatio L) a_lat m| ^ n *
        (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
          Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2)))) ≤ ε_mon m := by
    dsimp only [ε_mon, C_box]
    calc |canonicalCubeScale (killingRatio L) a_lat m| ^ n *
            (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
              Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2))))
        ≤ (a_lat m) ^ (-(q : ℤ)) *
            (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
              Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2)))) :=
          mul_le_mul_of_nonneg_right hmZ (by positivity)
      _ = 6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
            ((a_lat m) ^ (-(q : ℤ)) *
              Real.exp (-(freeAlphaSchedule δ_Z a_lat q m * (δ_Z / 2)))) := by ring
  exact hb.trans (add_le_add le_rfl hmon_le)

end RelativeBoxMarkovTowerAndBridgeI

/-!
## Section 4 (`QHBD4`): Canonical Hasenfratz Schedule Reindexing & `Layer3AQuotientTransferContract`
Weld
-/

section HasenfratzScheduleAndLayer3AWeld

/-- **`QHBD4a` (`hasenfratz_schedule_cold_transfer_and_self_zero` — zero open hypotheses):**
    Packages `Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin` into
    `hasenfratz_reindex_faithfulTwoLoop_to_quotient` (`QMTD4b`), producing an aligned quotient
    schedule `(β_cross, δβ)` with
    `faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc₀ (m + m₁) = killingCouplingRatio F_sc L *
      twoLoopBetaSchedule G L β_cross δβ m + hasenfratzOneLoopShift ...` identically for all
    `m : ℕ` (`hasenfratzOneLoopShift = 0` on faithful self-pullbacks). -/
theorem hasenfratz_schedule_cold_transfer_and_self_zero
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) (M₀ : ℕ) [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc₀ : ℕ → ℝ}
    (hδ_sc₀_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₀ m)
    (hδ_sc₀_zero : Tendsto δβ_sc₀ atTop (𝓝 0))
    (hcold_sc₀ : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc₀ m) (dyadicConfBase M₀ m) ≤ 1 / 80) :
    let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hker_fin
    ∃ (m₁ : ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ),
      0 < dyadicConfBase M₀ m₁ ∧
      2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
      (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) ∧
      Tendsto δβ atTop (𝓝 0) ∧
      (∀ m : ℕ, twoLoopSpacing ℓ_conf (dyadicConfBase M₀ m₁) m =
        twoLoopSpacing ℓ_conf M₀ (m + m₁)) ∧
      (∀ m : ℕ,
        faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc₀ (m + m₁) =
          killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase (dyadicConfBase M₀ m₁) m) ≤ 1 / 80) := by
  intro Δβ_1loop
  obtain ⟨m₁, β_cross, δβ, hM₁_pos, hβc, hδ_lo, hδ_zero, hdyad, hsp, _, hsched⟩ :=
    hasenfratz_reindex_faithfulTwoLoop_to_quotient F_sc L ℓ_conf M₀ hβ_sc₀
      hδ_sc₀_lo hδ_sc₀_zero Δβ_1loop
  refine ⟨m₁, β_cross, δβ, hM₁_pos, hβc, hδ_lo, hδ_zero, hsp,
    fun m ↦ (hsched m).symm, fun m ↦ ?_⟩
  rw [hsched m, hdyad m]
  exact hcold_sc₀ (m + m₁)

/-- **`QHBD4b` (`layer3A_quotient_transfer_of_twoBridge_and_hasenfratz`):**
    Matches the **exact binder-by-binder signature** of
    `Layer3AQuotientTransferContract.hasenfratz_shift_and_shell_transfer`
    (`InterfaceCheck.lean:1404–1453`), supplying the canonical closed-form witness
    `Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` and welding
    two-bridge shell decay (`QTBC4b-2`) into quarter-box `offDiagShell4D n δ` `siteCorr`
    convergence across all `2 ≤ n` and `0 < δ`. -/
theorem layer3A_quotient_transfer_of_twoBridge_and_hasenfratz
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L))
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (htwoBridge :
      let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
      ∀ {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ α_seq : ℕ → ℝ,
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier Z_G (β_G m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr s_tamed (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε₁ m) ∧
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let Z_sc :=
                  killingAmplitudeRatio F_sc L *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                |siteCorr s_tamed (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                    (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField F_sc Z_sc β_sc
                      (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε₂ m)) :
    ∃ Δβ_1loop : ℝ,
      ∀ {ℓ_conf : ℝ} (_hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
        {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
        (_hδ_zero : Tendsto δβ atTop (𝓝 0))
        (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
        (_hcold_sc : ∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80),
        let β_G := twoLoopBetaSchedule G L β_cross δβ
        let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
        let Z_sc := fun m : ℕ ↦
          killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              (∀ i : Fin n,
                euclidNormSq4 (y i) ≤
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) ^ 2) →
              |siteCorr L.carrier.wilsonPlaq (β_G m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                    (β_G m) (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr F_sc.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
  have _ := hπG_cont; have _ := hπG_surj; have _ := hπG_cent; have _ := hπG_haar
  have _ := hπ_cent; have _ := hπ_haar; have _ := hcompat
  refine ⟨hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin, ?_⟩
  intro ℓ_conf hℓ M₁ iM₁ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold_sc
  have : NeZero M₁ := iM₁
  obtain ⟨α_seq, hB1, hB2⟩ := htwoBridge hℓ hβc hδ_lo hδ_zero K hK_top hcold_sc
  exact @twoBridge_quotient_shell_transfer G_sc G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    d_sc F_sc L π_G hπG_ker_fin.fintype
    (twoLoopTorusSide M₁ K) _ (twoLoopSpacing ℓ_conf M₁) (twoLoopBetaSchedule G L β_cross δβ)
    α_seq (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) hB1 hB2

end HasenfratzScheduleAndLayer3AWeld

end

end Aperanton.QuotientHasenfratzAndBridgeDischarge4D

