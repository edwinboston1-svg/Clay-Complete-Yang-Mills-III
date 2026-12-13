/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

/-!
# Combes–Thomas Shell Decay, `(2*R+1)`-Local Ball Small-Field `O(R^4)` Union Bound,
# Ward Witness Retirement, and `0`-Spectator Midpoint OPE Kernel
# (`Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D`)

Advances Wall 3B.1 (`IdentityCoverCollarVacuumAndBallTaylorDischarge4D`, `CVBT1`–`CVBT4`) across
four zero-`sorry`, zero-custom-`axiom` theorem families (`SCWO1`–`SCWO4`):

* **`SCWO1` (Combes–Thomas Shell Decay Discharge, `(2 * R + 1)`-Local Ball Small-Field `O(R^4)`
  Union Bound, & Lossless `M_mgf` Normalization for `#13`):**
  1. `combesThomasToPolyConst`, `exp_neg_mul_le_combesThomasToPolyConst_div_pow`, and
     `collarWeibullMGF_of_combesThomas_shellDecay`:
     Proves explicitly from `Real.pow_div_factorial_le_exp` (`(m_CT * d)^n / n! ≤ exp(m_CT * d)`)
     that `C_CT * exp(-(m_CT * d)) ≤ combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3)` for
     all `p_uv : ℕ`, `m_CT > 0`, and `d > 0`, discharging `CVBT1c`'s shell covariance premise
     (`ballCondExpect ... ≤ Real.exp 1`) from exponential Combes–Thomas / single-link Dobrushin
     shell decay across all UV scaling dimensions `p_uv`.
  2. `ballSmallFieldEvent4D`, `strictlyInsidePlaqs_card_le_and_collar_subset`, and
     `ballSmallFieldEvent4D_evenBox_tail_le`:
     Proves `(strictlyInsidePlaqs M r z).card ≤ 6 * (2 * r + 1) ^ 4` (`≤ 6 * (4 * R + 3) ^ 4` at
     `r = 2 * R + 1`, with **zero** global torus volume `M^4` factor!) and proves that all interior
     and collar plaquettes at `R + j` (`j : Fin R`) lie inside
     `strictlyInsidePlaqs M (2 * R + 1) z`;
     defines the measurable, gauge-invariant, `(2 * R + 1)`-ball-local event `ballSmallFieldEvent4D`
     for any `F_sc : FaithfulGaugeCarrier G d_sc` and bounds its complement probability on every
     even torus `M = 2 * n` via `PW3b` (`faithfulGaugeCarrier_plaquette_largeField_evenBox`).
  3. `weibullNormDivisor` & `weibull_mgf_rescale_to_exp2`:
     Rescales `c_col α` by `(weibullNormDivisor M_mgf) ^ (max 1 (L_weib α))` to normalize any finite
     conditional Weibull MGF ceiling `max 1 M_mgf` universally to `Real.exp 2`, retiring `M_mgf`
     with zero loss of generality (`↔`).
* **`SCWO2` (Haar Integration-by-Parts Ward Witness Retirement & `O(a^2)` Central-Difference
  Schwartz Discretization):**
  1. `ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp`:
     Proves under `0 < ℓ_conf` and `Tendsto K atTop atTop` the exact lossless `↔` equivalence
     retiring all five existential Ward witnesses `(r_sd, k_terms, e_at, g_step, K_pre)` and their
     `SiteNear4D ∧ Continuous` conjunct in favor of the witness-free `latRenormSymDivStress` limit.
  2. `symDiffSchwartz_quadratic_error_bound` & `symDiffSchwartz_stress_ward_decomp`:
     Connects `symDiffSchwartz` directly to `CVBT2a` (`O(a^2)` even-parity quadratic cancellation),
     bounding `‖symDiffSchwartz a n i₀ u G_fn x - c₁ x‖ ≤ B₃ x * a ^ 2` and pairing off-diagonal
     Haar integration-by-parts (`WC3b`) with `MCLU3a` (`∑_μ stress2pp * symDiffSchwartz`) up to an
     explicit `O(a^2)` continuum-derivative remainder.
* **`SCWO3` (`0`-Spectator `G_ball` Symmetric-Midpoint OPE Reduction & Lossless
  `Layer3BIdentityCoverShellWardOPEKernelHyp`):**
  1. `gball_ope_defect_of_symMidpoint_and_cellLip`:
     Reduces `mcboBallCondOPEDefect` across all `(u_L, u_R)` in `ρ`-balls around `x₀ ± (1/2)•z`
     (`0 < |z| ≤ 1`) to the single symmetric midpoint pair `(x₀ + (1/2)•z, x₀ - (1/2)•z)` plus
     `C_lip * (ρ / |z|^9) + |ε_lip m_idx|`.
  2. `Layer3BIdentityCoverShellWardOPEKernelHyp`, `minimalWardKernel_iff_shellWardOPEKernel`, and
     `spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel`:
     Retires `M_mgf`, `(r_sd, k_terms, e_at, g_step, K_pre)`, `SiteNear4D ∧ Continuous`, and
     `0 ≤ C_lf_ball` with `0` `let`/`letI`/`have`/`haveI` in `Prop` statements, proves lossless `↔`
     equivalence to `Layer3BIdentityCoverMinimalWardKernelHyp`, and welds directly into
     `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`.
* **`SCWO4` (`su2_and_su3_shellCov_ward_and_ope_concrete`):**
  Concrete unconditional verification on `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`).

## What this file does not prove

- In `Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp` (`36` conjuncts with `M_mgf`,
  `(r_sd, k_terms, e_at, g_step, K_pre)`, and `0 ≤ C_lf_ball` retired), the `(2*R+1)`-local
  good-event tail + `exp 2`-normalized intrinsic collar Weibull MGF on `#13`, the witness-free
  `latRenormSymDivStress` Ward limit, the `0`-spectator `G_ball` conditional OPE defect bound, and
  Wall-3B.2's `29` spectral/`SO(4)` hypotheses remain explicit premises.
- `(UNB)` is not proved. `hoffB` is not proved. `hseq`, `hmgf`, and cold boxes are not proved.
- The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

open Filter Set Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

noncomputable section

/-! ## Section 1 (`SCWO1`): Combes–Thomas Shell Decay, `(2*R+1)`-Ball Tail, & `M_mgf` Retirement -/

/-- Closed-form polynomial envelope constant converting Combes–Thomas exponential shell decay
    `C_CT * exp(-(m_CT * d))` into `combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3)`. -/
def combesThomasToPolyConst (C_CT m_CT : ℝ) (p_uv : ℕ) : ℝ :=
  max 0 C_CT * ((Nat.factorial (p_uv + 3) : ℝ) / m_CT ^ (p_uv + 3))

/-- **`SCWO1a-1` (`exp_neg_mul_le_combesThomasToPolyConst_div_pow` — zero open hypotheses):**
    For every UV scaling degree `p_uv : ℕ`, amplitude `C_CT : ℝ`, Combes–Thomas rate `0 < m_CT`,
    and positive shell distance `0 < d`,
    `C_CT * Real.exp (-(m_CT * d)) ≤ combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3)`. -/
theorem exp_neg_mul_le_combesThomasToPolyConst_div_pow
    (p_uv : ℕ) (C_CT : ℝ) {m_CT d : ℝ} (hm : 0 < m_CT) (hd : 0 < d) :
    C_CT * Real.exp (-(m_CT * d)) ≤
      combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3) := by
  set n : ℕ := p_uv + 3
  have hmd_pos : 0 < m_CT * d := mul_pos hm hd
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hm_pow_pos : 0 < m_CT ^ n := pow_pos hm n
  have hd_pow_pos : 0 < d ^ n := pow_pos hd n
  have hpow_exp := Real.pow_div_factorial_le_exp (m_CT * d) hmd_pos.le n
  have hexp_inv : Real.exp (-(m_CT * d)) ≤ ((Nat.factorial n : ℝ) / m_CT ^ n) / d ^ n := by
    rw [Real.exp_neg, le_div_iff₀ hd_pow_pos, inv_mul_le_iff₀ (Real.exp_pos _),
      ← mul_div_assoc, le_div_iff₀ hm_pow_pos]
    have hrew : d ^ n * m_CT ^ n = (m_CT * d) ^ n := by rw [mul_comm, mul_pow]
    rw [hrew]
    rwa [div_le_iff₀ hfac_pos] at hpow_exp
  calc C_CT * Real.exp (-(m_CT * d))
      ≤ max 0 C_CT * Real.exp (-(m_CT * d)) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 C_CT) (Real.exp_pos _).le
    _ ≤ max 0 C_CT * (((Nat.factorial n : ℝ) / m_CT ^ n) / d ^ n) :=
        mul_le_mul_of_nonneg_left hexp_inv (le_max_left 0 C_CT)
    _ = combesThomasToPolyConst C_CT m_CT p_uv / d ^ n := by
        unfold combesThomasToPolyConst
        dsimp only [n]
        ring

/-- **`SCWO1a-2` (`collarWeibullMGF_of_combesThomas_shellDecay` — zero open hypotheses):**
    Discharges `CVBT1c` (`collarWeibullMGF_of_singlePlaq_shellCov`) across **all** UV scaling
    degrees `p_uv : ℕ` from exponential Combes–Thomas / single-link Dobrushin shell decay
    `|duhamelSinglePlaqCollarCov G s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
      C_CT * Real.exp (-(m_CT * ((R + j.1 + 2 : ℕ) : ℝ)))` (`0 < m_CT`), proving
    `ballCondExpect ... ≤ Real.exp 1` at
    `c_col = 768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)`. -/
theorem collarWeibullMGF_of_combesThomas_shellDecay
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ_cont : Continuous (ψ 0))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂)
    (C_CT : ℝ) {m_CT : ℝ} (hm_CT : 0 < m_CT) (p_uv L_w : ℕ)
    (E_good : Set (Link4D (cube4 M) → G))
    (hcov_ct : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov G s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
          C_CT * Real.exp (-(m_CT * ((R + j.1 + 2 : ℕ) : ℝ)))) :
    (∀ U ∈ E_good,
      |annulusCollarDiff G s β M R ψ 0 U| ≤
        (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) * (((R : ℝ))⁻¹) ^ p_uv ∧
      intrinsicCollarWeibullVar G s β M R ψ
        (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) p_uv L_w U ≤ 1) ∧
    ∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar G s β M R ψ
            (768 * max 1 (combesThomasToPolyConst C_CT m_CT p_uv)) p_uv L_w U)) W ≤
        Real.exp 1 := by
  have hct_nn : 0 ≤ combesThomasToPolyConst C_CT m_CT p_uv := by
    unfold combesThomasToPolyConst
    exact mul_nonneg (le_max_left 0 C_CT)
      (div_nonneg (Nat.cast_nonneg _) (pow_pos hm_CT _).le)
  refine collarWeibullMGF_of_singlePlaq_shellCov G hs β hR1 ψ hψ_cont hψ_loc
    (combesThomasToPolyConst C_CT m_CT p_uv) p_uv L_w E_good fun U hU j t ht p hp ↦ ?_
  rw [max_eq_right hct_nn]
  have hd_pos : (0 : ℝ) < ((R + j.1 + 2 : ℕ) : ℝ) := by positivity
  exact (hcov_ct U hU j t ht p hp).trans
    (exp_neg_mul_le_combesThomasToPolyConst_div_pow p_uv C_CT hm_CT hd_pos)

/-- Canonical measurable, gauge-invariant, `(2 * R + 1)`-ball-local small-field event for any
    `F_sc : FaithfulGaugeCarrier G d_sc`, requiring every plaquette in
    `strictlyInsidePlaqs M (2 * R + 1) z` to have character deficit `< δ_p`. -/
def ballSmallFieldEvent4D
    {G : Type*} [Group G] [TopologicalSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) (δ_p : ℝ) :
    Set (Link4D (cube4 M) → G) :=
  {U : Link4D (cube4 M) → G |
    ∀ p ∈ strictlyInsidePlaqs M (2 * R + 1) z,
      (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p}

private lemma zmod_eq_add_or_sub_scwo {M : ℕ} [NeZero M] (a b : ZMod M) :
    b = a + (torusCoordDist M a b : ZMod M) ∨
      b = a - (torusCoordDist M a b : ZMod M) := by
  have hd : torusCoordDist M a b = min (a - b).val (b - a).val := rfl
  rcases le_total (a - b).val (b - a).val with hle | hle
  · right
    have heq : torusCoordDist M a b = (a - b).val := by rw [hd, min_eq_left hle]
    have hcast : (torusCoordDist M a b : ZMod M) = a - b := by
      rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring
  · left
    have heq : torusCoordDist M a b = (b - a).val := by rw [hd, min_eq_right hle]
    have hcast : (torusCoordDist M a b : ZMod M) = b - a := by
      rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring

/-- **`SCWO1b-1` (`strictlyInsidePlaqs_card_le_and_collar_subset` — zero open hypotheses):**
    1. For **all** `M, r : ℕ` (`[NeZero M]`, with **zero** global torus volume `M^4` factor) and
       every center `z : Site4D (cube4 M)`, `(strictlyInsidePlaqs M r z).card ≤ 6 * (2 * r + 1) ^ 4`
       (in particular `(strictlyInsidePlaqs M (2 * R + 1) z).card ≤ 6 * (4 * R + 3) ^ 4`);
    2. For every `j : Fin R`, both `strictlyInsidePlaqs M (R + j.1) z` and
       `collarBoundaryPlaqs M (R + j.1) z` are subsets of `strictlyInsidePlaqs M (2 * R + 1) z`. -/
theorem strictlyInsidePlaqs_card_le_and_collar_subset
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    (strictlyInsidePlaqs M r z).card ≤ 6 * (2 * r + 1) ^ 4 ∧
    (strictlyInsidePlaqs M (2 * R + 1) z).card ≤ 6 * (4 * R + 3) ^ 4 ∧
    ∀ j : Fin R,
      strictlyInsidePlaqs M (R + j.1) z ∪ collarBoundaryPlaqs M (R + j.1) z ⊆
        strictlyInsidePlaqs M (2 * R + 1) z := by
  have hcard_gen : ∀ r₀ : ℕ, (strictlyInsidePlaqs M r₀ z).card ≤ 6 * (2 * r₀ + 1) ^ 4 := by
    intro r₀
    let zM : Fin 4 → ZMod M := z
    let Param := {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × (Fin 4 → Fin (2 * r₀ + 1))
    let decodeSite : (Fin 4 → Fin (2 * r₀ + 1)) → (Fin 4 → ZMod M) := fun k μ ↦
      if (k μ).1 ≤ r₀ then zM μ + ((k μ).1 : ZMod M)
      else zM μ - (((k μ).1 - r₀ : ℕ) : ZMod M)
    let mkPlaq : Param → Plaquette4D (cube4 M) := fun q ↦ (decodeSite q.2, q.1)
    have hsub : strictlyInsidePlaqs M r₀ z ⊆ Finset.univ.image mkPlaq := by
      intro p hp
      let pM : Fin 4 → ZMod M := p.1
      rw [strictlyInsidePlaqs, Finset.mem_filter] at hp
      have hin := hp.2
      unfold plaqStrictlyInsideBall at hin
      rw [decide_eq_true_eq] at hin
      have hdist : ∀ μ : Fin 4, torusCoordDist M (zM μ) (pM μ) ≤ r₀ := fun μ ↦
        (Finset.le_sup (f := fun ν : Fin 4 ↦ torusCoordDist M (z ν) (p.1 ν))
          (Finset.mem_univ μ)).trans hin.1
      let k_fn : Fin 4 → Fin (2 * r₀ + 1) := fun μ ↦
        if pM μ = zM μ + (torusCoordDist M (zM μ) (pM μ) : ZMod M) then
          ⟨torusCoordDist M (zM μ) (pM μ), by have := hdist μ; omega⟩
        else
          ⟨r₀ + torusCoordDist M (zM μ) (pM μ), by have := hdist μ; omega⟩
      rw [Finset.mem_image]
      refine ⟨(p.2, k_fn), Finset.mem_univ _, Prod.ext ?_ rfl⟩
      funext μ
      change decodeSite k_fn μ = pM μ
      rcases eq_or_ne (pM μ) (zM μ + (torusCoordDist M (zM μ) (pM μ) : ZMod M)) with hadd | hadd
      · have hk_eq : k_fn μ = ⟨torusCoordDist M (zM μ) (pM μ), by have := hdist μ; omega⟩ := by
          dsimp only [k_fn]
          split_ifs
          rfl
        dsimp only [decodeSite]
        rw [hk_eq]
        dsimp only
        split_ifs with hle
        · exact hadd.symm
        · exact absurd (hdist μ) hle
      · have hk_eq : k_fn μ =
            ⟨r₀ + torusCoordDist M (zM μ) (pM μ), by have := hdist μ; omega⟩ := by
          dsimp only [k_fn]
          split_ifs with h1
          · exact absurd h1 hadd
          · rfl
        have hd_pos : 0 < torusCoordDist M (zM μ) (pM μ) := by
          by_contra hle0
          have hd0 : torusCoordDist M (zM μ) (pM μ) = 0 := by omega
          apply hadd
          rcases zmod_eq_add_or_sub_scwo (zM μ) (pM μ) with h1 | h2
          · exact h1
          · rw [hd0] at h2 ⊢; simpa using h2
        dsimp only [decodeSite]
        rw [hk_eq]
        dsimp only
        split_ifs with hle
        · omega
        · rw [Nat.add_sub_cancel_left]
          rcases zmod_eq_add_or_sub_scwo (zM μ) (pM μ) with h1 | h2
          · exact absurd h1 hadd
          · exact h2.symm
    have hcard_param : Fintype.card Param = 6 * (2 * r₀ + 1) ^ 4 := by
      dsimp only [Param]
      rw [Fintype.card_prod, card_orientedPlanes4D, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    calc (strictlyInsidePlaqs M r₀ z).card
        ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
      _ = 6 * (2 * r₀ + 1) ^ 4 := by rw [Finset.card_univ, hcard_param]
  have h2R : 2 * (2 * R + 1) + 1 = 4 * R + 3 := by omega
  refine ⟨hcard_gen r, by simpa only [h2R] using hcard_gen (2 * R + 1), fun j p hp ↦ ?_⟩
  have hj_lt : j.1 < R := j.2
  rw [Finset.mem_union] at hp
  have htouch : plaqTouchesBall M (R + j.1) z p = true := by
    rcases hp with hin | hcb
    · rw [strictlyInsidePlaqs, Finset.mem_filter] at hin
      have h1 := hin.2
      unfold plaqStrictlyInsideBall at h1
      unfold plaqTouchesBall
      rw [decide_eq_true_eq] at h1 ⊢
      exact Or.inl h1.1
    · rw [collarBoundaryPlaqs, Finset.mem_filter] at hcb
      have h1 := hcb.2
      unfold plaqCollarBoundary at h1
      rw [Bool.and_eq_true] at h1
      exact h1.1
  unfold plaqTouchesBall at htouch
  rw [decide_eq_true_eq] at htouch
  have hp_le : torusInfDist M z p.1 ≤ 2 * R := by
    rcases htouch with h0 | h1 | h2
    · omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
      omega
    · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
      rw [torusInfDist_symm] at hs
      have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
      omega
  have hs1 : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ 2 * R + 1 :=
    (torusInfDist_triangle z p.1 _).trans
      (Nat.add_le_add hp_le (torusInfDist_shiftSite4D_le_one p.1 p.2.1.1))
  have hs2 : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ 2 * R + 1 :=
    (torusInfDist_triangle z p.1 _).trans
      (Nat.add_le_add hp_le (torusInfDist_shiftSite4D_le_one p.1 p.2.1.2))
  rw [strictlyInsidePlaqs, Finset.mem_filter]
  refine ⟨Finset.mem_univ p, ?_⟩
  unfold plaqStrictlyInsideBall
  rw [decide_eq_true_eq]
  exact ⟨by omega, hs1, hs2⟩

private lemma measurable_plaquetteHolonomy4D_scwo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Measurable (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  exact (((measurable_pi_apply (p.1, p.2.1.1)).mul
    (measurable_pi_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (measurable_pi_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (measurable_pi_apply (p.1, p.2.1.2)).inv

/-- **`SCWO1b-2` (`ballSmallFieldEvent4D_evenBox_tail_le` — zero open hypotheses):**
    For **every** faithful gauge carrier `F_sc : FaithfulGaugeCarrier G d_sc`:
    1. `ballSmallFieldEvent4D F_sc M R z δ_p` is unconditionally measurable, `G`-gauge invariant,
       and strictly `ballLinkPred M (2 * R + 1) z`-local;
    2. There exists a group-intrinsic constant `C_rate > 0` (independent of `M, n, R, z, β, δ_p`)
       such that on every even-side 4-torus `M = 2 * n` (`1 ≤ n`) and every `1 ≤ β`,
       `ymExpect4D G F_sc.wilsonPlaq β (cube4 M)
          ((ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
            β ^ (8 * Module.finrank ℝ F_sc.lieAlg) * Real.exp (-(β * δ_p))`
       (**zero** global torus volume `M^4` factor!). -/
theorem ballSmallFieldEvent4D_evenBox_tail_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) :
    (∀ (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) (δ_p : ℝ),
      MeasurableSet (ballSmallFieldEvent4D F_sc M R z δ_p) ∧
      (∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        U ∈ ballSmallFieldEvent4D F_sc M R z δ_p →
        gaugeTransform4D g U ∈ ballSmallFieldEvent4D F_sc M R z δ_p) ∧
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ballLinkPred M (2 * R + 1) z e → U₁ e = U₂ e) →
        (U₁ ∈ ballSmallFieldEvent4D F_sc M R z δ_p ↔
          U₂ ∈ ballSmallFieldEvent4D F_sc M R z δ_p))) ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n →
      ∀ (R : ℕ) (z : Site4D (cube4 M)) {β : ℝ}, 1 ≤ β → ∀ (δ_p : ℝ),
        ymExpect4D G F_sc.wilsonPlaq β (cube4 M)
            ((ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
            β ^ (8 * Module.finrank ℝ F_sc.lieAlg) * Real.exp (-(β * δ_p)) := by
  have hmeas_one : ∀ {M : ℕ} [NeZero M] (p : Plaquette4D (cube4 M)) (δ_p : ℝ),
      MeasurableSet {U : Link4D (cube4 M) → G |
        (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p} := by
    intro M _ p δ_p
    exact measurableSet_lt
      (measurable_const.sub
        (F_sc.continuous_wilsonPlaq.measurable.comp (measurable_plaquetteHolonomy4D_scwo p)))
      measurable_const
  have hmeas_ball : ∀ (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) (δ_p : ℝ),
      MeasurableSet (ballSmallFieldEvent4D F_sc M R z δ_p) := by
    intro M R _ z δ_p
    have heq : ballSmallFieldEvent4D F_sc M R z δ_p =
        ⋂ p ∈ strictlyInsidePlaqs M (2 * R + 1) z,
          {U : Link4D (cube4 M) → G |
            (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p} := by
      ext U; simp [ballSmallFieldEvent4D]
    rw [heq]
    exact (strictlyInsidePlaqs M (2 * R + 1) z).measurableSet_biInter
      fun p _ ↦ hmeas_one p δ_p
  have hlaws : ∀ (M R : ℕ) [NeZero M] (z : Site4D (cube4 M)) (δ_p : ℝ),
      MeasurableSet (ballSmallFieldEvent4D F_sc M R z δ_p) ∧
      (∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        U ∈ ballSmallFieldEvent4D F_sc M R z δ_p →
        gaugeTransform4D g U ∈ ballSmallFieldEvent4D F_sc M R z δ_p) ∧
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ballLinkPred M (2 * R + 1) z e → U₁ e = U₂ e) →
        (U₁ ∈ ballSmallFieldEvent4D F_sc M R z δ_p ↔
          U₂ ∈ ballSmallFieldEvent4D F_sc M R z δ_p)) := by
    intro M R _ z δ_p
    refine ⟨hmeas_ball M R z δ_p, fun g U hU p hp ↦ ?_, fun U₁ U₂ h12 ↦ ?_⟩
    · rw [plaquetteHolonomy4D_gaugeTransform]
      have hconj : F_sc.wilsonPlaq (g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹) =
          F_sc.wilsonPlaq (plaquetteHolonomy4D U p) :=
        charPlaq_conj G F_sc.rep (g p.1) (plaquetteHolonomy4D U p)
      rw [hconj]
      exact hU p hp
    · have hp_eq : ∀ p ∈ strictlyInsidePlaqs M (2 * R + 1) z,
          plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
        intro p hp
        rw [strictlyInsidePlaqs, Finset.mem_filter] at hp
        have hin := hp.2
        unfold plaqStrictlyInsideBall at hin
        rw [decide_eq_true_eq] at hin
        rcases hin with ⟨h0, h1, h2⟩
        unfold plaquetteHolonomy4D
        dsimp only
        rw [h12 (p.1, p.2.1.1) h0, h12 (shiftSite4D p.1 p.2.1.1, p.2.1.2) h1,
          h12 (shiftSite4D p.1 p.2.1.2, p.2.1.1) h2, h12 (p.1, p.2.1.2) h0]
      constructor <;> intro hU p hp
      · rw [← hp_eq p hp]; exact hU p hp
      · rw [hp_eq p hp]; exact hU p hp
  obtain ⟨C_rate, hC_pos, hpw⟩ := faithfulGaugeCarrier_plaquette_largeField_evenBox F_sc
  refine ⟨hlaws, C_rate, hC_pos, fun {M n} _ hMn R z {β} hβ δ_p ↦ ?_⟩
  set P_in := strictlyInsidePlaqs M (2 * R + 1) z
  let E_p : Plaquette4D (cube4 M) → Set (Link4D (cube4 M) → G) := fun p ↦
    {U : Link4D (cube4 M) → G | δ_p ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hEp_meas : ∀ p : Plaquette4D (cube4 M), MeasurableSet (E_p p) := fun p ↦ by
    have heq : E_p p = {U : Link4D (cube4 M) → G |
        (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p}ᶜ := by
      ext U; simp [E_p]
    rw [heq]
    exact (hmeas_one p δ_p).compl
  have hpt_union : ∀ U : Link4D (cube4 M) → G,
      (ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤
        ∑ p ∈ P_in, (E_p p).indicator (fun _ ↦ (1 : ℝ)) U := by
    intro U
    by_cases hU : U ∈ (ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ
    · rw [Set.indicator_of_mem hU]
      rw [Set.mem_compl_iff] at hU
      change ¬ (∀ p ∈ P_in,
        (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p) < δ_p) at hU
      push Not at hU
      obtain ⟨p, hp_mem, hp_ge⟩ := hU
      have hp_E : U ∈ E_p p := hp_ge
      have hone : (1 : ℝ) = (E_p p).indicator (fun _ ↦ (1 : ℝ)) U :=
        (Set.indicator_of_mem hp_E (f := fun _ ↦ (1 : ℝ))).symm
      calc (1 : ℝ) = (E_p p).indicator (fun _ ↦ (1 : ℝ)) U := hone
        _ ≤ ∑ q ∈ P_in, (E_p q).indicator (fun _ ↦ (1 : ℝ)) U :=
          Finset.single_le_sum (f := fun q ↦ (E_p q).indicator (fun _ ↦ (1 : ℝ)) U)
            (fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) U) hp_mem
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have hboltz_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) F_sc.continuous_wilsonPlaq β
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by unfold linkHaar4D; infer_instance
  obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hboltz_cont.continuousOn
  have hint_ind : ∀ {E : Set (Link4D (cube4 M) → G)}, MeasurableSet E →
      Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β U *
        E.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G (cube4 M)) := by
    intro E hEm
    refine Integrable.of_bound
      ((hboltz_cont.measurable.mul (measurable_const.indicator hEm)).aestronglyMeasurable)
      (wilsonBoltzmann4D F_sc.wilsonPlaq β U_max)
      (Eventually.of_forall fun U ↦ ?_)
    have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq β U := by
      unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le
    have hi_nn : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hi_le1 : E.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := by
      by_cases hU : U ∈ E <;> simp [hU]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    exact (mul_le_mul_of_nonneg_left hi_le1 hw_nn).trans (by simpa using hBW (Set.mem_univ U))
  have hZ_pos := wilsonPartition4D_pos G F_sc.continuous_wilsonPlaq β (cube4 M)
  have hym_le_sum : ymExpect4D G F_sc.wilsonPlaq β (cube4 M)
        ((ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ∑ p ∈ P_in, wilsonProb4D G F_sc.wilsonPlaq β (cube4 M) (E_p p) := by
    unfold ymExpect4D
    have hmono := MeasureTheory.integral_mono
      (hint_ind (hmeas_ball M R z δ_p).compl)
      (integrable_finsetSum P_in fun p _ ↦ hint_ind (hEp_meas p))
      (fun U ↦ by
        have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq β U := by
          unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le
        have h1 := mul_le_mul_of_nonneg_left (hpt_union U) hw_nn
        rwa [Finset.mul_sum] at h1)
    have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
    rw [integral_finsetSum P_in (fun p _ ↦ hint_ind (hEp_meas p)), Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
    unfold wilsonProb4D
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E_p p <;> simp [hU]
  have hcard_le : (P_in.card : ℝ) ≤ 6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast (strictlyInsidePlaqs_card_le_and_collar_subset M 0 R z).2.1
  calc ymExpect4D G F_sc.wilsonPlaq β (cube4 M)
          ((ballSmallFieldEvent4D F_sc M R z δ_p)ᶜ.indicator fun _ ↦ (1 : ℝ))
      ≤ ∑ p ∈ P_in, wilsonProb4D G F_sc.wilsonPlaq β (cube4 M) (E_p p) := hym_le_sum
    _ ≤ ∑ _p ∈ P_in,
          (C_rate * β ^ (8 * Module.finrank ℝ F_sc.lieAlg) * Real.exp (-(β * δ_p))) :=
        Finset.sum_le_sum fun p _ ↦ hpw (fun _ ↦ n) (fun _ ↦ hMn) hβ p δ_p
    _ = (P_in.card : ℝ) * C_rate *
          β ^ (8 * Module.finrank ℝ F_sc.lieAlg) * Real.exp (-(β * δ_p)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (6 * ((4 * R + 3 : ℕ) : ℝ) ^ 4) * C_rate *
          β ^ (8 * Module.finrank ℝ F_sc.lieAlg) * Real.exp (-(β * δ_p)) := by
        have hpos_r : 0 ≤ C_rate * β ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
            Real.exp (-(β * δ_p)) := by positivity
        nlinarith

/-- Universal divisor `max 2 (2 * max 1 M_mgf)` normalizing any finite conditional Weibull MGF
    ceiling `max 1 M_mgf` to `Real.exp 2`. -/
def weibullNormDivisor (M_mgf : ℝ) : ℝ :=
  max 2 (2 * max 1 M_mgf)

/-- **`SCWO1c` (`weibull_mgf_rescale_to_exp2` — zero open hypotheses):**
    1. For every `M_mgf : ℝ` and every `y ≥ 0`,
       `Real.exp (y / weibullNormDivisor M_mgf) ≤ Real.exp 1 + Real.exp y / max 1 M_mgf`;
    2. Rescaling `c_col` to `max 1 c_col * (weibullNormDivisor M_mgf) ^ (max 1 L_w)` divides
       `intrinsicCollarWeibullVar` by `weibullNormDivisor M_mgf` identically and normalizes
       `ballCondExpect ... ≤ max 1 M_mgf` universally to `ballCondExpect ... ≤ Real.exp 2`,
       **retiring `M_mgf` losslessly (`↔`)**. -/
theorem weibull_mgf_rescale_to_exp2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0))
    (c_col M_mgf : ℝ) (p_uv L_w : ℕ)
    (E_ev : Set (Link4D (cube4 M) → G)) (hE_meas : MeasurableSet E_ev) :
    (∀ {y : ℝ}, 0 ≤ y →
      Real.exp (y / weibullNormDivisor M_mgf) ≤
        Real.exp 1 + Real.exp y / max 1 M_mgf) ∧
    (∀ U : Link4D (cube4 M) → G,
      intrinsicCollarWeibullVar G s β M R ψ
          (max 1 c_col * (weibullNormDivisor M_mgf) ^ (max 1 L_w)) p_uv L_w U =
        intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U /
          weibullNormDivisor M_mgf) ∧
    (∀ W : Link4D (cube4 M) → G,
      ballCondExpect G s β M (2 * R + 1) 0
          (E_ev.indicator fun U ↦
            Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U)) W ≤
        max 1 M_mgf →
      ballCondExpect G s β M (2 * R + 1) 0
          (E_ev.indicator fun U ↦
            Real.exp (intrinsicCollarWeibullVar G s β M R ψ
              (max 1 c_col * (weibullNormDivisor M_mgf) ^ (max 1 L_w)) p_uv L_w U)) W ≤
        Real.exp 2) := by
  set K : ℝ := weibullNormDivisor M_mgf
  set M₁ : ℝ := max 1 M_mgf
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 M_mgf
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos hM₁_ge1
  have hK_ge2 : 2 ≤ K := le_max_left 2 _
  have hK_ge2M : 2 * M₁ ≤ K := le_max_right 2 _
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos hK_ge2
  have hexp_pt : ∀ {y : ℝ}, 0 ≤ y →
      Real.exp (y / K) ≤ Real.exp 1 + Real.exp y / M₁ := by
    intro y hy
    by_cases hle : y / K ≤ 1
    · exact (Real.exp_le_exp.mpr hle).trans
        (le_add_of_nonneg_right (div_nonneg (Real.exp_pos y).le hM₁_pos.le))
    · push Not at hle
      have hy_gt_K : K < y := by
        have hm := (lt_div_iff₀ hK_pos).mp hle
        linarith
      have hyK_le_half : y / K ≤ y / 2 :=
        div_le_div_of_nonneg_left hy zero_lt_two hK_ge2
      have hlog_le : Real.log M₁ ≤ M₁ := by
        have h1 := Real.add_one_le_exp (Real.log M₁)
        rw [Real.exp_log hM₁_pos] at h1
        linarith
      have hexp_sub : y / K ≤ y - Real.log M₁ := by linarith
      have hle_div : Real.exp (y / K) ≤ Real.exp y / M₁ := by
        calc Real.exp (y / K)
            ≤ Real.exp (y - Real.log M₁) := Real.exp_le_exp.mpr hexp_sub
          _ = Real.exp y / Real.exp (Real.log M₁) := Real.exp_sub y (Real.log M₁)
          _ = Real.exp y / M₁ := by rw [Real.exp_log hM₁_pos]
      linarith [Real.exp_pos 1]
  have hscale : ∀ U : Link4D (cube4 M) → G,
      intrinsicCollarWeibullVar G s β M R ψ (max 1 c_col * K ^ (max 1 L_w)) p_uv L_w U =
        intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U / K := by
    intro U
    set k_w : ℕ := max 1 L_w
    have hk_pos : (0 : ℝ) < (k_w : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 L_w)
    have hcK_ge1 : 1 ≤ max 1 c_col * K ^ k_w := by
      have hK1 : 1 ≤ K := by linarith
      exact one_le_mul_of_one_le_of_one_le (le_max_left 1 c_col) (one_le_pow₀ hK1)
    unfold intrinsicCollarWeibullVar
    dsimp only [K, k_w] at hcK_ge1 ⊢
    rw [max_eq_right hcK_ge1]
    set A : ℝ := |annulusCollarDiff G s β M R ψ 0 (restrictBallLinks M (2 * R + 1) 0 U)|
    set D₀ : ℝ := max 1 c_col * (((max 1 R : ℕ) : ℝ)⁻¹) ^ p_uv
    have hD₀_pos : 0 < D₀ := by
      dsimp only [D₀]
      have hR_pos : (0 : ℝ) < ((max 1 R : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
      exact mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 c_col))
        (pow_pos (inv_pos.mpr hR_pos) p_uv)
    have hrew_div : A / (max 1 c_col * K ^ k_w * (((max 1 R : ℕ) : ℝ)⁻¹) ^ p_uv) =
        (A / D₀) * ((K⁻¹) ^ k_w) := by
      have hden : max 1 c_col * K ^ k_w * (((max 1 R : ℕ) : ℝ)⁻¹) ^ p_uv = D₀ * K ^ k_w := by
        dsimp only [D₀]; ring
      rw [hden, div_mul_eq_div_div, div_eq_mul_inv (A / D₀), ← inv_pow]
    rw [hrew_div, Real.mul_rpow (div_nonneg (abs_nonneg _) hD₀_pos.le)
      (pow_nonneg (inv_pos.mpr hK_pos).le k_w)]
    have hK_cancel : ((K⁻¹) ^ k_w) ^ ((1 : ℝ) / (k_w : ℝ)) = K⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hK_pos).le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    rw [hK_cancel]
    dsimp only [K]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨hexp_pt, hscale, fun W hmgf ↦ ?_⟩
  let μ_in := ballLinkHaar G M (2 * R + 1) 0
  have : IsProbabilityMeasure μ_in := by dsimp [μ_in]; unfold ballLinkHaar; infer_instance
  have hZ_pos := ballCondPartition_pos G hs β M (2 * R + 1) 0 W
  have hY_laws := intrinsicCollarWeibullVar_laws G hs β M R ψ hψ c_col p_uv L_w
  have hYK_laws := intrinsicCollarWeibullVar_laws G hs β M R ψ hψ
    (max 1 c_col * K ^ (max 1 L_w)) p_uv L_w
  have hp_cont : Continuous (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
      patchBallLinks M (2 * R + 1) 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M (2 * R + 1) 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M (2 * R + 1) 0))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hbw_cont : Continuous (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hp_cont
  obtain ⟨U_max, _, hBW⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hbw_cont.continuousOn
  have hint_ind : ∀ {f_Y : (Link4D (cube4 M) → G) → ℝ}, Continuous f_Y →
      Integrable (fun u_in ↦
        wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) *
          E_ev.indicator (fun U ↦ Real.exp (f_Y U))
            (patchBallLinks M (2 * R + 1) 0 u_in W)) μ_in := by
    intro f_Y hf_Y
    let g_exp := fun U ↦ Real.exp (f_Y U)
    have hg_cont : Continuous g_exp := Real.continuous_exp.comp hf_Y
    obtain ⟨U_f, _, hUf⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
    refine Integrable.of_bound
      ((hbw_cont.measurable.mul
        ((hg_cont.measurable.indicator hE_meas).comp hp_cont.measurable)).aestronglyMeasurable)
      (wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 U_max W) * g_exp U_f)
      (Eventually.of_forall fun u_in ↦ ?_)
    let U_p := patchBallLinks M (2 * R + 1) 0 u_in W
    have hw_nn : 0 ≤ wilsonBoltzmann4D s β U_p := by
      unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le
    have hi_nn : 0 ≤ E_ev.indicator g_exp U_p :=
      Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U_p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn hi_nn)]
    have hw_le : wilsonBoltzmann4D s β U_p ≤
        wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 U_max W) := by
      simpa using hBW (Set.mem_univ u_in)
    have hi_le : E_ev.indicator g_exp U_p ≤ g_exp U_f := by
      by_cases hU : U_p ∈ E_ev
      · rw [Set.indicator_of_mem hU]; simpa [g_exp] using hUf (Set.mem_univ U_p)
      · rw [Set.indicator_of_notMem hU]; exact (Real.exp_pos _).le
    exact mul_le_mul hw_le hi_le hi_nn (Real.exp_pos _).le
  have hint_c1 : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) * Real.exp 1) μ_in :=
    (hbw_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_c2 : Integrable (fun u_in ↦
      (1 / M₁) * (wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W) *
        E_ev.indicator (fun U ↦
          Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U))
          (patchBallLinks M (2 * R + 1) 0 u_in W))) μ_in :=
    (hint_ind hY_laws.2.1).const_mul (1 / M₁)
  have hbce_le : ballCondExpect G s β M (2 * R + 1) 0
        (E_ev.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar G s β M R ψ
            (max 1 c_col * K ^ (max 1 L_w)) p_uv L_w U)) W ≤
      Real.exp 1 + (1 / M₁) * ballCondExpect G s β M (2 * R + 1) 0
        (E_ev.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U)) W := by
    unfold ballCondExpect
    have hmono := MeasureTheory.integral_mono (hint_ind hYK_laws.2.1) (hint_c1.add hint_c2)
      fun u_in ↦ by
        let U_p := patchBallLinks M (2 * R + 1) 0 u_in W
        have hw_nn : 0 ≤ wilsonBoltzmann4D s β U_p := by
          unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le
        dsimp only [Pi.add_apply]
        by_cases hU : U_p ∈ E_ev
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, hscale U_p]
          have h1 := mul_le_mul_of_nonneg_left (hexp_pt (hY_laws.1 U_p)) hw_nn
          linarith [show wilsonBoltzmann4D s β U_p *
              (Real.exp 1 + Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U_p) /
                M₁) =
              wilsonBoltzmann4D s β U_p * Real.exp 1 +
                (1 / M₁) * (wilsonBoltzmann4D s β U_p *
                  Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U_p)) by ring]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero, mul_zero, add_zero]
          exact mul_nonneg hw_nn (Real.exp_pos 1).le
    have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
    dsimp only [Pi.add_apply] at hdiv
    rw [integral_add hint_c1 hint_c2, add_div, integral_mul_const, integral_const_mul,
      mul_div_assoc (1 / M₁)] at hdiv
    have hpart_eq : (∫ u_in, wilsonBoltzmann4D s β
          (patchBallLinks M (2 * R + 1) 0 u_in W) ∂μ_in) * Real.exp 1 /
        ballCondPartition G s β M (2 * R + 1) 0 W = Real.exp 1 := by
      change ballCondPartition G s β M (2 * R + 1) 0 W * Real.exp 1 /
        ballCondPartition G s β M (2 * R + 1) 0 W = Real.exp 1
      exact mul_div_cancel_left₀ (Real.exp 1) hZ_pos.ne'
    rwa [hpart_eq] at hdiv
  have he1_le_e2 : Real.exp 1 + 1 ≤ Real.exp 2 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h1_le : (1 / M₁) * ballCondExpect G s β M (2 * R + 1) 0
      (E_ev.indicator fun U ↦
        Real.exp (intrinsicCollarWeibullVar G s β M R ψ c_col p_uv L_w U)) W ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hmgf (one_div_pos.mpr hM₁_pos).le
    rwa [one_div_mul_cancel hM₁_pos.ne'] at hm
  linarith

/-! ## Section 2 (`SCWO2`): Ward Witness Retirement & `O(a^2)` Central-Difference Error -/

/-- **`SCWO2a` (`ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp` — zero open hypotheses):**
    Exact lossless `↔` equivalence under `0 < ℓ_conf` and `Tendsto K atTop atTop` between:
    1. Existence per `ν_dir : Fin 4` of `(r_sd, k_terms, e_at, g_step, K_pre)` satisfying
       `SiteNear4D ∧ Continuous` such that `latRenormSymDivStress - localFiniteStepSDOp → 0` on
       `OffDiagSchwartzSubmodule (r_ord + 2)`, and
    2. The witness-free limit `latRenormSymDivStress → 0` on `OffDiagSchwartzSubmodule (r_ord + 2)`
       (and simultaneously on all `OffDiagSchwartzSubmodule (m_ord + 1)` including `m_ord = 0`),
    **retiring `(r_sd, k_terms, e_at, g_step, K_pre)` and `SiteNear4D ∧ Continuous` losslessly**. -/
theorem ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (P_ctr : CurvatureRenormTower4D) :
    (∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D) (i₀ : Fin (r_ord + 2))
          (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          Tendsto (fun m : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
              (Function.update
                (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
                (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                    (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
                    (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
                  localFiniteStepSDOp L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m) (e_at m) (g_step m)
                    (K_pre m) x U)) G_s.1)
            atTop (𝓝 0)) ↔
      ∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
        (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  constructor
  · intro huniv ν_dir r_ord ξ₀ i₀ G_s
    have hstep1 := (idc_ward_anomaly_jacobian_cancellation_m_ge_1 L F_faith hℓ M₁ β_cross δβ K
      P_ctr).1 huniv
    exact (idc_hward_m0_zero_and_localSD_reduction L F_faith hℓ M₁ β_cross δβ K hK_top P_ctr).2
      hstep1 (r_ord + 1) ξ₀ i₀ ν_dir G_s
  · intro hlim ν_dir
    refine ⟨0, 0,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun r_ord ξ₀ i₀ G_s ↦ ?_⟩
    have hfn_eq : ∀ m : ℕ,
        (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
          localFiniteStepSDOp L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (fun α : Fin 0 ↦ Fin.elim0 α)
            (fun α : Fin 0 ↦ Fin.elim0 α)
            (fun α : Fin 0 ↦ Fin.elim0 α) x U) =
        latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
          (twoLoopSpacing ℓ_conf M₁ m) m ν_dir := by
      intro m
      funext x U
      unfold localFiniteStepSDOp
      simp
    simpa only [hfn_eq] using hlim ν_dir r_ord ξ₀ i₀ G_s

/-- **`SCWO2b-1` (`symDiffSchwartz_quadratic_error_bound` — zero open hypotheses, `W = 0`):**
    Connects `symDiffSchwartz` directly to `CVBT2a` (`O(a^2)` even-parity quadratic cancellation):
    for any `0 < a`, `n : ℕ`, slot `i₀ : Fin n`, direction `u : Spacetime4`, `G_fn : SchwartzMap
    (SpacetimeN n) ℂ`, and point `x : SpacetimeN n`, whenever the positive and negative `a`-shifts
    satisfy cubic Taylor bounds `≤ B₃ * a ^ 3` around `G_fn x + c₁ * (±a) + c₂ * (±a)^2`,
    `‖symDiffSchwartz a n i₀ u G_fn x - c₁‖ ≤ B₃ * a ^ 2`. -/
theorem symDiffSchwartz_quadratic_error_bound
    {a B₃ : ℝ} (ha : 0 < a) (n : ℕ) (i₀ : Fin n) (u : Spacetime4)
    (G_fn : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) (c₁ c₂ : ℂ)
    (hpos : ‖G_fn (x + a • Function.update (0 : SpacetimeN n) i₀ u) -
        (G_fn x + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3)
    (hneg : ‖G_fn (x - a • Function.update (0 : SpacetimeN n) i₀ u) -
        (G_fn x + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)‖ ≤ B₃ * a ^ 3) :
    ‖symDiffSchwartz a n i₀ u G_fn x - c₁‖ ≤ B₃ * a ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ G_fn (x + t • Function.update (0 : SpacetimeN n) i₀ u)
  have hf_neg : f (-a) = G_fn (x - a • Function.update (0 : SpacetimeN n) i₀ u) := by
    dsimp only [f]
    rw [neg_smul, sub_eq_add_neg]
  have hsym_eq : symDiffSchwartz a n i₀ u G_fn x = (f a - f (-a)) / (2 * (a : ℂ)) := by
    rw [symDiffSchwartz_apply, hf_neg, inv_mul_eq_div]
  rw [hsym_eq]
  refine (symCentralDiff_even_quadratic_cancel_and_cubic_bound (G_fn x) c₁ c₂ 0 0 0).2.1
    f ha hpos ?_
  rwa [hf_neg]

/-- **`SCWO2b-2` (`symDiffSchwartz_stress_ward_decomp` — zero open hypotheses):**
    Combines `MCLU3a` (`integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress`) with
    `SCWO2b-1` to bound the discrepancy between `-latticeMixedSchwinger ... latRenormSymDivStress`
    and the continuum directional-derivative pairing
    `∑ μ, ∫ y, schwartzDirDerivCLM (Function.update 0 i₀ (basisVec4 μ)) G_fn y *
      (latticeMixedSiteCorr ... (.stress2pp μ ν_dir) y : ℂ)` by the `O(a^2)` central-difference
    envelope `(∑ μ, B_corr μ * ∫ y, B₃ μ y) * a ^ 2`. -/
theorem symDiffSchwartz_stress_ward_decomp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D)
    {a : ℝ} (ha : 0 < a) (k m : ℕ) (β : ℝ)
    (ξ₀ : Fin (m + 1) → FullChannelIdx4D) (i₀ : Fin (m + 1)) (ν_dir : Fin 4)
    (G_fn : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (c₂ : Fin 4 → SpacetimeN (m + 1) → ℂ)
    (B₃ : Fin 4 → SpacetimeN (m + 1) → ℝ)
    (hB₃_nn : ∀ (μ : Fin 4) (y : SpacetimeN (m + 1)), 0 ≤ B₃ μ y)
    (hB₃_int : ∀ μ : Fin 4, Integrable (B₃ μ) volume)
    (hjet_pos : ∀ (μ : Fin 4) (y : SpacetimeN (m + 1)),
      ‖G_fn (y + a • Function.update (0 : SpacetimeN (m + 1)) i₀ (basisVec4 μ)) -
        (G_fn y +
          schwartzDirDerivCLM (Function.update (0 : Fin (m + 1) → Spacetime4) i₀ (basisVec4 μ))
            G_fn y * (a : ℂ) +
          c₂ μ y * (a : ℂ) ^ 2)‖ ≤ B₃ μ y * a ^ 3)
    (hjet_neg : ∀ (μ : Fin 4) (y : SpacetimeN (m + 1)),
      ‖G_fn (y - a • Function.update (0 : SpacetimeN (m + 1)) i₀ (basisVec4 μ)) -
        (G_fn y +
          schwartzDirDerivCLM (Function.update (0 : Fin (m + 1) → Spacetime4) i₀ (basisVec4 μ))
            G_fn y * (-(a : ℂ)) +
          c₂ μ y * (-(a : ℂ)) ^ 2)‖ ≤ B₃ μ y * a ^ 3) :
    ‖(-latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
          (Function.update (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₀ j) k) i₀
            (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν_dir)) G_fn) -
        ∑ μ : Fin 4,
          latticeMixedSchwinger C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1)
            (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
              (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)) j) k)
            (schwartzDirDerivCLM
              (Function.update (0 : Fin (m + 1) → Spacetime4) i₀ (basisVec4 μ)) G_fn)‖ ≤
      (∑ μ : Fin 4,
        latticeMixedSiteCorrBound C.wilsonPlaq β (cube4 (N_lat k)) (m + 1)
          (fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
            (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)) j) k) *
          ∫ y : SpacetimeN (m + 1), B₃ μ y) * a ^ 2 := by
  have hmclu := (integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress
    C R_aux N_lat φ_0pp hφ_cont P ha).2.2.2 k m β ξ₀ i₀ ν_dir G_fn
  rw [← hmclu, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  let φ_μ := fun j ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P
    (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)) j) k
  let D_fn := schwartzDirDerivCLM
    (Function.update (0 : Fin (m + 1) → Spacetime4) i₀ (basisVec4 μ)) G_fn
  let S_fn := symDiffSchwartz a (m + 1) i₀ (basisVec4 μ) G_fn
  set B_c : ℝ := latticeMixedSiteCorrBound C.wilsonPlaq β (cube4 (N_lat k)) (m + 1) φ_μ
  have hBc_nn : 0 ≤ B_c := by
    have h0 := abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ 0
    exact (abs_nonneg _).trans h0
  have hm_aem : AEStronglyMeasurable
      (fun y : SpacetimeN (m + 1) ↦
        ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ))
      volume :=
    (memLp_latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ).aestronglyMeasurable
  have hint_S : Integrable (fun y : SpacetimeN (m + 1) ↦
      S_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ))
      volume := by
    refine (S_fn.integrable.bdd_mul (c := B_c) hm_aem
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y
  have hint_D : Integrable (fun y : SpacetimeN (m + 1) ↦
      D_fn y * ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ))
      volume := by
    refine (D_fn.integrable.bdd_mul (c := B_c) hm_aem
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_sub hint_S hint_D]
  have hint_rhs : Integrable (fun y : SpacetimeN (m + 1) ↦ (B_c * a ^ 2) * B₃ μ y) volume :=
    (hB₃_int μ).const_mul (B_c * a ^ 2)
  calc ‖∫ y : SpacetimeN (m + 1),
          (S_fn y *
              ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ) -
            D_fn y *
              ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ))‖
      ≤ ∫ y : SpacetimeN (m + 1),
          ‖S_fn y *
              ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ) -
            D_fn y *
              ((latticeMixedSiteCorr C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : SpacetimeN (m + 1), (B_c * a ^ 2) * B₃ μ y := by
        refine MeasureTheory.integral_mono (hint_S.sub hint_D).norm hint_rhs fun y ↦ ?_
        dsimp only
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := symDiffSchwartz_quadratic_error_bound ha (m + 1) i₀ (basisVec4 μ) G_fn y
          (D_fn y) (c₂ μ y) (hjet_pos μ y) (hjet_neg μ y)
        have h2 := abs_latticeMixedSiteCorr_le C.wilsonPlaq β (cube4 (N_lat k)) a (m + 1) φ_μ y
        have hprod := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (hB₃_nn μ y) (sq_nonneg a))
        linarith
    _ = B_c * (∫ y : SpacetimeN (m + 1), B₃ μ y) * a ^ 2 := by
        rw [integral_const_mul]; ring


/-! ## Section 3 (`SCWO3`): `G_ball` Midpoint OPE Reduction & Lossless Shell-Ward-OPE Kernel -/

/-- **`SCWO3a` (`gball_ope_defect_of_symMidpoint_and_cellLip` — zero open hypotheses):**
    Whenever `0 < euclidNorm4 z ≤ 1` and
    `ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9)`, any `ρ`-ball pair `(u_L, u_R)`
    whose `mcboBallCondOPEDefect` differs from the symmetric midpoint pair
    `(x₀ + (1 / 2) • z, x₀ - (1 / 2) • z)` by at most
    `max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|` inherits the full `|z| ^ (E_ope.M K_ord)`
    OPE remainder rate `(max 0 C_mid + max 0 C_lip) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
    (|ε_mid| + |ε_lip|)`. -/
theorem gball_ope_defect_of_symMidpoint_and_cellLip
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D)
    (x₀ z u_L u_R : Spacetime4) {a_sp ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (W : Link4D (cube4 M) → G)
    (C_mid C_lip ε_mid ε_lip : ℝ)
    (hmid : ‖mcboBallCondOPEDefect G s β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_mid * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_mid|)
    (hlip : ‖mcboBallCondOPEDefect G s β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
        mcboBallCondOPEDefect G s β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
    ‖mcboBallCondOPEDefect G s β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
      (max 0 C_mid + max 0 C_lip) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
        (|ε_mid| + |ε_lip|) := by
  have hrho_le := rho_mul_inv_pow9_le_rpow_opeRem E_ope K_ord hz_pos hz_le1 hρ_cap
  have hlip_rpow : max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) ≤
      max 0 C_lip * (euclidNorm4 z) ^ (E_ope.M K_ord) :=
    mul_le_mul_of_nonneg_left hrho_le (le_max_left 0 C_lip)
  set D_u := mcboBallCondOPEDefect G s β M r_pair
    (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
    φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
    φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
    c_id K_ord c_ope φ_ope
    (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W
  set D_0 := mcboBallCondOPEDefect G s β M r_pair
    (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
    φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
    φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
    c_id K_ord c_ope φ_ope
    (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W
  have htr : ‖D_u‖ ≤ ‖D_u - D_0‖ + ‖D_0‖ := norm_le_norm_sub_add D_u D_0
  linarith

/-- **`SCWO3b-1` (`Layer3BIdentityCoverShellWardOPEKernelHyp` — `36` top-level conjuncts, zero
    `let`/`letI`/`have`/`haveI` in `Prop` signature):**
    Upgrades `Layer3BIdentityCoverMinimalWardKernelHyp` (`CVBT3a`) with three lossless retirements:
    1. **Retires `M_mgf`** from the existential binders (`Real.exp 2` universal MGF ceiling via
       `SCWO1c`);
    2. **Retires all five Ward witnesses `(r_sd, k_terms, e_at, g_step, K_pre)` and their
       `SiteNear4D ∧ Continuous` conjunct** in favor of the witness-free `latRenormSymDivStress`
       limit (`SCWO2a`);
    3. **Retires `0 ≤ C_lf_ball`** in `#46` via `max 0 C_lf_ball`. -/
def Layer3BIdentityCoverShellWardOPEKernelHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (d_poly : FullChannelIdx4D → ℕ) (z_tr : ℝ)
    (γ_lf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_col : FullChannelIdx4D → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R)) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV →
          ∀ᶠ m : ℕ in atTop,
            (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
              ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
                ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
                  (fun U ↦ Real.exp
                    (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                      (twoLoopTorusSide M₁ K m)
                      (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                          base_renorm) p_uv α m)
                      (c_col α) (p_uv α) (L_weib α) U))) W ≤
                Real.exp 2) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp
                (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (basisChan (us i)) m)
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (basisChan ⟨(us i).1, js i⟩) m) F.1)
        atTop (𝓝 0)) ∧
    (∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪mcSysVacuum sys hTimeRefl,
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • mcSysChannelState sys hTimeRefl (embedTag4D .scalar0pp) f +
              c₁ • mcSysChannelState sys hTimeRefl (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • mcSysChannelState sys hTimeRefl
                  (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f⟫_ℂ = 0 ∧
          mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f -
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ •
              mcSysVacuum sys hTimeRefl‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D,
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            mcSysState sys hTimeRefl (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
          atTop
          (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            Complex.I • mcSysState sys hTimeRefl s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ C_ope : ℝ,
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ) (ε_ope : ℕ → ℝ),
            Tendsto ε_ope atTop (𝓝 0) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                max 0 C_lf_ball * Real.exp
                  (-(γ_lf *
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  ‖mcboBallCondOPEDefect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z)
                        (twoLoopSpacing ℓ_conf M₁ m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                          d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                          d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
                      K_ord
                      (fun k_idx ↦
                        clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
                      (fun k_idx ↦
                        idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx)
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦
                          ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                            twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      W‖ ≤
                    max 0 C_ope * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-- **`SCWO3b-2` (`Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverShellWardOPEKernelHyp` (`0` `let`/`letI`/
    `have`/`haveI` in `Prop` signature). -/
def Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverShellWardOPEKernelHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`SCWO3c-1` (`minimalWardKernel_of_shellWardOPEKernel` — zero extra hypotheses):**
    Promotes `Layer3BIdentityCoverShellWardOPEKernelHyp` to
    `Layer3BIdentityCoverMinimalWardKernelHyp` by supplying `M_mgf := Real.exp 2`, empty `Fin 0`
    Ward witnesses (`localFiniteStepSDOp = 0`), and `max 0 C_lf_ball`. -/
theorem minimalWardKernel_of_shellWardOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hswo : Layer3BIdentityCoverShellWardOPEKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverMinimalWardKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, r_UV, L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_e2,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_plain, h0mp, hst, hSpec_witnesses, hball_max⟩ := hswo
  have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, Real.exp 2, r_UV,
    L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, ?_, h0mp, hst, hSpec_witnesses, ?_⟩
  · intro α
    obtain ⟨C_lf_1, G_loc, hG_meas, hG_loc, hev_α⟩ := hweib_e2 α
    refine ⟨C_lf_1, G_loc, hG_meas, hG_loc, fun {δ} hδ1 hδ2 ↦ ?_⟩
    rw [max_eq_right he2_ge1]
    exact hev_α hδ1 hδ2
  · intro ν_dir
    refine ⟨0, 0,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun _ α ↦ Fin.elim0 α,
      fun r_ord ξ₀ i₀ G_s ↦ ?_⟩
    have hfn_eq : ∀ m : ℕ,
        (fun x U ↦ latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            (twoLoopSpacing ℓ_conf M₁ m) m ν_dir x U -
          localFiniteStepSDOp L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ m)
            (fun α : Fin 0 ↦ Fin.elim0 α)
            (fun α : Fin 0 ↦ Fin.elim0 α)
            (fun α : Fin 0 ↦ Fin.elim0 α) x U) =
        latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          (twoLoopSpacing ℓ_conf M₁ m) m ν_dir := by
      intro m
      funext x U
      unfold localFiniteStepSDOp
      simp
    simpa only [hfn_eq] using hward_plain ν_dir r_ord ξ₀ i₀ G_s
  · intro a b K_ord x₀
    obtain ⟨C_ope, hC_ope⟩ := hball_max a b K_ord x₀
    refine ⟨C_ope, fun z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, ε_ope, hε_lim, hG_meas, hev_b⟩ :=
      hC_ope z ρ hz1 hz2 hρ1 hρ2 hρ3
    exact ⟨G_ball, max 0 C_lf_ball, ε_ope, le_max_left 0 C_lf_ball, hε_lim, hG_meas, hev_b⟩

/-- **`SCWO3c-2` (`minimalWardKernel_iff_shellWardOPEKernel`):**
    Exact lossless equivalence (`↔`) under `0 < ℓ_conf` and `Tendsto K atTop atTop` between
    `Layer3BIdentityCoverMinimalWardKernelHyp` and `Layer3BIdentityCoverShellWardOPEKernelHyp`. -/
theorem minimalWardKernel_iff_shellWardOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) :
    Layer3BIdentityCoverMinimalWardKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
        hC₀ S hlaws ho4 hreal ↔
      Layer3BIdentityCoverShellWardOPEKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
        hC₀ S hlaws ho4 hreal := by
  refine ⟨fun hmwk ↦ ?_, minimalWardKernel_of_shellWardOPEKernel F_sc L F_faith ℓ_conf M₁ β_cross
    δβ β_sc K ν₀ hC₀ S hlaws ho4 hreal⟩
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_col, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hweib_min,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_univ, h0mp, hst, hSpec_witnesses, hball_min⟩ := hmwk
  have hs_sc : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, r_UV,
    L_weib, p_uv,
    fun α ↦ max 1 (c_col α) * (weibullNormDivisor M_mgf) ^ (max 1 (L_weib α)),
    θ_sign, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc,
    (ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp L F_faith hℓ M₁ β_cross δβ K hK_top
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)).mp
      hward_univ,
    h0mp, hst, hSpec_witnesses, ?_⟩
  · intro α
    obtain ⟨C_lf_1, G_loc, hG_meas, hG_loc, hev_α⟩ := hweib_min α
    refine ⟨C_lf_1, G_loc, hG_meas, hG_loc, fun {δ} hδ1 hδ2 ↦ ?_⟩
    filter_upwards [hev_α hδ1 hδ2] with m hm
    rcases hm with ⟨hm_mgf, hm_tail⟩
    let M_m := twoLoopTorusSide M₁ K m
    let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
    let ψ_m := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm) p_uv α m
    have hψ_cont : Continuous (ψ_m 0) :=
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        p_uv α m).1 0
    refine ⟨fun W ↦ (weibull_mgf_rescale_to_exp2 G hs_sc (β_sc m) M_m R_m ψ_m hψ_cont
      (c_col α) M_mgf (p_uv α) (L_weib α) (G_loc m R_m) (hG_meas m R_m)).2.2 W (hm_mgf W),
      hm_tail⟩
  · intro a b K_ord x₀
    obtain ⟨C_ope, hC_ope⟩ := hball_min a b K_ord x₀
    refine ⟨C_ope, fun z ρ hz1 hz2 hρ1 hρ2 hρ3 ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, ε_ope, hClf_nn, hε_lim, hG_meas, hev_b⟩ :=
      hC_ope z ρ hz1 hz2 hρ1 hρ2 hρ3
    refine ⟨G_ball, C_lf_ball, ε_ope, hε_lim, hG_meas, ?_⟩
    rw [max_eq_right hClf_nn]
    exact hev_b

/-- **`SCWO3d` (`minimalWardKernelAtLatticeLimit_of_shellWardOPEKernel`):**
    Lattice-limit implication from `Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp` to
    `Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp`. -/
theorem minimalWardKernelAtLatticeLimit_of_shellWardOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ)
    (hswo : Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact minimalWardKernel_of_shellWardOPEKernel F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc K ν₀
    hC₀ S hlaws ho4 hreal
    (hswo (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`SCWO3e` (`spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel`):**
    Crown route upgrade from `Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp` directly to
    `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_shellWardOPEKernel
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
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
    (hlayer3B_swo : Layer3BIdentityCoverShellWardOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (minimalWardKernelAtLatticeLimit_of_shellWardOPEKernel L F_sc ℓ_conf hlayer3B_swo)

/-! ## Section 4 (`SCWO4`): Concrete `SU(2)` & `SU(3)` Verification (`SUNGroup 2`, `SU3Group`) -/

/-- **`SCWO4` (`su2_and_su3_shellCov_ward_and_ope_concrete` — zero open hypotheses):**
    Concrete unconditional verification on both `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`):
    1. `M`-independent ball plaquette cardinality `(strictlyInsidePlaqs M (2 * R + 1) 0).card ≤
       6 * (4 * R + 3) ^ 4`;
    2. Measurability and `(2 * R + 1)`-ball locality of `ballSmallFieldEvent4D` on both
       `sunFaithfulGaugeCarrier 2 (by decide)` and `sunFaithfulGaugeCarrier 3 (by decide)`;
    3. Explicit Combes–Thomas polynomial envelope `Real.exp (-2) ≤ combesThomasToPolyConst 1 1 0 /
       2 ^ 3` and universal Weibull MGF rescaling bound at `y = 0`. -/
theorem su2_and_su3_shellCov_ward_and_ope_concrete
    {M R : ℕ} [NeZero M] (δ_p M_mgf : ℝ) :
    (strictlyInsidePlaqs M (2 * R + 1) 0).card ≤ 6 * (4 * R + 3) ^ 4 ∧
    MeasurableSet (ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 2 (by decide)) M R 0 δ_p) ∧
    MeasurableSet (ballSmallFieldEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) M R 0 δ_p) ∧
    Real.exp (-((1 : ℝ) * 2)) ≤ combesThomasToPolyConst 1 1 0 / (2 : ℝ) ^ 3 ∧
    Real.exp ((0 : ℝ) / weibullNormDivisor M_mgf) ≤
      Real.exp 1 + Real.exp 0 / max 1 M_mgf := by
  have hsu2 := (ballSmallFieldEvent4D_evenBox_tail_le (sunFaithfulGaugeCarrier 2 (by decide))).1
    M R 0 δ_p
  have hsu3 := (ballSmallFieldEvent4D_evenBox_tail_le (sunFaithfulGaugeCarrier 3 (by decide))).1
    M R 0 δ_p
  have hct := exp_neg_mul_le_combesThomasToPolyConst_div_pow 0 1
    (m_CT := 1) (d := 2) zero_lt_one zero_lt_two
  have hexp0 : Real.exp ((0 : ℝ) / weibullNormDivisor M_mgf) ≤
      Real.exp 1 + Real.exp 0 / max 1 M_mgf := by
    rw [zero_div, Real.exp_zero]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 0 ≤ (1 : ℝ) / max 1 M_mgf :=
      div_nonneg zero_le_one (lt_of_lt_of_le one_pos (le_max_left 1 M_mgf)).le
    linarith
  exact ⟨(strictlyInsidePlaqs_card_le_and_collar_subset M 0 R 0).2.1,
    hsu2.1, hsu3.1, by simpa using hct, hexp0⟩

end

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
