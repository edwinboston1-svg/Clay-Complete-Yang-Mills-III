import Aperanton.CorrelatorTargetFreeScheduleGeneralTowerWeld4D
import Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# The library's discharge of the raw Layer-3B data from its primitive cover bundle, on any
  schedule and for the target on the correlators
  (`Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D`)

Staked before any library text of this file in section 13.20 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`PCW1` to `PCW4`. 2026-12-03.

## What this file proves

Four library proofs are re-cut by a script, with stated anchors and counts. In each the three
schedule hypotheses `hβc`, `hδ_lo`, `hδ_zero` of the two-loop schedule
`twoLoopBetaSchedule G L β_cross δβ` are replaced by the two facts the proofs use of them, the
positivity `hβ_pos` and the divergence `hβ_top` of the couplings; `β_cross` and `δβ` are free, so
the schedule is ANY positive divergent sequence of couplings.

- `PCW1` (`exists_cantor_mixed_limit_along_schedule_subseq`), from
  `exists_cantor_mixed_limit_along_twoLoop_subseq`: the simultaneous diagonal subsequence of the
  mixed lattice Schwinger functions. The two conjuncts on the two-loop law of the schedule are
  not concluded.
- `PCW2` (`layer3B_multichannel_subseq_along_schedule`), from
  `layer3B_multichannel_subseq_and_parametric_jw2`: the refinement with the shell bounds. The
  lattice-typed clause JW-2 is not concluded, and the ten hypotheses that only it used are not
  taken.
- `PCW3` (`subExpMGF_cover_to_quotient_along_schedule`), from
  `subExpMGF_cover_to_quotient_schwinger_and_shell_growth`: the mixed limits of the quotient
  from the joint moment bounds of the cover fields and the two bridges, with their shell
  growth, time reflection, and the Osterwalder–Schrader hypotheses with the gap.
- `PCW4` (`clayCompleteCorrelator_of_subExpMGF_cover_uv_ward_and_ope`), from
  `layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope` (`MGFW2c`): the hypotheses of
  `MGFW2c` on any schedule, with the two-loop matching of the site two-point functions along the
  subsequence in the place of the two-loop law of the schedule, give
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`. Its last step is the general-tower weld
  `GTW1`.

## The hypotheses its rows take

`PCW4` takes, by the names of `MGFW2c`: the lattice limit of the quotient with its laws, its
Euclidean fields, its gap, its non-zero fourth cumulant and its leading matching; the two-loop
matching (`hLat_af2_ν₀`); the tower clauses; the cover fields with their continuity, shift
covariance, locality and bounds; the joint moment bounds `hweib_joint`; the bridges
`hbridge1_loc`, `hbridge2`; the reflection clauses `hdiff_refl`, `hrefl_sc_asymp`; the
clustering clauses `hS_seq_diff`, `hgapE_full`; the sector data; the rotation clause
`hrot_sc_mc`; the Ward clause `hward_G`; the excitation clauses; the spectral witnesses
`hSpec_witnesses`; the site-level operator-product clause `hsite_ope_sc`.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D

/-! ## Section 1 (`PCW1`). The diagonal subsequence on any schedule -/

noncomputable section Diagonal

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.ContinuumRungBridge4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4 (reflAxis reflAxis_perm)
open Aperanton.ClaySpecFieldAlgebra4D (timeVec)
open Aperanton.ClaySpecLatticeVariance4D (aff cont_aff cov_aff readsCell_aff fieldMean)
open Aperanton.OffDiagL1 (mem_shellS)
open Aperanton.L1Translates (trS)
open Aperanton.OSRealTime (osVacuumC osSemigroupC OSHilbertC)
open Aperanton.MellinGap (eucl)
open Aperanton.OffDiagGapMesh (osHasMassGap_of_mesh)
open Aperanton.MultiChannelContinuumDischarges4D

/-- **`PCW1`.** The library's simultaneous diagonal subsequence for the mixed lattice Schwinger
    functions, with the positivity and the divergence of the couplings as its hypotheses on the
    schedule. -/
theorem exists_cantor_mixed_limit_along_schedule_subseq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₀ K (ν k) : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun i ↦ latticeChannelObs4D L.carrier R_aux
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)
        (ν' k)
      let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D renorm μ
      StrictMono ν' ∧
      (∀ k : ℕ, 0 < N'_lat k) ∧
      (∀ k : ℕ, Even (N'_lat k)) ∧
      (∀ k : ℕ, 0 < a'_lat k) ∧
      Tendsto a'_lat atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
      (∀ k : ℕ, 0 < β'_lat k) ∧
      Tendsto β'_lat atTop atTop ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
        (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_lat k x U) ∧
      (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
        φ'_lat k (x + v) (shiftConfig v U) = φ'_lat k x U) ∧
      Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
        (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
        φ'_lat k x U = φ'_lat k x V) ∧
      (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_lat k x)) ∧
      (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_lat k) n F_s.1)
          atTop (𝓝 (S n F_s))) ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier R_aux N'_lat φ'_lat renorm' (αs i) k) F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F_s) = S_mix n αs F_s) ∧
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F_s = F_s.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F_s.1 x‖) := by
  intro Λ_YM
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR_full := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  let N_sub : ℕ → ℕ := fun k ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub : ℕ → ℝ := fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub : ℕ → ℝ := fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
      (β_sub k) (cube4 (N_sub k))
  let bpos := cubeBump4D (1 / 4) (by norm_num) ![1, 0, 0, 0]
  have hbpos_bdd : ∀ v : Spacetime4, bpos v ≠ 0 → euclidNormSq4 v ≤ 3 ^ 2 := fun v hv ↦ by
    have hc : ∀ μ : Fin 4, |v μ - (![1, 0, 0, 0] : Spacetime4) μ| < 1 / 4 := fun μ ↦
      cubeBump4DRaw_coord_lt_of_ne_zero (r := 1 / 4) (c := ![1, 0, 0, 0]) (by norm_num) hv μ
    rw [euclidNormSq4_eq]
    have h0 := abs_le.mp (hc 0).le
    have h1 := abs_le.mp (hc 1).le
    have h2 := abs_le.mp (hc 2).le
    have h3 := abs_le.mp (hc 3).le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    nlinarith
  have hbpos_pos : ∀ v : Spacetime4, bpos v ≠ 0 → (1 / 2 : ℝ) ≤ v 0 := fun v hv ↦ by
    have hc := (cubeBump4DRaw_coord_lt_of_ne_zero (r := 1 / 4) (c := ![1, 0, 0, 0])
      (by norm_num) hv 0).le
    have h0 := abs_le.mp hc
    simp only [Matrix.cons_val_zero] at h0
    linarith
  have hres_laws : ∀ m : ℕ,
      (∀ (x : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (g : Site4D (cube4 (twoLoopTorusSide M₀ K m)) → G)
          (U : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x
            (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U) ∧
      (∀ (x v : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))
            (x + v) (shiftConfig v U) =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U) ∧
      (∀ (x : Site4D (cube4 (twoLoopTorusSide M₀ K m)))
          (U V : Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G),
        (∀ e : Link4D (cube4 (twoLoopTorusSide M₀ K m)),
          SiteNear4D (cube4 (twoLoopTorusSide M₀ K m)) 1 x e.1 → U e = V e) →
        rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x U =
          rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x V) ∧
      (∀ x : Site4D (cube4 (twoLoopTorusSide M₀ K m)),
        Continuous (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)) x)) := by
    intro m
    have hc := carrier_cube_rescaled_laws_and_variance L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
      (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₀ m)
      (twoLoopTorusSide M₀ K m) 3 (by norm_num) (1 / 2) (by norm_num) bpos hbpos_bdd hbpos_pos
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  have hobs_sub := fun α k ↦ latticeChannelObs4D_laws L.carrier R_aux N_sub φ_sub (fun _ ↦ 1)
    (fun j ↦ (hres_laws (ν j)).1) (fun j ↦ (hres_laws (ν j)).2.1)
    (fun j ↦ (hres_laws (ν j)).2.2.1) (fun j ↦ (hres_laws (ν j)).2.2.2) renorm α k
  obtain ⟨μ, hμ, S_mix, hconv_mix, hsh_mix, _, hzero_mix, hshell_mix, _⟩ :=
    exists_subseq_mixed_offDiag_limit N_sub a_sub β_sub
      (fun k ↦ ha_props.1 (ν k)) (ha_props.2.2.2.comp hν.tendsto_atTop)
      (hIR_full.comp hν.tendsto_atTop) L.carrier.continuous_wilsonPlaq
      (latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm)
      (fun α k ↦ (hobs_sub α k).2.2.2) (fun α k ↦ (hobs_sub α k).2.1)
      M_shell (fun n αs {δ} hδ ↦ hM_shell n αs hδ)
  have hν' : StrictMono (fun k : ℕ ↦ ν (μ k)) := hν.comp hμ
  have hconv_G' : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_sub (μ k)) (cube4 (N_sub (μ k))) (a_sub (μ k))
          (φ_sub (μ k)) n F_s.1) atTop (𝓝 (S n F_s)) :=
    fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop
  have hS_scal : ∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n :=
    mixed_offDiag_scalar_consistency N_sub a_sub β_sub L.carrier.wilsonPlaq
      (latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm)
      (embedTag4D .scalar0pp) μ S_mix S
      (fun n F_s ↦ hconv_mix n (fun _ ↦ embedTag4D .scalar0pp) F_s) hconv_G'
  have ha'_zero : Tendsto (fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν (μ k))) atTop (𝓝 0) :=
    ha_props.2.2.2.comp hν'.tendsto_atTop
  have hr1_zero : Tendsto
      (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν (μ k))) atTop (𝓝 0) := by
    simpa using ha'_zero
  refine ⟨hΛ_pos, μ, hμ, hν',
    fun k ↦ twoLoopTorusSide_pos hM₀ K (ν (μ k)),
    fun k ↦ twoLoopTorusSide_even M₀ K (ν (μ k)),
    fun k ↦ ha_props.1 (ν (μ k)),
    ha'_zero,
    hIR_full.comp hν'.tendsto_atTop,
    fun k ↦ hβ_pos (ν (μ k)),
    hβ_top.comp hν'.tendsto_atTop,
    fun k ↦ (hres_laws (ν (μ k))).1,
    fun k ↦ (hres_laws (ν (μ k))).2.1,
    hr1_zero,
    fun k ↦ (hres_laws (ν (μ k))).2.2.1,
    fun k ↦ (hres_laws (ν (μ k))).2.2.2,
    hconv_G',
    S_mix,
    ?_,
    hS_scal,
    hsh_mix,
    hzero_mix,
    hshell_mix⟩
  intro n αs F_s
  refine (hconv_mix n αs F_s).congr fun k ↦ ?_
  have hfun : (fun i ↦ latticeChannelObs4D L.carrier R_aux N_sub φ_sub renorm (αs i) (μ k)) =
      fun i ↦ latticeChannelObs4D L.carrier R_aux (fun j ↦ N_sub (μ j)) (fun j ↦ φ_sub (μ j))
        (subseqRenormTower4D renorm μ) (αs i) k :=
    funext fun i ↦ (latticeChannelObs4D_subseq L.carrier R_aux N_sub φ_sub renorm μ (αs i) k).symm
  exact congrArg (fun φs ↦ latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub (μ k))
    (cube4 (N_sub (μ k))) (a_sub (μ k)) n φs F_s.1) hfun

end Diagonal

/-! ## Section 2 (`PCW2`). The refinement with the shell bounds -/

noncomputable section Refinement

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D

/-- **`PCW2`.** The library's refinement of a scalar convergent subsequence to one on which every
    mixed lattice Schwinger function converges, with the shell bounds carried along; the
    lattice-typed clause JW-2 is not built. -/
theorem layer3B_multichannel_subseq_along_schedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n
            ((twoLoopTorusSide M₁ K (ν₀ k) : ℝ) * twoLoopSpacing ℓ_conf M₁ (ν₀ k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
            (twoLoopSpacing ℓ_conf M₁ (ν₀ k)) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₁ β_cross
    0 < Λ_YM ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν' := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν' k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν' k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν' k)
      let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D renorm μ
      StrictMono ν' ∧
      (∀ k : ℕ, 0 < N'_lat k) ∧
      (∀ k : ℕ, Even (N'_lat k)) ∧
      (∀ k : ℕ, 0 < a'_lat k) ∧
      Tendsto a'_lat atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
      (∀ k : ℕ, 0 < β'_lat k) ∧
      Tendsto β'_lat atTop atTop ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ᶠ k : ℕ in atTop,
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
                y| ≤ M_shell n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F_s) = S_mix n αs F_s) ∧
        (∀ (αs : Fin 0 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F_s = F_s.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F_s.1 x‖) := by
  obtain ⟨hΛ_pos, μ, hμ, hν', hN_pos, hN_even, ha_pos, ha_zero, hIR, hβ_pos_sub, hβ_top_sub,
    -, -, -, -, -, -,
    ⟨S_mix, hLat_mix, hS_scal, hS_shift, hS_zero, hS_shell⟩⟩ :=
    exists_cantor_mixed_limit_along_schedule_subseq L F_faith.rep hℓ hβ_pos hβ_top K hK_top
      hν₀ S hconv_G renorm M_shell hM_shell
  let ν' := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν' k)
  let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν' k)
  let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν' k)
  let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν' k)
  let φ'_lat : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D renorm μ
  have hobs_subseq : ∀ (α : FullChannelIdx4D) (k : ℕ),
      latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' α k =
        latticeChannelObs4D L.carrier F_faith.rep
          (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm α (μ k) := by
    intro α k
    rcases α with t | w | p | p
    · cases t <;> rfl
    · rfl
    · rfl
    · rfl
  have hM_shell_ν' : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_lat k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k)
            y| ≤ M_shell n αs δ := by
    intro n αs δ hδ
    filter_upwards [hμ.tendsto_atTop.eventually (hM_shell n αs hδ)] with k hk y hy_sh hy_bl
    have hfun : (fun i : Fin n ↦
        latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_lat renorm' (αs i) k) =
        fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
          (fun j ↦ twoLoopTorusSide M₁ K (ν₀ j))
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ j))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ j))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ j)))) renorm (αs i) (μ k) :=
      funext fun i ↦ hobs_subseq (αs i) k
    rw [hfun]
    exact hk y hy_sh hy_bl
  exact ⟨hΛ_pos, μ, hμ, hν', hN_pos, hN_even, ha_pos, ha_zero, hIR, hβ_pos_sub, hβ_top_sub,
    ⟨S_mix, hLat_mix, hM_shell_ν', hS_scal, hS_shift, hS_zero, hS_shell⟩⟩

end Refinement

/-! ## Section 3 (`PCW3`, `PCW4`). From the cover bundle to the target on the correlators -/

noncomputable section Cover

open Filter Topology MeasureTheory Finset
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
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleGeneralTowerWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D

private lemma latticeMixedSchwinger_perm_symm_mgfw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a : ℝ) (n : ℕ)
    (φ : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) (schwartzPermN n σ F) =
      latticeMixedSchwinger s β (cube4 M) a n φ F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have he_app : ∀ x : SpacetimeN n, e x = permEquivN n σ x := by
    intro x; funext k
    change (Equiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm) x k = x (σ k)
    simp [Equiv.piCongrLeft]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
    (hmp.integral_comp' (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β (cube4 M) a n φ y : ℝ) : ℂ)))
  have hF_eq : schwartzPermN n σ F x = F (e x) := by
    change F (permEquivN n σ x) = F (e x)
    rw [he_app x]
  have hcorr_eq : latticeMixedSiteCorr s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) x =
      latticeMixedSiteCorr s β (cube4 M) a n φ (e x) := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    congr 1; funext U
    have hcell : ∀ k : Fin n, cellIdx a n (e x) k = cellIdx a n x (σ k) := fun k ↦ by
      rw [he_app x]; rfl
    simp_rw [hcell]
    refine (Equiv.prod_comp σ (fun i : Fin n ↦
      φ (σ.symm i) (idxSite (cube4 M) (cellIdx a n x i)) U)).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  rw [hF_eq, hcorr_eq]

/-- **`PCW3`.** The library's cover-to-quotient theorem on any schedule. -/
theorem subExpMGF_cover_to_quotient_along_schedule
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (P_full : CurvatureRenormTower4D)
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {γ_lf M_mgf r_UV : ℝ} (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                      (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full : 0 < Δ_full) (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    let C_loc : FullChannelIdx4D → ℝ := fun α ↦
      c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * C_loc α) * (max 1 r_UV⁻¹) ^ (p_uv α)
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_G : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      max 0 ((∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) + 1) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν k)
      let β'_G := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν k)
      let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_G k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D P_full ν
      let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
          Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
        fun α k ↦
          have : NeZero (N'_lat k) := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          centredShiftScale F_sc.wilsonPlaq
            (c_amp α * (a'_lat k)⁻¹ ^ (p_uv α))
            (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
      StrictMono ν ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
                F_s.1 -
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (αs i) k) F_s.1)
            atTop (𝓝 0)) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              y| ≤ M_shell_G n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤
              (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
                (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) *
                ∫ x : SpacetimeN n, ‖F_s.1 x‖) ∧
        ∃ hmc_os : MCOffDiagOSHyp S_mix θ_sign,
          Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full := by
  intro C_loc A_chan C_chan M_shell_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α := fun α ↦ by
    have hA : 1 ≤ A_chan α :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (one_le_pow₀ (le_max_left 1 _))
    dsimp only [C_chan]; linarith
  refine ⟨hC_ge1, ?_⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have hN_pos_all : ∀ m : ℕ, 0 < N_lat m := fun m ↦ twoLoopTorusSide_pos hM₁ K m
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos_all m).ne'⟩
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR_all := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  let φ_0pp_all : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m))
  let φ_G_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp_all P_full α m
  let φ_sc_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a_lat m)⁻¹ ^ (p_uv α)) (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc r_max_sc hr_sc_zero L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
    hψ_shift hψ_bdd hψ_loc hweib_joint
  let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
    (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) + 1
  have hbr := mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII F_sc π_G L.carrier.wilsonPlaq
    N_lat a_lat ha_props.1 hIR_all β_G β_sc hδ_Z L_box q_ord C_mon φ_G_all φ_tamed φ_sc_all
    M_shell_sc huv.2.1 hbridge1_loc hbridge2 hν₀
  have hM_shell_ν₀ : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat (ν₀ k) : ℝ) * a_lat (ν₀ k) / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k)))
          (a_lat (ν₀ k)) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
            (subseqRenormTower4D P_full ν₀) (αs i) k) y| ≤ M_shell_G n αs δ := by
    intro n αs δ hδ
    filter_upwards [hbr.2.1 n αs hδ] with k hk y hy_sh hy_bl
    have hfun : (fun i : Fin n ↦ latticeChannelObs4D L.carrier F_faith.rep
        (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
        (subseqRenormTower4D P_full ν₀) (αs i) k) =
        fun i ↦ φ_G_all (αs i) (ν₀ k) :=
      funext fun i ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν₀
        (αs i) k
    rw [hfun]
    exact hk y hy_sh hy_bl
  obtain ⟨_hΛ_pos, μ, hμ, hν, _hN_pos, hN_even, ha'_pos, ha'_zero, hIR', _hβ_pos, _hβ_top,
    ⟨S_mix, hLat_mix0, hM_shell0, hS_scal, hS_shift, hS_zero, hS_shell0⟩⟩ :=
    layer3B_multichannel_subseq_along_schedule L F_faith hℓ hβ_pos hβ_top K hK_top
      hν₀ S hconv_G (subseqRenormTower4D P_full ν₀) M_shell_G hM_shell_ν₀
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp := fun k : ℕ ↦ φ_0pp_all (ν k)
  let renorm' := subseqRenormTower4D P_full ν
  have hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1)
        atTop (𝓝 (S_mix n αs F_s)) := hLat_mix0
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k = φ_G_all α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν α k
  have hdiff_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
            F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hbr.2.2 n αs F_s).comp hμ.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ φ_G_all (αs i) (ν k)) =
        fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k :=
      funext fun i ↦ (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_apply]
    change latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ φ_G_all (αs i) (ν k)) F_s.1 -
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1 = _
    rw [hf]
  have hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_uv (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    huv.2.2 S_mix hS_zero hS_shell0
  have hReal_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0 := by
    intro n αs F_s hFim
    have ht_im := (Complex.continuous_im.tendsto _).comp (hLat_mix n αs F_s)
    have hlat_im : ∀ k : ℕ,
        (latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1).im = 0 :=
      fun k ↦ latticeMixedSchwinger_im_eq_zero L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (a'_lat k) n _ F_s.1 hFim
    exact tendsto_nhds_unique ht_im (tendsto_const_nhds.congr fun k ↦ (hlat_im k).symm)
  have hPerm_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s := by
    intro n αs σ F_s
    refine tendsto_nhds_unique (hLat_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s))
      ((hLat_mix n αs F_s).congr fun k ↦ ?_)
    exact (latticeMixedSchwinger_perm_symm_mgfw L.carrier.wilsonPlaq (β'_G k) (a'_lat k) n
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) σ
      F_s.1).symm
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hobs_laws := fun α k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' α k
  let r_chan : FullChannelIdx4D → ℕ → ℕ := fun α k ↦
    channelLocalityRadius4D (fun _ ↦ 1) renorm'.r_mix α k
  have hr_chan_zero : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ (r_chan α k : ℝ) * a'_lat k) atTop (𝓝 0) :=
    fun α ↦ channelLocalityRadius4D_tendsto_zero ha'_pos ha'_zero (by simpa using ha'_zero) α
  have hdiff_refl_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hdiff_refl n αs F_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_all (αs i) (ν k))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
          (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) :=
      funext fun i ↦ congrArg (cellRefl0SymPartner (θ_sign (αs i))) (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_apply]
    change latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_all (αs i) (ν k))) F_s.1 -
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1 = _
    rw [hf]
  have hrefl_sc_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) :=
    fun n αs F_s ↦ (hrefl_sc_asymp n αs F_s).comp hν.tendsto_atTop
  have hS_seq_conv : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq_full (ν k) n αs F_s) atTop (𝓝 (S_mix n αs F_s)) := by
    intro n αs F_s
    have h1 := (hS_seq_diff n αs F_s).comp hν.tendsto_atTop
    have hsc_lim : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1) atTop (𝓝 (S_mix n αs F_s)) := by
      have h := (hLat_mix n αs F_s).sub (hdiff_ν n αs F_s)
      rw [sub_zero] at h
      exact h.congr fun k ↦ by ring
    have h := h1.add hsc_lim
    rw [zero_add] at h
    exact h.congr fun k ↦ sub_add_cancel _ _
  have hgapE_ν :=
    mcGapE_along_subsequence S_seq_full S_mix hν hS_seq_conv K_mesh hgapE_full
  have hShell_ex : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤ B * ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    fun n αs {δ} hδ ↦ ⟨max 0 (M_shell_G n αs δ), le_max_left 0 _, hS_shell0 n αs hδ⟩
  have hmclu2c := mixed_cellRefl0_schwinger_and_os_gap_transfer N'_lat hN_even a'_lat β'_G
    (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' L.carrier.continuous_wilsonPlaq
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv F_sc.wilsonPlaq
    (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
    (fun α k ↦ φ_sc_all α (ν k)) r_chan hr_chan_zero
    (fun α k x U V hUV ↦ (hobs_laws α k).2.2.1 x U V hUV)
    (fun α k x ↦ (hobs_laws α k).2.2.2 x) θ_sign hθ_sq S_mix hLat_mix hdiff_ν hdiff_refl_ν
    hrefl_sc_ν hS_zero hS_shift hShell_ex hΔ_full hδ_mesh
    (fun x ↦ max (K_mesh x) (mcForm S_mix θ_sign x x -
      (mcForm S_mix θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2))
    (fun k ↦ S_seq_full (ν k))
    hS_seq_conv hgapE_ν
  have hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s := by
    refine timeRefl_mix_of_asymptotic_cellRefl0 N'_lat a'_lat β'_G ha'_pos
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
      θ_sign hθ_sq S_mix hLat_mix ?_
    intro n αs F_s
    have h := (hLat_mix n αs F_s).sub (hmclu2c.2.2.1 n αs F_s)
    rw [sub_self] at h
    exact h
  exact ⟨μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell0, hS_scal, hReal_mix, hPerm_mix,
    hTimeRefl, hShell_growth, hmclu2c.2.2.2⟩

/-- **`PCW4`.** The library's cover weld `MGFW2c` on any schedule, for the target on the
    correlators: the two-loop matching of the site two-point functions along the subsequence
    is taken in the place of the two-loop law of the schedule, and the last step is `GTW1`. -/
theorem clayCompleteCorrelator_of_subExpMGF_cover_uv_ward_and_ope
    {E_ope : OPERemainderExponent4D}
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ}
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hβ_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2_ν₀ : LatticeTwoPointMatch L (fun k ↦ twoLoopTorusSide M₁ K (ν₀ k))
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K (ν₀ k))))
      (fun k ↦ twoLoopSpacing ℓ_conf M₁ (ν₀ k))
      (fun k ↦ twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
      (fun k ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
        (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
        (cube4 (twoLoopTorusSide M₁ K (ν₀ k))))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {γ_lf M_mgf r_UV : ℝ} (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                  (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K)
                    (fun j ↦ rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                      (twoLoopBetaSchedule G L β_cross δβ j)
                      (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
                latticeMixedSiteCorr
                  (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                    (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                  β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
                ε_loc₁ m +
                  |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                    (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                      Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                        (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hdiff_refl :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m)) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
          atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
          ∑ u ∈ (toBasis α).support,
            toBasis α u *
              latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        have : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0))
    (hward_G :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
          atTop (𝓝 0))
    {R_0mp t_0mp v_0mp : ℝ} (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp) (hv_0mp : 0 < v_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0)
    (hrefl_0mp : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D .pseudoscalar0mp) *
          a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
      v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    {R_st t_st v_st : ℝ} (hR_st : 0 < R_st) (ht_st : 0 < t_st) (hv_st : 0 < v_st)
    (f_st : SchwartzMap Spacetime4 ℂ)
    (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
    (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0)
    (hrefl_st : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      have : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.stress2pp 0 1)) *
          a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (q_norm : ℕ)
    (hSpec_witnesses :
      ∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩;
         IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix) →
      ∀ (sys : MCTensorSO4System S S_mix θ_sign)
        (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
        let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
          (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
          (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
        let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
        let ch := mcGNSChannelState W_sys hpos_sys
        let Ω_f := mcGNSVacuum W_sys hpos_sys
        let ms := mcGNSState W_sys hpos_sys
        (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
          ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
            ch (embedTag4D (.curvQuad i j k l)) f ≠
              c₀ • ch (embedTag4D .scalar0pp) f +
                c₁ • ch (embedTag4D .pseudoscalar0mp) f +
                ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                  c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∀ f : SchwartzMap Spacetime4 ℂ,
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
            ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
              q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
            ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
            (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
        (∀ D : ℕ,
          ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
            (f : Fin D → SchwartzMap Spacetime4 ℂ),
            (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
            (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
            (∀ i : Fin D,
              D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
            (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
            LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
        (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
          {R₀ : ℝ} (hR₀ : 0 < R₀)
          (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
          (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
          (ν_dir : Fin 4),
          let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
          let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
          Tendsto (fun R_idx : ℕ ↦
            ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
            atTop
            (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          have : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m_idx).ne'⟩
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a = .scalar0pp ∧ b = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
                (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
                  (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G)
                (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a b
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope m_idx|) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    subExpMGF_cover_to_quotient_along_schedule F_sc π_G L F_faith hℓ hβ_pos hβ_top
      K hK_top hν₀ S hconv_G
      P_ctr β_sc r_max_sc hr_sc_zero hγ_lf hM_mgf hr_uv L_weib p_uv c_amp c_weib B_raw
      hc_weib hB_nn hB_sub ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc hweib_joint
      hδ_Z L_box q_ord C_mon φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq hdiff_refl hrefl_sc_asymp
      hΔ_full_pos hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k))
      (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hToBasis_schwinger : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs F_s =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
    intro n αs k_slot F_s
    have hRHS_lim : Tendsto (fun k : ℕ ↦
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1)
        atTop
        (𝓝 (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s)) :=
      tendsto_finsetSum _ fun u _ ↦ (hLat_mix n (Function.update αs k_slot (basisChan u))
        F_s).const_mul _
    refine tendsto_nhds_unique (hLat_mix n αs F_s) (hRHS_lim.congr fun k ↦ ?_)
    rw [latticeMixedSchwinger_apply_siteCorr]
    simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
    rw [← integral_finsetSum _ fun u _ ↦ by
      have hm : AEStronglyMeasurable (fun x : SpacetimeN n ↦
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)) volume :=
        (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          _).aestronglyMeasurable
      exact ((F_s.1.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) n _) hm
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
          (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
    have hpull_F : (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) :
                ℂ))) =
        F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull_F]
    congr 1
    refine Eq.symm ?_
    have hcorr_lin : latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
          (a'_lat k) n (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          toBasis (αs k_slot) u *
            latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      have hfn_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦
          ∏ i : Fin n, φ'_G (αs i) k
            (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support,
            toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U := by
        funext U
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot)]
        have hslot := hToBasis_lat_eq (ν k) (αs k_slot)
          (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x k_slot)) U
        rw [← hobs_eq_ν (αs k_slot) k] at hslot
        rw [hslot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
          Function.update_self, ← hobs_eq_ν (basisChan u) k, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hφ_cont_all : ∀ (β : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k))),
          Continuous (φ'_G β k z) := by
        intro β z
        have hφ0_g : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (g : Site4D (cube4 (N'_lat m)) → G) (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m y (fun e ↦ g e.1 * V e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp m y V :=
          fun _ _ _ _ ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_gauge_inv L.carrier]
        have hφ0_s : ∀ (m : ℕ) (y v : Site4D (cube4 (N'_lat m)))
            (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m (y + v) (shiftConfig v V) = φ'_0pp m y V :=
          fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
        have hφ0_l : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (V₁ V₂ : Link4D (cube4 (N'_lat m)) → G),
            (∀ e : Link4D (cube4 (N'_lat m)), SiteNear4D (cube4 (N'_lat m)) 1 y e.1 →
              V₁ e = V₂ e) → φ'_0pp m y V₁ = φ'_0pp m y V₂ :=
          fun _ y V₁ V₂ hV ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_local L.carrier.wilsonPlaq y V₁ V₂ hV]
        have hφ0_c : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m))), Continuous (φ'_0pp m y) :=
          fun _ y ↦ cont_aff _ _
            (fun w ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq w) y
        exact (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
          hφ0_g hφ0_s hφ0_l hφ0_c renorm' β k).2.2.2 z
      rw [hfn_sum]
      have hexp_sum : ∀ s_set : Finset (Σ s : SectorIdx, Fin (secDim s)),
          ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ s_set, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          ∑ u ∈ s_set, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) := by
        intro s_set
        induction s_set using Finset.cons_induction with
        | empty =>
            simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
              L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) 0
        | cons u₀ t_set hu₀ ih =>
            have hc_head : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                toBasis (αs k_slot) u₀ *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u₀) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            have hc_tail : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                ∑ u ∈ t_set, toBasis (αs k_slot) u *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_finsetSum _ fun u _ ↦
                continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            simp_rw [Finset.sum_cons]
            rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G
                L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) hc_head hc_tail,
              Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
      exact hexp_sum _
    rw [hcorr_lin, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (Complex.ofReal_mul _ _).symm
  have hrot_sc_ν : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0) :=
    fun n us R F ↦ (hrot_sc n us R F).comp hν.tendsto_atTop
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 p_uv hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4 hrot_sc_ν
  have hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
    intro R F_s
    let us : Fin 2 → Σ s : SectorIdx, Fin (secDim s) :=
      ![⟨secScalar, idxScalar⟩, ⟨secPseudo, idxPseudo⟩]
    have hus_chan : (fun k : Fin 2 ↦ basisChan (us k)) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
      funext k; fin_cases k
      · exact hBasis_scalar
      · exact hBasis_pseudo
    have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
        blockSO3Orthogonal R := Subtype.ext rfl
    have hcov : S_mix 2 (fun k ↦ basisChan (us k))
          (offDiagO4N 2 ⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ F_s) =
        ∑ js : (∀ i : Fin 2, Fin (secDim (us i).1)),
          ((∏ i : Fin 2, D_so4 (us i).1 (so4BlockSO3 R) (js i) (us i).2 : ℝ) : ℂ) *
            S_mix 2 (fun i ↦ basisChan ⟨(us i).1, js i⟩) F_s :=
      sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
    rw [hus_chan, hblk_eq] at hcov
    rw [hcov]
    let js₀ : ∀ i : Fin 2, Fin (secDim (us i).1) := fun i ↦ (us i).2
    have huniq : ∀ js : (∀ i : Fin 2, Fin (secDim (us i).1)), js = js₀ := by
      intro js; funext i; fin_cases i
      · exact hSecScalar_dim (js 0)
      · exact hSecPseudo_dim (js 1)
    rw [Finset.sum_eq_single js₀
      (fun js _ hne ↦ (hne (huniq js)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
    have hprod1 : (∏ k : Fin 2, D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
      rw [Fin.prod_univ_two]
      change D_so4 secScalar (so4BlockSO3 R) idxScalar idxScalar *
        D_so4 secPseudo (so4BlockSO3 R) idxPseudo idxPseudo = 1
      rw [hD_scalar, hD_pseudo, mul_one]
    have hjs0_chan : (fun k : Fin 2 ↦ basisChan ⟨(us k).1, js₀ k⟩) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := hus_chan
    rw [hprod1, Complex.ofReal_one, one_mul, hjs0_chan]
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k :=
    fun k ↦ (twoLoopSpacing_properties hℓ hM₁).1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
    intro m_ord ξ₀ i₀ ν_dir G_s _hord
    have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
      (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G
      (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _
      hM_shell_ν m_ord ξ₀ i₀ ν_dir G_s).2.1
    have hw_ν : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
      refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      refine congrArg (fun f ↦ latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k)
        (cube4 (N'_lat k)) (a'_lat k) (m_ord + 1) f G_s.1) (funext fun j ↦ ?_)
      by_cases hj : j = i₀
      · subst hj
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hj]
        exact (hobs_eq_ν (ξ₀ j) k).symm
    have hsum0 := hw_iff.mp hw_ν
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun μ_dir _ ↦ congrArg _ ?_
    apply Subtype.ext; ext x
    change (schwartzDirDerivCLM (slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir)) G_s.1) x =
      (schwartzDirDerivCLM (Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir))
        G_s.1) x
    have hv_eq : slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir) =
        Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir) := by
      funext j; by_cases hj : j = i₀ <;> simp [slotBasisVec, hj]
    rw [hv_eq]
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_G_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G β k (x + v) (shiftConfig v U) = φ'_G β k x U :=
    fun β k ↦ (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
      hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.1
  have hφ0_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)) x) = 0 := by
    intro m x
    unfold rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) L.carrier.wilsonPlaq (β_G m)
      (plaqCubeCellField L.carrier.wilsonPlaq) (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hexp0_all := (mcMixCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_lat β_G base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0).1
  have hmean0_tag : ∀ t : CurvatureChannelTag4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G (embedTag4D t) k 0)) atTop (𝓝 0) := by
    intro t
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hobs_eq_ν]
    exact (hexp0_all t (ν k) 0).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp) (hmean0_tag .pseudoscalar0mp)
    hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1)) (hmean0_tag (.stress2pp 0 1))
    hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos (hν.tendsto_atTop.eventually hrefl_st)).2
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hsite_ope_ν :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((N'_lat k : ℝ) * a'_lat k / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                  (a'_lat k) (n + 2)
                  (fun i ↦ φ'_sc ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) k)
                  x : ℝ) : ℂ) -
              (cid_G a b z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) n (fun j ↦ φ'_sc (γs j) k)
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) (n + 1)
                    (fun i ↦ φ'_sc ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i) k)
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope k| := by
    intro a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
      hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope hsite_ope_ν
  obtain ⟨hExc_weyl, hPoly_exc, hLoop_up, hLoop_lo, hDim_unb, hLoc_noether⟩ :=
    hSpec_witnesses μ hμ S_mix hLat_mix sys hTimeRefl
  have hconv_G_ν : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (φ'_0pp k) n F_s.1)
        atTop (𝓝 (S n F_s)) :=
    fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop
  have hLat_af_ν : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_0pp k) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
    exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
      hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩
  have hβ_pos_ν : ∀ k : ℕ, 0 < β'_G k := fun k ↦ hβ_pos (ν k)
  have hβ_top_ν : Tendsto β'_G atTop atTop := hβ_top.comp hν.tendsto_atTop
  have hLat_af2_ν := latticeTwoPointMatch_subseq L _ _ _ _ _ _ _ μ hμ hLat_af2_ν₀
  exact clayCompleteCorrelator_of_freeSchedule_generalTower_and_ward_ope
    L F_faith N'_lat a'_lat ha'_pos ha'_zero hIR' β'_G hβ_pos_ν hβ_top_ν
    (fun k ↦ canonicalCubeScale (killingRatio L) a_lat (ν k)) hC₀ S hlaws hconv_G_ν ho4 hreal
    hEuclid hgap hSchw1_zero hUrs hc_AF hLat_af_ν hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2_ν
    renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix _ hM_shell_ν hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm hLoop_up hLoop_lo hDim_unb
    hLoc_noether r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound _ hOPE_rem

end Cover

end Aperanton.SubExpMGFCoverCorrelatorScheduleWeld4D
