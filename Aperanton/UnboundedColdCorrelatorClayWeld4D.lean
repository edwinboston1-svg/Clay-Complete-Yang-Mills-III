import Aperanton.CorrelatorTargetFreeScheduleWeld4D
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
import Aperanton.StepAndExitUnboundedCold4D

/-!
# The Clay-complete target on the correlators from cold boxes on a free schedule, from `(UNB)`,
  and from the step and the exit (`Aperanton.UnboundedColdCorrelatorClayWeld4D`)

Staked before any library text of this file in section 13.15 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`UCC0` to `UCC5`. The third module of the second stage of proposal P2. 2026-12-03.

## What this file proves

- `UCC0a` (`FreeScheduleLayer3BDataHyp`, a definition): for sequences of sides, spacings,
  couplings and field scales and a limit family `S` with its laws, the existence of the data
  that `FSW2` (`clayCompleteCorrelator_of_freeSchedule_centeredRenorm_and_ward_ope`) takes
  after its short-distance hypothesis `hLat_af`: a scale `Λ_YM > 0` with the two-loop matching
  `hLat_af2` of the lattice two-point functions, the renormalisation tower, the mixed-channel
  limits with their shell bounds, the tensor system with its time reflection, the gap of the
  mixed system at a rate `Δ_full ≤ Δ`, the Ward identity, the excited channels, the Noether
  limit and the operator-product data with their remainder bound. Its text is cut from the
  statement of `FSW2` by a script.
- `UCC0b` (`FreeScheduleLayer3BAtLatticeLimitHyp`, a definition): `UCC0a` asked at every
  subsequence `ν` and every limit `S` of the lattice Schwinger functions along `ν` that has
  the limit laws, the Euclidean fields, the gap `Δ`, a vanishing one-point function, a nonzero
  fourth cumulant and the leading short-distance law along `ν`.
- `UCC1` (`clayCompleteCorrelator_of_meshContraction_and_layer3B_atLatticeLimit`): for
  arbitrary sequences of even sides, spacings that tend to zero, couplings that tend to
  infinity and field scales, the hypotheses of `RS3b` (the variance floor, `hoffB`, `hrot`, the
  mesh contraction at the rate `Δ`, the floor of the fourth cumulant), the leading
  short-distance law `hLat_af` and `UCC0b` give `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.
- `UCC2` (`clayCompleteCorrelator_of_coldSchedule_fourWalls_and_layer3B_atLatticeLimit`): for
  ANY positive schedule of couplings that tends to infinity and has a cold box
  `swapDefect4D ≤ 1/80` at every side `dyadicConfBase M₀ m`, the four walls of `S2` and
  `UCC0b` at the rate `log (20/17) / ℓ_conf` give the same conclusion. No relation between the
  coupling and the spacing is asked.
- `UCC3` (`clayCompleteCorrelator_of_coldSchedule_spanningCutSet_and_layer3B_atLatticeLimit`):
  `UCC2` with its four walls replaced by the Layer-2A bundle `J0`
  (`CoverSpanningCutSetLayer2AHyp`) along the schedule, by the derivation of `U0`.
- `UCC4` (`clayCompleteCorrelator_of_unboundedCold_spanningCutSet_and_layer3B_atLatticeLimit`):
  `UCC3` along the last cold couplings `dyadicLastColdSchedule G L M₀`, which `(UNB)` makes
  divergent: `(UNB)`, `J0` and `UCC0b` along that schedule give
  `Nonempty (ClayCompleteCorrelatorYangMills4D G L)`.
- `UCC5` (`clayCompleteCorrelator_of_step_exit_spanningCutSet_and_layer3B_atLatticeLimit`):
  `UCC4` with `(UNB)` replaced by the step `StepS` and the exit `ExitX` of
  `StepAndExitUnboundedCold4D` at one side.

## The hypotheses its rows take

`UCC5` takes four named hypotheses and no other analytic input: `StepS` and `ExitX` (they give
`(UNB)` by `SX2`), `J0` along the last cold couplings, and `UCC0b` along them. `UCC4` takes
`(UNB)` in place of the first two. In none of the rows is a cold box asked along a two-loop
schedule, and no hypothesis ties the coupling to the spacing: the scale `Λ_YM` enters through
the two-loop matching `hLat_af2` inside `UCC0a`.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.UnboundedColdCorrelatorClayWeld4D

/-! ## Section 1 (`UCC0a`). The data of the free-schedule route at one limit -/

noncomputable section DataHyp

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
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
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.QuotientCoverAndUVEquiv4D (faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange)
open SynthesisCrownCenteredRenormWeld
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D

/-- **`UCC0a` (`FreeScheduleLayer3BDataHyp`).** The data that `FSW2` takes after its
    hypothesis `hLat_af`, as one existential statement on the sequences `N_sub`, `a_sub`,
    `β_sub`, `Z_sub`, the limit family `S` with its laws, the rate `Δ` and the constant
    `c_AF`. The text after `∃` is the binder text of `FSW2` from `Λ_YM` on. -/
def FreeScheduleLayer3BDataHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub β_sub Z_sub : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ c_AF : ℝ) : Prop :=
  ∃ (Λ_YM : ℝ)
    (_ : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ)
    (_ : ContinuousOn mdl₂ (Set.Ioi 0))
    (_ : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (_ : LatticeTwoPointMatch L N_sub
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_sub k))) a_sub β_sub
      (fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (base_renorm : CurvatureRenormTower4D)
    (z_tr : ℝ)
    (_ : z_tr ≠ 0)
    (_ : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (_ : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (a_sub k) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (Z_sub j)
                (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * a_sub k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (a_sub k) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (Z_sub j)
                  (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) y| ≤
              M_shell n αs δ)
    (_ : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    (Δ_full : ℝ)
    (_ : 0 < Δ_full)
    (_ : Δ_full ≤ Δ)
    (_ : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (_ : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (_ :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ)
    (_ : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (_ :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ),
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)

end DataHyp

/-! ## Sections 2 to 4 (`UCC0b` to `UCC5`). The lattice limit and the routes -/

noncomputable section Routes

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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D

/-- **`UCC0b` (`FreeScheduleLayer3BAtLatticeLimitHyp`).** The data `UCC0a` at every
    subsequence `ν` of the schedule and every limit family `S` of the lattice Schwinger
    functions along `ν` with the limit laws, the Euclidean fields, the gap `Δ`, a vanishing
    one-point function, a nonzero fourth cumulant and the leading short-distance law. -/
def FreeScheduleLayer3BAtLatticeLimitHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat Z_lat : ℕ → ℝ) (Δ : ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k))
          (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    FreeScheduleLayer3BDataHyp E_ope L F_faith (fun k ↦ N_lat (ν k)) (fun k ↦ a_lat (ν k))
      (fun k ↦ β_lat (ν k)) (fun k ↦ Z_lat (ν k)) hC₀ S hlaws ho4 hreal Δ c_AF

/-- **`UCC1`.** For
    arbitrary sequences of sides, spacings, couplings and field scales: the hypotheses of
    `RS3b`, the leading short-distance law and `UCC0b` at the rate of the mesh contraction give
    the Clay-complete target on the correlators. The limit family is the one
    `carrier_rescaled_cube_laws_gap_ball_mesh` extracts; its facts are the premises of `UCC0b`;
    `FSW2` concludes. -/
theorem clayCompleteCorrelator_of_meshContraction_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (h3B : FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith N_lat a_lat β_lat Z_lat Δ) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR
      β_lat Z_lat R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot hΔ hδ hgapV
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ := by
    convert hgap_S
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (Aperanton.SchwingerCauchyAndComputedMask4D.ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := fun f₁ ↦ by
    have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv 1 f₁)
      (tendsto_const_nhds.congr fun k ↦
        (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier (Z_lat (ν k)) (β_lat (ν k))
          (a_lat (ν k)) (N_lat (ν k)) f₁.1).symm)
    rw [h0, zero_mul]
  have hLat_af_ν : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := fun ε hε ↦ by
    obtain ⟨r₀, hr₀, h⟩ := hLat_af ε hε
    exact ⟨r₀, hr₀, fun r hr hr_le _ hδ' h4 ↦
      hν.tendsto_atTop.eventually (h r hr hr_le hδ' h4)⟩
  obtain ⟨Λ_YM, hΛ_pos, mdl₂, hmdl₂_cont, hmdl₂_eq, hLat_af2, base_renorm, z_tr, hz_tr_ne,
    hZ_tr_lim, hZ_curv_symm, S_mix, hLat_mix, M_shell, hM_shell, hSO3_sp, θ_sign, sys, hTimeRefl,
    Δ_full, hΔ_full_pos, hΔ_full_le, hgap_mc, hEuclid_ward, hExcited_curvQuad_weyl,
    hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, q_norm, hLoopPoly_norm_upper,
    hLoopPoly_norm_lower, hDim_filtration_unbounded, hLocal_noether, r_base, hr_base_pos, opeBasis,
    offScalarIdentityC, wilsonC, logPower, ampBound, hWilsonC_power_log_bound, remConst,
    hOPE_remainder⟩ :=
    h3B hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hLat_af_ν
  exact clayCompleteCorrelator_of_freeSchedule_centeredRenorm_and_ward_ope L F_faith
    (fun k ↦ N_lat (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k))
    (ha_zero.comp hν.tendsto_atTop) (hIR.comp hν.tendsto_atTop) (fun k ↦ β_lat (ν k))
    (fun k ↦ hβ_pos (ν k)) (hβ_atTop.comp hν.tendsto_atTop) (fun k ↦ Z_lat (ν k)) hC₀ S hlaws hconv
    ho4 hreal hEuc hgap_canon hS1_zero ⟨T₀, hUrs⟩ hc_AF hLat_af_ν hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq
    hLat_af2 base_renorm hz_tr_ne hZ_tr_lim hZ_curv_symm S_mix hLat_mix M_shell hM_shell hSO3_sp sys
    hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc hEuclid_ward hExcited_curvQuad_weyl
    hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm hLoopPoly_norm_upper
    hLoopPoly_norm_lower hDim_filtration_unbounded hLocal_noether r_base hr_base_pos opeBasis
    offScalarIdentityC wilsonC logPower ampBound hWilsonC_power_log_bound remConst hOPE_remainder

/-- **`UCC2`.**
    The statement of `S2` with one more hypothesis, `UCC0b` at the rate `log (20/17) / ℓ_conf`
    for every divergent number of doublings, and the Clay-complete target on the correlators as
    its conclusion. The schedule of couplings is any positive divergent sequence that is cold
    at the sides `dyadicConfBase M₀ m`. -/
theorem clayCompleteCorrelator_of_coldSchedule_fourWalls_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (β_lat m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                    (β_lat m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_lat
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_lat
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
        (Real.log (20 / 17) / ℓ_conf)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K, hK⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨hK_top, hdecay⟩ := hK K (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, c_AF, hc_AF, T₀, δ4, hδ4, hoffB, hrot, hLat_af, hUrs4⟩ := hUV_walls K hK_top
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    β_lat hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  exact clayCompleteCorrelator_of_meshContraction_and_layer3B_atLatticeLimit L F_faith
    (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos hβ_top
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4 hc_AF hLat_af (h3B K hK_top)

/-- **`UCC3`.**
    `UCC2` with its four walls replaced by `J0` along the schedule: `SCHF3b` gives the
    large-field bound and `MGFW1c` turns `J0` into the walls, as in `U0`. -/
theorem clayCompleteCorrelator_of_coldSchedule_spanningCutSet_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K β_lat)
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) β_lat
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
        (Real.log (20 / 17) / ℓ_conf)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  refine clayCompleteCorrelator_of_coldSchedule_fourWalls_and_layer3B_atLatticeLimit L F_faith
    hℓ β_lat hβ_pos hβ_top hcold (fun K hK_top ↦ ?_) h3B
  obtain ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4, hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4,
    hmgf, hmid, hcoarse, hUrs⟩ := hlayer2A K hK_top
  have hlf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator
          (spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
            (twoLoopTorusSide M₀ K m) R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
          Real.exp (-(kappaBanachUV * (R : ℝ))) := by
    filter_upwards [spanningCutSet_hlf_discharge_of_tendsto_atTop
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hε₀ hβ_top] with m hm R hR1 _
    exact hm (twoLoopTorusSide M₀ K m) (2 ^ K m * dyadicConfBase M₀ m) R rfl hR1
  obtain ⟨_hCann, hClin_ge1, hcAF_pos, _hann, hoffB_lin, _hiso, hrot, hLat_af, _hvfl, _hperm⟩ :=
    faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ hC₀ hM_mgf huv_pos huv_le1 hK_top
      β_lat aSeq s₁
      (fun m R ↦ spanningCutSetGoodEvent4D (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀
        (twoLoopTorusSide M₀ K m) R)
      (fun m R ↦ (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ε₀).2.1)
      hmgf hlf hmid hcoarse
  refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
    cAFCube L.repDim (killingRatio L) (simpleLieDim L), hcAF_pos, T₀, δ4, hδ4, ?_, hrot,
    hLat_af, hUrs⟩
  intro k δ hδ
  refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
  have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    nlinarith
  have h1 : 0 ≤ (2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))) ^ k :=
    pow_nonneg (le_trans zero_le_one hClin_ge1) k
  have h2 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by positivity
  exact (hm y hy_sh hy_bl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfk h1) h2)

/-- **`UCC4`.**
    `UCC3` along the last cold couplings at the sides `dyadicConfBase M₀ m`, which `(UNB)` makes
    divergent (`S1`). `(UNB)`, `J0` and `UCC0b` along that schedule are the hypotheses. -/
theorem clayCompleteCorrelator_of_unboundedCold_spanningCutSet_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
        (Real.log (20 / 17) / ℓ_conf)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact clayCompleteCorrelator_of_coldSchedule_spanningCutSet_and_layer3B_atLatticeLimit L
    hfaith F_faith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU)
    (dyadicLastColdSchedule_cold G L hM₀) hlayer2A h3B

/-- **`UCC5`.**
    `UCC4` with `(UNB)` replaced by the step and the exit at one side `M_x` for a faithful
    carrier with the plaquette function of `L` (`SX2` gives `(UNB)` from them). -/
theorem clayCompleteCorrelator_of_step_exit_spanningCutSet_and_layer3B_atLatticeLimit
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (M_x : ℕ) [NeZero M_x]
    (hS : StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x)
    (hX : ExitX G F r₀ B_Φ C_rect β_floor β_target M_x)
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      FreeScheduleLayer3BAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
        (twoLoopSpacing ℓ_conf M₀) (dyadicLastColdSchedule G L M₀)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
        (Real.log (20 / 17) / ℓ_conf)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact clayCompleteCorrelator_of_unboundedCold_spanningCutSet_and_layer3B_atLatticeLimit L
    hfaith F_faith hℓ hU hlayer2A h3B

end Routes

end Aperanton.UnboundedColdCorrelatorClayWeld4D
