import Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
import Aperanton.Layer3BCenteredRenormWeld

/-!
# The Clay target on the correlators, from a route on a FREE schedule

Proposal P2 of `s4/PROPOSALS_2026-12-03.md`, the second module of its second stage.

The library's shortest Layer-3B route (`layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope`)
is phrased on the canonical two-loop schedule: its sides, spacings and couplings are
`twoLoopTorusSide`, `twoLoopSpacing`, `twoLoopBetaSchedule` along a subsequence, and its clause JW-2
takes the lattice two-loop law of that schedule.  Here the same route is run on ARBITRARY sequences
of sides, spacings and couplings, and it ends at `ClayCompleteCorrelatorYangMills4D`, whose
clause JW-2 is built by `correlatorAFClause_of_offDiag_lattice_twoLoopMatch` from the lattice
two-point functions.

## Rows

* `FSW1` `reconstructWilsonOPEClauseAt4D`: the operator-product clause on a constant `c_AF` and a
  radial function `tp` with the leading short-distance law; the library's builder with the three
  fields it reads of clause JW-2 made arguments.
* `FSW2` `clayCompleteCorrelator_of_freeSchedule_centeredRenorm_and_ward_ope`: the route on
  sequences `N_sub`, `a_sub`, `β_sub`, `Z_sub` with `a_sub → 0`, `N_sub a_sub → ∞`,
  `β_sub → ∞`; no relation between the coupling and the spacing is asked.

## Hypotheses taken, by name

`FSW2` takes the hypotheses of the library's route, stated on the free sequences (the limits
`hconv_G`, `hLat_mix`, the laws of the limit, the gap `hgap`, the Ward and operator-product
inputs), with `hLat_af2` (the two-loop matching of the lattice two-point functions) in place of
the canonical schedule.  The proof is the library's, taken from its file by anchors.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.CorrelatorTargetFreeScheduleWeld4D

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

noncomputable section

/-- The norm of a non-negative multiple (the library's private row, restated). -/
private lemma euclidNorm4_smul_nonneg' {r : ℝ} (hr : 0 ≤ r) (u : Spacetime4) :
    euclidNorm4 (r • u) = r * euclidNorm4 u := by
  unfold euclidNorm4
  have hsq : euclidNormSq4 (r • u) = r ^ 2 * euclidNormSq4 u := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- **`FSW1`.**  The operator-product clause on the constant `c_AF`, from the unpacked
    short-distance product coefficients and a radial function `tp` with the leading law. -/
def reconstructWilsonOPEClauseAt4D
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {c_AF : ℝ} {tp : ℝ → ℝ} (hc : 0 < c_AF)
    (haf : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → jw1.ChannelIdx)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K k z‖ ≤
          ampBound a b K k *
            (euclidNorm4 z) ^
              ((jw1.chanDim (opeBasis a b K k) : ℝ) -
                (jw1.chanDim (jw1.embedTag a) : ℝ) -
                (jw1.chanDim (jw1.embedTag b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → jw1.ChannelIdx) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → jw1.ChannelIdx)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K)) + 9) →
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
            fun w ↦ (tp (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖jw1.schwinger_mixed (n + 2)
            (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              jw1.schwinger_mixed n γs F_spec +
            ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
              jw1.schwinger_mixed (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
          remConst a b K n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K)) :
    ShortDistanceWilsonOPEClauseAt4D G L base jw1 c_AF :=
  have hev_pos : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r :=
    haf.eventually (Ioi_mem_nhds hc)
  have hex_r0 : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → tp r ≠ 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
    refine ⟨δ / 2, half_pos hδ, fun r hr0 hr_le hrad0 ↦ ?_⟩
    have hmem : r ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith, hr0⟩
    have hgt : 0 < r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r := hball hmem
    rw [hrad0, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  let r₀ := Classical.choose hex_r0
  have hr₀_spec := Classical.choose_spec hex_r0
  let r_OPE : ℝ := min r_base r₀
  have hr_OPE_pos : 0 < r_OPE := lt_min hr_base_pos hr₀_spec.1
  let cid : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (tp (euclidNorm4 w) : ℂ)
      else offScalarIdentityC a b
  { r_OPE := r_OPE
    hr_OPE_pos := hr_OPE_pos
    M_rem := E_ope.M
    hM_rem_zero_ge := E_ope.hzero_ge
    hM_rem_atTop := E_ope.hatTop
    opeBasis := opeBasis
    wilsonIdentityC := cid
    wilsonC := wilsonC
    logPower := logPower
    ampBound := ampBound
    hWilsonC_power_log_bound := fun a b K k z hz_pos hz_le ↦
      hWilsonC_power_log_bound a b K k z hz_pos (hz_le.trans (min_le_left _ _))
    remConst := remConst
    hOPE_asymptotic_remainder := fun a b K n γs x₀ z δ_spec ρ f_left f_right g
        F_ab F_spec F_center hδ hz_pos hz_le hρ0 h4ρ hρ_pow hfl hfr hgspec hgsep hFab hFspec hFctr ↦
      hOPE_remainder a b K n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
        hδ hz_pos (hz_le.trans (min_le_min_right _ (min_le_left _ _)))
        hρ0 h4ρ hρ_pow hfl hfr hgspec hgsep hFab hFspec hFctr
    hIdentity_scalar_ne_zero := fun z hz_pos hz_le ↦ by
      dsimp [cid]
      exact Complex.ofReal_ne_zero.mpr
        (hr₀_spec.2 (euclidNorm4 z) hz_pos (hz_le.trans (min_le_right _ _)))
    hIdentity_scalar_af_limit := fun u hu1 ↦ by
      have hreal_lim : Tendsto
          (fun r : ℝ ↦ ((r ^ 8 * (Real.log (1 / r)) ^ 2 * tp r : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF : ℂ)) :=
        (Complex.continuous_ofReal.tendsto c_AF).comp haf
      refine hreal_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      dsimp [cid]
      rw [euclidNorm4_smul_nonneg' hr0.le u, hu1, mul_one, Complex.ofReal_mul] }

/-- **`FSW2`.**  The library's centred-renormalisation route on a free schedule, ending at the
    Clay target on the correlators. -/
theorem clayCompleteCorrelator_of_freeSchedule_centeredRenorm_and_ward_ope
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_sub k)
    (ha_zero : Tendsto a_sub atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop)
    (β_sub : ℕ → ℝ) (hβ_pos : ∀ k : ℕ, 0 < β_sub k)
    (hβ_top : Tendsto β_sub atTop atTop)
    (Z_sub : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (β_sub k)
          (cube4 (N_sub k))
          (a_sub k)
          (rescaledCubeField L.carrier
            (Z_sub k)
            (β_sub k)
            (cube4 (N_sub k))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (β_sub k)
            (cube4 (N_sub k))
            (a_sub k)
            (rescaledCubeField L.carrier
              (Z_sub k)
              (β_sub k)
              (cube4 (N_sub k))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_sub
      (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_sub k))) a_sub β_sub
      (fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k)))
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂)
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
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
    (hM_shell :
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
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExcited_curvQuad_weyl :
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
    (hExcited_pseudoscalar0mp :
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
    (hExcited_stress01 :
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
    (hPoly_excited :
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
    (hLoopPoly_norm_upper :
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
    (hLoopPoly_norm_lower :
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
    (hDim_filtration_unbounded :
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
    (hLocal_noether :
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
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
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
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  let renorm := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_sub k))
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_mean0 : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))),
      ymExpect4D G L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (φ_sub k x) = 0 := by
    intro k x
    unfold φ_sub rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_sub k)) L.carrier.wilsonPlaq
      (β_sub k) (plaqCubeCellField L.carrier.wilsonPlaq)
      (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hCurv_pt := (mcFullyCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_sub β_sub base_renorm φ_sub hφ_cont hφ_mean0).2.2.2.2 hZ_curv_symm
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    (canonicalWickPhaseInr θ_sign) S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_c := correlatorAFClause_of_offDiag_lattice_twoLoopMatch L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hLat_af
    mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
  have hCurv := curvQuad_channelState_symmetries_of_pointwise_lattice L.carrier F_faith.rep
    N_sub a_sub β_sub φ_sub renorm hCurv_pt (canonicalWickPhaseInr θ_sign)
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix hSO3_sp tubeFn hHolo
    hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm (fun _ ↦ rfl) hz_tr_ne hZ_tr_lim (canonicalWickPhaseInr θ_sign) S_mix hLat_mix
    tubeFn hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly
    hScalar hBridge hLoc hPseudo hStress hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix tubeFn hHolo hPoly hBridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hNoether_pair :
      ∀ (r s : ℕ) (αs : Fin r → pair.1.ChannelIdx) (βs : Fin s → pair.1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let φ_g := pair.1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := pair.1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ)
          atTop
          (𝓝 ⟪φ_g, P_borchers pair.1 ν_dir
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ) := by
    intro r s αs βs R₀ hR₀ f g hf hg ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hLocal_noether r s αs βs hR₀ f g hf hg ν_dir
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder pair.1 pair.2 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom.2 hStress00_nonzero hNoether_pair
  let jw4 := reconstructWilsonOPEClauseAt4D (base := base) (jw1 := pair.1) (c_AF := c_AF)
    (tp := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) hc_AF jw2_c.hShortDistance_af_limit
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteCorrelatorYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2_c
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  exact ⟨Q⟩

end

end Aperanton.CorrelatorTargetFreeScheduleWeld4D
