import Aperanton.CorrelatorTargetFreeScheduleWeld4D

/-! Control 5 of `CorrelatorTargetFreeScheduleWeld4D`:
the operator-product clause offered a constant that is only non-negative. -/

set_option autoImplicit false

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

example
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {c_AF : ℝ} {tp : ℝ → ℝ} (hbad : 0 ≤ c_AF)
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
    Nonempty (ShortDistanceWilsonOPEClauseAt4D G L base jw1 c_AF) :=
  ⟨reconstructWilsonOPEClauseAt4D hbad haf r_base hr_base_pos opeBasis offScalarIdentityC
        wilsonC logPower ampBound hWilsonC_power_log_bound remConst hOPE_remainder⟩
