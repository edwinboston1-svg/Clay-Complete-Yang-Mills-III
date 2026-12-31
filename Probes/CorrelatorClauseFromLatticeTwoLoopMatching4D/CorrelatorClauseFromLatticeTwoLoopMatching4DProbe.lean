import Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

/-! # Probe of `CorrelatorClauseFromLatticeTwoLoopMatching4D`: known answers

Each example has a definite content; a changed definition or theorem of the module makes it fail. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates Aperanton.OffDiagL1
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

/-- K1: with the weight `r ^ 8 (log (1 / r)) ^ 2` and the model `twoPointRadialAF c_AF`, the
    matching is the library's hypothesis `hLat_af`, word for word. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (c_AF : ℝ) :
    LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
        (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2) (twoPointRadialAF c_AF) ↔
      (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
              twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) :=
  Iff.rfl

/-- K2: the two-loop model meets the hypothesis of `CLM2` with the difference `0`, and `CLM2`
    returns the two-loop law at its scale (the row `CAF4`, by a second road). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {c_AF Λ : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ) :
    CorrTwoLoopAsymptotic4D G L c_AF Λ (twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ) :=
  corrTwoLoopAsymptotic_of_weighted_twoLoop_match G L hc hΛ
    (by simp only [sub_self, mul_zero]; exact tendsto_const_nhds)

/-- K3: the clause of `CLM4` has the scale and the constant of its arguments, a vanishing
    one-point constant, and the library's radial two-point function of the limit. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂) :
    let J := correlatorAFClause_of_offDiag_lattice_twoLoopMatch L N_lat hN_pos a_lat ha_pos
      ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
      hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4
      hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hLat_af mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
    J.Λ_YM = Λ_YM ∧ J.c_AF = c_AF ∧ J.vac1 = 0 ∧
      J.twoPointRadial = twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- K4: at the scale `1` and the distance `e ^ (-e)` the two-loop logarithm is `e + κ`. -/
example (κ : ℝ) : twoLoopLog κ 1 (Real.exp (-Real.exp 1)) = Real.exp 1 + κ := by
  unfold twoLoopLog
  rw [one_mul, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.log_exp, mul_one]

/-- K5: the two-loop model at the group's ratio `51 / 121`, cut at the radius `e⁻¹ / Λ`, is
    continuous on `(0, ∞)` and equals the two-loop model near `0`. -/
example (c_AF : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ContinuousOn (twoLoopModelCut c_AF (51 / 121) Λ (Real.exp (-1) / Λ)) (Set.Ioi 0) ∧
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      twoLoopModelCut c_AF (51 / 121) Λ (Real.exp (-1) / Λ) r =
        twoLoopModelRadial c_AF (51 / 121) Λ r :=
  ⟨continuousOn_twoLoopModelCut c_AF (by norm_num) hΛ,
    twoLoopModelCut_eventuallyEq c_AF (51 / 121) Λ (div_pos (Real.exp_pos _) hΛ)⟩
