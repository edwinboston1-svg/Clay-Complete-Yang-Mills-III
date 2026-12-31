/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D

/-!
# Known answers `K1`–`K7` for `Aperanton.MultiChannelContinuumDischarges4D`

Written 2026-11-22 against the module's compiled statements (the set of 2026-11-21 named
namespaces and signatures that do not exist and never compiled).

1. `K1` (`k1_su2_cellRefl0_signs`): on the concrete carrier `su2GaugeCarrier`, the time reflection
   of a cell changes the pseudoscalar observable by the factor `-1` and the stress observable
   `(0, 1)` by `(-1) * 1` (`hypercubeTag_cellRefl0_exact`).
2. `K2` (`k2_su2_centered_monomial`): on `su2GaugeCarrier`, with the monomial constant set to `2`,
   the observable of a plaquette monomial is `2` times the product of the factors centred by
   `ymExpect4D` (`canonicalCenteredRenormTower4D_factorization`).
3. `K3` (`k3_bridge_uniqueness_ext_and_stress00`): the three continuum statements
   `eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero`, `ext_of_mixedState_inner_eq`,
   `stress00_nonzero_of_trace_anomaly`.
4. `K4` (`k4_mesh_massGap_at_three`): `mcOffDiag_hasMassGap_of_mesh_limit` at the gap `3` and the
   mesh `1 / 2`.
5. `K5` (`k5_wickConjMat2_entry_and_mul`): an entry of `wickConjMat2` and its product law.
6. `K6` (`k6_stress_lorentz_law_at_zero_one`): the Lorentz law of the stress component `(0, 1)`
   with `Λ.mat` (`pseudoscalar_stress_curvQuad_lorentz_of_wick_so4`).
7. `K7` (`k7_trace_anomaly_from_lattice_limit`): the trace identity with the coefficient `-z_tr`,
   from the lattice limit `hLat_mix` (`quantum_trace_anomaly_of_renorm`).

The controls `Forged1`–`Forged4` repeat `K7`, `K1`, `K6` and `K3` with one bent piece each.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelContinuumDischarges4DProbe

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
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.MultiChannelContinuumDischarges4D

/-- **K1:** the reflection signs of the pseudoscalar and of the stress component `(0, 1)` on
    `su2GaugeCarrier`. -/
theorem k1_su2_cellRefl0_signs
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (Z_lat β_lat : ℕ → ℝ) (P : CurvatureRenormTower4D) (m : ℕ)
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → SU2Group) :
    latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D .pseudoscalar0mp) m (cellRefl0 x) U =
      (-1 : ℝ) * latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D .pseudoscalar0mp) m x (reflLinkConfig0 U) ∧
    latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D (.stress2pp 0 1)) m (cellRefl0 x) U =
      ((-1 : ℝ) * 1) * latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat
        (fun j : ℕ ↦ rescaledCubeField su2GaugeCarrier (Z_lat j) (β_lat j) (cube4 (N_lat j))) P
        (embedTag4D (.stress2pp 0 1)) m x (reflLinkConfig0 U) := by
  obtain ⟨_, hps, hst⟩ := hypercubeTag_cellRefl0_exact su2GaugeCarrier su2GaugeCarrier.rep
    N_lat Z_lat β_lat P m x U
  have h01 := hst 0 1
  rw [ite_eq_left rfl, ite_eq_right (by decide)] at h01
  exact ⟨hps, h01⟩

/-- **K2:** a plaquette monomial observable on `su2GaugeCarrier`, with the monomial constant `2`,
    is `2` times the product of the factors centred by `ymExpect4D`. -/
theorem k2_su2_centered_monomial
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ)
    (w : DisplacedPlaqMonomial4D) (m : ℕ)
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → SU2Group) :
    have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
    latticeChannelObs4D su2GaugeCarrier su2GaugeCarrier.rep N_lat φ_0pp
        (canonicalCenteredRenormTower4D SU2Group su2GaugeCarrier su2GaugeCarrier.rep N_lat hN_pos
          β_lat (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ 1) (fun _ ↦ one_pos)
          (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ _ ↦ one_pos)
          (fun _ _ _ _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
          (fun _ _ ↦ 2) (fun _ _ ↦ two_pos) (fun _ _ ↦ 1) (fun _ _ ↦ one_pos)
          (fun _ _ ↦ 1) (fun _ _ ↦ one_pos))
        (embedPoly4D w) m x U =
      2 * (w.map fun item ↦
        singlePlaqObs su2GaugeCarrier.wilsonPlaq item x U -
          ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (singlePlaqObs su2GaugeCarrier.wilsonPlaq item x)).prod := by
  obtain ⟨hmono, _, _⟩ := canonicalCenteredRenormTower4D_factorization SU2Group su2GaugeCarrier
    su2GaugeCarrier.rep N_lat hN_pos β_lat φ_0pp
    (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ _ ↦ one_pos)
    (fun _ _ _ _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
    (fun _ _ ↦ 2) (fun _ _ ↦ two_pos) (fun _ _ ↦ 1) (fun _ _ ↦ one_pos)
    (fun _ _ ↦ 1) (fun _ _ ↦ one_pos)
  exact hmono w m x U

/-- **K3:** uniqueness across the Schwinger bridge, extensionality of the mixed states, and a
    nonzero stress component under a nonzero trace coefficient. -/
theorem k3_bridge_uniqueness_ext_and_stress00
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
    {c_trace_anom : ℝ} (hc_ne : c_trace_anom ≠ 0)
    (hTrace : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f)
    {m : ℕ} {H : (Fin m → Fin 4 → ℂ) → ℂ}
    (hH_holo : DifferentiableOn ℂ H (ForwardTubeSet m))
    (hH_int : ∀ (F : OffDiagSchwartzSubmodule (m + 1)) {τ₀ : ℝ}, 0 < τ₀ →
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, τ₀ ≤ x j.succ 0 - x j.castSucc 0) →
      (∫ x : SpacetimeN (m + 1), F.1 x * H (wickDiff m x)) = 0)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m)
    {u v : jw1.H_full}
    (huv : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx) (F : SchwartzMap (SpacetimeN r) ℂ),
      ⟪jw1.mixedState r αs F, u⟫_ℂ = ⟪jw1.mixedState r αs F, v⟫_ℂ) :
    H ζ = 0 ∧ u = v ∧
    ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
  ⟨eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH_holo hH_int ζ hζ,
    ext_of_mixedState_inner_eq jw1 huv,
    stress00_nonzero_of_trace_anomaly jw1 hc_ne hTrace⟩

/-- **K4:** the mesh limit gives the gap `3` from decay at the rate `3` along the mesh `1 / 2`. -/
theorem k4_mesh_massGap_at_three
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ} (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (S_seq : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦ S_seq m n αs F) atTop (𝓝 (S_mix n αs F)))
    (K : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (hgapE : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ e : ℕ → ℝ,
      Tendsto κ atTop (𝓝 (K x)) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq m) θ_sign x (mcShiftLin ((n : ℝ) * (1 / 2)) x) -
            (mcForm (S_seq m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ m * Real.exp (-3 * ((n : ℝ) * (1 / 2))) + e m) :
    Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) 3 :=
  mcOffDiag_hasMassGap_of_mesh_limit (Δ := 3) (δ := 1 / 2) hmc_os S_seq hconv
    (by norm_num) (by norm_num) K hgapE

/-- **K5:** an entry of `wickConjMat2`, and its product law. -/
theorem k5_wickConjMat2_entry_and_mul (A B : ComplexSO4) (α β μ ν : Fin 4) :
    wickConjMat2 A (α, β) (μ, ν) = wickConjMat A α μ * wickConjMat A β ν ∧
    wickConjMat2 (A * B) = wickConjMat2 A * wickConjMat2 B :=
  ⟨rfl, map_mul wickConjMat2 A B⟩

/-- **K6:** the Lorentz law of the stress component `(0, 1)`, with `Λ.mat`. -/
theorem k6_stress_lorentz_law_at_zero_one
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hPseudo_so4 : ∀ (m : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
      tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp)
          (wickDiff m (o4EquivN (m + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
        tubeFn_mixed m (fun _ ↦ embedTag4D .pseudoscalar0mp) (wickDiff m x))
    (hStress_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ μ ν : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4,
              wickConjMat2 (embedSO4Real R) p (μ, ν) *
                tubeFn_mixed n (Fin.cons (embedTag4D (.stress2pp p.1 p.2)) γs) (wickDiff n x))
    (hCurv_so4 : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
      (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
      ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (n + 1)),
        (∀ j : Fin n, 0 < x j.succ 0 - x j.castSucc 0) →
        (∀ j : Fin n, 0 < (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.succ 0 -
            (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x) j.castSucc 0) →
        ∀ i j k l : Fin 4,
          tubeFn_mixed n (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
              (wickDiff n (o4EquivN (n + 1) ⟨R⁻¹.1, R⁻¹.2.1⟩ x)) =
            ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              wickConjMat4 (embedSO4Real R) p (i, j, k, l) *
                tubeFn_mixed n
                  (Fin.cons (embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) γs)
                  (wickDiff n x))
    (Λ : ProperOrthochronousLorentz4) (F₁ : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (0 + 1)
        (Fin.cons (embedTag4D (.stress2pp 0 1)) Fin.elim0) (schwartzLorentzN (0 + 1) Λ F₁) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ.mat α 0 : ℂ) * (Λ.mat β 1 : ℂ) *
          boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (0 + 1)
            (Fin.cons (embedTag4D (.stress2pp α β)) Fin.elim0) F₁ :=
  (pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn_mixed hHolo hPoly hPseudo_so4 hStress_so4 hCurv_so4).2.1
    0 Fin.elim0 (fun i ↦ Fin.elim0 i) 0 1 Λ F₁

/-- **K7:** the trace identity with the coefficient `-z_tr`, from the lattice limit `hLat_mix`. -/
theorem k7_trace_anomaly_from_lattice_limit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_0pp_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ m : ℕ, P.c_trace_sub m = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto P.Z_trace_mix atTop (𝓝 z_tr))
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly))
    (f : SchwartzMap Spacetime4 ℂ) :
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
          (embedTag4D (.stress2pp μ μ)) f) =
      ((-z_tr : ℝ) : ℂ) •
        mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
          (embedTag4D .scalar0pp) f := by
  obtain ⟨_, htrace⟩ := quantum_trace_anomaly_of_renorm C R_aux N_lat a_lat β_lat φ_0pp
    hφ_0pp_cont P hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn_mixed
    hHolo hPoly hBridge hpos_W
  exact htrace f

end Aperanton.MultiChannelContinuumDischarges4DProbe
