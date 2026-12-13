/-
  Aperanton/GroundedContinuumSynthesis4D.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Module 15:
    Constructive Continuum Synthesis Bridge into `ClayMillenniumSpec4D.GroundedYangMills4D G L`:
    1. `spectralConeBridge_and_ursell4_gives_groundedYangMills4D`: constructs an inhabitant of
       `GroundedYangMills4D G L` directly from a `SpectralConeBorchersBridge G L`, positive
       Wightman state variance (`excited_of_state_variance_pos`), and eventual non-vanishing
       `ursellCumulant4` along the lattice schedule (`ursellCumulant4_limit_nonzero_of_cauchy`);
    2. `GroundedContinuumScheduleHypotheses` & `groundedYangMills4D_of_continuumSchedule`:
       welds `OffDiagOSDatum.carrier_cube_euclideanFields_ball` (on `selfNorm` of the 384-symmetric
       24-face `plaqCubeCellField`), `ContinuumO4Restoration4D`, `OffDiagOSWightmanWeld4D`, and
       `SchwingerCauchyAndComputedMask4D` directly into `Nonempty (GroundedYangMills4D G L)`.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Law 51 Scope: Conditional on the explicit schedule/bridge hypotheses typed here; the raw 4D
  unconditional continuum Yang–Mills mass gap is not claimed without discharging those hypotheses.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.OffDiagOSWightmanWeld4D
import Aperanton.OffDiagCompactnessBall4D
import Aperanton.SchwingerCauchyAndComputedMask4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace Aperanton.GroundedContinuumSynthesis4D

open Filter Set Topology MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagOSWightmanWeld4D Aperanton.OffDiagOSDatum
open Aperanton.SchwingerCauchyAndComputedMask4D

noncomputable section

/-- **Direct Continuum Synthesis into `GroundedYangMills4D G L`
    (`spectralConeBridge_and_ursell4_gives_groundedYangMills4D`):**
    Combines `OffDiagOSWightmanWeld4D.groundedCore_of_spectralConeBridge` (`GroundedYangMills4DCore G L`),
    `B.hEuclid`'s positive connected variance (`hPos_variance`),
    `excited_of_state_variance_pos` (`hExcited_nonempty`), and
    `ursellCumulant4_limit_nonzero_of_cauchy` (`hUrsell4_ne_zero`) into a full inhabitant of
    `ClayMillenniumSpec4D.GroundedYangMills4D G L`! -/
def spectralConeBridge_and_ursell4_gives_groundedYangMills4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (B : SpectralConeBorchersBridge G L)
    {r₀ : ℕ} (F₀ : SchwartzMap (SpacetimeN r₀) ℂ)
    (hStateVar : 0 < ‖B.wightmanState r₀ F₀‖ ^ 2 -
      ‖⟪fiberVacuum B.fiber, B.wightmanState r₀ F₀⟫_ℂ‖ ^ 2)
    (T₀ : SeparatedTestQuadruple4D)
    {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              haveI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
              latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
                (B.a_lat m) (B.φ_lat m) n F.1
            map_add' := fun F₁ F₂ ↦ by
              letI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
              exact map_add
                (latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
                  (B.a_lat m) (B.φ_lat m) n) F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ by
              letI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
              exact map_smul
                (latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
                  (B.a_lat m) (B.φ_lat m) n) c F₁.1 })
        T₀‖) :
    GroundedYangMills4D G L :=
  let core := groundedCore_of_spectralConeBridge B
  let S_seq : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun m n ↦
    { toFun := fun F ↦
        haveI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
          (B.a_lat m) (B.φ_lat m) n F.1
      map_add' := fun F₁ F₂ ↦ by
        letI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
        exact map_add
          (latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
            (B.a_lat m) (B.φ_lat m) n) F₁.1 F₂.1
      map_smul' := fun c F₁ ↦ by
        letI : NeZero (B.N_lat m) := ⟨(B.hN_pos m).ne'⟩
        exact map_smul
          (latticeSchwinger L.carrier.wilsonPlaq (B.β_lat m) (cube4 (B.N_lat m))
            (B.a_lat m) (B.φ_lat m) n) c F₁.1 }
  have hExc : ∃ ψ : core.H, ⟪core.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 :=
    excited_of_state_variance_pos (fiberVacuum_norm B.fiber) hStateVar
  have hUrs : ursellCumulant4 B.schwinger T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy S_seq B.schwinger T₀ B.hLattice_origin hδ4 hUrsell_lb).2.2
  { core with
    hPos_variance := B.hEuclid.2.2.2.2.2.2.2
    hExcited_nonempty := hExc
    hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }

/-- Relativistic forward-tube & Borchers state data attached to an extracted Euclidean subsequence
    `(ν, S)` on `OffDiagSchwartzSubmodule`. -/
structure RelativisticConeWitnessFor
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (Δ : ℝ) (hΔ_pos : 0 < Δ) where
  fiber : MassShellFiber4D Δ
  cone : ∀ m : ℕ, TemperedConeKernel4D m
  hCone_lorentz : ∀ (m : ℕ) (Λ : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ},
    ζ ∈ ForwardTubeSet m → (cone m).tubeFn (lorentzTubeAct m Λ ζ) = (cone m).tubeFn ζ
  hTube_schwinger_bridge : ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * (cone m).tubeFn (wickDiff m x)
  hCone_locality : ∀ (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    coneWightman cone n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = coneWightman cone n F
  wightmanState : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] fiberHilbert fiber
  hState_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightmanState 0 F = F 0 • fiberVacuum fiber
  hState_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanState r)) : Set (fiberHilbert fiber))
  hState_poincare : ∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN r) ℂ),
    fiberUPoincare hΔ_pos.le fiber ⟨a, Λ⟩ (wightmanState r F) =
      wightmanState r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))
  hState_vacuum_inner : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
    ⟪fiberVacuum fiber, wightmanState r F⟫_ℂ = coneWightman cone r F
  hState_inner : ∀ (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪wightmanState r (schwartzProdOfCpt r R f hR hf),
      wightmanState s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      coneWightman cone (r + s)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  r₀ : ℕ
  F₀ : SchwartzMap (SpacetimeN r₀) ℂ
  hStateVar : 0 < ‖wightmanState r₀ F₀‖ ^ 2 - ‖⟪fiberVacuum fiber, wightmanState r₀ F₀⟫_ℂ‖ ^ 2

/-- **Full Multiscale Lattice-Schedule Hypotheses for `GroundedYangMills4D G L`
    (`GroundedContinuumScheduleHypotheses`):**
    Packages a growing-torus lattice schedule `(N_lat, a_lat, β_lat)` on `selfNorm` of the
    24-face hypercube plaquette field `plaqCubeCellField L.carrier.wilsonPlaq`, ball-interior
    off-diagonal `siteCorr` shell bounds, asymptotic `(3/5, 4/5)` rotation decay, relativistic
    cone continuation on the extracted subsequence, and eventual 4-point Ursell non-vanishing. -/
structure GroundedContinuumScheduleHypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  N_lat : ℕ → ℕ
  [neZeroN : ∀ m : ℕ, NeZero (N_lat m)]
  hN_even : ∀ m : ℕ, Even (N_lat m)
  a_lat : ℕ → ℝ
  ha_pos : ∀ m : ℕ, 0 < a_lat m
  ha_zero : Tendsto a_lat atTop (𝓝 0)
  hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop
  β_lat : ℕ → ℝ
  hβ_pos : ∀ m : ℕ, 0 < β_lat m
  hβ_atTop : Tendsto β_lat atTop atTop
  R : ℝ
  hR : 0 < R
  t₀ : ℝ
  ht₀ : 0 < t₀
  f : SchwartzMap Spacetime4 ℂ
  hf_im : ∀ v : Spacetime4, (f v).im = 0
  hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0
  hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos
  C₀ : ℝ
  hC₀ : 1 ≤ C₀
  hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
        C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))
  hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
    Tendsto (fun m : ℕ ↦
      latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k
          (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
      atTop (𝓝 0)
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hCone : ∀ S : (∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    RelativisticConeWitnessFor S Δ hΔ_pos
  T₀ : SeparatedTestQuadruple4D
  δ4 : ℝ
  hδ4 : 0 < δ4
  hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
    δ4 ≤ ‖ursellCumulant4
      (fun n : ℕ ↦
        { toFun := fun F : OffDiagSchwartzSubmodule n ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1
          map_add' := fun F₁ F₂ ↦ map_add _ F₁.1 F₂.1
          map_smul' := fun c F₁ ↦ map_smul _ c F₁.1 })
      T₀‖

/-- **End-to-End Continuum Synthesis Theorem (`groundedYangMills4D_of_continuumSchedule`):**
    Extracts a convergent off-diagonal subsequence `(ν, S)` of `selfNorm` of `plaqCubeCellField`
    via `carrier_cube_euclideanFields_ball`, restores full `O(4)` invariance, transfers `hPos_variance`
    and `hUrsell4_ne_zero`, and inhabits `ClayMillenniumSpec4D.GroundedYangMills4D G L`! -/
theorem groundedYangMills4D_of_continuumSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (H : GroundedContinuumScheduleHypotheses G L) :
    Nonempty (GroundedYangMills4D G L) := by
  letI : ∀ m : ℕ, NeZero (H.N_lat m) := H.neZeroN
  obtain ⟨ν, hν, S, hconv, hEuc, _⟩ :=
    carrier_cube_euclideanFields_ball L.carrier H.N_lat H.hN_even H.a_lat H.ha_pos H.ha_zero
      H.hIR H.β_lat H.R H.hR H.t₀ H.ht₀ H.f H.hf_im H.hf_bdd H.hf_pos H.hV H.C₀ H.hC₀
      H.hoffB H.hrot
  let W := H.hCone S hEuc
  let φ_norm : ∀ k : ℕ, Site4D (cube4 (H.N_lat (ν k))) → (Link4D (cube4 (H.N_lat (ν k))) → G) → ℝ :=
    fun k ↦ selfNorm L.carrier.wilsonPlaq (H.β_lat (ν k)) (cube4 (H.N_lat (ν k))) (H.a_lat (ν k))
      (plaqCubeCellField L.carrier.wilsonPlaq) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos
  have hN_pos_sub : ∀ k : ℕ, 0 < H.N_lat (ν k) :=
    fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (H.N_lat (ν k)))
  have hr_loc_sub : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * H.a_lat (ν k)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ ↦ H.a_lat (ν k)) atTop (𝓝 0) := H.ha_zero.comp hν.tendsto_atTop
    simpa only [Nat.cast_one, one_mul] using hc
  let B : SpectralConeBorchersBridge G L :=
    { N_lat := fun k ↦ H.N_lat (ν k)
      hN_pos := hN_pos_sub
      a_lat := fun k ↦ H.a_lat (ν k)
      ha_pos := fun k ↦ H.ha_pos (ν k)
      ha_tendsto_zero := H.ha_zero.comp hν.tendsto_atTop
      hIR_tendsto_atTop := H.hIR.comp hν.tendsto_atTop
      β_lat := fun k ↦ H.β_lat (ν k)
      hβ_pos := fun k ↦ H.hβ_pos (ν k)
      hβ_tendsto_atTop := H.hβ_atTop.comp hν.tendsto_atTop
      φ_lat := φ_norm
      hφ_gauge_inv := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (H.β_lat (ν k)) (cube4 (H.N_lat (ν k)))
          (H.a_lat (ν k)) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos).1
      hφ_shift_cov := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (H.β_lat (ν k)) (cube4 (H.N_lat (ν k)))
          (H.a_lat (ν k)) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos).2.1
      r_loc := fun _ ↦ 1
      hr_loc_tendsto_zero := hr_loc_sub
      hφ_local := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (H.β_lat (ν k)) (cube4 (H.N_lat (ν k)))
          (H.a_lat (ν k)) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos).2.2.1
      hφ_cont := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (H.β_lat (ν k)) (cube4 (H.N_lat (ν k)))
          (H.a_lat (ν k)) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos).2.2.2
      schwinger := S
      hLattice_origin := hconv
      C_OS := H.C₀ * (2 ^ 16 * Real.pi ^ 4)
      q_OS := 8
      hEuclid := hEuc
      Δ := H.Δ
      hΔ_pos := H.hΔ_pos
      fiber := W.fiber
      cone := W.cone
      hCone_lorentz := W.hCone_lorentz
      hTube_schwinger_bridge := W.hTube_schwinger_bridge
      hCone_locality := W.hCone_locality
      wightmanState := W.wightmanState
      hState_zero := W.hState_zero
      hState_dense := W.hState_dense
      hState_poincare := W.hState_poincare
      hState_vacuum_inner := W.hState_vacuum_inner
      hState_inner := W.hState_inner }
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      H.δ4 ≤ ‖ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              haveI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              latticeSchwinger L.carrier.wilsonPlaq (B.β_lat k) (cube4 (B.N_lat k))
                (B.a_lat k) (B.φ_lat k) n F.1
            map_add' := fun F₁ F₂ ↦ by
              letI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              exact map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ by
              letI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              exact map_smul _ c F₁.1 })
        H.T₀‖ :=
    hν.tendsto_atTop.eventually H.hUrsell4_lb
  exact ⟨spectralConeBridge_and_ursell4_gives_groundedYangMills4D B W.F₀ W.hStateVar
    H.T₀ H.hδ4 hUrs_ev⟩

end

end Aperanton.GroundedContinuumSynthesis4D
