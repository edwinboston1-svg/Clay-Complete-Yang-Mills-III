/-
  Aperanton/RescaledScheduleGroundedBridge4D.lean -- ΚΛΙΜΑΞ (`RescaledScheduleGroundedBridge`):
    a deterministic scale (`Z_lat : ℕ → ℝ`, aimed at `Z_m = c_R⁻¹ a_m^{-4}`) and a parallel bridge
    to `GroundedYangMills4DCore G L` and `GroundedYangMills4D G L` (`Option 1.2` on `hoffB`).

  Serves:
    `DOCS/III-OS-RESCALED-SCHEDULE-GROUNDED-BRIDGE-4D-PREREGISTRATION.md`
    (rows `RS1`–`RS4`) and `P0.4` of
    `DOCS/III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-PREREGISTRATION.md`.

  Relation to `YM Record §5.1` (`hoffB`, `hrot`, `hUrsell4_lb`):
    1. Leaves `OSBorchersPositivityAndWightmanTarget4D.groundedYangMills4D_of_meshSchedule`
       (`selfNorm`) untouched, so no landed weld breaks;
    2. Defines the deterministically rescaled centered 24-face cube field
         `rescaledCubeField C Z β N :=
            aff Z (fieldMean C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq))
              (plaqCubeCellField C.wilsonPlaq)`
       and its Schwinger family `rescaledCubeFam`, so that `latVar` is in no denominator of
       `hoffB`, `hrot`, `MeshContraction` or `hUrsell4_lb`;
    3. Proves `MeshContraction` (`RS2`) with no `latVar` hypothesis, and the existence of
       doublings `k ≥ K₀` by `ColdScheduleGap4D.exists_doublings` (`CG2`) for any deterministic
       scale `Z_lat : ℕ → ℝ` independent of `k`;
    4. Proves the parallel Statement `R` (`groundedYangMills4D_of_rescaledSchedule`, `RS3`):
       a CONDITIONAL statement, whose hypotheses are `hoffB`, `hrot`, `MeshContraction`,
       `hUrsell4_lb` and the short-distance lower bound
       `∃ v₀ > 0, ∀ᶠ m in atTop, v₀ ≤ (Z_lat m)^2 * latVar_m`; the last one discharges
       `hPos_variance` and `onePoint_laplace_schwartz_excited`.  The unused binders (`hZ_pos`,
       `hf_im`) are removed;
    5. Defines `canonicalCubeScale c_R a_lat m := c_R⁻¹ * (a_lat m)⁻¹ ^ 4` (`RS4`), proves scalar
       algebra about it (`canonicalCubeScale_pos_and_scaling_algebra`), and specializes
       Statement `R` to `canonicalCubeScale c_R a_lat`
       (`groundedYangMills4D_of_canonicalSchedule`).  No correlator of the lattice is proved to
       obey `κ_phys * (a_lat m)^8` in `RS4`; that law is not proved here.

  Scope (Clay spec §105, law 51):
    no external continuum or cone wrapper structure; `(UNB)`, `hoffB`, `hrot`, `hUrsell4_lb` and
    the four-dimensional continuum Yang–Mills mass gap are NOT proved here.
    No proof hole, no custom postulate, no kernel-bypass evaluator.
-/
import Aperanton.OSBorchersPositivityAndWightmanTarget4D
import Aperanton.ColdCubeVarianceFloor4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

set_option linter.style.header false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Aperanton.RescaledScheduleGroundedBridge4D

open Filter Set Topology MeasureTheory Matrix
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.ColdScheduleGap4D Aperanton.CubeFieldWindow4D
open Aperanton.LatticeChainForm4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSWightmanWeld4D Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D

noncomputable section

/-! ## Section 1 (`RS1`): the deterministically rescaled centered cube field, its lattice
symmetries and the scaling of its variance -/

section RescaledFieldLaws

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Deterministically rescaled centered 24-face cube cell field
    `Z * (plaqCubeCellField C.wilsonPlaq x U - E_β[plaqCubeCellField])`, with no division by
    `latVar`. -/
def rescaledCubeField {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Site4D N → (Link4D N → G) → ℝ :=
  aff Z (fieldMean C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq))
    (plaqCubeCellField C.wilsonPlaq)

/-- Off-diagonal lattice Schwinger functional family of `rescaledCubeField` at rung `m`. -/
def rescaledCubeFam {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ) :
    ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))

omit [T2Space G] [SecondCountableTopology G] in
private lemma rescaledCubeField_congr {d : ℕ} {C : CompactNonAbelianGaugeCarrier G d}
    {Z β : ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {x : Site4D N} {U V : Link4D N → G}
    (h : plaqCubeCellField C.wilsonPlaq x U = plaqCubeCellField C.wilsonPlaq x V) :
    rescaledCubeField C Z β N x U = rescaledCubeField C Z β N x V := by
  unfold rescaledCubeField aff
  rw [h]

/-- **RS1a (`carrier_cube_rescaled_laws_and_variance`):**
    1. `rescaledCubeField C Z β (cube4 L)` satisfies gauge invariance, torus shift covariance,
       radius-1 locality, continuity, cell reflection covariance, and 24-axis `ofPerm` invariance;
    2. Its 1-point Schwinger pairing on `oneOffDiag` vanishes identically at every `(Z, β, L, a)`;
    3. Its reflected variance `latVar` equals
       `Z ^ 2 * latVar ... (plaqCubeCellField C.wilsonPlaq) ...`. -/
theorem carrier_cube_rescaled_laws_and_variance
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (Z β a : ℝ) (L : ℕ) [NeZero L]
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (∀ (x : Site4D (cube4 L)) (g : Site4D (cube4 L) → G) (U : Link4D (cube4 L) → G),
      rescaledCubeField C Z β (cube4 L) x
          (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        rescaledCubeField C Z β (cube4 L) x U) ∧
    (∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      rescaledCubeField C Z β (cube4 L) (x + v) (shiftConfig v U) =
        rescaledCubeField C Z β (cube4 L) x U) ∧
    (∀ (x : Site4D (cube4 L)) (U V : Link4D (cube4 L) → G),
      (∀ e : Link4D (cube4 L), SiteNear4D (cube4 L) 1 x e.1 → U e = V e) →
      rescaledCubeField C Z β (cube4 L) x U = rescaledCubeField C Z β (cube4 L) x V) ∧
    (∀ x : Site4D (cube4 L), Continuous (rescaledCubeField C Z β (cube4 L) x)) ∧
    (∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      rescaledCubeField C Z β (cube4 L) (cellRefl0 x) U =
        rescaledCubeField C Z β (cube4 L) x (reflLinkConfig0 U)) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      rescaledCubeField C Z β (cube4 L)
          (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) =
        rescaledCubeField C Z β (cube4 L) x U) ∧
    latticeSchwinger C.wilsonPlaq β (cube4 L) a (rescaledCubeField C Z β (cube4 L)) 1
        (oneOffDiag R hR f hf_bdd).1 = 0 ∧
    latVar C.wilsonPlaq β (cube4 L) a (rescaledCubeField C Z β (cube4 L))
        R hR t₀ ht₀ f hf_bdd hf_pos =
      Z ^ 2 * latVar C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos := by
  have hs := C.continuous_wilsonPlaq
  have hcont_cube : ∀ x : Site4D (cube4 L), Continuous (plaqCubeCellField C.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_cube : ∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      plaqCubeCellField C.wilsonPlaq (x + v) (shiftConfig v U) =
        plaqCubeCellField C.wilsonPlaq x U :=
    fun x v U ↦ plaqCubeCellField_shift C.wilsonPlaq x v U
  refine ⟨fun x g U ↦ rescaledCubeField_congr (plaqCubeCellField_gauge_inv C x g U),
    fun x v U ↦ cov_aff _ _ hcov_cube x v U,
    fun x U V h ↦ rescaledCubeField_congr (plaqCubeCellField_local C.wilsonPlaq x U V h),
    fun x ↦ cont_aff _ _ hcont_cube x,
    fun x U ↦ readsCell_aff _ _ (fun y W ↦
      plaqCubeCellField_cellRefl0 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv y W) x U,
    fun σ x U ↦ aff_ofPerm_invariant σ _ _ (plaqCubeCellField C.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_ofPerm σ C.wilsonPlaq C.wilsonPlaq_inv z W) x U,
    ?_, ?_⟩
  · unfold rescaledCubeField
    rw [latticeSchwinger_one_eq β a (cov_aff _ _ hcov_cube) R hR f hf_bdd,
      fieldMean_aff hs β _ _ hcont_cube, sub_self, mul_zero, Complex.ofReal_zero, mul_zero]
  · unfold rescaledCubeField
    exact latVar_aff hs β a Z _ hcont_cube hcov_cube R hR t₀ ht₀ f hf_bdd hf_pos

/-- **RS1b (`rescaled_limit_variance_floor`):**
    If `∀ᶠ m in atTop, v₀ ≤ (Z_lat m)^2 * latVar_m` (`0 < v₀`), then along any convergent
    subsequence `ν`, `S 1 (oneOffDiag ...) = 0` and
    `v₀ ≤ (S 2 (reflPairOffDiag ...)).re - ‖S 1 (oneOffDiag ...)‖^2`
    (hence `0 < ...`, discharging `hPos_variance`). -/
theorem rescaled_limit_variance_floor
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (rescaledCubeField C (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        n F.1) atTop (𝓝 (S n F))) :
    S 1 (oneOffDiag R hR f hf_bdd) = 0 ∧
      v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 ∧
      0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := by
  have hone : ∀ m : ℕ, latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) 1
      (oneOffDiag R hR f hf_bdd).1 = 0 := fun m ↦
    (carrier_cube_rescaled_laws_and_variance C (Z_lat m) (β_lat m) (a_lat m) (N_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.1
  have hS1 : S 1 (oneOffDiag R hR f hf_bdd) = 0 :=
    tendsto_nhds_unique (hconv 1 (oneOffDiag R hR f hf_bdd))
      (tendsto_const_nhds.congr fun k ↦ (hone (ν k)).symm)
  have hre_tendsto : Tendsto (fun k : ℕ ↦
      (latticeSchwinger C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (rescaledCubeField C (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re)
      atTop (𝓝 (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) :=
    (Complex.continuous_re.tendsto _).comp (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))
  have hev_re : ∀ᶠ k : ℕ in atTop,
      v₀ ≤ (latticeSchwinger C.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (rescaledCubeField C (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re := by
    filter_upwards [hν.tendsto_atTop.eventually hv_floor] with k hk
    have hvar_eq := (carrier_cube_rescaled_laws_and_variance C (Z_lat (ν k)) (β_lat (ν k))
      (a_lat (ν k)) (N_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.2
    conv_lhs at hvar_eq => unfold latVar
    rw [hone (ν k), norm_zero, zero_pow (by decide), sub_zero] at hvar_eq
    linarith
  have hS2_ge : v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re :=
    ge_of_tendsto hre_tendsto hev_re
  have hdiff_ge : v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := by
    rw [hS1, norm_zero, zero_pow (by decide), sub_zero]
    exact hS2_ge
  exact ⟨hS1, hdiff_ge, hv₀.trans_le hdiff_ge⟩

end RescaledFieldLaws

/-! ## Section 2 (`RS2`): `MeshContraction` with no `latVar`, and the doublings for a
deterministic `Z_lat` -/

section RescaledMeshContraction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **RS2a (`rescaled_cube_meshContraction_of_cold`):**
    `MeshContraction` for `rescaledCubeFam C N_lat a_lat β_lat Z_lat` at the rate
    `Real.log (20 / 17) / ℓ` and the mesh `δ`, from cold boxes
    `swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80` (a hypothesis) and
    `(17 / 20)^(2^(k m)) * |Z_lat m|^p → 0` (`∀ p : ℕ`); no hypothesis on `latVar`. -/
theorem rescaled_cube_meshContraction_of_cold
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (Z_lat : ℕ → ℝ)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ,
      Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0)) :
    MeshContraction (rescaledCubeFam C N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ) δ := by
  intro x n
  obtain ⟨R₁, t₁, hR₁, ht₁, hbd⟩ := exists_chain_bounds x
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ P ∈ x.support, |x P| * ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ∑ P ∈ x.support, P.r := ⟨_, rfl⟩
  refine ⟨fun m ↦ 12 * (B * (1 + |Z_lat m|) ^ n₁) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k m), ?_, ?_⟩
  · have h := (tendsto_one_add_pow_mul hdecay (2 * n₁) 0).const_mul (12 * B ^ 2)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have e1 := pow_mul' (1 + |Z_lat m|) 2 n₁
    rw [pow_zero, mul_one, e1]
    ring
  · have hE1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ t₁ := ha_zero.eventually (eventually_le_nhds ht₁)
    have hE2 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 := ha_zero.eventually (eventually_le_nhds one_pos)
    have hE3 : ∀ᶠ m : ℕ in atTop,
        2 * (2 * R₁ + 4 + (n : ℝ) * δ) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    filter_upwards [hE1, hE2, hE3] with m h1 h2 h3
    obtain ⟨q, hq⟩ := hmesh m
    have ha := ha_pos m
    have : NeZero (2 ^ k m * N₀ m) := ⟨(Nat.mul_pos (Nat.two_pow_pos (k m)) (hN₀ m)).ne'⟩
    have hT : (n : ℝ) * δ = a_lat m * ((n * q : ℕ) : ℝ) := by
      rw [hq]; push_cast; ring
    let κ : ℝ := fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (plaqCubeCellField C.wilsonPlaq)
    have hS : rescaledCubeFam C N_lat a_lat β_lat Z_lat m =
        latS C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * N₀ m))) (a_lat m)
          (aff (Z_lat m) κ (plaqCubeCellField C.wilsonPlaq)) := by
      have h0 : rescaledCubeFam C N_lat a_lat β_lat Z_lat m =
          latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (aff (Z_lat m) κ (plaqCubeCellField C.wilsonPlaq)) := rfl
      exact h0.trans (latS_congr_sides C.wilsonPlaq (β_lat m) (congrArg cube4 (hNlat m))
        (a_lat m) (Z_lat m) κ)
    have hroom : 2 * R₁ + 4 * a_lat m + ((n * q : ℕ) : ℝ) * a_lat m ≤
        ((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m := by
      have hNc : (N_lat m : ℝ) = 2 * ((2 ^ k m * N₀ m : ℕ) : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (hNlat m)
      rw [hNc, hT] at h3
      nlinarith [h3, h2, ha]
    obtain ⟨hD0, hmain⟩ := cube_rung_contraction C (hβ m) (hN₀ m) (hcold m) (k m)
      (2 ^ k m * N₀ m) rfl ha (Z_lat m) κ x hR₁ hbd (n * q) h1 hroom
    have hκabs : |κ| ≤ 1 := abs_fieldMean_cube_le C (β_lat m) (cube4 (N_lat m))
    have hcabs : |Z_lat m| ≤ 1 + |Z_lat m| := by linarith
    have hK := winConst_le d (abs_nonneg (Z_lat m)) hcabs hκabs x
    rw [← hB, ← hn₁] at hK
    have hrate := rate_le_exp (hN₀ m) ha (hℓ m) (n * q)
    rw [hS, hT]
    exact rung_to_mesh hD0 hmain hrate (winConst_nonneg d (Z_lat m) κ x) hK (by positivity)

/-- **RS2b (`exists_rescaled_doublings`):**
    Because `Z_lat : ℕ → ℝ` is deterministic (independent of `k : ℕ → ℕ`),
    `ColdScheduleGap4D.exists_doublings` produces `K₀ : ℕ → ℕ` such that every doubling schedule
    `k ≥ K₀` satisfies `Tendsto k atTop atTop` and
    `∀ p : ℕ, (17 / 20)^(2^(k m)) * |Z_lat m|^p → 0`. -/
theorem exists_rescaled_doublings (Z_lat : ℕ → ℝ) :
    ∃ K₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ k m) →
      Tendsto k atTop atTop ∧
      ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0) := by
  let V : ℕ → ℝ := fun m ↦ (1 + |Z_lat m|)⁻¹
  have hV_pos : ∀ m : ℕ, 0 < V m := fun m ↦ inv_pos.mpr (by linarith [abs_nonneg (Z_lat m)])
  have hV_le1 : ∀ m : ℕ, V m ≤ 1 := fun m ↦
    inv_le_one_of_one_le₀ (by linarith [abs_nonneg (Z_lat m)])
  obtain ⟨K₀, hK₀⟩ := exists_doublings hV_pos
  refine ⟨K₀, fun k hk ↦ ⟨(hK₀ k hk).2, fun p ↦ ?_⟩⟩
  have hdec := decay_of_floor
    (fun m ↦ by positivity : ∀ m : ℕ, 0 ≤ (17 / 20 : ℝ) ^ (2 ^ k m))
    hV_pos hV_le1 (fun _ ↦ le_rfl) (hK₀ k hk).1 p
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hdec
  have hZ_le : |Z_lat m| ≤ (V m)⁻¹ := by
    dsimp only [V]
    rw [inv_inv]
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hZ_le p) (by positivity)

/-- **RS2c (`simple_rescaled_cube_meshContraction_lastCold`):**
    Along `lastColdScheduleOf G L M` (`M > 0`, `a_lat m = ℓ / rungN M m`), for ANY deterministic
    `Z_lat : ℕ → ℝ` (in particular `canonicalCubeScale`), there exists `K₀ : ℕ → ℕ` such that for
    every `k ≥ K₀`, `MeshContraction (rescaledCubeFam ...)` holds on that schedule, with no input
    on `latVar`. -/
theorem simple_rescaled_cube_meshContraction_lastCold
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (Z_lat : ℕ → ℝ) :
    ∃ K₀ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₀ m ≤ k m) →
      ∀ (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ),
        (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m)) →
        (∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ)) →
        MeshContraction
          (rescaledCubeFam L.carrier N_lat a_lat (lastColdScheduleOf G L M) Z_lat)
          (Real.log (20 / 17) / ℓ) ℓ := by
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings Z_lat
  refine ⟨K₀, fun k hk N_lat _ a_lat hNlat ha ↦ ?_⟩
  obtain ⟨hk_top, hdecay⟩ := hK₀ k hk
  have hN₀ : ∀ m : ℕ, 0 < rungN M m := fun m ↦ rungN_pos hM m
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]; exact boxSpacing_pos hℓ (hN₀ m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) :=
    (boxSpacing_tendsto ℓ (Aperanton.UnboundedCold.tendsto_rungN hM)).congr fun m ↦ (ha m).symm
  have hIR := boxIR hℓ hN₀ hk_top hNlat ha
  have hside : ∀ m : ℕ, (rungN M m : ℝ) * a_lat m ≤ ℓ := fun m ↦ by
    rw [ha m]; exact (boxSide_mul ℓ (hN₀ m)).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ = a_lat m * (q : ℝ) := fun m ↦
    ⟨rungN M m, by rw [ha m]; exact boxMesh ℓ (hN₀ m)⟩
  exact rescaled_cube_meshContraction_of_cold L.carrier N_lat a_lat ha_pos ha_zero hIR
    (lastColdScheduleOf G L M) (fun m ↦ lastColdOf_pos G L (hN₀ m)) Z_lat k
    (fun m ↦ rungN M m) hN₀ hNlat
    (fun m ↦ (lastColdOf_bar G L (hN₀ m)).le) hside hmesh hdecay

end RescaledMeshContraction

/-! ## Section 3 (`RS3`): Parallel Statement `R` (`groundedYangMills4D_of_rescaledSchedule`) -/

section RescaledContinuumBridge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **RS3a (`carrier_rescaled_cube_laws_gap_ball_mesh`):**
    Off-diagonal compactness, `O(4)` restoration, `EuclideanFields`, reality, and `OSHasMassGap`
    for `rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))` from `hoffB`, `hrot`,
    `MeshContraction`, and the short-distance variance floor
    `∀ᶠ m in atTop, v₀ ≤ (Z_lat m)^2 * latVar_m` (all four are hypotheses). -/
theorem carrier_rescaled_cube_laws_gap_ball_mesh
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (rescaledCubeFam C N_lat a_lat β_lat Z_lat) Δ δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (rescaledCubeField C (Z_lat (ν j)) (β_lat (ν j)) (cube4 (N_lat (ν j)))) r F.1)
            atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  have hρ : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m / 4) atTop atTop :=
    hIR.atTop_div_const (by norm_num)
  have hlaws_m := fun m ↦ carrier_cube_rescaled_laws_and_variance C (Z_lat m) (β_lat m) (a_lat m)
    (N_lat m) R hR t₀ ht₀ f hf_bdd hf_pos
  obtain ⟨ν, hν, S, hconv, hlaws⟩ := exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_pos
    ha_zero hIR β_lat C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
    (fun m ↦ rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (fun _ ↦ 1) hr
    (fun m y U V h ↦ (hlaws_m m).2.2.1 y U V h)
    (fun m y ↦ (hlaws_m m).2.2.2.1 y)
    (fun m y v U ↦ (hlaws_m m).2.1 y v U)
    (fun m y U ↦ (hlaws_m m).2.2.2.2.1 y U)
    (fun m ↦ (N_lat m : ℝ) * a_lat m / 4) hρ C₀ hC₀ hoffB
  have hS : OffDiagOSHyp S := hlaws.osHyp hC₀
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F :=
    continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat C.wilsonPlaq_conj C.wilsonPlaq_inv
      (fun m ↦ rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun m σ y U ↦ (hlaws_m m).2.2.2.2.2.1 σ y U)
      ν S hconv hS.l1 (fun n F ↦ (hrot n F).comp hν.tendsto_atTop)
  obtain ⟨_, _, hpv⟩ := rescaled_limit_variance_floor C N_lat a_lat β_lat Z_lat
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor hν S hconv
  have hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 :=
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩
  have hreal : ∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0 := fun r F hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) ν S hconv r F hF
  have hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ :=
    offDiag_hasMassGap_of_meshContraction hS
      (Sk := fun k ↦ rescaledCubeFam C N_lat a_lat β_lat Z_lat (ν k))
      (fun n F ↦ hconv n F) hΔ hδ (hgapV.comp hν)
  exact ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, hS, hgap⟩

/-- **RS3b (`groundedYangMills4D_of_rescaledSchedule` — Option 1.2 Parallel Statement `R`):**
    the continuum reconstruction for the deterministically rescaled lattice schedule
    (`Z_lat : ℕ → ℝ`).  A CONDITIONAL statement: `hv_floor`, `hoffB`, `hrot`, `MeshContraction`
    (`hgapV`) and `hUrsell4_lb` are hypotheses, and none of them is proved here.  No division by
    `latVar` occurs in them, and there is no `hCone` or wrapper structure. -/
theorem groundedYangMills4D_of_rescaledSchedule
    {L : IsCompactConnectedSimpleLieGroup G}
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
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖) :
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR
      β_lat Z_lat R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot hΔ hδ hgapV
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ := by
    convert hgap_S
  let φ_res : ∀ k : ℕ, Site4D (cube4 (N_lat (ν k))) → (Link4D (cube4 (N_lat (ν k))) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))
  have hN_pos_sub : ∀ k : ℕ, 0 < N_lat (ν k) :=
    fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k)))
  have hr_loc_sub : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat (ν k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero.comp hν.tendsto_atTop
  have hlaws_sub := fun k ↦ carrier_cube_rescaled_laws_and_variance L.carrier (Z_lat (ν k))
    (β_lat (ν k)) (a_lat (ν k)) (N_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos
  let core := groundedCore_of_offDiagLimit
    (fun k ↦ N_lat (ν k)) hN_pos_sub
    (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k)) (ha_zero.comp hν.tendsto_atTop)
    (hIR.comp hν.tendsto_atTop)
    (fun k ↦ β_lat (ν k)) (fun k ↦ hβ_pos (ν k)) (hβ_atTop.comp hν.tendsto_atTop)
    φ_res
    (fun k ↦ (hlaws_sub k).1)
    (fun k ↦ (hlaws_sub k).2.1)
    (fun _ ↦ 1) hr_loc_sub
    (fun k ↦ (hlaws_sub k).2.2.1)
    (fun k ↦ (hlaws_sub k).2.2.2.1)
    S hconv hC₀ hlaws ho4 hreal hEuc hgap_canon
  have hExc : ∃ ψ : core.H, ⟪core.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 :=
    onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuc.2.2.2.2.2.2.2
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  exact ⟨{ core with
    hPos_variance := hEuc.2.2.2.2.2.2.2
    hExcited_nonempty := hExc
    hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }⟩

end RescaledContinuumBridge

/-! ## Section 4 (`RS4`): the scale `c_R⁻¹ a_m^{-4}` against the scale `β_m a_m^{-4}`, and the
canonical specialization -/

section CanonicalScaleAlgebra

/-- The scale `c_R⁻¹ * (a_lat m)⁻¹ ^ 4`
    (with no factor `β_lat m`). -/
def canonicalCubeScale (c_R : ℝ) (a_lat : ℕ → ℝ) (m : ℕ) : ℝ :=
  c_R⁻¹ * (a_lat m)⁻¹ ^ 4

/-- **RS4 (`canonicalCubeScale_pos_and_scaling_algebra`): SCALAR ALGEBRA.**
    1. For `0 < c_R` and `∀ m, 0 < a_lat m`, `0 < canonicalCubeScale c_R a_lat m`;
    2. For ANY real `κ_phys`,
       `(canonicalCubeScale c_R a_lat m)^2 * (κ_phys * (a_lat m)^8) = c_R⁻¹ ^ 2 * κ_phys`
       identically;
    3. When `0 < κ_phys` and `Tendsto β_lat atTop atTop`, the sequence
       `(β_lat m * (a_lat m)⁻¹ ^ 4)^2 * (κ_phys * (a_lat m)^8) = κ_phys * (β_lat m)^2` tends to
       `+∞` and is under no bound `B : ℝ`.

    What it is not: a statement about a correlator of the lattice.  The law `κ_phys * (a_lat m)^8`
    is ASSUMED in the algebra above; that a two-point function of the Wilson measure obeys it is not
    proved here or anywhere in the library. -/
theorem canonicalCubeScale_pos_and_scaling_algebra
    {c_R : ℝ} (hcR : 0 < c_R) {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) :
    (∀ m : ℕ, 0 < canonicalCubeScale c_R a_lat m) ∧
    (∀ (κ_phys : ℝ) (m : ℕ),
      (canonicalCubeScale c_R a_lat m) ^ 2 * (κ_phys * (a_lat m) ^ 8) =
        c_R⁻¹ ^ 2 * κ_phys) ∧
    (∀ {κ_phys : ℝ}, 0 < κ_phys → ∀ {β_lat : ℕ → ℝ}, Tendsto β_lat atTop atTop →
      Tendsto (fun m : ℕ ↦ (β_lat m * (a_lat m)⁻¹ ^ 4) ^ 2 * (κ_phys * (a_lat m) ^ 8))
        atTop atTop ∧
      ∀ B : ℝ, ¬ ∀ᶠ m : ℕ in atTop,
        |(β_lat m * (a_lat m)⁻¹ ^ 4) ^ 2 * (κ_phys * (a_lat m) ^ 8)| ≤ B) := by
  refine ⟨fun m ↦ ?_, fun κ_phys m ↦ ?_, fun {κ_phys} hκ {β_lat} hβ ↦ ?_⟩
  · unfold canonicalCubeScale
    have ha := ha_pos m
    positivity
  · unfold canonicalCubeScale
    have hne : a_lat m ≠ 0 := (ha_pos m).ne'
    field_simp [hne]
  · have hsimp : (fun m : ℕ ↦ (β_lat m * (a_lat m)⁻¹ ^ 4) ^ 2 * (κ_phys * (a_lat m) ^ 8)) =
        fun m : ℕ ↦ κ_phys * (β_lat m) ^ 2 := by
      funext m
      have hne : a_lat m ≠ 0 := (ha_pos m).ne'
      field_simp [hne]
    have hsq_top : Tendsto (fun m : ℕ ↦ (β_lat m) ^ 2) atTop atTop := by
      have hm := Filter.Tendsto.atTop_mul_atTop₀ hβ hβ
      exact hm.congr fun m ↦ (sq (β_lat m)).symm
    have htop : Tendsto (fun m : ℕ ↦ κ_phys * (β_lat m) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hκ hsq_top
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rwa [hsimp]
    · have hgt : ∀ᶠ m : ℕ in atTop, max B 0 + 1 ≤ κ_phys * (β_lat m) ^ 2 :=
        htop.eventually_ge_atTop (max B 0 + 1)
      obtain ⟨m₀, hm₁, hm₂⟩ := (hB.and hgt).exists
      have hm₀_eq :
          (β_lat m₀ * (a_lat m₀)⁻¹ ^ 4) ^ 2 * (κ_phys * (a_lat m₀) ^ 8) =
          κ_phys * (β_lat m₀) ^ 2 := congrFun hsimp m₀
      have hnn : 0 ≤ κ_phys * (β_lat m₀) ^ 2 := by positivity
      rw [hm₀_eq, abs_of_nonneg hnn] at hm₁
      have hB_le : B ≤ max B 0 := le_max_left B 0
      linarith

/-- **RS4b (`groundedYangMills4D_of_canonicalSchedule`):**
    specializes `groundedYangMills4D_of_rescaledSchedule` to `canonicalCubeScale c_R a_lat`
    (`0 < c_R`), with the positivity of the scale from
    `canonicalCubeScale_pos_and_scaling_algebra`.  CONDITIONAL on the same hypotheses
    (`hv_floor`, `hoffB`, `hrot`, `hgapV`, `hUrsell4_lb`). -/
theorem groundedYangMills4D_of_canonicalSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {c_R : ℝ} (hcR : 0 < c_R)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (canonicalCubeScale c_R a_lat m) (β_lat m)
            (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale c_R a_lat m) (β_lat m)
              (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale c_R a_lat m) (β_lat m)
              (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat
      (canonicalCubeScale c_R a_lat)) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat
        (canonicalCubeScale c_R a_lat) m) T₀‖) :
    (∀ m : ℕ, 0 < canonicalCubeScale c_R a_lat m) ∧ Nonempty (GroundedYangMills4D G L) :=
  ⟨(canonicalCubeScale_pos_and_scaling_algebra hcR ha_pos).1,
    groundedYangMills4D_of_rescaledSchedule N_lat hN_even a_lat ha_pos ha_zero hIR
      β_lat hβ_pos hβ_atTop (canonicalCubeScale c_R a_lat) R hR t₀ ht₀ f hf_bdd hf_pos
      hv₀ hv_floor C₀ hC₀ hoffB hrot hΔ hδ hgapV T₀ hδ4 hUrsell4_lb⟩

end CanonicalScaleAlgebra

end

#print axioms carrier_cube_rescaled_laws_and_variance
#print axioms rescaled_limit_variance_floor
#print axioms rescaled_cube_meshContraction_of_cold
#print axioms exists_rescaled_doublings
#print axioms simple_rescaled_cube_meshContraction_lastCold
#print axioms carrier_rescaled_cube_laws_gap_ball_mesh
#print axioms groundedYangMills4D_of_rescaledSchedule
#print axioms canonicalCubeScale_pos_and_scaling_algebra
#print axioms groundedYangMills4D_of_canonicalSchedule

end Aperanton.RescaledScheduleGroundedBridge4D
