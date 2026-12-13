/-
  Aperanton/OSReconstructionAndJost4D.lean — Blueprint Module 6:
    Osterwalder–Schrader II (1975) Linear-Growth Tempered Reconstruction (`BP-W0` rows `BP-E1`..`BP-E7`,
    `BP-W1`), Clay Spec `CS-K55` (Whole-Poincaré Strong Continuity on `P_+^↑`), Clay Spec `CS-K56`
    (Scalar Borchers Field Operators `Phi_op` on the Core Span Domain), Clay Spec `CS-K57'`
    (Fredenhagen Equal-Time Exponential Clustering from Spectral Gap + Spacelike Locality),
    Full `TriedSolution5` & `TriedSolution6` Salvage, and 2-Step Bargmann–Hall–Wightman / Jost
    Analyticity for `n`-Point Spacelike Locality (`BP-W3`).

  Serves: `DOCS/III-OS-RECONSTRUCTION-CAUCHY-JOST-4D-PREREGISTRATION.md` (landed FIRST at `136bb67b52`).

  Nomenclature Disambiguation (Peer-Audit Candor, `BP-*` vs `CS-*`):
    - `BP-W0` (`BP-E1`..`BP-E7`), `BP-W1`, `BP-W3` denote the pasted-blueprint Osterwalder–Schrader II
      reconstruction and 2-step BHW/Jost locality items, strictly distinct from Clay Spec `CS-W0`
      (`ClaySpec §56 TubeWall S` rows `CS-E1`..`CS-E7`, which remain parked at seat `iii-5e` and are
      NOT claimed discharged here).
    - `CS-K55`, `CS-K56`, `CS-K57'` denote the genuine Clay Spec §67.3 / §76.3 rows on
      `GroundedYangMills4DCore G L` (whole-Poincaré strong continuity of `U_poincare`, scalar Borchers
      field operators `Phi_op` with adjoint / covariance / locality on `BorchersDomain Q`, and
      equal-time exponential clustering from spectral gap + spacelike locality).
    - Existing kernel modules (`OSRealTimeReconstruction`, `ClaySpecVacuumUnique4D`,
      `ClaySpecMeanCluster4D`, `ClaySpecTubeFieldsFree4D`, `OSBoostForwardCone4D`,
      `SpatialForwardTubeUnsmear4D`, `TemperedDistributionConeBridge4D`,
      `OffDiagOSWightmanWeld4D`, `ClaySpecCouplingAnalytic4D`, `OneStepInterval4D`,
      `OneStepAbelianControl4D`, `UniqueCauchyLimitAndFlow4D`) are imported and welded directly
      rather than duplicated.

  Honest Scope Boundary (Law 29 & Law 51):
    All functional-analytic, spectral, complex-analytic, geometric, and reconstruction theorems in
    this module are classical mathematical physics (`W = 0`) proved unconditionally from
    `[propext, Classical.choice, Quot.sound]`. In Section 5 (`BP-W3`), the Bargmann–Hall–Wightman
    single-valued `L_+(ℂ)`-invariant holomorphic extension `T_ext` on `ExtendedTubeSet m` is stated
    explicitly as a hypothesis of Step 1 / Step 2 while the complete 2-directional Jost Real-Point
    Theorem, openness of real Jost tuples, `-I_4 ∈ L_+(ℂ)` continuous path, multivariate polydisk
    identity theorem, Jost PCT reversal, and all three two-sided controls are proved unconditionally.
    No term of `GroundedYangMills4D G L` is claimed unconditionally for any non-abelian gauge group.
-/
import Aperanton.UniqueCauchyLimitAndFlow4D
import Aperanton.SpatialForwardTubeUnsmear4D
import Aperanton.OSBoostForwardCone4D
import Aperanton.TemperedDistributionConeBridge4D
import Aperanton.OffDiagOSWightmanWeld4D
import Aperanton.ClaySpecVacuumUnique4D
import Aperanton.ClaySpecMeanCluster4D
import Aperanton.ClaySpecTubeFieldsFree4D
import Aperanton.OSRealTimeReconstruction
import Aperanton.ClaySpecCouplingAnalytic4D
import Aperanton.OneStepInterval4D
import Aperanton.SecondMomentColdBand4D
import Aperanton.OneStepAbelianControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap NNReal

namespace Aperanton.OSReconstructionAndJost4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecZeroPropagation4D Aperanton.ClaySpecCouplingAnalytic4D
open Aperanton.Klitys Aperanton.OneStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SecondMomentColdBand4D
open Aperanton.LorentzForwardTube4D Aperanton.TemperedDistributionConeBridge4D
open Aperanton.OffDiagOSWightmanWeld4D
open Aperanton.OSBoostForwardCone4D Aperanton.SpatialForwardTubeUnsmear4D
open Aperanton.ClaySpecVacuumUnique4D Aperanton.ClaySpecMeanCluster4D
open Aperanton.ClaySpecTubeFieldsFree4D Aperanton.UniqueCauchyLimitAndFlow4D

noncomputable section

/-! ## Section 1. `BP-E1` & `BP-W1`: OS II (1975) Linear-Growth Tempered Bounds & Laplace–Fourier Holomorphy
    (pasted-blueprint labels `BP-E1` & `BP-W1`, distinct from `ClaySpec §56 TubeWall` rows `CS-W0/CS-E1`) -/

/-- **OS II (1975) Linear-Growth Condition (`SatisfiesOSLinearGrowth`):**
    Osterwalder–Schrader `(E0')` off-diagonal Schwartz temperedness with order `q * (n + 1)`
    linear in `n`, matching `GroundedYangMills4DCore.hSchwinger_tempered` verbatim. -/
def SatisfiesOSLinearGrowth (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (C : ℝ) (q : ℕ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
    IsOffDiagWithSep n δ R F.1 →
    ‖S n F‖ ≤
      C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
        (Finset.Iic (q * (n + 1), q * (n + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F.1

/-- Every `GroundedYangMills4DCore G L` satisfies `SatisfiesOSLinearGrowth Q.schwinger Q.C_OS Q.q_OS`. -/
theorem core_satisfies_os_linear_growth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) :
    SatisfiesOSLinearGrowth Q.schwinger Q.C_OS Q.q_OS :=
  ⟨Q.hC_OS_pos, Q.hSchwinger_tempered⟩

/-- Direct weld from Module 5 (`StepI3ContinuumInput4D` / `OffDiagLimitLaws C₀ S`) to OS II
    linear growth `SatisfiesOSLinearGrowth S (C₀ * (2 ^ 16 * π ^ 4)) 8`, plus `BP-K56` global
    Hahn–Banach tempered distribution extension at every order `n` and fixed off-diagonal shell! -/
theorem offDiagLimitLaws_satisfies_os_linear_growth
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : Aperanton.OffDiagOSDatum.OffDiagLimitLaws C₀ S) :
    SatisfiesOSLinearGrowth S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 := by
  have hC_pos : 0 < C₀ * (2 ^ 16 * Real.pi ^ 4) := by
    have h0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  exact ⟨hC_pos, fun n δ R F hsep ↦ hlaws.tempered n δ R F hsep⟩

/-- **Direct Module 5 → Module 6 Weld (`stepI3_unique_limit_satisfies_os_linear_growth`):**
    Every `I : StepI3ContinuumInput4D G L` (Blueprint Module 5) produces a UNIQUE continuum
    Schwinger limit `S_cont` satisfying OS II linear-growth temperedness (`SatisfiesOSLinearGrowth`,
    `BP-E1` / `BP-W1`), full continuous `SO(4)` rotational invariance (`BP-K55`), and non-Gaussianity
    (`ursellCumulant4 S_cont I.T_quad ≠ 0`)! -/
theorem stepI3_unique_limit_satisfies_os_linear_growth
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (I : StepI3ContinuumInput4D G L) :
    ∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
      (∀ n F, Tendsto (fun m : ℕ ↦
        haveI : NeZero (I.N_lat m) := ⟨(I.hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (I.β_lat m) (cube4 (I.N_lat m))
          (I.a_lat m) (I.φ_lat m) n F.1) atTop (𝓝 (S_cont n F))) ∧
      SatisfiesOSLinearGrowth S_cont (I.C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
      (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S_cont n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S_cont n F) ∧
      ursellCumulant4 S_cont I.T_quad ≠ 0 := by
  obtain ⟨S_cont, ⟨hconv, hlaws, _, hso4, hurs⟩, _⟩ :=
    stepI3ContinuumInput_gives_unique_o4_gapped_limit I
  refine ⟨S_cont, ⟨hconv, offDiagLimitLaws_satisfies_os_linear_growth I.hC₀ hlaws, hso4, hurs⟩, ?_⟩
  intro S' hS'
  funext n; ext F
  exact tendsto_nhds_unique (hS'.1 n F) (hconv n F)

/-- **Forward-Tube Contraction & Tempered Boundary Value Weld (`os_BP_W1_cone_kernel_tempered_weld`):**
    Unites `SpatialForwardTubeUnsmear4D.euclidForwardTube_massGap_norm_le` (mass-gap holomorphic
    contraction `≤ exp(-Δ (Re ζ₀ - ‖Im ζ⃗‖₂))` on `EuclidForwardTube4D`) with
    `TemperedDistributionConeBridge4D.SignedComplexConeKernel4D.tube_wightman_boundary` (tempered
    distribution boundary value in Mathlib's `TemperedDistribution (SpacetimeN (m + 1)) ℂ`). -/
theorem os_BP_W1_cone_kernel_tempered_weld {m : ℕ} (K : SignedComplexConeKernel4D m)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {ζ : Fin 4 → ℂ} {p : Spacetime4}
    (hζ : spatialImNorm (fun k ↦ ζ k.succ) ≤ (ζ 0).re)
    (hp : p ∈ PositiveMassShell4D Δ) :
    ‖Complex.exp (euclidTubePhase ζ p)‖ ≤
      Real.exp (-Δ * ((ζ 0).re - spatialImNorm (fun k ↦ ζ k.succ))) ∧
    (∀ (η : Spacetime4), η ∈ ForwardCone4D →
      ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
        Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * K.complexTubeFn (minkowskiTubeDiff m η ε x))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (K.wightman F))) :=
  ⟨(euclidForwardTube_massGap_norm_le hΔ hζ hp).1,
   fun η hη F ↦ K.tube_wightman_boundary η hη F⟩

/-! ### Salvaged Laplace–Fourier Integrability, Holomorphy, & Bochner Positivity (`TriedSolution5` Part 1) -/

/-- Automatic integrability of the complex Laplace kernel `E ↦ Complex.exp (-z * E)` on `[0, ∞)`
    against any finite Borel measure `μ` for every `z` in the closed right half plane `0 ≤ z.re`. -/
theorem integrableOn_cexp_neg_mul_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : 0 ≤ z.re) :
    IntegrableOn (fun E : ℝ ↦ Complex.exp (-z * (E : ℂ))) (Set.Ici 0) μ := by
  have hcont : Continuous (fun E : ℝ ↦ Complex.exp (-z * (E : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
  rw [Complex.norm_exp]
  have hre : (-z * (E : ℂ)).re = -z.re * E := by simp [Complex.mul_re]
  rw [hre, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hE

/-- Automatic integrability of the oscillatory Fourier kernel `E ↦ Complex.exp (-I * t * E)` on all
    of `ℝ` against any finite Borel measure `ν` (`‖exp(-I * t * E)‖ = 1`). -/
theorem integrable_cexp_neg_I_mul (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun E : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ))) ν := by
  have hcont : Continuous (fun E : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun E ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (t : ℂ) * (E : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

private lemma dirac_apply_of_mem {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (ha : a ∈ s) :
    Measure.dirac a s = 1 := by
  rw [Measure.dirac_apply' a hs]
  simp [ha]

private lemma dirac_apply_of_not_mem {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (ha : a ∉ s) :
    Measure.dirac a s = 0 := by
  rw [Measure.dirac_apply' a hs]
  simp [ha]

private lemma dirac_restrict_of_mem {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (ha : a ∈ s) :
    (Measure.dirac a).restrict s = Measure.dirac a := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.dirac_apply' a (ht.inter hs), Measure.dirac_apply' a ht]
  by_cases hat : a ∈ t
  · simp [hat, ha]
  · simp [hat]

private lemma dirac_restrict_of_not_mem {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (ha : a ∉ s) :
    (Measure.dirac a).restrict s = 0 := by
  ext t ht
  have hnot : a ∉ t ∩ s := fun h ↦ ha h.2
  rw [Measure.restrict_apply ht, Measure.dirac_apply' a (ht.inter hs), Measure.coe_zero,
    Pi.zero_apply]
  simp [hnot]

/-- Full spectral measure `ν_ψ := ENNReal.ofReal (‖⟪Ω, ψ⟫_ℂ‖ ^ 2) • Measure.dirac 0 + μ_⊥`
    combining the vacuum zero-energy atom with the excited-sector measure `μ_⊥`. -/
def fullSpectralMeasure {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (Ω ψ : ℋ) (μ_perp : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (‖⟪Ω, ψ⟫_ℂ‖ ^ 2) • Measure.dirac 0 + μ_perp

instance instIsFiniteMeasureFullSpectralMeasure
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (Ω ψ : ℋ) (μ_perp : Measure ℝ) [IsFiniteMeasure μ_perp] :
    IsFiniteMeasure (fullSpectralMeasure Ω ψ μ_perp) where
  measure_univ_lt_top := by
    simp only [fullSpectralMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ 0), mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, measure_lt_top μ_perp Set.univ⟩

/-- Holomorphic right-half-plane Laplace continuation
    `F(z) = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ∫_{E ∈ [0, ∞)} Complex.exp (-z * E) ∂μ_⊥`. -/
def laplaceContinuation {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (Ω ψ : ℋ) (μ_perp : Measure ℝ) (z : ℂ) : ℂ :=
  ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ∫ E in Set.Ici (0 : ℝ), Complex.exp (-z * (E : ℂ)) ∂μ_perp

/-- Vacuum orthogonality `⟪Ω, P_⊥ ψ⟫_ℂ = 0` and Pythagorean norm split
    `‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ‖P_⊥ ψ‖ ^ 2` for `‖Ω‖ = 1` and `P_⊥ ψ = ψ - ⟪Ω, ψ⟫_ℂ • Ω`. -/
theorem projPerp_orth_and_pythagoras {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {Ω : ℋ} (hΩ : ‖Ω‖ = 1) {P_perp : ℋ →L[ℂ] ℋ}
    (hP : ∀ φ : ℋ, P_perp φ = φ - ⟪Ω, φ⟫_ℂ • Ω) (ψ : ℋ) :
    ⟪Ω, P_perp ψ⟫_ℂ = 0 ∧ ‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ‖P_perp ψ‖ ^ 2 := by
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
  have horth : ⟪Ω, P_perp ψ⟫_ℂ = 0 := by
    rw [hP ψ, inner_sub_right, inner_smul_right, hΩ_inner, mul_one, sub_self]
  refine ⟨horth, ?_⟩
  have hdecomp : ψ = ⟪Ω, ψ⟫_ℂ • Ω + P_perp ψ := by
    rw [hP ψ]
    abel
  have horth_smul : ⟪⟪Ω, ψ⟫_ℂ • Ω, P_perp ψ⟫_ℂ = 0 := by
    rw [inner_smul_left, horth, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_smul
  rw [← hdecomp, norm_smul, hΩ, mul_one] at hpyth
  linarith

/-- Continuity of `z ↦ ∫_{E ∈ [0, ∞)} Complex.exp (-z * E) ∂μ` on `{z : ℂ | 0 ≤ z.re}` for any
    finite Borel measure `μ`, proved by dominated convergence with uniform bound `1`. -/
theorem continuousOn_laplace_integral_closed_rhp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContinuousOn (fun z : ℂ ↦ ∫ E in Set.Ici (0 : ℝ), Complex.exp (-z * (E : ℂ)) ∂μ)
      {z : ℂ | 0 ≤ z.re} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · intro z
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    rw [Complex.norm_exp]
    have hre : (-(z : ℂ) * (E : ℂ)).re = -(z : ℂ).re * E := by simp [Complex.mul_re]
    rw [hre, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr z.2) hE
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with E _
    exact (Complex.continuous_exp.comp
      (continuous_subtype_val.neg.mul continuous_const))

/-- Complex differentiability (holomorphy) of `z ↦ ∫_{E ∈ [0, ∞)} Complex.exp (-z * E) ∂μ`
    on the open right half plane `{z : ℂ | 0 < z.re}` for any finite Borel measure `μ`. -/
theorem differentiableOn_laplace_integral_open_rhp (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ E in Set.Ici (0 : ℝ), Complex.exp (-z * (E : ℂ)) ∂μ)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  have hball_re : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre_diff : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlow : -(z.re - z₀.re) ≤ |z.re - z₀.re| := neg_le_abs _
    dsimp only [δ] at hz ⊢
    linarith
  have hderiv_pt : ∀ E : ℝ, ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (E : ℂ)))
        (-(E : ℂ) * Complex.exp (-z * (E : ℂ))) z := by
    intro E z
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * (E : ℂ)) (-(E : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (E : ℂ))
    simpa [mul_comm] using hlin.cexp
  have hd_le : ∀ E ∈ Set.Ici (0 : ℝ), ∀ z ∈ Metric.ball z₀ δ,
      ‖-(E : ℂ) * Complex.exp (-z * (E : ℂ))‖ ≤ 1 / δ := by
    intro E hE z hz
    have hE0 : 0 ≤ E := hE
    have hz_δ : δ ≤ z.re := hball_re z hz
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hE0, Complex.norm_exp]
    have hre : (-z * (E : ℂ)).re = -z.re * E := by simp [Complex.mul_re]
    rw [hre]
    have hexp_mono : Real.exp (-z.re * E) ≤ Real.exp (-δ * E) := by
      rw [Real.exp_le_exp]
      nlinarith
    have hlin_exp : δ * E ≤ Real.exp (δ * E) := by
      have h1 := Real.add_one_le_exp (δ * E)
      linarith
    have hprod_le : (δ * E) * Real.exp (-δ * E) ≤ 1 := by
      calc (δ * E) * Real.exp (-δ * E)
          ≤ Real.exp (δ * E) * Real.exp (-δ * E) :=
            mul_le_mul_of_nonneg_right hlin_exp (Real.exp_pos _).le
        _ = Real.exp (δ * E + -δ * E) := by rw [← Real.exp_add]
        _ = 1 := by simp
    rw [le_div_iff₀ hδ]
    calc E * Real.exp (-z.re * E) * δ
        ≤ E * Real.exp (-δ * E) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono hE0) hδ.le
      _ = (δ * E) * Real.exp (-δ * E) := by ring
      _ ≤ 1 := hprod_le
  have hhasDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict (Set.Ici 0))
    (F := fun (z : ℂ) (E : ℝ) ↦ Complex.exp (-z * (E : ℂ)))
    (F' := fun (z : ℂ) (E : ℝ) ↦ -(E : ℂ) * Complex.exp (-z * (E : ℂ)))
    (x₀ := z₀) (s := Metric.ball z₀ δ) (bound := fun _ ↦ 1 / δ)
    (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun z ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (integrableOn_cexp_neg_mul_Ici μ hz₀.le)
    ((Continuous.neg Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE z hz
      exact hd_le E hE z hz)
    (integrable_const (1 / δ))
    (Filter.Eventually.of_forall fun E z _ ↦ hderiv_pt E z)).2
  exact hhasDeriv.differentiableAt.differentiableWithinAt

/-- Holomorphy on `{z : ℂ | 0 < z.re}` and continuity on `{z : ℂ | 0 ≤ z.re}` of
    `laplaceContinuation Ω ψ μ_perp`. -/
theorem laplaceContinuation_holomorphic_and_continuous
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (Ω ψ : ℋ) (μ_perp : Measure ℝ) [IsFiniteMeasure μ_perp] :
    DifferentiableOn ℂ (laplaceContinuation Ω ψ μ_perp) {z : ℂ | 0 < z.re} ∧
    ContinuousOn (laplaceContinuation Ω ψ μ_perp) {z : ℂ | 0 ≤ z.re} := by
  unfold laplaceContinuation
  exact ⟨(differentiableOn_const _).add (differentiableOn_laplace_integral_open_rhp μ_perp),
    continuousOn_const.add (continuousOn_laplace_integral_closed_rhp μ_perp)⟩

/-- Bochner positive-definiteness of any real-time function represented as the Fourier transform
    of a finite positive Borel measure `ν` on `ℝ` (`BP-W2` Minkowski positivity). -/
theorem fourier_measure_posDef (ν : Measure ℝ) [IsFiniteMeasure ν]
    (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ) :
    0 ≤ (∑ p : Fin m, ∑ q : Fin m,
      conj (ξ p) * ξ q *
        ∫ E : ℝ, Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ)) ∂ν).re := by
  have hterm : ∀ p q : Fin m,
      conj (ξ p) * ξ q *
          (∫ E : ℝ, Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ)) ∂ν) =
        ∫ E : ℝ, conj (ξ p) * ξ q *
          Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ)) ∂ν :=
    fun p q ↦ (integral_const_mul _ _).symm
  simp_rw [hterm]
  have hint_pq : ∀ p q : Fin m,
      Integrable (fun E : ℝ ↦
        conj (ξ p) * ξ q *
          Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ))) ν :=
    fun p q ↦ (integrable_cexp_neg_I_mul ν (s p - s q)).const_mul _
  have hsum_inner : ∀ p : Fin m,
      (∑ q : Fin m, ∫ E : ℝ, conj (ξ p) * ξ q *
        Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ)) ∂ν) =
      ∫ E : ℝ, ∑ q : Fin m, conj (ξ p) * ξ q *
        Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ)) ∂ν :=
    fun p ↦ (integral_finsetSum Finset.univ fun q _ ↦ hint_pq p q).symm
  simp_rw [hsum_inner]
  rw [← integral_finsetSum Finset.univ (fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q)]
  have hint_sum : Integrable (fun E : ℝ ↦
      ∑ p : Fin m, ∑ q : Fin m,
        conj (ξ p) * ξ q *
          Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ))) ν :=
    integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q
  have hre := Complex.reCLM.integral_comp_comm hint_sum
  change 0 ≤ Complex.reCLM _
  rw [← hre]
  refine integral_nonneg fun E ↦ ?_
  set w : Fin m → ℂ := fun p ↦ ξ p * Complex.exp (Complex.I * (s p : ℂ) * (E : ℂ))
  have hpt : (∑ p : Fin m, ∑ q : Fin m,
      conj (ξ p) * ξ q *
        Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ))) =
      conj (∑ p : Fin m, w p) * (∑ q : Fin m, w q) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [w]
    rw [map_mul, ← Complex.exp_conj]
    have hconj_arg : conj (Complex.I * (s p : ℂ) * (E : ℂ)) =
        -Complex.I * (s p : ℂ) * (E : ℂ) := by simp
    rw [hconj_arg]
    calc conj (ξ p) * ξ q * Complex.exp (-Complex.I * ((s p - s q : ℝ) : ℂ) * (E : ℂ))
        = conj (ξ p) * ξ q *
            Complex.exp ((-Complex.I * (s p : ℂ) * (E : ℂ)) +
              (Complex.I * (s q : ℂ) * (E : ℂ))) := by
          congr 2; push_cast; ring
      _ = (conj (ξ p) * Complex.exp (-Complex.I * (s p : ℂ) * (E : ℂ))) *
            (ξ q * Complex.exp (Complex.I * (s q : ℂ) * (E : ℂ))) := by
          rw [Complex.exp_add]; ring
  change 0 ≤ Complex.re _
  rw [hpt, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _


/-! ## Section 2. `BP-E2` & Clay Spec `CS-K55`: Whole-Poincaré Strong Continuity of `U_poincare` on `P_+^↑`
    (`CS-K55` = `ClaySpec §67.3 K55` whole-group continuity of `Q.U_poincare` on `PoincareProper4D`) -/

/-- Natural matrix-induced topology on `ProperOrthochronousLorentz4 = SO⁺(1, 3)` via `Λ ↦ Λ.mat`. -/
instance instTopologicalSpaceProperOrthochronousLorentz4 :
    TopologicalSpace ProperOrthochronousLorentz4 :=
  TopologicalSpace.induced (fun Λ : ProperOrthochronousLorentz4 ↦ Λ.mat) inferInstance

/-- Natural product-induced topology on `PoincareProper4D = ℝ^4 ⋊ SO⁺(1, 3)` via `g ↦ (g.a, g.Λ)`. -/
instance instTopologicalSpacePoincareProper4D : TopologicalSpace PoincareProper4D :=
  TopologicalSpace.induced (fun g : PoincareProper4D ↦ (g.a, g.Λ)) inferInstance

lemma continuous_lorentz_mat :
    Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ Λ.mat) :=
  continuous_induced_dom

lemma continuous_lorentz_invMat :
    Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ Λ.invMat) := by
  have heq : (fun Λ : ProperOrthochronousLorentz4 ↦ Λ.invMat) =
      fun Λ ↦ minkowskiEta4 * Λ.mat.transpose * minkowskiEta4 := by
    funext Λ
    have h1 : minkowskiEta4 * (Λ.mat.transpose * minkowskiEta4 * Λ.mat) =
        minkowskiEta4 * minkowskiEta4 := congrArg (minkowskiEta4 * ·) Λ.hmetric
    have heta2 : minkowskiEta4 * minkowskiEta4 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [minkowskiEta4, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [heta2, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h1
    have h2 : (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) * Λ.mat * Λ.invMat =
        1 * Λ.invMat := congrArg (· * Λ.invMat) h1
    rw [Matrix.mul_assoc, Λ.hmul_inv, Matrix.mul_one, Matrix.one_mul] at h2
    exact h2.symm
  rw [heq]
  have htr : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M.transpose) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp (continuous_apply j)
  exact (continuous_const.mul (htr.comp continuous_lorentz_mat)).mul continuous_const

lemma continuous_lorentz_inv :
    Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ Λ⁻¹) := by
  rw [continuous_induced_rng]
  exact continuous_lorentz_invMat

lemma continuous_poincare_a : Continuous (fun g : PoincareProper4D ↦ g.a) :=
  continuous_fst.comp (continuous_induced_dom :
    Continuous (fun g : PoincareProper4D ↦ (g.a, g.Λ)))

lemma continuous_poincare_Λ : Continuous (fun g : PoincareProper4D ↦ g.Λ) :=
  continuous_snd.comp (continuous_induced_dom :
    Continuous (fun g : PoincareProper4D ↦ (g.a, g.Λ)))

/-- **3ε Dense-Span Strong Continuity Lemma for Unitary Representations
    (`unitary_rep_continuous_of_dense_span`):**
    If `U : G → (ℋ →L[ℂ] ℋ)` is a family of unitary operators on a complex Hilbert space `ℋ`
    such that `g ↦ U g v` is continuous for every vector `v` in a subset `S ⊆ ℋ` whose `ℂ`-linear
    span is dense in `ℋ`, then `g ↦ U g ψ` is continuous for EVERY `ψ : ℋ`! -/
theorem unitary_rep_continuous_of_dense_span
    {G : Type*} [TopologicalSpace G]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (U : G → (ℋ →L[ℂ] ℋ))
    (hunit : ∀ (g : G) (ψ : ℋ), ‖U g ψ‖ = ‖ψ‖)
    {S : Set ℋ} (hdense : Dense (Submodule.span ℂ S : Set ℋ))
    (hcontS : ∀ v ∈ S, Continuous (fun g : G ↦ U g v))
    (ψ : ℋ) :
    Continuous (fun g : G ↦ U g ψ) := by
  have hcontSpan : ∀ u ∈ Submodule.span ℂ S, Continuous (fun g : G ↦ U g u) := by
    intro u hu
    refine Submodule.span_induction (p := fun x _ ↦ Continuous (fun g : G ↦ U g x))
      (fun v hv ↦ hcontS v hv) ?_ ?_ ?_ hu
    · simp only [map_zero]
      exact continuous_const
    · intro x y _ _ hx hy
      simp only [map_add]
      exact hx.add hy
    · intro c x _ hx
      simp only [map_smul]
      exact continuous_const.smul hx
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu_span, hu_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense ψ) (ε / 3) (by linarith)
  have hcont_u := (continuous_iff_continuousAt.mp (hcontSpan u hu_span)) g₀
  have hnhd : ∀ᶠ g in 𝓝 g₀, dist (U g u) (U g₀ u) < ε / 3 :=
    (Metric.tendsto_nhds.mp hcont_u) (ε / 3) (by linarith)
  filter_upwards [hnhd] with g hg
  rw [dist_eq_norm] at hu_dist hg ⊢
  have htri : ‖U g ψ - U g₀ ψ‖ ≤
      ‖U g (ψ - u)‖ + ‖U g u - U g₀ u‖ + ‖U g₀ (u - ψ)‖ := by
    have heq : U g ψ - U g₀ ψ =
        (U g (ψ - u) + (U g u - U g₀ u)) + U g₀ (u - ψ) := by
      simp only [map_sub]
      abel
    rw [heq]
    linarith [norm_add_le (U g (ψ - u) + (U g u - U g₀ u)) (U g₀ (u - ψ)),
      norm_add_le (U g (ψ - u)) (U g u - U g₀ u)]
  have h1 : ‖U g (ψ - u)‖ = ‖ψ - u‖ := hunit g (ψ - u)
  have h2 : ‖U g₀ (u - ψ)‖ = ‖ψ - u‖ := by
    rw [hunit g₀ (u - ψ), norm_sub_rev]
  linarith

private def lorentzCLM (r : ℕ) (Λ : ProperOrthochronousLorentz4) :
    SpacetimeN r →L[ℝ] SpacetimeN r :=
  (lorentzEquivN r Λ : SpacetimeN r →L[ℝ] SpacetimeN r)

private lemma continuous_lorentzCLM (r : ℕ) :
    Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ lorentzCLM r Λ) := by
  have hbound : ∀ (Λ₁ Λ₂ : ProperOrthochronousLorentz4),
      ‖lorentzCLM r Λ₁ - lorentzCLM r Λ₂‖ ≤
        ∑ μ : Fin 4, ∑ ν : Fin 4, |Λ₁.mat μ ν - Λ₂.mat μ ν| := by
    intro Λ₁ Λ₂
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x))]
    intro k
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x))]
    intro μ
    change ‖((Λ₁.mat.mulVec (x k) μ) - (Λ₂.mat.mulVec (x k) μ))‖ ≤ _
    have hdiff : Λ₁.mat.mulVec (x k) μ - Λ₂.mat.mulVec (x k) μ =
        ∑ ν : Fin 4, (Λ₁.mat μ ν - Λ₂.mat μ ν) * x k ν := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff, Real.norm_eq_abs]
    have h1 : |∑ ν : Fin 4, (Λ₁.mat μ ν - Λ₂.mat μ ν) * x k ν| ≤
        ∑ ν : Fin 4, |Λ₁.mat μ ν - Λ₂.mat μ ν| * ‖x‖ := by
      calc |∑ ν : Fin 4, (Λ₁.mat μ ν - Λ₂.mat μ ν) * x k ν|
          ≤ ∑ ν : Fin 4, |(Λ₁.mat μ ν - Λ₂.mat μ ν) * x k ν| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ν : Fin 4, |Λ₁.mat μ ν - Λ₂.mat μ ν| * |x k ν| := by simp_rw [abs_mul]
        _ ≤ ∑ ν : Fin 4, |Λ₁.mat μ ν - Λ₂.mat μ ν| * ‖x‖ := by
            refine Finset.sum_le_sum fun ν _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hxk : ‖x k ν‖ ≤ ‖x k‖ := norm_le_pi_norm (x k) ν
            have hx : ‖x k‖ ≤ ‖x‖ := norm_le_pi_norm x k
            simpa [Real.norm_eq_abs] using hxk.trans hx
    have h2 : ∑ ν : Fin 4, |Λ₁.mat μ ν - Λ₂.mat μ ν| ≤
        ∑ μ' : Fin 4, ∑ ν : Fin 4, |Λ₁.mat μ' ν - Λ₂.mat μ' ν| :=
      Finset.single_le_sum (f := fun μ' : Fin 4 ↦ ∑ ν : Fin 4, |Λ₁.mat μ' ν - Λ₂.mat μ' ν|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ μ)
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  rw [continuous_iff_continuousAt]
  intro Λ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsum_cont : Continuous (fun Λ : ProperOrthochronousLorentz4 ↦
      ∑ μ : Fin 4, ∑ ν : Fin 4, |Λ.mat μ ν - Λ₀.mat μ ν|) :=
    continuous_finsetSum _ fun μ _ ↦ continuous_finsetSum _ fun ν _ ↦
      ((((continuous_apply ν).comp ((continuous_apply μ).comp continuous_lorentz_mat)).sub
        continuous_const).abs)
  have h0 : (∑ μ : Fin 4, ∑ ν : Fin 4, |Λ₀.mat μ ν - Λ₀.mat μ ν|) < ε := by
    simpa using hε
  filter_upwards [(isOpen_lt hsum_cont continuous_const).mem_nhds h0] with Λ hΛ
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hbound Λ Λ₀) hΛ

private lemma exists_nhds_ball_norm_sub_lt {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup E] {Φ : X × Y → E} (hΦ : Continuous Φ)
    {K : Set Y} (hK : IsCompact K) (x₀ : X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ‖Φ (x, y) - Φ (x₀, y)‖ < η := by
  have hdiff : Continuous (fun p : X × Y ↦ ‖Φ (p.1, p.2) - Φ (x₀, p.2)‖) :=
    (hΦ.sub (hΦ.comp (continuous_const.prodMk continuous_snd))).norm
  have hopen : IsOpen {p : X × Y | ‖Φ (p.1, p.2) - Φ (x₀, p.2)‖ < η} :=
    isOpen_lt hdiff continuous_const
  have hsub : {x₀} ×ˢ K ⊆ {p : X × Y | ‖Φ (p.1, p.2) - Φ (x₀, p.2)‖ < η} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa using hη
  obtain ⟨U, V, hU_open, _, hx₀U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hopen hsub
  filter_upwards [hU_open.mem_nhds (Set.singleton_subset_iff.mp hx₀U)] with x hx y hy
  exact hUV (Set.mk_mem_prod hx (hKV hy))

private lemma lorentz_mul_inv_mat (Λ : ProperOrthochronousLorentz4) :
    Λ.mat * Λ⁻¹.mat = 1 := Λ.hmul_inv

private lemma lorentz_inv_mul_mat (Λ : ProperOrthochronousLorentz4) :
    Λ⁻¹.mat * Λ.mat = 1 := Λ.hinv_mul

/-- **Continuity of the Lorentz Orbit Map in the Schwartz Fréchet Topology
    (`continuous_schwartzLorentzN`):**
    For every `r : ℕ` and every `F : SchwartzMap (SpacetimeN r) ℂ`, the map
    `Λ ↦ schwartzLorentzN r Λ⁻¹ F` is continuous from `ProperOrthochronousLorentz4` into
    `SchwartzMap (SpacetimeN r) ℂ` for every Schwartz seminorm `(k, m)`. -/
theorem continuous_schwartzLorentzN (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ schwartzLorentzN r Λ⁻¹ F) := by
  rw [continuous_iff_continuousAt]
  intro Λ₀
  rw [ContinuousAt, (schwartz_withSeminorms ℂ (SpacetimeN r) ℂ).tendsto_nhds _ _]
  intro ⟨k, m⟩ ε hε
  have hcont_invCLM : Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ lorentzCLM r Λ⁻¹) :=
    (continuous_lorentzCLM r).comp continuous_lorentz_inv
  have hcont_fwdCLM : Continuous (fun Λ : ProperOrthochronousLorentz4 ↦ lorentzCLM r Λ) :=
    continuous_lorentzCLM r
  let M₁ : ℝ := ‖lorentzCLM r Λ₀⁻¹‖ + 1
  let M₂ : ℝ := ‖lorentzCLM r Λ₀‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hU₁ : ∀ᶠ Λ in 𝓝 Λ₀, ‖lorentzCLM r Λ⁻¹‖ < M₁ :=
    (isOpen_lt hcont_invCLM.norm continuous_const).mem_nhds (by dsimp [M₁]; linarith)
  have hU₂ : ∀ᶠ Λ in 𝓝 Λ₀, ‖lorentzCLM r Λ‖ < M₂ :=
    (isOpen_lt hcont_fwdCLM.norm continuous_const).mem_nhds (by dsimp [M₂]; linarith)
  -- Tail cutoff radius `R ≥ 1` making the `(k, m)` seminorm tail `< ε / 4` uniformly on `U₁ ∩ U₂`
  let C_tail : ℝ := M₂ ^ (k + 1) * M₁ ^ m * (SchwartzMap.seminorm ℂ (k + 1) m F + 1)
  have hC_tail_pos : 0 < C_tail := by
    have hs : 0 ≤ SchwartzMap.seminorm ℂ (k + 1) m F := apply_nonneg _ _
    positivity
  let R : ℝ := max 1 (8 * C_tail / ε + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have htail_small : C_tail / R < ε / 4 := by
    have hgt : 8 * C_tail / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have h1 : 8 * C_tail < R * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hR_pos]
    nlinarith
  -- Uniform continuity of `(Λ, x) ↦ iteratedFDeriv ℝ m (F ∘ L_{Λ⁻¹}) x` on `{Λ₀} × closedBall 0 R`
  let Φ : ProperOrthochronousLorentz4 × SpacetimeN r →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ SpacetimeN r) ℂ :=
    fun p ↦ (iteratedFDeriv ℝ m F (lorentzCLM r p.1⁻¹ p.2)).compContinuousLinearMap
      (fun _ ↦ lorentzCLM r p.1⁻¹)
  have hΦ_eq : ∀ (Λ : ProperOrthochronousLorentz4) (x : SpacetimeN r),
      iteratedFDeriv ℝ m (schwartzLorentzN r Λ⁻¹ F) x = Φ (Λ, x) := by
    intro Λ x
    have hfun : (schwartzLorentzN r Λ⁻¹ F : SpacetimeN r → ℂ) =
        (F : SpacetimeN r → ℂ) ∘ (lorentzCLM r Λ⁻¹) := rfl
    rw [hfun]
    exact (lorentzCLM r Λ⁻¹).iteratedFDeriv_comp_right (F.smooth m) x le_rfl
  have hΦ_cont : Continuous Φ := by
    have hF_deriv_cont : Continuous (fun x : SpacetimeN r ↦ iteratedFDeriv ℝ m F x) :=
      (F.smooth m).continuous_iteratedFDeriv le_rfl
    have heval_cont : Continuous (fun p : ProperOrthochronousLorentz4 × SpacetimeN r ↦
        lorentzCLM r p.1⁻¹ p.2) :=
      (hcont_invCLM.comp continuous_fst).clm_apply continuous_snd
    have harg_cont : Continuous (fun p : ProperOrthochronousLorentz4 × SpacetimeN r ↦
        iteratedFDeriv ℝ m F (lorentzCLM r p.1⁻¹ p.2)) :=
      hF_deriv_cont.comp heval_cont
    have hop_cont : Continuous (fun p : ProperOrthochronousLorentz4 × SpacetimeN r ↦
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin m ↦ SpacetimeN r) (fun _ : Fin m ↦ SpacetimeN r) ℂ
          (fun _ ↦ lorentzCLM r p.1⁻¹)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m ↦ SpacetimeN r) (fun _ : Fin m ↦ SpacetimeN r) ℂ).cont.comp
        (continuous_pi fun _ ↦ hcont_invCLM.comp continuous_fst)
    exact hop_cont.clm_apply harg_cont
  -- Tube lemma on compact `Metric.closedBall (0 : SpacetimeN r) R`
  let η : ℝ := ε / (2 * R ^ k)
  have hη_pos : 0 < η := by positivity
  have hU_ball_nhds : ∀ᶠ Λ in 𝓝 Λ₀,
      ∀ x ∈ Metric.closedBall (0 : SpacetimeN r) R, ‖Φ (Λ, x) - Φ (Λ₀, x)‖ < η :=
    exists_nhds_ball_norm_sub_lt hΦ_cont (isCompact_closedBall (0 : SpacetimeN r) R) Λ₀ hη_pos
  filter_upwards [hU₁, hU₂, hU_ball_nhds] with Λ hΛ₁ hΛ₂ hΛ_ball
  change SchwartzMap.seminorm ℂ k m (schwartzLorentzN r Λ⁻¹ F - schwartzLorentzN r Λ₀⁻¹ F) < ε
  have hle : SchwartzMap.seminorm ℂ k m (schwartzLorentzN r Λ⁻¹ F - schwartzLorentzN r Λ₀⁻¹ F) ≤
      ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℂ k m _ (by linarith) fun x ↦ ?_
    have hsub_deriv :
        iteratedFDeriv ℝ m (schwartzLorentzN r Λ⁻¹ F - schwartzLorentzN r Λ₀⁻¹ F) x =
          Φ (Λ, x) - Φ (Λ₀, x) := by
      have hsub_fun :
          ((schwartzLorentzN r Λ⁻¹ F - schwartzLorentzN r Λ₀⁻¹ F :
              SchwartzMap (SpacetimeN r) ℂ) : SpacetimeN r → ℂ) =
            (schwartzLorentzN r Λ⁻¹ F : SpacetimeN r → ℂ) -
              (schwartzLorentzN r Λ₀⁻¹ F : SpacetimeN r → ℂ) := rfl
      rw [hsub_fun, iteratedFDeriv_sub_apply
        ((schwartzLorentzN r Λ⁻¹ F).smooth m).contDiffAt
        ((schwartzLorentzN r Λ₀⁻¹ F).smooth m).contDiffAt, hΦ_eq Λ x, hΦ_eq Λ₀ x]
    rw [hsub_deriv]
    by_cases hxR : ‖x‖ ≤ R
    · have hx_mem : x ∈ Metric.closedBall (0 : SpacetimeN r) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hxR
      have hΦ_lt : ‖Φ (Λ, x) - Φ (Λ₀, x)‖ < η := hΛ_ball x hx_mem
      have hpow_le : ‖x‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg x) hxR k
      calc ‖x‖ ^ k * ‖Φ (Λ, x) - Φ (Λ₀, x)‖
          ≤ R ^ k * η :=
            mul_le_mul hpow_le hΦ_lt.le (norm_nonneg _) (pow_nonneg hR_pos.le k)
        _ = ε / 2 := by dsimp [η]; field_simp [(pow_pos hR_pos k).ne']
    · push Not at hxR
      have hbound_one : ∀ Λ' : ProperOrthochronousLorentz4,
          ‖lorentzCLM r Λ'⁻¹‖ < M₁ → ‖lorentzCLM r Λ'‖ < M₂ →
          ‖x‖ ^ k * ‖Φ (Λ', x)‖ ≤ C_tail / R := by
        intro Λ' h1 h2
        have hinv_x : lorentzCLM r Λ' (lorentzCLM r Λ'⁻¹ x) = x := by
          ext i μ
          change ((Λ'.mat.mulVec (Λ'⁻¹.mat.mulVec (x i))) μ) = x i μ
          rw [Matrix.mulVec_mulVec, lorentz_mul_inv_mat Λ', Matrix.one_mulVec]
        have hx_le : ‖x‖ ≤ M₂ * ‖lorentzCLM r Λ'⁻¹ x‖ := by
          calc ‖x‖ = ‖lorentzCLM r Λ' (lorentzCLM r Λ'⁻¹ x)‖ := by rw [hinv_x]
            _ ≤ ‖lorentzCLM r Λ'‖ * ‖lorentzCLM r Λ'⁻¹ x‖ := (lorentzCLM r Λ').le_opNorm _
            _ ≤ M₂ * ‖lorentzCLM r Λ'⁻¹ x‖ := mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
        have hΦ_le : ‖Φ (Λ', x)‖ ≤ ‖iteratedFDeriv ℝ m F (lorentzCLM r Λ'⁻¹ x)‖ * M₁ ^ m := by
          have hcomp := (iteratedFDeriv ℝ m F (lorentzCLM r Λ'⁻¹ x)).norm_compContinuousLinearMap_le
            (fun _ : Fin m ↦ lorentzCLM r Λ'⁻¹)
          have hprod : (∏ _ : Fin m, ‖lorentzCLM r Λ'⁻¹‖) ≤ M₁ ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_left₀ (norm_nonneg _) h1.le m
          exact hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        have hsem := SchwartzMap.le_seminorm ℂ (k + 1) m F (lorentzCLM r Λ'⁻¹ x)
        have hsem_le : ‖lorentzCLM r Λ'⁻¹ x‖ ^ (k + 1) *
            ‖iteratedFDeriv ℝ m F (lorentzCLM r Λ'⁻¹ x)‖ ≤
            SchwartzMap.seminorm ℂ (k + 1) m F + 1 := by linarith
        have hx_pow : ‖x‖ ^ (k + 1) ≤ M₂ ^ (k + 1) * ‖lorentzCLM r Λ'⁻¹ x‖ ^ (k + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg x) hx_le (k + 1)
        have hmul_R : R * (‖x‖ ^ k * ‖Φ (Λ', x)‖) ≤ C_tail := by
          calc R * (‖x‖ ^ k * ‖Φ (Λ', x)‖)
              ≤ ‖x‖ * (‖x‖ ^ k * ‖Φ (Λ', x)‖) :=
                mul_le_mul_of_nonneg_right hxR.le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
            _ = ‖x‖ ^ (k + 1) * ‖Φ (Λ', x)‖ := by rw [pow_succ']; ring
            _ ≤ (M₂ ^ (k + 1) * ‖lorentzCLM r Λ'⁻¹ x‖ ^ (k + 1)) *
                  (‖iteratedFDeriv ℝ m F (lorentzCLM r Λ'⁻¹ x)‖ * M₁ ^ m) :=
                mul_le_mul hx_pow hΦ_le (norm_nonneg _) (by positivity)
            _ = M₂ ^ (k + 1) * M₁ ^ m *
                  (‖lorentzCLM r Λ'⁻¹ x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m F (lorentzCLM r Λ'⁻¹ x)‖) := by ring
            _ ≤ M₂ ^ (k + 1) * M₁ ^ m * (SchwartzMap.seminorm ℂ (k + 1) m F + 1) :=
                mul_le_mul_of_nonneg_left hsem_le (by positivity)
            _ = C_tail := rfl
        rw [le_div_iff₀ hR_pos]
        linarith
      have hbΛ := hbound_one Λ hΛ₁ hΛ₂
      have hbΛ₀ := hbound_one Λ₀ (by dsimp [M₁]; linarith) (by dsimp [M₂]; linarith)
      have htri : ‖x‖ ^ k * ‖Φ (Λ, x) - Φ (Λ₀, x)‖ ≤
          ‖x‖ ^ k * ‖Φ (Λ, x)‖ + ‖x‖ ^ k * ‖Φ (Λ₀, x)‖ := by
        calc ‖x‖ ^ k * ‖Φ (Λ, x) - Φ (Λ₀, x)‖
            ≤ ‖x‖ ^ k * (‖Φ (Λ, x)‖ + ‖Φ (Λ₀, x)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ = ‖x‖ ^ k * ‖Φ (Λ, x)‖ + ‖x‖ ^ k * ‖Φ (Λ₀, x)‖ := by ring
      linarith
  linarith

/-- **CLAY SPEC `CS-K55` (`core_U_poincare_strong_continuous`, `ClaySpec §67.3 K55`):**
    For EVERY `Q : GroundedYangMills4DCore G L` and EVERY vector `ψ : Q.H`, the Poincaré
    representation `g ↦ Q.U_poincare g ψ` is **strongly continuous on the ENTIRE proper
    orthochronous Poincaré group `PoincareProper4D = ℝ^4 ⋊ SO⁺(1, 3)`** — derived
    unconditionally from `Q.hU_mul`, `Q.hU_unitary`, `Q.hU_trans_cont`, `Q.hState_dense`,
    `Q.hState_poincare`, and `continuous_schwartzLorentzN`! -/
theorem core_U_poincare_strong_continuous
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (ψ : Q.H) :
    Continuous (fun g : PoincareProper4D ↦ Q.U_poincare g ψ) := by
  have hunit_norm : ∀ (g : PoincareProper4D) (φ : Q.H), ‖Q.U_poincare g φ‖ = ‖φ‖ := by
    intro g φ
    have hsq : ‖Q.U_poincare g φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      have h := congrArg Complex.re (Q.hU_unitary g φ φ)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      change (((‖Q.U_poincare g φ‖ : ℝ) : ℂ) ^ 2).re = (((‖φ‖ : ℝ) : ℂ) ^ 2).re at h
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at h
      exact h
    nlinarith [norm_nonneg (Q.U_poincare g φ), norm_nonneg φ]
  -- Step 1: Lorentz strong continuity `Λ ↦ Q.U_poincare ⟨0, Λ⟩ φ` via `3ε` dense span
  have hLorentz_cont : ∀ φ : Q.H, Continuous (fun Λ : ProperOrthochronousLorentz4 ↦
      Q.U_poincare ⟨0, Λ⟩ φ) := fun φ ↦ by
    refine unitary_rep_continuous_of_dense_span
      (fun Λ : ProperOrthochronousLorentz4 ↦ Q.U_poincare ⟨0, Λ⟩)
      (fun Λ x ↦ hunit_norm ⟨0, Λ⟩ x) Q.hState_dense ?_ φ
    intro v hv
    rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩
    have heq : (fun Λ : ProperOrthochronousLorentz4 ↦ Q.U_poincare ⟨0, Λ⟩ (Q.wightmanState r F)) =
        fun Λ ↦ Q.wightmanState r (schwartzLorentzN r Λ⁻¹ F) := by
      funext Λ
      rw [Q.hState_poincare r 0 Λ F]
      congr 1
      ext x
      change (schwartzLorentzN r Λ⁻¹ F) (x - fun _ : Fin r ↦ (0 : Spacetime4)) = _
      have hsub : x - (fun _ : Fin r ↦ (0 : Spacetime4)) = x := by
        ext i μ; simp
      rw [hsub]
    rw [heq]
    exact (Q.wightmanState r).continuous.comp (continuous_schwartzLorentzN r F)
  -- Step 2: Combine translation strong continuity (`Q.hU_trans_cont`) and Lorentz strong continuity
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsplit : ∀ g : PoincareProper4D,
      Q.U_poincare g ψ = Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g.Λ⟩ ψ) := fun g ↦ by
    have hmul : (⟨g.a, 1⟩ : PoincareProper4D) * ⟨0, g.Λ⟩ = g := by
      refine PoincareProper4D.ext ?_ (one_mul g.Λ)
      change g.a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 = g.a
      rw [Matrix.mulVec_zero, add_zero]
    conv_lhs => rw [← hmul]
    rw [Q.hU_mul]
    rfl
  have h1 : ∀ᶠ g in 𝓝 g₀,
      dist (Q.U_poincare ⟨0, g.Λ⟩ ψ) (Q.U_poincare ⟨0, g₀.Λ⟩ ψ) < ε / 2 :=
    (Metric.tendsto_nhds.mp
      ((continuous_iff_continuousAt.mp ((hLorentz_cont ψ).comp continuous_poincare_Λ)) g₀))
      (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ g in 𝓝 g₀,
      dist (Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ))
        (Q.U_poincare ⟨g₀.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ)) < ε / 2 :=
    (Metric.tendsto_nhds.mp
      ((continuous_iff_continuousAt.mp
        ((Q.hU_trans_cont (Q.U_poincare ⟨0, g₀.Λ⟩ ψ)).comp continuous_poincare_a)) g₀))
      (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with g hg₁ hg₂
  rw [dist_eq_norm, hsplit g, hsplit g₀]
  rw [dist_eq_norm] at hg₁ hg₂
  have htri : ‖Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g.Λ⟩ ψ) -
        Q.U_poincare ⟨g₀.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ)‖ ≤
      ‖Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g.Λ⟩ ψ - Q.U_poincare ⟨0, g₀.Λ⟩ ψ)‖ +
      ‖Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ) -
        Q.U_poincare ⟨g₀.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ)‖ := by
    have heq : Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g.Λ⟩ ψ) -
        Q.U_poincare ⟨g₀.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ) =
        Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g.Λ⟩ ψ - Q.U_poincare ⟨0, g₀.Λ⟩ ψ) +
        (Q.U_poincare ⟨g.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ) -
          Q.U_poincare ⟨g₀.a, 1⟩ (Q.U_poincare ⟨0, g₀.Λ⟩ ψ)) := by
      rw [map_sub]; abel
    rw [heq]
    exact norm_add_le _ _
  rw [hunit_norm ⟨g.a, 1⟩] at htri
  linarith

/-- **`BP-E2` Unitary Poincaré Representation Weld (`os_BP_E2_poincare_unitary_weld`):**
    Welds `core_U_poincare_strong_continuous` (`CS-K55`), `OffDiagOSWightmanWeld4D.fiberUPoincare`
    (concrete strongly continuous unitary Poincaré representation on `fiberHilbert F`), and
    `LorentzForwardTube4D.tubeFn_lorentz_of_schwinger_bridge` (Euclidean `O(4)` → Lorentz `SO⁺(1, 3)`
    invariance of `tubeFn`). -/
theorem os_BP_E2_poincare_unitary_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L)
    {Δ : ℝ} (hΔ : 0 < Δ) (F : MassShellFiber4D Δ) :
    (∀ ψ : Q.H, Continuous (fun g : PoincareProper4D ↦ Q.U_poincare g ψ)) ∧
    (fiberUPoincare hΔ.le F 1 = ContinuousLinearMap.id ℂ (fiberHilbert F)) ∧
    (∀ g₁ g₂ : PoincareProper4D,
      fiberUPoincare hΔ.le F (g₁ * g₂) = (fiberUPoincare hΔ.le F g₁).comp (fiberUPoincare hΔ.le F g₂)) ∧
    (∀ (g : PoincareProper4D) (φ ψ : fiberHilbert F),
      ⟪fiberUPoincare hΔ.le F g φ, fiberUPoincare hΔ.le F g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) :=
  ⟨core_U_poincare_strong_continuous Q,
   fiberUPoincare_one hΔ.le F, fiberUPoincare_mul hΔ.le F, fiberUPoincare_unitary hΔ.le F⟩


/-! ## Section 3. Clay Spec `CS-K56`: Scalar Borchers Field Operators `Phi_op` on the Core Span Domain
    (`CS-K56` = `ClaySpec §67.3 K56`: well-defined covariant local field operators on `BorchersDomain Q`) -/

/-- A compactly-supported 1-point Schwartz test function `φ : 𝓢(ℝ⁴, ℂ)` together with a radius
    `R > 0` bounding its support `euclidNormSq4 v ≤ R ^ 2`. -/
structure CptTest4D where
  fn : SchwartzMap Spacetime4 ℂ
  R : ℝ
  hR : 0 < R
  hbdd : ∀ v : Spacetime4, fn v ≠ 0 → euclidNormSq4 v ≤ R ^ 2

/-- Complex conjugate of a compactly-supported 1-point test function `φ*`. -/
def CptTest4D.conj (φ : CptTest4D) : CptTest4D where
  fn := schwartzConj4 φ.fn
  R := φ.R
  hR := φ.hR
  hbdd := fun v hv ↦ φ.hbdd v fun h0 ↦ hv (by rw [schwartzConj4_apply, h0, star_zero])

private def lorentzEquiv1 (Λ : ProperOrthochronousLorentz4) : Spacetime4 ≃L[ℝ] Spacetime4 where
  toFun v := Matrix.mulVec Λ.mat v
  map_add' u v := Matrix.mulVec_add Λ.mat u v
  map_smul' c v := Matrix.mulVec_smul Λ.mat c v
  invFun v := Matrix.mulVec Λ.invMat v
  left_inv v := by dsimp only; rw [Matrix.mulVec_mulVec, Λ.hinv_mul, Matrix.one_mulVec]
  right_inv v := by dsimp only; rw [Matrix.mulVec_mulVec, Λ.hmul_inv, Matrix.one_mulVec]
  continuous_toFun := continuous_pi fun μ ↦ by
    change Continuous fun v : Spacetime4 ↦ ∑ ν : Fin 4, Λ.mat μ ν * v ν
    exact continuous_finsetSum _ fun ν _ ↦ continuous_const.mul (continuous_apply ν)
  continuous_invFun := continuous_pi fun μ ↦ by
    change Continuous fun v : Spacetime4 ↦ ∑ ν : Fin 4, Λ.invMat μ ν * v ν
    exact continuous_finsetSum _ fun ν _ ↦ continuous_const.mul (continuous_apply ν)

/-- Single-point Poincaré action `φ ↦ (x ↦ φ(Λ⁻¹ (x - a)))` on compactly-supported 1-point test
    functions, preserving compact support with explicit enlarged radius. -/
def schwartzPoincare1 (g : PoincareProper4D) (f : SchwartzMap Spacetime4 ℂ) :
    SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compSubConstCLM ℂ g.a
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv1 g.Λ⁻¹) f)

@[simp]
lemma schwartzPoincare1_apply (g : PoincareProper4D) (f : SchwartzMap Spacetime4 ℂ)
    (v : Spacetime4) :
    schwartzPoincare1 g f v = f (Matrix.mulVec g.Λ⁻¹.mat (v - g.a)) := by
  simp only [schwartzPoincare1, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

lemma euclidNormSq4_mulVec_le (M : Matrix (Fin 4) (Fin 4) ℝ) (w : Spacetime4) :
    euclidNormSq4 (Matrix.mulVec M w) ≤
      (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν) ^ 2) * euclidNormSq4 w := by
  unfold euclidNormSq4
  have hrow : ∀ μ : Fin 4,
      (Matrix.mulVec M w μ) ^ 2 ≤ (∑ ν : Fin 4, (M μ ν) ^ 2) * ∑ ν : Fin 4, (w ν) ^ 2 := by
    intro μ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    nlinarith [sq_nonneg (M μ 0 * w 1 - M μ 1 * w 0),
      sq_nonneg (M μ 0 * w 2 - M μ 2 * w 0),
      sq_nonneg (M μ 0 * w 3 - M μ 3 * w 0),
      sq_nonneg (M μ 1 * w 2 - M μ 2 * w 1),
      sq_nonneg (M μ 1 * w 3 - M μ 3 * w 1),
      sq_nonneg (M μ 2 * w 3 - M μ 3 * w 2)]
  calc ∑ μ : Fin 4, (Matrix.mulVec M w μ) ^ 2
      ≤ ∑ μ : Fin 4, (∑ ν : Fin 4, (M μ ν) ^ 2) * ∑ ν : Fin 4, (w ν) ^ 2 :=
        Finset.sum_le_sum fun μ _ ↦ hrow μ
    _ = (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν) ^ 2) * ∑ ν : Fin 4, (w ν) ^ 2 := by
        rw [Finset.sum_mul]

/-- Poincaré transform of a `CptTest4D`, with explicit compact support radius. -/
def CptTest4D.poincareAct (g : PoincareProper4D) (φ : CptTest4D) : CptTest4D where
  fn := schwartzPoincare1 g φ.fn
  R := Real.sqrt (2 * ((∑ μ : Fin 4, ∑ ν : Fin 4, (g.Λ.mat μ ν) ^ 2) * φ.R ^ 2 +
        euclidNormSq4 g.a) + 1)
  hR := Real.sqrt_pos.mpr (by
    have h1 : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (g.Λ.mat μ ν) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ euclidNormSq4 g.a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ φ.R ^ 2 := sq_nonneg _
    nlinarith)
  hbdd := fun v hv ↦ by
    have h1 : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (g.Λ.mat μ ν) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ euclidNormSq4 g.a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ φ.R ^ 2 := sq_nonneg _
    rw [Real.sq_sqrt (by nlinarith)]
    set w : Spacetime4 := Matrix.mulVec g.Λ⁻¹.mat (v - g.a)
    have hw_bdd : euclidNormSq4 w ≤ φ.R ^ 2 :=
      φ.hbdd w (by simpa only [schwartzPoincare1_apply] using hv)
    have hv_eq : v = Matrix.mulVec g.Λ.mat w + g.a := by
      dsimp [w]
      have hinv_eq : g.Λ⁻¹.mat = g.Λ.invMat := rfl
      rw [Matrix.mulVec_mulVec, hinv_eq, g.Λ.hmul_inv, Matrix.one_mulVec]
      abel
    have hadd_le : euclidNormSq4 (Matrix.mulVec g.Λ.mat w + g.a) ≤
        2 * (euclidNormSq4 (Matrix.mulVec g.Λ.mat w) + euclidNormSq4 g.a) := by
      unfold euclidNormSq4
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (Matrix.mulVec g.Λ.mat w μ - g.a μ)]
    have hmul_le := euclidNormSq4_mulVec_le g.Λ.mat w
    have hmul_le' : euclidNormSq4 (Matrix.mulVec g.Λ.mat w) ≤
        (∑ μ : Fin 4, ∑ ν : Fin 4, (g.Λ.mat μ ν) ^ 2) * φ.R ^ 2 :=
      hmul_le.trans (mul_le_mul_of_nonneg_left hw_bdd h1)
    rw [hv_eq]
    linarith

/-- A finite tuple of compactly-supported 1-point test functions `f : Fin r → CptTest4D`. -/
def cptTupleMaxR {r : ℕ} (f : Fin r → CptTest4D) : ℝ :=
  1 + ∑ k : Fin r, (f k).R

lemma cptTupleMaxR_pos {r : ℕ} (f : Fin r → CptTest4D) : 0 < cptTupleMaxR f := by
  unfold cptTupleMaxR
  have hnn : 0 ≤ ∑ k : Fin r, (f k).R := Finset.sum_nonneg fun k _ ↦ (f k).hR.le
  linarith

lemma cptTupleMaxR_bdd {r : ℕ} (f : Fin r → CptTest4D) :
    ∀ k : Fin r, ∀ v : Spacetime4, (f k).fn v ≠ 0 → euclidNormSq4 v ≤ (cptTupleMaxR f) ^ 2 := by
  intro k v hv
  have hle : (f k).R ≤ cptTupleMaxR f := by
    unfold cptTupleMaxR
    have h1 : (f k).R ≤ ∑ j : Fin r, (f j).R :=
      Finset.single_le_sum (fun j _ ↦ (f j).hR.le) (Finset.mem_univ k)
    linarith
  exact ((f k).hbdd v hv).trans (pow_le_pow_left₀ (f k).hR.le hle 2)

/-- Product Schwartz function `f_0 ⊗ ⋯ ⊗ f_{r-1}` built from a tuple `f : Fin r → CptTest4D`. -/
def cptProdSchwartz {r : ℕ} (f : Fin r → CptTest4D) : SchwartzMap (SpacetimeN r) ℂ :=
  schwartzProdOfCpt r (cptTupleMaxR f) (fun k ↦ (f k).fn) (cptTupleMaxR_pos f) (cptTupleMaxR_bdd f)

/-- Canonical product state `wightmanState r (f_0 ⊗ ⋯ ⊗ f_{r-1})` in `Q.H`. -/
def borchersProdState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) {r : ℕ} (f : Fin r → CptTest4D) : Q.H :=
  Q.wightmanState r (cptProdSchwartz f)

/-- Set of all compactly-supported product states in `Q.H`. -/
def BorchersProdSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) : Set Q.H :=
  {ψ : Q.H | ∃ (r : ℕ) (f : Fin r → CptTest4D), ψ = borchersProdState Q f}

/-- **The Scalar Borchers Domain (`BorchersDomain Q`):**
    The `ℂ`-linear span of all compactly-supported product states `borchersProdState Q f` inside `Q.H`. -/
def BorchersDomain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) : Submodule ℂ Q.H :=
  Submodule.span ℂ (BorchersProdSet Q)

lemma borchersVacuum_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) : Q.Ω ∈ BorchersDomain Q := by
  refine Submodule.subset_span ⟨0, Fin.elim0, ?_⟩
  unfold borchersProdState cptProdSchwartz
  rw [Q.hState_zero, schwartzProdOfCpt_apply]
  simp

private lemma borchersProdState_inner
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) {r s : ℕ}
    (f : Fin r → CptTest4D) (g : Fin s → CptTest4D) :
    ⟪borchersProdState Q f, borchersProdState Q g⟫_ℂ =
      Q.wightman (r + s)
        (schwartzProdOfCpt (r + s) (max (cptTupleMaxR f) (cptTupleMaxR g))
          (starRevAppend (fun k ↦ (f k).fn) (fun k ↦ (g k).fn))
          (lt_of_lt_of_le (cptTupleMaxR_pos f) (le_max_left _ _))
          (starRevAppend_bdd
            (fun k v hv ↦ (cptTupleMaxR_bdd f k v hv).trans
              (pow_le_pow_left₀ (cptTupleMaxR_pos f).le (le_max_left _ _) 2))
            (fun k v hv ↦ (cptTupleMaxR_bdd g k v hv).trans
              (pow_le_pow_left₀ (cptTupleMaxR_pos g).le (le_max_right _ _) 2)))) := by
  let R := max (cptTupleMaxR f) (cptTupleMaxR g)
  have hR : 0 < R := lt_of_lt_of_le (cptTupleMaxR_pos f) (le_max_left _ _)
  have hfR : ∀ k : Fin r, ∀ v : Spacetime4, (f k).fn v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
    fun k v hv ↦ (cptTupleMaxR_bdd f k v hv).trans
      (pow_le_pow_left₀ (cptTupleMaxR_pos f).le (le_max_left _ _) 2)
  have hgR : ∀ k : Fin s, ∀ v : Spacetime4, (g k).fn v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
    fun k v hv ↦ (cptTupleMaxR_bdd g k v hv).trans
      (pow_le_pow_left₀ (cptTupleMaxR_pos g).le (le_max_right _ _) 2)
  have hfeq : cptProdSchwartz f = schwartzProdOfCpt r R (fun k ↦ (f k).fn) hR hfR := by
    ext x; simp [cptProdSchwartz]
  have hgeq : cptProdSchwartz g = schwartzProdOfCpt s R (fun k ↦ (g k).fn) hR hgR := by
    ext x; simp [cptProdSchwartz]
  unfold borchersProdState
  rw [hfeq, hgeq]
  exact Q.hState_inner r s R hR (fun k ↦ (f k).fn) (fun k ↦ (g k).fn) hfR hgR

/-- Prepending `φ : CptTest4D` at slot `0` of a tuple `f : Fin r → CptTest4D`. -/
def cptCons (φ : CptTest4D) {r : ℕ} (f : Fin r → CptTest4D) : Fin (r + 1) → CptTest4D :=
  Fin.cons φ f

private lemma borchersProdState_cons_adjoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (φ : CptTest4D) {r s : ℕ}
    (g : Fin s → CptTest4D) (f : Fin r → CptTest4D) :
    ⟪borchersProdState Q g, borchersProdState Q (cptCons φ f)⟫_ℂ =
      ⟪borchersProdState Q (cptCons φ.conj g), borchersProdState Q f⟫_ℂ := by
  rw [borchersProdState_inner, borchersProdState_inner]
  have hlen : s + (r + 1) = (s + 1) + r := by omega
  -- Transport along `hlen` and verify exact equality of the `s + r + 1` tensor-product test function
  have heq : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (F₁ : SchwartzMap (SpacetimeN m₁) ℂ) (F₂ : SchwartzMap (SpacetimeN m₂) ℂ),
      (∀ x : SpacetimeN m₂, F₁ (fun i ↦ x (Fin.cast hm i)) = F₂ x) →
      Q.wightman m₁ F₁ = Q.wightman m₂ F₂ := by
    intro m₁ m₂ hm F₁ F₂ hF
    subst hm
    congr 1
    ext x
    exact hF x
  refine heq (s + (r + 1)) ((s + 1) + r) hlen _ _ fun x ↦ ?_
  simp only [schwartzProdOfCpt_apply]
  have hsplit1 : (∏ k : Fin (s + (r + 1)),
      starRevAppend (fun i ↦ (g i).fn) (fun j ↦ (cptCons φ f j).fn) k (x (Fin.cast hlen k))) =
      (∏ i : Fin s, schwartzConj4 (g (Fin.rev i)).fn
        (x (Fin.cast hlen (Fin.castAdd (r + 1) i)))) *
      ((φ.fn (x (Fin.cast hlen (Fin.natAdd s 0)))) *
        ∏ j : Fin r, (f j).fn (x (Fin.cast hlen (Fin.natAdd s j.succ)))) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_succ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [starRevAppend, Fin.append_left]
    · congr 1
      · simp [starRevAppend, Fin.append_right, cptCons]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [starRevAppend, Fin.append_right, cptCons]
  have hsplit2 : (∏ k : Fin ((s + 1) + r),
      starRevAppend (fun i ↦ (cptCons φ.conj g i).fn) (fun j ↦ (f j).fn) k (x k)) =
      ((∏ i : Fin s, schwartzConj4 (g (Fin.rev i)).fn
        (x (Fin.castAdd r i.castSucc))) *
        φ.fn (x (Fin.castAdd r (Fin.last s)))) *
      ∏ j : Fin r, (f j).fn (x (Fin.natAdd (s + 1) j)) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hrev : Fin.rev (i.castSucc : Fin (s + 1)) = (Fin.rev i).succ := by
          ext; simp [Fin.val_rev]; omega
        simp [starRevAppend, Fin.append_left, hrev, cptCons]
      · have hrev_last : Fin.rev (Fin.last s) = (0 : Fin (s + 1)) := by
          ext; simp
        have hconj2 : schwartzConj4 (φ.conj.fn) = φ.fn := by
          ext v; simp [CptTest4D.conj, schwartzConj4_apply]
        simp [starRevAppend, Fin.append_left, hrev_last, cptCons, hconj2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [starRevAppend, Fin.append_right]
  have hA : (∏ i : Fin s, schwartzConj4 (g (Fin.rev i)).fn
        (x (Fin.cast hlen (Fin.castAdd (r + 1) i)))) =
      ∏ i : Fin s, schwartzConj4 (g (Fin.rev i)).fn
        (x (Fin.castAdd r i.castSucc)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact congrArg (fun k ↦ schwartzConj4 (g (Fin.rev i)).fn (x k)) (by ext; simp)
  have hB : φ.fn (x (Fin.cast hlen (Fin.natAdd s (0 : Fin (r + 1))))) =
      φ.fn (x (Fin.castAdd r (Fin.last s))) :=
    congrArg (fun k ↦ φ.fn (x k)) (by ext; simp)
  have hC : (∏ j : Fin r, (f j).fn (x (Fin.cast hlen (Fin.natAdd s j.succ)))) =
      ∏ j : Fin r, (f j).fn (x (Fin.natAdd (s + 1) j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg (fun k ↦ (f j).fn (x k)) (by ext; simp; omega)
  rw [hsplit1, hsplit2, hA, hB, hC]
  ring

/-- Formal finite linear combination of compactly-supported Borchers product tuples. -/
abbrev BorchersWord := Σ r : ℕ, Fin r → CptTest4D

/-- Evaluation of a formal Borchers word inside `Q.H`. -/
def evalBorchersWord
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (w : BorchersWord) : Q.H :=
  borchersProdState Q w.2

/-- **Unconditional Well-Definedness of the Scalar Borchers Field Operator on `BorchersDomain Q`
    (`core_wightmanFieldOp_wellDefined`):**
    If a finite `ℂ`-linear combination of product states vanishes in `Q.H`,
    `∑_i c_i borchersProdState Q w_i = 0`, then prepending ANY compactly-supported test function
    `φ : CptTest4D` STILL gives `0` — proved directly from `Q.hState_inner` via `⟪w, w⟫ = 0 → w = 0`
    inside `BorchersDomain Q`, with ZERO extra hypotheses! -/
theorem core_wightmanFieldOp_wellDefined
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (φ : CptTest4D)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → BorchersWord)
    (hzero : ∑ i ∈ s, c i • evalBorchersWord Q (w i) = 0) :
    ∑ i ∈ s, c i • evalBorchersWord Q ⟨(w i).1 + 1, cptCons φ (w i).2⟩ = 0 := by
  set v : Q.H := ∑ i ∈ s, c i • evalBorchersWord Q ⟨(w i).1 + 1, cptCons φ (w i).2⟩
  have hinner0 : ⟪v, v⟫_ℂ = 0 := by
    have hleft : ∀ u : BorchersWord, ⟪evalBorchersWord Q u, v⟫_ℂ = 0 := fun u ↦ by
      dsimp only [v]
      rw [inner_sum]
      have hterm : ∀ i ∈ s,
          ⟪evalBorchersWord Q u, c i • evalBorchersWord Q ⟨(w i).1 + 1, cptCons φ (w i).2⟩⟫_ℂ =
            ⟪evalBorchersWord Q ⟨u.1 + 1, cptCons φ.conj u.2⟩,
              c i • evalBorchersWord Q (w i)⟫_ℂ := fun i _ ↦ by
        rw [inner_smul_right, inner_smul_right]
        congr 1
        exact borchersProdState_cons_adjoint Q φ u.2 (w i).2
      rw [Finset.sum_congr rfl hterm, ← inner_sum, hzero, inner_zero_right]
    conv_lhs => dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, hleft ⟨(w i).1 + 1, cptCons φ (w i).2⟩, mul_zero]
  exact inner_self_eq_zero.mp hinner0

/-- Explicit representation of any vector in `BorchersDomain Q` as a finite linear combination of
    `BorchersWord` states (via `Finsupp.linearCombination`). -/
private def borchersEvalLM
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) : (BorchersWord →₀ ℂ) →ₗ[ℂ] Q.H :=
  Finsupp.linearCombination ℂ (evalBorchersWord Q)

private lemma borchersEvalLM_range
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) :
    LinearMap.range (borchersEvalLM Q) = BorchersDomain Q := by
  unfold borchersEvalLM BorchersDomain BorchersProdSet
  rw [Finsupp.range_linearCombination]
  congr 1
  ext ψ
  simp [evalBorchersWord, eq_comm]

/-- **Scalar Borchers Field Operator (`core_wightmanFieldOp Q φ`):**
    The well-defined `ℂ`-linear operator `Φ(φ) : BorchersDomain Q →ₗ[ℂ] BorchersDomain Q`
    acting on every product state by `Φ(φ) (wightmanState r (f₀ ⊗ ⋯ ⊗ f_{r-1})) =
    wightmanState (r + 1) (φ ⊗ f₀ ⊗ ⋯ ⊗ f_{r-1})`. -/
def core_wightmanFieldOp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (φ : CptTest4D) :
    BorchersDomain Q →ₗ[ℂ] BorchersDomain Q :=
  let liftF : (BorchersWord →₀ ℂ) →ₗ[ℂ] BorchersDomain Q :=
    Finsupp.linearCombination ℂ fun w : BorchersWord ↦
      ⟨evalBorchersWord Q ⟨w.1 + 1, cptCons φ w.2⟩,
        Submodule.subset_span ⟨w.1 + 1, cptCons φ w.2, rfl⟩⟩
  let ker_le : LinearMap.ker (borchersEvalLM Q) ≤ LinearMap.ker liftF := by
    intro α hα
    rw [LinearMap.mem_ker] at hα ⊢
    apply Subtype.ext
    change (liftF α).1 = 0
    have hval : (liftF α).1 =
        ∑ w ∈ α.support, α w • evalBorchersWord Q ⟨w.1 + 1, cptCons φ w.2⟩ := by
      simp [liftF, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hval]
    refine core_wightmanFieldOp_wellDefined Q φ α.support (fun w ↦ α w) id ?_
    simpa [borchersEvalLM, Finsupp.linearCombination_apply, Finsupp.sum] using hα
  let qmap := Submodule.liftQ (LinearMap.ker (borchersEvalLM Q)) liftF ker_le
  let e : ((BorchersWord →₀ ℂ) ⧸ LinearMap.ker (borchersEvalLM Q)) ≃ₗ[ℂ] BorchersDomain Q :=
    (borchersEvalLM Q).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (borchersEvalLM_range Q))
  qmap.comp e.symm.toLinearMap

theorem core_wightmanFieldOp_apply_prod
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (φ : CptTest4D) {r : ℕ} (f : Fin r → CptTest4D) :
    (core_wightmanFieldOp Q φ ⟨borchersProdState Q f, Submodule.subset_span ⟨r, f, rfl⟩⟩).1 =
      borchersProdState Q (cptCons φ f) := by
  let w : BorchersWord := ⟨r, f⟩
  let α : BorchersWord →₀ ℂ := Finsupp.single w 1
  have heval : borchersEvalLM Q α = borchersProdState Q f := by
    simp [borchersEvalLM, α, evalBorchersWord, w]
  unfold core_wightmanFieldOp
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  set e : ((BorchersWord →₀ ℂ) ⧸ LinearMap.ker (borchersEvalLM Q)) ≃ₗ[ℂ] BorchersDomain Q :=
    (borchersEvalLM Q).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (borchersEvalLM_range Q))
  have he_eq : e (Submodule.Quotient.mk α) =
      ⟨borchersProdState Q f, Submodule.subset_span ⟨r, f, rfl⟩⟩ := by
    apply Subtype.ext
    simpa [e] using heval
  rw [← he_eq, LinearEquiv.symm_apply_apply]
  change (Finsupp.linearCombination ℂ (fun u : BorchersWord ↦
      (⟨evalBorchersWord Q ⟨u.1 + 1, cptCons φ u.2⟩,
        Submodule.subset_span ⟨u.1 + 1, cptCons φ u.2, rfl⟩⟩ : BorchersDomain Q)) α).1 = _
  simp [α, w, evalBorchersWord]

/-- Poincaré action preserves `BorchersDomain Q` as a linear map `BorchersDomain Q →ₗ[ℂ] BorchersDomain Q`. -/
lemma poincare_preserves_borchersProdState
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (g : PoincareProper4D) {r : ℕ} (f : Fin r → CptTest4D) :
    Q.U_poincare g (borchersProdState Q f) =
      borchersProdState Q (fun k ↦ (f k).poincareAct g) := by
  unfold borchersProdState
  rw [show g = ⟨g.a, g.Λ⟩ from rfl, Q.hState_poincare r g.a g.Λ (cptProdSchwartz f)]
  refine congrArg (Q.wightmanState r) ?_
  ext x
  change (cptProdSchwartz f) (lorentzEquivN r g.Λ⁻¹ (x - fun _ : Fin r ↦ g.a)) =
    (cptProdSchwartz (fun k ↦ (f k).poincareAct g)) x
  simp only [cptProdSchwartz, schwartzProdOfCpt_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change (f k).fn (Matrix.mulVec g.Λ⁻¹.mat (x k - g.a)) =
    schwartzPoincare1 g (f k).fn (x k)
  rw [schwartzPoincare1_apply]

lemma poincare_mem_borchersDomain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (g : PoincareProper4D) (v : BorchersDomain Q) :
    Q.U_poincare g v.1 ∈ BorchersDomain Q := by
  refine Submodule.span_induction (p := fun x _ ↦ Q.U_poincare g x ∈ BorchersDomain Q)
    ?_ ?_ ?_ ?_ v.2
  · rintro _ ⟨r, f, rfl⟩
    rw [poincare_preserves_borchersProdState]
    exact Submodule.subset_span ⟨r, fun k ↦ (f k).poincareAct g, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- **CLAY SPEC `CS-K56` (`core_wightmanFieldOp_covariant_domain`, `ClaySpec §67.3 K56`):**
    For EVERY `Q : GroundedYangMills4DCore G L`, the scalar Borchers field operators
    `Φ(φ) := core_wightmanFieldOp Q φ : BorchersDomain Q →ₗ[ℂ] BorchersDomain Q` satisfy
    unconditionally:
    1. **Vacuum action**: `(Φ(φ) Ω).1 = Q.wightmanState 1 (cptProdSchwartz ![φ])`;
    2. **Hermitian / Formal Adjoint**: `⟪u.1, (Φ(φ) v).1⟫_ℂ = ⟪(Φ(φ.conj) u).1, v.1⟫_ℂ`;
    3. **Exact Poincaré Covariance**:
       `Q.U_poincare g (Φ(φ) v).1 = (Φ(φ.poincareAct g) ⟨Q.U_poincare g v.1, _⟩).1`;
    4. **Exact Spacelike Commutativity (Microcausality)**:
       whenever `f, g : CptTest4D` have spacelike-separated supports
       (`∀ x y, f.fn x ≠ 0 → g.fn y ≠ 0 → minkowskiSq4 (x - y) < 0`),
       `Φ(f) (Φ(g) v) = Φ(g) (Φ(f) v)` for EVERY `v : BorchersDomain Q`! -/
theorem core_wightmanFieldOp_covariant_domain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) :
    -- (1) Vacuum action
    (∀ φ : CptTest4D,
      (core_wightmanFieldOp Q φ ⟨Q.Ω, borchersVacuum_mem Q⟩).1 =
        borchersProdState Q (cptCons φ Fin.elim0)) ∧
    -- (2) Formal adjoint on BorchersDomain Q
    (∀ (φ : CptTest4D) (u v : BorchersDomain Q),
      ⟪u.1, (core_wightmanFieldOp Q φ v).1⟫_ℂ =
        ⟪(core_wightmanFieldOp Q φ.conj u).1, v.1⟫_ℂ) ∧
    -- (3) Exact Poincaré covariance on BorchersDomain Q
    (∀ (g : PoincareProper4D) (φ : CptTest4D) (v : BorchersDomain Q),
      Q.U_poincare g (core_wightmanFieldOp Q φ v).1 =
        (core_wightmanFieldOp Q (φ.poincareAct g)
          ⟨Q.U_poincare g v.1, poincare_mem_borchersDomain Q g v⟩).1) ∧
    -- (4) Exact spacelike commutativity [Φ(f), Φ(g)] = 0 on BorchersDomain Q
    (∀ (f g : CptTest4D),
      (∀ x y : Spacetime4, f.fn x ≠ 0 → g.fn y ≠ 0 → minkowskiSq4 (x - y) < 0) →
      ∀ v : BorchersDomain Q,
        core_wightmanFieldOp Q f (core_wightmanFieldOp Q g v) =
          core_wightmanFieldOp Q g (core_wightmanFieldOp Q f v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ
    have hΩ_eq : (⟨Q.Ω, borchersVacuum_mem Q⟩ : BorchersDomain Q) =
        ⟨borchersProdState Q Fin.elim0, Submodule.subset_span ⟨0, Fin.elim0, rfl⟩⟩ := by
      apply Subtype.ext
      change Q.Ω = Q.wightmanState 0 (cptProdSchwartz Fin.elim0)
      rw [Q.hState_zero, cptProdSchwartz, schwartzProdOfCpt_apply]
      simp
    rw [hΩ_eq, core_wightmanFieldOp_apply_prod]
  · intro φ u v
    -- Induct on `u` then `v` over `BorchersProdSet Q`
    have hprod_u : ∀ (r : ℕ) (g : Fin r → CptTest4D) (v' : BorchersDomain Q),
        ⟪borchersProdState Q g, (core_wightmanFieldOp Q φ v').1⟫_ℂ =
          ⟪(core_wightmanFieldOp Q φ.conj
            ⟨borchersProdState Q g, Submodule.subset_span ⟨r, g, rfl⟩⟩).1, v'.1⟫_ℂ := by
      intro r g v'
      rw [core_wightmanFieldOp_apply_prod]
      refine Submodule.span_induction
        (p := fun x hx ↦ ⟪borchersProdState Q g, (core_wightmanFieldOp Q φ ⟨x, hx⟩).1⟫_ℂ =
          ⟪borchersProdState Q (cptCons φ.conj g), x⟫_ℂ) ?_ ?_ ?_ ?_ v'.2
      · rintro _ ⟨s, f, rfl⟩
        rw [core_wightmanFieldOp_apply_prod]
        exact borchersProdState_cons_adjoint Q φ g f
      · change ⟪borchersProdState Q g, (core_wightmanFieldOp Q φ 0).1⟫_ℂ = _
        rw [map_zero, ZeroMemClass.coe_zero, inner_zero_right, inner_zero_right]
      · intro x y hx hy ihx ihy
        have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : BorchersDomain Q) =
            ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hadd, map_add, Submodule.coe_add, inner_add_right, inner_add_right, ihx, ihy]
      · intro c x hx ihx
        have hsm : (⟨c • x, Submodule.smul_mem _ c hx⟩ : BorchersDomain Q) =
            c • ⟨x, hx⟩ := rfl
        rw [hsm, map_smul, SetLike.val_smul, inner_smul_right, inner_smul_right, ihx]
    refine Submodule.span_induction
      (p := fun x hx ↦ ⟪x, (core_wightmanFieldOp Q φ v).1⟫_ℂ =
        ⟪(core_wightmanFieldOp Q φ.conj ⟨x, hx⟩).1, v.1⟫_ℂ) ?_ ?_ ?_ ?_ u.2
    · rintro _ ⟨r, g, rfl⟩
      exact hprod_u r g v
    · change ⟪(0 : Q.H), _⟫_ℂ = ⟪(core_wightmanFieldOp Q φ.conj 0).1, _⟫_ℂ
      rw [map_zero, ZeroMemClass.coe_zero, inner_zero_left, inner_zero_left]
    · intro x y hx hy ihx ihy
      have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : BorchersDomain Q) =
          ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd, map_add, Submodule.coe_add, inner_add_left, inner_add_left, ihx, ihy]
    · intro c x hx ihx
      have hsm : (⟨c • x, Submodule.smul_mem _ c hx⟩ : BorchersDomain Q) =
          c • ⟨x, hx⟩ := rfl
      rw [hsm, map_smul, SetLike.val_smul, inner_smul_left, inner_smul_left, ihx]
  · intro g φ v
    refine Submodule.span_induction
      (p := fun x hx ↦ Q.U_poincare g (core_wightmanFieldOp Q φ ⟨x, hx⟩).1 =
        (core_wightmanFieldOp Q (φ.poincareAct g)
          ⟨Q.U_poincare g x, poincare_mem_borchersDomain Q g ⟨x, hx⟩⟩).1) ?_ ?_ ?_ ?_ v.2
    · rintro _ ⟨r, f, rfl⟩
      rw [core_wightmanFieldOp_apply_prod, poincare_preserves_borchersProdState]
      have hsub : (⟨Q.U_poincare g (borchersProdState Q f),
            poincare_mem_borchersDomain Q g
              ⟨borchersProdState Q f, Submodule.subset_span ⟨r, f, rfl⟩⟩⟩ : BorchersDomain Q) =
          ⟨borchersProdState Q (fun k ↦ (f k).poincareAct g),
            Submodule.subset_span ⟨r, fun k ↦ (f k).poincareAct g, rfl⟩⟩ := by
        apply Subtype.ext
        exact poincare_preserves_borchersProdState Q g f
      rw [hsub, core_wightmanFieldOp_apply_prod]
      congr 1
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · change Q.U_poincare g (core_wightmanFieldOp Q φ 0).1 =
        (core_wightmanFieldOp Q (φ.poincareAct g) ⟨Q.U_poincare g 0, _⟩).1
      have h0 : (⟨Q.U_poincare g 0, poincare_mem_borchersDomain Q g 0⟩ : BorchersDomain Q) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero, map_zero, ZeroMemClass.coe_zero, map_zero]
    · intro x y hx hy ihx ihy
      have h1 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : BorchersDomain Q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      have h2 : (⟨Q.U_poincare g (x + y),
            poincare_mem_borchersDomain Q g ⟨x + y, Submodule.add_mem _ hx hy⟩⟩ : BorchersDomain Q) =
          ⟨Q.U_poincare g x, poincare_mem_borchersDomain Q g ⟨x, hx⟩⟩ +
          ⟨Q.U_poincare g y, poincare_mem_borchersDomain Q g ⟨y, hy⟩⟩ := by
        apply Subtype.ext; simp [map_add]
      have hL := congrArg (fun z : BorchersDomain Q ↦ Q.U_poincare g (core_wightmanFieldOp Q φ z).1) h1
      have hR := congrArg (fun z : BorchersDomain Q ↦ (core_wightmanFieldOp Q (φ.poincareAct g) z).1) h2
      rw [hL, hR, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, ihx, ihy]
    · intro c x hx ihx
      have h1 : (⟨c • x, Submodule.smul_mem _ c hx⟩ : BorchersDomain Q) = c • ⟨x, hx⟩ := rfl
      have h2 : (⟨Q.U_poincare g (c • x),
            poincare_mem_borchersDomain Q g ⟨c • x, Submodule.smul_mem _ c hx⟩⟩ : BorchersDomain Q) =
          c • ⟨Q.U_poincare g x, poincare_mem_borchersDomain Q g ⟨x, hx⟩⟩ := by
        apply Subtype.ext; simp [map_smul]
      have hL := congrArg (fun z : BorchersDomain Q ↦ Q.U_poincare g (core_wightmanFieldOp Q φ z).1) h1
      have hR := congrArg (fun z : BorchersDomain Q ↦ (core_wightmanFieldOp Q (φ.poincareAct g) z).1) h2
      rw [hL, hR, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, map_smul, ihx]
  · intro f g hsep v
    refine Submodule.span_induction
      (p := fun x hx ↦
        core_wightmanFieldOp Q f (core_wightmanFieldOp Q g ⟨x, hx⟩) =
          core_wightmanFieldOp Q g (core_wightmanFieldOp Q f ⟨x, hx⟩)) ?_ ?_ ?_ ?_ v.2
    · rintro _ ⟨r, h, rfl⟩
      apply Subtype.ext
      have hfg : (core_wightmanFieldOp Q f
          (core_wightmanFieldOp Q g
            ⟨borchersProdState Q h, Submodule.subset_span ⟨r, h, rfl⟩⟩)).1 =
          borchersProdState Q (cptCons f (cptCons g h)) := by
        have hg_eq : core_wightmanFieldOp Q g
            ⟨borchersProdState Q h, Submodule.subset_span ⟨r, h, rfl⟩⟩ =
            ⟨borchersProdState Q (cptCons g h), Submodule.subset_span ⟨r + 1, cptCons g h, rfl⟩⟩ :=
          Subtype.ext (core_wightmanFieldOp_apply_prod Q g h)
        rw [hg_eq, core_wightmanFieldOp_apply_prod]
      have hgf : (core_wightmanFieldOp Q g
          (core_wightmanFieldOp Q f
            ⟨borchersProdState Q h, Submodule.subset_span ⟨r, h, rfl⟩⟩)).1 =
          borchersProdState Q (cptCons g (cptCons f h)) := by
        have hf_eq : core_wightmanFieldOp Q f
            ⟨borchersProdState Q h, Submodule.subset_span ⟨r, h, rfl⟩⟩ =
            ⟨borchersProdState Q (cptCons f h), Submodule.subset_span ⟨r + 1, cptCons f h, rfl⟩⟩ :=
          Subtype.ext (core_wightmanFieldOp_apply_prod Q f h)
        rw [hf_eq, core_wightmanFieldOp_apply_prod]
      rw [hfg, hgf]
      -- Show `d := borchersProdState Q (cptCons f (cptCons g h)) - borchersProdState Q (cptCons g (cptCons f h)) = 0`
      -- by proving `⟪u, d⟫ = 0` for every product state `u` using `Q.hWightman_locality` at slot `s`!
      have hinner_eq : ∀ {s : ℕ} (u : Fin s → CptTest4D),
          ⟪borchersProdState Q u, borchersProdState Q (cptCons f (cptCons g h))⟫_ℂ =
            ⟪borchersProdState Q u, borchersProdState Q (cptCons g (cptCons f h))⟫_ℂ := by
        intro s u
        rw [borchersProdState_inner, borchersProdState_inner]
        let idx : Fin (s + (r + 1 + 1)) := ⟨s, by omega⟩
        have hidx : idx.1 + 1 < s + (r + 1 + 1) := by dsimp [idx]; omega
        have hloc := Q.hWightman_locality (s + (r + 1 + 1)) idx hidx
          (schwartzProdOfCpt (s + (r + 1 + 1))
            (max (cptTupleMaxR u) (cptTupleMaxR (cptCons f (cptCons g h))))
            (starRevAppend (fun k ↦ (u k).fn) (fun k ↦ (cptCons f (cptCons g h) k).fn))
            (lt_of_lt_of_le (cptTupleMaxR_pos u) (le_max_left _ _))
            (starRevAppend_bdd
              (fun k v hv ↦ (cptTupleMaxR_bdd u k v hv).trans
                (pow_le_pow_left₀ (cptTupleMaxR_pos u).le (le_max_left _ _) 2))
              (fun k v hv ↦ (cptTupleMaxR_bdd (cptCons f (cptCons g h)) k v hv).trans
                (pow_le_pow_left₀ (cptTupleMaxR_pos _).le (le_max_right _ _) 2))))
          (by
            intro x hx
            rw [schwartzProdOfCpt_apply] at hx
            have hfac : ∀ k : Fin (s + (r + 1 + 1)),
                starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons f (cptCons g h) j).fn) k (x k) ≠ 0 := by
              intro k h0
              exact hx (Finset.prod_eq_zero (Finset.mem_univ k) h0)
            have hf_ne : f.fn (x idx) ≠ 0 := by
              have h1 := hfac idx
              have heq_idx : idx = Fin.natAdd s (0 : Fin (r + 1 + 1)) := by ext; simp [idx]
              rw [heq_idx] at h1
              simpa [starRevAppend, Fin.append_right, cptCons, heq_idx] using h1
            have hg_ne : g.fn (x ⟨idx.1 + 1, hidx⟩) ≠ 0 := by
              have h1 := hfac ⟨idx.1 + 1, hidx⟩
              have heq_idx1 : (⟨idx.1 + 1, hidx⟩ : Fin (s + (r + 1 + 1))) =
                  Fin.natAdd s ((0 : Fin (r + 1)).succ) := by ext; simp [idx]
              rw [heq_idx1] at h1
              simpa [starRevAppend, Fin.append_right, cptCons, heq_idx1] using h1
            exact hsep (x idx) (x ⟨idx.1 + 1, hidx⟩) hf_ne hg_ne)
        rw [← hloc]
        congr 1
        ext x
        change (∏ k : Fin (s + (r + 1 + 1)),
          starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons f (cptCons g h) j).fn) k
            (x (Equiv.swap idx ⟨idx.1 + 1, hidx⟩ k))) =
          ∏ k : Fin (s + (r + 1 + 1)),
          starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons g (cptCons f h) j).fn) k (x k)
        refine Equiv.prod_comp (Equiv.swap idx ⟨idx.1 + 1, hidx⟩) _ |>.symm.trans ?_
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp only [Equiv.swap_apply_self]
        by_cases hk1 : k = idx
        · subst hk1
          have he1 : idx = Fin.natAdd s (0 : Fin (r + 1 + 1)) := by ext; simp [idx]
          have he2 : (⟨idx.1 + 1, hidx⟩ : Fin (s + (r + 1 + 1))) =
              Fin.natAdd s ((0 : Fin (r + 1)).succ) := by ext; simp [idx]
          rw [Equiv.swap_apply_left]
          have hL : starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons f (cptCons g h) j).fn)
              ⟨idx.1 + 1, hidx⟩ = g.fn := by
            rw [he2]; simp [starRevAppend, Fin.append_right, cptCons]
          have hR : starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons g (cptCons f h) j).fn)
              idx = g.fn := by
            rw [he1]; simp [starRevAppend, Fin.append_right, cptCons]
          rw [hL, hR]
        · by_cases hk2 : k = ⟨idx.1 + 1, hidx⟩
          · subst hk2
            have he1 : idx = Fin.natAdd s (0 : Fin (r + 1 + 1)) := by ext; simp [idx]
            have he2 : (⟨idx.1 + 1, hidx⟩ : Fin (s + (r + 1 + 1))) =
                Fin.natAdd s ((0 : Fin (r + 1)).succ) := by ext; simp [idx]
            rw [Equiv.swap_apply_right]
            have hL : starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons f (cptCons g h) j).fn)
                idx = f.fn := by
              rw [he1]; simp [starRevAppend, Fin.append_right, cptCons]
            have hR : starRevAppend (fun i ↦ (u i).fn) (fun j ↦ (cptCons g (cptCons f h) j).fn)
                ⟨idx.1 + 1, hidx⟩ = f.fn := by
              rw [he2]; simp [starRevAppend, Fin.append_right, cptCons]
            rw [hL, hR]
          · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
            revert hk1 hk2
            refine Fin.addCases (fun i _ _ ↦ ?_) (fun j hk1 hk2 ↦ ?_) k
            · simp [starRevAppend, Fin.append_left]
            · cases j using Fin.cases with
              | zero =>
                exfalso; apply hk1; ext; simp [idx]
              | succ j' =>
                cases j' using Fin.cases with
                | zero =>
                  exfalso; apply hk2; ext; simp [idx]
                | succ j'' =>
                  simp [starRevAppend, Fin.append_right, cptCons]
      set a := borchersProdState Q (cptCons f (cptCons g h))
      set b := borchersProdState Q (cptCons g (cptCons f h))
      have hnorm0 : ⟪a - b, a - b⟫_ℂ = 0 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          hinner_eq (cptCons f (cptCons g h)), hinner_eq (cptCons g (cptCons f h))]
        ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
    · change core_wightmanFieldOp Q f (core_wightmanFieldOp Q g 0) =
        core_wightmanFieldOp Q g (core_wightmanFieldOp Q f 0)
      simp
    · intro x y hx hy ihx ihy
      have h1 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : BorchersDomain Q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h1, map_add, map_add, map_add, map_add, ihx, ihy]
    · intro c x hx ihx
      have h1 : (⟨c • x, Submodule.smul_mem _ c hx⟩ : BorchersDomain Q) = c • ⟨x, hx⟩ := rfl
      rw [h1, map_smul, map_smul, map_smul, map_smul, ihx]


/-! ## Section 4. `BP-E3`–`BP-E7`, Clay Spec `CS-K57'` Equal-Time Exponential Clustering, &
    Full `TriedSolution5` + `TriedSolution6` Salvage
    (pasted-blueprint labels `BP-E3`..`BP-E7`, distinct from `ClaySpec §56 TubeWall` `CS-E3`..`CS-E7`) -/

/-! ### Subsection 4a. `BP-E3` & `BP-E4`: Stone Four-Momentum Generators `H, P` & Forward Light-Cone Spectrum -/

/-- The Stone dense domain `FiberStoneDomain F` inside `fiberHilbert F = ℂ ⊕₂ L²(Ξ, ν; ℂ)`:
    vectors `(c, ψ)` whose momentum-weighted components `ξ ↦ (π ξ μ : ℂ) * ψ ξ` remain in `L²(ν)`. -/
def FiberStoneDomain {Δ : ℝ} (F : MassShellFiber4D Δ) : Set (fiberHilbert F) :=
  {u : fiberHilbert F |
    ∀ μ : Fin 4, MemLp (fun ξ : F.Ξ ↦ ((F.π ξ μ : ℝ) : ℂ) * (WithLp.ofLp u).2 ξ) 2 F.ν}

/-- Concrete Stone four-momentum generator `P_μ` (`μ = 0` Hamiltonian `H`, `μ = 1,2,3` spatial
    momentum `P_k`) acting by multiplication by `π ξ μ` on `L²(Ξ, ν; ℂ)` and `0` on the vacuum. -/
def fiberFourMomentumGen {Δ : ℝ} (F : MassShellFiber4D Δ) (μ : Fin 4)
    (u : fiberHilbert F) (hu : u ∈ FiberStoneDomain F) : fiberHilbert F :=
  WithLp.toLp 2 ((0 : ℂ), (hu μ).toLp (fun ξ : F.Ξ ↦ ((F.π ξ μ : ℝ) : ℂ) * (WithLp.ofLp u).2 ξ))

lemma fiberVacuum_mem_stoneDomain {Δ : ℝ} (F : MassShellFiber4D Δ) :
    fiberVacuum F ∈ FiberStoneDomain F := by
  intro μ
  have hzero : (fun ξ : F.Ξ ↦ ((F.π ξ μ : ℝ) : ℂ) * (WithLp.ofLp (fiberVacuum F)).2 ξ) =ᵐ[F.ν]
      (0 : F.Ξ → ℂ) := by
    have h0 : ((WithLp.ofLp (fiberVacuum F)).2 : F.Ξ → ℂ) =ᵐ[F.ν] 0 := Lp.coeFn_zero ℂ 2 F.ν
    filter_upwards [h0] with ξ hξ
    change ((F.π ξ μ : ℝ) : ℂ) * ((WithLp.ofLp (fiberVacuum F)).2 : F.Ξ → ℂ) ξ = 0
    rw [hξ]
    simp
  exact (MemLp.zero (p := 2) (μ := F.ν)).ae_eq hzero.symm

/-- **`BP-E3` & `BP-E4` Stone Self-Adjoint Four-Momentum Generators & Forward-Cone Spectrum
    (`fiberFourMomentumGen_stone_hermitian_cone_and_boost_weld`):**
    On `OffDiagOSWightmanWeld4D.fiberHilbert F` (`F : MassShellFiber4D Δ`, `0 < Δ`):
    1. Vacuum annihilation `fiberFourMomentumGen F μ (fiberVacuum F) _ = 0`;
    2. Exact Hermitian symmetry `⟪u, P_μ v⟫_ℂ = ⟪P_μ u, v⟫_ℂ` on `FiberStoneDomain F`;
    3. Energy positivity & strict mass-gap expectation floor on `Ω^⊥`:
       `Δ * ‖u_⊥‖ ^ 2 ≤ (⟪u, H u⟫_ℂ).re` and `0 ≤ (⟪u, H u⟫_ℂ).re`;
    4. Relativistic forward light-cone spectrum `‖(⟪u, P_1 u⟫.re, ⟪u, P_2 u⟫.re, ⟪u, P_3 u⟫.re)‖₂ ≤ (⟪u, H u⟫).re`;
    5. Direct weld to `OSBoostForwardCone4D.positive_energy_and_lorentz_implies_forward_cone` and
       `OSBoostForwardCone4D.mass_gap_and_lorentz_implies_mass_shell`! -/
theorem fiberFourMomentumGen_stone_hermitian_cone_and_boost_weld
    {Δ : ℝ} (hΔ : 0 < Δ) (F : MassShellFiber4D Δ) :
    -- (1) Vacuum annihilation
    (∀ μ : Fin 4, fiberFourMomentumGen F μ (fiberVacuum F) (fiberVacuum_mem_stoneDomain F) = 0) ∧
    -- (2) Hermitian symmetry of every generator P_μ on FiberStoneDomain F
    (∀ (μ : Fin 4) (u v : fiberHilbert F) (hu : u ∈ FiberStoneDomain F) (hv : v ∈ FiberStoneDomain F),
      ⟪u, fiberFourMomentumGen F μ v hv⟫_ℂ = ⟪fiberFourMomentumGen F μ u hu, v⟫_ℂ) ∧
    -- (3) Strict mass-gap expectation floor & forward light-cone spectrum H ≥ ‖P‖
    (∀ (u : fiberHilbert F) (hu : u ∈ FiberStoneDomain F),
      let E : ℝ := (⟪u, fiberFourMomentumGen F 0 u hu⟫_ℂ).re
      let P1 : ℝ := (⟪u, fiberFourMomentumGen F 1 u hu⟫_ℂ).re
      let P2 : ℝ := (⟪u, fiberFourMomentumGen F 2 u hu⟫_ℂ).re
      let P3 : ℝ := (⟪u, fiberFourMomentumGen F 3 u hu⟫_ℂ).re
      0 ≤ E ∧
      Δ * ‖(WithLp.ofLp u).2‖ ^ 2 ≤ E ∧
      P1 ^ 2 + P2 ^ 2 + P3 ^ 2 ≤ E ^ 2) ∧
    -- (4) Direct weld to OSBoostForwardCone4D Lorentz boost support theorems
    (∀ (μ : Measure Spacetime4),
      (∀ Λ : ProperOrthochronousLorentz4, μ {p : Spacetime4 | (Matrix.mulVec Λ.mat p) 0 < 0} = 0) →
      μ (ClosedForwardCone4D)ᶜ = 0) ∧
    (∀ (μ : Measure Spacetime4),
      (∀ Λ : ProperOrthochronousLorentz4, μ {p : Spacetime4 | (Matrix.mulVec Λ.mat p) 0 < Δ} = 0) →
      μ (PositiveMassShell4D Δ)ᶜ = 0) := by
  have hinner_formula : ∀ (μ : Fin 4) (u v : fiberHilbert F) (hv : v ∈ FiberStoneDomain F),
      ⟪u, fiberFourMomentumGen F μ v hv⟫_ℂ =
        ∫ ξ : F.Ξ, ((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp u).2 ξ) * (WithLp.ofLp v).2 ξ) ∂F.ν := by
    intro μ u v hv
    unfold fiberFourMomentumGen
    rw [WithLp.prod_inner_apply]
    simp only [inner_zero_right, zero_add]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hv μ).coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, starRingEnd_apply]
    ring
  refine ⟨?_, ?_, ?_,
    fun μ h ↦ positive_energy_and_lorentz_implies_forward_cone μ h,
    fun μ h ↦ mass_gap_and_lorentz_implies_mass_shell μ hΔ h⟩
  · intro μ
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    apply Lp.ext
    filter_upwards [(fiberVacuum_mem_stoneDomain F μ).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 F.ν] with ξ hξ h0
    change ((fiberVacuum_mem_stoneDomain F μ).toLp _ : F.Ξ → ℂ) ξ = (0 : Lp ℂ 2 F.ν) ξ
    rw [hξ, h0]
    have hv0 : ((WithLp.ofLp (fiberVacuum F)).2 : F.Ξ → ℂ) = (0 : Lp ℂ 2 F.ν) := rfl
    rw [hv0, h0]
    simp
  · intro μ u v hu hv
    rw [hinner_formula μ u v hv]
    have hswap : ⟪fiberFourMomentumGen F μ u hu, v⟫_ℂ =
        conj ⟪v, fiberFourMomentumGen F μ u hu⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hswap, hinner_formula μ v u hu]
    have hint : Integrable (fun ξ : F.Ξ ↦
        ((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp v).2 ξ) * (WithLp.ofLp u).2 ξ)) F.ν := by
      have h1 := L2.integrable_inner (𝕜 := ℂ) (WithLp.ofLp v).2 ((hu μ).toLp _)
      refine h1.congr ?_
      filter_upwards [(hu μ).coeFn_toLp] with ξ hξ
      rw [RCLike.inner_apply, hξ]
      ring
    have hconj_int : conj (∫ ξ : F.Ξ,
          ((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp v).2 ξ) * (WithLp.ofLp u).2 ξ) ∂F.ν) =
        ∫ ξ : F.Ξ, conj (((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp v).2 ξ) * (WithLp.ofLp u).2 ξ)) ∂F.ν :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
    rw [hconj_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · intro u hu
    dsimp only
    have hre_formula : ∀ μ : Fin 4,
        (⟪u, fiberFourMomentumGen F μ u hu⟫_ℂ).re =
          ∫ ξ : F.Ξ, F.π ξ μ * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := by
      intro μ
      rw [hinner_formula μ u u hu]
      have hint : Integrable (fun ξ : F.Ξ ↦
          ((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp u).2 ξ) * (WithLp.ofLp u).2 ξ)) F.ν := by
        have h1 := L2.integrable_inner (𝕜 := ℂ) (WithLp.ofLp u).2 ((hu μ).toLp _)
        refine h1.congr ?_
        filter_upwards [(hu μ).coeFn_toLp] with ξ hξ
        rw [RCLike.inner_apply, hξ]
        ring
      have hre := (Complex.reCLM.integral_comp_comm hint).symm
      change Complex.reCLM _ = _
      rw [hre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      change (((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp u).2 ξ) * (WithLp.ofLp u).2 ξ)).re = _
      rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hInt_mu : ∀ μ : Fin 4,
        Integrable (fun ξ : F.Ξ ↦ F.π ξ μ * ‖(WithLp.ofLp u).2 ξ‖ ^ 2) F.ν := by
      intro μ
      have hint : Integrable (fun ξ : F.Ξ ↦
          ((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp u).2 ξ) * (WithLp.ofLp u).2 ξ)) F.ν := by
        have h1 := L2.integrable_inner (𝕜 := ℂ) (WithLp.ofLp u).2 ((hu μ).toLp _)
        refine h1.congr ?_
        filter_upwards [(hu μ).coeFn_toLp] with ξ hξ
        rw [RCLike.inner_apply, hξ]
        ring
      refine (Complex.reCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
      change (((F.π ξ μ : ℝ) : ℂ) * (conj ((WithLp.ofLp u).2 ξ) * (WithLp.ofLp u).2 ξ)).re = _
      rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hnorm_sq : ∫ ξ : F.Ξ, ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν = ‖(WithLp.ofLp u).2‖ ^ 2 := by
      have h := congrArg Complex.re (L2.inner_def (WithLp.ofLp u).2 (WithLp.ofLp u).2)
      rw [inner_self_eq_norm_sq_to_K] at h
      change (((‖(WithLp.ofLp u).2‖ : ℝ) : ℂ) ^ 2).re = _ at h
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
      have hint_in := L2.integrable_inner (𝕜 := ℂ) (WithLp.ofLp u).2 (WithLp.ofLp u).2
      have hre : (∫ x : F.Ξ, ⟪(WithLp.ofLp u).2 x, (WithLp.ofLp u).2 x⟫_ℂ ∂F.ν).re =
          ∫ x : F.Ξ, (⟪(WithLp.ofLp u).2 x, (WithLp.ofLp u).2 x⟫_ℂ).re ∂F.ν :=
        (Complex.reCLM.integral_comp_comm hint_in).symm
      rw [h, hre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]
      change ‖(WithLp.ofLp u).2 ξ‖ ^ 2 = (((‖(WithLp.ofLp u).2 ξ‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hInt_norm_sq : Integrable (fun ξ : F.Ξ ↦ ‖(WithLp.ofLp u).2 ξ‖ ^ 2) F.ν :=
      (Lp.memLp (WithLp.ofLp u).2).norm.integrable_sq
    have hE_ge : Δ * ‖(WithLp.ofLp u).2‖ ^ 2 ≤ (⟪u, fiberFourMomentumGen F 0 u hu⟫_ℂ).re := by
      rw [hre_formula 0, ← hnorm_sq, ← integral_const_mul]
      refine integral_mono_ae (hInt_norm_sq.const_mul Δ) (hInt_mu 0) ?_
      filter_upwards [F.hπ_shell] with ξ hξ
      have h0 : Δ ≤ F.π ξ 0 := le_energy_of_mem_shell hΔ hξ
      exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
    have hE_nn : 0 ≤ (⟪u, fiberFourMomentumGen F 0 u hu⟫_ℂ).re :=
      le_trans (mul_nonneg hΔ.le (sq_nonneg _)) hE_ge
    refine ⟨hE_nn, hE_ge, ?_⟩
    -- Prove `P1^2 + P2^2 + P3^2 ≤ E^2` by testing against unit vector `v = (P1, P2, P3)`
    set E := (⟪u, fiberFourMomentumGen F 0 u hu⟫_ℂ).re
    set P1 := (⟪u, fiberFourMomentumGen F 1 u hu⟫_ℂ).re
    set P2 := (⟪u, fiberFourMomentumGen F 2 u hu⟫_ℂ).re
    set P3 := (⟪u, fiberFourMomentumGen F 3 u hu⟫_ℂ).re
    set R := Real.sqrt (P1 ^ 2 + P2 ^ 2 + P3 ^ 2)
    have hR_sq : R ^ 2 = P1 ^ 2 + P2 ^ 2 + P3 ^ 2 := Real.sq_sqrt (by positivity)
    have hR_le_E : R ^ 2 ≤ R * E := by
      have hcomb : P1 * P1 + P2 * P2 + P3 * P3 =
          ∫ ξ : F.Ξ, (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3) *
            ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := by
        have hP1 : P1 = ∫ ξ : F.Ξ, F.π ξ 1 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := hre_formula 1
        have hP2 : P2 = ∫ ξ : F.Ξ, F.π ξ 2 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := hre_formula 2
        have hP3 : P3 = ∫ ξ : F.Ξ, F.π ξ 3 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := hre_formula 3
        calc P1 * P1 + P2 * P2 + P3 * P3
            = P1 * (∫ ξ : F.Ξ, F.π ξ 1 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν) +
              P2 * (∫ ξ : F.Ξ, F.π ξ 2 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν) +
              P3 * (∫ ξ : F.Ξ, F.π ξ 3 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν) := by
                rw [← hP1, ← hP2, ← hP3]
          _ = ∫ ξ : F.Ξ, (P1 * (F.π ξ 1 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2) +
                P2 * (F.π ξ 2 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2) +
                P3 * (F.π ξ 3 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2)) ∂F.ν := by
                have hInt12 : Integrable (fun a : F.Ξ ↦
                    P1 * (F.π a 1 * ‖(WithLp.ofLp u).2 a‖ ^ 2) +
                    P2 * (F.π a 2 * ‖(WithLp.ofLp u).2 a‖ ^ 2)) F.ν :=
                  ((hInt_mu 1).const_mul P1).add ((hInt_mu 2).const_mul P2)
                rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
                  ← integral_add ((hInt_mu 1).const_mul P1) ((hInt_mu 2).const_mul P2),
                  ← integral_add hInt12 ((hInt_mu 3).const_mul P3)]
          _ = ∫ ξ : F.Ξ, (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3) *
                ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν :=
                integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
      have hRE : R * E = ∫ ξ : F.Ξ, (R * F.π ξ 0) * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := by
        have hE0 : E = ∫ ξ : F.Ξ, F.π ξ 0 * ‖(WithLp.ofLp u).2 ξ‖ ^ 2 ∂F.ν := hre_formula 0
        rw [hE0, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        ring
      have hsq_eq : R ^ 2 = P1 * P1 + P2 * P2 + P3 * P3 := by rw [hR_sq]; ring
      rw [hsq_eq, hcomb, hRE]
      refine integral_mono_ae
        ((((hInt_mu 1).const_mul P1).add ((hInt_mu 2).const_mul P2)).add ((hInt_mu 3).const_mul P3) |>.congr
          (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [Pi.add_apply]; ring))
        (((hInt_mu 0).const_mul R).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)) ?_
      filter_upwards [F.hπ_shell] with ξ hξ
      have hcs : P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3 ≤ R * F.π ξ 0 := by
        have hsq_p : (F.π ξ 1) ^ 2 + (F.π ξ 2) ^ 2 + (F.π ξ 3) ^ 2 ≤ (F.π ξ 0) ^ 2 := by
          have hmsq : 0 ≤ minkowskiSq4 (F.π ξ) := (sq_nonneg Δ).trans hξ.2
          unfold minkowskiSq4 at hmsq
          linarith
        have hlag : (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3) ^ 2 ≤
            (P1 ^ 2 + P2 ^ 2 + P3 ^ 2) * ((F.π ξ 1) ^ 2 + (F.π ξ 2) ^ 2 + (F.π ξ 3) ^ 2) := by
          nlinarith [sq_nonneg (P1 * F.π ξ 2 - P2 * F.π ξ 1),
            sq_nonneg (P1 * F.π ξ 3 - P3 * F.π ξ 1),
            sq_nonneg (P2 * F.π ξ 3 - P3 * F.π ξ 2)]
        have h1 : (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3) ^ 2 ≤ (R * F.π ξ 0) ^ 2 := by
          calc (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3) ^ 2
              ≤ R ^ 2 * ((F.π ξ 1) ^ 2 + (F.π ξ 2) ^ 2 + (F.π ξ 3) ^ 2) := by rwa [hR_sq]
            _ ≤ R ^ 2 * (F.π ξ 0) ^ 2 := mul_le_mul_of_nonneg_left hsq_p (sq_nonneg R)
            _ = (R * F.π ξ 0) ^ 2 := by ring
        have hnn : 0 ≤ R * F.π ξ 0 := mul_nonneg (Real.sqrt_nonneg _) hξ.1.le
        nlinarith [sq_nonneg (P1 * F.π ξ 1 + P2 * F.π ξ 2 + P3 * F.π ξ 3 - R * F.π ξ 0)]
      exact mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (P1 ^ 2 + P2 ^ 2 + P3 ^ 2)) with hR0 | hRpos
    · have hR0' : R = 0 := hR0.symm
      rw [← hR_sq, hR0']
      nlinarith
    · have hRE' : R ≤ E := by nlinarith
      rw [← hR_sq]
      exact pow_le_pow_left₀ hRpos.le hRE' 2


/-! ### Subsection 4b. Salvaged `TriedSolution5` Laplace–Fourier Spectral-Gap Theorems & Controls
    (delegating core `[0, Δ)` nullity to `Aperanton.OSBoostForwardCone4D.laplace_exp_decay_measure_Ico_eq_zero`) -/

/-- Exhaustion of the half-open sub-gap interval `[0, Δ)` by compact sub-intervals
    `[0, Δ - Δ / (k + 2)]` (`k : ℕ`) for `Δ > 0`. -/
theorem Ico_zero_eq_iUnion_Icc {Δ : ℝ} (hΔ : 0 < Δ) :
    Set.Ico (0 : ℝ) Δ = ⋃ k : ℕ, Set.Icc (0 : ℝ) (Δ - Δ / ((k : ℝ) + 2)) := by
  ext x
  simp only [Set.mem_Ico, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨hx0, hxΔ⟩
    have hgap : 0 < Δ - x := sub_pos.mpr hxΔ
    obtain ⟨k, hk⟩ := exists_nat_gt (Δ / (Δ - x))
    refine ⟨k, hx0, ?_⟩
    have hk2 : Δ / (Δ - x) < (k : ℝ) + 2 := by linarith
    have hmul : Δ < ((k : ℝ) + 2) * (Δ - x) := (div_lt_iff₀ hgap).mp hk2
    have hpos_k2 : 0 < (k : ℝ) + 2 := by positivity
    have hdiv : Δ / ((k : ℝ) + 2) < Δ - x := (div_lt_iff₀ hpos_k2).mpr (by linarith)
    linarith
  · rintro ⟨k, hx0, hxk⟩
    have hpos_div : 0 < Δ / ((k : ℝ) + 2) := div_pos hΔ (by positivity)
    exact ⟨hx0, by linarith⟩

/-- **Negative Control (`laplace_subgap_mass_forces_atTop_blowup`):**
    If a finite positive Borel measure `μ` assigns non-zero mass to `[0, Δ)`, then
    `exp(Δ * t) * ∫_{E ∈ [0, ∞)} exp(-t * E) dμ(E) → +∞` as `t → +∞`. -/
theorem laplace_subgap_mass_forces_atTop_blowup (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (hsub : μ (Set.Ico 0 Δ) ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (Δ * t) * ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ)
      Filter.atTop Filter.atTop := by
  have hex_k : ∃ k : ℕ, μ (Set.Icc 0 (Δ - Δ / ((k : ℝ) + 2))) ≠ 0 := by
    by_contra hall
    have hall_zero : ∀ k : ℕ, μ (Set.Icc 0 (Δ - Δ / ((k : ℝ) + 2))) = 0 :=
      fun k ↦ by_contra fun hk ↦ hall ⟨k, hk⟩
    apply hsub
    rw [Ico_zero_eq_iUnion_Icc hΔ]
    exact measure_iUnion_null hall_zero
  rcases hex_k with ⟨k, hk_ne⟩
  set E' : ℝ := Δ - Δ / ((k : ℝ) + 2)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hE'0 : 0 ≤ E' := by
    dsimp only [E']
    have hdiv_le : Δ / ((k : ℝ) + 2) ≤ Δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hE'Δ : E' < Δ := by
    dsimp only [E']
    have hdiv_pos : 0 < Δ / ((k : ℝ) + 2) := div_pos hΔ (by positivity)
    linarith
  have hm_pos : 0 < μ.real (Set.Icc 0 E') := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hk_ne (measure_ne_top μ _)
  have hlin_top : Filter.Tendsto (fun t : ℝ ↦ (Δ - E') * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hE'Δ) tendsto_id
  have hexp_top : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((Δ - E') * t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin_top
  have hlow_top : Filter.Tendsto
      (fun t : ℝ ↦ μ.real (Set.Icc 0 E') * Real.exp ((Δ - E') * t))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hm_pos hexp_top
  refine tendsto_atTop_mono' Filter.atTop ?_ hlow_top
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact OSBoostForwardCone4D.laplace_subgap_lower_bound μ hE'0 hE'Δ ht

/-- **Concrete Sub-Gap Countermodel (`dirac_half_gap_refutes_exp_decay`):**
    For every `Δ > 0`, `μ = Measure.dirac (Δ / 2)` refutes `≤ C * exp(-Δ * t)` for every `C : ℝ`. -/
theorem dirac_half_gap_refutes_exp_decay {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ : Measure ℝ := Measure.dirac (Δ / 2)
    μ (Set.Ico 0 Δ) = 1 ∧
    (∀ t : ℝ, (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) = Real.exp (-t * (Δ / 2))) ∧
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (Δ * t) * ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ)
      Filter.atTop Filter.atTop ∧
    (∀ C : ℝ, ¬ ∀ t : ℝ, 0 ≤ t →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) ≤ C * Real.exp (-Δ * t)) := by
  intro μ
  have hmem_Ico : Δ / 2 ∈ Set.Ico (0 : ℝ) Δ := ⟨by linarith, by linarith⟩
  have hmem_Ici : Δ / 2 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ Δ / 2; linarith
  have hμ_Ico : μ (Set.Ico 0 Δ) = 1 := dirac_apply_of_mem measurableSet_Ico hmem_Ico
  have hint_val : ∀ t : ℝ,
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) = Real.exp (-t * (Δ / 2)) := by
    intro t
    rw [dirac_restrict_of_mem measurableSet_Ici hmem_Ici, integral_dirac]
  have hblowup : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (Δ * t) * ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ)
      Filter.atTop Filter.atTop :=
    laplace_subgap_mass_forces_atTop_blowup μ hΔ (by rw [hμ_Ico]; exact one_ne_zero)
  refine ⟨hμ_Ico, hint_val, hblowup, fun C hdec ↦ ?_⟩
  have h0 := OSBoostForwardCone4D.laplace_exp_decay_measure_Ico_eq_zero μ hdec
  rw [hμ_Ico] at h0
  exact one_ne_zero h0

/-- **Static `E = 0` Degenerate-Sector Sieve Control (`dirac_zero_excited_refutes_exp_decay`):**
    `μ_⊥ = δ_0` satisfies `μ_⊥ (Set.Ioo 0 Δ) = 0` yet `μ_⊥ (Set.Ico 0 Δ) = 1`, refuting
    `≤ C * exp(-Δ * t)` for every `C : ℝ` and `Δ > 0`. -/
theorem dirac_zero_excited_refutes_exp_decay {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ_perp : Measure ℝ := Measure.dirac (0 : ℝ)
    μ_perp (Set.Ioo 0 Δ) = 0 ∧
    μ_perp (Set.Ico 0 Δ) = 1 ∧
    (∀ C : ℝ, ¬ ∀ t : ℝ, 0 ≤ t →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ_perp) ≤ C * Real.exp (-Δ * t)) := by
  intro μ_perp
  have hIoo : μ_perp (Set.Ioo 0 Δ) = 0 := dirac_apply_of_not_mem measurableSet_Ioo (by simp)
  have hIco : μ_perp (Set.Ico 0 Δ) = 1 := dirac_apply_of_mem measurableSet_Ico ⟨le_rfl, hΔ⟩
  refine ⟨hIoo, hIco, fun C hdec ↦ ?_⟩
  have h0 := OSBoostForwardCone4D.laplace_exp_decay_measure_Ico_eq_zero μ_perp hdec
  rw [hIco] at h0
  exact one_ne_zero h0

/-- **Sharpness Control for `μ (Set.Iio 0) = 0` (`negative_energy_blind_to_Ici_zero`):**
    `μ = δ_{-1}` satisfies `∫_{E ∈ [0, ∞)} exp(-t * E) dμ = 0 ≤ 0 * exp(-Δ * t)` yet `μ ((Ici Δ)ᶜ) = 1`. -/
theorem negative_energy_blind_to_Ici_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ : Measure ℝ := Measure.dirac (-1 : ℝ)
    (∀ t : ℝ, 0 ≤ t →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) ≤ 0 * Real.exp (-Δ * t)) ∧
    μ ((Set.Ici Δ)ᶜ) = 1 := by
  intro μ
  have hnot_Ici0 : (-1 : ℝ) ∉ Set.Ici (0 : ℝ) := by simp
  have hmem_compl : (-1 : ℝ) ∈ (Set.Ici Δ)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_Ici, not_le]; linarith
  refine ⟨fun t _ ↦ ?_, dirac_apply_of_mem measurableSet_Ici.compl hmem_compl⟩
  rw [dirac_restrict_of_not_mem measurableSet_Ici hnot_Ici0, integral_zero_measure, zero_mul]

private lemma restrict_Ici_zero_eq_restrict_Ici_of_Ico_null (μ : Measure ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hIco : μ (Set.Ico 0 Δ) = 0) :
    μ.restrict (Set.Ici (0 : ℝ)) = μ.restrict (Set.Ici Δ) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  apply le_antisymm
  · have hsub : s ∩ Set.Ici (0 : ℝ) ⊆ (s ∩ Set.Ici Δ) ∪ Set.Ico 0 Δ := by
      intro x hx
      rcases le_or_gt Δ x with hge | hlt
      · exact Or.inl ⟨hx.1, hge⟩
      · exact Or.inr ⟨hx.2, hlt⟩
    calc μ (s ∩ Set.Ici (0 : ℝ))
        ≤ μ ((s ∩ Set.Ici Δ) ∪ Set.Ico 0 Δ) := measure_mono hsub
      _ ≤ μ (s ∩ Set.Ici Δ) + μ (Set.Ico 0 Δ) := measure_union_le _ _
      _ = μ (s ∩ Set.Ici Δ) := by rw [hIco, add_zero]
  · exact measure_mono fun x hx ↦ ⟨hx.1, le_trans hΔ hx.2⟩

private lemma eq_restrict_Ici_of_compl_null (μ : Measure ℝ) {Δ : ℝ}
    (hcompl : μ ((Set.Ici Δ)ᶜ) = 0) :
    μ = μ.restrict (Set.Ici Δ) := by
  ext s hs
  rw [Measure.restrict_apply hs]
  apply le_antisymm
  · have hsub : s ⊆ (s ∩ Set.Ici Δ) ∪ (Set.Ici Δ)ᶜ := by
      intro x hx
      by_cases h : x ∈ Set.Ici Δ
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    calc μ s
        ≤ μ ((s ∩ Set.Ici Δ) ∪ (Set.Ici Δ)ᶜ) := measure_mono hsub
      _ ≤ μ (s ∩ Set.Ici Δ) + μ ((Set.Ici Δ)ᶜ) := measure_union_le _ _
      _ = μ (s ∩ Set.Ici Δ) := by rw [hcompl, add_zero]
  · exact measure_mono Set.inter_subset_left

/-- **Main Spectral-Gap Support Theorem (`laplace_exp_decay_spectral_gap_support`):**
    Delegates core `[0, Δ)` nullity to `OSBoostForwardCone4D.laplace_exp_decay_measure_Ico_eq_zero`
    and lifts it to full measure restriction `μ = μ.restrict (Set.Ici Δ)` and integral identities. -/
theorem laplace_exp_decay_spectral_gap_support (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Δ C : ℝ} (hΔ : 0 < Δ)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) ≤ C * Real.exp (-Δ * t)) :
    μ (Set.Ico 0 Δ) = 0 ∧
    (∀ f : ℝ → ℂ, ∫ E in Set.Ici (0 : ℝ), f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ) ∧
    (μ (Set.Iio 0) = 0 →
      μ ((Set.Ici Δ)ᶜ) = 0 ∧
      (∀ᵐ E ∂μ, Δ ≤ E) ∧
      (∀ f : ℝ → ℂ, ∫ E in Set.Ici (0 : ℝ), f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ) ∧
      (∀ f : ℝ → ℂ, ∫ E, f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ)) := by
  have hIco : μ (Set.Ico 0 Δ) = 0 := OSBoostForwardCone4D.laplace_exp_decay_measure_Ico_eq_zero μ hdecay
  have hrest_Ici : μ.restrict (Set.Ici (0 : ℝ)) = μ.restrict (Set.Ici Δ) :=
    restrict_Ici_zero_eq_restrict_Ici_of_Ico_null μ hΔ.le hIco
  have hint_Ici : ∀ f : ℝ → ℂ, ∫ E in Set.Ici (0 : ℝ), f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ :=
    fun f ↦ by rw [hrest_Ici]
  refine ⟨hIco, hint_Ici, fun hIio ↦ ?_⟩
  have hcompl : μ ((Set.Ici Δ)ᶜ) = 0 := by
    have hsub : (Set.Ici Δ)ᶜ ⊆ Set.Iio (0 : ℝ) ∪ Set.Ico 0 Δ := by
      intro x hx
      have hlt : x < Δ := not_le.mp hx
      rcases lt_or_ge x 0 with hx0 | hx0
      · exact Or.inl hx0
      · exact Or.inr ⟨hx0, hlt⟩
    refine nonpos_iff_eq_zero.mp ?_
    calc μ ((Set.Ici Δ)ᶜ)
        ≤ μ (Set.Iio (0 : ℝ) ∪ Set.Ico 0 Δ) := measure_mono hsub
      _ ≤ μ (Set.Iio (0 : ℝ)) + μ (Set.Ico 0 Δ) := measure_union_le _ _
      _ = 0 := by rw [hIio, hIco, add_zero]
  have hae : ∀ᵐ E ∂μ, Δ ≤ E := by rw [ae_iff]; exact hcompl
  have hrest_all : μ = μ.restrict (Set.Ici Δ) := eq_restrict_Ici_of_compl_null μ hcompl
  refine ⟨hcompl, hae, hint_Ici, fun f ↦ ?_⟩
  conv_lhs => rw [hrest_all]

/-- **Abstract Complex Hilbert Semigroup → Relativistic Positive-Energy Spectral-Gap Bridge
    (`hilbert_semigroup_to_positive_energy_spectral_gap`, salvaged from `TriedSolution5`).** -/
theorem hilbert_semigroup_to_positive_energy_spectral_gap
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (Ω : ℋ) (hΩ : ‖Ω‖ = 1)
    (P_perp : ℋ →L[ℂ] ℋ) (hP : ∀ φ : ℋ, P_perp φ = φ - ⟪Ω, φ⟫_ℂ • Ω)
    (T : ℝ → (ℋ →L[ℂ] ℋ)) (hTΩ : ∀ t : ℝ, 0 ≤ t → T t Ω = Ω)
    (U : ℝ → (ℋ →L[ℂ] ℋ)) (hUΩ : ∀ t : ℝ, U t Ω = Ω)
    {Δ : ℝ} (hΔ : 0 < Δ) (ψ : ℋ)
    (hT_gap : ∀ t : ℝ, 0 ≤ t → ‖T t (P_perp ψ)‖ ≤ Real.exp (-Δ * t) * ‖P_perp ψ‖)
    (μ_perp : Measure ℝ) [IsFiniteMeasure μ_perp]
    (hμ_supp : μ_perp (Set.Iio 0) = 0)
    (hLaplace : ∀ τ : ℝ, 0 ≤ τ →
      (⟪P_perp ψ, T τ (P_perp ψ)⟫_ℂ).re =
        ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ_perp)
    (hFourier : ∀ t : ℝ,
      ⟪ψ, U t ψ⟫_ℂ =
        ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 +
          ∫ E in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp) :
    let ν_ψ : Measure ℝ := ENNReal.ofReal (‖⟪Ω, ψ⟫_ℂ‖ ^ 2) • Measure.dirac 0 + μ_perp
    let F : ℂ → ℂ := fun z ↦
      ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ∫ E in Set.Ici (0 : ℝ), Complex.exp (-z * (E : ℂ)) ∂μ_perp
    (⟪Ω, P_perp ψ⟫_ℂ = 0 ∧ ‖ψ‖ ^ 2 = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 + ‖P_perp ψ‖ ^ 2 ∧
      (∀ t : ℝ, 0 ≤ t → ⟪Ω, T t Ω⟫_ℂ = 1) ∧ (∀ t : ℝ, ⟪Ω, U t Ω⟫_ℂ = 1)) ∧
    (μ_perp (Set.Ico 0 Δ) = 0 ∧ μ_perp ((Set.Ici Δ)ᶜ) = 0) ∧
    (ν_ψ (Set.Ioo 0 Δ) = 0 ∧ ν_ψ (({0} ∪ Set.Ici Δ)ᶜ) = 0) ∧
    ((∀ t : ℝ,
        ⟪ψ, U t ψ⟫_ℂ =
          ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 +
            ∫ E in Set.Ici Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp) ∧
      (∀ t : ℝ,
        ⟪ψ, U t ψ⟫_ℂ =
          ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂ν_ψ) ∧
      (∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
        0 ≤ (∑ p : Fin m, ∑ q : Fin m, conj (ξ p) * ξ q * ⟪ψ, U (s p - s q) ψ⟫_ℂ).re)) ∧
    (DifferentiableOn ℂ F {z : ℂ | 0 < z.re} ∧
      ContinuousOn F {z : ℂ | 0 ≤ z.re} ∧
      (∀ t : ℝ, F (Complex.I * (t : ℂ)) = ⟪ψ, U t ψ⟫_ℂ) ∧
      (∀ {z : ℂ}, 0 ≤ z.re →
        ‖F z - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2‖ ≤ μ_perp.real (Set.Ici Δ) * Real.exp (-Δ * z.re))) := by
  intro ν_ψ F
  obtain ⟨horth, hpyth⟩ := projPerp_orth_and_pythagoras hΩ hP ψ
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hTΩ_in : ∀ t : ℝ, 0 ≤ t → ⟪Ω, T t Ω⟫_ℂ = 1 := fun t ht ↦ by rw [hTΩ t ht, hΩ_inner]
  have hUΩ_in : ∀ t : ℝ, ⟪Ω, U t Ω⟫_ℂ = 1 := fun t ↦ by rw [hUΩ t, hΩ_inner]
  have hdecay : ∀ τ : ℝ, 0 ≤ τ →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ_perp) ≤
        ‖P_perp ψ‖ ^ 2 * Real.exp (-Δ * τ) := by
    intro τ hτ
    rw [← hLaplace τ hτ]
    calc (⟪P_perp ψ, T τ (P_perp ψ)⟫_ℂ).re
        ≤ ‖⟪P_perp ψ, T τ (P_perp ψ)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖P_perp ψ‖ * ‖T τ (P_perp ψ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖P_perp ψ‖ * (Real.exp (-Δ * τ) * ‖P_perp ψ‖) :=
          mul_le_mul_of_nonneg_left (hT_gap τ hτ) (norm_nonneg _)
      _ = ‖P_perp ψ‖ ^ 2 * Real.exp (-Δ * τ) := by ring
  obtain ⟨hIco, hint_Ici, hsupp_all⟩ := laplace_exp_decay_spectral_gap_support μ_perp hΔ hdecay
  obtain ⟨hcompl, _, _, hint_all⟩ := hsupp_all hμ_supp
  have hν_Ioo : ν_ψ (Set.Ioo 0 Δ) = 0 := by
    dsimp only [ν_ψ]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      dirac_apply_of_not_mem measurableSet_Ioo (by simp), mul_zero,
      nonpos_iff_eq_zero.mp ((measure_mono Set.Ioo_subset_Ico_self).trans hIco.le), add_zero]
  have hν_compl : ν_ψ (({0} ∪ Set.Ici Δ)ᶜ) = 0 := by
    dsimp only [ν_ψ]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hms : MeasurableSet (({(0 : ℝ)} ∪ Set.Ici Δ)ᶜ) :=
      ((measurableSet_singleton (0 : ℝ)).union measurableSet_Ici).compl
    have hdir0 : Measure.dirac (0 : ℝ) (({0} ∪ Set.Ici Δ)ᶜ) = 0 :=
      dirac_apply_of_not_mem hms (by simp)
    have hμ_sub : μ_perp (({(0 : ℝ)} ∪ Set.Ici Δ)ᶜ) = 0 := by
      have hsub : ({(0 : ℝ)} ∪ Set.Ici Δ)ᶜ ⊆ (Set.Ici Δ)ᶜ :=
        Set.compl_subset_compl.mpr Set.subset_union_right
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hcompl.le)
    rw [hdir0, mul_zero, hμ_sub, add_zero]
  have hFourier_gap : ∀ t : ℝ,
      ⟪ψ, U t ψ⟫_ℂ =
        ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 +
          ∫ E in Set.Ici Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp := fun t ↦ by
    rw [hFourier t, hint_Ici]
  have hFourier_full : ∀ t : ℝ,
      ⟪ψ, U t ψ⟫_ℂ = ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂ν_ψ := fun t ↦ by
    let μ₀ : Measure ℝ := ENNReal.ofReal (‖⟪Ω, ψ⟫_ℂ‖ ^ 2) • Measure.dirac 0
    have : IsFiniteMeasure μ₀ := ⟨by
      simp only [μ₀, Measure.smul_apply, smul_eq_mul,
        dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ 0), mul_one]
      exact ENNReal.ofReal_lt_top⟩
    change _ = ∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂(μ₀ + μ_perp)
    rw [integral_add_measure (integrable_cexp_neg_I_mul μ₀ t) (integrable_cexp_neg_I_mul μ_perp t)]
    have h0_eval : (∫ E : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ₀) =
        (‖⟪Ω, ψ⟫_ℂ‖ : ℂ) ^ 2 := by
      dsimp only [μ₀]
      rw [integral_smul_measure, integral_dirac, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_one, Complex.ofReal_pow]
    rw [h0_eval, hint_all, hFourier_gap t]
  have hposDef : ∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
      0 ≤ (∑ p : Fin m, ∑ q : Fin m, conj (ξ p) * ξ q * ⟪ψ, U (s p - s q) ψ⟫_ℂ).re := by
    intro m s ξ
    simp_rw [hFourier_full]
    have : IsFiniteMeasure ν_ψ := instIsFiniteMeasureFullSpectralMeasure Ω ψ μ_perp
    exact fourier_measure_posDef ν_ψ m s ξ
  obtain ⟨hF_holo, hF_cont⟩ := laplaceContinuation_holomorphic_and_continuous Ω ψ μ_perp
  have hF_bdry : ∀ t : ℝ, F (Complex.I * (t : ℂ)) = ⟪ψ, U t ψ⟫_ℂ := fun t ↦ by
    dsimp only [F]
    rw [hFourier t]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun E ↦ congrArg Complex.exp (by ring))
  have hF_decay : ∀ {z : ℂ}, 0 ≤ z.re →
      ‖F z - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2‖ ≤ μ_perp.real (Set.Ici Δ) * Real.exp (-Δ * z.re) := by
    intro z hz
    dsimp only [F]
    rw [add_sub_cancel_left, hint_Ici]
    have hint_Δ : IntegrableOn (fun E : ℝ ↦ Complex.exp (-z * (E : ℂ))) (Set.Ici Δ) μ_perp :=
      (integrableOn_cexp_neg_mul_Ici μ_perp hz).mono_set
        (fun E (hE : Δ ≤ E) ↦ show (0 : ℝ) ≤ E by linarith)
    have hpt : ∀ E ∈ Set.Ici Δ, ‖Complex.exp (-z * (E : ℂ))‖ ≤ Real.exp (-Δ * z.re) := by
      intro E hE
      have hE_ge : Δ ≤ E := hE
      rw [Complex.norm_exp]
      have hre : (-z * (E : ℂ)).re = -z.re * E := by simp [Complex.mul_re]
      rw [hre, Real.exp_le_exp]
      nlinarith
    calc ‖∫ E in Set.Ici Δ, Complex.exp (-z * (E : ℂ)) ∂μ_perp‖
        ≤ ∫ E in Set.Ici Δ, ‖Complex.exp (-z * (E : ℂ))‖ ∂μ_perp := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ici Δ, Real.exp (-Δ * z.re) ∂μ_perp :=
          setIntegral_mono_on hint_Δ.norm (integrable_const _) measurableSet_Ici hpt
      _ = μ_perp.real (Set.Ici Δ) * Real.exp (-Δ * z.re) := by rw [setIntegral_const, smul_eq_mul]
  exact ⟨⟨horth, hpyth, hTΩ_in, hUΩ_in⟩, ⟨hIco, hcompl⟩, ⟨hν_Ioo, hν_compl⟩,
    ⟨hFourier_gap, hFourier_full, hposDef⟩, ⟨hF_holo, hF_cont, hF_bdry, hF_decay⟩⟩

/-- General `Aperanton.OSData` semigroup-gap → spectral-support weld (salvaged from `TriedSolution5`). -/
theorem osData_semigroup_gap_spectral_support
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ φ : Aperanton.OSHilbert D,
      ⟪Aperanton.osVacuum D, φ⟫_ℝ = 0 →
      ‖Aperanton.osSemigroup D t φ‖ ≤ Real.exp (-Δ * t) * ‖φ‖)
    (ψ : Aperanton.OSHilbert D)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Iio 0) = 0)
    (hcorr : ∀ τ : ℝ, 0 ≤ τ →
      ⟪Aperanton.osPerp D ψ, Aperanton.osSemigroup D τ (Aperanton.osPerp D ψ)⟫_ℝ =
        ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ) :
    μ (Set.Ico 0 Δ) = 0 ∧
    μ ((Set.Ici Δ)ᶜ) = 0 ∧
    (∀ᵐ E ∂μ, Δ ≤ E) ∧
    (∀ f : ℝ → ℂ, ∫ E in Set.Ici (0 : ℝ), f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ) := by
  have horth : ⟪Aperanton.osVacuum D, Aperanton.osPerp D ψ⟫_ℝ = 0 :=
    (Aperanton.MultiPointOSWightman.osPerp_orth_and_norm_le D ψ).1
  have hdecay : ∀ τ : ℝ, 0 ≤ τ →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ) ≤
        ‖Aperanton.osPerp D ψ‖ ^ 2 * Real.exp (-Δ * τ) := by
    intro τ hτ
    rw [← hcorr τ hτ]
    have hnorm := hgap hτ (Aperanton.osPerp D ψ) horth
    calc ⟪Aperanton.osPerp D ψ, Aperanton.osSemigroup D τ (Aperanton.osPerp D ψ)⟫_ℝ
        ≤ ‖Aperanton.osPerp D ψ‖ * ‖Aperanton.osSemigroup D τ (Aperanton.osPerp D ψ)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖Aperanton.osPerp D ψ‖ * (Real.exp (-Δ * τ) * ‖Aperanton.osPerp D ψ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ‖Aperanton.osPerp D ψ‖ ^ 2 * Real.exp (-Δ * τ) := by ring
  obtain ⟨hIco, hint_Ici, hfull⟩ := laplace_exp_decay_spectral_gap_support μ hΔ hdecay
  obtain ⟨hcompl, hae, _, _⟩ := hfull hsupp
  exact ⟨hIco, hcompl, hae, hint_Ici⟩

/-- Direct weld to `Aperanton.EuclideanDatum.HasMassGap` (salvaged from `TriedSolution5`). -/
theorem euclideanDatum_hasMassGap_spectral_support
    (𝔇 : Aperanton.EuclideanDatum) {Δ : ℝ} (hgap : 𝔇.HasMassGap Δ)
    (ψ : Aperanton.OSHilbert 𝔇.toOSData)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hsupp : μ (Set.Iio 0) = 0)
    (hcorr : ∀ τ : ℝ, 0 ≤ τ →
      ⟪Aperanton.osPerp 𝔇.toOSData ψ,
        Aperanton.osSemigroup 𝔇.toOSData τ (Aperanton.osPerp 𝔇.toOSData ψ)⟫_ℝ =
          ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ) :
    μ (Set.Ico 0 Δ) = 0 ∧
    μ ((Set.Ici Δ)ᶜ) = 0 ∧
    (∀ᵐ E ∂μ, Δ ≤ E) ∧
    (∀ f : ℝ → ℂ, ∫ E in Set.Ici (0 : ℝ), f E ∂μ = ∫ E in Set.Ici Δ, f E ∂μ) :=
  osData_semigroup_gap_spectral_support 𝔇.toOSData hgap.1
    (fun {_t} ht φ hφ ↦ (hgap.2.1 ht φ hφ).1) ψ μ hsupp hcorr

/-- Complex vacuum-complement projection `P_⊥ : OSHilbertC D →L[ℂ] OSHilbertC D` on `OSRealTime.OSHilbertC D`. -/
def osPerpCLM {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Aperanton.OSData E) :
    Aperanton.OSRealTime.OSHilbertC D →L[ℂ] Aperanton.OSRealTime.OSHilbertC D :=
  ContinuousLinearMap.id ℂ (Aperanton.OSRealTime.OSHilbertC D) -
    (innerSL ℂ (Aperanton.OSRealTime.osVacuumC D)).smulRight (Aperanton.OSRealTime.osVacuumC D)

private lemma osPerpCLM_ofReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) (ψ : Aperanton.OSHilbert D) :
    osPerpCLM D (Aperanton.OSRealTime.Cx.ofReal ψ) =
      Aperanton.OSRealTime.Cx.ofReal (Aperanton.osPerp D ψ) := by
  change Aperanton.OSRealTime.Cx.ofReal ψ -
    ⟪Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D),
      Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ •
        Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D) =
    Aperanton.OSRealTime.Cx.ofReal
      (ψ - ⟪Aperanton.osVacuum D, ψ⟫_ℝ • Aperanton.osVacuum D)
  rw [Aperanton.OSRealTime.Cx.inner_ofReal, ← Aperanton.OSRealTime.Cx.ofReal_smul]
  ext <;> simp [Aperanton.OSRealTime.Cx.ofReal]

/-- Direct weld of `OSRealTime` (`OSHilbertC`, `osSemigroup`, `osRealTime`) to the spectral-gap bridge
    (salvaged from `TriedSolution5`). -/
theorem osRealTime_hilbert_spectral_gap_weld
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ φ : Aperanton.OSHilbert D,
      ⟪Aperanton.osVacuum D, φ⟫_ℝ = 0 →
      ‖Aperanton.osSemigroup D t φ‖ ≤ Real.exp (-Δ * t) * ‖φ‖)
    (ψ : Aperanton.OSHilbert D)
    (μ_perp : Measure ℝ) [IsFiniteMeasure μ_perp] (hμ_supp : μ_perp (Set.Iio 0) = 0)
    (hcorr : ∀ τ : ℝ, 0 ≤ τ →
      ⟪Aperanton.osPerp D ψ, Aperanton.osSemigroup D τ (Aperanton.osPerp D ψ)⟫_ℝ =
        ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ_perp)
    (hFourier : ∀ t : ℝ,
      ⟪Aperanton.OSRealTime.Cx.ofReal ψ,
        Aperanton.OSRealTime.osRealTime D t (Aperanton.OSRealTime.Cx.ofReal ψ)⟫_ℂ =
          ‖⟪Aperanton.OSRealTime.osVacuumC D, Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ‖ ^ 2 +
            ∫ E in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp) :
    let ν_ψ : Measure ℝ :=
      ENNReal.ofReal (‖⟪Aperanton.OSRealTime.osVacuumC D,
        Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ‖ ^ 2) • Measure.dirac 0 + μ_perp
    let F : ℂ → ℂ := fun z ↦
      ‖⟪Aperanton.OSRealTime.osVacuumC D, Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ‖ ^ 2 +
        ∫ E in Set.Ici (0 : ℝ), Complex.exp (-z * (E : ℂ)) ∂μ_perp
    μ_perp (Set.Ico 0 Δ) = 0 ∧
    μ_perp ((Set.Ici Δ)ᶜ) = 0 ∧
    ν_ψ (Set.Ioo 0 Δ) = 0 ∧
    (∀ t : ℝ,
      ⟪Aperanton.OSRealTime.Cx.ofReal ψ,
        Aperanton.OSRealTime.osRealTime D t (Aperanton.OSRealTime.Cx.ofReal ψ)⟫_ℂ =
          ‖⟪Aperanton.OSRealTime.osVacuumC D, Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ‖ ^ 2 +
            ∫ E in Set.Ici Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp) ∧
    (∀ {z : ℂ}, 0 ≤ z.re →
      ‖F z - ‖⟪Aperanton.OSRealTime.osVacuumC D, Aperanton.OSRealTime.Cx.ofReal ψ⟫_ℂ‖ ^ 2‖ ≤
        μ_perp.real (Set.Ici Δ) * Real.exp (-Δ * z.re)) := by
  have hΩ_norm : ‖Aperanton.OSRealTime.osVacuumC D‖ = 1 := by
    change ‖Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D)‖ = 1
    rw [Aperanton.OSRealTime.Cx.norm_ofReal, Aperanton.osVacuum_norm]
  have hTΩ : ∀ t : ℝ, 0 ≤ t →
      Aperanton.OSRealTime.Cx.map (Aperanton.osSemigroup D t)
        (Aperanton.OSRealTime.osVacuumC D) = Aperanton.OSRealTime.osVacuumC D := fun t ht ↦ by
    change Aperanton.OSRealTime.Cx.map (Aperanton.osSemigroup D t)
      (Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D)) = _
    rw [Aperanton.OSRealTime.Cx.map_ofReal, Aperanton.osSemigroup_vacuum D ht]; rfl
  have hT_gap : ∀ t : ℝ, 0 ≤ t →
      ‖Aperanton.OSRealTime.Cx.map (Aperanton.osSemigroup D t)
        (osPerpCLM D (Aperanton.OSRealTime.Cx.ofReal ψ))‖ ≤
        Real.exp (-Δ * t) * ‖osPerpCLM D (Aperanton.OSRealTime.Cx.ofReal ψ)‖ := fun t ht ↦ by
    rw [osPerpCLM_ofReal D ψ, Aperanton.OSRealTime.Cx.map_ofReal,
      Aperanton.OSRealTime.Cx.norm_ofReal, Aperanton.OSRealTime.Cx.norm_ofReal]
    exact hgap ht (Aperanton.osPerp D ψ) (Aperanton.MultiPointOSWightman.osPerp_orth_and_norm_le D ψ).1
  have hLap : ∀ τ : ℝ, 0 ≤ τ →
      (⟪osPerpCLM D (Aperanton.OSRealTime.Cx.ofReal ψ),
        Aperanton.OSRealTime.Cx.map (Aperanton.osSemigroup D τ)
          (osPerpCLM D (Aperanton.OSRealTime.Cx.ofReal ψ))⟫_ℂ).re =
        ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ_perp := fun τ hτ ↦ by
    rw [osPerpCLM_ofReal D ψ, Aperanton.OSRealTime.Cx.map_ofReal,
      Aperanton.OSRealTime.Cx.inner_ofReal, Complex.ofReal_re]
    exact hcorr τ hτ
  have hmain := hilbert_semigroup_to_positive_energy_spectral_gap
    (Aperanton.OSRealTime.osVacuumC D) hΩ_norm
    (osPerpCLM D) (fun _ ↦ rfl)
    (fun t ↦ Aperanton.OSRealTime.Cx.map (Aperanton.osSemigroup D t)) hTΩ
    (Aperanton.OSRealTime.osRealTime D) (Aperanton.OSRealTime.osRealTime_vacuum D)
    hΔ (Aperanton.OSRealTime.Cx.ofReal ψ) hT_gap μ_perp hμ_supp hLap hFourier
  exact ⟨hmain.2.1.1, hmain.2.1.2, hmain.2.2.1.1, hmain.2.2.2.1.1, hmain.2.2.2.2.2.2.2⟩

/-- Non-vacuous concrete instantiation on `twoStateMassiveOSData` (`Δ = 1`, salvaged from `TriedSolution5`). -/
theorem twoStateMassiveOSData_nonvacuous_fourier_laplace_witness :
    let D := Aperanton.LatticeGaugeModel4D.twoStateMassiveOSData
    let ψ₀ : Aperanton.OSHilbert D :=
      Aperanton.osVacuum D + Aperanton.OSRealTime.twoStateExcited
    let μ_perp : Measure ℝ := Measure.dirac (1 : ℝ)
    let ν_ψ₀ : Measure ℝ :=
      ENNReal.ofReal (‖⟪Aperanton.OSRealTime.osVacuumC D,
        Aperanton.OSRealTime.Cx.ofReal ψ₀⟫_ℂ‖ ^ 2) • Measure.dirac 0 + μ_perp
    Aperanton.osPerp D ψ₀ = Aperanton.OSRealTime.twoStateExcited ∧
    Aperanton.osPerp D ψ₀ ≠ 0 ∧
    μ_perp (Set.Ici 1) = 1 ∧
    μ_perp (Set.Ico 0 1) = 0 ∧
    μ_perp ((Set.Ici 1)ᶜ) = 0 ∧
    ν_ψ₀ (Set.Ioo 0 1) = 0 ∧
    (∀ t : ℝ,
      ⟪Aperanton.OSRealTime.Cx.ofReal ψ₀,
        Aperanton.OSRealTime.osRealTime D t (Aperanton.OSRealTime.Cx.ofReal ψ₀)⟫_ℂ =
          1 + ∫ E in Set.Ici (1 : ℝ), Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp) := by
  intro D ψ₀ μ_perp ν_ψ₀
  have hperp_eq : Aperanton.osPerp D ψ₀ = Aperanton.OSRealTime.twoStateExcited := by
    dsimp only [D, ψ₀, Aperanton.osPerp]
    rw [inner_add_right, Aperanton.osVacuum_inner_self,
      Aperanton.OSRealTime.twoState_vacuum_excited_inner, add_zero, one_smul]
    abel
  have hperp_ne : Aperanton.osPerp D ψ₀ ≠ 0 := by
    rw [hperp_eq]
    intro h0
    have hn := Aperanton.OSRealTime.twoStateExcited_norm
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hμ_Ici1 : μ_perp (Set.Ici 1) = 1 := dirac_apply_of_mem measurableSet_Ici (by simp)
  have hμ_supp : μ_perp (Set.Iio 0) = 0 := dirac_apply_of_not_mem measurableSet_Iio (by simp)
  have h1_Ici0 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have hcorr : ∀ τ : ℝ, 0 ≤ τ →
      ⟪Aperanton.osPerp D ψ₀, Aperanton.osSemigroup D τ (Aperanton.osPerp D ψ₀)⟫_ℝ =
        ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ_perp := by
    intro τ hτ
    rw [hperp_eq, dirac_restrict_of_mem measurableSet_Ici h1_Ici0, integral_dirac, mul_one]
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · rw [Aperanton.osSemigroup_zero, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, Aperanton.OSRealTime.twoStateExcited_norm]; simp
    · rw [Aperanton.OSRealTime.twoStateExcited_semigroup τ hτ_pos,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        Aperanton.OSRealTime.twoStateExcited_norm]; ring_nf
  have hvac_norm : ‖⟪Aperanton.OSRealTime.osVacuumC D,
      Aperanton.OSRealTime.Cx.ofReal ψ₀⟫_ℂ‖ = 1 := by
    change ‖⟪Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D),
      Aperanton.OSRealTime.Cx.ofReal ψ₀⟫_ℂ‖ = 1
    rw [Aperanton.OSRealTime.Cx.inner_ofReal]
    dsimp only [ψ₀]
    rw [inner_add_right, Aperanton.osVacuum_inner_self,
      Aperanton.OSRealTime.twoState_vacuum_excited_inner, add_zero]
    simp
  have hFourier : ∀ t : ℝ,
      ⟪Aperanton.OSRealTime.Cx.ofReal ψ₀,
        Aperanton.OSRealTime.osRealTime D t (Aperanton.OSRealTime.Cx.ofReal ψ₀)⟫_ℂ =
          ‖⟪Aperanton.OSRealTime.osVacuumC D, Aperanton.OSRealTime.Cx.ofReal ψ₀⟫_ℂ‖ ^ 2 +
            ∫ E in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_perp := by
    intro t
    have htwo := Aperanton.OSRealTime.twoState_osTwoPoint (z := Complex.I * (t : ℂ)) (by simp)
    rw [Aperanton.OSRealTime.osTwoPoint_imag] at htwo
    change ⟪Aperanton.OSRealTime.Cx.ofReal (Aperanton.osVacuum D +
      Aperanton.OSRealTime.twoStateExcited), _⟫_ℂ = _
    rw [htwo, hvac_norm, dirac_restrict_of_mem measurableSet_Ici h1_Ici0, integral_dirac]
    simp only [Complex.ofReal_one, one_pow, add_right_inj]
    exact congrArg Complex.exp (by ring)
  have hweld := osRealTime_hilbert_spectral_gap_weld D (Δ := 1) one_pos
    (fun {_t} ht φ hφ ↦ Aperanton.OSRealTime.twoState_gap ht φ hφ)
    ψ₀ μ_perp hμ_supp hcorr hFourier
  refine ⟨hperp_eq, hperp_ne, hμ_Ici1, hweld.1, hweld.2.1, hweld.2.2.1, fun t ↦ ?_⟩
  have hft := hweld.2.2.2.1 t
  rw [hvac_norm] at hft
  simpa using hft

/-- Concrete `EuclideanDatum` inhabitation via `ultralocalTwoStateDatum` (salvaged from `TriedSolution5`). -/
theorem ultralocalTwoStateDatum_hasMassGap_spectral_weld :
    ∃ Δ : ℝ, 0 < Δ ∧
      Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.HasMassGap Δ ∧
      Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.NotGeneralizedFree ∧
      (∀ (ψ : Aperanton.OSHilbert Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.toOSData)
         (μ : Measure ℝ) [IsFiniteMeasure μ],
        μ (Set.Iio 0) = 0 →
        (∀ τ : ℝ, 0 ≤ τ →
          ⟪Aperanton.osPerp Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.toOSData ψ,
            Aperanton.osSemigroup Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.toOSData τ
              (Aperanton.osPerp Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum.toOSData ψ)⟫_ℝ =
                ∫ E in Set.Ici (0 : ℝ), Real.exp (-τ * E) ∂μ) →
        μ (Set.Ico 0 Δ) = 0 ∧ μ ((Set.Ici Δ)ᶜ) = 0) := by
  obtain ⟨Δ, hgap, hngf⟩ := Aperanton.LatticeGaugeModel4D.f12_clause_2e_inhabited
  refine ⟨Δ, hgap.1, hgap, hngf, fun ψ μ _ hsupp hcorr ↦ ?_⟩
  have h := euclideanDatum_hasMassGap_spectral_support
    Aperanton.LatticeGaugeModel4D.ultralocalTwoStateDatum hgap ψ μ hsupp hcorr
  exact ⟨h.1, h.2.1⟩


/-! ### Subsection 4c. `BP-E5`–`BP-E6` Vacuum Uniqueness Weld & Clay Spec `CS-K57'` Equal-Time Exponential Clustering -/

/-- **`BP-E5` & `BP-E6` Vacuum Uniqueness, Mean Clustering, Excited State, & Tube-Continuity Weld
    (`os_BP_E5_E6_vacuum_unique_and_cluster_weld`):**
    Imports and welds existing kernel modules `ClaySpecVacuumUnique4D`, `ClaySpecMeanCluster4D`,
    `OffDiagOSWightmanWeld4D`, and `ClaySpecTubeFieldsFree4D` with ZERO duplication! -/
theorem os_BP_E5_E6_vacuum_unique_and_cluster_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) :
    -- (1) Vacuum uniqueness up to phase (ClaySpecVacuumUnique4D)
    (∀ ψ : Q.H, ‖ψ‖ = 1 → (∀ a : Spacetime4, Q.U_poincare ⟨a, 1⟩ ψ = ψ) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • Q.Ω) ∧
    -- (2) Mean clustering for every core term (ClaySpecMeanCluster4D, CS-K57 mean form)
    (∀ (φ ψ : Q.H) (f : SchwartzMap Spacetime4 ℂ),
      (∀ p ∈ PositiveMassShell4D Q.Δ, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, Q.U_poincare ⟨x, 1⟩ ψ⟫_ℂ) =
        (∫ x : Spacetime4, f x) * (⟪φ, Q.Ω⟫_ℂ * ⟪Q.Ω, ψ⟫_ℂ)) ∧
    -- (3) Excited vector from positive state variance (OffDiagOSWightmanWeld4D)
    (∀ ψ : Q.H, 0 < ‖ψ‖ ^ 2 - ‖⟪Q.Ω, ψ⟫_ℂ‖ ^ 2 → ∃ χ : Q.H, ⟪Q.Ω, χ⟫_ℂ = 0 ∧ χ ≠ 0) ∧
    -- (4) Degenerate-tube continuity refusal control (ClaySpecTubeFieldsFree4D)
    ¬ Continuous (fun t : ℝ ↦ (degenerateTubeCore Q).U_tube 0 (t • timeUnit) (degenerateTubeCore Q).Ω) :=
  ⟨fun ψ hψ hinv ↦ vacuum_unique_up_to_phase_of_core Q ψ hinv hψ,
   fun φ ψ f hf ↦ mean_cluster_of_core Q φ ψ f hf,
   fun _ hvar ↦ excited_of_state_variance_pos Q.hΩ_norm hvar,
   degenerateTube_not_continuous Q⟩

/-- Gaussian tail bound `∫_{x > a} exp(-b * x^2) dx ≤ (1 / (2 * b * a)) * exp(-b * a^2)` for `a, b > 0`. -/
lemma gaussian_tail_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Set.Ioi a, Real.exp (-b * x ^ 2)) ≤ (1 / (2 * b * a)) * Real.exp (-b * a ^ 2) := by
  have hint_g : IntegrableOn (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) (Set.Ioi a) volume :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hint_xg : IntegrableOn (fun x : ℝ ↦ (x / a) * Real.exp (-b * x ^ 2)) (Set.Ioi a) volume := by
    have h1 : Integrable (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq hb
    exact ((h1.div_const a).congr (Filter.Eventually.of_forall fun x ↦ by ring)).integrableOn
  have hmono : (∫ x in Set.Ioi a, Real.exp (-b * x ^ 2)) ≤
      ∫ x in Set.Ioi a, (x / a) * Real.exp (-b * x ^ 2) := by
    refine setIntegral_mono_on hint_g hint_xg measurableSet_Ioi fun x hx ↦ ?_
    have hxa : 1 ≤ x / a := (one_le_div ha).mpr (le_of_lt hx)
    calc Real.exp (-b * x ^ 2) = 1 * Real.exp (-b * x ^ 2) := (one_mul _).symm
      _ ≤ (x / a) * Real.exp (-b * x ^ 2) := mul_le_mul_of_nonneg_right hxa (Real.exp_pos _).le
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 / (2 * b * a)) * Real.exp (-b * t ^ 2))
      ((x / a) * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsq.const_mul (-b)
    have h2 := (h1.exp).const_mul (-(1 / (2 * b * a)))
    convert h2 using 1
    field_simp [hb.ne', ha.ne']
  have hlim0 : Tendsto (fun t : ℝ ↦ -(1 / (2 * b * a)) * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
    have hsq_top : Tendsto (fun t : ℝ ↦ -b * t ^ 2) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hexp0 := Real.tendsto_exp_atBot.comp hsq_top
    simpa using hexp0.const_mul (-(1 / (2 * b * a)))
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint_xg hlim0
  linarith

/-- Real cosine-Gaussian Fourier transform:
    `∫ t : ℝ, Real.cos (ω * t) * Real.exp (-b * t ^ 2) = √(π / b) * Real.exp (-ω ^ 2 / (4 * b))`. -/
lemma integral_cos_mul_gaussian {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    (∫ t : ℝ, Real.cos (ω * t) * Real.exp (-b * t ^ 2)) =
      Real.sqrt (Real.pi / b) * Real.exp (-ω ^ 2 / (4 * b)) := by
  have hbC : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  have hfg := fourierIntegral_gaussian hbC (ω : ℂ)
  have hre := congrArg Complex.re hfg
  have hintC : Integrable (fun x : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) volume := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) := by fun_prop
    refine (integrable_exp_neg_mul_sq hb).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have h1 : (Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
    have h2 : (-(b : ℂ) * (x : ℂ) ^ 2).re = -b * x ^ 2 := by
      simp [sq, Complex.mul_re]
    rw [h1, h2, Real.exp_zero, one_mul]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ t : ℝ, Real.cos (ω * t) * Real.exp (-b * t ^ 2) := by
    have h1 : (∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
        ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re :=
      (Complex.reCLM.integral_comp_comm hintC).symm
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hexp1 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        ((Real.cos (ω * t) : ℝ) : ℂ) + ((Real.sin (ω * t) : ℝ) : ℂ) * Complex.I := by
      have e : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp2 : Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2) = ((Real.exp (-b * t ^ 2) : ℝ) : ℂ) := by
      have e : -(b : ℂ) * (t : ℂ) ^ 2 = ((-b * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, ← Complex.ofReal_exp]
    dsimp only
    rw [hexp1, hexp2]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hrhs : (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(ω : ℂ) ^ 2 / (4 * (b : ℂ)))).re =
      Real.sqrt (Real.pi / b) * Real.exp (-ω ^ 2 / (4 * b)) := by
    have hpi_b_nn : 0 ≤ Real.pi / b := div_nonneg Real.pi_pos.le hb.le
    have hcpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [← Complex.ofReal_div, hhalf, ← Complex.ofReal_cpow hpi_b_nn, Real.sqrt_eq_rpow]
    have hexp_r : Complex.exp (-(ω : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-ω ^ 2 / (4 * b)) : ℝ) : ℂ) := by
      have e : -(ω : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-ω ^ 2 / (4 * b) : ℝ) : ℂ) := by push_cast; ring
      rw [e, ← Complex.ofReal_exp]
    rw [hcpow, hexp_r, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

/-- Gaussian sinc integral `gaussSinc σ ω = ∫ t, (sin (ω * t) / (π * t)) * exp (-σ^2 * t^2 / 2)`. -/
def gaussSinc (σ ω : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sin (ω * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)

/-- Exact derivative of `gaussSinc σ` at every `u₀ : ℝ` (`σ > 0`). -/
lemma hasDerivAt_gaussSinc {σ : ℝ} (hσ : 0 < σ) (u₀ : ℝ) :
    HasDerivAt (gaussSinc σ)
      (Real.sqrt (2 / Real.pi) / σ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2))) u₀ := by
  have hb : 0 < σ ^ 2 / 2 := by positivity
  let boundF : ℝ → ℝ := fun t ↦ (1 / Real.pi) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
  have hbound_int : Integrable boundF volume :=
    (integrable_exp_neg_mul_sq hb).const_mul (1 / Real.pi)
  have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (fun t : ℝ ↦
      (Real.sin (u * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) volume := fun u ↦
    (((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div
      (measurable_const.mul measurable_id)).mul
      (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦
      (Real.sin (u₀ * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) volume := by
    refine ((integrable_exp_neg_mul_sq hb).const_mul (|u₀| / Real.pi)).mono' (hF_meas u₀)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_eq : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
    rw [hexp_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases ht : t = 0
    · subst ht; simp only [mul_zero, Real.sin_zero, div_zero, abs_zero]; positivity
    · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have hsin : |Real.sin (u₀ * t)| ≤ |u₀| * |t| := by
        simpa [abs_mul] using Real.abs_sin_le_abs (x := u₀ * t)
      rw [div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr ht)) Real.pi_pos]
      nlinarith [Real.pi_pos]
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun (u t : ℝ) ↦ (Real.sin (u * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2))
    (F' := fun (u t : ℝ) ↦ (Real.cos (u * t) / Real.pi) * Real.exp (-σ ^ 2 * t ^ 2 / 2))
    (x₀ := u₀) (s := Metric.ball u₀ 1) (bound := boundF)
    (Metric.ball_mem_nhds u₀ one_pos)
    (Filter.Eventually.of_forall hF_meas)
    hF_int
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const Real.pi).mul
      (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
      dsimp [boundF]
      have hexp_eq : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
      rw [hexp_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) Real.pi_pos.le)
    hbound_int
    (by
      have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with t ht u _
      have h1 : HasDerivAt (fun v : ℝ ↦ Real.sin (v * t)) (Real.cos (u * t) * t) u := by
        have hl : HasDerivAt (fun v : ℝ ↦ v * t) t u := by simpa using (hasDerivAt_id u).mul_const t
        exact hl.sin
      have h2 := (h1.div_const (Real.pi * t)).mul_const (Real.exp (-σ ^ 2 * t ^ 2 / 2))
      convert h2 using 1
      field_simp [ht, Real.pi_ne_zero])).2
  have heval_int : (∫ t : ℝ, (Real.cos (u₀ * t) / Real.pi) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) =
      Real.sqrt (2 / Real.pi) / σ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) := by
    have hrew : (fun t : ℝ ↦ (Real.cos (u₀ * t) / Real.pi) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) =
        fun t ↦ (1 / Real.pi) * (Real.cos (u₀ * t) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by
      funext t
      have he : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
      rw [he]
      ring
    rw [hrew, integral_const_mul, integral_cos_mul_gaussian hb u₀]
    have harg : -u₀ ^ 2 / (4 * (σ ^ 2 / 2)) = -u₀ ^ 2 / (2 * σ ^ 2) := by ring
    rw [harg, ← mul_assoc]
    congr 1
    have hsq : (1 / Real.pi * Real.sqrt (Real.pi / (σ ^ 2 / 2))) ^ 2 =
        (Real.sqrt (2 / Real.pi) / σ) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hσ.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rwa [heval_int] at hhas

lemma continuous_gaussSinc {σ : ℝ} (hσ : 0 < σ) : Continuous (gaussSinc σ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_gaussSinc hσ u).continuousAt

/-- Exact bounds for `gaussSinc σ ω`: for `σ > 0` and `ω > 0`,
    `0 ≤ gaussSinc σ ω ≤ 1` and `1 - gaussSinc σ ω ≤ √(2 / π) * (σ / ω) * exp(-ω^2 / (2 * σ^2))`. -/
theorem one_sub_gaussSinc_le {σ ω : ℝ} (hσ : 0 < σ) (hω : 0 < ω) :
    0 ≤ gaussSinc σ ω ∧
    0 ≤ 1 - gaussSinc σ ω ∧
    1 - gaussSinc σ ω ≤ Real.sqrt (2 / Real.pi) * (σ / ω) * Real.exp (-ω ^ 2 / (2 * σ ^ 2)) := by
  have hgs0 : gaussSinc σ 0 = 0 := by simp [gaussSinc]
  have hftc : gaussSinc σ ω =
      ∫ u in (0 : ℝ)..ω, Real.sqrt (2 / Real.pi) / σ * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ω)
      (fun u _ ↦ hasDerivAt_gaussSinc hσ u)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    linarith [hgs0]
  have hgs_nn : 0 ≤ gaussSinc σ ω := by
    rw [hftc]
    exact intervalIntegral.integral_nonneg hω.le fun u _ ↦ by positivity
  have hsub_var : (∫ u in (0 : ℝ)..ω, Real.sqrt (2 / Real.pi) / σ * Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
      Real.sqrt (2 / Real.pi) * ∫ v in (0 : ℝ)..(ω / σ), Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    have h1 : (fun u : ℝ ↦ Real.sqrt (2 / Real.pi) / σ * Real.exp (-u ^ 2 / (2 * σ ^ 2))) =
        fun u ↦ Real.sqrt (2 / Real.pi) * ((1 / σ) * Real.exp (-(1 / 2 : ℝ) * (u / σ) ^ 2)) := by
      funext u
      have harg : -u ^ 2 / (2 * σ ^ 2) = -(1 / 2 : ℝ) * (u / σ) ^ 2 := by field_simp [hσ.ne']
      rw [harg]; ring
    rw [h1, intervalIntegral.integral_const_mul]
    congr 1
    have hchg := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2)) (a := 0) (b := ω) (c := 1 / σ)
      (one_div_ne_zero hσ.ne')
    simp only [mul_zero, one_div, inv_mul_eq_div, smul_eq_mul, inv_inv] at hchg
    rw [intervalIntegral.integral_const_mul]
    have hrew2 : (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (x / σ) ^ 2)) =
        fun x ↦ Real.exp (-2⁻¹ * (x / σ) ^ 2) := by funext x; norm_num
    have hrew3 : (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2)) =
        fun v ↦ Real.exp (-2⁻¹ * v ^ 2) := by funext v; norm_num
    rw [hrew2, hrew3, hchg]
    field_simp [hσ.ne']
  have htot : Real.sqrt (2 / Real.pi) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v ^ 2) = 1 := by
    rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
    have hsq : (Real.sqrt (2 / Real.pi) * (Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2)) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero]
    exact (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq
  have hsplit_Ioi : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v ^ 2)) =
      (∫ v in (0 : ℝ)..(ω / σ), Real.exp (-(1 / 2 : ℝ) * v ^ 2)) +
      (∫ v in Set.Ioi (ω / σ), Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := by
    have hpos : 0 < ω / σ := div_pos hω hσ
    rw [intervalIntegral.integral_of_le hpos.le]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (ω / σ) ∪ Set.Ioi (ω / σ) :=
      (Set.Ioc_union_Ioi_eq_Ioi hpos.le).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn]
  have hrem : 1 - gaussSinc σ ω =
      Real.sqrt (2 / Real.pi) * ∫ v in Set.Ioi (ω / σ), Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    rw [hsplit_Ioi] at htot
    linarith [hftc, hsub_var, htot]
  refine ⟨hgs_nn, ?_, ?_⟩
  · rw [hrem]
    exact mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
  · rw [hrem]
    have htail := gaussian_tail_le (a := ω / σ) (b := 1 / 2) (div_pos hω hσ) (by norm_num)
    have hcoef : 1 / (2 * (1 / 2 : ℝ) * (ω / σ)) = σ / ω := by field_simp [hσ.ne', hω.ne']
    have harg : -(1 / 2 : ℝ) * (ω / σ) ^ 2 = -ω ^ 2 / (2 * σ ^ 2) := by field_simp [hσ.ne']
    rw [hcoef, harg] at htail
    calc Real.sqrt (2 / Real.pi) * ∫ v in Set.Ioi (ω / σ), Real.exp (-(1 / 2 : ℝ) * v ^ 2)
        ≤ Real.sqrt (2 / Real.pi) * ((σ / ω) * Real.exp (-ω ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 / Real.pi) * (σ / ω) * Real.exp (-ω ^ 2 / (2 * σ ^ 2)) := by ring

/-- Uniform bound `|∫_{|t| < ε} (sin (E * t) / (π * t)) * exp (-σ^2 * t^2 / 2) dt| ≤ 4 / π`
    via integration by parts (ZERO moment hypothesis on `E`!). -/
private lemma abs_small_sinc_gaussian_le {σ E ε : ℝ} (_hσ : 0 < σ) (hE : 0 < E) (hε : 0 < ε) :
    |∫ t in Set.Ioo (0 : ℝ) ε, (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)| ≤ 4 := by
  let g : ℝ → ℝ := fun t ↦ (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b _ _
    have hbdd : ∀ t ∈ Set.uIoc a b, ‖g t‖ ≤ E := by
      intro t _
      rw [Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-σ ^ 2 * t ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg σ, sq_nonneg t]
      by_cases ht : t = 0
      · subst ht; simp [hE.le]
      · rw [abs_div]
        have hsin : |Real.sin (E * t)| ≤ E * |t| := by
          simpa [abs_mul, abs_of_pos hE] using Real.abs_sin_le_abs (x := E * t)
        have hdiv : |Real.sin (E * t)| / |t| ≤ E := (div_le_iff₀ (abs_pos.mpr ht)).mpr hsin
        exact (mul_le_of_le_one_right (by positivity) hexp1).trans hdiv
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)) :=
      (((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div
        measurable_id).mul (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := E) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hbdd t ht)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.le]
  by_cases hcmp : ε ≤ 1 / E
  · have hle : |∫ t in (0 : ℝ)..ε, g t| ≤ E * ε := by
      calc |∫ t in (0 : ℝ)..ε, g t|
          = ‖∫ t in (0 : ℝ)..ε, g t‖ := (Real.norm_eq_abs _).symm
        _ ≤ E * |ε - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]
            dsimp [g]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp1 : Real.exp (-σ ^ 2 * t ^ 2 / 2) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg σ, sq_nonneg t]
            by_cases ht : t = 0
            · subst ht; simp [hE.le]
            · rw [abs_div]
              have hsin : |Real.sin (E * t)| ≤ E * |t| := by
                simpa [abs_mul, abs_of_pos hE] using Real.abs_sin_le_abs (x := E * t)
              exact (mul_le_of_le_one_right (by positivity) hexp1).trans
                ((div_le_iff₀ (abs_pos.mpr ht)).mpr hsin)
        _ = E * ε := by rw [sub_zero, abs_of_pos hε]
    have hEε : E * ε ≤ 1 := (le_div_iff₀' hE).mp hcmp
    linarith
  · push Not at hcmp
    have hinv_pos : 0 < 1 / E := one_div_pos.mpr hE
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (1 / E) le_rfl hinv_pos.le) (hg_int (1 / E) ε hinv_pos.le hcmp.le)]
    have hpart1 : |∫ t in (0 : ℝ)..(1 / E), g t| ≤ 1 := by
      calc |∫ t in (0 : ℝ)..(1 / E), g t|
          = ‖∫ t in (0 : ℝ)..(1 / E), g t‖ := (Real.norm_eq_abs _).symm
        _ ≤ E * |1 / E - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            rw [Real.norm_eq_abs]
            dsimp [g]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp1 : Real.exp (-σ ^ 2 * t ^ 2 / 2) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg σ, sq_nonneg t]
            by_cases ht : t = 0
            · subst ht; simp [hE.le]
            · rw [abs_div]
              have hsin : |Real.sin (E * t)| ≤ E * |t| := by
                simpa [abs_mul, abs_of_pos hE] using Real.abs_sin_le_abs (x := E * t)
              exact (mul_le_of_le_one_right (by positivity) hexp1).trans
                ((div_le_iff₀ (abs_pos.mpr ht)).mpr hsin)
        _ = 1 := by rw [sub_zero, abs_of_pos hinv_pos]; field_simp [hE.ne']
    -- Integration by parts on `[1 / E, ε]`
    let u : ℝ → ℝ := fun t ↦ Real.exp (-σ ^ 2 * t ^ 2 / 2) / t
    let u' : ℝ → ℝ := fun t ↦ -(σ ^ 2 * t ^ 2 + 1) * Real.exp (-σ ^ 2 * t ^ 2 / 2) / t ^ 2
    let v : ℝ → ℝ := fun t ↦ -Real.cos (E * t) / E
    let v' : ℝ → ℝ := fun t ↦ Real.sin (E * t)
    have hu_deriv : ∀ t ∈ Set.uIcc (1 / E) ε, HasDerivAt u (u' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hinv_pos (by
        rw [Set.uIcc_of_le hcmp.le] at ht; exact ht.1)
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ ^ 2 * x ^ 2 / 2))
          (-σ ^ 2 * t * Real.exp (-σ ^ 2 * t ^ 2 / 2)) t := by
        have hp : HasDerivAt (fun x : ℝ ↦ -σ ^ 2 * x ^ 2 / 2) (-σ ^ 2 * t) t := by
          have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          convert (hsq.const_mul (-σ ^ 2)).div_const 2 using 1; ring
        simpa [mul_comm, mul_assoc, mul_left_comm] using hp.exp
      have hdiv := hexp.div (hasDerivAt_id t) ht_pos.ne'
      have heq_f : ((fun x : ℝ ↦ Real.exp (-σ ^ 2 * x ^ 2 / 2)) / id) = u := rfl
      rw [heq_f] at hdiv
      have heq_d : (-σ ^ 2 * t * Real.exp (-σ ^ 2 * t ^ 2 / 2) * id t -
          Real.exp (-σ ^ 2 * t ^ 2 / 2) * 1) / id t ^ 2 = u' t := by
        dsimp only [u', id_eq]
        field_simp [ht_pos.ne']
        ring
      rwa [heq_d] at hdiv
    have hv_deriv : ∀ t ∈ Set.uIcc (1 / E) ε, HasDerivAt v (v' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos (E * x)) (-Real.sin (E * t) * E) t := by
        have hl : HasDerivAt (fun x : ℝ ↦ E * x) E t := by simpa using (hasDerivAt_id t).const_mul E
        simpa [mul_comm] using hl.cos
      convert (h1.neg).div_const E using 1
      dsimp [v']
      field_simp [hE.ne']
    have hu'_cont : ContinuousOn u' (Set.uIcc (1 / E) ε) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hinv_pos (by
        rw [Set.uIcc_of_le hcmp.le] at ht; exact ht.1)
      have hnum : Continuous (fun x : ℝ ↦ -(σ ^ 2 * x ^ 2 + 1) * Real.exp (-σ ^ 2 * x ^ 2 / 2)) := by
        fun_prop
      exact (hnum.continuousAt.div (continuous_pow 2).continuousAt (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
    have hv'_cont : ContinuousOn v' (Set.uIcc (1 / E) ε) := (by fun_prop : Continuous v').continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
    have hg_eq : (∫ t in (1 / E)..ε, g t) = ∫ t in (1 / E)..ε, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [g, u, v']; ring
    rw [hg_eq, hibp]
    have hu_nn : ∀ t : ℝ, 0 < t → 0 ≤ u t := fun t ht ↦ div_nonneg (Real.exp_pos _).le ht.le
    have hu_le_E : ∀ t : ℝ, 1 / E ≤ t → u t ≤ E := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hinv_pos ht
      have hexp1 : Real.exp (-σ ^ 2 * t ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg σ, sq_nonneg t]
      calc u t ≤ 1 / t := div_le_div_of_nonneg_right hexp1 ht_pos.le
        _ ≤ 1 / (1 / E) := one_div_le_one_div_of_le hinv_pos ht
        _ = E := by field_simp [hE.ne']
    have hbdry : |u ε * v ε - u (1 / E) * v (1 / E)| ≤ 2 := by
      have h1 : |u ε * v ε| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hu_nn ε hε)]
        have hv1 : |v ε| ≤ 1 / E := by
          dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hE]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hE.le
        calc u ε * |v ε| ≤ E * (1 / E) := mul_le_mul (hu_le_E ε hcmp.le) hv1 (abs_nonneg _) hE.le
          _ = 1 := by field_simp [hE.ne']
      have h2 : |u (1 / E) * v (1 / E)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hu_nn (1 / E) hinv_pos)]
        have hv2 : |v (1 / E)| ≤ 1 / E := by
          dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hE]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hE.le
        calc u (1 / E) * |v (1 / E)| ≤ E * (1 / E) :=
              mul_le_mul (hu_le_E (1 / E) le_rfl) hv2 (abs_nonneg _) hE.le
          _ = 1 := by field_simp [hE.ne']
      linarith [abs_sub (u ε * v ε) (u (1 / E) * v (1 / E))]
    have hrem_int : |∫ t in (1 / E)..ε, u' t * v t| ≤ 1 := by
      have hle_norm : |∫ t in (1 / E)..ε, u' t * v t| ≤
          ∫ t in (1 / E)..ε, (-u' t) * (1 / E) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hcmp.le ?_
          ((hu'_cont.neg.mul continuousOn_const).intervalIntegrable)
        filter_upwards with t _
        have hu'_np : u' t ≤ 0 := by
          dsimp [u']
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg σ, sq_nonneg t]) (Real.exp_pos _).le)
            (sq_nonneg t)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hu'_np]
        have hv1 : |v t| ≤ 1 / E := by
          dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hE]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hE.le
        exact mul_le_mul_of_nonneg_left hv1 (neg_nonneg.mpr hu'_np)
      have hftc_u : (∫ t in (1 / E)..ε, (-u' t) * (1 / E)) = (u (1 / E) - u ε) * (1 / E) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hu'_cont.intervalIntegrable
        rw [h]; ring
      rw [hftc_u] at hle_norm
      have hu_sub : u (1 / E) - u ε ≤ E := by linarith [hu_le_E (1 / E) le_rfl, hu_nn ε hε]
      calc |∫ t in (1 / E)..ε, u' t * v t|
          ≤ (u (1 / E) - u ε) * (1 / E) := hle_norm
        _ ≤ E * (1 / E) := mul_le_mul_of_nonneg_right hu_sub hinv_pos.le
        _ = 1 := by field_simp [hE.ne']
    have htri : |(∫ t in (0 : ℝ)..(1 / E), g t) +
        (u ε * v ε - u (1 / E) * v (1 / E) - ∫ t in (1 / E)..ε, u' t * v t)| ≤ 4 := by
      linarith [abs_add_le (∫ t in (0 : ℝ)..(1 / E), g t)
          (u ε * v ε - u (1 / E) * v (1 / E) - ∫ t in (1 / E)..ε, u' t * v t),
        abs_sub (u ε * v ε - u (1 / E) * v (1 / E)) (∫ t in (1 / E)..ε, u' t * v t)]
    exact htri

/-- **CLAY SPEC `CS-K57'` — Fredenhagen Equal-Time Exponential Clustering Theorem
    (`equalTime_exponential_cluster_of_spectral_gap_and_locality`, `ClaySpec §76.3 K57'`):**
    For ANY finite positive Borel spectral measures `μ_+, μ_-` on `[Δ, ∞)` (`Δ > 0`, ZERO moment
    hypothesis!), let `g_+(t) = ∫_{E ∈ [Δ, ∞)} exp(-I * t * E) dμ_+(E)` and
    `g_-(t) = ∫_{E ∈ [Δ, ∞)} exp(+I * t * E) dμ_-(E)`. If **spacelike locality** holds on `|t| < r`
    (`r > 0`, i.e., `∀ t, |t| < r → g_+(t) = g_-(t)`), then the equal-time connected correlator
    `g_+(0)` obeys unconditional **EXPONENTIAL DECAY** with explicit mass-gap rate `Δ / 2`:
      `‖g_+(0)‖ ≤ (2 / (π * Δ * r) + √(2 / π) / √(Δ * r)) * ((μ_+.real [Δ, ∞) + μ_-.real [Δ, ∞)) / 2) * exp(-(Δ / 2) * r)`,
    and in particular for all `r ≥ 1 / Δ`,
      `‖g_+(0)‖ ≤ (μ_+.real [Δ, ∞) + μ_-.real [Δ, ∞)) * exp(-(Δ / 2) * r)`! -/
theorem equalTime_exponential_cluster_of_spectral_gap_and_locality
    (μ_plus μ_minus : Measure ℝ) [IsFiniteMeasure μ_plus] [IsFiniteMeasure μ_minus]
    {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hloc : ∀ t : ℝ, |t| < r →
      (∫ E in Set.Ici Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_plus) =
        ∫ E in Set.Ici Δ, Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_minus) :
    let g_plus : ℝ → ℂ := fun t ↦
      ∫ E in Set.Ici Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_plus
    ‖g_plus 0‖ ≤
      (2 / (Real.pi * Δ * r) + Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r)) *
        ((μ_plus.real (Set.Ici Δ) + μ_minus.real (Set.Ici Δ)) / 2) *
        Real.exp (-(Δ / 2) * r) := by
  intro g_plus
  let g_minus : ℝ → ℂ := fun t ↦
    ∫ E in Set.Ici Δ, Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_minus
  let M_p : ℝ := μ_plus.real (Set.Ici Δ)
  let M_m : ℝ := μ_minus.real (Set.Ici Δ)
  have hMp_nn : 0 ≤ M_p := measureReal_nonneg
  have hMm_nn : 0 ≤ M_m := measureReal_nonneg
  have hg0_eq : g_plus 0 = ((M_p : ℝ) : ℂ) := by
    dsimp [g_plus, M_p]
    simp [Complex.real_smul]
  have hgm0_eq : g_minus 0 = ((M_m : ℝ) : ℂ) := by
    dsimp [g_minus, M_m]
    simp [Complex.real_smul]
  have hM_eq : M_p = M_m := by
    have h0 := hloc 0 (by simpa using hr)
    change g_plus 0 = g_minus 0 at h0
    rw [hg0_eq, hgm0_eq] at h0
    exact Complex.ofReal_injective h0
  set σ : ℝ := Real.sqrt (Δ / r)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hΔ hr)
  have hσ_sq : σ ^ 2 = Δ / r := Real.sq_sqrt (div_pos hΔ hr).le
  -- Odd difference `D_odd t := (g_+ t - g_- t) - (g_+ (-t) - g_- (-t))` vanishes on `|t| < r`
  let D_odd : ℝ → ℂ := fun t ↦ (g_plus t - g_minus t) - (g_plus (-t) - g_minus (-t))
  have hD_zero : ∀ t : ℝ, |t| < r → D_odd t = 0 := fun t ht ↦ by
    dsimp only [D_odd, g_plus, g_minus]
    rw [hloc t ht, hloc (-t) (by rwa [abs_neg]), sub_self, sub_self, sub_zero]
  have hD_repr : ∀ t : ℝ,
      D_odd t = (-2 * Complex.I) *
        ((∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂μ_plus) +
          ∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂μ_minus) := by
    intro t
    have hint_p1 : IntegrableOn (fun E : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)))
        (Set.Ici Δ) μ_plus := (integrable_cexp_neg_I_mul μ_plus t).integrableOn
    have hint_p2 : IntegrableOn (fun E : ℝ ↦ Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * (E : ℂ)))
        (Set.Ici Δ) μ_plus := (integrable_cexp_neg_I_mul μ_plus (-t)).integrableOn
    have hint_m1 : IntegrableOn (fun E : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)))
        (Set.Ici Δ) μ_minus := by
      refine ((integrable_cexp_neg_I_mul μ_minus (-t)).congr
        (Filter.Eventually.of_forall fun E ↦ congrArg Complex.exp (by push_cast; ring))).integrableOn
    have hint_m2 : IntegrableOn (fun E : ℝ ↦ Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (E : ℂ)))
        (Set.Ici Δ) μ_minus := by
      refine ((integrable_cexp_neg_I_mul μ_minus t).congr
        (Filter.Eventually.of_forall fun E ↦ congrArg Complex.exp (by push_cast; ring))).integrableOn
    have hp_diff : g_plus t - g_plus (-t) =
        (-2 * Complex.I) * ∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂μ_plus := by
      dsimp [g_plus]
      rw [← integral_sub hint_p1 hint_p2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
      dsimp only
      have e1 : -Complex.I * (t : ℂ) * (E : ℂ) = ((-(E * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : -Complex.I * ((-t : ℝ) : ℂ) * (E : ℂ) = ((E * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hm_diff : g_minus (-t) - g_minus t =
        (-2 * Complex.I) * ∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂μ_minus := by
      dsimp [g_minus]
      rw [← integral_sub hint_m2 hint_m1, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
      dsimp only
      have e1 : Complex.I * ((-t : ℝ) : ℂ) * (E : ℂ) = ((-(E * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : Complex.I * (t : ℂ) * (E : ℂ) = ((E * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hrearr : D_odd t = (g_plus t - g_plus (-t)) + (g_minus (-t) - g_minus t) := by
      dsimp [D_odd]; ring
    rw [hrearr, hp_diff, hm_diff, mul_add]
  have hD_norm : ∀ t : ℝ, ‖D_odd t‖ ≤ 2 * (M_p + M_m) := fun t ↦ by
    rw [hD_repr t, norm_mul]
    have h2i : ‖(-2 * Complex.I : ℂ)‖ = 2 := by simp
    rw [h2i]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hbound : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        ‖∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂ν‖ ≤ ν.real (Set.Ici Δ) := by
      intro ν _
      have hint : IntegrableOn (fun E : ℝ ↦ ((Real.sin (E * t) : ℝ) : ℂ)) (Set.Ici Δ) ν := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun E ↦ ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one (E * t)
      calc ‖∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂ν‖
          ≤ ∫ E in Set.Ici Δ, ‖((Real.sin (E * t) : ℝ) : ℂ)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ici Δ, (1 : ℝ) ∂ν := setIntegral_mono_on hint.norm (integrable_const 1)
            measurableSet_Ici fun E _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact Real.abs_sin_le_one (E * t)
        _ = ν.real (Set.Ici Δ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    exact (norm_add_le _ _).trans (add_le_add (hbound μ_plus) (hbound μ_minus))
  -- Exact real identity via Fubini on `|t| ≥ ε` (`0 < ε < r`), then `ε → 0⁺` by dominated convergence!
  let w : ℝ → ℝ := fun t ↦ Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * t)
  let I_r : ℝ := ∫ t in {t : ℝ | r ≤ |t|},
    (Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re
  have hIr_bound : |I_r| ≤ (2 / (Real.pi * Δ * r)) * ((M_p + M_m) / 2) * Real.exp (-(Δ / 2) * r) := by
    have hS_meas : MeasurableSet {t : ℝ | r ≤ |t|} :=
      isClosed_le continuous_const continuous_abs |>.measurableSet
    have hmeas_abs_tail : Measurable (fun t : ℝ ↦ Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) :=
      (Real.measurable_exp.comp (by fun_prop)).div (measurable_const.mul measurable_abs)
    have hmeas_w : Measurable w :=
      (Real.measurable_exp.comp (by fun_prop)).div (measurable_const.mul measurable_id)
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ (M_p + M_m) / 2 * (Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)))
        {t : ℝ | r ≤ |t|} volume := by
      have hdom : Integrable (fun t : ℝ ↦ (M_p + M_m) / 2 / (Real.pi * r) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul _
      refine hdom.integrableOn.mono' (measurable_const.mul hmeas_abs_tail).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas] with t ht
      have htr : r ≤ |t| := ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le hr htr
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
      rw [hexp]
      have h1 : Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * |t|) ≤
          Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * r) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos hr)
          (mul_le_mul_of_nonneg_left htr Real.pi_pos.le)
      calc (M_p + M_m) / 2 * (Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * |t|))
          ≤ (M_p + M_m) / 2 * (Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * r)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (M_p + M_m) / 2 / (Real.pi * r) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by ring
    have hpt_le : ∀ t ∈ {t : ℝ | r ≤ |t|},
        ‖(Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re‖ ≤
          (M_p + M_m) / 2 * (Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) := by
      intro t ht
      have ht_pos : 0 < |t| := lt_of_lt_of_le hr ht
      calc ‖(Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re‖
          ≤ ‖Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.I / 4‖ * ‖D_odd t‖ * ‖((w t : ℝ) : ℂ)‖ := by rw [norm_mul, norm_mul]
        _ ≤ (1 / 4) * (2 * (M_p + M_m)) * |w t| := by
            have hI4 : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by simp
            rw [hI4, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hD_norm t) (by norm_num)) (abs_nonneg _)
        _ = (M_p + M_m) / 2 * (Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) := by
            dsimp [w]
            rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos]
            ring
    have hI_le1 : |I_r| ≤ ∫ t in {t : ℝ | r ≤ |t|},
        (M_p + M_m) / 2 * (Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmeas_int : IntegrableOn (fun t : ℝ ↦ (Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re)
          {t : ℝ | r ≤ |t|} volume := by
        refine hint_rhs.mono' ?_ (by filter_upwards [ae_restrict_mem hS_meas] with t ht; exact hpt_le t ht)
        have hD_cont : Continuous D_odd := by
          have hgp : Continuous g_plus := by
            refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
              (fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
              (fun t ↦ Filter.Eventually.of_forall fun E ↦ by
                rw [Complex.norm_exp]; simp [Complex.mul_re])
              (integrable_const 1)
              (Filter.Eventually.of_forall fun E ↦ by fun_prop)
          have hgm : Continuous g_minus := by
            refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
              (fun t ↦ (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
              (fun t ↦ Filter.Eventually.of_forall fun E ↦ by
                rw [Complex.norm_exp]; simp [Complex.mul_re])
              (integrable_const 1)
              (Filter.Eventually.of_forall fun E ↦ by fun_prop)
          exact (hgp.sub hgm).sub ((hgp.comp continuous_neg).sub (hgm.comp continuous_neg))
        exact (Complex.measurable_re.comp (((measurable_const.mul hD_cont.measurable).mul
          (Complex.measurable_ofReal.comp hmeas_w)))).aestronglyMeasurable
      exact setIntegral_mono_on hmeas_int.norm hint_rhs hS_meas hpt_le
    -- Split `{|t| ≥ r} = (-∞, -r] ∪ [r, ∞)` and use `gaussian_tail_le`
    have hsplit_set : {t : ℝ | r ≤ |t|} = Set.Iic (-r) ∪ Set.Ici r := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hdisj : Disjoint (Set.Iic (-r)) (Set.Ici r) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have h1 : t ≤ -r := ht1
      have h2 : r ≤ t := ht2
      linarith
    have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|))
        (Set.Ici r) volume := by
      have hdom := ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (1 / (Real.pi * r))).integrableOn (s := Set.Ici r)
      refine hdom.mono' hmeas_abs_tail.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr ht
      rw [Real.norm_of_nonneg (by positivity), abs_of_pos ht_pos]
      have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
      rw [hexp, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos hr)
        (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
    have hneg_eq : (∫ t in Set.Iic (-r), Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) =
        ∫ t in Set.Ici r, Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|) := by
      have h := integral_comp_neg_Iic (-r)
        (fun s : ℝ ↦ Real.exp (-σ ^ 2 * s ^ 2 / 2) / (Real.pi * |s|))
      simp only [neg_sq, abs_neg, neg_neg] at h
      rw [h, ← integral_Ici_eq_integral_Ioi]
    have htail_Ici : (∫ t in Set.Ici r, Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) ≤
        (1 / (Real.pi * Δ * r)) * Real.exp (-(Δ / 2) * r) := by
      have h1 : (∫ t in Set.Ici r, Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) ≤
          (1 / (Real.pi * r)) * ∫ t in Set.Ioi r, Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by
        rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
        refine setIntegral_mono_on (hint_pos.mono_set Set.Ioi_subset_Ici_self)
          (((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul _).integrableOn)
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_trans hr ht
        rw [abs_of_pos ht_pos]
        have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
        rw [hexp, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos hr)
          (mul_le_mul_of_nonneg_left ht.le Real.pi_pos.le)
      have hgt := gaussian_tail_le (a := r) (b := σ ^ 2 / 2) hr (by positivity)
      have hcoef : 1 / (Real.pi * r) * (1 / (2 * (σ ^ 2 / 2) * r)) = 1 / (Real.pi * Δ * r) := by
        rw [show 2 * (σ ^ 2 / 2) * r = σ ^ 2 * r by ring, hσ_sq]
        field_simp [Real.pi_ne_zero, hr.ne', hΔ.ne']
      have harg : -(σ ^ 2 / 2) * r ^ 2 = -(Δ / 2) * r := by
        rw [hσ_sq]; field_simp [hr.ne']
      rw [harg] at hgt
      calc (∫ t in Set.Ici r, Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|))
          ≤ (1 / (Real.pi * r)) * ((1 / (2 * (σ ^ 2 / 2) * r)) * Real.exp (-(Δ / 2) * r)) :=
            h1.trans (mul_le_mul_of_nonneg_left hgt (by positivity))
        _ = (1 / (Real.pi * Δ * r)) * Real.exp (-(Δ / 2) * r) := by rw [← mul_assoc, hcoef]
    have hint_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|))
        (Set.Iic (-r)) volume := by
      have hdom := ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (1 / (Real.pi * r))).integrableOn (s := Set.Iic (-r))
      refine hdom.mono' hmeas_abs_tail.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have ht_le : t ≤ -r := ht
      have ht_neg : t < 0 := lt_of_le_of_lt ht_le (neg_lt_zero.mpr hr)
      rw [Real.norm_of_nonneg (by positivity), abs_of_neg ht_neg]
      have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
      rw [hexp, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos hr)
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    calc |I_r|
        ≤ (M_p + M_m) / 2 * ∫ t in {t : ℝ | r ≤ |t|},
            Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|) := by
          simpa [integral_const_mul] using hI_le1
      _ = (M_p + M_m) / 2 * (2 * ∫ t in Set.Ici r,
            Real.exp (-σ ^ 2 * t ^ 2 / 2) / (Real.pi * |t|)) := by
          rw [hsplit_set, setIntegral_union hdisj measurableSet_Ici hint_neg hint_pos, hneg_eq, two_mul]
      _ ≤ (M_p + M_m) / 2 * (2 * ((1 / (Real.pi * Δ * r)) * Real.exp (-(Δ / 2) * r))) := by
          gcongr
      _ = (2 / (Real.pi * Δ * r)) * ((M_p + M_m) / 2) * Real.exp (-(Δ / 2) * r) := by ring
  -- Step 2: Evaluate `I_r` by Fubini on `|t| ≥ ε` (`ε = r / (n + 2) → 0⁺`) and dominated convergence!
  have hIr_eq_sinc : I_r =
      (1 / 2) * ((∫ E in Set.Ici Δ, gaussSinc σ E ∂μ_plus) +
        (∫ E in Set.Ici Δ, gaussSinc σ E ∂μ_minus)) := by
    let ε_seq : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 2)
    have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n ↦ div_pos hr (by positivity)
    have hε_lt : ∀ n : ℕ, ε_seq n < r := fun n ↦ by
      dsimp [ε_seq]
      rw [div_lt_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let sincCut : ℕ → ℝ → ℝ := fun n E ↦
      ∫ t in {t : ℝ | ε_seq n ≤ |t|}, (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)
    have hIr_eq_cut : ∀ n : ℕ, I_r =
        (1 / 2) * ((∫ E in Set.Ici Δ, sincCut n E ∂μ_plus) +
          (∫ E in Set.Ici Δ, sincCut n E ∂μ_minus)) := by
      intro n
      have hS_sub : {t : ℝ | r ≤ |t|} ⊆ {t : ℝ | ε_seq n ≤ |t|} :=
        fun t ht ↦ le_trans (hε_lt n).le ht
      have hSn_meas : MeasurableSet {t : ℝ | ε_seq n ≤ |t|} :=
        (isClosed_le continuous_const continuous_abs).measurableSet
      have hSr_meas : MeasurableSet {t : ℝ | r ≤ |t|} :=
        (isClosed_le continuous_const continuous_abs).measurableSet
      have hEq_set : I_r = ∫ t in {t : ℝ | ε_seq n ≤ |t|},
          (Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re := by
        dsimp only [I_r]
        symm
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hSn_meas.nullMeasurableSet hS_sub ?_
        filter_upwards with t ht
        have hlt : |t| < r := not_le.mp ht.2
        simp [hD_zero t hlt]
      rw [hEq_set]
      have hpt_re : ∀ t : ℝ, (Complex.I / 4 * D_odd t * ((w t : ℝ) : ℂ)).re =
          (1 / 2) * ((∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂μ_plus) +
            (∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂μ_minus)) := by
        intro t
        rw [hD_repr t]
        have hsimpl : ∀ S : ℂ, Complex.I / 4 * ((-2 * Complex.I) * S) * ((w t : ℝ) : ℂ) =
            ((1 / 2 : ℝ) : ℂ) * (((w t : ℝ) : ℂ) * S) := fun S ↦ by
          have hc : Complex.I / 4 * (-2 * Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
          calc Complex.I / 4 * ((-2 * Complex.I) * S) * ((w t : ℝ) : ℂ)
              = (Complex.I / 4 * (-2 * Complex.I)) * (((w t : ℝ) : ℂ) * S) := by ring
            _ = ((1 / 2 : ℝ) : ℂ) * (((w t : ℝ) : ℂ) * S) := by rw [hc]
        rw [hsimpl]
        have hofReal : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
            (∫ E in Set.Ici Δ, ((Real.sin (E * t) : ℝ) : ℂ) ∂ν) =
              ((∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν : ℝ) : ℂ) := fun ν _ ↦
          integral_ofReal
        rw [hofReal μ_plus, hofReal μ_minus, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.ofReal_re, mul_add, ← integral_const_mul, ← integral_const_mul]
        congr 1; congr 1 <;> (refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ by ring))
      simp_rw [hpt_re]
      -- Fubini on `{|t| ≥ ε_seq n} × Ici Δ` where `|sin(E t) * w t| ≤ exp(-σ² t² / 2) / (π ε_n)`
      have hfub : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
          (∫ t in {t : ℝ | ε_seq n ≤ |t|}, (∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂ν)) =
            ∫ E in Set.Ici Δ, sincCut n E ∂ν := by
        intro ν _
        have hprod_int : Integrable (Function.uncurry fun t E : ℝ ↦ Real.sin (E * t) * w t)
            ((volume.restrict {t : ℝ | ε_seq n ≤ |t|}).prod (ν.restrict (Set.Ici Δ))) := by
          have hbound_t : Integrable (fun t : ℝ ↦ Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n))
              (volume.restrict {t : ℝ | ε_seq n ≤ |t|}) :=
            ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).div_const _).integrableOn
          have hbound_prod : Integrable (fun p : ℝ × ℝ ↦
              (Real.exp (-(σ ^ 2 / 2) * p.1 ^ 2) / (Real.pi * ε_seq n)) * (1 : ℝ))
              ((volume.restrict {t : ℝ | ε_seq n ≤ |t|}).prod (ν.restrict (Set.Ici Δ))) :=
            hbound_t.mul_prod (integrable_const (1 : ℝ))
          have hmeas : AEStronglyMeasurable (Function.uncurry fun t E : ℝ ↦ Real.sin (E * t) * w t)
              ((volume.restrict {t : ℝ | ε_seq n ≤ |t|}).prod (ν.restrict (Set.Ici Δ))) := by
            have hm : Measurable (fun p : ℝ × ℝ ↦ Real.sin (p.2 * p.1) *
                (Real.exp (-σ ^ 2 * p.1 ^ 2 / 2) / (Real.pi * p.1))) :=
              (Real.measurable_sin.comp (measurable_snd.mul measurable_fst)).mul
                ((Real.measurable_exp.comp (by fun_prop)).div (measurable_const.mul measurable_fst))
            exact hm.aestronglyMeasurable
          refine hbound_prod.mono' hmeas ?_
          have hae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict {t : ℝ | ε_seq n ≤ |t|}).prod (ν.restrict (Set.Ici Δ))),
              ε_seq n ≤ |p.1| := by
            have hset_meas : MeasurableSet {p : ℝ × ℝ | ε_seq n ≤ |p.1|} :=
              (isClosed_le continuous_const (continuous_abs.comp continuous_fst)).measurableSet
            rw [Measure.ae_prod_iff_ae_ae hset_meas]
            filter_upwards [ae_restrict_mem hSn_meas] with t ht
            exact Filter.Eventually.of_forall fun _ ↦ ht
          filter_upwards [hae1] with ⟨t, E⟩ ht
          change ‖Real.sin (E * t) * w t‖ ≤ _
          rw [Real.norm_eq_abs, abs_mul, mul_one]
          dsimp [w]
          rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos]
          have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
          rw [hexp]
          have h1 : Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * |t|) ≤
              Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos (hε_pos n))
              (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
          exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans h1
        rw [integral_integral_swap hprod_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
        dsimp only [sincCut]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp [w]; ring
      have hint_t : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
          Integrable (fun t : ℝ ↦ ∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂ν)
            (volume.restrict {t : ℝ | ε_seq n ≤ |t|}) := by
        intro ν _
        have hbound_t : Integrable (fun t : ℝ ↦ ν.real (Set.Ici Δ) *
            (Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n)))
            (volume.restrict {t : ℝ | ε_seq n ≤ |t|}) :=
          (((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).div_const _).const_mul _).integrableOn
        have heq_f : (fun t : ℝ ↦ ∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂ν) =
            fun t ↦ (∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν) * w t := by
          funext t; rw [integral_mul_const]
        have hc1 : Continuous (fun t : ℝ ↦ ∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν) :=
          MeasureTheory.continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
            (fun t ↦ (Real.continuous_sin.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
            (fun t ↦ Filter.Eventually.of_forall fun E ↦ by
              simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (E * t))
            (integrable_const 1)
            (Filter.Eventually.of_forall fun E ↦ by fun_prop)
        have hmeas_w' : Measurable w :=
          (Real.measurable_exp.comp (by fun_prop)).div (measurable_const.mul measurable_id)
        have hmeas_f : AEStronglyMeasurable (fun t : ℝ ↦ ∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂ν)
            (volume.restrict {t : ℝ | ε_seq n ≤ |t|}) := by
          rw [heq_f]
          exact (hc1.aestronglyMeasurable).mul hmeas_w'.aestronglyMeasurable
        refine hbound_t.mono' hmeas_f ?_
        filter_upwards [ae_restrict_mem hSn_meas] with t ht
        rw [show (∫ E in Set.Ici Δ, Real.sin (E * t) * w t ∂ν) =
            (∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν) * w t from congrFun heq_f t,
          Real.norm_eq_abs, abs_mul]
        have hsin_int : |∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν| ≤ ν.real (Set.Ici Δ) := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ E in Set.Ici Δ, Real.sin (E * t) ∂ν‖
              ≤ ∫ E in Set.Ici Δ, ‖Real.sin (E * t)‖ ∂ν := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Set.Ici Δ, (1 : ℝ) ∂ν := setIntegral_mono_on
                ((integrable_const 1).mono'
                  (Real.continuous_sin.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun E ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)).norm
                (integrable_const 1) measurableSet_Ici fun E _ ↦ by
                  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _
            _ = ν.real (Set.Ici Δ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
        have hw_le : |w t| ≤ Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n) := by
          dsimp [w]
          rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos Real.pi_pos]
          have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
          rw [hexp]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos Real.pi_pos (hε_pos n))
            (mul_le_mul_of_nonneg_left ht Real.pi_pos.le)
        exact mul_le_mul hsin_int hw_le (abs_nonneg _) measureReal_nonneg
      rw [integral_const_mul, integral_add (hint_t μ_plus) (hint_t μ_minus), hfub μ_plus, hfub μ_minus]
    -- Dominated convergence of `sincCut n E → gaussSinc σ E` on `E ∈ Set.Ici Δ`
    have hsinc_tendsto : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        Tendsto (fun n : ℕ ↦ ∫ E in Set.Ici Δ, sincCut n E ∂ν) atTop
          (𝓝 (∫ E in Set.Ici Δ, gaussSinc σ E ∂ν)) := by
      intro ν _
      have hcut_diff : ∀ (n : ℕ) (E : ℝ), 0 < E →
          gaussSinc σ E - sincCut n E =
            (2 / Real.pi) * ∫ t in Set.Ioo (0 : ℝ) (ε_seq n),
              (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2) := by
        intro n E hE
        have hfull_int : Integrable (fun t : ℝ ↦
            (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) volume := by
          refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).const_mul (E / Real.pi)).mono'
            ((((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div
              (measurable_const.mul measurable_id)).mul
              (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
          rw [hexp]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          by_cases ht : t = 0
          · subst ht; simp only [mul_zero, Real.sin_zero, div_zero, abs_zero]; positivity
          · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
            have hsin : |Real.sin (E * t)| ≤ E * |t| := by
              simpa [abs_mul, abs_of_pos hE] using Real.abs_sin_le_abs (x := E * t)
            rw [div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr ht)) Real.pi_pos]
            nlinarith [Real.pi_pos]
        have hSn_meas : MeasurableSet {t : ℝ | ε_seq n ≤ |t|} :=
          (isClosed_le continuous_const continuous_abs).measurableSet
        have hcompl_eq : {t : ℝ | ε_seq n ≤ |t|}ᶜ = Set.Ioo (-(ε_seq n)) (ε_seq n) := by
          ext t; simp [abs_lt]
        have hsplit := integral_add_compl hSn_meas hfull_int
        have hsub : gaussSinc σ E - sincCut n E =
            ∫ t in Set.Ioo (-(ε_seq n)) (ε_seq n),
              (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2) := by
          dsimp [gaussSinc, sincCut]
          rw [← hcompl_eq]
          linarith
        rw [hsub]
        -- Even integrand on `(-ε, ε)` = `2 * ∫_{(0, ε)}`
        have hsplit0 : Set.Ioo (-(ε_seq n)) (ε_seq n) =
            (Set.Ioo (-(ε_seq n)) 0 ∪ {(0 : ℝ)}) ∪ Set.Ioo 0 (ε_seq n) := by
          ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_trichotomy t 0 with hlt | rfl | hgt
            · exact Or.inl (Or.inl ⟨h1, hlt⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hgt, h2⟩
          · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
            · exact ⟨h1, lt_trans h2 (hε_pos n)⟩
            · exact ⟨neg_lt_zero.mpr (hε_pos n), hε_pos n⟩
            · exact ⟨lt_trans (neg_lt_zero.mpr (hε_pos n)) h1, h2⟩
        have hneg_pos : (∫ t in Set.Ioo (-(ε_seq n)) 0,
              (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) =
            ∫ t in Set.Ioo (0 : ℝ) (ε_seq n),
              (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (neg_nonpos.mpr (hε_pos n).le),
            ← intervalIntegral.integral_of_le (hε_pos n).le]
          have h := intervalIntegral.integral_comp_neg (a := -(ε_seq n)) (b := 0)
            (f := fun s : ℝ ↦ (Real.sin (E * s) / (Real.pi * s)) * Real.exp (-σ ^ 2 * s ^ 2 / 2))
          simp only [neg_zero, neg_neg] at h
          rw [← h]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [mul_neg, Real.sin_neg]; ring_nf
        have hdisj1 : Disjoint (Set.Ioo (-(ε_seq n)) 0 ∪ {(0 : ℝ)}) (Set.Ioo 0 (ε_seq n)) := by
          rw [Set.disjoint_left]; intro t h1 h2
          rcases h1 with h1 | h1
          · linarith [h1.2, h2.1]
          · rw [Set.mem_singleton_iff] at h1; linarith [h2.1]
        have hdisj2 : Disjoint (Set.Ioo (-(ε_seq n)) 0) {(0 : ℝ)} := by
          rw [Set.disjoint_left]; intro t h1 h2; rw [Set.mem_singleton_iff] at h2; linarith [h1.2]
        have hsing0 : (∫ t in ({(0 : ℝ)} : Set ℝ),
            (Real.sin (E * t) / (Real.pi * t)) * Real.exp (-σ ^ 2 * t ^ 2 / 2)) = 0 :=
          MeasureTheory.setIntegral_measure_zero _ (Real.volume_singleton)
        rw [hsplit0,
          setIntegral_union hdisj1 measurableSet_Ioo hfull_int.integrableOn hfull_int.integrableOn,
          setIntegral_union hdisj2 (measurableSet_singleton 0) hfull_int.integrableOn hfull_int.integrableOn,
          hsing0, add_zero, hneg_pos, ← two_mul, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        field_simp [Real.pi_ne_zero]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (10 : ℝ))
        ?_ (integrable_const (10 : ℝ)) ?_ ?_
      · intro n
        have hcont_cut : Continuous (sincCut n) := by
          refine MeasureTheory.continuous_of_dominated
            (bound := fun t ↦ Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n))
            (fun E ↦ (((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div
              (measurable_const.mul measurable_id)).mul
              (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable)
            (fun E ↦ by
              filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet] with t ht
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos,
                abs_of_pos (Real.exp_pos _)]
              have hexp : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
              rw [hexp]
              calc |Real.sin (E * t)| / (Real.pi * |t|) * Real.exp (-(σ ^ 2 / 2) * t ^ 2)
                  ≤ 1 / (Real.pi * |t|) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
                      (Real.exp_pos _).le
                _ ≤ 1 / (Real.pi * ε_seq n) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) :=
                    mul_le_mul_of_nonneg_right
                      (one_div_le_one_div_of_le (mul_pos Real.pi_pos (hε_pos n))
                        (mul_le_mul_of_nonneg_left ht Real.pi_pos.le))
                      (Real.exp_pos _).le
                _ = Real.exp (-(σ ^ 2 / 2) * t ^ 2) / (Real.pi * ε_seq n) := by ring)
            (((integrable_exp_neg_mul_sq (by positivity : 0 < σ ^ 2 / 2)).div_const _).integrableOn)
            (Filter.Eventually.of_forall fun t ↦ by fun_prop)
        exact hcont_cut.aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
        have hE_pos : 0 < E := lt_of_lt_of_le hΔ hE
        have hgs_le1 : |gaussSinc σ E| ≤ 1 := by
          have ⟨hnn, hle1, _⟩ := one_sub_gaussSinc_le hσ_pos hE_pos
          rw [abs_of_nonneg hnn]
          linarith
        have hdiff_le : |gaussSinc σ E - sincCut n E| ≤ 8 / Real.pi := by
          rw [hcut_diff n E hE_pos, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
          have h4 := abs_small_sinc_gaussian_le hσ_pos hE_pos (hε_pos n)
          calc 2 / Real.pi * |∫ t in Set.Ioo 0 (ε_seq n),
                Real.sin (E * t) / t * Real.exp (-σ ^ 2 * t ^ 2 / 2)|
              ≤ 2 / Real.pi * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 8 / Real.pi := by ring
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h8pi : 8 / Real.pi ≤ 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        rw [Real.norm_eq_abs]
        have htri : |sincCut n E| ≤ |gaussSinc σ E| + |gaussSinc σ E - sincCut n E| := by
          have e : sincCut n E = gaussSinc σ E - (gaussSinc σ E - sincCut n E) := by ring
          conv_lhs => rw [e]
          exact abs_sub _ _
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
        have hE_pos : 0 < E := lt_of_lt_of_le hΔ hE
        have hdiff0 : Tendsto (fun n : ℕ ↦ gaussSinc σ E - sincCut n E) atTop (𝓝 0) := by
          have hbound_n : ∀ n : ℕ, |gaussSinc σ E - sincCut n E| ≤ (2 * E / Real.pi) * ε_seq n := by
            intro n
            rw [hcut_diff n E hE_pos, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos),
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hε_pos n).le]
            have hle : |∫ t in (0 : ℝ)..(ε_seq n),
                (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)| ≤ E * ε_seq n := by
              calc |∫ t in (0 : ℝ)..(ε_seq n), (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)|
                  = ‖∫ t in (0 : ℝ)..(ε_seq n), (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)‖ :=
                    (Real.norm_eq_abs _).symm
                _ ≤ E * |ε_seq n - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                    have hexp1 : Real.exp (-σ ^ 2 * t ^ 2 / 2) ≤ 1 := by
                      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg σ, sq_nonneg t]
                    by_cases ht : t = 0
                    · subst ht; simp [hE_pos.le]
                    · rw [abs_div]
                      have hsin : |Real.sin (E * t)| ≤ E * |t| := by
                        simpa [abs_mul, abs_of_pos hE_pos] using Real.abs_sin_le_abs (x := E * t)
                      exact (mul_le_of_le_one_right (by positivity) hexp1).trans
                        ((div_le_iff₀ (abs_pos.mpr ht)).mpr hsin)
                _ = E * ε_seq n := by rw [sub_zero, abs_of_pos (hε_pos n)]
            calc 2 / Real.pi * |∫ t in (0 : ℝ)..(ε_seq n),
                  (Real.sin (E * t) / t) * Real.exp (-σ ^ 2 * t ^ 2 / 2)|
                ≤ 2 / Real.pi * (E * ε_seq n) := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = 2 * E / Real.pi * ε_seq n := by ring
          refine squeeze_zero_norm hbound_n ?_
          simpa using hε_lim.const_mul (2 * E / Real.pi)
        have hlim := tendsto_const_nhds (x := gaussSinc σ E) |>.sub hdiff0
        simpa using hlim
    have hconst_lim : Tendsto (fun _ : ℕ ↦ I_r) atTop (𝓝 I_r) := tendsto_const_nhds
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        (1 / 2) * ((∫ E in Set.Ici Δ, sincCut n E ∂μ_plus) +
          (∫ E in Set.Ici Δ, sincCut n E ∂μ_minus))) atTop
        (𝓝 ((1 / 2) * ((∫ E in Set.Ici Δ, gaussSinc σ E ∂μ_plus) +
          (∫ E in Set.Ici Δ, gaussSinc σ E ∂μ_minus)))) :=
      ((hsinc_tendsto μ_plus).add (hsinc_tendsto μ_minus)).const_mul (1 / 2)
    have hconst_eq : (fun _ : ℕ ↦ I_r) = fun n ↦
        (1 / 2) * ((∫ E in Set.Ici Δ, sincCut n E ∂μ_plus) +
          (∫ E in Set.Ici Δ, sincCut n E ∂μ_minus)) := funext hIr_eq_cut
    rw [hconst_eq] at hconst_lim
    exact tendsto_nhds_unique hconst_lim hrhs_lim
  -- Step 3: Compare `M_p = (M_p + M_m) / 2` with `I_r` using `one_sub_gaussSinc_le`!
  have hdiff_tail : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      ν.real (Set.Ici Δ) - ∫ E in Set.Ici Δ, gaussSinc σ E ∂ν ≤
        Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r) * Real.exp (-(Δ / 2) * r) * ν.real (Set.Ici Δ) := by
    intro ν _
    have hcoef_eq : Real.sqrt (2 / Real.pi) * (σ / Δ) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) =
        Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r) * Real.exp (-(Δ / 2) * r) := by
      have h1 : σ / Δ = 1 / Real.sqrt (Δ * r) := by
        dsimp [σ]
        rw [Real.sqrt_div hΔ.le, Real.sqrt_mul hΔ.le]
        have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ.le
        field_simp [(Real.sqrt_pos.mpr hΔ).ne', (Real.sqrt_pos.mpr hr).ne']
        nlinarith [hsq]
      have h2 : -Δ ^ 2 / (2 * σ ^ 2) = -(Δ / 2) * r := by
        rw [hσ_sq]; field_simp [hΔ.ne', hr.ne']
      rw [h1, h2]; ring
    have hgs_int' : IntegrableOn (gaussSinc σ) (Set.Ici Δ) ν := by
      refine (integrable_const (1 : ℝ)).mono' (continuous_gaussSinc hσ_pos).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
      have ⟨hnn, hle1, _⟩ := one_sub_gaussSinc_le hσ_pos (lt_of_lt_of_le hΔ hE)
      rw [Real.norm_of_nonneg hnn]
      linarith
    have hsub_eq : ν.real (Set.Ici Δ) - ∫ E in Set.Ici Δ, gaussSinc σ E ∂ν =
        ∫ E in Set.Ici Δ, (1 - gaussSinc σ E) ∂ν := by
      rw [integral_sub (integrable_const 1) hgs_int', setIntegral_const, smul_eq_mul, mul_one]
    rw [hsub_eq]
    calc ∫ E in Set.Ici Δ, (1 - gaussSinc σ E) ∂ν
        ≤ ∫ _ in Set.Ici Δ,
            (Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r) * Real.exp (-(Δ / 2) * r)) ∂ν := by
          refine setIntegral_mono_on ((integrable_const 1).sub hgs_int') (integrable_const _)
            measurableSet_Ici fun E hE ↦ ?_
          have hE_pos : 0 < E := lt_of_lt_of_le hΔ hE
          have hle := (one_sub_gaussSinc_le hσ_pos hE_pos).2.2
          have hmono1 : σ / E ≤ σ / Δ := div_le_div_of_nonneg_left hσ_pos.le hΔ hE
          have hmono2 : Real.exp (-E ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) := by
            rw [Real.exp_le_exp]
            exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hΔ.le hE 2)) (by positivity)
          rw [← hcoef_eq]
          exact hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmono1 (Real.sqrt_nonneg _))
            hmono2 (Real.exp_pos _).le (by positivity))
      _ = Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r) * Real.exp (-(Δ / 2) * r) * ν.real (Set.Ici Δ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- Combine `M_p = (M_p + M_m) / 2 = I_r + (1/2) * (tail_+ + tail_-)`!
  have hnorm_g0 : ‖g_plus 0‖ = (M_p + M_m) / 2 := by
    rw [hg0_eq, Complex.norm_real, Real.norm_of_nonneg hMp_nn, ← hM_eq]; ring
  rw [hnorm_g0]
  have hcomb : (M_p + M_m) / 2 - I_r ≤
      Real.sqrt (2 / Real.pi) / Real.sqrt (Δ * r) * Real.exp (-(Δ / 2) * r) * ((M_p + M_m) / 2) := by
    rw [hIr_eq_sinc]
    have hp := hdiff_tail μ_plus
    have hm := hdiff_tail μ_minus
    dsimp only [M_p, M_m]
    linarith
  have hI_le : I_r ≤ |I_r| := le_abs_self I_r
  linarith [hIr_bound]

/-- **CLAY SPEC `CS-K57'` Core Weld (`core_equalTime_exponential_cluster`, `ClaySpec §76.3 K57'`):**
    For any `Q : GroundedYangMills4DCore G L`, any two excited states `ψ₁, ψ₂ : Q.H` orthogonal to
    `Q.Ω` (`⟪Q.Ω, ψ₁⟫ = 0`, `⟪Q.Ω, ψ₂⟫ = 0`) whose time-translated matrix elements have positive
    finite Borel spectral measures `μ_+, μ_-` on `[Q.Δ, ∞)` and satisfy spacelike locality
    `⟪ψ₁, Q.U_poincare ⟨![t, 0, 0, 0], 1⟩ ψ₂⟫_ℂ = ⟪ψ₂, Q.U_poincare ⟨![-t, 0, 0, 0], 1⟩ ψ₁⟫_ℂ`
    on `|t| < r` (`r ≥ 1 / Q.Δ`), the equal-time connected correlator obeys exponential clustering
      `‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤ (μ_+.real (Set.Ici Q.Δ) + μ_-.real (Set.Ici Q.Δ)) * exp(-(Q.Δ / 2) * r)`! -/
theorem core_equalTime_exponential_cluster
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L)
    (ψ₁ ψ₂ : Q.H)
    (μ_plus μ_minus : Measure ℝ) [IsFiniteMeasure μ_plus] [IsFiniteMeasure μ_minus]
    {r : ℝ} (hr : 1 / Q.Δ ≤ r)
    (hspec_p : ∀ t : ℝ, ⟪ψ₁, Q.U_poincare ⟨![t, 0, 0, 0], 1⟩ ψ₂⟫_ℂ =
      ∫ E in Set.Ici Q.Δ, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_plus)
    (hspec_m : ∀ t : ℝ, ⟪ψ₂, Q.U_poincare ⟨![-t, 0, 0, 0], 1⟩ ψ₁⟫_ℂ =
      ∫ E in Set.Ici Q.Δ, Complex.exp (Complex.I * (t : ℂ) * (E : ℂ)) ∂μ_minus)
    (hloc : ∀ t : ℝ, |t| < r →
      ⟪ψ₁, Q.U_poincare ⟨![t, 0, 0, 0], 1⟩ ψ₂⟫_ℂ =
        ⟪ψ₂, Q.U_poincare ⟨![-t, 0, 0, 0], 1⟩ ψ₁⟫_ℂ) :
    ‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤
      (μ_plus.real (Set.Ici Q.Δ) + μ_minus.real (Set.Ici Q.Δ)) *
        Real.exp (-(Q.Δ / 2) * r) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr Q.hΔ_pos) hr
  have hΔr : 1 ≤ Q.Δ * r := by
    have h1 := (div_le_iff₀ Q.hΔ_pos).mp hr
    linarith
  have hmain := equalTime_exponential_cluster_of_spectral_gap_and_locality μ_plus μ_minus
    Q.hΔ_pos hr_pos fun t ht ↦ by rw [← hspec_p t, ← hspec_m t]; exact hloc t ht
  have h0_eq : (∫ E in Set.Ici Q.Δ, Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (E : ℂ)) ∂μ_plus) =
      ⟪ψ₁, ψ₂⟫_ℂ := by
    rw [← hspec_p 0]
    have hvec : (![(0 : ℝ), 0, 0, 0] : Spacetime4) = 0 := by
      funext μ; fin_cases μ <;> rfl
    rw [hvec, show (⟨0, 1⟩ : PoincareProper4D) = 1 from rfl, Q.hU_one, ContinuousLinearMap.id_apply]
  dsimp only at hmain
  rw [h0_eq] at hmain
  have hcoef_le2 : 2 / (Real.pi * Q.Δ * r) + Real.sqrt (2 / Real.pi) / Real.sqrt (Q.Δ * r) ≤ 2 := by
    have hΔ_pos : 0 < Q.Δ := Q.hΔ_pos
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 2 / (Real.pi * Q.Δ * r) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq : 1 ≤ Real.sqrt (Q.Δ * r) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΔr
    have h2 : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by rw [div_le_one Real.pi_pos]; linarith)
    have h3 : Real.sqrt (2 / Real.pi) / Real.sqrt (Q.Δ * r) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le one_pos hsq)).mpr (h2.trans hsq)
    linarith
  have hM_nn : 0 ≤ (μ_plus.real (Set.Ici Q.Δ) + μ_minus.real (Set.Ici Q.Δ)) / 2 := by
    have h1 : 0 ≤ μ_plus.real (Set.Ici Q.Δ) := measureReal_nonneg
    have h2 : 0 ≤ μ_minus.real (Set.Ici Q.Δ) := measureReal_nonneg
    linarith
  calc ‖⟪ψ₁, ψ₂⟫_ℂ‖
      ≤ (2 / (Real.pi * Q.Δ * r) + Real.sqrt (2 / Real.pi) / Real.sqrt (Q.Δ * r)) *
          ((μ_plus.real (Set.Ici Q.Δ) + μ_minus.real (Set.Ici Q.Δ)) / 2) *
          Real.exp (-(Q.Δ / 2) * r) := hmain
    _ ≤ 2 * ((μ_plus.real (Set.Ici Q.Δ) + μ_minus.real (Set.Ici Q.Δ)) / 2) *
          Real.exp (-(Q.Δ / 2) * r) := by
        gcongr
    _ = (μ_plus.real (Set.Ici Q.Δ) + μ_minus.real (Set.Ici Q.Δ)) *
          Real.exp (-(Q.Δ / 2) * r) := by ring


/-! ### Subsection 4d. `BP-E7` & Full `TriedSolution6` Salvage: Analytic Cold-Window Positive Variance & Sieve Controls -/

section TriedSolution6Salvage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Real-analyticity of `fieldMean` at every `β ∈ ℝ` (salvaged from `TriedSolution6`). -/
theorem analyticAt_fieldMean {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x)) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ fieldMean s b N φ) β :=
  analyticAt_ymExpect4D hs N (hcont 0) β

/-- Real-analyticity of `fieldVar` at every `β ∈ ℝ` (salvaged from `TriedSolution6`). -/
theorem analyticAt_fieldVar {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x)) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ fieldVar s b N φ) β := by
  have heq : (fun b : ℝ ↦ fieldVar s b N φ) =
      fun b : ℝ ↦ ymExpect4D G s b N (fun U ↦ (φ 0 U) ^ 2) - (fieldMean s b N φ) ^ 2 := by
    funext b
    unfold fieldVar
    set κ : ℝ := fieldMean s b N φ
    have hfun : (fun U : Link4D N → G ↦ (φ 0 U - κ) ^ 2) =
        fun U ↦ ((φ 0 U) ^ 2 - 2 * (κ * φ 0 U)) + κ ^ 2 := by funext U; ring
    have c_sq : Continuous (fun U : Link4D N → G ↦ (φ 0 U) ^ 2) := (hcont 0).pow 2
    have c_lin : Continuous (fun U : Link4D N → G ↦ 2 * (κ * φ 0 U)) :=
      continuous_const.mul (continuous_const.mul (hcont 0))
    have hadd := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs b N (c_sq.sub c_lin)
      (continuous_const (y := κ ^ 2))
    dsimp only [Pi.sub_apply] at hadd
    have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs b N c_sq c_lin
    have hconst := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs b N (κ ^ 2)
    have hlin : ymExpect4D G s b N (fun U ↦ 2 * (κ * φ 0 U)) = 2 * κ * κ := by
      have h1 : (fun U : Link4D N → G ↦ 2 * (κ * φ 0 U)) = fun U ↦ (2 * κ) * φ 0 U := by
        funext U; ring
      rw [h1, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s b N (2 * κ) (φ 0)]; rfl
    rw [hfun, hadd]
    change ymExpect4D G s b N (fun U ↦ (φ 0 U) ^ 2 - 2 * (κ * φ 0 U)) +
      ymExpect4D G s b N (fun _ ↦ κ ^ 2) = _
    rw [hsub, hconst, hlin]; ring
  rw [heq]
  exact (analyticAt_ymExpect4D hs N ((hcont 0).pow 2) β).sub
    ((analyticAt_fieldMean hs N hcont β).pow 2)

/-- Real-analyticity of smeared lattice variance `latVar` at every `β ∈ ℝ` (salvaged from `TriedSolution6`). -/
theorem analyticAt_latVar {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (y : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ latVar s b N a φ R hR t₀ ht₀ y.1 hbdd hpos) β := by
  have heq : (fun b : ℝ ↦ latVar s b N a φ R hR t₀ ht₀ y.1 hbdd hpos) =
      fun b : ℝ ↦ conn N a φ s b (MvPolynomial.X y) (MvPolynomial.X y) :=
    funext fun b ↦ latVar_eq_conn hs b hcont y R hR t₀ ht₀ hbdd hpos
  rw [heq]
  exact analyticAt_conn hs hcont (MvPolynomial.X y) (MvPolynomial.X y) β

/-- Real-analyticity of `latVar` for `plaqCubeCellField` (salvaged from `TriedSolution6`). -/
theorem analyticAt_latVar_plaqCubeCellField {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (y : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0) (β : ℝ) :
    AnalyticAt ℝ
      (fun b : ℝ ↦ latVar s b N a (plaqCubeCellField s) R hR t₀ ht₀ y.1 hbdd hpos) β :=
  analyticAt_latVar hs N a (fun σ ↦ continuous_plaqCubeCellField hs σ) y hR ht₀ hbdd hpos β

/-- Real-analyticity of `latVar` for `plaqCellField` (salvaged from `TriedSolution6`). -/
theorem analyticAt_latVar_plaqCellField {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (y : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0) (β : ℝ) :
    AnalyticAt ℝ
      (fun b : ℝ ↦ latVar s b N a (plaqCellField s) R hR t₀ ht₀ y.1 hbdd hpos) β :=
  analyticAt_latVar hs N a (fun σ ↦ continuous_plaqCellField hs σ) y hR ht₀ hbdd hpos β

/-- Isolated zeros of any real-analytic function on `ℝ` non-vanishing at one point (salvaged from `TriedSolution6`). -/
theorem isolated_zeros_of_analytic_ne_zero {V : ℝ → ℝ}
    (hV : ∀ β : ℝ, AnalyticAt ℝ V β) {β₁ : ℝ} (h1 : V β₁ ≠ 0) (b : ℝ) :
    ∀ᶠ x in 𝓝[≠] b, V x ≠ 0 := by
  rcases (hV b).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hAn : AnalyticOnNhd ℝ V Set.univ := fun x _ ↦ hV x
    have h0 := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ b) h
    exact h1 (h0 (Set.mem_univ β₁))
  · exact h

/-- Compact-interval finiteness of zeros of a non-zero real-analytic function (salvaged from `TriedSolution6`). -/
theorem finite_zeros_Icc_of_analytic {V : ℝ → ℝ}
    (hV : ∀ β : ℝ, AnalyticAt ℝ V β) {β₁ : ℝ} (h1 : V β₁ ≠ 0) (u v : ℝ) :
    {β : ℝ | β ∈ Set.Icc u v ∧ V β = 0}.Finite := by
  set Z : Set ℝ := {β : ℝ | β ∈ Set.Icc u v ∧ V β = 0}
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun b ↦ (hV b).continuousAt
  have hZ_compact : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.and (isClosed_eq hVc continuous_const)) fun _ hx ↦ hx.1
  have hrad : ∀ b : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ b → |x - b| < r → V x ≠ 0 :=
    fun b ↦ exists_radius_ne_zero (isolated_zeros_of_analytic_ne_zero hV h1 b)
  choose r hr_pos hr_ne using hrad
  obtain ⟨t, _, ht_fin, ht_cov⟩ :=
    hZ_compact.elim_finite_subcover_image (fun b _ ↦ Metric.isOpen_ball)
      (fun b hb ↦ Set.mem_biUnion hb (Metric.mem_ball_self (hr_pos b)))
  refine ht_fin.subset fun x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨b, hbt, hxb⟩
  by_cases hxeq : x = b
  · rwa [hxeq]
  · exfalso
    rw [Metric.mem_ball, Real.dist_eq] at hxb
    exact hr_ne b x hxeq hxb hx.2

/-- Unconditional zero-set finiteness of `plaqCubeCellField` `latVar` for EVERY compact connected
    simple Lie group on every compact interval `[u, v]` (salvaged from `TriedSolution6`). -/
theorem simpleLie_finite_zeros_cube_latVar_Icc
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] {n : ℕ} (hN0 : N = 2 * n) (hn : 8 ≤ n)
    {a : ℝ} (ha : 0 < a)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : 2 * a ≤ t₀) (hroom : R + 2 * t₀ < (n : ℝ) * a)
    (u v : ℝ) :
    {β : ℝ | β ∈ Set.Icc u v ∧
      latVar L.carrier.wilsonPlaq β (cube4 N) a
        (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos = 0}.Finite := by
  obtain ⟨β_sched, _, hvar_pos⟩ := carrier_cube_schedule_near L.carrier
    (fun _ : ℕ ↦ N) (fun _ : ℕ ↦ n) (fun _ ↦ hN0) (fun _ ↦ hn)
    (fun _ : ℕ ↦ a) (fun _ ↦ ha) x hR ht₀ hbdd hpos hre htight
    (fun _ ↦ h2) (fun _ ↦ hroom) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ one_pos)
  exact finite_zeros_Icc_of_analytic
    (analyticAt_latVar_plaqCubeCellField L.carrier.continuous_wilsonPlaq (cube4 N) a
      x hR ht₀ hbdd hpos) (hvar_pos 0).ne' u v

end TriedSolution6Salvage

section TriedSolution6ColdWindows

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Open sub-interval upgrade for positive real-analytic functions (salvaged from `TriedSolution6`). -/
theorem exists_open_subinterval_pos_of_analytic {V : ℝ → ℝ}
    (hV : ∀ β : ℝ, AnalyticAt ℝ V β)
    {a₀ b₀ : ℝ} (_hab : a₀ < b₀)
    (hpos_pt : ∃ β_star : ℝ, a₀ < β_star ∧ β_star < b₀ ∧ 0 < V β_star) :
    ∃ u v : ℝ, a₀ < u ∧ u < v ∧ v < b₀ ∧ ∀ β : ℝ, u < β → β < v → 0 < V β := by
  obtain ⟨β_star, hlo, hhi, hVpos⟩ := hpos_pt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun b ↦ (hV b).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hVc) β_star hVpos
  set η : ℝ := min (r / 2) (min ((β_star - a₀) / 2) ((b₀ - β_star) / 2))
  have hη : 0 < η := lt_min (half_pos hr)
    (lt_min (half_pos (sub_pos.mpr hlo)) (half_pos (sub_pos.mpr hhi)))
  have hη_r : η ≤ r / 2 := min_le_left _ _
  have hη_lo : η ≤ (β_star - a₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_hi : η ≤ (b₀ - β_star) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β_star - η, β_star + η, by linarith, by linarith, by linarith, fun β h1 h2 ↦ ?_⟩
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Strictly-cold coupling set `{β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80}`. -/
def strictColdAtOf (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) : Set ℝ :=
  {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80}

/-- Universal strict last cold coupling `sSup {β | A(β, N) < 1 / 80}` (salvaged from `TriedSolution6`). -/
def strictLastColdOf (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) : ℝ :=
  sSup (strictColdAtOf G L N)

private lemma general_defectSlope_isolated_zeros
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) (b : ℝ) :
    ∀ᶠ x in 𝓝[≠] b, defectSlope L.carrier.wilsonPlaq x N ≠ 0 := by
  have hb_pos : 0 < lastColdOf G L N := lastColdOf_pos G L hN
  have hA_cont := Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N)
    (fun x : ℝ ↦ defectSlope L.carrier.wilsonPlaq x N)
    hb_pos hA_cont.continuousOn
    (fun x hx ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq hx.1 hN)
  have hξ_pos : 0 < defectSlope L.carrier.wilsonPlaq ξ N := by
    rw [hslope, lastColdOf_bar G L hN, swapDefect4D_beta_zero, sub_zero, sub_zero]
    exact div_pos (by norm_num) hb_pos
  exact defectSlope_isolated_zeros L.carrier.continuous_wilsonPlaq ⟨ξ, hξ_pos.ne'⟩ b

private lemma general_level_isolated
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) (val : ℝ)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[≠] b, swapDefect4D G L.carrier.wilsonPlaq x N ≠ val := by
  have han : AnalyticAt ℝ (fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N - val) b :=
    (analyticAt_swapDefect4D L.carrier.continuous_wilsonPlaq hb hN).fun_sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hz : ∀ᶠ y in 𝓝 b, defectSlope L.carrier.wilsonPlaq y N = 0 := by
      filter_upwards [h.eventually_nhds, lt_mem_nhds hb] with y hy hy0
      have hd := hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq hy0 hN
      have hc : HasDerivAt (fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N) 0 y :=
        (hasDerivAt_const y val).congr_of_eventuallyEq (hy.mono fun x hx ↦ by
          have hx' : swapDefect4D G L.carrier.wilsonPlaq x N - val = 0 := hx; linarith)
      exact hd.unique hc
    obtain ⟨x, hx1, hx2⟩ :=
      ((hz.filter_mono nhdsWithin_le_nhds).and (general_defectSlope_isolated_zeros G L hN b)).exists
    exact hx2 hx1
  · exact h.mono fun x hx hxa ↦ hx (by rw [hxa, sub_self])

/-- Properties of `strictLastColdOf G L N` (salvaged from `TriedSolution6`). -/
theorem strictLastColdOf_properties
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    0 < strictLastColdOf G L N ∧
    strictLastColdOf G L N ≤ lastColdOf G L N ∧
    swapDefect4D G L.carrier.wilsonPlaq (strictLastColdOf G L N) N = 1 / 80 ∧
    (∀ {β : ℝ}, strictLastColdOf G L N < β →
      1 / 80 ≤ swapDefect4D G L.carrier.wilsonPlaq β N) ∧
    (64 ≤ N → 1 / (48 * (L.repDim : ℝ)) < strictLastColdOf G L N) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ strictLastColdOf G L N ∧
      ∀ β : ℝ, strictLastColdOf G L N - δ < β → β < strictLastColdOf G L N →
        swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80 ∧
        0 < defectSlope L.carrier.wilsonPlaq β N) := by
  set b_s : ℝ := strictLastColdOf G L N
  have hA_cont := Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
  have hbdd : BddAbove (strictColdAtOf G L N) := ⟨lastColdOf G L N, fun _ hβ ↦ le_lastColdOf G L hN hβ.le⟩
  have h0_mem : (0 : ℝ) ∈ strictColdAtOf G L N := by
    change swapDefect4D G L.carrier.wilsonPlaq 0 N < 1 / 80
    rw [swapDefect4D_beta_zero]; norm_num
  have hle_last : b_s ≤ lastColdOf G L N :=
    csSup_le ⟨0, h0_mem⟩ fun _ hβ ↦ le_lastColdOf G L hN hβ.le
  have habove : ∀ {β : ℝ}, b_s < β → 1 / 80 ≤ swapDefect4D G L.carrier.wilsonPlaq β N := by
    intro β hβ; by_contra hlt; exact absurd (le_csSup hbdd (not_le.mp hlt)) (not_le.mpr hβ)
  have hopen_lt : IsOpen {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80} :=
    isOpen_lt hA_cont continuous_const
  have hb_pos : 0 < b_s := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_lt 0 h0_mem
    have hmem : ε / 2 ∈ strictColdAtOf G L N :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hle : ε / 2 ≤ b_s := le_csSup hbdd hmem
    linarith
  have hbar : swapDefect4D G L.carrier.wilsonPlaq b_s N = 1 / 80 := by
    apply le_antisymm
    · by_contra hgt
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hA_cont) b_s (not_le.mp hgt)
      have hub : ∀ x ∈ strictColdAtOf G L N, x ≤ b_s - r / 2 := by
        intro x hx; by_contra hnot
        rcases le_or_gt x b_s with hle_bs | hgt_bs
        · have hgt_x : 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq x N :=
            hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
          have hx' : swapDefect4D G L.carrier.wilsonPlaq x N < 1 / 80 := hx; linarith
        · have hx' : swapDefect4D G L.carrier.wilsonPlaq x N < 1 / 80 := hx
          linarith [habove hgt_bs]
      have h1 : b_s ≤ b_s - r / 2 := csSup_le ⟨0, h0_mem⟩ hub
      linarith
    · by_contra hlt
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_lt b_s (not_le.mp hlt)
      have hmem : b_s + r / 2 ∈ strictColdAtOf G L N :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      have h1 : b_s + r / 2 ≤ b_s := le_csSup hbdd hmem
      linarith
  have hgt_pert : 64 ≤ N → 1 / (48 * (L.repDim : ℝ)) < b_s := by
    intro hN64
    set β_p : ℝ := 1 / (48 * (L.repDim : ℝ))
    have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.carrier.two_le_dim
    have hβp_pos : 0 < β_p := by dsimp [β_p]; positivity
    have hβp_96 : β_p ≤ 1 / 96 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1 := (swapDefect4D_one_le_104_mul_sq L.carrier hβp_pos.le le_rfl).2.2
    have hsq : β_p ^ 2 ≤ (1 / 96 : ℝ) ^ 2 := pow_le_pow_left₀ hβp_pos.le hβp_96 2
    have hstrict1 : swapDefect4D G L.carrier.wilsonPlaq β_p 1 < 1 / 80 := by linarith
    have hfar := (Aperanton.SwapDefectEnlargement.carrier_far L.carrier β_p one_pos
      hstrict1.le (by omega : 32 * 1 ≤ N)).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_lt β_p (lt_of_le_of_lt hfar hstrict1)
    have hmem : β_p + r / 2 ∈ strictColdAtOf G L N :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hle : β_p + r / 2 ≤ b_s := le_csSup hbdd hmem
    linarith
  have hiso_sub : ∀ᶠ x in 𝓝[≠] b_s, swapDefect4D G L.carrier.wilsonPlaq x N - 1 / 80 ≠ 0 :=
    (general_level_isolated G L hN (1 / 80) hb_pos).mono fun x hx h0 ↦ hx (sub_eq_zero.mp h0)
  obtain ⟨r₁, hr₁, hr₁_ne⟩ := exists_radius_ne_zero hiso_sub
  set ε₀ : ℝ := min r₁ b_s
  have hε₀ : 0 < ε₀ := lt_min hr₁ hb_pos
  have hne_left : ∀ x : ℝ, b_s - ε₀ < x → x < b_s →
      swapDefect4D G L.carrier.wilsonPlaq x N - 1 / 80 ≠ 0 := fun x hx1 hx2 ↦
    hr₁_ne x hx2.ne (by rw [abs_of_neg (by linarith)]; linarith [min_le_left r₁ b_s])
  have hsign := const_sign_Ioo (hA_cont.sub continuous_const) hne_left
    (x₀ := b_s - ε₀ / 2) (by linarith) (by linarith)
  have hlt_left : ∀ x : ℝ, b_s - ε₀ < x → x < b_s →
      swapDefect4D G L.carrier.wilsonPlaq x N < 1 / 80 := by
    rcases lt_or_gt_of_ne (hne_left (b_s - ε₀ / 2) (by linarith) (by linarith)) with hneg | hpos
    · intro x hx1 hx2
      have hneg_x := hsign.2 hneg x hx1 hx2
      dsimp only [Pi.sub_apply] at hneg_x; linarith
    · exfalso
      have hall_gt := hsign.1 hpos
      have hub : ∀ x ∈ strictColdAtOf G L N, x ≤ b_s - ε₀ := by
        intro x hx; by_contra hnot
        have hx' : swapDefect4D G L.carrier.wilsonPlaq x N < 1 / 80 := hx
        rcases lt_trichotomy x b_s with hlt_b | rfl | hgt_b
        · have hpos_x := hall_gt x (not_le.mp hnot) hlt_b
          dsimp only [Pi.sub_apply] at hpos_x; linarith
        · linarith
        · linarith [habove hgt_b]
      have hle : b_s ≤ b_s - ε₀ := csSup_le ⟨0, h0_mem⟩ hub
      linarith
  obtain ⟨δ, hδ, hδ_le, hslope_pos⟩ := deriv_pos_left_of_isolated
    (Ψ := fun x : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq x N)
    (Φ := fun x : ℝ ↦ defectSlope L.carrier.wilsonPlaq x N)
    (b := b_s) (ε₀ := ε₀) hε₀
    (continuous_defectSlope L.carrier.continuous_wilsonPlaq N)
    hA_cont.continuousOn
    (fun x hx _ ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq
      (by linarith [min_le_right r₁ b_s]) hN)
    (general_defectSlope_isolated_zeros G L hN b_s)
    (fun x hx1 hx2 ↦ by linarith [hlt_left x hx1 hx2])
  refine ⟨hb_pos, hle_last, hbar, habove, hgt_pert, δ, hδ, hδ_le.trans (min_le_right r₁ b_s),
    fun β h1 h2 ↦ ⟨hlt_left β (by linarith) h2, hslope_pos β h1 h2⟩⟩

/-- Headline simultaneous open-sub-interval theorem right below `strictLastColdOf G L N`
    (salvaged from `TriedSolution6`). -/
theorem simpleLie_open_subinterval_near_strictLastColdOf
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] {n : ℕ} (hN0 : N = 2 * n) (hN64 : 64 ≤ N)
    {a : ℝ} (ha : 0 < a)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : 2 * a ≤ t₀) (hroom : R + 2 * t₀ < (n : ℝ) * a)
    {ε : ℝ} (hε : 0 < ε) :
    1 / (48 * (L.repDim : ℝ)) < strictLastColdOf G L N ∧
    ∃ u v : ℝ,
      max 0 (strictLastColdOf G L N - ε) < u ∧
      u < v ∧
      v < strictLastColdOf G L N ∧
      ∀ β : ℝ, u < β → β < v →
        swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80 ∧
        swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 ∧
        0 < latVar L.carrier.wilsonPlaq β (cube4 N) a
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos ∧
        0 < defectSlope L.carrier.wilsonPlaq β N := by
  have hN_pos : 0 < N := by omega
  have hn8 : 8 ≤ n := by omega
  obtain ⟨_, _, _, _, hgt_pert, δ, hδ, hδ_le, hleft⟩ := strictLastColdOf_properties G L hN_pos
  refine ⟨hgt_pert hN64, ?_⟩
  set w : ℝ := min ε δ
  have hw_pos : 0 < w := lt_min hε hδ
  set a₀ : ℝ := strictLastColdOf G L N - w
  set b₀ : ℝ := strictLastColdOf G L N
  have ha₀_ge : max 0 (b₀ - ε) ≤ a₀ :=
    max_le (by linarith [min_le_right ε δ]) (by linarith [min_le_left ε δ])
  obtain ⟨β_sched, hwin, hvar_pos⟩ := carrier_cube_schedule_near L.carrier
    (fun _ : ℕ ↦ N) (fun _ : ℕ ↦ n) (fun _ ↦ hN0) (fun _ ↦ hn8)
    (fun _ : ℕ ↦ a) (fun _ ↦ ha) x hR ht₀ hbdd hpos hre htight
    (fun _ ↦ h2) (fun _ ↦ hroom) (fun _ ↦ a₀) (fun _ ↦ w) (fun _ ↦ hw_pos)
  obtain ⟨u, v, hu_lo, huv, hv_hi, hV_open⟩ := exists_open_subinterval_pos_of_analytic
    (analyticAt_latVar_plaqCubeCellField L.carrier.continuous_wilsonPlaq (cube4 N) a
      x hR ht₀ hbdd hpos)
    (show a₀ < b₀ by dsimp [a₀]; linarith)
    ⟨β_sched 0, (hwin 0).1, by dsimp [a₀] at hwin; linarith [(hwin 0).2], hvar_pos 0⟩
  refine ⟨u, v, lt_of_le_of_lt ha₀_ge hu_lo, huv, hv_hi, fun β hβu hβv ↦ ?_⟩
  have hcs := hleft β (by dsimp [a₀] at hu_lo; linarith [min_le_right ε δ]) (lt_trans hβv hv_hi)
  exact ⟨hcs.1, hcs.1.le, hV_open β hβu hβv, hcs.2⟩

/-- Simultaneous open sub-interval inside every rising cold window (salvaged from `TriedSolution6`). -/
theorem simpleLie_open_subinterval_in_cold_window
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] {n : ℕ} (hN0 : N = 2 * n) (hn : 8 ≤ n)
    {a : ℝ} (ha : 0 < a)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : 2 * a ≤ t₀) (hroom : R + 2 * t₀ < (n : ℝ) * a)
    {a_win b_win : ℝ} (ha0 : 0 ≤ a_win) (hab : a_win < b_win)
    (hcold_win : ∀ β : ℝ, a_win < β → β < b_win →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80)
    (hrise : swapDefect4D G L.carrier.wilsonPlaq a_win N <
      swapDefect4D G L.carrier.wilsonPlaq b_win N) :
    ∃ u v : ℝ, a_win < u ∧ u < v ∧ v < b_win ∧
      ∀ β : ℝ, u < β → β < v →
        swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80 ∧
        swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 ∧
        0 < latVar L.carrier.wilsonPlaq β (cube4 N) a
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos ∧
        0 < defectSlope L.carrier.wilsonPlaq β N := by
  have hN_pos : 0 < N := by omega
  have hA_cont := Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
  have hS_cont := continuous_defectSlope L.carrier.continuous_wilsonPlaq N
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq t N)
    (fun t : ℝ ↦ defectSlope L.carrier.wilsonPlaq t N)
    hab hA_cont.continuousOn
    (fun t ht ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq (lt_of_le_of_lt ha0 ht.1) hN_pos)
  have hS_ξ : 0 < defectSlope L.carrier.wilsonPlaq ξ N := by
    rw [hslope]; exact div_pos (sub_pos.mpr hrise) (sub_pos.mpr hab)
  obtain ⟨r, hr, hball_S⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hS_cont) ξ hS_ξ
  set η : ℝ := min (r / 2) (min ((ξ - a_win) / 2) ((b_win - ξ) / 2))
  have hη : 0 < η := lt_min (half_pos hr)
    (lt_min (half_pos (sub_pos.mpr hξ.1)) (half_pos (sub_pos.mpr hξ.2)))
  have hη_r : η ≤ r / 2 := min_le_left _ _
  have hη_lo : η ≤ (ξ - a_win) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_hi : η ≤ (b_win - ξ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set a₁ : ℝ := ξ - η
  set b₁ : ℝ := ξ + η
  have hS_pos_sub : ∀ β : ℝ, a₁ ≤ β → β ≤ b₁ → 0 < defectSlope L.carrier.wilsonPlaq β N := fun β h1 h2 ↦
    hball_S (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [a₁] at h1; linarith, by dsimp [b₁] at h2; linarith⟩)
  have hstrict_mono : StrictMonoOn (fun t : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq t N)
      (Set.Icc a₁ b₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a₁ b₁) hA_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := by
      dsimp [a₁] at ht; linarith [ht.1, hξ.1]
    rw [(hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq ht_pos hN_pos).deriv]
    exact hS_pos_sub t ht.1.le ht.2.le
  have hA_lt_sub : ∀ β : ℝ, a₁ < β → β < b₁ → swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80 := by
    intro β h1 h2
    exact lt_of_lt_of_le (hstrict_mono ⟨h1.le, h2.le⟩ ⟨by dsimp [a₁, b₁]; linarith, le_rfl⟩ h2)
      (hcold_win b₁ (by dsimp [b₁]; linarith [hξ.1]) (by dsimp [b₁]; linarith))
  obtain ⟨β_sched, hwin, hvar_pos⟩ := carrier_cube_schedule_near L.carrier
    (fun _ : ℕ ↦ N) (fun _ : ℕ ↦ n) (fun _ ↦ hN0) (fun _ ↦ hn)
    (fun _ : ℕ ↦ a) (fun _ ↦ ha) x hR ht₀ hbdd hpos hre htight
    (fun _ ↦ h2) (fun _ ↦ hroom) (fun _ ↦ a₁) (fun _ ↦ b₁ - a₁)
    (fun _ ↦ by dsimp [a₁, b₁]; linarith)
  obtain ⟨u, v, hu_lo, huv, hv_hi, hV_open⟩ := exists_open_subinterval_pos_of_analytic
    (analyticAt_latVar_plaqCubeCellField L.carrier.continuous_wilsonPlaq (cube4 N) a
      x hR ht₀ hbdd hpos)
    (show a₁ < b₁ by dsimp [a₁, b₁]; linarith)
    ⟨β_sched 0, (hwin 0).1, by linarith [(hwin 0).2], hvar_pos 0⟩
  refine ⟨u, v, by dsimp [a₁] at hu_lo; linarith, huv, by dsimp [b₁] at hv_hi; linarith,
    fun β hβu hβv ↦ ?_⟩
  have hβ1 : a₁ < β := lt_trans hu_lo hβu
  have hβ2 : β < b₁ := lt_trans hβv hv_hi
  have hAlt := hA_lt_sub β hβ1 hβ2
  exact ⟨hAlt, hAlt.le, hV_open β hβu hβv, hS_pos_sub β hβ1.le hβ2.le⟩

/-- Unconditional doubled-side bridge right across `lastColdOf G L N` (salvaged from `TriedSolution6`). -/
theorem simpleLie_open_subinterval_across_lastColdOf_doubled
    (L : IsCompactConnectedSimpleLieGroup G)
    {N : ℕ} (hN : 8 ≤ N)
    {a : ℝ} (ha : 0 < a)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + δ)
    (h2 : 2 * a ≤ t₀) (hroom : R + 2 * t₀ < (N : ℝ) * a)
    {ε : ℝ} (hε : 0 < ε) :
    letI : NeZero (2 * N) := ⟨by omega⟩
    ∃ u v : ℝ,
      lastColdOf G L N < u ∧ u < v ∧ v < lastColdOf G L N + ε ∧
      ∀ β : ℝ, u < β → β < v →
        swapDefect4D G L.carrier.wilsonPlaq β (2 * N) < 1 / 80 ∧
        0 < latVar L.carrier.wilsonPlaq β (cube4 (2 * N)) a
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos ∧
        0 < defectSlope L.carrier.wilsonPlaq β N := by
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hN_pos : 0 < N := by omega
  set b_star : ℝ := lastColdOf G L N
  have hbar : swapDefect4D G L.carrier.wilsonPlaq b_star N = 1 / 80 := lastColdOf_bar G L hN_pos
  have hdoub := L.carrier.interfaceICrit_swapDefect4D.hdoub b_star N hbar.le
  rw [hbar] at hdoub
  have hstrict_2N : swapDefect4D G L.carrier.wilsonPlaq b_star (2 * N) < 1 / 80 := by linarith
  have hA2_cont := Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq (2 * N)
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp (isOpen_lt hA2_cont continuous_const) b_star hstrict_2N
  have hA_cont := Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
  obtain ⟨εS, hεS, _, hS_above⟩ := deriv_pos_right_of_isolated
    (Ψ := fun t : ℝ ↦ swapDefect4D G L.carrier.wilsonPlaq t N)
    (Φ := fun t : ℝ ↦ defectSlope L.carrier.wilsonPlaq t N)
    (b := b_star) (ε₀ := 1) one_pos
    (continuous_defectSlope L.carrier.continuous_wilsonPlaq N)
    hA_cont.continuousOn
    (fun t ht _ ↦ hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq
      (lt_trans (lastColdOf_pos G L hN_pos) ht) hN_pos)
    (general_defectSlope_isolated_zeros G L hN_pos b_star)
    (fun t ht _ ↦ by linarith [hot_above_lastColdOf G L hN_pos ht, lastColdOf_bar G L hN_pos])
  set w : ℝ := min ε (min (rA / 2) εS)
  have hw : 0 < w := lt_min hε (lt_min (half_pos hrA) hεS)
  have hw_ε : w ≤ ε := min_le_left _ _
  obtain ⟨β_sched, hwin, hvar_pos⟩ := carrier_cube_schedule_near L.carrier
    (fun _ : ℕ ↦ 2 * N) (fun _ : ℕ ↦ N) (fun _ ↦ rfl) (fun _ ↦ hN)
    (fun _ : ℕ ↦ a) (fun _ ↦ ha) x hR ht₀ hbdd hpos hre htight
    (fun _ ↦ h2) (fun _ ↦ hroom) (fun _ ↦ b_star) (fun _ ↦ w) (fun _ ↦ hw)
  obtain ⟨u, v, hu_lo, huv, hv_hi, hV_open⟩ := exists_open_subinterval_pos_of_analytic
    (analyticAt_latVar_plaqCubeCellField L.carrier.continuous_wilsonPlaq (cube4 (2 * N)) a
      x hR ht₀ hbdd hpos)
    (show b_star < b_star + w by linarith)
    ⟨β_sched 0, (hwin 0).1, (hwin 0).2, hvar_pos 0⟩
  refine ⟨u, v, hu_lo, huv, by linarith, fun β hβu hβv ↦ ?_⟩
  have hβ_lo : b_star < β := lt_trans hu_lo hβu
  have hβ_hi : β < b_star + w := lt_trans hβv hv_hi
  have hw_rA : w ≤ rA / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw_εS : w ≤ εS := (min_le_right _ _).trans (min_le_right _ _)
  have hA2_lt : swapDefect4D G L.carrier.wilsonPlaq β (2 * N) < 1 / 80 :=
    hballA (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  exact ⟨hA2_lt, hV_open β hβu hβv, hS_above β hβ_lo (by linarith)⟩

end TriedSolution6ColdWindows

/-- Sieve Control 0 (`grazing_polynomial_sSup_le_vs_lt`, salvaged from `TriedSolution6`):
    `sSup {β | P β < 1/80} = 1` vs `sSup {β | P β ≤ 1/80} = 2`. -/
theorem grazing_polynomial_sSup_le_vs_lt :
    let P : ℝ → ℝ := fun β ↦ 1 / 80 + (β - 1) * (β - 2) ^ 2
    let V : ℝ → ℝ := fun β ↦ (β - 2) ^ 2
    sSup {β : ℝ | P β < 1 / 80} = 1 ∧
    sSup {β : ℝ | P β ≤ 1 / 80} = 2 ∧
    ¬ ∃ β ∈ Set.Ioc (3 / 2 : ℝ) 2, P β ≤ 1 / 80 ∧ 0 < V β := by
  intro P V
  have hlt_eq : {β : ℝ | P β < 1 / 80} = Set.Iio (1 : ℝ) := by
    ext β; change P β < 1 / 80 ↔ β < 1; dsimp only [P]
    constructor
    · intro h; by_contra hge
      linarith [mul_nonneg (by linarith : 0 ≤ β - 1) (sq_nonneg (β - 2))]
    · intro h
      have hneg : (β - 1) * (β - 2) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
      linarith
  have hle_sub : ∀ β ∈ {β : ℝ | P β ≤ 1 / 80}, β ≤ 2 := by
    intro β hβ; change P β ≤ 1 / 80 at hβ; dsimp only [P] at hβ; by_contra hgt
    linarith [mul_pos (by linarith : 0 < β - 1) (sq_pos_of_pos (by linarith : 0 < β - 2))]
  have h2_mem : (2 : ℝ) ∈ {β : ℝ | P β ≤ 1 / 80} := by simp [P]
  refine ⟨by rw [hlt_eq]; exact csSup_Iio,
    le_antisymm (csSup_le ⟨2, h2_mem⟩ hle_sub) (le_csSup ⟨2, hle_sub⟩ h2_mem), ?_⟩
  rintro ⟨β, ⟨hgt, hle2⟩, hP, hV⟩
  simp only [P, V] at hP hV
  rcases hle2.eq_or_lt with rfl | hlt2
  · norm_num at hV
  · linarith [mul_pos (by linarith : 0 < β - 1) (sq_pos_of_ne_zero (by linarith : β - 2 ≠ 0))]

/-- Sieve Control 4(a) (`const_field_latVar_zero`, salvaged from `TriedSolution6`):
    constant site fields have `latVar ≡ 0` and infinite zero sets on every `[u, v]` (`u < v`). -/
theorem const_field_latVar_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a c : ℝ)
    {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    let φ_c : Site4D N → (Link4D N → G) → ℝ := fun _ _ ↦ c
    (∀ β : ℝ, latVar s β N a φ_c R hR t₀ ht₀ f hf_bdd hf_pos = 0) ∧
    (∀ {u v : ℝ}, u < v →
      ¬ {β : ℝ | β ∈ Set.Icc u v ∧
        latVar s β N a φ_c R hR t₀ ht₀ f hf_bdd hf_pos = 0}.Finite) := by
  intro φ_c
  have hzero : ∀ β : ℝ, latVar s β N a φ_c R hR t₀ ht₀ f hf_bdd hf_pos = 0 := by
    intro β
    have hmean : fieldMean s β N φ_c = c := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N c
    have hvar0 : fieldVar s β N φ_c = 0 := by
      unfold fieldVar; rw [hmean]
      have hsub : (fun U : Link4D N → G ↦ (φ_c 0 U - c) ^ 2) = fun _ ↦ (0 : ℝ) := by
        funext _; change (c - c) ^ 2 = 0; ring
      rw [hsub]; exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0
    have hle := abs_latVar_le hs β a (φ := φ_c) (fun _ ↦ continuous_const) (fun _ _ _ ↦ rfl)
      R hR t₀ ht₀ f hf_bdd hf_pos
    rw [hvar0, zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  refine ⟨hzero, fun {u v} huv hfin ↦ ?_⟩
  have heq : {β : ℝ | β ∈ Set.Icc u v ∧
      latVar s β N a φ_c R hR t₀ ht₀ f hf_bdd hf_pos = 0} = Set.Icc u v := by
    ext β; simp [hzero β]
  rw [heq] at hfin
  let seq : ℕ → Set.Icc u v := fun k ↦
    ⟨u + (v - u) / ((k : ℝ) + 2), by
      have hpos_den : 0 < (k : ℝ) + 2 := by positivity
      have hdiv_nn : 0 ≤ (v - u) / ((k : ℝ) + 2) := div_nonneg (by linarith) hpos_den.le
      have hdiv_le : (v - u) / ((k : ℝ) + 2) ≤ v - u := by
        rw [div_le_iff₀ hpos_den]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
      exact ⟨by linarith, by linarith⟩⟩
  have hinj : Function.Injective seq := by
    intro i j hij
    have hdiv : (v - u) / ((i : ℝ) + 2) = (v - u) / ((j : ℝ) + 2) :=
      add_left_cancel (congrArg Subtype.val hij)
    rw [div_eq_div_iff (by positivity : ((i : ℝ) + 2) ≠ 0) (by positivity : ((j : ℝ) + 2) ≠ 0)] at hdiv
    have hcancel : (j : ℝ) + 2 = (i : ℝ) + 2 := mul_left_cancel₀ (sub_pos.mpr huv).ne' hdiv
    have hijR : (i : ℝ) = (j : ℝ) := by linarith
    exact Nat.cast_injective hijR
  have : Finite (Set.Icc u v) := hfin
  exact Infinite.false (Infinite.of_injective seq hinj)

/-- Sieve Control 4(b) (`abelian_circle_analytic_finite_zeros_cube_latVar`, salvaged from `TriedSolution6`):
    analyticity, open-interval positivity, and compact-interval zero finiteness also hold for abelian `Circle`. -/
theorem abelian_circle_analytic_finite_zeros_cube_latVar :
    (∀ z w : Circle, z * w = w * z) ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup Circle) ∧
    ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      (∀ μ : Fin 4, 3 ≤ N μ) → (∀ μ : Fin 4, 2 ∣ N μ) →
      ∀ {n : ℕ}, N 0 = 2 * n → 8 ≤ n →
      ∀ {a : ℝ}, 0 < a →
      ∀ (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
        (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
        (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0),
        (∀ v : Spacetime4, 0 ≤ (x.1 v).re) →
        ∀ {k : ℕ}, 1 ≤ k → ((k : ℝ) + 1) * a ≤ t₀ →
        ∀ (vstar : Spacetime4), 0 < (x.1 vstar).re → ⌊vstar 0 / a⌋ = (k : ℤ) + 1 →
        R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a →
        (∀ β : ℝ, AnalyticAt ℝ (fun b : ℝ ↦
          latVar circleRe b N a (plaqCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos) β) ∧
        (∀ β : ℝ, AnalyticAt ℝ (fun b : ℝ ↦
          latVar circleRe b N a (plaqCubeCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos) β) ∧
        (∀ {c d : ℝ}, c < d → ∃ β : ℝ, c < β ∧ β < d ∧
          0 < latVar circleRe β N a (plaqCubeCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos) ∧
        (∀ u v : ℝ,
          {β : ℝ | β ∈ Set.Icc u v ∧
            latVar circleRe β N a (plaqCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos = 0}.Finite ∧
          {β : ℝ | β ∈ Set.Icc u v ∧
            latVar circleRe β N a (plaqCubeCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos = 0}.Finite) := by
  refine ⟨mul_comm, ⟨fun L ↦ L.carrier.not_mul_comm mul_comm⟩, ?_⟩
  intro N _ hN hev n hN0 hn a ha x R t₀ hR ht₀ hbdd hpos hre k hk hlayer vstar hvpos hvlayer hroom
  have han_cell := analyticAt_latVar_plaqCellField isCentralSym_circleRe.cont N a x hR ht₀ hbdd hpos
  have han_cube := analyticAt_latVar_plaqCubeCellField isCentralSym_circleRe.cont N a x hR ht₀ hbdd hpos
  have hcube_int : ∀ {c d : ℝ}, c < d → ∃ β : ℝ, c < β ∧ β < d ∧
      0 < latVar circleRe β N a (plaqCubeCellField circleRe) R hR t₀ ht₀ x.1 hbdd hpos :=
    fun hcd ↦ cube_interval_one_rung hN hev hN0 hn isCentralSym_circleRe integral_circleRe
      circleRe_one ha x hR ht₀ hbdd hpos hre hk hlayer vstar hvpos hvlayer hroom hcd
  obtain ⟨β_cell, _, _, hβ_cell⟩ := circle_interval_one_rung hN hev hN0 hn ha x hR ht₀ hbdd hpos
    hre hk hlayer vstar hvpos hvlayer hroom zero_lt_one
  obtain ⟨β_cube, _, _, hβ_cube⟩ := hcube_int zero_lt_one
  exact ⟨han_cell, han_cube, hcube_int, fun u v ↦
    ⟨finite_zeros_Icc_of_analytic han_cell hβ_cell.ne' u v,
     finite_zeros_Icc_of_analytic han_cube hβ_cube.ne' u v⟩⟩


/-! ## Section 5. `BP-W3`: 2-Step Bargmann–Hall–Wightman / Jost Analyticity for `n`-Point Spacelike Locality
    (pasted-blueprint label `BP-W3`, welding directly to `GroundedYangMills4DCore.hWightman_locality`) -/

/-- Complex Minkowski metric `η = diag(1, -1, -1, -1)` over `ℂ`. -/
def minkowskiEta4C : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Complex Minkowski quadratic form `w₀² - w₁² - w₂² - w₃²`. -/
def minkowskiSq4C (w : Fin 4 → ℂ) : ℂ :=
  (w 0) ^ 2 - (w 1) ^ 2 - (w 2) ^ 2 - (w 3) ^ 2

/-- Complex bilinear Minkowski pairing `u₀ v₀ - u₁ v₁ - u₂ v₂ - u₃ v₃`. -/
def minkowskiInner4C (u v : Fin 4 → ℂ) : ℂ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

lemma minkowskiEta4C_mul_self : minkowskiEta4C * minkowskiEta4C = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiEta4C, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The Complex Proper Lorentz Group `L_+(ℂ) = SO(1, 3; ℂ)` (`ComplexLorentz4`):**
    `4 × 4` complex matrices preserving `η = diag(1, -1, -1, -1)` with `det = +1`. -/
@[ext]
structure ComplexLorentz4 where
  mat : Matrix (Fin 4) (Fin 4) ℂ
  hmetric : mat.transpose * minkowskiEta4C * mat = minkowskiEta4C
  hdet : mat.det = 1

lemma ComplexLorentz4.inv_mul_eq_one (Λ : ComplexLorentz4) :
    (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C) * Λ.mat = 1 := by
  calc (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C) * Λ.mat
      = minkowskiEta4C * (Λ.mat.transpose * minkowskiEta4C * Λ.mat) := by simp [Matrix.mul_assoc]
    _ = minkowskiEta4C * minkowskiEta4C := by rw [Λ.hmetric]
    _ = 1 := minkowskiEta4C_mul_self

lemma ComplexLorentz4.mul_inv_eq_one (Λ : ComplexLorentz4) :
    Λ.mat * (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C) = 1 :=
  mul_eq_one_comm.mp Λ.inv_mul_eq_one

instance instGroupComplexLorentz4 : Group ComplexLorentz4 where
  one := ⟨1, by simp, Matrix.det_one⟩
  mul Λ₁ Λ₂ :=
    ⟨Λ₁.mat * Λ₂.mat, by
      calc (Λ₁.mat * Λ₂.mat).transpose * minkowskiEta4C * (Λ₁.mat * Λ₂.mat)
          = Λ₂.mat.transpose * (Λ₁.mat.transpose * minkowskiEta4C * Λ₁.mat) * Λ₂.mat := by
              rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Λ₂.mat.transpose * minkowskiEta4C * Λ₂.mat := by rw [Λ₁.hmetric]
        _ = minkowskiEta4C := Λ₂.hmetric,
     by rw [Matrix.det_mul, Λ₁.hdet, Λ₂.hdet, one_mul]⟩
  inv Λ :=
    ⟨minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C, by
      have htr_eta : minkowskiEta4C.transpose = minkowskiEta4C := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiEta4C]
      calc (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C).transpose * minkowskiEta4C *
              (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C)
          = minkowskiEta4C * (Λ.mat * (minkowskiEta4C * minkowskiEta4C) * minkowskiEta4C *
              Λ.mat.transpose) * minkowskiEta4C := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, htr_eta]
              simp [Matrix.mul_assoc]
        _ = minkowskiEta4C * (Λ.mat * (minkowskiEta4C * Λ.mat.transpose * minkowskiEta4C)) := by
              rw [minkowskiEta4C_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = minkowskiEta4C := by rw [Λ.mul_inv_eq_one, Matrix.mul_one],
     by
      have hdet_eta : minkowskiEta4C.det = -1 := by
        rw [minkowskiEta4C, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_eta, Λ.hdet]; ring⟩
  mul_assoc a b c := ComplexLorentz4.ext (Matrix.mul_assoc a.mat b.mat c.mat)
  one_mul a := ComplexLorentz4.ext (Matrix.one_mul a.mat)
  mul_one a := ComplexLorentz4.ext (Matrix.mul_one a.mat)
  inv_mul_cancel a := ComplexLorentz4.ext a.inv_mul_eq_one

@[simp]
private lemma ComplexLorentz4.one_mat : (1 : ComplexLorentz4).mat = 1 := rfl

@[simp]
private lemma ComplexLorentz4.mul_mat (Λ₁ Λ₂ : ComplexLorentz4) :
    (Λ₁ * Λ₂).mat = Λ₁.mat * Λ₂.mat := rfl

/-- Matrix-induced topology on `ComplexLorentz4 = L_+(ℂ)`. -/
instance instTopologicalSpaceComplexLorentz4 : TopologicalSpace ComplexLorentz4 :=
  TopologicalSpace.induced (fun Λ : ComplexLorentz4 ↦ Λ.mat) inferInstance

/-- Canonical embedding `SO⁺(1, 3) →* L_+(ℂ)` of real proper orthochronous Lorentz matrices. -/
def ofRealLorentz : ProperOrthochronousLorentz4 →* ComplexLorentz4 where
  toFun Λ :=
    ⟨Λ.mat.map Complex.ofReal, by
      ext i j
      have h := congrFun (congrFun Λ.hmetric i) j
      have hC := congrArg Complex.ofReal h
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.mul_apply, minkowskiEta4C, minkowskiEta4, Fin.sum_univ_four] using hC,
     by
      have h := RingHom.map_det Complex.ofRealHom Λ.mat
      change (Complex.ofRealHom.mapMatrix Λ.mat).det = 1
      rw [← h, Λ.hdet, map_one]⟩
  map_one' := by
    apply ComplexLorentz4.ext
    ext i j
    change ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j : ℂ) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' Λ₁ Λ₂ := by
    apply ComplexLorentz4.ext
    ext i j
    change (((Λ₁.mat * Λ₂.mat) i j : ℝ) : ℂ) =
      (Λ₁.mat.map Complex.ofReal * Λ₂.mat.map Complex.ofReal) i j
    simp [Matrix.mul_apply]

/-- Complexified `(0, 1)`-plane boost `complexBoost01 z ∈ L_+(ℂ)` for arbitrary `z : ℂ`. -/
def complexBoost01 (z : ℂ) : ComplexLorentz4 where
  mat := !![Complex.cosh z, Complex.sinh z, 0, 0;
            Complex.sinh z, Complex.cosh z, 0, 0;
            0, 0, 1, 0;
            0, 0, 0, 1]
  hmetric := by
    have hcs : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiEta4C, Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination -hcs
  hdet := by
    have hcs : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
    linear_combination hcs

/-- Real `(2, 3)`-plane rotation inside `L_+(ℂ)`. -/
def complexRot23 (θ : ℝ) : ComplexLorentz4 where
  mat := !![1, 0, 0, 0;
            0, 1, 0, 0;
            0, 0, ((Real.cos θ : ℝ) : ℂ), -((Real.sin θ : ℝ) : ℂ);
            0, 0, ((Real.sin θ : ℝ) : ℂ), ((Real.cos θ : ℝ) : ℂ)]
  hmetric := by
    have hcs : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiEta4C, Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination -hcs
    · ring
    · ring
    · linear_combination -hcs
  hdet := by
    have hcs : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
    linear_combination hcs

/-- **Total Spacetime Inversion `-I_4 ∈ L_+(ℂ)` (`complexLorentzNegOne`):**
    Although `-I_4 ∉ SO⁺(1, 3)` (it reverses time!), inside the complex Lorentz group `L_+(ℂ)`
    it has `det(-I_4) = +1` and is **continuously path-connected to `1`**! -/
def complexLorentzNegOne : ComplexLorentz4 where
  mat := -1
  hmetric := by simp
  hdet := by
    rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
    norm_num

/-- **Path-Connectedness of `-I_4` to `1` Inside `L_+(ℂ)` (`complexLorentzNegOne_path_connected`):**
    Exhibits the explicit continuous path `γ(t) = complexBoost01 (I * π * t) * complexRot23 (π * t)`
    in `L_+(ℂ)` with `γ(0) = 1` and `γ(1) = complexLorentzNegOne = -I_4`! -/
theorem complexLorentzNegOne_path_connected :
    ∃ γ : ℝ → ComplexLorentz4,
      Continuous γ ∧ γ 0 = 1 ∧ γ 1 = complexLorentzNegOne := by
  let γ : ℝ → ComplexLorentz4 := fun t ↦
    complexBoost01 (Complex.I * ((Real.pi * t : ℝ) : ℂ)) * complexRot23 (Real.pi * t)
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [continuous_induced_rng]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun t : ℝ ↦
      ∑ k : Fin 4, (complexBoost01 (Complex.I * ((Real.pi * t : ℝ) : ℂ))).mat i k *
        (complexRot23 (Real.pi * t)).mat k j)
    refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ ?_
    · fin_cases i <;> fin_cases k <;>
        dsimp [complexBoost01] <;> fun_prop
    · fin_cases k <;> fin_cases j <;>
        dsimp [complexRot23] <;> fun_prop
  · apply ComplexLorentz4.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, complexBoost01, complexRot23, Matrix.mul_apply, Fin.sum_univ_four]
  · apply ComplexLorentz4.ext
    have hcosh : Complex.cosh (Complex.I * (Real.pi : ℂ)) = -1 := by
      have e : Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := mul_comm _ _
      rw [e, Complex.cosh_mul_I, Complex.cos_pi]
    have hsinh : Complex.sinh (Complex.I * (Real.pi : ℂ)) = 0 := by
      have e : Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := mul_comm _ _
      rw [e, Complex.sinh_mul_I, Complex.sin_pi, zero_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, complexBoost01, complexRot23, complexLorentzNegOne,
        Matrix.mul_apply, Fin.sum_univ_four, hcosh, hsinh]

lemma minkowskiSq4C_mulVec (Λ : ComplexLorentz4) (w : Fin 4 → ℂ) :
    minkowskiSq4C (Λ.mat.mulVec w) = minkowskiSq4C w := by
  have h1 : ∀ u : Fin 4 → ℂ, minkowskiSq4C u = dotProduct u (minkowskiEta4C.mulVec u) := fun u ↦ by
    simp [minkowskiSq4C, minkowskiEta4C, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  rw [h1, h1]
  have hquad : dotProduct (Λ.mat.mulVec w) (minkowskiEta4C.mulVec (Λ.mat.mulVec w)) =
      dotProduct w ((Λ.mat.transpose * minkowskiEta4C * Λ.mat).mulVec w) := by
    rw [Matrix.mulVec_mulVec w minkowskiEta4C Λ.mat,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [hquad, Λ.hmetric]

/-- Action of `L_+(ℂ)` on `m`-tuples of complex 4-vectors `(Fin m → Fin 4 → ℂ)`. -/
def complexLorentzAct (m : ℕ) (Λ : ComplexLorentz4) (ζ : Fin m → Fin 4 → ℂ) :
    Fin m → Fin 4 → ℂ :=
  fun j ↦ Λ.mat.mulVec (ζ j)

lemma complexLorentzAct_one (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) :
    complexLorentzAct m 1 ζ = ζ := by
  funext j; exact Matrix.one_mulVec (ζ j)

lemma complexLorentzAct_mul (m : ℕ) (Λ₁ Λ₂ : ComplexLorentz4) (ζ : Fin m → Fin 4 → ℂ) :
    complexLorentzAct m (Λ₁ * Λ₂) ζ = complexLorentzAct m Λ₁ (complexLorentzAct m Λ₂ ζ) := by
  funext j; exact (Matrix.mulVec_mulVec (ζ j) Λ₁.mat Λ₂.mat).symm

/-- **The Bargmann–Hall–Wightman Extended Tube `𝒯_m' = ⋃_{Λ ∈ L_+(ℂ)} Λ · 𝒯_m` (`ExtendedTubeSet m`).** -/
def ExtendedTubeSet (m : ℕ) : Set (Fin m → Fin 4 → ℂ) :=
  {ζ : Fin m → Fin 4 → ℂ | ∃ (Λ : ComplexLorentz4) (w : Fin m → Fin 4 → ℂ),
    w ∈ ForwardTubeSet m ∧ ζ = complexLorentzAct m Λ w}

/-- Real embedding `SpacetimeN m → (Fin m → Fin 4 → ℂ)`. -/
def ofRealTuple (m : ℕ) (ξ : Fin m → Spacetime4) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((ξ j μ : ℝ) : ℂ)

/-- **Jost's Real-Point Condition (`IsRealJostTuple m ξ`):**
    Every non-trivial non-negative linear combination `∑ j, c j • ξ j` (`c j ≥ 0`, not all `0`) is
    strictly spacelike (`minkowskiSq4 (∑ j, c j • ξ j) < 0`). -/
def IsRealJostTuple (m : ℕ) (ξ : Fin m → Spacetime4) : Prop :=
  ∀ c : Fin m → ℝ, (∀ j : Fin m, 0 ≤ c j) → (∃ j : Fin m, 0 < c j) →
    minkowskiSq4 (∑ j : Fin m, c j • ξ j) < 0

/-- Helper: `ClosedForwardCone4D` is convex and closed in `Spacetime4`. -/
lemma isClosed_closedForwardCone4D : IsClosed ClosedForwardCone4D :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const continuous_minkowskiSq4)

lemma convex_closedForwardCone4D : Convex ℝ ClosedForwardCone4D := by
  intro x hx y hy a b ha hb _
  have hsmul : ∀ (c : ℝ) (v : Spacetime4), 0 ≤ c → v ∈ ClosedForwardCone4D →
      c • v ∈ ClosedForwardCone4D := fun c v hc hv ↦ by
    refine ⟨mul_nonneg hc hv.1, ?_⟩
    have hsq : minkowskiSq4 (c • v) = c ^ 2 * minkowskiSq4 v := by
      simp only [minkowskiSq4, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq]; exact mul_nonneg (sq_nonneg c) hv.2
  exact add_mem_closedForwardCone4D (hsmul a x ha hx) (hsmul b y hb hy)

private lemma dual_cone_minkowski_mem {f : StrongDual ℝ Spacetime4}
    (hf : ∀ y ∈ ClosedForwardCone4D, 0 ≤ f y) :
    let p : Spacetime4 := ![f (Pi.single 0 1), -f (Pi.single 1 1), -f (Pi.single 2 1), -f (Pi.single 3 1)]
    p ∈ ClosedForwardCone4D ∧ ∀ v : Spacetime4, minkowskiInner4 p v = f v := by
  intro p
  have hf_eq : ∀ v : Spacetime4, minkowskiInner4 p v = f v := by
    intro v
    have hdecomp : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
        v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext μ; fin_cases μ <;> simp
    conv_rhs => rw [hdecomp]
    simp only [map_add, map_smul, smul_eq_mul, minkowskiInner4, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hp0 : 0 ≤ p 0 := by
    have he0 : Pi.single (0 : Fin 4) (1 : ℝ) ∈ ClosedForwardCone4D := by
      refine ⟨by simp, ?_⟩
      simp [minkowskiSq4]
    simpa [p] using hf _ he0
  have hpsq : 0 ≤ minkowskiSq4 p := by
    set s : ℝ := Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2)
    have hs_sq : s ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := Real.sq_sqrt (by positivity)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2)) with hs0 | hs_pos
    · have hs0' : s = 0 := hs0.symm
      rw [hs0'] at hs_sq
      unfold minkowskiSq4
      linarith [sq_nonneg (p 0)]
    · let y : Spacetime4 := ![s, p 1, p 2, p 3]
      have hy_cone : y ∈ ClosedForwardCone4D := by
        refine ⟨hs_pos.le, ?_⟩
        unfold minkowskiSq4
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith
      have hfy : 0 ≤ f y := hf y hy_cone
      rw [← hf_eq y] at hfy
      have hval : minkowskiInner4 p y = s * (p 0 - s) := by
        unfold minkowskiInner4
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        nlinarith [hs_sq]
      rw [hval] at hfy
      have hs_le : s ≤ p 0 := by nlinarith
      unfold minkowskiSq4
      nlinarith [hs_sq, sq_nonneg (p 0 - s)]
  exact ⟨⟨hp0, hpsq⟩, hf_eq⟩

/-- **COMPLETE TWO-DIRECTIONAL JOST REAL-POINT THEOREM
    (`real_mem_extendedTube_iff_isRealJostTuple`):**
    A real `m`-tuple `ξ : Fin m → Spacetime4` lies in the Bargmann–Hall–Wightman extended tube
    `ExtendedTubeSet m = L_+(ℂ) · ForwardTubeSet m` **IF AND ONLY IF** `ξ` is a real Jost tuple
    (`IsRealJostTuple m ξ`: every non-trivial convex/conical combination of `ξ_j` is strictly
    spacelike `minkowskiSq4 (∑ c_j ξ_j) < 0`)! -/
theorem real_mem_extendedTube_iff_isRealJostTuple (m : ℕ) (ξ : Fin m → Spacetime4) :
    ofRealTuple m ξ ∈ ExtendedTubeSet m ↔ IsRealJostTuple m ξ := by
  constructor
  · -- Necessity (`⇒`): `ofRealTuple m ξ = Λ · w` with `w ∈ ForwardTubeSet m`
    rintro ⟨Λ, w, hw, hξ_eq⟩ c hc_nn ⟨j₀, hj₀_pos⟩
    let v : Spacetime4 := ∑ j : Fin m, c j • ξ j
    let u : Fin 4 → ℂ := ∑ j : Fin m, ((c j : ℝ) : ℂ) • w j
    let a : Spacetime4 := fun μ ↦ (u μ).re
    let b : Spacetime4 := imVec4 u
    have hΛu : Λ.mat.mulVec u = fun μ ↦ ((v μ : ℝ) : ℂ) := by
      ext μ
      have hlin : Λ.mat.mulVec u = ∑ j : Fin m, ((c j : ℝ) : ℂ) • Λ.mat.mulVec (w j) := by
        dsimp [u]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
      rw [hlin, Finset.sum_apply]
      have hpt : ∀ j : Fin m, (((c j : ℝ) : ℂ) • Λ.mat.mulVec (w j)) μ =
          (((c j • ξ j) μ : ℝ) : ℂ) := fun j ↦ by
        have hj := congrFun (congrFun hξ_eq j) μ
        change ((ξ j μ : ℝ) : ℂ) = Λ.mat.mulVec (w j) μ at hj
        simp [← hj]
      simp_rw [hpt]
      dsimp [v]
      rw [Finset.sum_apply, Complex.ofReal_sum]
      simp only [Pi.smul_apply, smul_eq_mul]
    have hsq_eq : ((minkowskiSq4 v : ℝ) : ℂ) = minkowskiSq4C u := by
      have h1 := minkowskiSq4C_mulVec Λ u
      rw [hΛu] at h1
      have h2 : minkowskiSq4C (fun μ ↦ ((v μ : ℝ) : ℂ)) = ((minkowskiSq4 v : ℝ) : ℂ) := by
        simp [minkowskiSq4C, minkowskiSq4]
      exact h2.symm.trans h1
    have hu_split : minkowskiSq4C u =
        ((minkowskiSq4 a - minkowskiSq4 b : ℝ) : ℂ) +
          Complex.I * ((2 * minkowskiInner4 a b : ℝ) : ℂ) := by
      have hcoord : ∀ μ : Fin 4, u μ = ((a μ : ℝ) : ℂ) + ((b μ : ℝ) : ℂ) * Complex.I := fun μ ↦
        (Complex.re_add_im (u μ)).symm
      simp only [minkowskiSq4C, minkowskiSq4, minkowskiInner4, hcoord 0, hcoord 1, hcoord 2, hcoord 3]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hu_split] at hsq_eq
    have him0 : minkowskiInner4 a b = 0 := by
      have him := congrArg Complex.im hsq_eq
      simp at him
      linarith
    have hre_eq : minkowskiSq4 v = minkowskiSq4 a - minkowskiSq4 b := by
      simpa using congrArg Complex.re hsq_eq
    -- `b = ∑ c_j * imVec4 (w j) ∈ ForwardCone4D` since `c j₀ > 0` and `imVec4 (w j) ∈ ForwardCone4D`
    have hb_eq : b = ∑ j : Fin m, c j • imVec4 (w j) := by
      ext μ
      change ((∑ j : Fin m, ((c j : ℝ) : ℂ) • w j) μ).im = (∑ j : Fin m, c j • imVec4 (w j)) μ
      simp [Finset.sum_apply, imVec4]
    have hb_cone : b ∈ ForwardCone4D := by
      have hsum_cl : ∀ s : Finset (Fin m), ∑ j ∈ s, c j • imVec4 (w j) ∈ ClosedForwardCone4D := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp [ClosedForwardCone4D, minkowskiSq4]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj]
          have hcj : c j • imVec4 (w j) ∈ ClosedForwardCone4D := by
            have hjc := hw j
            refine ⟨mul_nonneg (hc_nn j) hjc.1.le, ?_⟩
            have e : minkowskiSq4 (c j • imVec4 (w j)) = (c j) ^ 2 * minkowskiSq4 (imVec4 (w j)) := by
              simp [minkowskiSq4]; ring
            rw [e]; exact mul_nonneg (sq_nonneg _) hjc.2.le
          exact add_mem_closedForwardCone4D hcj ih
      have hsplit : b = c j₀ • imVec4 (w j₀) + ∑ j ∈ Finset.univ.erase j₀, c j • imVec4 (w j) := by
        rw [hb_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hj0_open : c j₀ • imVec4 (w j₀) ∈ ForwardCone4D := by
        have h0 := hw j₀
        refine ⟨mul_pos hj₀_pos h0.1, ?_⟩
        have e : minkowskiSq4 (c j₀ • imVec4 (w j₀)) = (c j₀) ^ 2 * minkowskiSq4 (imVec4 (w j₀)) := by
          simp [minkowskiSq4]; ring
        rw [e]; exact mul_pos (sq_pos_of_pos hj₀_pos) h0.2
      have hrest_cl : ∑ j ∈ Finset.univ.erase j₀, c j • imVec4 (w j) ∈ ClosedForwardCone4D :=
        hsum_cl _
      rw [hsplit]
      have hcl_sum := add_mem_closedForwardCone4D ⟨hj0_open.1.le, hj0_open.2.le⟩ hrest_cl
      have hpt_ge := properTime4D_add_ge ⟨hj0_open.1.le, hj0_open.2.le⟩ hrest_cl
      have hpt0 : 0 < properTime4D (c j₀ • imVec4 (w j₀)) := Real.sqrt_pos.mpr hj0_open.2
      have hpt_rest_nn : 0 ≤ properTime4D (∑ j ∈ Finset.univ.erase j₀, c j • imVec4 (w j)) :=
        Real.sqrt_nonneg _
      have hpt_sum : 0 < properTime4D (c j₀ • imVec4 (w j₀) + ∑ j ∈ Finset.univ.erase j₀, c j • imVec4 (w j)) := by
        linarith
      refine ⟨add_pos_of_pos_of_nonneg hj0_open.1 hrest_cl.1, ?_⟩
      have hsq_pos : 0 < (properTime4D (c j₀ • imVec4 (w j₀) + ∑ j ∈ Finset.univ.erase j₀, c j • imVec4 (w j))) ^ 2 :=
        sq_pos_of_pos hpt_sum
      rwa [properTime4D, Real.sq_sqrt hcl_sum.2] at hsq_pos
    -- Boost `b ∈ ForwardCone4D` to `![properTime4D b, 0, 0, 0]` to prove `minkowskiSq4 a ≤ 0`!
    obtain ⟨Λb, hΛb⟩ := forwardCone4D_eq_lorentz_timeAxis hb_cone
    let a' : Spacetime4 := Λb⁻¹.mat.mulVec a
    have ha'0 : a' 0 = 0 := by
      have hτ : 0 < properTime4D b := Real.sqrt_pos.mpr hb_cone.2
      have hin : minkowskiInner4 a' ![properTime4D b, 0, 0, 0] = 0 := by
        have h1 := minkowskiInner4_mulVec Λb a' ![properTime4D b, 0, 0, 0]
        rw [hΛb] at h1
        have h2 : Λb.mat.mulVec a' = a := by
          dsimp [a']; rw [Matrix.mulVec_mulVec, lorentz_mul_inv_mat Λb, Matrix.one_mulVec]
        rw [h2] at h1
        linarith [h1, him0]
      simp only [minkowskiInner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero] at hin
      exact (mul_eq_zero.mp hin).resolve_right hτ.ne'
    have ha_sq_le : minkowskiSq4 a ≤ 0 := by
      have h1 : minkowskiSq4 a = minkowskiSq4 a' := by
        have h2 : a = Λb.mat.mulVec a' := by
          dsimp [a']; rw [Matrix.mulVec_mulVec, lorentz_mul_inv_mat Λb, Matrix.one_mulVec]
        rw [h2, minkowskiSq4_mulVec]
      rw [h1, minkowskiSq4, ha'0]
      nlinarith [sq_nonneg (a' 1), sq_nonneg (a' 2), sq_nonneg (a' 3)]
    linarith [hb_cone.2]
  · -- Sufficiency (`⇐`): Hahn–Banach separation of `K = convexHull ℝ (Set.range ξ)` from `±V̄_+`
    intro hjost
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨1, Fin.elim0, fun j ↦ j.elim0, ?_⟩
      funext j; exact j.elim0
    · let K : Set Spacetime4 := convexHull ℝ (Set.range ξ)
      have hK_conv : Convex ℝ K := convex_convexHull ℝ _
      have hK_comp : IsCompact K := (Set.finite_range ξ).isCompact_convexHull ℝ
      have hK_space : ∀ x ∈ K, minkowskiSq4 x < 0 := by
        intro x hx
        dsimp only [K] at hx
        -- Every `x ∈ convexHull ℝ (Set.range ξ)` is a finite convex combination of `ξ j`!
        rcases mem_convexHull_iff_exists_fintype.mp hx with
          ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hx_eq⟩
        choose idx hidx using hz_mem
        let c : Fin m → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ idx i = j), w i
        have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw_nn i
        have hc_sum : ∑ j : Fin m, c j = 1 := by
          dsimp [c]
          rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := idx) (fun (i : ι) _ ↦ Finset.mem_univ (idx i))]
          exact hw_sum
        have hc_ex : ∃ j : Fin m, 0 < c j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin m, c j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
          linarith
        have hx_sum : x = ∑ j : Fin m, c j • ξ j := by
          rw [← hx_eq]
          have h1 : ∑ i : ι, w i • z i = ∑ i : ι, w i • ξ (idx i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hidx i]
          rw [h1]
          symm
          calc ∑ j : Fin m, (∑ i ∈ Finset.univ.filter (fun i : ι ↦ idx i = j), w i) • ξ j
              = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ idx i = j), w i • ξ j := by
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
            _ = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ idx i = j), w i • ξ (idx i) := by
                  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
                  rw [(Finset.mem_filter.mp hi).2]
            _ = ∑ i : ι, w i • ξ (idx i) :=
                  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hx_sum]
        exact hjost c hc_nn hc_ex
      -- Disjointness from `ClosedForwardCone4D` and `-ClosedForwardCone4D`
      have hdisj1 : Disjoint K ClosedForwardCone4D := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hK_space x hx1, hx2.2]
      let negCone : Set Spacetime4 := -ClosedForwardCone4D
      have hneg_closed : IsClosed negCone := isClosed_closedForwardCone4D.neg
      have hneg_conv : Convex ℝ negCone := convex_closedForwardCone4D.neg
      have hdisj2 : Disjoint K negCone := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rw [Set.mem_neg] at hx2
        have hsq : minkowskiSq4 (-x) = minkowskiSq4 x := by simp [minkowskiSq4]
        linarith [hK_space x hx1, hx2.2]
      -- First Hahn–Banach separation: `p₁ ∈ ClosedForwardCone4D` with `minkowskiInner4 p₁ (ξ j) < 0`
      obtain ⟨f₁, u₁, v₁, hf₁_lt, huv₁, hf₁_gt⟩ :=
        geometric_hahn_banach_compact_closed hK_conv hK_comp
          convex_closedForwardCone4D isClosed_closedForwardCone4D hdisj1
      have hf₁_cone_nn : ∀ y ∈ ClosedForwardCone4D, 0 ≤ f₁ y := by
        intro y hy
        by_contra hneg
        push Not at hneg
        let t : ℝ := max 1 ((|v₁| + 1) / (-f₁ y))
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hty : t • y ∈ ClosedForwardCone4D := by
          refine ⟨mul_nonneg ht_pos.le hy.1, ?_⟩
          have e : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by simp [minkowskiSq4]; ring
          rw [e]; exact mul_nonneg (sq_nonneg _) hy.2
        have hgt := hf₁_gt (t • y) hty
        rw [map_smul, smul_eq_mul] at hgt
        have ht_ge : (|v₁| + 1) / (-f₁ y) ≤ t := le_max_right _ _
        have h1 : |v₁| + 1 ≤ t * (-f₁ y) := (div_le_iff₀ (neg_pos.mpr hneg)).mp ht_ge
        linarith [neg_le_abs v₁]
      have hu₁_neg : u₁ < 0 := by
        have h0_mem : (0 : Spacetime4) ∈ ClosedForwardCone4D := ⟨le_rfl, by simp [minkowskiSq4]⟩
        have h0 := hf₁_gt 0 h0_mem
        rw [map_zero] at h0; linarith
      obtain ⟨hp₁_cone, hp₁_eq⟩ := dual_cone_minkowski_mem hf₁_cone_nn
      set p₁ : Spacetime4 := ![f₁ (Pi.single 0 1), -f₁ (Pi.single 1 1), -f₁ (Pi.single 2 1), -f₁ (Pi.single 3 1)]
      have hp₁_lt : ∀ j : Fin m, minkowskiInner4 p₁ (ξ j) < 0 := fun j ↦ by
        rw [hp₁_eq]
        exact lt_trans (hf₁_lt (ξ j) (subset_convexHull ℝ _ ⟨j, rfl⟩)) hu₁_neg
      -- Second Hahn–Banach separation: `p₂ ∈ ClosedForwardCone4D` with `0 < minkowskiInner4 p₂ (ξ j)`
      obtain ⟨f₂, u₂, v₂, hf₂_lt, huv₂, hf₂_gt⟩ :=
        geometric_hahn_banach_compact_closed hK_conv hK_comp hneg_conv hneg_closed hdisj2
      have hf₂_cone_nn : ∀ y ∈ ClosedForwardCone4D, 0 ≤ (-f₂) y := by
        intro y hy
        change 0 ≤ -f₂ y
        by_contra hneg
        push Not at hneg
        have hf₂_pos : 0 < f₂ y := by linarith
        let t : ℝ := max 1 ((|v₂| + 1) / f₂ y)
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hty : -(t • y) ∈ negCone := by
          rw [Set.mem_neg, neg_neg]
          refine ⟨mul_nonneg ht_pos.le hy.1, ?_⟩
          have e : minkowskiSq4 (t • y) = t ^ 2 * minkowskiSq4 y := by simp [minkowskiSq4]; ring
          rw [e]; exact mul_nonneg (sq_nonneg _) hy.2
        have hgt := hf₂_gt (-(t • y)) hty
        rw [map_neg, map_smul, smul_eq_mul] at hgt
        have ht_ge : (|v₂| + 1) / f₂ y ≤ t := le_max_right _ _
        have h1 : |v₂| + 1 ≤ t * f₂ y := (div_le_iff₀ hf₂_pos).mp ht_ge
        linarith [neg_le_abs v₂]
      have hu₂_neg : u₂ < 0 := by
        have h0_mem : (0 : Spacetime4) ∈ negCone := by
          rw [Set.mem_neg, neg_zero]
          exact ⟨le_rfl, by simp [minkowskiSq4]⟩
        have h0 := hf₂_gt 0 h0_mem
        rw [map_zero] at h0; linarith
      obtain ⟨hp₂_cone, hp₂_eq⟩ := dual_cone_minkowski_mem hf₂_cone_nn
      set p₂ : Spacetime4 := ![(-f₂) (Pi.single 0 1), -(-f₂) (Pi.single 1 1), -(-f₂) (Pi.single 2 1), -(-f₂) (Pi.single 3 1)]
      have hp₂_gt : ∀ j : Fin m, 0 < minkowskiInner4 p₂ (ξ j) := fun j ↦ by
        rw [hp₂_eq]
        change 0 < -f₂ (ξ j)
        linarith [hf₂_lt (ξ j) (subset_convexHull ℝ _ ⟨j, rfl⟩)]
      -- Perturb `p₁, p₂` into the OPEN forward cone `ForwardCone4D` keeping strict signs on all `ξ j`!
      let e₀ : Spacetime4 := ![1, 0, 0, 0]
      have he₀_cone : e₀ ∈ ForwardCone4D := ⟨by simp [e₀], by simp [e₀, minkowskiSq4]⟩
      let M_ξ : ℝ := 1 + ∑ j : Fin m, |ξ j 0|
      have hM_ξ_pos : 0 < M_ξ := by
        have hnn : 0 ≤ ∑ j : Fin m, |ξ j 0| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let m₁ : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun j ↦ -minkowskiInner4 p₁ (ξ j))
      let m₂ : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun j ↦ minkowskiInner4 p₂ (ξ j))
      have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ neg_pos.mpr (hp₁_lt j)
      have hm₂_pos : 0 < m₂ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hp₂_gt j
      let δ : ℝ := min m₁ m₂ / (2 * M_ξ)
      have hδ_pos : 0 < δ := div_pos (lt_min hm₁_pos hm₂_pos) (by positivity)
      let q₁ : Spacetime4 := p₁ + δ • e₀
      let q₂ : Spacetime4 := p₂ + δ • e₀
      have hadd_open : ∀ p ∈ ClosedForwardCone4D, p + δ • e₀ ∈ ForwardCone4D := fun p hp ↦ by
        have hδe : δ • e₀ ∈ ForwardCone4D := by
          refine ⟨by simp [e₀, hδ_pos], ?_⟩
          have e : minkowskiSq4 (δ • e₀) = δ ^ 2 * minkowskiSq4 e₀ := by simp [minkowskiSq4]; ring
          rw [e]; exact mul_pos (sq_pos_of_pos hδ_pos) he₀_cone.2
        have hcl := add_mem_closedForwardCone4D hp ⟨hδe.1.le, hδe.2.le⟩
        have hpt := properTime4D_add_ge hp ⟨hδe.1.le, hδe.2.le⟩
        have hpt_p_nn : 0 ≤ properTime4D p := Real.sqrt_nonneg _
        have hpt_δ : 0 < properTime4D (δ • e₀) := Real.sqrt_pos.mpr hδe.2
        have hpt_pos : 0 < properTime4D (p + δ • e₀) := by linarith
        have hsq_pos : 0 < (properTime4D (p + δ • e₀)) ^ 2 := sq_pos_of_pos hpt_pos
        rw [properTime4D, Real.sq_sqrt hcl.2] at hsq_pos
        exact ⟨add_pos_of_nonneg_of_pos hp.1 hδe.1, hsq_pos⟩
      have hq₁_cone : q₁ ∈ ForwardCone4D := hadd_open p₁ hp₁_cone
      have hq₂_cone : q₂ ∈ ForwardCone4D := hadd_open p₂ hp₂_cone
      have he0_vals : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₀ 2 = 0 ∧ e₀ 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
      have hq₁_lt : ∀ j : Fin m, minkowskiInner4 q₁ (ξ j) < 0 := fun j ↦ by
        have hin : minkowskiInner4 q₁ (ξ j) = minkowskiInner4 p₁ (ξ j) + δ * ξ j 0 := by
          simp only [q₁, minkowskiInner4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            he0_vals.1, he0_vals.2.1, he0_vals.2.2.1, he0_vals.2.2.2]
          ring
        rw [hin]
        have hm₁_le : m₁ ≤ -minkowskiInner4 p₁ (ξ j) := Finset.inf'_le _ (Finset.mem_univ j)
        have hξ_le : |ξ j 0| ≤ M_ξ := by
          have h1 : |ξ j 0| ≤ ∑ i : Fin m, |ξ i 0| :=
            Finset.single_le_sum (f := fun i : Fin m ↦ |ξ i 0|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          linarith
        have hδξ : δ * |ξ j 0| ≤ m₁ / 2 := by
          calc δ * |ξ j 0| ≤ δ * M_ξ := mul_le_mul_of_nonneg_left hξ_le hδ_pos.le
            _ = min m₁ m₂ / 2 := by dsimp [δ]; field_simp [hM_ξ_pos.ne']
            _ ≤ m₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have h1 : δ * ξ j 0 ≤ δ * |ξ j 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
        linarith
      have hq₂_gt : ∀ j : Fin m, 0 < minkowskiInner4 q₂ (ξ j) := fun j ↦ by
        have hin : minkowskiInner4 q₂ (ξ j) = minkowskiInner4 p₂ (ξ j) + δ * ξ j 0 := by
          simp only [q₂, minkowskiInner4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            he0_vals.1, he0_vals.2.1, he0_vals.2.2.1, he0_vals.2.2.2]
          ring
        rw [hin]
        have hm₂_le : m₂ ≤ minkowskiInner4 p₂ (ξ j) := Finset.inf'_le _ (Finset.mem_univ j)
        have hξ_le : |ξ j 0| ≤ M_ξ := by
          have h1 : |ξ j 0| ≤ ∑ i : Fin m, |ξ i 0| :=
            Finset.single_le_sum (f := fun i : Fin m ↦ |ξ i 0|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          linarith
        have hδξ : δ * |ξ j 0| ≤ m₂ / 2 := by
          calc δ * |ξ j 0| ≤ δ * M_ξ := mul_le_mul_of_nonneg_left hξ_le hδ_pos.le
            _ = min m₁ m₂ / 2 := by dsimp [δ]; field_simp [hM_ξ_pos.ne']
            _ ≤ m₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have h1 : -(δ * |ξ j 0|) ≤ δ * ξ j 0 := by
          have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (ξ j 0)) hδ_pos.le
          linarith
        linarith
      -- Normalize `u₁, u₂ ∈ ForwardCone4D` to unit proper time (`minkowskiSq4 u₁ = 1 = minkowskiSq4 u₂`)
      let τ₁ := properTime4D q₁
      let τ₂ := properTime4D q₂
      have hτ₁_pos : 0 < τ₁ := Real.sqrt_pos.mpr hq₁_cone.2
      have hτ₂_pos : 0 < τ₂ := Real.sqrt_pos.mpr hq₂_cone.2
      let u₁ : Spacetime4 := τ₁⁻¹ • q₁
      let u₂ : Spacetime4 := τ₂⁻¹ • q₂
      have hu₁_sq : minkowskiSq4 u₁ = 1 := by
        have e : minkowskiSq4 u₁ = τ₁⁻¹ ^ 2 * minkowskiSq4 q₁ := by simp [u₁, minkowskiSq4]; ring
        rw [e, ← Real.sq_sqrt hq₁_cone.2.le]; change τ₁⁻¹ ^ 2 * τ₁ ^ 2 = 1; field_simp [hτ₁_pos.ne']
      have hu₂_sq : minkowskiSq4 u₂ = 1 := by
        have e : minkowskiSq4 u₂ = τ₂⁻¹ ^ 2 * minkowskiSq4 q₂ := by simp [u₂, minkowskiSq4]; ring
        rw [e, ← Real.sq_sqrt hq₂_cone.2.le]; change τ₂⁻¹ ^ 2 * τ₂ ^ 2 = 1; field_simp [hτ₂_pos.ne']
      have hu₁_cone : u₁ ∈ ForwardCone4D := ⟨mul_pos (inv_pos.mpr hτ₁_pos) hq₁_cone.1, by rw [hu₁_sq]; norm_num⟩
      have hu₂_cone : u₂ ∈ ForwardCone4D := ⟨mul_pos (inv_pos.mpr hτ₂_pos) hq₂_cone.1, by rw [hu₂_sq]; norm_num⟩
      have hu₁_lt : ∀ j : Fin m, minkowskiInner4 u₁ (ξ j) < 0 := fun j ↦ by
        have e : minkowskiInner4 u₁ (ξ j) = τ₁⁻¹ * minkowskiInner4 q₁ (ξ j) := by
          simp [u₁, minkowskiInner4]; ring
        rw [e]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hτ₁_pos) (hq₁_lt j)
      have hu₂_gt : ∀ j : Fin m, 0 < minkowskiInner4 u₂ (ξ j) := fun j ↦ by
        have e : minkowskiInner4 u₂ (ξ j) = τ₂⁻¹ * minkowskiInner4 q₂ (ξ j) := by
          simp [u₂, minkowskiInner4]; ring
        rw [e]; exact mul_pos (inv_pos.mpr hτ₂_pos) (hq₂_gt j)
      -- Boost `u₁ + u₂` to the time axis `![c, 0, 0, 0]` and align spatial `u₂ - u₁` to `![0, s, 0, 0]`
      have hsum_cone : u₁ + u₂ ∈ ForwardCone4D := by
        have hcl := add_mem_closedForwardCone4D ⟨hu₁_cone.1.le, hu₁_cone.2.le⟩ ⟨hu₂_cone.1.le, hu₂_cone.2.le⟩
        have hpt := properTime4D_add_ge ⟨hu₁_cone.1.le, hu₁_cone.2.le⟩ ⟨hu₂_cone.1.le, hu₂_cone.2.le⟩
        have hpt1 : properTime4D u₁ = 1 := by rw [properTime4D, hu₁_sq, Real.sqrt_one]
        have hpt2 : properTime4D u₂ = 1 := by rw [properTime4D, hu₂_sq, Real.sqrt_one]
        have hpt_ge2 : 2 ≤ properTime4D (u₁ + u₂) := by linarith
        have hsq_ge4 : 4 ≤ minkowskiSq4 (u₁ + u₂) := by
          have hsq : (2 : ℝ) ^ 2 ≤ (properTime4D (u₁ + u₂)) ^ 2 := pow_le_pow_left₀ (by norm_num) hpt_ge2 2
          rw [properTime4D, Real.sq_sqrt hcl.2] at hsq; linarith
        exact ⟨add_pos hu₁_cone.1 hu₂_cone.1, by linarith⟩
      obtain ⟨Λ₁, hΛ₁⟩ := forwardCone4D_eq_lorentz_timeAxis hsum_cone
      set c_val : ℝ := properTime4D (u₁ + u₂)
      have hc_pos : 0 < c_val := Real.sqrt_pos.mpr hsum_cone.2
      let d_vec : Spacetime4 := Λ₁⁻¹.mat.mulVec (u₂ - u₁)
      have hd0 : d_vec 0 = 0 := by
        have horth : minkowskiInner4 (u₁ + u₂) (u₂ - u₁) = 0 := by
          have e : minkowskiInner4 (u₁ + u₂) (u₂ - u₁) = minkowskiSq4 u₂ - minkowskiSq4 u₁ := by
            simp [minkowskiInner4, minkowskiSq4]; ring
          rw [e, hu₁_sq, hu₂_sq, sub_self]
        have h1 := minkowskiInner4_mulVec Λ₁ ![c_val, 0, 0, 0] d_vec
        rw [hΛ₁] at h1
        have h2 : Λ₁.mat.mulVec d_vec = u₂ - u₁ := by
          dsimp [d_vec]; rw [Matrix.mulVec_mulVec, lorentz_mul_inv_mat Λ₁, Matrix.one_mulVec]
        rw [h2, horth] at h1
        simp only [minkowskiInner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hc_pos.ne'
      obtain ⟨R, hR⟩ := so3AlignAxis0 (fun k : Fin 3 ↦ d_vec k.succ)
      set s_val : ℝ := Real.sqrt ((d_vec 1) ^ 2 + (d_vec 2) ^ 2 + (d_vec 3) ^ 2)
      let Λ_real : ProperOrthochronousLorentz4 := blockSO3Lorentz R * Λ₁⁻¹
      have hΛ_sum : Λ_real.mat.mulVec (u₁ + u₂) = ![c_val, 0, 0, 0] := by
        change ((blockSO3Lorentz R).mat * Λ₁⁻¹.mat).mulVec (u₁ + u₂) = _
        rw [← Matrix.mulVec_mulVec]
        have h1 : Λ₁⁻¹.mat.mulVec (u₁ + u₂) = ![c_val, 0, 0, 0] := by
          rw [← hΛ₁, Matrix.mulVec_mulVec, lorentz_inv_mul_mat Λ₁, Matrix.one_mulVec]
        rw [h1]
        ext μ
        cases μ using Fin.cases with
        | zero => simp [blockSO3Lorentz, blockSO3Mat_mulVec_zero]
        | succ k =>
          change (blockSO3Mat R.1).mulVec ![c_val, 0, 0, 0] k.succ = _
          rw [blockSO3Mat_mulVec_succ]
          have h0 : (fun j : Fin 3 ↦ (![c_val, 0, 0, 0] : Spacetime4) j.succ) = 0 := by
            funext j; fin_cases j <;> rfl
          rw [h0, Matrix.mulVec_zero]
          fin_cases k <;> rfl
      have hΛ_diff : Λ_real.mat.mulVec (u₂ - u₁) = ![0, s_val, 0, 0] := by
        change ((blockSO3Lorentz R).mat * Λ₁⁻¹.mat).mulVec (u₂ - u₁) = _
        rw [← Matrix.mulVec_mulVec]
        change (blockSO3Mat R.1).mulVec d_vec = ![0, s_val, 0, 0]
        ext μ
        cases μ using Fin.cases with
        | zero => simp [blockSO3Mat_mulVec_zero, hd0]
        | succ k =>
          rw [blockSO3Mat_mulVec_succ]
          have hk := congrFun hR k
          fin_cases k <;> simpa [s_val] using hk
      -- Check `0 < s_val < c_val` via `c_val ^ 2 - s_val ^ 2 = 4`
      have hcs_sq : c_val ^ 2 - s_val ^ 2 = 4 := by
        have hc2 : c_val ^ 2 = minkowskiSq4 (u₁ + u₂) := Real.sq_sqrt hsum_cone.2.le
        have hs2 : s_val ^ 2 = -minkowskiSq4 (u₂ - u₁) := by
          have h1 : minkowskiSq4 (u₂ - u₁) = minkowskiSq4 d_vec := by
            have h2 : u₂ - u₁ = Λ₁.mat.mulVec d_vec := by
              dsimp [d_vec]; rw [Matrix.mulVec_mulVec, lorentz_mul_inv_mat Λ₁, Matrix.one_mulVec]
            rw [h2, minkowskiSq4_mulVec]
          rw [h1, minkowskiSq4, hd0]
          dsimp [s_val]; rw [Real.sq_sqrt (by positivity)]; ring
        have hpar : minkowskiSq4 (u₁ + u₂) + minkowskiSq4 (u₂ - u₁) =
            2 * minkowskiSq4 u₁ + 2 * minkowskiSq4 u₂ := by
          simp [minkowskiSq4]; ring
        linarith [hc2, hs2, hpar, hu₁_sq, hu₂_sq]
      have hs_pos : 0 < s_val := by
        rcases eq_or_lt_of_le (Real.sqrt_nonneg ((d_vec 1) ^ 2 + (d_vec 2) ^ 2 + (d_vec 3) ^ 2)) with hs0 | hpos
        · exfalso
          have hs0' : s_val = 0 := hs0.symm
          rw [hs0'] at hΛ_diff
          have hdiff0 : Λ_real.mat.mulVec (u₂ - u₁) = 0 := by
            rw [hΛ_diff]; ext μ; fin_cases μ <;> rfl
          have hu_eq : u₂ = u₁ := sub_eq_zero.mp ((mulVec_lorentz_eq_zero_iff Λ_real (u₂ - u₁)).mp hdiff0)
          have h1 := hu₁_lt ⟨0, hm_pos⟩
          have h2 := hu₂_gt ⟨0, hm_pos⟩
          rw [hu_eq] at h2; linarith
        · exact hpos
      have hs_lt_c : s_val < c_val := by nlinarith [hcs_sq, hc_pos, hs_pos]
      -- In the frame `ξ'_j = Λ_real *ᵥ ξ_j`, EVERY `j` obeys `|ξ'_j 0| < -ξ'_j 1`!
      let ξ' : Fin m → Spacetime4 := fun j ↦ Λ_real.mat.mulVec (ξ j)
      have hξ'_cone : ∀ j : Fin m, |ξ' j 0| < -ξ' j 1 := by
        intro j
        have h1 : Λ_real.mat.mulVec u₁ = ![c_val / 2, -s_val / 2, 0, 0] := by
          have heq : u₁ = (1 / 2 : ℝ) • ((u₁ + u₂) - (u₂ - u₁)) := by ext μ; simp; ring
          rw [heq, Matrix.mulVec_smul, Matrix.mulVec_sub, hΛ_sum, hΛ_diff]
          ext μ; fin_cases μ <;> simp <;> ring
        have h2 : Λ_real.mat.mulVec u₂ = ![c_val / 2, s_val / 2, 0, 0] := by
          have heq : u₂ = (1 / 2 : ℝ) • ((u₁ + u₂) + (u₂ - u₁)) := by ext μ; simp; ring
          rw [heq, Matrix.mulVec_smul, Matrix.mulVec_add, hΛ_sum, hΛ_diff]
          ext μ; fin_cases μ <;> simp <;> ring
        have hlt1 : minkowskiInner4 ![c_val / 2, -s_val / 2, 0, 0] (ξ' j) < 0 := by
          rw [← h1, minkowskiInner4_mulVec]; exact hu₁_lt j
        have hgt2 : 0 < minkowskiInner4 ![c_val / 2, s_val / 2, 0, 0] (ξ' j) := by
          rw [← h2, minkowskiInner4_mulVec]; exact hu₂_gt j
        simp only [minkowskiInner4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero] at hlt1 hgt2
        have hneg1 : 0 < -ξ' j 1 := by nlinarith [hs_pos]
        rw [abs_lt]
        exact ⟨by nlinarith [hc_pos, hs_pos, hs_lt_c, hneg1],
               by nlinarith [hc_pos, hs_pos, hs_lt_c, hneg1]⟩
      -- Explicit witness: `Λ = ofRealLorentz Λ_real⁻¹ * complexBoost01 (I * (π / 2))`,
      -- `w j = ![-I * ξ' j 1, -I * ξ' j 0, ξ' j 2, ξ' j 3] ∈ ForwardTubeSet m`!
      let Λ_fin : ComplexLorentz4 :=
        ofRealLorentz Λ_real⁻¹ * complexBoost01 (Complex.I * ((Real.pi : ℂ) / 2))
      let w : Fin m → Fin 4 → ℂ := fun j ↦
        ![-Complex.I * ((ξ' j 1 : ℝ) : ℂ), -Complex.I * ((ξ' j 0 : ℝ) : ℂ),
          ((ξ' j 2 : ℝ) : ℂ), ((ξ' j 3 : ℝ) : ℂ)]
      refine ⟨Λ_fin, w, ?_, ?_⟩
      · intro j
        have him : imVec4 (w j) = ![-ξ' j 1, -ξ' j 0, 0, 0] := by
          ext μ; fin_cases μ <;> simp [imVec4, w]
        rw [him]
        have hlt := abs_lt.mp (hξ'_cone j)
        have hpos1 : 0 < -ξ' j 1 := by linarith
        refine ⟨by simp [hpos1], ?_⟩
        unfold minkowskiSq4
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        nlinarith [hlt.1, hlt.2]
      · have hcosh : Complex.cosh (Complex.I * ((Real.pi : ℂ) / 2)) = 0 := by
          have e : Complex.I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [e, Complex.cosh_mul_I]
          exact_mod_cast Real.cos_pi_div_two
        have hsinh : Complex.sinh (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
          have e : Complex.I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [e, Complex.sinh_mul_I]
          have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by exact_mod_cast Real.sin_pi_div_two
          rw [hs, one_mul]
        funext j
        rw [complexLorentzAct_mul]
        have hboost : complexLorentzAct m (complexBoost01 (Complex.I * ((Real.pi : ℂ) / 2))) w j =
            fun μ ↦ ((ξ' j μ : ℝ) : ℂ) := by
          ext μ
          fin_cases μ <;>
            simp [complexLorentzAct, complexBoost01, w, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four, hcosh, hsinh, ← mul_assoc]
        change (fun μ ↦ ((ξ j μ : ℝ) : ℂ)) = (ofRealLorentz Λ_real⁻¹).mat.mulVec _
        rw [hboost]
        ext μ
        have hreal : (Λ_real⁻¹.mat.mulVec (ξ' j)) μ = ξ j μ := by
          dsimp [ξ']; rw [Matrix.mulVec_mulVec, lorentz_inv_mul_mat Λ_real, Matrix.one_mulVec]
        rw [← hreal]
        simp [ofRealLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Openness of Real Jost Tuples (`isOpen_realJostTuple`):**
    The set `{ξ : Fin m → Spacetime4 | IsRealJostTuple m ξ}` is an OPEN subset of `(ℝ⁴)^m`! -/
theorem isOpen_realJostTuple (m : ℕ) :
    IsOpen {ξ : Fin m → Spacetime4 | IsRealJostTuple m ξ} := by
  have heq : {ξ : Fin m → Spacetime4 | IsRealJostTuple m ξ} =
      ofRealTuple m ⁻¹' ExtendedTubeSet m := by
    ext ξ; exact (real_mem_extendedTube_iff_isRealJostTuple m ξ).symm
  rw [heq]
  have hcont_real : Continuous (ofRealTuple m) :=
    continuous_pi fun j ↦ continuous_pi fun μ ↦
      Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply j))
  have hopen_ext : IsOpen (ExtendedTubeSet m) := by
    have hunion : ExtendedTubeSet m =
        ⋃ Λ : ComplexLorentz4, (complexLorentzAct m Λ⁻¹) ⁻¹' ForwardTubeSet m := by
      ext ζ
      simp only [ExtendedTubeSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨Λ, w, hw, rfl⟩
        refine ⟨Λ, ?_⟩
        rw [← complexLorentzAct_mul, inv_mul_cancel, complexLorentzAct_one]
        exact hw
      · rintro ⟨Λ, hw⟩
        refine ⟨Λ, complexLorentzAct m Λ⁻¹ ζ, hw, ?_⟩
        rw [← complexLorentzAct_mul, mul_inv_cancel, complexLorentzAct_one]
    rw [hunion]
    refine isOpen_iUnion fun Λ ↦ (isOpen_forwardTubeSet m).preimage ?_
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    simp only [complexLorentzAct, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun ν _ ↦ continuous_const.mul ((continuous_apply ν).comp (continuous_apply j))
  exact hopen_ext.preimage hcont_real

/-- **Multivariate Real-to-Complex Polydisk Identity Theorem
    (`holo_eq_zero_on_polydisk_of_real_zero`):**
    If `F : (Fin m → Fin 4 → ℂ) → ℂ` is separately holomorphic in every coordinate `(j, μ)` on an
    open polydisk `P = {ζ | ∀ j μ, ‖ζ j μ - ξ₀ j μ‖ < r}` centered at a real tuple `ξ₀` (`r > 0`)
    and vanishes on the real slice `{ofRealTuple m ξ ∈ P}`, then `F` vanishes identically on `P`! -/
theorem holo_eq_zero_on_polydisk_of_real_zero {m : ℕ}
    (ξ₀ : Fin m → Spacetime4) {r : ℝ} (hr : 0 < r)
    (F : (Fin m → Fin 4 → ℂ) → ℂ)
    (hholo : ∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ : Fin m → Fin 4 → ℂ),
      (∀ j μ, ‖ζ j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r) →
      DifferentiableAt ℂ (fun z : ℂ ↦ F (Function.update ζ j₀ (Function.update (ζ j₀) μ₀ z)))
        (ζ j₀ μ₀))
    (hreal : ∀ ξ : Fin m → Spacetime4,
      (∀ j μ, |ξ j μ - ξ₀ j μ| < r) → F (ofRealTuple m ξ) = 0) :
    ∀ ζ : Fin m → Fin 4 → ℂ, (∀ j μ, ‖ζ j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r) → F ζ = 0 := by
  -- Induction on the number of flattened coordinates `k ≤ 4 * m` allowed to be non-real!
  let flatIdx : Fin m × Fin 4 → ℕ := fun p ↦ 4 * p.1.1 + p.2.1
  have hstep : ∀ k : ℕ, ∀ ζ : Fin m → Fin 4 → ℂ,
      (∀ j μ, ‖ζ j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r) →
      (∀ j μ, k ≤ flatIdx (j, μ) → (ζ j μ).im = 0) →
      F ζ = 0 := by
    intro k
    induction k with
    | zero =>
      intro ζ hζ hre
      let ξ : Fin m → Spacetime4 := fun j μ ↦ (ζ j μ).re
      have hζ_eq : ζ = ofRealTuple m ξ := by
        ext j μ
        exact Complex.ext rfl (hre j μ (Nat.zero_le _))
      rw [hζ_eq]
      refine hreal ξ fun j μ ↦ ?_
      have h := hζ j μ
      rw [hζ_eq] at h
      simpa [ofRealTuple, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
    | succ k ih =>
      intro ζ hζ hre
      by_cases hk : k < 4 * m
      · let j₀ : Fin m := ⟨k / 4, Nat.div_lt_of_lt_mul (by omega)⟩
        let μ₀ : Fin 4 := ⟨k % 4, Nat.mod_lt k (by norm_num)⟩
        have hflat : flatIdx (j₀, μ₀) = k := by
          dsimp [flatIdx, j₀, μ₀]; omega
        let g : ℂ → ℂ := fun z ↦ F (Function.update ζ j₀ (Function.update (ζ j₀) μ₀ z))
        have hg_diff : DifferentiableOn ℂ g (Metric.ball ((ξ₀ j₀ μ₀ : ℝ) : ℂ) r) := by
          intro z hz
          let ζ' := Function.update ζ j₀ (Function.update (ζ j₀) μ₀ z)
          have hζ'_in : ∀ j μ, ‖ζ' j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r := fun j μ ↦ by
            by_cases hj : j = j₀
            · subst hj
              by_cases hμ : μ = μ₀
              · subst hμ
                simpa [ζ', Metric.mem_ball, dist_eq_norm] using hz
              · simpa [ζ', hμ] using hζ j₀ μ
            · simpa [ζ', hj] using hζ j μ
          have hda := hholo j₀ μ₀ ζ' hζ'_in
          have hfun_eq : (fun w : ℂ ↦ F (Function.update ζ' j₀ (Function.update (ζ' j₀) μ₀ w))) = g := by
            funext w; dsimp [g, ζ']; congr 1; ext j μ
            by_cases hj : j = j₀
            · subst hj; by_cases hμ : μ = μ₀ <;> simp [hμ]
            · simp [hj]
          rw [hfun_eq] at hda
          have hz_eq : ζ' j₀ μ₀ = z := by simp [ζ']
          rw [hz_eq] at hda
          exact hda.differentiableWithinAt
        have hg_real : ∀ x : ℝ, |x - ξ₀ j₀ μ₀| < r → g (x : ℂ) = 0 := by
          intro x hx
          let ζ' := Function.update ζ j₀ (Function.update (ζ j₀) μ₀ (x : ℂ))
          refine ih ζ' ?_ ?_
          · intro j μ
            by_cases hj : j = j₀
            · subst hj
              by_cases hμ : μ = μ₀
              · subst hμ
                simpa [ζ', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx
              · simpa [ζ', hμ] using hζ j₀ μ
            · simpa [ζ', hj] using hζ j μ
          · intro j μ hge
            by_cases heq : flatIdx (j, μ) = k
            · have hj_eq : j = j₀ := by ext; dsimp [flatIdx, j₀] at heq ⊢; omega
              have hμ_eq : μ = μ₀ := by ext; dsimp [flatIdx, μ₀] at heq ⊢; omega
              subst hj_eq; subst hμ_eq
              simp [ζ']
            · have hgt : k + 1 ≤ flatIdx (j, μ) := by omega
              have hne : j ≠ j₀ ∨ μ ≠ μ₀ := by
                by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact heq hflat
              rcases hne with hj | hμ
              · simpa [ζ', hj] using hre j μ hgt
              · by_cases hj : j = j₀
                · subst hj; simpa [ζ', hμ] using hre j₀ μ hgt
                · simpa [ζ', hj] using hre j μ hgt
        -- Shift to disk centered at `0` and apply `SpatialForwardTubeUnsmear4D.analytic_eq_zero_on_ball_of_eq_zero_on_real`!
        let h : ℂ → ℂ := fun w ↦ g (((ξ₀ j₀ μ₀ : ℝ) : ℂ) + w)
        have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 r) := by
          intro w hw
          have hshift : DifferentiableOn ℂ h (Metric.ball 0 r) := by
            refine hg_diff.comp (differentiableOn_const _ |>.add differentiableOn_id) fun z hz ↦ ?_
            simpa [Metric.mem_ball, dist_eq_norm] using hz
          exact (hshift.analyticOnNhd Metric.isOpen_ball) w hw
        have hh_real : ∀ θ : ℝ, |θ| < r → h (θ : ℂ) = 0 := fun θ hθ ↦ by
          dsimp [h]
          rw [← Complex.ofReal_add]
          exact hg_real (ξ₀ j₀ μ₀ + θ) (by simpa using hθ)
        have hzero := analytic_eq_zero_on_ball_of_eq_zero_on_real hr hh_an hh_real
          (ζ j₀ μ₀ - ((ξ₀ j₀ μ₀ : ℝ) : ℂ)) (by simpa [Metric.mem_ball, dist_eq_norm] using hζ j₀ μ₀)
        have heval : h (ζ j₀ μ₀ - ((ξ₀ j₀ μ₀ : ℝ) : ℂ)) = F ζ := by
          dsimp [h, g]
          have hadd : ((ξ₀ j₀ μ₀ : ℝ) : ℂ) + (ζ j₀ μ₀ - ((ξ₀ j₀ μ₀ : ℝ) : ℂ)) = ζ j₀ μ₀ := by ring
          rw [hadd]
          congr 1; ext j μ
          by_cases hj : j = j₀
          · subst hj; by_cases hμ : μ = μ₀ <;> simp [hμ]
          · simp [hj]
        rwa [heval] at hzero
      · refine ih ζ hζ fun j μ hge ↦ hre j μ ?_
        have hlt : flatIdx (j, μ) < 4 * m := by
          dsimp [flatIdx]; have := j.2; have := μ.2; omega
        omega
  intro ζ hζ
  refine hstep (4 * m) ζ hζ fun j μ hge ↦ ?_
  exfalso
  have hlt : flatIdx (j, μ) < 4 * m := by
    dsimp [flatIdx]; have := j.2; have := μ.2; omega
  omega

/-- **Unconditional Jost PCT Reversal Symmetry (`jost_pct_reversal_symmetry`):**
    Any `L_+(ℂ)`-invariant function `T_ext` on `ExtendedTubeSet m` satisfies exact total reflection
    symmetry `T_ext (ofRealTuple m (-ξ)) = T_ext (ofRealTuple m ξ)` at EVERY real Jost tuple `ξ`
    (directly from `complexLorentzNegOne = -I_4 ∈ L_+(ℂ)`!). -/
theorem jost_pct_reversal_symmetry {m : ℕ}
    (T_ext : (Fin m → Fin 4 → ℂ) → ℂ)
    (hinv : ∀ (Λ : ComplexLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ExtendedTubeSet m → T_ext (complexLorentzAct m Λ ζ) = T_ext ζ)
    (ξ : Fin m → Spacetime4) (hξ : IsRealJostTuple m ξ) :
    T_ext (ofRealTuple m (fun j ↦ -ξ j)) = T_ext (ofRealTuple m ξ) := by
  have hmem : ofRealTuple m ξ ∈ ExtendedTubeSet m :=
    (real_mem_extendedTube_iff_isRealJostTuple m ξ).mpr hξ
  have hneg : complexLorentzAct m complexLorentzNegOne (ofRealTuple m ξ) =
      ofRealTuple m (fun j ↦ -ξ j) := by
    funext j μ
    change ((-1 : Matrix (Fin 4) (Fin 4) ℂ).mulVec (ofRealTuple m ξ j)) μ = _
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    simp [ofRealTuple]
  rw [← hneg]
  exact hinv complexLorentzNegOne (ofRealTuple m ξ) hmem

/-- Difference map `diffCoord m x j = x j.succ - x j.castSucc` (`(ℝ⁴)^{m+1} → (ℝ⁴)^m`). -/
def diffCoord (m : ℕ) (x : SpacetimeN (m + 1)) : Fin m → Spacetime4 :=
  fun j ↦ x j.succ - x j.castSucc

/-- Permutation induced on difference coordinates by swapping adjacent points `(i, i + 1)`
    (`x ↦ x ∘ Equiv.swap i ⟨i + 1, hi⟩`). -/
def complexAdjacentSwap (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (ζ : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j ↦
    if j.1 = i.1 then -ζ j
    else if j.1 + 1 = i.1 then ζ j + ζ ⟨i.1, by omega⟩
    else if j.1 = i.1 + 1 then ζ ⟨i.1, by omega⟩ + ζ j
    else ζ j

lemma complexAdjacentSwap_ofReal_diffCoord (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (x : SpacetimeN (m + 1)) :
    ofRealTuple m (diffCoord m (x ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)) =
      complexAdjacentSwap m i hi (ofRealTuple m (diffCoord m x)) := by
  funext j μ
  let i1 : Fin (m + 1) := ⟨i.1 + 1, hi⟩
  by_cases hj0 : j.1 = i.1
  · simp only [hj0, ↓reduceIte, complexAdjacentSwap, ofRealTuple, diffCoord, Function.comp_apply,
      Pi.sub_apply, Pi.neg_apply]
    have hcs : j.castSucc = i := by ext; simp [hj0]
    have hsc : j.succ = i1 := by ext; simp [i1, hj0]
    rw [hcs, hsc, Equiv.swap_apply_left, Equiv.swap_apply_right]
    push_cast; ring
  · simp only [hj0, ↓reduceIte, complexAdjacentSwap]
    by_cases hj1 : j.1 + 1 = i.1
    · simp only [hj1, ↓reduceIte, ofRealTuple, diffCoord, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      have hcs_ne1 : j.castSucc ≠ i := fun h ↦ by
        have hv : j.1 = i.1 := by simpa only [Fin.val_castSucc] using congrArg Fin.val h
        omega
      have hcs_ne2 : j.castSucc ≠ i1 := fun h ↦ by
        have hv : j.1 = i.1 + 1 := by simpa only [Fin.val_castSucc, i1] using congrArg Fin.val h
        omega
      have hsc_eq : j.succ = i := by ext; simp [hj1]
      have hcs_i : (⟨i.1, by omega⟩ : Fin m).castSucc = i := by ext; simp
      have hsc_i : (⟨i.1, by omega⟩ : Fin m).succ = i1 := by ext; simp [i1]
      rw [Equiv.swap_apply_of_ne_of_ne hcs_ne1 hcs_ne2, hsc_eq, Equiv.swap_apply_left, hcs_i, hsc_i]
      push_cast; ring
    · simp only [hj1, ↓reduceIte]
      by_cases hj2 : j.1 = i.1 + 1
      · simp only [hj2, ↓reduceIte, ofRealTuple, diffCoord, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
        have hcs_eq : j.castSucc = i1 := by ext; simp [i1, hj2]
        have hsc_ne1 : j.succ ≠ i := fun h ↦ by
          have hv : j.1 + 1 = i.1 := by simpa only [Fin.val_succ] using congrArg Fin.val h
          omega
        have hsc_ne2 : j.succ ≠ i1 := fun h ↦ by
          have hv : j.1 + 1 = i.1 + 1 := by simpa only [Fin.val_succ, i1] using congrArg Fin.val h
          omega
        have hcs_i : (⟨i.1, by omega⟩ : Fin m).castSucc = i := by ext; simp
        have hsc_i : (⟨i.1, by omega⟩ : Fin m).succ = i1 := by ext; simp [i1]
        rw [hcs_eq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hsc_ne1 hsc_ne2, hcs_i, hsc_i]
        push_cast; ring
      · simp only [hj2, ↓reduceIte, ofRealTuple, diffCoord, Function.comp_apply, Pi.sub_apply]
        have hcs_ne1 : j.castSucc ≠ i := fun h ↦ by
          have hv : j.1 = i.1 := by simpa only [Fin.val_castSucc] using congrArg Fin.val h
          omega
        have hcs_ne2 : j.castSucc ≠ i1 := fun h ↦ by
          have hv : j.1 = i.1 + 1 := by simpa only [Fin.val_castSucc, i1] using congrArg Fin.val h
          omega
        have hsc_ne1 : j.succ ≠ i := fun h ↦ by
          have hv : j.1 + 1 = i.1 := by simpa only [Fin.val_succ] using congrArg Fin.val h
          omega
        have hsc_ne2 : j.succ ≠ i1 := fun h ↦ by
          have hv : j.1 + 1 = i.1 + 1 := by simpa only [Fin.val_succ, i1] using congrArg Fin.val h
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hcs_ne1 hcs_ne2, Equiv.swap_apply_of_ne_of_ne hsc_ne1 hsc_ne2]

/-- **STEP 1 OF 2-STEP BHW–JOST (`bhw_step1_jost_perm_symmetry_of_euclidean_perm`):**
    - **TAKEN:** a single-valued function `T_ext : (Fin m → Fin 4 → ℂ) → ℂ` on the complex polydisk
      around a real point `ξ₀` whose difference `ζ ↦ T_ext (P ζ) - T_ext ζ` is separately holomorphic
      (`hholo_diff`, representing the Bargmann–Hall–Wightman single-valued `L_+(ℂ)`-invariant
      continuation to the extended tube) and vanishes on the real open neighborhood around `ξ₀`
      (`hjost_eq`, e.g. at real Jost points inherited from Euclidean permutation invariance).
    - **PROVED:** `T_ext (P ζ) = T_ext ζ` across the ENTIRE complex polydisk around `ξ₀` via the
      multivariate real-to-complex identity theorem `holo_eq_zero_on_polydisk_of_real_zero`.
      (The full Bargmann–Hall–Wightman monodromy theorem constructing `T_ext` globally on
      `ExtendedTubeSet m` is TAKEN, not proved here.) -/
theorem bhw_step1_jost_perm_symmetry_of_euclidean_perm {m : ℕ}
    (T_ext : (Fin m → Fin 4 → ℂ) → ℂ)
    (P : (Fin m → Fin 4 → ℂ) → (Fin m → Fin 4 → ℂ))
    (ξ₀ : Fin m → Spacetime4) {r : ℝ} (hr : 0 < r)
    (hholo_diff : ∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ : Fin m → Fin 4 → ℂ),
      (∀ j μ, ‖ζ j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r) →
      DifferentiableAt ℂ
        (fun z : ℂ ↦ (T_ext (P (Function.update ζ j₀ (Function.update (ζ j₀) μ₀ z))) -
          T_ext (Function.update ζ j₀ (Function.update (ζ j₀) μ₀ z))))
        (ζ j₀ μ₀))
    (hjost_eq : ∀ ξ : Fin m → Spacetime4,
      (∀ j μ, |ξ j μ - ξ₀ j μ| < r) → T_ext (P (ofRealTuple m ξ)) = T_ext (ofRealTuple m ξ)) :
    ∀ ζ : Fin m → Fin 4 → ℂ, (∀ j μ, ‖ζ j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r) →
      T_ext (P ζ) = T_ext ζ := by
  intro ζ hζ
  have h0 := holo_eq_zero_on_polydisk_of_real_zero ξ₀ hr (fun w ↦ T_ext (P w) - T_ext w)
    hholo_diff (fun ξ hξ ↦ sub_eq_zero.mpr (hjost_eq ξ hξ)) ζ hζ
  exact sub_eq_zero.mp h0

private lemma integral_permEquivN_local (n : ℕ) (perm : Equiv.Perm (Fin n)) (g : SpacetimeN n → ℂ) :
    ∫ x : SpacetimeN n, g (permEquivN n perm x) = ∫ x : SpacetimeN n, g x := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm)
      (volume : Measure (SpacetimeN n)) volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure Spacetime4)) perm.symm
  have hfun : ∀ x : SpacetimeN n,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm x =
        permEquivN n perm x := by
    intro x
    funext k
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Spacetime4) perm.symm x (perm k)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have h := MeasurePreserving.integral_comp' hmp g
  simpa only [hfun] using h

/-- **STEP 2 OF 2-STEP BHW–JOST (`bhw_step2_wightman_spacelike_locality`):**
    - **TAKEN:** a boundary-value representation `hW_bdry` of the tempered distribution
      `W : TemperedDistribution (SpacetimeN (m + 1)) ℂ` as the `ε → 0⁺` limit of `T_ext` along
      `η ∈ ForwardCone4D`, together with integrability `hint_swap` and the `ε → 0⁺` vanishing
      `hswap_lim` of the swapped-minus-unswapped integrand on the spacelike-supported test `F`
      (supplied by a single-valued `L_+(ℂ)`-invariant continuation across the permuted extended tube).
    - **PROVED:** **EXACT `n`-POINT SPACELIKE LOCALITY** matching
      `GroundedYangMills4DCore.hWightman_locality` verbatim:
      `W (schwartzPermN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = W F` via measure-preserving
      coordinate permutation on `(ℝ⁴)^{m+1}` and uniqueness of `nhdsWithin 0 (Ioi 0)` limits. -/
theorem bhw_step2_wightman_spacelike_locality {m : ℕ}
    (W : TemperedDistribution (SpacetimeN (m + 1)) ℂ)
    (T_ext : (Fin m → Fin 4 → ℂ) → ℂ)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (hW_bdry : ∀ η' ∈ ForwardCone4D, ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T_ext (minkowskiTubeDiff m η' ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (W F)))
    (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hsupp : ∀ x : SpacetimeN (m + 1), F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0)
    (hswap_lim : Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
        Set.indicator {x : SpacetimeN (m + 1) | minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0}
          (fun y ↦ F y * (T_ext (minkowskiTubeDiff m η ε (y ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)) -
            T_ext (minkowskiTubeDiff m η ε y))) x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hint_swap : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Integrable (fun x : SpacetimeN (m + 1) ↦
        F x * T_ext (minkowskiTubeDiff m η ε (x ∘ Equiv.swap i ⟨i.1 + 1, hi⟩))) volume ∧
      Integrable (fun x : SpacetimeN (m + 1) ↦
        F x * T_ext (minkowskiTubeDiff m η ε x)) volume) :
    W (schwartzPermN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = W F := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
  have hchg : ∀ ε : ℝ,
      (∫ x : SpacetimeN (m + 1),
          schwartzPermN (m + 1) σ F x * T_ext (minkowskiTubeDiff m η ε x)) =
        ∫ x : SpacetimeN (m + 1),
          F x * T_ext (minkowskiTubeDiff m η ε (x ∘ σ)) := by
    intro ε
    rw [← integral_permEquivN_local (m + 1) σ
      (fun y : SpacetimeN (m + 1) ↦ F y * T_ext (minkowskiTubeDiff m η ε (y ∘ σ)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hσ2 : (permEquivN (m + 1) σ x) ∘ σ = x := by
      ext k μ; change x (σ (σ k)) μ = x k μ; simp [σ]
    change F (permEquivN (m + 1) σ x) * T_ext (minkowskiTubeDiff m η ε x) =
      F (permEquivN (m + 1) σ x) * T_ext (minkowskiTubeDiff m η ε ((permEquivN (m + 1) σ x) ∘ σ))
    rw [hσ2]
  have hlim_swap : Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
        F x * T_ext (minkowskiTubeDiff m η ε (x ∘ σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (W (schwartzPermN (m + 1) σ F))) := by
    simpa only [← hchg] using hW_bdry η hη (schwartzPermN (m + 1) σ F)
  have hlim_diff : Tendsto
      (fun ε : ℝ ↦ (∫ x : SpacetimeN (m + 1),
          F x * T_ext (minkowskiTubeDiff m η ε (x ∘ σ))) -
        (∫ x : SpacetimeN (m + 1),
          F x * T_ext (minkowskiTubeDiff m η ε x)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (W (schwartzPermN (m + 1) σ F) - W F)) :=
    hlim_swap.sub (hW_bdry η hη F)
  have hev_eq : (fun ε : ℝ ↦
      (∫ x : SpacetimeN (m + 1), F x * T_ext (minkowskiTubeDiff m η ε (x ∘ σ))) -
      (∫ x : SpacetimeN (m + 1), F x * T_ext (minkowskiTubeDiff m η ε x))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
        Set.indicator {x : SpacetimeN (m + 1) | minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0}
          (fun y ↦ F y * (T_ext (minkowskiTubeDiff m η ε (y ∘ σ)) -
            T_ext (minkowskiTubeDiff m η ε y))) x := by
    filter_upwards [hint_swap] with ε ⟨h1, h2⟩
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0
    · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
      ring
    · have hFx : F x = 0 := by
        by_contra hne
        exact hx (hsupp x hne)
      simp [Set.indicator, hx, hFx]
  have hlim0 : Tendsto
      (fun ε : ℝ ↦ (∫ x : SpacetimeN (m + 1),
          F x * T_ext (minkowskiTubeDiff m η ε (x ∘ σ))) -
        (∫ x : SpacetimeN (m + 1),
          F x * T_ext (minkowskiTubeDiff m η ε x)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    hswap_lim.congr' hev_eq.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_diff hlim0)

/-- **2-Point Spacelike Locality Directly From `-I_4 ∈ L_+(ℂ)`
    (`bhw_two_point_spacelike_locality_of_complexLorentz`):**
    - **TAKEN:** a single-valued `L_+(ℂ)`-invariant function `T_ext` on `ExtendedTubeSet 1` (`hinv`).
    - **PROVED:** for EVERY spacelike pair `minkowskiSq4 (x 0 - x 1) < 0`,
      `T_ext (ofRealTuple 1 ![x 0 - x 1]) = T_ext (ofRealTuple 1 ![x 1 - x 0])` unconditionally via
      `real_mem_extendedTube_iff_isRealJostTuple` and `complexLorentzNegOne = -I_4 ∈ L_+(ℂ)`! -/
theorem bhw_two_point_spacelike_locality_of_complexLorentz
    (T_ext : (Fin 1 → Fin 4 → ℂ) → ℂ)
    (hinv : ∀ (Λ : ComplexLorentz4) (ζ : Fin 1 → Fin 4 → ℂ),
      ζ ∈ ExtendedTubeSet 1 → T_ext (complexLorentzAct 1 Λ ζ) = T_ext ζ)
    (x : SpacetimeN 2) (hspace : minkowskiSq4 (x 0 - x 1) < 0) :
    T_ext (ofRealTuple 1 (fun _ ↦ x 0 - x 1)) = T_ext (ofRealTuple 1 (fun _ ↦ x 1 - x 0)) := by
  have hjost : IsRealJostTuple 1 (fun _ ↦ x 1 - x 0) := by
    intro c hc_nn ⟨j, hj_pos⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    rw [Fin.sum_univ_one]
    have hsq : minkowskiSq4 (c 0 • (x 1 - x 0)) = (c 0) ^ 2 * minkowskiSq4 (x 0 - x 1) := by
      simp [minkowskiSq4]; ring
    rw [hsq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hj_pos) hspace
  have hpct := jost_pct_reversal_symmetry T_ext hinv (fun _ ↦ x 1 - x 0) hjost
  have hneg : (fun _ : Fin 1 ↦ -(x 1 - x 0)) = (fun _ : Fin 1 ↦ x 0 - x 1) := by
    funext _; abel
  rwa [hneg] at hpct


/-! ### Subsection 5b. Three Two-Sided Controls for `BP-W3` (Non-Local, Wrong-Signature, & Timelike Refusals) -/

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext fun x ↦ Real.tanh_eq_sinh_div_cosh x
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_tanh_diff1 :
    Continuous (fun x : SpacetimeN 2 ↦ Real.tanh (x 0 1 - x 1 1)) := by
  have h0 : Continuous (fun x : SpacetimeN 2 ↦ x 0 1) :=
    (continuous_apply (1 : Fin 4)).comp (continuous_apply (0 : Fin 2))
  have h1 : Continuous (fun x : SpacetimeN 2 ↦ x 1 1) :=
    (continuous_apply (1 : Fin 4)).comp (continuous_apply (1 : Fin 2))
  exact continuous_real_tanh.comp (h0.sub h1)

private lemma abs_real_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x), Real.abs_sinh]
  exact (div_le_one (Real.cosh_pos x)).mpr (le_of_lt (by rw [← Real.cosh_abs]; exact Real.sinh_lt_cosh |x|))

private def tanhAntisymLin : SchwartzMap (SpacetimeN 2) ℂ →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN 2, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)
  map_add' F G := by
    have hint : ∀ H : SchwartzMap (SpacetimeN 2) ℂ,
        Integrable (fun x : SpacetimeN 2 ↦ H x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) volume := fun H ↦ by
      refine (H.integrable (μ := volume)).norm.mono'
        (H.continuous.mul (Complex.continuous_ofReal.comp continuous_tanh_diff1)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_real_tanh_le_one _)
    have heq : (fun x : SpacetimeN 2 ↦ (F + G) x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) =
        fun x ↦ F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ) + G x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ) := by
      funext x; change (F x + G x) * _ = _; ring
    rw [heq, integral_add (hint F) (hint G)]
  map_smul' c F := by
    have heq : (fun x : SpacetimeN 2 ↦ (c • F) x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) =
        fun x ↦ c * (F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) := by
      funext x; change (c * F x) * _ = _; ring
    rw [heq, integral_const_mul]; rfl

/-- **Two-Sided Control 1 (`nonlocal_antisymmetric_refutes_spacelike_locality`):**
    The explicit translation-invariant antisymmetric 2-point `TemperedDistribution (SpacetimeN 2) ℂ`
    `T_asym(F) = ∫ x, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)` is bounded, shift-invariant,
    and **STRICTLY REFUTES `hWightman_locality`** on an explicit spacelike Schwartz test function! -/
def tanhAntisymTempered : TemperedDistribution (SpacetimeN 2) ℂ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (SpacetimeN 2) ℂ) ℂ
    ⟨tanhAntisymLin, by
      have hc : Continuous (fun F : SchwartzMap (SpacetimeN 2) ℂ ↦
          ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN 2)) F‖) :=
        (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN 2))).continuous.norm
      have hlim : Tendsto (fun F : SchwartzMap (SpacetimeN 2) ℂ ↦
          ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN 2)) F‖) (𝓝 0) (𝓝 0) := by
        have h := hc.tendsto 0
        rw [map_zero, norm_zero] at h
        exact h
      have h0 : ContinuousAt tanhAntisymLin 0 := by
        unfold ContinuousAt
        rw [map_zero]
        refine squeeze_zero_norm (fun F ↦ ?_) hlim
        rw [SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp_one]
        change ‖∫ x : SpacetimeN 2, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)‖ ≤
          ∫ x : SpacetimeN 2, ‖F x‖
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (F.integrable (μ := volume)).norm (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_real_tanh_le_one _)
      exact continuous_of_continuousAt_zero tanhAntisymLin h0⟩

theorem nonlocal_antisymmetric_refutes_spacelike_locality :
    (∀ (a : Spacetime4) (F : SchwartzMap (SpacetimeN 2) ℂ),
      tanhAntisymTempered (schwartzShiftN 2 a F) = tanhAntisymTempered F) ∧
    ¬ (∀ F : SchwartzMap (SpacetimeN 2) ℂ,
      (∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x 0 - x 1) < 0) →
      tanhAntisymTempered (schwartzPermN 2 (Equiv.swap (0 : Fin 2) 1) F) = tanhAntisymTempered F) := by
  refine ⟨fun a F ↦ ?_, fun hloc ↦ ?_⟩
  · change (∫ x : SpacetimeN 2, F (x - fun _ ↦ a) * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) =
      ∫ x : SpacetimeN 2, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)
    have hchg := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN 2)))
      (fun y : SpacetimeN 2 ↦ F y * ((Real.tanh (y 0 1 - y 1 1) : ℝ) : ℂ)) (fun _ : Fin 2 ↦ a)
    rw [← hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have e : (x - fun _ : Fin 2 ↦ a) 0 1 - (x - fun _ : Fin 2 ↦ a) 1 1 = x 0 1 - x 1 1 := by
      simp [Pi.sub_apply]
    rw [e]
  · -- Explicit spacelike product bump centered at `p = ![0, 4, 0, 0]`, `q = ![0, 0, 0, 0]` of radius `1/2`
    let p : Spacetime4 := ![0, 4, 0, 0]
    let q : Spacetime4 := ![0, 0, 0, 0]
    have hr : (0 : ℝ) < 1 / 2 := by norm_num
    let fp := cubeBump4D (1 / 2) hr p
    let fq := cubeBump4D (1 / 2) hr q
    have hR : (0 : ℝ) < 6 := by norm_num
    have hbdd : ∀ k : Fin 2, ∀ v : Spacetime4, (![fp, fq] k) v ≠ 0 → euclidNormSq4 v ≤ 6 ^ 2 := by
      intro k v hv
      fin_cases k
      · have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        have h1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
        have h2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
        have h3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
        unfold euclidNormSq4; rw [Fin.sum_univ_four]; nlinarith
      · have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        have h1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
        have h2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
        have h3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
        simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
        unfold euclidNormSq4; rw [Fin.sum_univ_four]; nlinarith
    let F : SchwartzMap (SpacetimeN 2) ℂ := schwartzProdOfCpt 2 6 ![fp, fq] hR hbdd
    have hF_space : ∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x 0 - x 1) < 0 := by
      intro x hx
      rw [show F x = fp (x 0) * fq (x 1) by
        dsimp [F]; rw [Fin.prod_univ_two]; rfl] at hx
      have hfp : fp (x 0) ≠ 0 := left_ne_zero_of_mul hx
      have hfq : fq (x 1) ≠ 0 := right_ne_zero_of_mul hx
      have hp0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 0)
      have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 1)
      have hq0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 0)
      have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 1)
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hq0 hq1
      unfold minkowskiSq4
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (x 0 2 - x 1 2), sq_nonneg (x 0 3 - x 1 3)]
    have heq := hloc F hF_space
    -- Swapping points negates `tanhAntisymTempered`, forcing `tanhAntisymTempered F = 0`!
    have hneg : tanhAntisymTempered (schwartzPermN 2 (Equiv.swap (0 : Fin 2) 1) F) =
        -tanhAntisymTempered F := by
      change (∫ x : SpacetimeN 2, F (permEquivN 2 (Equiv.swap (0 : Fin 2) 1) x) *
          ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) =
        -(∫ x : SpacetimeN 2, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ))
      rw [← integral_neg,
        ← integral_permEquivN_local 2 (Equiv.swap (0 : Fin 2) 1)
          (fun y : SpacetimeN 2 ↦ -(F y * ((Real.tanh (y 0 1 - y 1 1) : ℝ) : ℂ)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have ht : Real.tanh (x 0 1 - x 1 1) =
          -Real.tanh ((permEquivN 2 (Equiv.swap (0 : Fin 2) 1) x) 0 1 -
            (permEquivN 2 (Equiv.swap (0 : Fin 2) 1) x) 1 1) := by
        have e : (permEquivN 2 (Equiv.swap (0 : Fin 2) 1) x) 0 1 -
            (permEquivN 2 (Equiv.swap (0 : Fin 2) 1) x) 1 1 = -(x 0 1 - x 1 1) := by
          simp [permEquivN]
        rw [e, Real.tanh_neg, neg_neg]
      change F (permEquivN 2 (Equiv.swap 0 1) x) * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ) = _
      rw [ht]; push_cast; ring
    have hzero : (tanhAntisymTempered F).re = 0 := by
      have h2 : tanhAntisymTempered F = 0 := by
        rw [hneg] at heq
        have hmul : (2 : ℂ) * tanhAntisymTempered F = 0 := by linear_combination -heq
        exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
      rw [h2, Complex.zero_re]
    -- Yet `(tanhAntisymTempered F).re > 0` because `F ≥ 0`, `F ![p, q] > 0`, and `tanh (x 0 1 - x 1 1) > 0` on `supp F`!
    let w : SpacetimeN 2 → ℝ := fun x ↦ (fp (x 0)).re * (fq (x 1)).re * Real.tanh (x 0 1 - x 1 1)
    have hF_re : ∀ x : SpacetimeN 2,
        F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ) = ((w x : ℝ) : ℂ) := by
      intro x
      have hp_eq : fp (x 0) = ((fp (x 0)).re : ℂ) := Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr p (x 0))
      have hq_eq : fq (x 1) = ((fq (x 1)).re : ℂ) := Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr q (x 1))
      have hFx : F x = fp (x 0) * fq (x 1) := by
        dsimp [F]; rw [Fin.prod_univ_two]; rfl
      rw [hFx, hp_eq, hq_eq]; dsimp [w]; push_cast; rfl
    have hw_int : Integrable w volume := by
      have hF_int : Integrable (fun x : SpacetimeN 2 ↦ F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)) volume := by
        refine (F.integrable (μ := volume)).norm.mono'
          (F.continuous.mul (Complex.continuous_ofReal.comp continuous_tanh_diff1)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (abs_real_tanh_le_one _)
      refine (Complex.reCLM.integrable_comp hF_int).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      change (F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)).re = w x
      rw [hF_re, Complex.ofReal_re]
    have hre_eq : (tanhAntisymTempered F).re = ∫ x : SpacetimeN 2, w x := by
      change (∫ x : SpacetimeN 2, F x * ((Real.tanh (x 0 1 - x 1 1) : ℝ) : ℂ)).re = _
      simp_rw [hF_re]
      have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hw_int)
      simpa using h.symm
    have hw_nn : ∀ x : SpacetimeN 2, 0 ≤ w x := by
      intro x
      dsimp [w]
      by_cases hfp0 : fp (x 0) = 0
      · simp [hfp0]
      · by_cases hfq0 : fq (x 1) = 0
        · simp [hfq0]
        · have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp0 1)
          have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq0 1)
          simp only [p, q, Matrix.cons_val_one, Matrix.cons_val_zero] at hp1 hq1
          have hdiff_pos : 0 < x 0 1 - x 1 1 := by linarith
          have ht_pos : 0 < Real.tanh (x 0 1 - x 1 1) := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_pos (Real.sinh_pos_iff.mpr hdiff_pos) (Real.cosh_pos _)
          exact mul_nonneg (mul_nonneg (cubeBump4D_re_nonneg (1 / 2) hr p (x 0))
            (cubeBump4D_re_nonneg (1 / 2) hr q (x 1))) ht_pos.le
    have hw_pos : 0 < ∫ x : SpacetimeN 2, w x := by
      refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := ![p, q])
        ((((Complex.continuous_re.comp fp.continuous).comp (continuous_apply (0 : Fin 2))).mul
          ((Complex.continuous_re.comp fq.continuous).comp (continuous_apply (1 : Fin 2)))).mul
          continuous_tanh_diff1)
        hw_int hw_nn ?_
      dsimp [w]
      have h1 : 0 < (fp p).re := cubeBump4D_re_center_pos (1 / 2) hr p
      have h2 : 0 < (fq q).re := cubeBump4D_re_center_pos (1 / 2) hr q
      have h3 : 0 < Real.tanh (p 1 - q 1) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr (by simp [p, q])) (Real.cosh_pos _)
      exact (mul_pos (mul_pos h1 h2) h3).ne'
    linarith [hre_eq, hzero, hw_pos]

/-- **Two-Sided Control 2 (`wrong_signature_euclidean_has_no_spacelike_jost_cone`):**
    Under Euclidean `(+ + + +)` signature `euclidNormSq4`, NO real vector has negative norm-square
    (`∀ v, ¬ euclidNormSq4 v < 0`), and the complex Lorentz boost `complexBoost01 (-I * (π / 2))`
    strictly breaks the Euclidean quadratic form (`euclidSq4C` maps `![1, 0, 0, 0]` from `+1` to `-1`)! -/
theorem wrong_signature_euclidean_has_no_spacelike_jost_cone :
    (∀ v : Spacetime4, ¬ euclidNormSq4 v < 0) ∧
    (let B := complexBoost01 (-Complex.I * ((Real.pi : ℂ) / 2))
     let e₀ : Fin 4 → ℂ := ![1, 0, 0, 0]
     let euclidSqC : (Fin 4 → ℂ) → ℂ := fun w ↦ (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2
     euclidSqC (B.mat.mulVec e₀) ≠ euclidSqC e₀) := by
  refine ⟨fun v hv ↦ not_lt.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv, ?_⟩
  dsimp only
  have hcosh : Complex.cosh (Complex.I * ((Real.pi : ℂ) / 2)) = 0 := by
    have e : Complex.I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.cosh_mul_I]
    exact_mod_cast Real.cos_pi_div_two
  have hsinh : Complex.sinh (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    have e : Complex.I * ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.sinh_mul_I]
    have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by exact_mod_cast Real.sin_pi_div_two
    rw [hs, one_mul]
  have hmul : (complexBoost01 (-Complex.I * ((Real.pi : ℂ) / 2))).mat.mulVec ![1, 0, 0, 0] =
      ![0, -Complex.I, 0, 0] := by
    ext μ; fin_cases μ <;>
      simp [complexBoost01, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hcosh, hsinh]
  rw [hmul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ne_eq]
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  norm_num at hre

/-- **Two-Sided Control 3 (`timelike_point_not_realJost_and_not_extendedTube`):**
    The explicit timelike 1-tuple `ξ = fun _ ↦ ![1, 0, 0, 0]` is NEITHER a real Jost tuple NOR a
    member of `ExtendedTubeSet 1`! -/
theorem timelike_point_not_realJost_and_not_extendedTube :
    let ξ : Fin 1 → Spacetime4 := fun _ ↦ ![1, 0, 0, 0]
    ¬ IsRealJostTuple 1 ξ ∧ ofRealTuple 1 ξ ∉ ExtendedTubeSet 1 := by
  intro ξ
  have hnot : ¬ IsRealJostTuple 1 ξ := by
    intro h
    have hlt := h (fun _ ↦ 1) (fun _ ↦ zero_le_one) ⟨0, one_pos⟩
    simp only [Fin.sum_univ_one, one_smul, ξ, minkowskiSq4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hlt
    norm_num at hlt
  exact ⟨hnot, fun hmem ↦ hnot ((real_mem_extendedTube_iff_isRealJostTuple 1 ξ).mp hmem)⟩

end

end Aperanton.OSReconstructionAndJost4D

#print axioms Aperanton.OSReconstructionAndJost4D.core_satisfies_os_linear_growth
#print axioms Aperanton.OSReconstructionAndJost4D.offDiagLimitLaws_satisfies_os_linear_growth
#print axioms Aperanton.OSReconstructionAndJost4D.stepI3_unique_limit_satisfies_os_linear_growth
#print axioms Aperanton.OSReconstructionAndJost4D.os_BP_W1_cone_kernel_tempered_weld
#print axioms Aperanton.OSReconstructionAndJost4D.integrableOn_cexp_neg_mul_Ici
#print axioms Aperanton.OSReconstructionAndJost4D.integrable_cexp_neg_I_mul
#print axioms Aperanton.OSReconstructionAndJost4D.projPerp_orth_and_pythagoras
#print axioms Aperanton.OSReconstructionAndJost4D.continuousOn_laplace_integral_closed_rhp
#print axioms Aperanton.OSReconstructionAndJost4D.differentiableOn_laplace_integral_open_rhp
#print axioms Aperanton.OSReconstructionAndJost4D.laplaceContinuation_holomorphic_and_continuous
#print axioms Aperanton.OSReconstructionAndJost4D.fourier_measure_posDef
#print axioms Aperanton.OSReconstructionAndJost4D.unitary_rep_continuous_of_dense_span
#print axioms Aperanton.OSReconstructionAndJost4D.continuous_schwartzLorentzN
#print axioms Aperanton.OSReconstructionAndJost4D.core_U_poincare_strong_continuous
#print axioms Aperanton.OSReconstructionAndJost4D.os_BP_E2_poincare_unitary_weld
#print axioms Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp_wellDefined
#print axioms Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp_apply_prod
#print axioms Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp_covariant_domain
#print axioms Aperanton.OSReconstructionAndJost4D.fiberFourMomentumGen_stone_hermitian_cone_and_boost_weld
#print axioms Aperanton.OSReconstructionAndJost4D.Ico_zero_eq_iUnion_Icc
#print axioms Aperanton.OSReconstructionAndJost4D.laplace_subgap_mass_forces_atTop_blowup
#print axioms Aperanton.OSReconstructionAndJost4D.dirac_half_gap_refutes_exp_decay
#print axioms Aperanton.OSReconstructionAndJost4D.dirac_zero_excited_refutes_exp_decay
#print axioms Aperanton.OSReconstructionAndJost4D.negative_energy_blind_to_Ici_zero
#print axioms Aperanton.OSReconstructionAndJost4D.laplace_exp_decay_spectral_gap_support
#print axioms Aperanton.OSReconstructionAndJost4D.hilbert_semigroup_to_positive_energy_spectral_gap
#print axioms Aperanton.OSReconstructionAndJost4D.osData_semigroup_gap_spectral_support
#print axioms Aperanton.OSReconstructionAndJost4D.euclideanDatum_hasMassGap_spectral_support
#print axioms Aperanton.OSReconstructionAndJost4D.osRealTime_hilbert_spectral_gap_weld
#print axioms Aperanton.OSReconstructionAndJost4D.twoStateMassiveOSData_nonvacuous_fourier_laplace_witness
#print axioms Aperanton.OSReconstructionAndJost4D.ultralocalTwoStateDatum_hasMassGap_spectral_weld
#print axioms Aperanton.OSReconstructionAndJost4D.os_BP_E5_E6_vacuum_unique_and_cluster_weld
#print axioms Aperanton.OSReconstructionAndJost4D.one_sub_gaussSinc_le
#print axioms Aperanton.OSReconstructionAndJost4D.equalTime_exponential_cluster_of_spectral_gap_and_locality
#print axioms Aperanton.OSReconstructionAndJost4D.core_equalTime_exponential_cluster
#print axioms Aperanton.OSReconstructionAndJost4D.analyticAt_fieldMean
#print axioms Aperanton.OSReconstructionAndJost4D.analyticAt_fieldVar
#print axioms Aperanton.OSReconstructionAndJost4D.analyticAt_latVar
#print axioms Aperanton.OSReconstructionAndJost4D.analyticAt_latVar_plaqCubeCellField
#print axioms Aperanton.OSReconstructionAndJost4D.analyticAt_latVar_plaqCellField
#print axioms Aperanton.OSReconstructionAndJost4D.isolated_zeros_of_analytic_ne_zero
#print axioms Aperanton.OSReconstructionAndJost4D.finite_zeros_Icc_of_analytic
#print axioms Aperanton.OSReconstructionAndJost4D.simpleLie_finite_zeros_cube_latVar_Icc
#print axioms Aperanton.OSReconstructionAndJost4D.exists_open_subinterval_pos_of_analytic
#print axioms Aperanton.OSReconstructionAndJost4D.strictLastColdOf_properties
#print axioms Aperanton.OSReconstructionAndJost4D.simpleLie_open_subinterval_near_strictLastColdOf
#print axioms Aperanton.OSReconstructionAndJost4D.simpleLie_open_subinterval_in_cold_window
#print axioms Aperanton.OSReconstructionAndJost4D.simpleLie_open_subinterval_across_lastColdOf_doubled
#print axioms Aperanton.OSReconstructionAndJost4D.grazing_polynomial_sSup_le_vs_lt
#print axioms Aperanton.OSReconstructionAndJost4D.const_field_latVar_zero
#print axioms Aperanton.OSReconstructionAndJost4D.abelian_circle_analytic_finite_zeros_cube_latVar
#print axioms Aperanton.OSReconstructionAndJost4D.complexLorentzNegOne_path_connected
#print axioms Aperanton.OSReconstructionAndJost4D.real_mem_extendedTube_iff_isRealJostTuple
#print axioms Aperanton.OSReconstructionAndJost4D.isOpen_realJostTuple
#print axioms Aperanton.OSReconstructionAndJost4D.holo_eq_zero_on_polydisk_of_real_zero
#print axioms Aperanton.OSReconstructionAndJost4D.jost_pct_reversal_symmetry
#print axioms Aperanton.OSReconstructionAndJost4D.bhw_step1_jost_perm_symmetry_of_euclidean_perm
#print axioms Aperanton.OSReconstructionAndJost4D.bhw_step2_wightman_spacelike_locality
#print axioms Aperanton.OSReconstructionAndJost4D.bhw_two_point_spacelike_locality_of_complexLorentz
#print axioms Aperanton.OSReconstructionAndJost4D.nonlocal_antisymmetric_refutes_spacelike_locality
#print axioms Aperanton.OSReconstructionAndJost4D.wrong_signature_euclidean_has_no_spacelike_jost_cone
#print axioms Aperanton.OSReconstructionAndJost4D.timelike_point_not_realJost_and_not_extendedTube
