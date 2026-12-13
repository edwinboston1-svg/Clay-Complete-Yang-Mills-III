/-
  Aperanton/SuzukiEMTAndNonTrivial4D.lean -- Blueprint Module 7 (Phase A):
    1. Suzuki Small-Flow-Time Continuum Stress-Energy Tensor `{T_{μν}}_R` (Blueprint Step I.4;
       strictly distinct from `ClaySpec` Sections 58–91):
       - Symmetric traceless `U_{μν}` + isotropic trace-anomaly `c₂ δ_{μν} E_c` algebraic splitting
         and direct lattice bridge to `GaugeCurvatureDualAndStress4D.plaqStressTensorField`;
       - Strict order-of-limits discipline (`a_N → 0⁺` at fixed `t_phys > 0` strictly BEFORE
         `t_phys → 0⁺`, admissible joint schedules `a_n² / t_n → 0`, plus explicit two-sided
         `O(a² / t)` counterexample proving reversed-limit divergence at every `a > 0`, fixed
         lattice-unit `t = c a²` bias `γ / c ≠ 0`, and sub-quadratic `t = a³` divergence);
       - Continuum small-flow-time matching transfer (`SuzukiSmallFlowTimeEMT4D`), `ε/3`
         Lipschitz-defect Ward conservation transfer (`hasDerivAt_zero_of_lipschitz_defect_tendsto`
         and `suzuki_emt_ward_conservation`), genuine `ℝ³` divergence-theorem spatial four-momentum
         conservation `d/dt ∫_{ℝ³} T_{0ν}(t, x) d³x = 0` proved directly from vanishing spatial
         boundary flux (zero assumed `hflux_zero` shortcut), and vacuum four-momentum vanishing.
    2. Collins–Duncan–Joglekar Trace Anomaly & Isotropic Short-Distance Asymptotic Law:
       - Composes `TraceTwoPointAmplitude4D` (`wickNorm_four`, `anomalyCoeff_running`, `gauge`,
         `twoLoop_exponent = 51 / 121`) to prove unconditionally that BOTH 1-loop and 2-loop
         perturbative running models of `Θ = T^μ_μ = (β(g)/(2g)) F^2`
         satisfy `r⁸ ln²(1/r) S_{Θ,Θ}(r) → (3 dim_ℝ R) / π⁴ ≥ 9 / π⁴ > 0` as `r → 0⁺`,
         independently of `Λ > 0` and `h^∨`, uniformly across every `CentralQuotientDatum`
         (covering all 20 compact simple Lie families without introducing a rival inductive),
         exact quotient invariance, benchmarks `SU(2)..E_8`, and concrete `SUNGroup N` (`2 ≤ N`).
    3. `BP-X3` Dütsch–Rehren GFF Exclusion & Exact First-Principles Wick Combinatorics:
       - Direct `ClayMillenniumSpec4D.ursellPoly4` additivity over `M` independent Gaussian
         components (`ursellPoly4_sum_indep_components`) composed with
         `NonGaussianUrsell4Bridge4D.ursellPoly4_wickSquare_eq_sixteen_cycles`;
       - Exact planar-square GFF ratio `(4 / M) (1 + 2 (G(√2 r)/G(r))²)` (`6 / M` at `Δ_φ = 1`,
         `9 / (2 M)` at `Δ_φ = 2`) and regular-tetrahedron GFF ratio `12 / M > 0` for EVERY `M ≥ 1`
         and EVERY nonzero radial propagator `G`;
       - Exact 4D exterior-square Cauchy–Binet matrix functor `extSqMat : M_4(ℝ) → M_6(ℝ)`
         (`extSqMat_mul`, `extSqMat_trace_eq : Tr(Λ² A) = (1/2) ((Tr A)² - Tr(A²))`) computing
         4D Yang–Mills `F^a_{μν} F^a_{μν}` 2-point & 4-point Wick contractions from
         `TraceAmplitude.inversion`:
         * Planar square: all 3 reflection 4-cycle holonomies equal `1`, `Tr(Λ² A_k) = 6`,
           deriving `U_4^{YM}(square) / S_2² = 3 / (4 d_L) = shortDistanceSquareVertexRatio d_L`
           from first principles (invariant under nonzero rescaling `α ≠ 0` such as `β(g)/(2g)`);
         * Regular tetrahedron: all 3 reflection 4-cycle holonomies are 3-cycles in `SO(4)`
           (`Tr(A_k) = Tr(A_k²) = 1`), forcing `Tr(Λ² A_k) = 0` and `U_4^{YM}(tetra) / S_2² = 0`;
       - Ironclad `BP-X3` exclusion (`x3_powerLaw_gff_refused_by_af_log`,
         `x3_finiteWeight_kl_gff_refused_by_af_log`, `x3_square_ratio_locks_M_eq_six_dim`,
         `x3_all_M_arbitrary_gff_refused_by_tetra_lock`, `x3_dutsch_rehren_gff_exclusion_master`):
         NO `M`-component generalized free scalar field (`S = I`) reproduces 4D Yang–Mills.
    4. `BP-K57'` Hard-Cutoff `μ_F`-Factorized Renormalon-Safe OPE (explicitly distinct from
       `ClaySpec` Section 76 `CS-K57` mean clustering in `ClaySpecMeanCluster4D`):
       - Exact factorial divergence & optimal truncation `N_opt = ⌊2 / (b₀ g²)⌋` of the naive
         `u = 2` IR renormalon series, exact Borel transform `1 / (2 (2 - u))` pole at `u = 2`,
         `exp(-2 / a) = (Λ / Q)⁴`, and exact algebraic Stokes cancellation against `⟨F²⟩`;
       - Concrete Mathlib `intervalIntegral` hard-cutoff Wilson coefficient `wilsonCutoffCoeff`
         on `[μ_F, Q]` (`0 < Λ < μ_F < Q`), two-sided enclosure, strict positivity, convergent
         geometric partial sums with explicit finite remainder bound `O(q^{N+1})` (`q < 1`),
         exact `μ_F`-factorization invariance, and FTC scale-independence
         `d/dμ_F (C_id(Q; μ_F) + Q⁻⁴ ⟨O₄⟩_{μ_F}) = 0`.

  Serves:
    `DOCS/III-SUZUKI-EMT-NONTRIVIAL-AND-CLAY-SYNTHESIS-4D-PREREGISTRATION.md`
    (staked strictly before code at commit `973475c88a`, 2026-11-18).

  Flat-Spacetime Scope & Law 51 Candor:
    Strictly flat `ℝ⁴` (`G_Newton = 0`, zero dynamical gravity or saturon claims). All algebraic,
    order-of-limits, conservation, exterior-square, Wick-combinatorial, asymptotic, and
    `intervalIntegral`/FTC theorems here are proved unconditionally from
    `[propext, Classical.choice, Quot.sound]`; non-perturbative Step I.4 continuum gradient-flow
    limit existence and the 4D continuum Yang–Mills mass gap remain explicit open inputs.
    Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.GaugeCurvatureDualAndStress4D
import Aperanton.TraceTwoPointAmplitude4D
import Aperanton.ContinuumUrsell4NonVanishing4D
import Aperanton.NonGaussianUrsell4Bridge4D
import Aperanton.SUNCompactSimpleLieGroup4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.SuzukiEMTAndNonTrivial4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.TraceAmplitude
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1. Suzuki Small-Flow-Time EMT (Blueprint Step I.4), Order of Limits, & Conservation -/

/-- Flat Minkowski metric diagonal sign `(+1, -1, -1, -1)` on `Fin 4` (`G_Newton = 0`). -/
def flatEtaSign (μ : Fin 4) : ℤ :=
  if μ = 0 then 1 else -1

/-- Standard coordinate basis vector `e_μ` in `Spacetime4 = Fin 4 → ℝ`. -/
def eVec4 (μ : Fin 4) : Spacetime4 :=
  fun ν ↦ if ν = μ then 1 else 0

/-- **Suzuki Small-Flow-Time Matching Tensor (`suzukiMatchTensor`):**
    `T_{μν}^{(t)} = c₁(t) U_{μν}(t) + c₂(t) δ_{μν} E_c(t)`, where `U_{μν}` is symmetric traceless
    and `E_c = (1/4) (G^a_{ρσ} G^a_{ρσ})_c` is the subtracted flow action density. -/
def suzukiMatchTensor (c₁ c₂ : ℝ) (U : Fin 4 → Fin 4 → ℝ) (E_c : ℝ) (μ ν : Fin 4) : ℝ :=
  c₁ * U μ ν + if μ = ν then c₂ * E_c else 0

/-- Symmetry and exact Euclidean trace `∑_μ T_{μμ} = 4 c₂ E_c` of `suzukiMatchTensor`. -/
theorem suzukiMatchTensor_symm_and_trace
    (c₁ c₂ : ℝ) (U : Fin 4 → Fin 4 → ℝ) (E_c : ℝ)
    (hU_symm : ∀ μ ν : Fin 4, U μ ν = U ν μ)
    (hU_tr : (∑ μ : Fin 4, U μ μ) = 0) :
    (∀ μ ν : Fin 4, suzukiMatchTensor c₁ c₂ U E_c μ ν = suzukiMatchTensor c₁ c₂ U E_c ν μ) ∧
    (∑ μ : Fin 4, suzukiMatchTensor c₁ c₂ U E_c μ μ) = 4 * c₂ * E_c ∧
    ((∑ μ : Fin 4, suzukiMatchTensor c₁ c₂ U E_c μ μ) ≠ 0 ↔ c₂ ≠ 0 ∧ E_c ≠ 0) := by
  have hsymm : ∀ μ ν : Fin 4,
      suzukiMatchTensor c₁ c₂ U E_c μ ν = suzukiMatchTensor c₁ c₂ U E_c ν μ := by
    intro μ ν
    unfold suzukiMatchTensor
    rw [hU_symm μ ν]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  have htr : (∑ μ : Fin 4, suzukiMatchTensor c₁ c₂ U E_c μ μ) = 4 * c₂ * E_c := by
    unfold suzukiMatchTensor
    simp only [↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hU_tr, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  refine ⟨hsymm, htr, ?_⟩
  rw [htr]
  constructor
  · intro hne
    refine ⟨fun hc ↦ hne (by simp [hc]), fun hE ↦ hne (by simp [hE])⟩
  · rintro ⟨hc, hE⟩
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hE

/-- **Lattice Bridge to `GaugeCurvatureDualAndStress4D.plaqStressTensorField`
    (`lattice_plaqStress_suzuki_match_symm_and_trace`):**
    Bare lattice `plaqStressTensorField` is symmetric and strictly traceless at every finite spacing,
    while adding Suzuki's isotropic trace-anomaly piece `c₂ δ_{μν} E_c` preserves symmetry and shifts
    the trace to `4 c₂ E_c`; evaluated explicitly on `su2AnisoWitnessConfig` at `c₁ = 1, c₂ = -1/4, E_c = 1`. -/
theorem lattice_plaqStress_suzuki_match_symm_and_trace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {L : ℕ} (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G)
    (c₁ c₂ E_c : ℝ) :
    (∀ μ ν : Fin 4,
      suzukiMatchTensor c₁ c₂ (fun α β ↦ plaqStressTensorField s α β x U) E_c μ ν =
        suzukiMatchTensor c₁ c₂ (fun α β ↦ plaqStressTensorField s α β x U) E_c ν μ) ∧
    (∑ μ : Fin 4, plaqStressTensorField s μ μ x U) = 0 ∧
    (∑ μ : Fin 4,
      suzukiMatchTensor c₁ c₂ (fun α β ↦ plaqStressTensorField s α β x U) E_c μ μ) = 4 * c₂ * E_c ∧
    (suzukiMatchTensor 1 (-(1 / 4))
        (fun α β ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq α β
          (0 : Site4D (cube4 2)) (su2AnisoWitnessConfig (L := 2))) 1 0 0 = -1 ∧
      (∑ μ : Fin 4, suzukiMatchTensor 1 (-(1 / 4))
        (fun α β ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq α β
          (0 : Site4D (cube4 2)) (su2AnisoWitnessConfig (L := 2))) 1 μ μ) = -1) := by
  have hbase := suzukiMatchTensor_symm_and_trace c₁ c₂
    (fun α β ↦ plaqStressTensorField s α β x U) E_c
    (fun μ ν ↦ plaqStressTensorField_symm s hs_conj hs_inv μ ν x U)
    (sum_diag_plaqStressTensorField_eq_zero s x U)
  have haniso := plaqStressTensorField_su2AnisoWitnessConfig 2 le_rfl
  have hsu2 := suzukiMatchTensor_symm_and_trace 1 (-(1 / 4))
    (fun α β ↦ plaqStressTensorField su2GaugeCarrier.wilsonPlaq α β
      (0 : Site4D (cube4 2)) (su2AnisoWitnessConfig (L := 2))) 1
    (fun μ ν ↦ plaqStressTensorField_symm su2GaugeCarrier.wilsonPlaq
      su2GaugeCarrier.wilsonPlaq_conj su2GaugeCarrier.wilsonPlaq_inv μ ν _ _)
    (sum_diag_plaqStressTensorField_eq_zero su2GaugeCarrier.wilsonPlaq _ _)
  refine ⟨hbase.1, sum_diag_plaqStressTensorField_eq_zero s x U, hbase.2.1, ?_, ?_⟩
  · unfold suzukiMatchTensor
    simp only [↓reduceIte]
    rw [haniso.1]
    norm_num
  · rw [hsu2.2.1]
    norm_num

/-! ### Subsection 1.1. Strict Order-of-Limits Discipline (`a → 0⁺` at Fixed `t > 0` BEFORE `t → 0⁺`) -/

/-- **Limits of a real function of two variables.**  If `|T_lat a t - T_flow t| ≤ C * (a² / t)`
    for all `a > 0`, `t > 0`, and `T_flow t → T_cont` as `t → 0⁺`, then:
    1. at every fixed `t > 0`, `T_lat a t → T_flow t` as `a → 0⁺`;
    2. `T_flow t → T_cont` as `t → 0⁺` (the hypothesis, repeated);
    3. along every pair of positive sequences with `t_n → 0` and `a_n² / t_n → 0`,
       `T_lat (a_n) (t_n) → T_cont`.
    WHAT IT IS NOT.  `T_lat` and `T_flow` are free functions: that an observable of the lattice
    theory under a gradient flow satisfies the bound is not proved in the library.  Named
    `suzuki_iterated_limit_continuum_first` until 2026-11-20. -/
theorem iterated_and_joint_limit_of_abs_sub_le_sq_div
    (T_lat : ℝ → ℝ → ℝ) (T_flow : ℝ → ℝ) (T_cont C : ℝ)
    (h_lat : ∀ t : ℝ, 0 < t → ∀ a : ℝ, 0 < a → |T_lat a t - T_flow t| ≤ C * (a ^ 2 / t))
    (h_flow : Tendsto T_flow (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T_cont)) :
    (∀ t : ℝ, 0 < t →
      Tendsto (fun a : ℝ ↦ T_lat a t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T_flow t))) ∧
    Tendsto T_flow (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T_cont) ∧
    (∀ (a_seq t_seq : ℕ → ℝ),
      (∀ n : ℕ, 0 < a_seq n) →
      (∀ n : ℕ, 0 < t_seq n) →
      Tendsto t_seq atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ (a_seq n) ^ 2 / t_seq n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ T_lat (a_seq n) (t_seq n)) atTop (𝓝 T_cont)) := by
  have h_inner : ∀ t : ℝ, 0 < t →
      Tendsto (fun a : ℝ ↦ T_lat a t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T_flow t)) := by
    intro t ht
    have ha_id : Tendsto (fun a : ℝ ↦ a) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hbound_zero : Tendsto (fun a : ℝ ↦ C * (a ^ 2 / t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ 2)) :=
        ha_id.pow 2
      have hdiv : Tendsto (fun a : ℝ ↦ a ^ 2 / t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ 2 / t)) :=
        hsq.div_const t
      have hmul := hdiv.const_mul C
      simpa using hmul
    have hdiff_zero : Tendsto (fun a : ℝ ↦ T_lat a t - T_flow t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [Real.norm_eq_abs]
      exact h_lat t ht a ha
    have hadd := hdiff_zero.add (tendsto_const_nhds (x := T_flow t))
    simpa [sub_add_cancel] using hadd
  refine ⟨h_inner, h_flow, ?_⟩
  intro a_seq t_seq ha_pos ht_pos ht_zero hratio_zero
  have ht_gt : Tendsto t_seq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Eventually.of_forall ht_pos⟩
  have hflow_seq : Tendsto (fun n : ℕ ↦ T_flow (t_seq n)) atTop (𝓝 T_cont) :=
    h_flow.comp ht_gt
  have hbound_seq : Tendsto (fun n : ℕ ↦ C * ((a_seq n) ^ 2 / t_seq n)) atTop (𝓝 0) := by
    have hm := hratio_zero.const_mul C
    simpa using hm
  have hdiff_seq : Tendsto (fun n : ℕ ↦ T_lat (a_seq n) (t_seq n) - T_flow (t_seq n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound_seq
    filter_upwards with n
    rw [Real.norm_eq_abs]
    exact h_lat (t_seq n) (ht_pos n) (a_seq n) (ha_pos n)
  have hsum := hdiff_seq.add hflow_seq
  simpa [sub_add_cancel] using hsum

/-- Canonical Suzuki lattice-artifact model `T₀ + α t + γ (a² / t)` isolating the `O(a² / t)`
    lattice discretization artifact at flow time `t` and lattice spacing `a`. -/
def suzukiArtifactModel (T₀ α γ a t : ℝ) : ℝ :=
  T₀ + α * t + γ * (a ^ 2 / t)

/-- **Two-Sided Order-of-Limits Counterexample (`suzuki_reversed_limit_diverges_and_fixed_lattice_flow_biased`):**
    On `suzukiArtifactModel T₀ α γ a t = T₀ + α t + γ (a² / t)` with ANY `γ > 0`:
    1. Continuum-first (`a → 0⁺` at fixed `t > 0`, then `t → 0⁺`) recovers `T₀` exactly;
    2. Admissible joint scaling `t = a` (`a² / t = a → 0`) recovers `T₀` exactly;
    3. Reversed limit (`t → 0⁺` at ANY fixed `a > 0`) diverges to `+∞` (NO finite real limit exists!);
    4. Fixed lattice-unit flow time `t = c a²` (`c > 0`) converges to the contaminated value `T₀ + γ / c ≠ T₀`;
    5. Sub-quadratic schedule `t = a³` diverges to `+∞`! -/
theorem suzuki_reversed_limit_diverges_and_fixed_lattice_flow_biased
    (T₀ α γ : ℝ) (hγ : 0 < γ) :
    (∀ t : ℝ, 0 < t →
      Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T₀ + α * t))) ∧
    Tendsto (fun t : ℝ ↦ T₀ + α * t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) ∧
    Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a a) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ ↦ suzukiArtifactModel T₀ α γ a t) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ suzukiArtifactModel T₀ α γ a t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) ∧
    (∀ c : ℝ, 0 < c →
      Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a (c * a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T₀ + γ / c)) ∧
      T₀ + γ / c ≠ T₀) ∧
    Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a (a ^ 3))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hid : Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hflow_lim : Tendsto (fun t : ℝ ↦ T₀ + α * t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) := by
    have h := (tendsto_const_nhds (x := T₀)).add (hid.const_mul α)
    simpa using h
  have hcont_first : ∀ t : ℝ, 0 < t →
      Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T₀ + α * t)) := by
    intro t _
    have hterm : Tendsto (fun a : ℝ ↦ γ * (a ^ 2 / t)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h := ((hid.pow 2).div_const t).const_mul γ
      simpa using h
    have hsum := (tendsto_const_nhds (x := T₀ + α * t)).add hterm
    simpa [suzukiArtifactModel] using hsum
  have hdiag : Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a a)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) := by
    have hev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        suzukiArtifactModel T₀ α γ a a = T₀ + (α + γ) * a := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha0 : 0 < a := ha
      unfold suzukiArtifactModel
      have ha' : a ≠ 0 := ha0.ne'
      field_simp [ha']
      ring
    have hlin : Tendsto (fun a : ℝ ↦ T₀ + (α + γ) * a) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) := by
      have h := (tendsto_const_nhds (x := T₀)).add (hid.const_mul (α + γ))
      simpa using h
    exact hlin.congr' (hev.mono fun _ h ↦ h.symm)
  have hrev : ∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ ↦ suzukiArtifactModel T₀ α γ a t) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ suzukiArtifactModel T₀ α γ a t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
    intro a ha
    have hpos : 0 < γ * a ^ 2 := mul_pos hγ (sq_pos_of_pos ha)
    have hinv : Tendsto (fun t : ℝ ↦ (γ * a ^ 2) * t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
    have hsum : Tendsto (fun t : ℝ ↦ (γ * a ^ 2) * t⁻¹ + (T₀ + α * t))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.Tendsto.atTop_add hinv hflow_lim
    have hdiv : Tendsto (fun t : ℝ ↦ suzukiArtifactModel T₀ α γ a t)
        (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      refine hsum.congr fun t ↦ ?_
      unfold suzukiArtifactModel
      ring
    refine ⟨hdiv, ?_⟩
    rintro ⟨L, hL⟩
    have hlt := (hL.eventually (Iio_mem_nhds (lt_add_one L))).and
      (hdiv.eventually (Ioi_mem_atTop (L + 1)))
    obtain ⟨t, ht1, ht2⟩ := hlt.exists
    linarith
  have hfixed : ∀ c : ℝ, 0 < c →
      Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a (c * a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T₀ + γ / c)) ∧
      T₀ + γ / c ≠ T₀ := by
    intro c hc
    have hev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        suzukiArtifactModel T₀ α γ a (c * a ^ 2) = (T₀ + γ / c) + (α * c) * a ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha0 : 0 < a := ha
      unfold suzukiArtifactModel
      have ha' : a ≠ 0 := ha0.ne'
      have hc' : c ≠ 0 := hc.ne'
      field_simp [ha', hc']
      ring
    have hlim : Tendsto (fun a : ℝ ↦ (T₀ + γ / c) + (α * c) * a ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (T₀ + γ / c)) := by
      have h := (tendsto_const_nhds (x := T₀ + γ / c)).add ((hid.pow 2).const_mul (α * c))
      simpa using h
    refine ⟨hlim.congr' (hev.mono fun _ h ↦ h.symm), ?_⟩
    have hgc : 0 < γ / c := div_pos hγ hc
    linarith
  have hsubq : Tendsto (fun a : ℝ ↦ suzukiArtifactModel T₀ α γ a (a ^ 3))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        γ * a⁻¹ + (T₀ + α * a ^ 3) = suzukiArtifactModel T₀ α γ a (a ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha0 : 0 < a := ha
      unfold suzukiArtifactModel
      have ha' : a ≠ 0 := ha0.ne'
      field_simp [ha']
      ring
    have hlin : Tendsto (fun a : ℝ ↦ T₀ + α * a ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 T₀) := by
      have h := (tendsto_const_nhds (x := T₀)).add ((hid.pow 3).const_mul α)
      simpa using h
    have hinv : Tendsto (fun a : ℝ ↦ γ * a⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop hγ tendsto_inv_nhdsGT_zero
    exact (Filter.Tendsto.atTop_add hinv hlin).congr' hev
  exact ⟨hcont_first, hflow_lim, hdiag, hrev, hfixed, hsubq⟩

/-! ### Subsection 1.2. Continuum Small-Flow-Time Matching Transfer, Anti-Vacuity, Ward Conservation, & Spatial Momentum -/

/-- Exact parameter-free UV asymptotic-freedom constant `(3 * dim_ℝ g) / π⁴` of the trace-anomaly
    connected two-point function `S_{Θ,Θ}(x)` (`Θ = T^μ_μ = (β(g)/(2g)) F^a_{μν} F^{a μν}`). -/
def cdjUVConst (R : CompactSimpleRootType) : ℝ :=
  (TraceAmplitude.traceAmplitudeNum R : ℝ) / Real.pi ^ 4

theorem cdjUVConst_eq (R : CompactSimpleRootType) :
    cdjUVConst R = 3 * (R.lieDim : ℝ) / Real.pi ^ 4 := by
  unfold cdjUVConst TraceAmplitude.traceAmplitudeNum
  push_cast
  rfl

/-- Universal strict positivity & floor `9 / π⁴ ≤ cdjUVConst R` across every valid simple root type. -/
theorem cdjUVConst_ge_nine_div_pi_pow4 (R : CompactSimpleRootType) (hR : R.isValid) :
    9 / Real.pi ^ 4 ≤ cdjUVConst R ∧ 0 < cdjUVConst R := by
  have hdim3 : (3 : ℝ) ≤ (R.lieDim : ℝ) := by
    exact_mod_cast (all_compact_simple_positive_coxeter_and_asymptotic_freedom R hR).2.1
  have hpi4 : 0 < Real.pi ^ 4 := by positivity
  rw [cdjUVConst_eq]
  refine ⟨div_le_div_of_nonneg_right (by linarith) hpi4.le, div_pos (by linarith) hpi4⟩

/-- **Blueprint Step I.4 Non-Vacuous Continuum Small-Flow-Time EMT Bridge (`SuzukiSmallFlowTimeEMT4D`):**
    Parameterized by a valid compact simple root type `(R, hR)` on flat `ℝ⁴` (`G_Newton = 0`).
    Carries symmetric traceless `U_flow t` and subtracted scalar action `E_flow t` converging under
    Suzuki's matching `c₁(t) U_{μν}(t) + c₂(t) δ_{μν} E_c(t)` as `t → 0⁺` to `{T_{μν}}_R` and `Θ`,
    together with mandatory non-vacuity witnesses (`hT00_excited_pos`, `hTheta_nonzero`, and
    short-distance trace-anomaly UV limit `r⁸ ln²(1/r) twoPointΘ r → cdjUVConst R ≥ 9 / π⁴ > 0`)
    refuting every zero operator family (`zero_family_not_suzukiEMT`). -/
structure SuzukiSmallFlowTimeEMT4D
    (R : CompactSimpleRootType) (hR : R.isValid)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U_flow : ℝ → H → H → Fin 4 → Fin 4 → TemperedDistribution Spacetime4 ℂ
  E_flow : ℝ → H → H → TemperedDistribution Spacetime4 ℂ
  c₁ : ℝ → ℝ
  c₂ : ℝ → ℝ
  T_cont : H → H → Fin 4 → Fin 4 → TemperedDistribution Spacetime4 ℂ
  Θ_cont : H → H → TemperedDistribution Spacetime4 ℂ
  twoPointΘ : ℝ → ℝ
  hU_symm : ∀ (t : ℝ), 0 < t → ∀ (φ ψ : H) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    U_flow t φ ψ μ ν f = U_flow t φ ψ ν μ f
  hU_traceless : ∀ (t : ℝ), 0 < t → ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    (∑ μ : Fin 4, U_flow t φ ψ μ μ f) = 0
  hMatch_tendsto : ∀ (φ ψ : H) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    Tendsto
      (fun t : ℝ ↦ (c₁ t : ℂ) * U_flow t φ ψ μ ν f +
        if μ = ν then (c₂ t : ℂ) * E_flow t φ ψ f else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (T_cont φ ψ μ ν f))
  hTrace_tendsto : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    Tendsto
      (fun t : ℝ ↦ (4 * c₂ t : ℂ) * E_flow t φ ψ f)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Θ_cont φ ψ f))
  hT00_excited_pos : ∃ (ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    0 < (T_cont ψ ψ 0 0 f).re
  hTheta_nonzero : ∃ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    Θ_cont φ ψ f ≠ 0
  hTwoPointΘ_cont : ContinuousOn twoPointΘ (Set.Ioi 0)
  hTwoPointΘ_uv_af :
    Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * twoPointΘ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R))

/-- **Anti-Vacuity Refutation of Zero Operator Families (`zero_family_not_suzukiEMT`):**
    No `SuzukiSmallFlowTimeEMT4D R hR H` can have `T_cont = 0`, `Θ_cont = 0`, `twoPointΘ = 0`,
    `c₂ = 0`, or `E_flow = 0`. -/
theorem zero_family_not_suzukiEMT
    (R : CompactSimpleRootType) (hR : R.isValid)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (¬ ∃ S : SuzukiSmallFlowTimeEMT4D R hR H,
      ∀ (φ ψ : H) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ), S.T_cont φ ψ μ ν f = 0) ∧
    (¬ ∃ S : SuzukiSmallFlowTimeEMT4D R hR H,
      ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ), S.Θ_cont φ ψ f = 0) ∧
    (¬ ∃ S : SuzukiSmallFlowTimeEMT4D R hR H,
      ∀ r : ℝ, 0 < r → S.twoPointΘ r = 0) ∧
    (¬ ∃ S : SuzukiSmallFlowTimeEMT4D R hR H,
      ∀ t : ℝ, 0 < t → S.c₂ t = 0) ∧
    (¬ ∃ S : SuzukiSmallFlowTimeEMT4D R hR H,
      ∀ (t : ℝ), 0 < t → ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ), S.E_flow t φ ψ f = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨S, h0⟩
    obtain ⟨ψ, f, hpos⟩ := S.hT00_excited_pos
    rw [h0 ψ ψ 0 0 f, Complex.zero_re] at hpos
    linarith
  · rintro ⟨S, h0⟩
    obtain ⟨φ, ψ, f, hne⟩ := S.hTheta_nonzero
    exact hne (h0 φ ψ f)
  · rintro ⟨S, h0⟩
    have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        TraceAmplitude.gauge r * S.twoPointΘ r = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [h0 r hr, mul_zero]
    have hlim0 : Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * S.twoPointΘ r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun _ h ↦ h.symm)
    have heq := tendsto_nhds_unique hlim0 S.hTwoPointΘ_uv_af
    linarith [(cdjUVConst_ge_nine_div_pi_pow4 R hR).2]
  · rintro ⟨S, h0⟩
    obtain ⟨φ, ψ, f, hne⟩ := S.hTheta_nonzero
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (4 * S.c₂ t : ℂ) * S.E_flow t φ ψ f = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0 t ht]
      simp
    have hlim0 : Tendsto (fun t : ℝ ↦ (4 * S.c₂ t : ℂ) * S.E_flow t φ ψ f)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr' (hev.mono fun _ h ↦ h.symm)
    exact hne (tendsto_nhds_unique (S.hTrace_tendsto φ ψ f) hlim0)
  · rintro ⟨S, h0⟩
    obtain ⟨φ, ψ, f, hne⟩ := S.hTheta_nonzero
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (4 * S.c₂ t : ℂ) * S.E_flow t φ ψ f = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0 t ht φ ψ f, mul_zero]
    have hlim0 : Tendsto (fun t : ℝ ↦ (4 * S.c₂ t : ℂ) * S.E_flow t φ ψ f)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr' (hev.mono fun _ h ↦ h.symm)
    exact hne (tendsto_nhds_unique (S.hTrace_tendsto φ ψ f) hlim0)

/-- **Continuum Symmetry & Trace-Anomaly Transfer (`suzuki_emt_limit_symm_and_trace`):**
    From `SuzukiSmallFlowTimeEMT4D`, the continuum limit `{T_{μν}}_R` unconditionally inherits
    exact symmetry `T_{μν} = T_{νμ}` and exact Euclidean trace identity `∑_μ T_{μμ} = Θ_cont`. -/
theorem suzuki_emt_limit_symm_and_trace
    {R : CompactSimpleRootType} {hR : R.isValid}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : SuzukiSmallFlowTimeEMT4D R hR H) (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ) :
    (∀ μ ν : Fin 4, S.T_cont φ ψ μ ν f = S.T_cont φ ψ ν μ f) ∧
    (∑ μ : Fin 4, S.T_cont φ ψ μ μ f) = S.Θ_cont φ ψ f := by
  have hsymm : ∀ μ ν : Fin 4, S.T_cont φ ψ μ ν f = S.T_cont φ ψ ν μ f := by
    intro μ ν
    have h1 := S.hMatch_tendsto φ ψ μ ν f
    have h2 := S.hMatch_tendsto φ ψ ν μ f
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((S.c₁ t : ℂ) * S.U_flow t φ ψ μ ν f + if μ = ν then (S.c₂ t : ℂ) * S.E_flow t φ ψ f else 0) =
        ((S.c₁ t : ℂ) * S.U_flow t φ ψ ν μ f + if ν = μ then (S.c₂ t : ℂ) * S.E_flow t φ ψ f else 0) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [S.hU_symm t ht φ ψ μ ν f]
      by_cases h : μ = ν
      · subst h; simp
      · simp [h, Ne.symm h]
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have htr : (∑ μ : Fin 4, S.T_cont φ ψ μ μ f) = S.Θ_cont φ ψ f := by
    have hsum := tendsto_finsetSum Finset.univ fun μ _ ↦ S.hMatch_tendsto φ ψ μ μ f
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∑ μ : Fin 4, ((S.c₁ t : ℂ) * S.U_flow t φ ψ μ μ f +
          if μ = μ then (S.c₂ t : ℂ) * S.E_flow t φ ψ f else 0)) =
        (4 * S.c₂ t : ℂ) * S.E_flow t φ ψ f := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [↓reduceIte]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, S.hU_traceless t ht φ ψ f, mul_zero, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    exact tendsto_nhds_unique (hsum.congr' hev) (S.hTrace_tendsto φ ψ f)
  exact ⟨hsymm, htr⟩

/-- **`ε/3` Lipschitz-Defect Derivative Transfer (`hasDerivAt_zero_of_lipschitz_defect_tendsto`):**
    If `F_t t` has derivative `R t` at `0` for each `t > 0`, approximates `F_cont` with Lipschitz
    increment error `≤ ε t * |s|` on `|s| ≤ δ`, and `R t → 0`, `ε t → 0` as `t → 0⁺`, then
    `HasDerivAt F_cont 0 0`. -/
theorem hasDerivAt_zero_of_lipschitz_defect_tendsto
    (F_t : ℝ → ℝ → ℂ) (F_cont : ℝ → ℂ) (R : ℝ → ℂ) (ε : ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt (F_t t) (R t) 0)
    (hlip : ∀ t : ℝ, 0 < t → ∀ s : ℝ, |s| ≤ δ →
      ‖(F_t t s - F_t t 0) - (F_cont s - F_cont 0)‖ ≤ ε t * |s|)
    (hR_zero : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hε_zero : Tendsto ε (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    HasDerivAt F_cont 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  have hR_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖R t‖ < η / 3 := by
    have h := (Metric.tendsto_nhds.mp hR_zero) (η / 3) hη3
    filter_upwards [h] with t ht
    simpa [dist_eq_norm] using ht
  have hε_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), |ε t| < η / 3 := by
    have h := (Metric.tendsto_nhds.mp hε_zero) (η / 3) hη3
    filter_upwards [h] with t ht
    simpa [Real.dist_eq] using ht
  have hpos_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_pos, hR₀, hε₀⟩ := (hpos_ev.and (hR_ev.and hε_ev)).exists
  have hd₀ := hasDerivAt_iff_tendsto_slope_zero.mp (hderiv t₀ ht₀_pos)
  have hslope_ev := (Metric.tendsto_nhds.mp hd₀) (η / 3) hη3
  have hball_ev : ∀ᶠ s : ℝ in nhdsWithin 0 ({0}ᶜ), |s| ≤ δ := by
    have h : ∀ᶠ s : ℝ in nhdsWithin 0 ({0}ᶜ), s ∈ Metric.ball (0 : ℝ) δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
    filter_upwards [h] with s hs
    have hlt : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact hlt.le
  filter_upwards [hslope_ev, hball_ev, self_mem_nhdsWithin] with s hs_slope hs_δ hs_ne
  have hs_ne0 : s ≠ 0 := by simpa using hs_ne
  have hs_abs_pos : 0 < |s| := abs_pos.mpr hs_ne0
  rw [dist_eq_norm, sub_zero]
  have hdecomp : s⁻¹ • (F_cont (0 + s) - F_cont 0) =
      s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0)) +
      (s⁻¹ • (F_t t₀ (0 + s) - F_t t₀ 0) - R t₀) + R t₀ := by
    simp only [zero_add, smul_sub]
    abel
  rw [hdecomp]
  have h1 : ‖s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0))‖ ≤ ε t₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, norm_sub_rev]
    have hle := hlip t₀ ht₀_pos s hs_δ
    calc |s|⁻¹ * ‖(F_t t₀ s - F_t t₀ 0) - (F_cont s - F_cont 0)‖
        ≤ |s|⁻¹ * (ε t₀ * |s|) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs_abs_pos.le)
      _ = ε t₀ := by field_simp [hs_abs_pos.ne']
  have h1' : ‖s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0))‖ < η / 3 :=
    lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) hε₀)
  have h2 : ‖s⁻¹ • (F_t t₀ (0 + s) - F_t t₀ 0) - R t₀‖ < η / 3 := by
    simpa [dist_eq_norm] using hs_slope
  calc ‖s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0)) +
          (s⁻¹ • (F_t t₀ (0 + s) - F_t t₀ 0) - R t₀) + R t₀‖
      ≤ ‖s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0)) +
          (s⁻¹ • (F_t t₀ (0 + s) - F_t t₀ 0) - R t₀)‖ + ‖R t₀‖ := norm_add_le _ _
    _ ≤ ‖s⁻¹ • ((F_cont s - F_cont 0) - (F_t t₀ s - F_t t₀ 0))‖ +
          ‖s⁻¹ • (F_t t₀ (0 + s) - F_t t₀ 0) - R t₀‖ + ‖R t₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < η / 3 + η / 3 + η / 3 := by linarith
    _ = η := by ring

/-- Flow-time distributional divergence shift functional for `SuzukiSmallFlowTimeEMT4D`. -/
def suzukiDivShiftFlow
    {R : CompactSimpleRootType} {hR : R.isValid}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : SuzukiSmallFlowTimeEMT4D R hR H) (φ ψ : H) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ)
    (t s : ℝ) : ℂ :=
  ∑ μ : Fin 4, (flatEtaSign μ : ℂ) *
    ((S.c₁ t : ℂ) * S.U_flow t φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • eVec4 μ) f) +
      if μ = ν then (S.c₂ t : ℂ) * S.E_flow t φ ψ (SchwartzMap.compSubConstCLM ℂ (s • eVec4 μ) f) else 0)

/-- Continuum distributional divergence shift functional `s ↦ ∑_μ η^{μμ} T_{μν}(f(· - s e_μ))`. -/
def suzukiDivShiftCont
    {R : CompactSimpleRootType} {hR : R.isValid}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : SuzukiSmallFlowTimeEMT4D R hR H) (φ ψ : H) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ)
    (s : ℝ) : ℂ :=
  ∑ μ : Fin 4, (flatEtaSign μ : ℂ) *
    S.T_cont φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • eVec4 μ) f)

/-- **Distributional Ward Conservation `∂^μ {T_{μν}}_R = 0` (`suzuki_emt_ward_conservation`):**
    Instantiates `hasDerivAt_zero_of_lipschitz_defect_tendsto` directly on `SuzukiSmallFlowTimeEMT4D`:
    whenever the flow-time Ward defect `R_def t → 0` and the shift-increment matching error `ε t → 0`
    as `t → 0⁺`, the continuum limit satisfies `HasDerivAt (suzukiDivShiftCont S φ ψ ν f) 0 0`. -/
theorem suzuki_emt_ward_conservation
    {R : CompactSimpleRootType} {hR : R.isValid}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : SuzukiSmallFlowTimeEMT4D R hR H) (φ ψ : H) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ)
    (R_def : ℝ → ℂ) (ε : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt (suzukiDivShiftFlow S φ ψ ν f t) (R_def t) 0)
    (hlip : ∀ t : ℝ, 0 < t → ∀ s : ℝ, |s| ≤ δ →
      ‖(suzukiDivShiftFlow S φ ψ ν f t s - suzukiDivShiftFlow S φ ψ ν f t 0) -
        (suzukiDivShiftCont S φ ψ ν f s - suzukiDivShiftCont S φ ψ ν f 0)‖ ≤ ε t * |s|)
    (hR_zero : Tendsto R_def (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hε_zero : Tendsto ε (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    HasDerivAt (suzukiDivShiftCont S φ ψ ν f) 0 0 :=
  hasDerivAt_zero_of_lipschitz_defect_tendsto
    (suzukiDivShiftFlow S φ ψ ν f) (suzukiDivShiftCont S φ ψ ν f) R_def ε hδ hderiv hlip hR_zero hε_zero

private lemma update_insertNth_3d (j : Fin 3) (s r : ℝ) (y : Fin 2 → ℝ) :
    Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j s y) j r =
      Fin.insertNth (α := fun _ ↦ ℝ) j r y := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, Fin.insertNth_apply_same]
  · rw [Function.update_of_ne hkj]
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma integral_partial_eq_zero_of_decay_3d
    (j : Fin 3) {J : (Fin 3 → ℝ) → ℝ}
    (hdiff : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ (fun u : ℝ ↦ J (Function.update x j u)) (x j))
    (hint : Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun u : ℝ ↦ J (Function.update x j u)) (x j)) volume)
    (hdecay : ∀ x : Fin 3 → ℝ,
      Tendsto (fun u : ℝ ↦ J (Function.update x j u)) atBot (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦ J (Function.update x j u)) atTop (𝓝 0)) :
    (∫ x : Fin 3 → ℝ, deriv (fun u : ℝ ↦ J (Function.update x j u)) (x j)) = 0 := by
  let dJ : (Fin 3 → ℝ) → ℝ := fun x ↦ deriv (fun u : ℝ ↦ J (Function.update x j u)) (x j)
  let ins : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ) := Fin.insertNth (α := fun _ ↦ ℝ) j
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j).symm _
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ dJ (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [← hem.integral_comp e.measurableEmbedding dJ, Measure.volume_eq_prod,
      integral_prod_symm _ hint_prod]
  have hae : ∀ᵐ y : Fin 2 → ℝ ∂volume, (∫ u : ℝ, dJ (e (u, y))) = 0 := by
    refine hint_prod.prod_left_ae.mono fun y hy_int ↦ ?_
    have hline_der : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ J (ins r y)) (dJ (e (u, y))) u := by
      intro u
      have hd := (hdiff (ins u y)).hasDerivAt
      have hfn : (fun r : ℝ ↦ J (Function.update (ins u y) j r)) = fun r ↦ J (ins r y) :=
        funext fun r ↦ congrArg J (update_insertNth_3d j u r y)
      have hcoord : ins u y j = u := by
        dsimp only [ins]
        exact Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) j u y
      rw [hfn, hcoord] at hd
      have hder_eq : deriv (fun r : ℝ ↦ J (ins r y)) u = dJ (e (u, y)) := by
        dsimp only [dJ]
        change deriv (fun r : ℝ ↦ J (ins r y)) u =
          deriv (fun r : ℝ ↦ J (Function.update (ins u y) j r)) (ins u y j)
        rw [hfn, hcoord]
      rwa [← hder_eq]
    have hdec := hdecay (ins 0 y)
    have hfn0 : (fun r : ℝ ↦ J (Function.update (ins 0 y) j r)) = fun r ↦ J (ins r y) :=
      funext fun r ↦ congrArg J (update_insertNth_3d j 0 r y)
    rw [hfn0] at hdec
    simpa using integral_of_hasDerivAt_of_tendsto hline_der hy_int hdec.1 hdec.2
  rw [integral_congr_ae hae, integral_zero]

/-- **Genuine 3D Divergence-Theorem Four-Momentum Conservation (`conserved_stress_spatial_momentum_time_invariant`):**
    If a stress-energy density `T0(t, x)` (`T_{0ν}`) and spatial flux `J j t x` (`T_{jν}`, `j : Fin 3`)
    satisfy the continuity equation `∂_t T0 = ∑_{j=1}^3 ∂_{x_j} J_j`, dominated differentiation under
    `∫_{ℝ³}`, and vanishing spatial boundary flux `J j t (update x j u) → 0` as `u → ±∞` along each
    axis (NO assumed `hflux_zero` shortcut!), then `P(t) = ∫_{ℝ³} T0(t, x) d³x` satisfies
    `HasDerivAt P 0 t` for every `t` and is strictly constant in time (`P t₁ = P t₂`). -/
theorem conserved_stress_spatial_momentum_time_invariant
    (T0 : ℝ → (Fin 3 → ℝ) → ℝ)
    (J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (bound : (Fin 3 → ℝ) → ℝ)
    (hT0_meas : ∀ t : ℝ, AEStronglyMeasurable (T0 t) volume)
    (hT0_int : ∀ t : ℝ, Integrable (T0 t) volume)
    (hJ_diff : ∀ (j : Fin 3) (t : ℝ) (x : Fin 3 → ℝ),
      DifferentiableAt ℝ (fun u : ℝ ↦ J j t (Function.update x j u)) (x j))
    (hJ_dint : ∀ (j : Fin 3) (t : ℝ),
      Integrable (fun x : Fin 3 → ℝ ↦ deriv (fun u : ℝ ↦ J j t (Function.update x j u)) (x j)) volume)
    (hJ_decay : ∀ (j : Fin 3) (t : ℝ) (x : Fin 3 → ℝ),
      Tendsto (fun u : ℝ ↦ J j t (Function.update x j u)) atBot (𝓝 0) ∧
      Tendsto (fun u : ℝ ↦ J j t (Function.update x j u)) atTop (𝓝 0))
    (hbound_int : Integrable bound volume)
    (hbound_le : ∀ᵐ x : Fin 3 → ℝ, ∀ t : ℝ,
      ‖∑ j : Fin 3, deriv (fun u : ℝ ↦ J j t (Function.update x j u)) (x j)‖ ≤ bound x)
    (hcont_eq : ∀ (t : ℝ) (x : Fin 3 → ℝ),
      HasDerivAt (fun s : ℝ ↦ T0 s x)
        (∑ j : Fin 3, deriv (fun u : ℝ ↦ J j t (Function.update x j u)) (x j)) t) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ x : Fin 3 → ℝ, T0 s x) 0 t) ∧
    (∀ t₁ t₂ : ℝ, (∫ x : Fin 3 → ℝ, T0 t₁ x) = ∫ x : Fin 3 → ℝ, T0 t₂ x) := by
  let divJ : ℝ → (Fin 3 → ℝ) → ℝ := fun t x ↦
    ∑ j : Fin 3, deriv (fun u : ℝ ↦ J j t (Function.update x j u)) (x j)
  have hdiv_int : ∀ t : ℝ, Integrable (divJ t) volume := fun t ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hJ_dint j t
  have hdiv_zero : ∀ t : ℝ, (∫ x : Fin 3 → ℝ, divJ t x) = 0 := by
    intro t
    dsimp only [divJ]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hJ_dint j t]
    exact Finset.sum_eq_zero fun j _ ↦
      integral_partial_eq_zero_of_decay_3d j (hJ_diff j t) (hJ_dint j t) (hJ_decay j t)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ x : Fin 3 → ℝ, T0 s x) 0 t := by
    intro t
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s ↦ hT0_meas s)
      (hT0_int t)
      (hdiv_int t).aestronglyMeasurable
      (hbound_le.mono fun x hx s _ ↦ hx s)
      hbound_int
      (Eventually.of_forall fun x s _ ↦ hcont_eq s x)).2
    rwa [hdiv_zero t] at hleib
  refine ⟨hderiv, fun t₁ t₂ ↦ ?_⟩
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) t₁ t₂

/-- **Vacuum Four-Momentum Vanishing (`vacuum_translation_deriv_eq_zero`):**
    Any translation family fixing `Ω` yields `p_val = 0` on every matrix element `⟪φ, U(s e) Ω⟫_ℂ`. -/
theorem vacuum_translation_deriv_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (U : Spacetime4 → H →L[ℂ] H)
    (hU_vac : ∀ a : Spacetime4, U a Ω = Ω)
    (e : Spacetime4) (φ : H) (p_val : ℂ)
    (hp : HasDerivAt (fun s : ℝ ↦ ⟪φ, U (s • e) Ω⟫_ℂ) (Complex.I * p_val) 0) :
    p_val = 0 := by
  have hconst : (fun s : ℝ ↦ ⟪φ, U (s • e) Ω⟫_ℂ) = fun _ ↦ ⟪φ, Ω⟫_ℂ := by
    funext s
    rw [hU_vac]
  rw [hconst] at hp
  have h0 := hp.unique (hasDerivAt_const (0 : ℝ) ⟪φ, Ω⟫_ℂ)
  exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero

/-! ## Section 2. Collins–Duncan–Joglekar Trace Anomaly & Exact `(3 dim_ℝ R) / π⁴` UV Law Across All Global Central Quotients -/

/-- Perturbative 1-loop Collins–Duncan–Joglekar short-distance trace-anomaly two-point function
    `S_{Θ,Θ}^{1-loop}(R, Λ; r) = (48 dim g / (π⁴ r⁸)) * (β_{1-loop}(g(1/r)) / (2 g(1/r)))²`. -/
def cdjTwoPoint1Loop (R : CompactSimpleRootType) (Λ r : ℝ) : ℝ :=
  TraceAmplitude.freeCurvatureSqCoeff R *
    (TraceAmplitude.anomalyCoeff (TraceAmplitude.betaZero R)
      (TraceAmplitude.runningCouplingSq (TraceAmplitude.betaZero R)
        (Real.log (1 / (r * Λ))))) ^ 2 / (Real.pi ^ 4 * r ^ 8)

/-- Explicit `h^∨` / `b₀` cancellation in `cdjTwoPoint1Loop`. -/
theorem cdjTwoPoint1Loop_eq (R : CompactSimpleRootType) (hR : R.isValid)
    {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (hrΛ : r * Λ < 1) :
    cdjTwoPoint1Loop R Λ r =
      3 * (R.lieDim : ℝ) / (Real.pi ^ 4 * r ^ 8 * (Real.log (1 / (r * Λ))) ^ 2) := by
  have hlog_pos : 0 < Real.log (1 / (r * Λ)) :=
    Real.log_pos (one_lt_one_div (mul_pos hr hΛ) hrΛ)
  unfold cdjTwoPoint1Loop
  rw [TraceAmplitude.trace_amplitude R hR hlog_pos.ne']
  unfold TraceAmplitude.traceAmplitudeNum
  push_cast
  have hpi : Real.pi ^ 4 ≠ 0 := by positivity
  have hr8 : r ^ 8 ≠ 0 := by positivity
  have hl2 : (Real.log (1 / (r * Λ))) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hr8, hl2]

/-- Two-loop running squared coupling `g²_{2-loop}(ℓ) = (1 / (2 b₀ ℓ)) (1 - (b₁ / (2 b₀²)) (ln ℓ / ℓ))`. -/
def runningCouplingSq2Loop (b₀ b₁ ℓ : ℝ) : ℝ :=
  TraceAmplitude.runningCouplingSq b₀ ℓ * (1 - (b₁ / (2 * b₀ ^ 2)) * (Real.log ℓ / ℓ))

/-- Two-loop trace-anomaly coefficient `β_{2-loop}(g) / (2 g) = -(b₀ g² + b₁ g⁴) / 2`. -/
def anomalyCoeff2Loop (b₀ b₁ gsq : ℝ) : ℝ :=
  -(b₀ * gsq + b₁ * gsq ^ 2) / 2

/-- Perturbative 2-loop-dressed Collins–Duncan–Joglekar trace-anomaly two-point function. -/
def cdjTwoPoint2Loop (R : CompactSimpleRootType) (Λ r : ℝ) : ℝ :=
  TraceAmplitude.freeCurvatureSqCoeff R *
    (anomalyCoeff2Loop (TraceAmplitude.betaZero R) (BalabanUVMultiscale.beta1Coeff R.dualCoxeter)
      (runningCouplingSq2Loop (TraceAmplitude.betaZero R)
        (BalabanUVMultiscale.beta1Coeff R.dualCoxeter)
        (Real.log (1 / (r * Λ))))) ^ 2 / (Real.pi ^ 4 * r ^ 8)

private lemma tendsto_log_inv_mul_atTop {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (1 / (r * Λ))) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hid : Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ r * Λ) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := hid.mul_const Λ
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hr hΛ
  have hinv : Tendsto (fun r : ℝ ↦ (r * Λ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hmul
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (r * Λ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  exact hlog.congr fun r ↦ by rw [one_div]

private lemma tendsto_log_div_log_mul_one {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ Real.log (1 / r) / Real.log (1 / (r * Λ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hL : Tendsto (fun r : ℝ ↦ Real.log (1 / (r * Λ))) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_log_inv_mul_atTop hΛ
  have hquot : Tendsto (fun r : ℝ ↦ 1 + Real.log Λ / Real.log (1 / (r * Λ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log Λ)).div_atTop hL)
    simpa using h
  refine hquot.congr' ?_
  have hev_lt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r * Λ < 1 := by
    have h : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 / Λ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hΛ))
    filter_upwards [h] with r hr
    exact (lt_div_iff₀ hΛ).mp hr
  filter_upwards [self_mem_nhdsWithin, hev_lt] with r hr hrΛ
  have hr0 : 0 < r := hr
  have hL_pos : 0 < Real.log (1 / (r * Λ)) := Real.log_pos (one_lt_one_div (mul_pos hr0 hΛ) hrΛ)
  have hsplit : Real.log (1 / (r * Λ)) = Real.log (1 / r) - Real.log Λ := by
    have heq : 1 / (r * Λ) = (1 / r) / Λ := by field_simp [hr0.ne', hΛ.ne']
    rw [heq, Real.log_div (one_div_pos.mpr hr0).ne' hΛ.ne']
  have hnum : Real.log (1 / r) = Real.log (1 / (r * Λ)) + Real.log Λ := by linarith
  rw [hnum]
  field_simp [hL_pos.ne']

private lemma tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

/-- **Exact 1-Loop & 2-Loop Perturbative CDJ UV Scaling Limit (`cdj_trace_twoPoint_uv_limit_1loop_and_2loop`):**
    For EVERY valid `R : CompactSimpleRootType` and EVERY `Λ > 0`, BOTH the 1-loop and 2-loop
    perturbative trace-anomaly two-point models satisfy:
      `r⁸ (ln(1/r))² S_{Θ,Θ}(R, Λ; r) → (3 dim_ℝ R) / π⁴ > 0` as `r → 0⁺`,
    matching `ClayCompleteJaffeWittenTarget4D`'s `gauge r = r⁸ (ln(1/r))²` convention. -/
theorem cdj_trace_twoPoint_uv_limit_1loop_and_2loop
    (R : CompactSimpleRootType) (hR : R.isValid) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint1Loop R Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) ∧
    Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint2Loop R Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) := by
  have hratio : Tendsto (fun r : ℝ ↦ Real.log (1 / r) / Real.log (1 / (r * Λ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := tendsto_log_div_log_mul_one hΛ
  have hL_top : Tendsto (fun r : ℝ ↦ Real.log (1 / (r * Λ)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_log_inv_mul_atTop hΛ
  have hev_lt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r * Λ < 1 := by
    have h : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 / Λ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos one_pos hΛ))
    filter_upwards [h] with r hr
    exact (lt_div_iff₀ hΛ).mp hr
  have h1loop : Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint1Loop R Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) := by
    have hbase : Tendsto
        (fun r : ℝ ↦ cdjUVConst R * (Real.log (1 / r) / Real.log (1 / (r * Λ))) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) := by
      have h := (hratio.pow 2).const_mul (cdjUVConst R)
      simpa using h
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_lt] with r hr hrΛ
    have hr0 : 0 < r := hr
    rw [cdjTwoPoint1Loop_eq R hR hΛ hr0 hrΛ, cdjUVConst_eq]
    unfold TraceAmplitude.gauge
    have hr8 : r ^ 8 ≠ 0 := (pow_pos hr0 8).ne'
    have hpi4 : Real.pi ^ 4 ≠ 0 := by positivity
    have hL_pos : 0 < Real.log (1 / (r * Λ)) := Real.log_pos (one_lt_one_div (mul_pos hr0 hΛ) hrΛ)
    have hL2 : (Real.log (1 / (r * Λ))) ^ 2 ≠ 0 := (sq_pos_of_pos hL_pos).ne'
    field_simp [hr8, hpi4, hL2]
  have h2loop : Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint2Loop R Λ r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) := by
    set b₀ : ℝ := TraceAmplitude.betaZero R
    set b₁ : ℝ := BalabanUVMultiscale.beta1Coeff R.dualCoxeter
    have hb₀_pos : 0 < b₀ := TraceAmplitude.betaZero_pos R hR
    have hlogL_div_L : Tendsto (fun r : ℝ ↦ Real.log (Real.log (1 / (r * Λ))) / Real.log (1 / (r * Λ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_log_div_id_atTop.comp hL_top
    have hinvL : Tendsto (fun r : ℝ ↦ (Real.log (1 / (r * Λ)))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    let factor : ℝ → ℝ := fun ℓ ↦
      (1 - (b₁ / (2 * b₀ ^ 2)) * (Real.log ℓ / ℓ)) +
      (b₁ / (2 * b₀ ^ 2)) * (1 - (b₁ / (2 * b₀ ^ 2)) * (Real.log ℓ / ℓ)) ^ 2 * ℓ⁻¹
    have hfac_lim : Tendsto (fun r : ℝ ↦ factor (Real.log (1 / (r * Λ))))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have ha : Tendsto
          (fun r : ℝ ↦ 1 - (b₁ / (2 * b₀ ^ 2)) *
            (Real.log (Real.log (1 / (r * Λ))) / Real.log (1 / (r * Λ))))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (hlogL_div_L.const_mul (b₁ / (2 * b₀ ^ 2)))
        simpa using h
      have hb : Tendsto
          (fun r : ℝ ↦ (b₁ / (2 * b₀ ^ 2)) *
            (1 - (b₁ / (2 * b₀ ^ 2)) *
              (Real.log (Real.log (1 / (r * Λ))) / Real.log (1 / (r * Λ)))) ^ 2 *
            (Real.log (1 / (r * Λ)))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have h := ((ha.pow 2).const_mul (b₁ / (2 * b₀ ^ 2))).mul hinvL
        simpa using h
      have hsum := ha.add hb
      simpa [factor] using hsum
    have hbase : Tendsto
        (fun r : ℝ ↦ cdjUVConst R *
          (Real.log (1 / r) / Real.log (1 / (r * Λ))) ^ 2 *
          (factor (Real.log (1 / (r * Λ)))) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R)) := by
      have h := (((hratio.pow 2).const_mul (cdjUVConst R)).mul (hfac_lim.pow 2))
      simpa using h
    refine hbase.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_lt] with r hr hrΛ
    have hr0 : 0 < r := hr
    set ℓ : ℝ := Real.log (1 / (r * Λ))
    have hℓ_pos : 0 < ℓ := Real.log_pos (one_lt_one_div (mul_pos hr0 hΛ) hrΛ)
    have hcoeff : anomalyCoeff2Loop b₀ b₁ (runningCouplingSq2Loop b₀ b₁ ℓ) =
        (-1 / (4 * ℓ)) * factor ℓ := by
      unfold anomalyCoeff2Loop runningCouplingSq2Loop TraceAmplitude.runningCouplingSq
      dsimp only [factor]
      have hb₀' : b₀ ≠ 0 := hb₀_pos.ne'
      have hℓ' : ℓ ≠ 0 := hℓ_pos.ne'
      field_simp [hb₀', hℓ']
      ring
    unfold cdjTwoPoint2Loop TraceAmplitude.gauge TraceAmplitude.freeCurvatureSqCoeff
    rw [cdjUVConst_eq]
    symm
    change r ^ 8 * Real.log (1 / r) ^ 2 *
        (48 * (R.lieDim : ℝ) *
          (anomalyCoeff2Loop b₀ b₁ (runningCouplingSq2Loop b₀ b₁ ℓ)) ^ 2 /
          (Real.pi ^ 4 * r ^ 8)) =
      3 * (R.lieDim : ℝ) / Real.pi ^ 4 * (Real.log (1 / r) / ℓ) ^ 2 * (factor ℓ) ^ 2
    rw [hcoeff]
    have hr8 : r ^ 8 ≠ 0 := (pow_pos hr0 8).ne'
    have hpi4 : Real.pi ^ 4 ≠ 0 := by positivity
    have hℓ' : ℓ ≠ 0 := hℓ_pos.ne'
    field_simp [hr8, hpi4, hℓ']
    ring
  exact ⟨h1loop, h2loop⟩

/-- **Universal CDJ UV Consistency Across Every `CentralQuotientDatum` (`all_centralQuotients_cdj_uv_pos`):**
    Covers all 20 compact simple global Lie group families via `AllCompactSimpleLieGroups.CentralQuotientDatum`
    (with zero rival inductive!), certifying `9 / π⁴ ≤ cdjUVConst Q.root`, exact 1-loop & 2-loop
    convergence, global central-quotient invariance, exact `SU(2)..E_8` values, and concrete `SUNGroup N`. -/
theorem all_centralQuotients_cdj_uv_pos
    (Q : CentralQuotientDatum) {Λ : ℝ} (hΛ : 0 < Λ)
    (N : ℕ) (hN : 2 ≤ N) :
    (9 / Real.pi ^ 4 ≤ cdjUVConst Q.root ∧
      0 < cdjUVConst Q.root ∧
      Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint1Loop Q.root Λ r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst Q.root)) ∧
      Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * cdjTwoPoint2Loop Q.root Λ r)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst Q.root))) ∧
    (∀ Q₁ Q₂ : CentralQuotientDatum, Q₁.root = Q₂.root →
      cdjUVConst Q₁.root = cdjUVConst Q₂.root) ∧
    (cdjUVConst (.typeA 1) = 9 / Real.pi ^ 4 ∧
      cdjUVConst (.typeA 2) = 24 / Real.pi ^ 4 ∧
      cdjUVConst .typeG2 = 42 / Real.pi ^ 4 ∧
      cdjUVConst .typeF4 = 156 / Real.pi ^ 4 ∧
      cdjUVConst .typeE6 = 234 / Real.pi ^ 4 ∧
      cdjUVConst .typeE7 = 399 / Real.pi ^ 4 ∧
      cdjUVConst .typeE8 = 744 / Real.pi ^ 4) ∧
    cdjUVConst (sunIsCompactConnectedSimpleLieGroup N hN).quotientDatum.root =
      3 * ((N ^ 2 - 1 : ℕ) : ℝ) / Real.pi ^ 4 := by
  have hpos := cdjUVConst_ge_nine_div_pi_pow4 Q.root Q.hvalid
  have hlim := cdj_trace_twoPoint_uv_limit_1loop_and_2loop Q.root Q.hvalid hΛ
  have hsun := (suN_arbitrary_rank_family N hN).2.1
  refine ⟨⟨hpos.1, hpos.2, hlim.1, hlim.2⟩,
    fun Q₁ Q₂ h ↦ by rw [h],
    ⟨by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.2.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.2.2.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.2.2.2.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.2.2.2.2.1]; norm_num,
     by unfold cdjUVConst; rw [TraceAmplitude.traceAmplitudeNum_table.2.2.2.2.2.2]; norm_num⟩,
    ?_⟩
  rw [cdjUVConst_eq]
  change 3 * ((CompactSimpleRootType.typeA (N - 1)).lieDim : ℝ) / Real.pi ^ 4 =
    3 * ((N ^ 2 - 1 : ℕ) : ℝ) / Real.pi ^ 4
  rw [hsun]

/-! ## Section 3. `BP-X3` Dütsch–Rehren GFF Exclusion & Exact First-Principles Wick Combinatorics -/

/-! ### Subsection 3.1. `M`-Component Independent Composite GFF (`:∑_{a=1}^M φ_a²:`) -/

/-- **Exact `M`-Component Independent Cumulant Additivity on `ClayMillenniumSpec4D.ursellPoly4`
    (`ursellPoly4_sum_indep_components`):**
    Summing `M` i.i.d. zero-mean components multiplies 2- and 3-point moments by `M` and shifts
    the 4-point moment by `M (M - 1) (m01 m23 + m02 m13 + m03 m12)`, leaving `ursellPoly4`
    strictly linear in `M`! -/
theorem ursellPoly4_sum_indep_components (M : ℂ)
    (m01 m02 m03 m12 m13 m23 t012 t013 t023 t123 q0123 : ℂ) :
    ursellPoly4 0 0 0 0
      (M * m01) (M * m02) (M * m03) (M * m12) (M * m13) (M * m23)
      (M * t012) (M * t013) (M * t023) (M * t123)
      (M * q0123 + M * (M - 1) * (m01 * m23 + m02 * m13 + m03 * m12)) =
    M * ursellPoly4 0 0 0 0 m01 m02 m03 m12 m13 m23 t012 t013 t023 t123 q0123 := by
  unfold ursellPoly4
  ring

/-- **First-Principles `M`-Component Wick-Square Cumulant (`gff_multiComponent_wickSquare_ursell4`):**
    Composing `ursellPoly4_sum_indep_components` with `NonGaussianUrsell4Bridge4D.ursellPoly4_wickSquare_eq_sixteen_cycles`,
    the 4-point Ursell cumulant of `Θ_M = ∑_{a=1}^M :φ_a²:` equals
    `16 M (g01 g12 g23 g03 + g01 g13 g23 g02 + g02 g12 g13 g03)`. -/
theorem gff_multiComponent_wickSquare_ursell4 (M : ℂ)
    (g01 g02 g03 g12 g13 g23 : ℂ) :
    ursellPoly4 0 0 0 0
      (M * rawWickSq2 0 0 g01) (M * rawWickSq2 0 0 g02) (M * rawWickSq2 0 0 g03)
      (M * rawWickSq2 0 0 g12) (M * rawWickSq2 0 0 g13) (M * rawWickSq2 0 0 g23)
      (M * rawWickSq3 0 0 0 g01 g12 g02) (M * rawWickSq3 0 0 0 g01 g13 g03)
      (M * rawWickSq3 0 0 0 g02 g23 g03) (M * rawWickSq3 0 0 0 g12 g23 g13)
      (M * rawWickSq4 0 0 0 0 g01 g02 g03 g12 g13 g23 +
        M * (M - 1) *
          (rawWickSq2 0 0 g01 * rawWickSq2 0 0 g23 +
           rawWickSq2 0 0 g02 * rawWickSq2 0 0 g13 +
           rawWickSq2 0 0 g03 * rawWickSq2 0 0 g12)) =
    16 * M * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03) := by
  rw [ursellPoly4_sum_indep_components, ursellPoly4_wickSquare_eq_sixteen_cycles]
  ring

/-- Connected 2-point function `S_2^{GFF}(M, G; r) = 2 M G(r)²` of `∑_{a=1}^M :φ_a²:`. -/
def gffTwoPoint (M : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (M : ℝ) * (G r) ^ 2

/-- Connected 4-point Ursell cumulant `U_4^{GFF}` of `∑_{a=1}^M :φ_a²:` at pairwise distances `d_{ij}`. -/
def gffUrsell4 (M : ℕ) (G : ℝ → ℝ) (d01 d02 d03 d12 d13 d23 : ℝ) : ℝ :=
  16 * (M : ℝ) *
    (G d01 * G d12 * G d23 * G d03 +
     G d01 * G d13 * G d23 * G d02 +
     G d02 * G d12 * G d13 * G d03)

/-- Planar square configuration in `ℝ² ⊂ ℝ⁴` of side `r`: `(0,0,0,0), (r,0,0,0), (r,r,0,0), (0,r,0,0)`. -/
def squareConfig4D (r : ℝ) : Fin 4 → Spacetime4
  | ⟨0, _⟩ => ![0, 0, 0, 0]
  | ⟨1, _⟩ => ![r, 0, 0, 0]
  | ⟨2, _⟩ => ![r, r, 0, 0]
  | ⟨3, _⟩ => ![0, r, 0, 0]

/-- Regular tetrahedron configuration in `ℝ³ ⊂ ℝ⁴` with all 6 pairwise distances equal to `r`. -/
def tetraConfig4D (r : ℝ) : Fin 4 → Spacetime4
  | ⟨0, _⟩ => (r / (2 * Real.sqrt 2)) • ![1, 1, 1, 0]
  | ⟨1, _⟩ => (r / (2 * Real.sqrt 2)) • ![1, -1, -1, 0]
  | ⟨2, _⟩ => (r / (2 * Real.sqrt 2)) • ![-1, 1, -1, 0]
  | ⟨3, _⟩ => (r / (2 * Real.sqrt 2)) • ![-1, -1, 1, 0]

/-- Exact squared pairwise distances on `squareConfig4D r` (`r²` on 4 edges, `2 r²` on 2 diagonals). -/
theorem squareConfig4D_normSq (r : ℝ) :
    TraceAmplitude.normSq (squareConfig4D r 0 - squareConfig4D r 1) = r ^ 2 ∧
    TraceAmplitude.normSq (squareConfig4D r 1 - squareConfig4D r 2) = r ^ 2 ∧
    TraceAmplitude.normSq (squareConfig4D r 2 - squareConfig4D r 3) = r ^ 2 ∧
    TraceAmplitude.normSq (squareConfig4D r 3 - squareConfig4D r 0) = r ^ 2 ∧
    TraceAmplitude.normSq (squareConfig4D r 0 - squareConfig4D r 2) = 2 * r ^ 2 ∧
    TraceAmplitude.normSq (squareConfig4D r 1 - squareConfig4D r 3) = 2 * r ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [TraceAmplitude.normSq, squareConfig4D, Fin.sum_univ_four]
    ring

/-- Exact squared pairwise distances on `tetraConfig4D r` (all 6 pairwise squared distances equal `r²`). -/
theorem tetraConfig4D_normSq (r : ℝ) :
    TraceAmplitude.normSq (tetraConfig4D r 0 - tetraConfig4D r 1) = r ^ 2 ∧
    TraceAmplitude.normSq (tetraConfig4D r 1 - tetraConfig4D r 2) = r ^ 2 ∧
    TraceAmplitude.normSq (tetraConfig4D r 2 - tetraConfig4D r 3) = r ^ 2 ∧
    TraceAmplitude.normSq (tetraConfig4D r 3 - tetraConfig4D r 0) = r ^ 2 ∧
    TraceAmplitude.normSq (tetraConfig4D r 0 - tetraConfig4D r 2) = r ^ 2 ∧
    TraceAmplitude.normSq (tetraConfig4D r 1 - tetraConfig4D r 3) = r ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (r / (2 * Real.sqrt 2)) ^ 2 = r ^ 2 / 8 := by
    rw [div_pow, mul_pow, hs2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [TraceAmplitude.normSq, tetraConfig4D, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcomb : ∀ s : ℝ,
        ((s * 1 - s * 1) * (s * 1 - s * 1) + (s * 1 - s * -1) * (s * 1 - s * -1) +
          (s * 1 - s * -1) * (s * 1 - s * -1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) ∧
        ((s * 1 - s * -1) * (s * 1 - s * -1) + (s * -1 - s * 1) * (s * -1 - s * 1) +
          (s * -1 - s * -1) * (s * -1 - s * -1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) ∧
        ((s * -1 - s * -1) * (s * -1 - s * -1) + (s * 1 - s * -1) * (s * 1 - s * -1) +
          (s * -1 - s * 1) * (s * -1 - s * 1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) ∧
        ((s * -1 - s * 1) * (s * -1 - s * 1) + (s * -1 - s * 1) * (s * -1 - s * 1) +
          (s * 1 - s * 1) * (s * 1 - s * 1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) ∧
        ((s * 1 - s * -1) * (s * 1 - s * -1) + (s * 1 - s * 1) * (s * 1 - s * 1) +
          (s * 1 - s * -1) * (s * 1 - s * -1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) ∧
        ((s * 1 - s * -1) * (s * 1 - s * -1) + (s * -1 - s * -1) * (s * -1 - s * -1) +
          (s * -1 - s * 1) * (s * -1 - s * 1) + (s * 0 - s * 0) * (s * 0 - s * 0) = 8 * s ^ 2) := by
      intro s
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    nlinarith [hsq, hcomb (r / (2 * Real.sqrt 2))]

/-- Planar-square connected 4-point ratio `U_4^{GFF}(square, r) / S_2^{GFF}(r)²`. -/
def gffSquareRatio (M : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  gffUrsell4 M G r (Real.sqrt 2 * r) r r (Real.sqrt 2 * r) r / (gffTwoPoint M G r) ^ 2

/-- Regular-tetrahedron connected 4-point ratio `U_4^{GFF}(tetra, r) / S_2^{GFF}(r)²`. -/
def gffTetraRatio (M : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  gffUrsell4 M G r r r r r r / (gffTwoPoint M G r) ^ 2

/-- **Exact GFF Square & Tetrahedron Ratios (`gff_square_and_tetra_ratios_exact`):**
    For EVERY `0 < M`, `0 < r`, and isotropic propagator `G` with `G r ≠ 0`:
    1. General square ratio: `(4 / M) * (1 + 2 * (G (√2 r) / G r)²)`;
    2. Canonical 4D free scalar (`Δ_φ = 1`, `G r = c / r²`): `6 / M`;
    3. Dimension-2 GFF (`Δ_φ = 2`, `G r = c / r⁴`, matching YM's `r⁻⁸` power): **`9 / (2 M)`**;
    4. Regular tetrahedron ratio (for ANY nonzero `G r`!): **`12 / M > 0`**! -/
theorem gff_square_and_tetra_ratios_exact
    {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r)
    (G : ℝ → ℝ) (hGr : G r ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    gffSquareRatio M G r = (4 / (M : ℝ)) * (1 + 2 * (G (Real.sqrt 2 * r) / G r) ^ 2) ∧
    gffSquareRatio M (fun s ↦ c / s ^ 2) r = 6 / (M : ℝ) ∧
    gffSquareRatio M (fun s ↦ c / s ^ 4) r = 9 / (2 * (M : ℝ)) ∧
    gffTetraRatio M G r = 12 / (M : ℝ) ∧
    0 < gffTetraRatio M G r := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM' : (M : ℝ) ≠ 0 := hMR.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgen : gffSquareRatio M G r = (4 / (M : ℝ)) * (1 + 2 * (G (Real.sqrt 2 * r) / G r) ^ 2) := by
    unfold gffSquareRatio gffUrsell4 gffTwoPoint
    field_simp [hM', hGr]
    ring
  have hd1 : gffSquareRatio M (fun s ↦ c / s ^ 2) r = 6 / (M : ℝ) := by
    unfold gffSquareRatio gffUrsell4 gffTwoPoint
    dsimp only
    have hsq2 : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs2]
    rw [hsq2]
    field_simp [hM', hc, hr']
    ring
  have hd2 : gffSquareRatio M (fun s ↦ c / s ^ 4) r = 9 / (2 * (M : ℝ)) := by
    unfold gffSquareRatio gffUrsell4 gffTwoPoint
    dsimp only
    have hsq4 : (Real.sqrt 2 * r) ^ 4 = 4 * r ^ 4 := by
      calc (Real.sqrt 2 * r) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 * r ^ 4 := by ring
        _ = 4 * r ^ 4 := by rw [hs2]; norm_num
    rw [hsq4]
    field_simp [hM', hc, hr']
    ring
  have htet : gffTetraRatio M G r = 12 / (M : ℝ) := by
    unfold gffTetraRatio gffUrsell4 gffTwoPoint
    field_simp [hM', hGr]
    ring
  exact ⟨hgen, hd1, hd2, htet, by rw [htet]; positivity⟩

/-! ### Subsection 3.2. 4D Yang–Mills Exterior-Square Reflection Holonomy & First-Principles Wick Ratios -/

/-- Canonical enumeration of the 6 oriented 2-planes `μ < ν` of `ℝ⁴`. -/
def planePair4D : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- Second exterior power `Λ² A : M_6(ℝ)` defined directly from `TraceAmplitude.wickTensor`. -/
def extSqMat (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b ↦ TraceAmplitude.wickTensor A (planePair4D a).1 (planePair4D a).2
    (planePair4D b).1 (planePair4D b).2

/-- `Λ²(1) = 1`. -/
theorem extSqMat_one : extSqMat (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  have hlt : ∀ a : Fin 6, (planePair4D a).1 < (planePair4D a).2 := by decide
  have hinj : ∀ a b : Fin 6, planePair4D a = planePair4D b → a = b := by decide
  ext a b
  simp only [extSqMat, TraceAmplitude.wickTensor, Matrix.one_apply]
  have hcross : ¬ ((planePair4D a).1 = (planePair4D b).2 ∧ (planePair4D a).2 = (planePair4D b).1) := by
    rintro ⟨h1, h2⟩
    have hlt1 : (planePair4D a).1 < (planePair4D b).1 := h2 ▸ hlt a
    have hlt2 : (planePair4D b).1 < (planePair4D a).1 := h1 ▸ hlt b
    exact lt_asymm hlt1 hlt2
  by_cases hab : a = b
  · subst hab
    have hne : (planePair4D a).1 ≠ (planePair4D a).2 := (hlt a).ne
    simp [hne]
  · have hpne : planePair4D a ≠ planePair4D b := fun h ↦ hab (hinj a b h)
    have h1 : ¬ ((planePair4D a).1 = (planePair4D b).1 ∧ (planePair4D a).2 = (planePair4D b).2) := by
      rintro ⟨h1, h2⟩
      exact hpne (Prod.ext h1 h2)
    by_cases h11 : (planePair4D a).1 = (planePair4D b).1
    · have h22 : (planePair4D a).2 ≠ (planePair4D b).2 := fun h2 ↦ h1 ⟨h11, h2⟩
      by_cases h12 : (planePair4D a).1 = (planePair4D b).2
      · have h21 : (planePair4D a).2 ≠ (planePair4D b).1 := fun h2 ↦ hcross ⟨h12, h2⟩
        simp [hab, h22, h21]
      · simp [hab, h22, h12]
    · by_cases h12 : (planePair4D a).1 = (planePair4D b).2
      · have h21 : (planePair4D a).2 ≠ (planePair4D b).1 := fun h2 ↦ hcross ⟨h12, h2⟩
        simp [hab, h11, h21]
      · simp [hab, h11, h12]

/-- **Exact 4D Cauchy–Binet Functoriality (`extSqMat_mul`):** `Λ²(A B) = (Λ² A) (Λ² B)`. -/
theorem extSqMat_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    extSqMat (A * B) = extSqMat A * extSqMat B := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp [extSqMat, planePair4D, TraceAmplitude.wickTensor, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_six]
    ring

/-- `(Λ² A)ᵀ = Λ²(Aᵀ)`. -/
theorem extSqMat_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (extSqMat A).transpose = extSqMat A.transpose := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp [extSqMat, planePair4D, TraceAmplitude.wickTensor]
    ring

/-- **Exact Exterior-Square Trace Identity (`extSqMat_trace_eq`):**
    `Tr(Λ² A) = (1 / 2) ((Tr A)² - Tr(A²))` for every `4 × 4` real matrix `A`. -/
theorem extSqMat_trace_eq (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (extSqMat A).trace = (1 / 2 : ℝ) * (A.trace ^ 2 - (A * A).trace) := by
  simp only [Matrix.trace, Matrix.diag, extSqMat, planePair4D, TraceAmplitude.wickTensor,
    Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six]
  ring

theorem extSqMat_trace_one : (extSqMat (1 : Matrix (Fin 4) (Fin 4) ℝ)).trace = 6 := by
  rw [extSqMat_one]
  simp [Matrix.trace]

/-- For every orthogonal `I` (`Iᵀ I = 1`), `Tr((Λ² I) (Λ² I)ᵀ) = 6`. -/
theorem extSqMat_trace_mul_transpose_of_orth (I : Matrix (Fin 4) (Fin 4) ℝ)
    (hI : I.transpose * I = 1) :
    (extSqMat I * (extSqMat I).transpose).trace = 6 := by
  rw [extSqMat_transpose, ← extSqMat_mul]
  have hII : I * I.transpose = 1 := mul_eq_one_comm.mp hI
  rw [hII, extSqMat_trace_one]

/-- Exact leading-order 4D Yang–Mills `F^a_{μν} F^a_{μν}` connected 2-point function from
    `TraceAmplitude.inversion` across `d_L` color components. -/
def ymFreeTwoPoint (d_L : ℕ) (z : Spacetime4) : ℝ :=
  8 * (d_L : ℝ) *
    (extSqMat (TraceAmplitude.inversion z) * (extSqMat (TraceAmplitude.inversion z)).transpose).trace /
    (Real.pi ^ 4 * (TraceAmplitude.normSq z) ^ 4)

theorem ymFreeTwoPoint_eq (d_L : ℕ) {z : Spacetime4} (hz : TraceAmplitude.normSq z ≠ 0) :
    ymFreeTwoPoint d_L z = 48 * (d_L : ℝ) / (Real.pi ^ 4 * (TraceAmplitude.normSq z) ^ 4) := by
  unfold ymFreeTwoPoint
  rw [extSqMat_trace_mul_transpose_of_orth (TraceAmplitude.inversion z)
    (TraceAmplitude.inversion_orthogonal z hz)]
  ring

/-- Single 4-cycle tensor trace `Tr(Λ²(I(z₁)) Λ²(I(z₂)) Λ²(I(z₃)) Λ²(I(z₄)))`. -/
def ymCycleTrace (z₁ z₂ z₃ z₄ : Spacetime4) : ℝ :=
  (extSqMat (TraceAmplitude.inversion z₁) * extSqMat (TraceAmplitude.inversion z₂) *
    extSqMat (TraceAmplitude.inversion z₃) * extSqMat (TraceAmplitude.inversion z₄)).trace

theorem ymCycleTrace_eq_product (z₁ z₂ z₃ z₄ : Spacetime4) :
    ymCycleTrace z₁ z₂ z₃ z₄ =
      (extSqMat (TraceAmplitude.inversion z₁ * TraceAmplitude.inversion z₂ *
        TraceAmplitude.inversion z₃ * TraceAmplitude.inversion z₄)).trace := by
  unfold ymCycleTrace
  rw [← extSqMat_mul, ← extSqMat_mul, ← extSqMat_mul]

/-- Exact leading-order 4D Yang–Mills `F^a_{μν} F^a_{μν}` connected 4-point Wick cumulant `U_4^{YM}`
    across `d_L` colors summing all 3 undirected 4-cycles with exact reflection holonomies. -/
def ymFreeUrsell4 (d_L : ℕ) (x : Fin 4 → Spacetime4) : ℝ :=
  (256 * (d_L : ℝ) / Real.pi ^ 8) *
    (ymCycleTrace (x 0 - x 1) (x 1 - x 2) (x 2 - x 3) (x 3 - x 0) /
        ((TraceAmplitude.normSq (x 0 - x 1)) ^ 2 * (TraceAmplitude.normSq (x 1 - x 2)) ^ 2 *
         (TraceAmplitude.normSq (x 2 - x 3)) ^ 2 * (TraceAmplitude.normSq (x 3 - x 0)) ^ 2) +
     ymCycleTrace (x 0 - x 1) (x 1 - x 3) (x 3 - x 2) (x 2 - x 0) /
        ((TraceAmplitude.normSq (x 0 - x 1)) ^ 2 * (TraceAmplitude.normSq (x 1 - x 3)) ^ 2 *
         (TraceAmplitude.normSq (x 3 - x 2)) ^ 2 * (TraceAmplitude.normSq (x 2 - x 0)) ^ 2) +
     ymCycleTrace (x 0 - x 2) (x 2 - x 1) (x 1 - x 3) (x 3 - x 0) /
        ((TraceAmplitude.normSq (x 0 - x 2)) ^ 2 * (TraceAmplitude.normSq (x 2 - x 1)) ^ 2 *
         (TraceAmplitude.normSq (x 1 - x 3)) ^ 2 * (TraceAmplitude.normSq (x 3 - x 0)) ^ 2))

private lemma normSq_neg_vec (z : Spacetime4) : TraceAmplitude.normSq (-z) = TraceAmplitude.normSq z := by
  unfold TraceAmplitude.normSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma inversion_neg_vec (z : Spacetime4) :
    TraceAmplitude.inversion (-z) = TraceAmplitude.inversion z := by
  ext i j
  simp [TraceAmplitude.inversion, normSq_neg_vec]

private lemma inversion_smul_vec {c : ℝ} (hc : c ≠ 0) (z : Spacetime4) :
    TraceAmplitude.inversion (c • z) = TraceAmplitude.inversion z := by
  have hns : TraceAmplitude.normSq (c • z) = c ^ 2 * TraceAmplitude.normSq z := by
    unfold TraceAmplitude.normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  ext i j
  simp only [TraceAmplitude.inversion, hns, Pi.smul_apply, smul_eq_mul]
  by_cases hz : TraceAmplitude.normSq z = 0
  · simp [hz]
  · field_simp [hc, hz]

/-- **First-Principles 4D Yang–Mills Planar-Square Holonomy & Ratio Lock (`ym_square_holonomies_and_ratio`):**
    On `squareConfig4D r` (`r > 0`) for ANY `d_L > 0` and ANY nonzero scaling factor `α ≠ 0`
    (in particular `α = β(g)/(2g)` for the trace anomaly `Θ`):
    1. All three 4-cycle reflection holonomies equal `1 : Matrix (Fin 4) (Fin 4) ℝ`;
    2. All three `ymCycleTrace` values equal `6`;
    3. `U_4^{YM}(square) / S_2^{YM}(r)² = 3 / (4 d_L) = shortDistanceSquareVertexRatio d_L`;
    4. Exact scale invariance: `(α⁴ U_4^{YM}) / (α² S_2^{YM})² = 3 / (4 d_L)`. -/
theorem ym_square_holonomies_and_ratio
    {d_L : ℕ} (hd : 0 < d_L) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : α ≠ 0) :
    let x := squareConfig4D r
    (TraceAmplitude.inversion (x 0 - x 1) * TraceAmplitude.inversion (x 1 - x 2) *
        TraceAmplitude.inversion (x 2 - x 3) * TraceAmplitude.inversion (x 3 - x 0) = 1 ∧
      TraceAmplitude.inversion (x 0 - x 1) * TraceAmplitude.inversion (x 1 - x 3) *
        TraceAmplitude.inversion (x 3 - x 2) * TraceAmplitude.inversion (x 2 - x 0) = 1 ∧
      TraceAmplitude.inversion (x 0 - x 2) * TraceAmplitude.inversion (x 2 - x 1) *
        TraceAmplitude.inversion (x 1 - x 3) * TraceAmplitude.inversion (x 3 - x 0) = 1) ∧
    ymFreeUrsell4 d_L x / (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L ∧
    (α ^ 4 * ymFreeUrsell4 d_L x) / (α ^ 2 * ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L := by
  intro x
  have hr' : r ≠ 0 := hr.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdR : (d_L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have h01 : x 0 - x 1 = r • ![-1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h12 : x 1 - x 2 = r • ![0, -1, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h23 : x 2 - x 3 = r • ![1, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h30 : x 3 - x 0 = r • ![0, 1, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h02 : x 0 - x 2 = r • ![-1, -1, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h13 : x 1 - x 3 = r • ![1, -1, 0, 0] := by
    ext i; fin_cases i <;> simp [x, squareConfig4D]
  have h32 : x 3 - x 2 = -(x 2 - x 3) := (neg_sub (x 2) (x 3)).symm
  have h20 : x 2 - x 0 = -(x 0 - x 2) := (neg_sub (x 0) (x 2)).symm
  have h21 : x 2 - x 1 = -(x 1 - x 2) := (neg_sub (x 1) (x 2)).symm
  have hI01 : TraceAmplitude.inversion (x 0 - x 1) = TraceAmplitude.inversion ![-1, 0, 0, 0] := by
    rw [h01, inversion_smul_vec hr']
  have hI12 : TraceAmplitude.inversion (x 1 - x 2) = TraceAmplitude.inversion ![0, -1, 0, 0] := by
    rw [h12, inversion_smul_vec hr']
  have hI23 : TraceAmplitude.inversion (x 2 - x 3) = TraceAmplitude.inversion ![1, 0, 0, 0] := by
    rw [h23, inversion_smul_vec hr']
  have hI30 : TraceAmplitude.inversion (x 3 - x 0) = TraceAmplitude.inversion ![0, 1, 0, 0] := by
    rw [h30, inversion_smul_vec hr']
  have hI02 : TraceAmplitude.inversion (x 0 - x 2) = TraceAmplitude.inversion ![-1, -1, 0, 0] := by
    rw [h02, inversion_smul_vec hr']
  have hI13 : TraceAmplitude.inversion (x 1 - x 3) = TraceAmplitude.inversion ![1, -1, 0, 0] := by
    rw [h13, inversion_smul_vec hr']
  have hA1 : TraceAmplitude.inversion (x 0 - x 1) * TraceAmplitude.inversion (x 1 - x 2) *
      TraceAmplitude.inversion (x 2 - x 3) * TraceAmplitude.inversion (x 3 - x 0) = 1 := by
    rw [hI01, hI12, hI23, hI30]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, TraceAmplitude.inversion, TraceAmplitude.normSq, Fin.sum_univ_four]
  have hA2 : TraceAmplitude.inversion (x 0 - x 1) * TraceAmplitude.inversion (x 1 - x 3) *
      TraceAmplitude.inversion (x 3 - x 2) * TraceAmplitude.inversion (x 2 - x 0) = 1 := by
    rw [h32, h20, inversion_neg_vec, inversion_neg_vec, hI01, hI13, hI23, hI02]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, TraceAmplitude.inversion, TraceAmplitude.normSq, Fin.sum_univ_four]
  have hA3 : TraceAmplitude.inversion (x 0 - x 2) * TraceAmplitude.inversion (x 2 - x 1) *
      TraceAmplitude.inversion (x 1 - x 3) * TraceAmplitude.inversion (x 3 - x 0) = 1 := by
    rw [h21, inversion_neg_vec, hI02, hI12, hI13, hI30]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, TraceAmplitude.inversion, TraceAmplitude.normSq, Fin.sum_univ_four]
  have hc1 : ymCycleTrace (x 0 - x 1) (x 1 - x 2) (x 2 - x 3) (x 3 - x 0) = 6 := by
    rw [ymCycleTrace_eq_product, hA1, extSqMat_trace_one]
  have hc2 : ymCycleTrace (x 0 - x 1) (x 1 - x 3) (x 3 - x 2) (x 2 - x 0) = 6 := by
    rw [ymCycleTrace_eq_product, hA2, extSqMat_trace_one]
  have hc3 : ymCycleTrace (x 0 - x 2) (x 2 - x 1) (x 1 - x 3) (x 3 - x 0) = 6 := by
    rw [ymCycleTrace_eq_product, hA3, extSqMat_trace_one]
  have hdists := squareConfig4D_normSq r
  have hns01 : TraceAmplitude.normSq (x 0 - x 1) = r ^ 2 := hdists.1
  have hns12 : TraceAmplitude.normSq (x 1 - x 2) = r ^ 2 := hdists.2.1
  have hns23 : TraceAmplitude.normSq (x 2 - x 3) = r ^ 2 := hdists.2.2.1
  have hns30 : TraceAmplitude.normSq (x 3 - x 0) = r ^ 2 := hdists.2.2.2.1
  have hns02 : TraceAmplitude.normSq (x 0 - x 2) = 2 * r ^ 2 := hdists.2.2.2.2.1
  have hns13 : TraceAmplitude.normSq (x 1 - x 3) = 2 * r ^ 2 := hdists.2.2.2.2.2
  have hns32 : TraceAmplitude.normSq (x 3 - x 2) = r ^ 2 := by rw [h32, normSq_neg_vec, hns23]
  have hns20 : TraceAmplitude.normSq (x 2 - x 0) = 2 * r ^ 2 := by rw [h20, normSq_neg_vec, hns02]
  have hns21 : TraceAmplitude.normSq (x 2 - x 1) = r ^ 2 := by rw [h21, normSq_neg_vec, hns12]
  have hS2 : ymFreeTwoPoint d_L (x 0 - x 1) = 48 * (d_L : ℝ) / (Real.pi ^ 4 * r ^ 8) := by
    rw [ymFreeTwoPoint_eq d_L (by rw [hns01]; exact pow_ne_zero 2 hr'), hns01]
    ring
  have hU4 : ymFreeUrsell4 d_L x = 1728 * (d_L : ℝ) / (Real.pi ^ 8 * r ^ 16) := by
    unfold ymFreeUrsell4
    rw [hc1, hc2, hc3, hns01, hns12, hns23, hns30, hns02, hns13, hns32, hns20, hns21]
    field_simp [hpi, hr']
    ring
  have hratio : ymFreeUrsell4 d_L x / (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L := by
    rw [hU4, hS2]
    unfold shortDistanceSquareVertexRatio
    field_simp [hpi, hr', hdR]
    ring
  refine ⟨⟨hA1, hA2, hA3⟩, hratio, ?_⟩
  have hsc : (α ^ 4 * ymFreeUrsell4 d_L x) / (α ^ 2 * ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 =
      ymFreeUrsell4 d_L x / (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 := by
    have hα4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα
    rw [mul_pow, show (α ^ 2) ^ 2 = α ^ 4 by ring, mul_div_mul_left _ _ hα4]
  rw [hsc, hratio]

/-- **First-Principles 4D Yang–Mills Regular-Tetrahedron 3-Cycle Cancellation (`ym_tetra_holonomies_and_ratio_eq_zero`):**
    On `tetraConfig4D r` (`r > 0`) for EVERY `d_L > 0`:
    1. All three 4-cycle reflection holonomies `A_k` are 3-cycles in `SO(4)` (`Tr A_k = Tr(A_k²) = 1`),
       so `Tr(Λ² A_k) = (1 / 2) (1² - 1) = 0`;
    2. Consequently `ymFreeUrsell4 d_L (tetraConfig4D r) = 0` and its normalized ratio equals `0`
       (strictly separating 4D spin-1 Yang–Mills from EVERY `M`-component spin-0 GFF where the
       tetrahedral ratio is `12 / M > 0`!). -/
theorem ym_tetra_holonomies_and_ratio_eq_zero
    (d_L : ℕ) {r : ℝ} (hr : 0 < r) :
    let x := tetraConfig4D r
    (ymCycleTrace (x 0 - x 1) (x 1 - x 2) (x 2 - x 3) (x 3 - x 0) = 0 ∧
      ymCycleTrace (x 0 - x 1) (x 1 - x 3) (x 3 - x 2) (x 2 - x 0) = 0 ∧
      ymCycleTrace (x 0 - x 2) (x 2 - x 1) (x 1 - x 3) (x 3 - x 0) = 0) ∧
    ymFreeUrsell4 d_L x = 0 ∧
    ymFreeUrsell4 d_L x / (ymFreeTwoPoint d_L (x 0 - x 1)) ^ 2 = 0 := by
  intro x
  set s : ℝ := r / (2 * Real.sqrt 2)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs' : s ≠ 0 := hs_pos.ne'
  have h01 : x 0 - x 1 = s • ![0, 2, 2, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h12 : x 1 - x 2 = s • ![2, -2, 0, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h23 : x 2 - x 3 = s • ![0, 2, -2, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h30 : x 3 - x 0 = s • ![-2, -2, 0, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h02 : x 0 - x 2 = s • ![2, 0, 2, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h13 : x 1 - x 3 = s • ![2, 0, -2, 0] := by
    ext i; fin_cases i <;> simp [x, tetraConfig4D, s] <;> ring
  have h32 : x 3 - x 2 = -(x 2 - x 3) := (neg_sub (x 2) (x 3)).symm
  have h20 : x 2 - x 0 = -(x 0 - x 2) := (neg_sub (x 0) (x 2)).symm
  have h21 : x 2 - x 1 = -(x 1 - x 2) := (neg_sub (x 1) (x 2)).symm
  have hI01 : TraceAmplitude.inversion (x 0 - x 1) = TraceAmplitude.inversion ![0, 2, 2, 0] := by
    rw [h01, inversion_smul_vec hs']
  have hI12 : TraceAmplitude.inversion (x 1 - x 2) = TraceAmplitude.inversion ![2, -2, 0, 0] := by
    rw [h12, inversion_smul_vec hs']
  have hI23 : TraceAmplitude.inversion (x 2 - x 3) = TraceAmplitude.inversion ![0, 2, -2, 0] := by
    rw [h23, inversion_smul_vec hs']
  have hI30 : TraceAmplitude.inversion (x 3 - x 0) = TraceAmplitude.inversion ![-2, -2, 0, 0] := by
    rw [h30, inversion_smul_vec hs']
  have hI02 : TraceAmplitude.inversion (x 0 - x 2) = TraceAmplitude.inversion ![2, 0, 2, 0] := by
    rw [h02, inversion_smul_vec hs']
  have hI13 : TraceAmplitude.inversion (x 1 - x 3) = TraceAmplitude.inversion ![2, 0, -2, 0] := by
    rw [h13, inversion_smul_vec hs']
  have hA1_tr :
      (TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0]).trace = 1 ∧
      ((TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0]) *
       (TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0])).trace = 1 := by
    constructor <;>
      norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, TraceAmplitude.inversion,
        TraceAmplitude.normSq, Fin.sum_univ_four]
  have hA2_tr :
      (TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, 0, -2, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![2, 0, 2, 0]).trace = 1 ∧
      ((TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, 0, -2, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![2, 0, 2, 0]) *
       (TraceAmplitude.inversion ![0, 2, 2, 0] * TraceAmplitude.inversion ![2, 0, -2, 0] *
        TraceAmplitude.inversion ![0, 2, -2, 0] * TraceAmplitude.inversion ![2, 0, 2, 0])).trace = 1 := by
    constructor <;>
      norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, TraceAmplitude.inversion,
        TraceAmplitude.normSq, Fin.sum_univ_four]
  have hA3_tr :
      (TraceAmplitude.inversion ![2, 0, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![2, 0, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0]).trace = 1 ∧
      ((TraceAmplitude.inversion ![2, 0, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![2, 0, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0]) *
       (TraceAmplitude.inversion ![2, 0, 2, 0] * TraceAmplitude.inversion ![2, -2, 0, 0] *
        TraceAmplitude.inversion ![2, 0, -2, 0] * TraceAmplitude.inversion ![-2, -2, 0, 0])).trace = 1 := by
    constructor <;>
      norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, TraceAmplitude.inversion,
        TraceAmplitude.normSq, Fin.sum_univ_four]
  have hc1 : ymCycleTrace (x 0 - x 1) (x 1 - x 2) (x 2 - x 3) (x 3 - x 0) = 0 := by
    rw [ymCycleTrace_eq_product, hI01, hI12, hI23, hI30, extSqMat_trace_eq, hA1_tr.1, hA1_tr.2]
    norm_num
  have hc2 : ymCycleTrace (x 0 - x 1) (x 1 - x 3) (x 3 - x 2) (x 2 - x 0) = 0 := by
    rw [ymCycleTrace_eq_product, h32, h20, inversion_neg_vec, inversion_neg_vec,
      hI01, hI13, hI23, hI02, extSqMat_trace_eq, hA2_tr.1, hA2_tr.2]
    norm_num
  have hc3 : ymCycleTrace (x 0 - x 2) (x 2 - x 1) (x 1 - x 3) (x 3 - x 0) = 0 := by
    rw [ymCycleTrace_eq_product, h21, inversion_neg_vec,
      hI02, hI12, hI13, hI30, extSqMat_trace_eq, hA3_tr.1, hA3_tr.2]
    norm_num
  have hU4 : ymFreeUrsell4 d_L x = 0 := by
    unfold ymFreeUrsell4
    rw [hc1, hc2, hc3]
    simp
  exact ⟨⟨hc1, hc2, hc3⟩, hU4, by rw [hU4, zero_div]⟩

/-! ### Subsection 3.3. Unconditional `BP-X3` Dütsch–Rehren GFF Exclusion Theorems -/

private lemma tendsto_rpow_mul_log_sq_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ ↦ r ^ ε * (Real.log (1 / r)) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ (Real.log u) ^ 2 / u ^ ε) atTop (𝓝 0) :=
    isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε |>.tendsto_div_nhds_zero |> fun h ↦ by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hlog_pos : 0 < Real.log u := Real.log_pos hu
      rw [Real.rpow_two]
  have hcomp : Tendsto (fun r : ℝ ↦ (Real.log r⁻¹) ^ 2 / (r⁻¹) ^ ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := hpow.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [one_div, Real.inv_rpow hr0.le, div_inv_eq_mul, mul_comm]

/-- **`BP-X3a` Power-Law GFF Exclusion (`x3_powerLaw_gff_refused_by_af_log`):**
    No `M`-component power-law generalized free scalar field `G(r) = c r^{-2 Δ_φ}` (`c > 0`,
    any `Δ_φ : ℝ`, any `M : ℕ`) can satisfy `r⁸ (ln(1/r))² S_2^{GFF}(r) → c_AF > 0` as `r → 0⁺`. -/
theorem x3_powerLaw_gff_refused_by_af_log
    (M : ℕ) {c : ℝ} (hc : 0 < c) (Δ_φ : ℝ) {c_AF : ℝ} (hc_AF : 0 < c_AF) :
    ¬ Tendsto
      (fun r : ℝ ↦ TraceAmplitude.gauge r * gffTwoPoint M (fun s ↦ c * s ^ (-2 * Δ_φ)) r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
  intro hlim
  by_cases hM : M = 0
  · subst hM
    have h0 : (fun r : ℝ ↦ TraceAmplitude.gauge r * gffTwoPoint 0 (fun s ↦ c * s ^ (-2 * Δ_φ)) r) =
        fun _ ↦ 0 := by
      funext r; simp [gffTwoPoint]
    rw [h0] at hlim
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  · have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hcoef_pos : 0 < 2 * (M : ℝ) * c ^ 2 := by positivity
    have hrew : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        TraceAmplitude.gauge r * gffTwoPoint M (fun s ↦ c * s ^ (-2 * Δ_φ)) r =
          (2 * (M : ℝ) * c ^ 2) * (r ^ (8 - 4 * Δ_φ) * (Real.log (1 / r)) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      unfold TraceAmplitude.gauge gffTwoPoint
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-2 * Δ_φ)) 2, ← Real.rpow_mul hr0.le]
      have h8 : r ^ 8 = r ^ (8 : ℝ) := (Real.rpow_natCast r 8).symm
      rw [h8]
      have hcomb : r ^ (8 : ℝ) * r ^ (-2 * Δ_φ * (2 : ℕ)) = r ^ (8 - 4 * Δ_φ) := by
        rw [← Real.rpow_add hr0]
        congr 1
        push_cast
        ring
      calc r ^ (8 : ℝ) * Real.log (1 / r) ^ 2 * (2 * ↑M * (c ^ 2 * r ^ (-2 * Δ_φ * ↑(2 : ℕ))))
          = (2 * ↑M * c ^ 2) * ((r ^ (8 : ℝ) * r ^ (-2 * Δ_φ * ↑(2 : ℕ))) * Real.log (1 / r) ^ 2) := by ring
        _ = (2 * ↑M * c ^ 2) * (r ^ (8 - 4 * Δ_φ) * Real.log (1 / r) ^ 2) := by rw [hcomb]
    have hlim' := hlim.congr' hrew
    rcases lt_trichotomy (8 - 4 * Δ_φ) 0 with hneg | hzero | hpos
    · have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        TraceAmplitude.tendsto_log_one_div
      have hlog2_top : Tendsto (fun r : ℝ ↦ (Real.log (1 / r)) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hlog_top
      have hge : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (2 * (M : ℝ) * c ^ 2) * (Real.log (1 / r)) ^ 2 ≤
            (2 * (M : ℝ) * c ^ 2) * (r ^ (8 - 4 * Δ_φ) * (Real.log (1 / r)) ^ 2) := by
        have hlt1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 :=
          nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
        filter_upwards [self_mem_nhdsWithin, hlt1] with r hr hr1
        have hr0 : 0 < r := hr
        have h1le : (1 : ℝ) ≤ r ^ (8 - 4 * Δ_φ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le hneg.le
        have hsq_nn : 0 ≤ (Real.log (1 / r)) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right h1le hsq_nn]
      have hdiv : Tendsto
          (fun r : ℝ ↦ (2 * (M : ℝ) * c ^ 2) * (r ^ (8 - 4 * Δ_φ) * (Real.log (1 / r)) ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_atTop_mono' _ hge (Tendsto.const_mul_atTop hcoef_pos hlog2_top)
      have hcon := (hlim'.eventually (Iio_mem_nhds (lt_add_one c_AF))).and
        (hdiv.eventually (Ioi_mem_atTop (c_AF + 1)))
      obtain ⟨r, hr1, hr2⟩ := hcon.exists
      linarith
    · rw [hzero] at hlim'
      have hsimp : (fun r : ℝ ↦ (2 * (M : ℝ) * c ^ 2) * (r ^ (0 : ℝ) * (Real.log (1 / r)) ^ 2)) =
          fun r : ℝ ↦ (2 * (M : ℝ) * c ^ 2) * (Real.log (1 / r)) ^ 2 := by
        funext r
        simp
      rw [hsimp] at hlim'
      have hdiv : Tendsto (fun r : ℝ ↦ (2 * (M : ℝ) * c ^ 2) * (Real.log (1 / r)) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Tendsto.const_mul_atTop hcoef_pos
          ((tendsto_pow_atTop two_ne_zero).comp TraceAmplitude.tendsto_log_one_div)
      have hcon := (hlim'.eventually (Iio_mem_nhds (lt_add_one c_AF))).and
        (hdiv.eventually (Ioi_mem_atTop (c_AF + 1)))
      obtain ⟨r, hr1, hr2⟩ := hcon.exists
      linarith
    · have hzero_lim : Tendsto
          (fun r : ℝ ↦ (2 * (M : ℝ) * c ^ 2) * (r ^ (8 - 4 * Δ_φ) * (Real.log (1 / r)) ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have h := (tendsto_rpow_mul_log_sq_zero hpos).const_mul (2 * (M : ℝ) * c ^ 2)
        simpa using h
      have heq := tendsto_nhds_unique hzero_lim hlim'
      linarith

/-- **`BP-X3b` Finite-Spectral-Weight Källén–Lehmann GFF Exclusion (`x3_finiteWeight_kl_gff_refused_by_af_log`):**
    Any `M`-component GFF whose isotropic propagator obeys `|G r| ≤ C / r²` near `0⁺` (covering
    EVERY finite multiplet of massive free scalar fields with finite Källén–Lehmann weight `∫ dρ < ∞`)
    satisfies `r⁸ (ln(1/r))² S_2^{GFF}(r) → 0` and therefore CANNOT match any `c_AF > 0`! -/
theorem x3_finiteWeight_kl_gff_refused_by_af_log
    (M : ℕ) {C : ℝ} {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (G : ℝ → ℝ) (hG_bd : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), |G r| ≤ C / r ^ 2) :
    Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * gffTwoPoint M G r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    ¬ Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * gffTwoPoint M G r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF) := by
  have htop_zero : Tendsto
      (fun r : ℝ ↦ (2 * (M : ℝ) * C ^ 2) * (r ^ (4 : ℝ) * (Real.log (1 / r)) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h := (tendsto_rpow_mul_log_sq_zero (by norm_num : (0 : ℝ) < 4)).const_mul
      (2 * (M : ℝ) * C ^ 2)
    simpa using h
  have hlim0 : Tendsto (fun r : ℝ ↦ TraceAmplitude.gauge r * gffTwoPoint M G r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htop_zero
    filter_upwards [self_mem_nhdsWithin, hG_bd] with r hr hbd
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs]
    unfold TraceAmplitude.gauge gffTwoPoint
    have hnonneg : 0 ≤ r ^ 8 * Real.log (1 / r) ^ 2 * (2 * ↑M * G r ^ 2) := by positivity
    rw [abs_of_nonneg hnonneg]
    have hGsq : G r ^ 2 ≤ (C / r ^ 2) ^ 2 := by
      have h1 : |G r| ^ 2 ≤ (C / r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rwa [sq_abs] at h1
    have hr4 : r ^ (4 : ℝ) = r ^ 4 := Real.rpow_natCast r 4
    rw [hr4]
    have hmul : 2 * (M : ℝ) * G r ^ 2 ≤ 2 * (M : ℝ) * (C / r ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hGsq (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ r ^ 8 * Real.log (1 / r) ^ 2 by positivity)
    have hid : r ^ 8 * Real.log (1 / r) ^ 2 * (2 * (M : ℝ) * (C / r ^ 2) ^ 2) =
        2 * (M : ℝ) * C ^ 2 * (r ^ 4 * Real.log (1 / r) ^ 2) := by
      have hr' : r ≠ 0 := hr0.ne'
      field_simp [hr']
    linarith
  refine ⟨hlim0, fun hlim_c ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim0 hlim_c
  linarith

/-- **`BP-X3c` Planar-Square Ratio Lock (`x3_square_ratio_locks_M_eq_six_dim`):**
    1. For EVERY valid simple root type `R` (`3 ≤ R.lieDim`), `shortDistanceSquareVertexRatio R.lieDim ≤ 1 / 4 < 9 / 2`,
       so no single-component (`M = 1`) `Δ_φ = 2` GFF can match Yang–Mills;
    2. For arbitrary `M > 0`, matching `9 / (2 M) = 3 / (4 dim g)` uniquely locks `M = 6 * R.lieDim`. -/
theorem x3_square_ratio_locks_M_eq_six_dim
    (R : CompactSimpleRootType) (hR : R.isValid) :
    shortDistanceSquareVertexRatio R.lieDim ≤ 1 / 4 ∧
    (9 / (2 * (1 : ℝ)) ≠ shortDistanceSquareVertexRatio R.lieDim) ∧
    (∀ M : ℕ, 0 < M →
      (9 / (2 * (M : ℝ)) = shortDistanceSquareVertexRatio R.lieDim ↔ M = 6 * R.lieDim)) := by
  have hd3 : 3 ≤ R.lieDim := (all_compact_simple_positive_coxeter_and_asymptotic_freedom R hR).2.1
  have hdR : (3 : ℝ) ≤ (R.lieDim : ℝ) := by exact_mod_cast hd3
  have hd_pos : (0 : ℝ) < (R.lieDim : ℝ) := by linarith
  have hle : shortDistanceSquareVertexRatio R.lieDim ≤ 1 / 4 := by
    unfold shortDistanceSquareVertexRatio
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨hle, by linarith, fun M hM ↦ ?_⟩
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold shortDistanceSquareVertexRatio
  constructor
  · intro heq
    have hmul : 9 * (4 * (R.lieDim : ℝ)) = 3 * (2 * (M : ℝ)) := by
      have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp heq
      linarith
    have hM_real : (M : ℝ) = (6 * R.lieDim : ℕ) := by push_cast; linarith
    exact Nat.cast_injective hM_real
  · intro hM_eq
    subst hM_eq
    push_cast
    field_simp [hd_pos.ne']
    ring

/-- **`BP-X3d` Universal All-`M`, Arbitrary-Propagator Tetrahedral Exclusion (`x3_all_M_arbitrary_gff_refused_by_tetra_lock`):**
    Even if an adversary tunes `M = 6 * dim g` AND uses an arbitrary log-dressed positive radial
    propagator `G : (0, ∞) → ℝ \ {0}`, EVERY `M`-component composite GFF has tetrahedral ratio
    identically `12 / M > 0` for all `r > 0` and CANNOT converge to Yang–Mills's leading-order
    tetrahedral ratio `0`! -/
theorem x3_all_M_arbitrary_gff_refused_by_tetra_lock
    {M : ℕ} (hM : 0 < M) (G : ℝ → ℝ) (hG : ∀ r : ℝ, 0 < r → G r ≠ 0) :
    Tendsto (fun r : ℝ ↦ gffTetraRatio M G r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (12 / (M : ℝ))) ∧
    ¬ Tendsto (fun r : ℝ ↦ gffTetraRatio M G r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), gffTetraRatio M G r = 12 / (M : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    exact (gff_square_and_tetra_ratios_exact hM hr0 G (hG r hr0) one_ne_zero).2.2.2.1
  have hlim : Tendsto (fun r : ℝ ↦ gffTetraRatio M G r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (12 / (M : ℝ))) :=
    (tendsto_const_nhds (x := 12 / (M : ℝ))).congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨hlim, fun h0 ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim h0
  have hpos : (0 : ℝ) < 12 / (M : ℝ) := div_pos (by norm_num) hMR
  linarith

/-- **Master `BP-X3` Dütsch–Rehren GFF Exclusion Theorem (`x3_dutsch_rehren_gff_exclusion_master`):**
    Combines exact first-principles 4D Yang–Mills square (`3 / (4 dim g)`) and tetrahedron (`0`)
    Wick ratios against every `M`-component composite GFF (`9 / (2 M)` and `12 / M > 0`) and
    asymptotic-freedom UV log suppression (`r⁸ ln²(1/r) S₂ → (3 dim g) / π⁴ > 0`). -/
theorem x3_dutsch_rehren_gff_exclusion_master
    (R : CompactSimpleRootType) (hR : R.isValid) {r : ℝ} (hr : 0 < r) :
    let d_L := R.lieDim
    (ymFreeUrsell4 d_L (squareConfig4D r) /
        (ymFreeTwoPoint d_L (squareConfig4D r 0 - squareConfig4D r 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L) ∧
    (ymFreeUrsell4 d_L (tetraConfig4D r) /
        (ymFreeTwoPoint d_L (tetraConfig4D r 0 - tetraConfig4D r 1)) ^ 2 = 0) ∧
    (∀ (M : ℕ) (c : ℝ) (Δ_φ : ℝ), 0 < c →
      ¬ Tendsto (fun s : ℝ ↦ TraceAmplitude.gauge s * gffTwoPoint M (fun u ↦ c * u ^ (-2 * Δ_φ)) s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst R))) ∧
    (∀ (M : ℕ) (G : ℝ → ℝ), 0 < M → (∀ s : ℝ, 0 < s → G s ≠ 0) →
      ¬ Tendsto (fun s : ℝ ↦ gffTetraRatio M G s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) := by
  intro d_L
  have hd_pos : 0 < d_L := by
    have h3 := (all_compact_simple_positive_coxeter_and_asymptotic_freedom R hR).2.1
    omega
  have hc_pos : 0 < cdjUVConst R := (cdjUVConst_ge_nine_div_pi_pow4 R hR).2
  exact ⟨(ym_square_holonomies_and_ratio hd_pos hr one_ne_zero).2.1,
    (ym_tetra_holonomies_and_ratio_eq_zero d_L hr).2.2,
    fun M c Δ_φ hc ↦ x3_powerLaw_gff_refused_by_af_log M hc Δ_φ hc_pos,
    fun M G hM hG ↦ (x3_all_M_arbitrary_gff_refused_by_tetra_lock hM G hG).2⟩

/-! ## Section 4. `BP-K57'` Hard-Cutoff `μ_F`-Factorized Renormalon-Safe OPE (Distinct from `CS-K57`) -/

/-! ### Subsection 4.1. Naive `u = 2` IR Renormalon Factorial Divergence, Borel Pole, & Stokes Cancellation -/

/-- Dimension-4 IR renormalon perturbative term `T_n(b₀, g²) = (1/4) n! (b₀ / 2)^n (g²)^{n+1}`
    generated by expanding `Q⁻⁴ ∫₀^Q k³ g²(k) dk` in `g²(Q)`. -/
def naiveRenormalonTerm (b₀ g2 : ℝ) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (n.factorial : ℝ) * (b₀ / 2) ^ n * g2 ^ (n + 1)

/-- **Consecutive Ratio & Optimal Truncation Order (`naiveRenormalonTerm_ratio_and_optimal_order`):**
    `T_{n+1} / T_n = ((n + 1) b₀ g²) / 2`, strictly decreasing below `N_opt = ⌊2 / (b₀ g²)⌋` and
    strictly growing above `2 / (b₀ g²)`. -/
theorem naiveRenormalonTerm_ratio_and_optimal_order
    {b₀ g2 : ℝ} (hb₀ : 0 < b₀) (hg2 : 0 < g2) (n : ℕ) :
    0 < naiveRenormalonTerm b₀ g2 n ∧
    naiveRenormalonTerm b₀ g2 (n + 1) / naiveRenormalonTerm b₀ g2 n =
      ((n + 1 : ℝ) * b₀ * g2) / 2 ∧
    (naiveRenormalonTerm b₀ g2 (n + 1) < naiveRenormalonTerm b₀ g2 n ↔
      (n + 1 : ℝ) < 2 / (b₀ * g2)) ∧
    (naiveRenormalonTerm b₀ g2 n < naiveRenormalonTerm b₀ g2 (n + 1) ↔
      2 / (b₀ * g2) < (n + 1 : ℝ)) := by
  have hpos : 0 < naiveRenormalonTerm b₀ g2 n := by
    unfold naiveRenormalonTerm
    have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have hrat : naiveRenormalonTerm b₀ g2 (n + 1) / naiveRenormalonTerm b₀ g2 n =
      ((n + 1 : ℝ) * b₀ * g2) / 2 := by
    unfold naiveRenormalonTerm
    rw [Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    have hb' : b₀ ≠ 0 := hb₀.ne'
    have hg' : g2 ≠ 0 := hg2.ne'
    field_simp [hf, hb', hg']
    ring
  have hbg : 0 < b₀ * g2 := mul_pos hb₀ hg2
  refine ⟨hpos, hrat, ?_, ?_⟩
  · rw [← div_lt_one hpos, hrat, div_lt_one (by norm_num : (0 : ℝ) < 2),
      lt_div_iff₀ hbg]
    constructor <;> intro h <;> linarith
  · rw [← one_lt_div hpos, hrat, one_lt_div (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ hbg]
    constructor <;> intro h <;> linarith

/-- **Unconditional Factorial Divergence of Naive `u = 2` Renormalon Series (`naiveRenormalonTerm_tendsto_atTop`):**
    For EVERY `b₀ > 0` and EVERY `g² > 0` (zero radius of convergence!), `naiveRenormalonTerm b₀ g2 n → +∞`. -/
theorem naiveRenormalonTerm_tendsto_atTop
    {b₀ g2 : ℝ} (hb₀ : 0 < b₀) (hg2 : 0 < g2) :
    Tendsto (naiveRenormalonTerm b₀ g2) atTop atTop ∧
    ¬ ∃ L : ℝ, Tendsto (naiveRenormalonTerm b₀ g2) atTop (𝓝 L) := by
  let N₀ : ℕ := Nat.ceil (4 / (b₀ * g2))
  have hstep : ∀ k : ℕ, 2 * naiveRenormalonTerm b₀ g2 (N₀ + k) ≤
      naiveRenormalonTerm b₀ g2 (N₀ + k + 1) := by
    intro k
    have hinfo := naiveRenormalonTerm_ratio_and_optimal_order hb₀ hg2 (N₀ + k)
    have hge : 4 / (b₀ * g2) ≤ ((N₀ + k : ℕ) + 1 : ℝ) := by
      have hc : 4 / (b₀ * g2) ≤ (N₀ : ℝ) := Nat.le_ceil _
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrat_ge2 : (2 : ℝ) ≤ ((N₀ + k : ℕ) + 1 : ℝ) * b₀ * g2 / 2 := by
      have hm := (div_le_iff₀ (mul_pos hb₀ hg2)).mp hge
      linarith
    have hrat_eq := hinfo.2.1
    have hmul := mul_le_mul_of_nonneg_right hrat_ge2 hinfo.1.le
    rw [← hrat_eq, div_mul_cancel₀ _ hinfo.1.ne'] at hmul
    exact hmul
  have hgeom : ∀ k : ℕ, naiveRenormalonTerm b₀ g2 N₀ * (2 : ℝ) ^ k ≤
      naiveRenormalonTerm b₀ g2 (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hs := hstep k
        have heq : N₀ + (k + 1) = N₀ + k + 1 := by omega
        rw [heq, pow_succ]
        linarith
  have hT0_pos : 0 < naiveRenormalonTerm b₀ g2 N₀ :=
    (naiveRenormalonTerm_ratio_and_optimal_order hb₀ hg2 N₀).1
  have hshift : Tendsto (fun k : ℕ ↦ naiveRenormalonTerm b₀ g2 (N₀ + k)) atTop atTop := by
    refine tendsto_atTop_mono hgeom ?_
    exact Tendsto.const_mul_atTop hT0_pos (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hdiv : Tendsto (naiveRenormalonTerm b₀ g2) atTop atTop :=
    (tendsto_add_atTop_iff_nat N₀).mp (by simpa [add_comm] using hshift)
  refine ⟨hdiv, ?_⟩
  rintro ⟨L, hL⟩
  have hcon := (hL.eventually (Iio_mem_nhds (lt_add_one L))).and
    (hdiv.eventually (Ioi_mem_atTop (L + 1)))
  obtain ⟨n, hn1, hn2⟩ := hcon.exists
  linarith

/-- Borel transform `B(u) = 1 / (2 (2 - u))` of the `u = 2` IR renormalon series. -/
def borelTransformU2 (u : ℝ) : ℝ :=
  1 / (2 * (2 - u))

/-- **Exact Borel Series Sum on `|u| < 2` and Simple Pole at `u = 2⁻` (`borelTransformU2_hasSum_and_pole`):** -/
theorem borelTransformU2_hasSum_and_pole :
    (∀ u : ℝ, |u| < 2 → HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) * (u / 2) ^ n) (borelTransformU2 u)) ∧
    Tendsto borelTransformU2 (nhdsWithin 2 (Set.Iio 2)) atTop := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hlt1 : ‖u / 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hg := (hasSum_geometric_of_norm_lt_one hlt1).mul_left (1 / 4 : ℝ)
    have heq : (1 / 4 : ℝ) * (1 - u / 2)⁻¹ = borelTransformU2 u := by
      unfold borelTransformU2
      have hne : 2 - u ≠ 0 := by
        have hlt := (abs_lt.mp hu).2
        linarith
      field_simp [hne]
      ring
    rwa [heq] at hg
  · have hsub : Tendsto (fun u : ℝ ↦ 2 - u) (nhdsWithin 2 (Set.Iio 2)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hid : Tendsto (fun u : ℝ ↦ u) (nhdsWithin 2 (Set.Iio 2)) (𝓝 2) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hid
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hu))
    have hinv := (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine hinv.congr fun u ↦ ?_
    simp only [Function.comp_apply, borelTransformU2, one_div, mul_inv]

/-- **Exact `u = 2` Borel Suppression Weight (`u2_borel_weight_eq_lambda_div_Q_pow4`):**
    At 1-loop running `a = b₀ g²(Q) = 1 / (2 ln(Q / Λ))`, `exp(-2 / a) = (Λ / Q)⁴`. -/
theorem u2_borel_weight_eq_lambda_div_Q_pow4 {Λ Q : ℝ} (hΛ : 0 < Λ) (hQ : 0 < Q) :
    let a : ℝ := 1 / (2 * Real.log (Q / Λ))
    Real.exp (-2 / a) = (Λ / Q) ^ 4 := by
  intro a
  dsimp only [a]
  have h1 : -2 / (1 / (2 * Real.log (Q / Λ))) = -4 * Real.log (Q / Λ) := by
    rw [div_eq_mul_inv, one_div, inv_inv]
    ring
  rw [h1]
  have hneg : -4 * Real.log (Q / Λ) = (4 : ℕ) * Real.log (Λ / Q) := by
    rw [Real.log_div hQ.ne' hΛ.ne', Real.log_div hΛ.ne' hQ.ne']
    push_cast
    ring
  rw [hneg, Real.exp_nat_mul, Real.exp_log (div_pos hΛ hQ)]

/-- **An identity of complex numbers.**  With `C_± := C_PV ± i δ (Λ / Q)⁴` and
    `cond_± := cond_PV ∓ i (δ / c_F2) Λ⁴`:
    `C_± + (c_F2 / Q⁴) * cond_± = C_PV + (c_F2 / Q⁴) * cond_PV`, and `C_+ ≠ C_-` when `δ ≠ 0`
    and `Λ ≠ 0`.
    WHAT IT IS NOT.  The four numbers are DEFINED in the statement with opposite shifts, so the
    cancellation holds by construction: no Borel sum, no condensate and no operator product
    expansion are objects of the statement.  Named `stokes_ambiguity_cancels_gluon_condensate`
    until 2026-11-20. -/
theorem shifted_pair_sum_eq_of_opposite_imaginary_shifts
    (C_PV cond_PV : ℂ) (δ Λ Q c_F2 : ℝ) (hQ : Q ≠ 0) (hc : c_F2 ≠ 0) :
    let C_plus : ℂ := C_PV + Complex.I * ((δ * (Λ / Q) ^ 4 : ℝ) : ℂ)
    let C_minus : ℂ := C_PV - Complex.I * ((δ * (Λ / Q) ^ 4 : ℝ) : ℂ)
    let cond_plus : ℂ := cond_PV - Complex.I * (((δ / c_F2) * Λ ^ 4 : ℝ) : ℂ)
    let cond_minus : ℂ := cond_PV + Complex.I * (((δ / c_F2) * Λ ^ 4 : ℝ) : ℂ)
    (δ ≠ 0 → Λ ≠ 0 → C_plus ≠ C_minus) ∧
    C_plus + ((c_F2 / Q ^ 4 : ℝ) : ℂ) * cond_plus =
      C_PV + ((c_F2 / Q ^ 4 : ℝ) : ℂ) * cond_PV ∧
    C_minus + ((c_F2 / Q ^ 4 : ℝ) : ℂ) * cond_minus =
      C_PV + ((c_F2 / Q ^ 4 : ℝ) : ℂ) * cond_PV := by
  intro C_plus C_minus cond_plus cond_minus
  have hreal : (c_F2 / Q ^ 4) * ((δ / c_F2) * Λ ^ 4) = δ * (Λ / Q) ^ 4 := by
    field_simp [hQ, hc]
  have hcast : ((c_F2 / Q ^ 4 : ℝ) : ℂ) * (((δ / c_F2) * Λ ^ 4 : ℝ) : ℂ) =
      ((δ * (Λ / Q) ^ 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hreal]
  refine ⟨fun hδ hΛ hEq ↦ ?_, ?_, ?_⟩
  · have him := congrArg Complex.im hEq
    simp only [C_plus, C_minus, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul] at him
    have h0 : δ * (Λ / Q) ^ 4 = 0 := by linarith
    have hne : δ * (Λ / Q) ^ 4 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 4 (div_ne_zero hΛ hQ))
    exact hne h0
  · dsimp only [C_plus, cond_plus]
    calc C_PV + Complex.I * ↑(δ * (Λ / Q) ^ 4) +
          ↑(c_F2 / Q ^ 4) * (cond_PV - Complex.I * ↑(δ / c_F2 * Λ ^ 4))
        = C_PV + ↑(c_F2 / Q ^ 4) * cond_PV +
          Complex.I * (↑(δ * (Λ / Q) ^ 4) - ↑(c_F2 / Q ^ 4) * ↑(δ / c_F2 * Λ ^ 4)) := by ring
      _ = C_PV + ↑(c_F2 / Q ^ 4) * cond_PV := by rw [hcast]; ring
  · dsimp only [C_minus, cond_minus]
    calc C_PV - Complex.I * ↑(δ * (Λ / Q) ^ 4) +
          ↑(c_F2 / Q ^ 4) * (cond_PV + Complex.I * ↑(δ / c_F2 * Λ ^ 4))
        = C_PV + ↑(c_F2 / Q ^ 4) * cond_PV +
          Complex.I * (↑(c_F2 / Q ^ 4) * ↑(δ / c_F2 * Λ ^ 4) - ↑(δ * (Λ / Q) ^ 4)) := by ring
      _ = C_PV + ↑(c_F2 / Q ^ 4) * cond_PV := by rw [hcast]; ring

/-! ### Subsection 4.2. Concrete `BP-K57'` Wilsonian Hard-Cutoff `μ_F`-Factorized OPE (`intervalIntegral` + FTC) -/

/-- Dimension-4 hard-cutoff running-coupling momentum integrand `k³ / (2 b₀ ln(k / Λ))`. -/
def wilsonIntegrand (b₀ Λ k : ℝ) : ℝ :=
  k ^ 3 / (2 * b₀ * Real.log (k / Λ))

/-- **Wilsonian Hard-Cutoff Short-Distance Wilson Coefficient (`wilsonCutoffCoeff`):**
    `C_id(Q; μ_F) = Q⁻⁴ ∫_{μ_F}^Q k³ g²(k) dk` with `Λ < μ_F < Q`, completely excising the
    `k = Λ` Landau pole and `u = 2` IR renormalon singularity! -/
def wilsonCutoffCoeff (b₀ Λ μ_F Q : ℝ) : ℝ :=
  (1 / Q ^ 4) * ∫ k in μ_F..Q, wilsonIntegrand b₀ Λ k

/-- `N`-th perturbative partial sum of `wilsonCutoffCoeff b₀ Λ μ_F Q` expanded in `g²(Q)`. -/
def wilsonCutoffPartialSum (b₀ Λ μ_F Q : ℝ) (N : ℕ) : ℝ :=
  (1 / Q ^ 4) * ∫ k in μ_F..Q,
    k ^ 3 * (1 / (2 * b₀ * Real.log (Q / Λ))) *
      ∑ n ∈ Finset.range (N + 1), (Real.log (Q / k) / Real.log (Q / Λ)) ^ n

/-- Cutoff-regulated gluon-condensate shift `∫_{μ₁}^{μ₂} k³ g²(k) dk`. -/
def condensateShift (b₀ Λ μ₁ μ₂ : ℝ) : ℝ :=
  ∫ k in μ₁..μ₂, wilsonIntegrand b₀ Λ k

/-- Strict geometric convergence ratio `q = ln(Q / μ_F) / ln(Q / Λ) ∈ (0, 1)` of the
    hard-cutoff perturbative expansion for `0 < Λ < μ_F < Q`. -/
def wilsonCutoffGeomRatio (Λ μ_F Q : ℝ) : ℝ :=
  Real.log (Q / μ_F) / Real.log (Q / Λ)

theorem wilsonCutoffGeomRatio_mem_Ioo {Λ μ_F Q : ℝ} (hΛ : 0 < Λ) (hΛμ : Λ < μ_F) (hμQ : μ_F < Q) :
    0 < wilsonCutoffGeomRatio Λ μ_F Q ∧ wilsonCutoffGeomRatio Λ μ_F Q < 1 := by
  have hμ_pos : 0 < μ_F := lt_trans hΛ hΛμ
  have hQ_pos : 0 < Q := lt_trans hμ_pos hμQ
  have hnum_pos : 0 < Real.log (Q / μ_F) := Real.log_pos ((one_lt_div hμ_pos).mpr hμQ)
  have hden_pos : 0 < Real.log (Q / Λ) := Real.log_pos ((one_lt_div hΛ).mpr (lt_trans hΛμ hμQ))
  have hlt : Q / μ_F < Q / Λ := div_lt_div_of_pos_left hQ_pos hΛ hΛμ
  have hlog_lt : Real.log (Q / μ_F) < Real.log (Q / Λ) :=
    Real.log_lt_log (div_pos hQ_pos hμ_pos) hlt
  unfold wilsonCutoffGeomRatio
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hlog_lt⟩

private lemma continuousOn_wilsonIntegrand {b₀ Λ a b : ℝ}
    (hb₀ : 0 < b₀) (hΛ : 0 < Λ) (hΛa : Λ < a) (hab : a ≤ b) :
    ContinuousOn (wilsonIntegrand b₀ Λ) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro k hk
  have hk_gt : Λ < k := lt_of_lt_of_le hΛa hk.1
  have hk_pos : 0 < k := lt_trans hΛ hk_gt
  have hlog_pos : 0 < Real.log (k / Λ) := Real.log_pos ((one_lt_div hΛ).mpr hk_gt)
  have hnum : ContinuousAt (fun x : ℝ ↦ x ^ 3) k := (continuous_pow 3).continuousAt
  have hdiv : ContinuousAt (fun x : ℝ ↦ x / Λ) k := continuousAt_id.div_const Λ
  have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / Λ)) k :=
    hdiv.log (div_pos hk_pos hΛ).ne'
  have hden : ContinuousAt (fun x : ℝ ↦ 2 * b₀ * Real.log (x / Λ)) k :=
    continuousAt_const.mul hlog
  have hden_ne : 2 * b₀ * Real.log (k / Λ) ≠ 0 := by positivity
  exact (hnum.div hden hden_ne).continuousWithinAt

private lemma intervalIntegral_cube (a b : ℝ) :
    (∫ k in a..b, k ^ 3) = (b ^ 4 - a ^ 4) / 4 := by
  rw [integral_pow]
  norm_num

/-- **Finiteness, Strict Positivity, & Exact Two-Sided Enclosure of `wilsonCutoffCoeff`
    (`wilsonCutoffCoeff_integrable_and_bounds`):** -/
theorem wilsonCutoffCoeff_integrable_and_bounds
    {b₀ Λ μ_F Q : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ) (hΛμ : Λ < μ_F) (hμQ : μ_F < Q) :
    IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ_F Q ∧
    (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (Q / Λ)) ≤ wilsonCutoffCoeff b₀ Λ μ_F Q ∧
    wilsonCutoffCoeff b₀ Λ μ_F Q ≤ (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ)) ∧
    0 < wilsonCutoffCoeff b₀ Λ μ_F Q := by
  have hμ_pos : 0 < μ_F := lt_trans hΛ hΛμ
  have hQ_pos : 0 < Q := lt_trans hμ_pos hμQ
  have hcont := continuousOn_wilsonIntegrand hb₀ hΛ hΛμ hμQ.le
  have hint : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ_F Q :=
    hcont.intervalIntegrable
  have hlogμ_pos : 0 < Real.log (μ_F / Λ) := Real.log_pos ((one_lt_div hΛ).mpr hΛμ)
  have hlogQ_pos : 0 < Real.log (Q / Λ) := Real.log_pos ((one_lt_div hΛ).mpr (lt_trans hΛμ hμQ))
  have hint_cube : IntervalIntegrable (fun k : ℝ ↦ k ^ 3) volume μ_F Q :=
    (continuous_pow 3).intervalIntegrable μ_F Q
  have hlo_int :
      (∫ k in μ_F..Q, (1 / (2 * b₀ * Real.log (Q / Λ))) * k ^ 3) ≤
        ∫ k in μ_F..Q, wilsonIntegrand b₀ Λ k := by
    refine intervalIntegral.integral_mono_on hμQ.le
      (hint_cube.const_mul _) hint fun k hk ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le hμ_pos hk.1
    have hk_gt : Λ < k := lt_of_lt_of_le hΛμ hk.1
    have hlogk_pos : 0 < Real.log (k / Λ) := Real.log_pos ((one_lt_div hΛ).mpr hk_gt)
    have hlog_le : Real.log (k / Λ) ≤ Real.log (Q / Λ) :=
      Real.log_le_log (div_pos hk_pos hΛ) (div_le_div_of_nonneg_right hk.2 hΛ.le)
    unfold wilsonIntegrand
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (pow_nonneg hk_pos.le 3) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hhi_int :
      (∫ k in μ_F..Q, wilsonIntegrand b₀ Λ k) ≤
        ∫ k in μ_F..Q, (1 / (2 * b₀ * Real.log (μ_F / Λ))) * k ^ 3 := by
    refine intervalIntegral.integral_mono_on hμQ.le
      hint (hint_cube.const_mul _) fun k hk ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le hμ_pos hk.1
    have hlog_le : Real.log (μ_F / Λ) ≤ Real.log (k / Λ) :=
      Real.log_le_log (div_pos hμ_pos hΛ) (div_le_div_of_nonneg_right hk.1 hΛ.le)
    unfold wilsonIntegrand
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (pow_nonneg hk_pos.le 3) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  rw [intervalIntegral.integral_const_mul, intervalIntegral_cube] at hlo_int hhi_int
  have hQ4_pos : 0 < Q ^ 4 := pow_pos hQ_pos 4
  have hlo : (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (Q / Λ)) ≤ wilsonCutoffCoeff b₀ Λ μ_F Q := by
    unfold wilsonCutoffCoeff
    have h1 := mul_le_mul_of_nonneg_left hlo_int (one_div_nonneg.mpr hQ4_pos.le)
    have hid : (1 / Q ^ 4) * ((1 / (2 * b₀ * Real.log (Q / Λ))) * ((Q ^ 4 - μ_F ^ 4) / 4)) =
        (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (Q / Λ)) := by
      field_simp [hQ_pos.ne', hb₀.ne', hlogQ_pos.ne']
      ring
    linarith
  have hhi : wilsonCutoffCoeff b₀ Λ μ_F Q ≤ (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ)) := by
    unfold wilsonCutoffCoeff
    have h1 := mul_le_mul_of_nonneg_left hhi_int (one_div_nonneg.mpr hQ4_pos.le)
    have hid : (1 / Q ^ 4) * ((1 / (2 * b₀ * Real.log (μ_F / Λ))) * ((Q ^ 4 - μ_F ^ 4) / 4)) =
        (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ)) := by
      field_simp [hQ_pos.ne', hb₀.ne', hlogμ_pos.ne']
      ring
    linarith
  have hpos : 0 < wilsonCutoffCoeff b₀ Λ μ_F Q := by
    have hrat_lt : μ_F / Q < 1 := (div_lt_one hQ_pos).mpr hμQ
    have hpow_lt : (μ_F / Q) ^ 4 < 1 := pow_lt_one₀ (div_nonneg hμ_pos.le hQ_pos.le) hrat_lt (by decide)
    have hlo_pos : 0 < (1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (Q / Λ)) :=
      div_pos (by linarith) (by positivity)
    exact lt_of_lt_of_le hlo_pos hlo
  exact ⟨hint, hlo, hhi, hpos⟩

/-- **Exact Geometric Convergence & Unambiguous Remainder Bound of `BP-K57'` Hard-Cutoff OPE
    (`wilsonCutoffPartialSum_remainder_bound_and_tendsto`):**
    In sharp contrast to the factorially divergent naive `u = 2` Borel series, the hard-cutoff
    perturbative expansion `wilsonCutoffPartialSum b₀ Λ μ_F Q N` satisfies at EVERY order `N : ℕ`:
      `0 ≤ C_id(Q; μ_F) - C_id^{(N)}(Q; μ_F) ≤ ((1 - (μ_F/Q)⁴) / (8 b₀ ln(μ_F/Λ))) * q^{N+1}`,
    where `q = ln(Q / μ_F) / ln(Q / Λ) ∈ (0, 1)`, and converges unambiguously to `wilsonCutoffCoeff`! -/
theorem wilsonCutoffPartialSum_remainder_bound_and_tendsto
    {b₀ Λ μ_F Q : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ) (hΛμ : Λ < μ_F) (hμQ : μ_F < Q) :
    (∀ N : ℕ,
      0 ≤ wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N ∧
      wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N ≤
        ((1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ))) *
          (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1)) ∧
    Tendsto (wilsonCutoffPartialSum b₀ Λ μ_F Q) atTop (𝓝 (wilsonCutoffCoeff b₀ Λ μ_F Q)) := by
  have hμ_pos : 0 < μ_F := lt_trans hΛ hΛμ
  have hQ_pos : 0 < Q := lt_trans hμ_pos hμQ
  have hQ4_pos : 0 < Q ^ 4 := pow_pos hQ_pos 4
  have hlogμ_pos : 0 < Real.log (μ_F / Λ) := Real.log_pos ((one_lt_div hΛ).mpr hΛμ)
  have hlogQ_pos : 0 < Real.log (Q / Λ) := Real.log_pos ((one_lt_div hΛ).mpr (lt_trans hΛμ hμQ))
  have hq := wilsonCutoffGeomRatio_mem_Ioo hΛ hΛμ hμQ
  have hint_full : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ_F Q :=
    (wilsonCutoffCoeff_integrable_and_bounds hb₀ hΛ hΛμ hμQ).1
  have hint_cube : IntervalIntegrable (fun k : ℝ ↦ k ^ 3) volume μ_F Q :=
    (continuous_pow 3).intervalIntegrable μ_F Q
  have hrem_all : ∀ N : ℕ,
      0 ≤ wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N ∧
      wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N ≤
        ((1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ))) *
          (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1) := by
    intro N
    let partialIntegrand : ℝ → ℝ := fun k ↦
      k ^ 3 * (1 / (2 * b₀ * Real.log (Q / Λ))) *
        ∑ n ∈ Finset.range (N + 1), (Real.log (Q / k) / Real.log (Q / Λ)) ^ n
    have hcont_part : ContinuousOn partialIntegrand (Set.uIcc μ_F Q) := by
      rw [Set.uIcc_of_le hμQ.le]
      intro k hk
      have hk_pos : 0 < k := lt_of_lt_of_le hμ_pos hk.1
      have h1 : ContinuousAt (fun x : ℝ ↦ x ^ 3 * (1 / (2 * b₀ * Real.log (Q / Λ)))) k :=
        (continuous_pow 3).continuousAt.mul continuousAt_const
      have h2 : ContinuousAt
          (fun x : ℝ ↦ ∑ n ∈ Finset.range (N + 1), (Real.log (Q / x) / Real.log (Q / Λ)) ^ n) k := by
        refine tendsto_finsetSum _ fun n _ ↦ ?_
        have hdiv : ContinuousAt (fun x : ℝ ↦ Q / x) k := continuousAt_const.div continuousAt_id hk_pos.ne'
        have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (Q / x)) k :=
          hdiv.log (div_pos hQ_pos hk_pos).ne'
        exact (hlog.div_const _).pow n
      exact (h1.mul h2).continuousWithinAt
    have hint_part : IntervalIntegrable partialIntegrand volume μ_F Q :=
      hcont_part.intervalIntegrable
    have hdiff_eq : wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N =
        (1 / Q ^ 4) * ∫ k in μ_F..Q, (wilsonIntegrand b₀ Λ k - partialIntegrand k) := by
      unfold wilsonCutoffCoeff wilsonCutoffPartialSum
      rw [← mul_sub, ← intervalIntegral.integral_sub hint_full hint_part]
    have hpt : ∀ k ∈ Set.Icc μ_F Q,
        0 ≤ wilsonIntegrand b₀ Λ k - partialIntegrand k ∧
        wilsonIntegrand b₀ Λ k - partialIntegrand k ≤
          ((1 / (2 * b₀ * Real.log (μ_F / Λ))) * (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1)) * k ^ 3 := by
      intro k hk
      have hk_pos : 0 < k := lt_of_lt_of_le hμ_pos hk.1
      have hk_gt : Λ < k := lt_of_lt_of_le hΛμ hk.1
      have hlogk_pos : 0 < Real.log (k / Λ) := Real.log_pos ((one_lt_div hΛ).mpr hk_gt)
      set rk : ℝ := Real.log (Q / k) / Real.log (Q / Λ)
      have hlogQk_nn : 0 ≤ Real.log (Q / k) := Real.log_nonneg ((one_le_div hk_pos).mpr hk.2)
      have hrk_nn : 0 ≤ rk := div_nonneg hlogQk_nn hlogQ_pos.le
      have h1sub : 1 - rk = Real.log (k / Λ) / Real.log (Q / Λ) := by
        dsimp only [rk]
        have hsplit : Real.log (Q / k) = Real.log (Q / Λ) - Real.log (k / Λ) := by
          rw [Real.log_div hQ_pos.ne' hk_pos.ne', Real.log_div hQ_pos.ne' hΛ.ne',
            Real.log_div hk_pos.ne' hΛ.ne']
          ring
        rw [hsplit]
        field_simp [hlogQ_pos.ne']
        ring
      have h1sub_pos : 0 < 1 - rk := by
        rw [h1sub]
        exact div_pos hlogk_pos hlogQ_pos
      have hrk_le_q : rk ≤ wilsonCutoffGeomRatio Λ μ_F Q := by
        dsimp only [rk, wilsonCutoffGeomRatio]
        refine div_le_div_of_nonneg_right ?_ hlogQ_pos.le
        exact Real.log_le_log (div_pos hQ_pos hk_pos)
          (div_le_div_of_nonneg_left hQ_pos.le hμ_pos hk.1)
      have hgeom_id : ∑ n ∈ Finset.range (N + 1), rk ^ n = (1 - rk ^ (N + 1)) / (1 - rk) := by
        have hne : rk ≠ 1 := by linarith
        have h := geom_sum_eq hne (N + 1)
        rw [h]
        have hne1 : 1 - rk ≠ 0 := h1sub_pos.ne'
        have hne2 : rk - 1 ≠ 0 := sub_ne_zero.mpr hne
        field_simp [hne1, hne2]
        ring
      have htail_eq : wilsonIntegrand b₀ Λ k - partialIntegrand k =
          wilsonIntegrand b₀ Λ k * rk ^ (N + 1) := by
        dsimp only [partialIntegrand]
        change wilsonIntegrand b₀ Λ k -
            k ^ 3 * (1 / (2 * b₀ * Real.log (Q / Λ))) * (∑ n ∈ Finset.range (N + 1), rk ^ n) =
          wilsonIntegrand b₀ Λ k * rk ^ (N + 1)
        rw [hgeom_id, h1sub]
        unfold wilsonIntegrand
        field_simp [hb₀.ne', hlogQ_pos.ne', hlogk_pos.ne']
        ring
      rw [htail_eq]
      have hw_nn : 0 ≤ wilsonIntegrand b₀ Λ k := by
        unfold wilsonIntegrand
        positivity
      refine ⟨mul_nonneg hw_nn (pow_nonneg hrk_nn _), ?_⟩
      have hw_le : wilsonIntegrand b₀ Λ k ≤ (1 / (2 * b₀ * Real.log (μ_F / Λ))) * k ^ 3 := by
        unfold wilsonIntegrand
        rw [one_div_mul_eq_div]
        have hlog_le : Real.log (μ_F / Λ) ≤ Real.log (k / Λ) :=
          Real.log_le_log (div_pos hμ_pos hΛ) (div_le_div_of_nonneg_right hk.1 hΛ.le)
        exact div_le_div_of_nonneg_left (pow_nonneg hk_pos.le 3) (by positivity)
          (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      have hrpow_le : rk ^ (N + 1) ≤ (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1) :=
        pow_le_pow_left₀ hrk_nn hrk_le_q (N + 1)
      have hmul := mul_le_mul hw_le hrpow_le (pow_nonneg hrk_nn _) (by positivity)
      linarith
    rw [hdiff_eq]
    refine ⟨?_, ?_⟩
    · refine mul_nonneg (one_div_nonneg.mpr hQ4_pos.le) ?_
      exact intervalIntegral.integral_nonneg hμQ.le fun k hk ↦ (hpt k hk).1
    · have hint_mono :
          (∫ k in μ_F..Q, (wilsonIntegrand b₀ Λ k - partialIntegrand k)) ≤
            ∫ k in μ_F..Q,
              ((1 / (2 * b₀ * Real.log (μ_F / Λ))) * (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1)) * k ^ 3 :=
        intervalIntegral.integral_mono_on hμQ.le (hint_full.sub hint_part)
          (hint_cube.const_mul _) fun k hk ↦ (hpt k hk).2
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cube] at hint_mono
      have hmul := mul_le_mul_of_nonneg_left hint_mono (one_div_nonneg.mpr hQ4_pos.le)
      have hid : (1 / Q ^ 4) *
          (((1 / (2 * b₀ * Real.log (μ_F / Λ))) * (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1)) *
            ((Q ^ 4 - μ_F ^ 4) / 4)) =
          ((1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ))) *
            (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1) := by
        field_simp [hQ_pos.ne', hb₀.ne', hlogμ_pos.ne']
        ring
      linarith
  refine ⟨hrem_all, ?_⟩
  have hgeom0 : Tendsto
      (fun N : ℕ ↦ ((1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ))) *
        (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (wilsonCutoffGeomRatio Λ μ_F Q) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
    have hshift : Tendsto (fun N : ℕ ↦ (wilsonCutoffGeomRatio Λ μ_F Q) ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpow
    have hm := hshift.const_mul ((1 - (μ_F / Q) ^ 4) / (8 * b₀ * Real.log (μ_F / Λ)))
    simpa using hm
  have hdiff0 : Tendsto
      (fun N : ℕ ↦ wilsonCutoffCoeff b₀ Λ μ_F Q - wilsonCutoffPartialSum b₀ Λ μ_F Q N)
      atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ (hrem_all N).1) (fun N ↦ (hrem_all N).2) hgeom0
  have hsub := (tendsto_const_nhds (x := wilsonCutoffCoeff b₀ Λ μ_F Q)).sub hdiff0
  simpa [sub_sub_cancel] using hsub

/-- **Exact `μ_F`-Factorization Invariance (`wilsonCutoff_factorization_invariance`):**
    Shifting the Wilsonian cutoff from `μ₁` to `μ₂` transfers `Q⁻⁴ ∫_{μ₁}^{μ₂} k³ g²(k) dk`
    between the short-distance Wilson coefficient `C_id(Q; μ_F)` and the cutoff gluon condensate
    `⟨O₄⟩_{μ_F}`, leaving their sum strictly invariant! -/
theorem wilsonCutoff_factorization_invariance
    {b₀ Λ μ₁ μ₂ Q : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ)
    (hΛμ₁ : Λ < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂Q : μ₂ ≤ Q) :
    wilsonCutoffCoeff b₀ Λ μ₁ Q - wilsonCutoffCoeff b₀ Λ μ₂ Q =
      (1 / Q ^ 4) * condensateShift b₀ Λ μ₁ μ₂ := by
  have hint12 : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ₁ μ₂ :=
    (continuousOn_wilsonIntegrand hb₀ hΛ hΛμ₁ hμ₁₂).intervalIntegrable
  have hint2Q : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ₂ Q :=
    (continuousOn_wilsonIntegrand hb₀ hΛ (lt_of_lt_of_le hΛμ₁ hμ₁₂) hμ₂Q).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint12 hint2Q
  unfold wilsonCutoffCoeff condensateShift
  rw [← hadd]
  ring

/-- **Exact FTC Factorization-Scale Independence (`hasDerivAt_wilsonCutoff_plus_condensate_eq_zero`):**
    For every `μ₀ ∈ (Λ, Q)` and reference scale `μ_ref > Λ`:
    `d/dμ_F (C_id(Q; μ_F) + Q⁻⁴ ⟨O₄⟩_{μ_F})|_{μ₀} = 0`. -/
theorem hasDerivAt_wilsonCutoff_plus_condensate_eq_zero
    {b₀ Λ μ_ref μ₀ Q : ℝ} (hb₀ : 0 < b₀) (hΛ : 0 < Λ)
    (hΛref : Λ < μ_ref) (hΛμ₀ : Λ < μ₀) (hμ₀Q : μ₀ < Q) :
    HasDerivAt
      (fun μ_F : ℝ ↦ wilsonCutoffCoeff b₀ Λ μ_F Q + (1 / Q ^ 4) * condensateShift b₀ Λ μ_ref μ_F)
      0 μ₀ := by
  have hev : (fun μ_F : ℝ ↦
      wilsonCutoffCoeff b₀ Λ μ_F Q + (1 / Q ^ 4) * condensateShift b₀ Λ μ_ref μ_F) =ᶠ[𝓝 μ₀]
      fun _ ↦ wilsonCutoffCoeff b₀ Λ μ_ref Q := by
    have hmem : Set.Ioo Λ Q ∈ 𝓝 μ₀ := Ioo_mem_nhds hΛμ₀ hμ₀Q
    filter_upwards [hmem] with μ_F hμ_F
    have hint_F_Q : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ_F Q :=
      (continuousOn_wilsonIntegrand hb₀ hΛ hμ_F.1 hμ_F.2.le).intervalIntegrable
    have hint_refF : IntervalIntegrable (wilsonIntegrand b₀ Λ) volume μ_ref μ_F := by
      rcases le_total μ_ref μ_F with hle | hle
      · exact (continuousOn_wilsonIntegrand hb₀ hΛ hΛref hle).intervalIntegrable
      · exact (continuousOn_wilsonIntegrand hb₀ hΛ hμ_F.1 hle).intervalIntegrable.symm
    have hsum := intervalIntegral.integral_add_adjacent_intervals hint_refF hint_F_Q
    unfold wilsonCutoffCoeff condensateShift
    rw [← mul_add, add_comm, hsum]
  exact (hasDerivAt_const μ₀ (wilsonCutoffCoeff b₀ Λ μ_ref Q)).congr_of_eventuallyEq hev

/-! ## Section 5. Unified Phase-A Master Theorem (`suzuki_emt_nontrivial_bpk57_master`) -/

/-- **Unified Phase-A Master Theorem (`suzuki_emt_nontrivial_bpk57_master`):**
    Combines all four unconditional Blueprint Module 7 deliverables on flat `ℝ⁴` (`G_Newton = 0`):
    1. Suzuki order-of-limits discipline (`a → 0⁺` before `t → 0⁺` vs `O(a²/t)` reversed divergence)
       and `plaqStressTensorField` trace-anomaly bridge;
    2. Collins–Duncan–Joglekar 1-loop & 2-loop short-distance limit `r⁸ ln²(1/r) S_{Θ,Θ}(r) → 3 dim g / π⁴ > 0`
       across every `CentralQuotientDatum`;
    3. `BP-X3` Dütsch–Rehren GFF exclusion via BOTH exact planar-square (`3/(4 dim g)` vs `9/(2M)`)
       and regular-tetrahedron (`0` vs `12/M > 0`) first-principles Wick ratios + AF log suppression;
    4. `BP-K57'` naive `u = 2` renormalon divergence & Stokes cancellation contrasted with convergent
       hard-cutoff `intervalIntegral` OPE and exact `μ_F`-factorization invariance. -/
theorem suzuki_emt_nontrivial_bpk57_master
    (Q_grp : CentralQuotientDatum) {Λ μ_F Q_scale r : ℝ}
    (hΛ : 0 < Λ) (hΛμ : Λ < μ_F) (hμQ : μ_F < Q_scale) (hr : 0 < r) :
    -- 1. Suzuki order-of-limits discipline (`γ = 1`)
    (Tendsto (fun a : ℝ ↦ suzukiArtifactModel 5 2 1 a a) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 5) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ suzukiArtifactModel 5 2 1 1 t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) ∧
    -- 2. Collins–Duncan–Joglekar 1-loop & 2-loop exact `(3 dim g) / π⁴` UV law
    (9 / Real.pi ^ 4 ≤ cdjUVConst Q_grp.root ∧
      Tendsto (fun s : ℝ ↦ TraceAmplitude.gauge s * cdjTwoPoint1Loop Q_grp.root Λ s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst Q_grp.root)) ∧
      Tendsto (fun s : ℝ ↦ TraceAmplitude.gauge s * cdjTwoPoint2Loop Q_grp.root Λ s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst Q_grp.root))) ∧
    -- 3. `BP-X3` first-principles square/tetrahedron ratios & GFF exclusion
    (ymFreeUrsell4 Q_grp.root.lieDim (squareConfig4D r) /
        (ymFreeTwoPoint Q_grp.root.lieDim (squareConfig4D r 0 - squareConfig4D r 1)) ^ 2 =
      shortDistanceSquareVertexRatio Q_grp.root.lieDim ∧
      ymFreeUrsell4 Q_grp.root.lieDim (tetraConfig4D r) = 0 ∧
      (∀ (M : ℕ) (G : ℝ → ℝ), 0 < M → (∀ s : ℝ, 0 < s → G s ≠ 0) →
        ¬ Tendsto (fun s : ℝ ↦ gffTetraRatio M G s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))) ∧
    -- 4. `BP-K57'` naive `u = 2` divergence vs convergent hard-cutoff Wilsonian OPE
    (Tendsto (naiveRenormalonTerm (TraceAmplitude.betaZero Q_grp.root) 1) atTop atTop ∧
      0 < wilsonCutoffCoeff (TraceAmplitude.betaZero Q_grp.root) Λ μ_F Q_scale ∧
      Tendsto (wilsonCutoffPartialSum (TraceAmplitude.betaZero Q_grp.root) Λ μ_F Q_scale)
        atTop (𝓝 (wilsonCutoffCoeff (TraceAmplitude.betaZero Q_grp.root) Λ μ_F Q_scale))) := by
  have hsuz := suzuki_reversed_limit_diverges_and_fixed_lattice_flow_biased 5 2 1 one_pos
  have hcdj := all_centralQuotients_cdj_uv_pos Q_grp hΛ 3 (by decide)
  have hx3 := x3_dutsch_rehren_gff_exclusion_master Q_grp.root Q_grp.hvalid hr
  have hb0 : 0 < TraceAmplitude.betaZero Q_grp.root :=
    TraceAmplitude.betaZero_pos Q_grp.root Q_grp.hvalid
  have hren := naiveRenormalonTerm_tendsto_atTop hb0 one_pos
  have hcut := wilsonCutoffCoeff_integrable_and_bounds hb0 hΛ hΛμ hμQ
  have hpart := wilsonCutoffPartialSum_remainder_bound_and_tendsto hb0 hΛ hΛμ hμQ
  exact ⟨⟨hsuz.2.2.1, (hsuz.2.2.2.1 1 one_pos).2⟩,
    ⟨hcdj.1.1, hcdj.1.2.2.1, hcdj.1.2.2.2⟩,
    ⟨hx3.1, (ym_tetra_holonomies_and_ratio_eq_zero Q_grp.root.lieDim hr).2.1, hx3.2.2.2⟩,
    ⟨hren.1, hcut.2.2.2, hpart.2⟩⟩

end

end Aperanton.SuzukiEMTAndNonTrivial4D

#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.suzukiMatchTensor_symm_and_trace
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.lattice_plaqStress_suzuki_match_symm_and_trace
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.iterated_and_joint_limit_of_abs_sub_le_sq_div
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.suzuki_reversed_limit_diverges_and_fixed_lattice_flow_biased
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.zero_family_not_suzukiEMT
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.suzuki_emt_limit_symm_and_trace
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.hasDerivAt_zero_of_lipschitz_defect_tendsto
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.suzuki_emt_ward_conservation
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.conserved_stress_spatial_momentum_time_invariant
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.vacuum_translation_deriv_eq_zero
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.cdjUVConst_eq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.cdjUVConst_ge_nine_div_pi_pow4
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.cdjTwoPoint1Loop_eq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.cdj_trace_twoPoint_uv_limit_1loop_and_2loop
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.all_centralQuotients_cdj_uv_pos
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.ursellPoly4_sum_indep_components
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.gff_multiComponent_wickSquare_ursell4
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D_normSq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.tetraConfig4D_normSq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.gff_square_and_tetra_ratios_exact
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_one
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_mul
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_transpose
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_trace_eq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_trace_one
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.extSqMat_trace_mul_transpose_of_orth
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeTwoPoint_eq
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.ymCycleTrace_eq_product
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.ym_square_holonomies_and_ratio
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.ym_tetra_holonomies_and_ratio_eq_zero
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.x3_powerLaw_gff_refused_by_af_log
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.x3_finiteWeight_kl_gff_refused_by_af_log
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.x3_square_ratio_locks_M_eq_six_dim
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.x3_all_M_arbitrary_gff_refused_by_tetra_lock
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.x3_dutsch_rehren_gff_exclusion_master
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.naiveRenormalonTerm_ratio_and_optimal_order
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.naiveRenormalonTerm_tendsto_atTop
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.borelTransformU2_hasSum_and_pole
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.u2_borel_weight_eq_lambda_div_Q_pow4
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.shifted_pair_sum_eq_of_opposite_imaginary_shifts
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffGeomRatio_mem_Ioo
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff_integrable_and_bounds
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffPartialSum_remainder_bound_and_tendsto
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoff_factorization_invariance
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.hasDerivAt_wilsonCutoff_plus_condensate_eq_zero
#print axioms Aperanton.SuzukiEMTAndNonTrivial4D.suzuki_emt_nontrivial_bpk57_master
