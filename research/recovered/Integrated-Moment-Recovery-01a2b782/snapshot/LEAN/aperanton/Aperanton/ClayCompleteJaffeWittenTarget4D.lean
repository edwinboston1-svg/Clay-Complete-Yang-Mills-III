/-
  Aperanton/ClayCompleteJaffeWittenTarget4D.lean — Widening and Zero-Vacuity Hardening of the Lean 4
  Finish Line to Full Jaffe–Witten Clay Completeness (`ClayCompleteYangMills4D G L`,
  `ClayYangMillsStatement4D`, & `ClayYangMillsUniformCarrierStatement4D`) and Unifying III's
  Already-Proven Curvature, Lie-Group, Asymptotic-Freedom, Katorthoma Run `e`, Pillar I–IV,
  and Haar–Bessel Modules.

  Serves:
    `DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md`, Sections 58, 61, 64, 68, 83, and 103
    (staked strictly before code at commits `5c6ce1246f`, `d8e3d85fbe`, `c653230d61`, `8163fcbdf8`, `59bbddc9ed`,
    and `db708d51ad`, 2026-11-18/19).

  Why this module exists (Operator Mandate, zero scope minimization, zero stand-in loopholes):
    `GroundedYangMills4D G L` (`ClayMillenniumSpec4D.lean:1582`) axiomatizes Wightman reconstruction,
    non-Gaussianity (`ursellCumulant4 ≠ 0`), and the positive mass gap (`Δ > 0`) for ONE scalar
    field channel (`φ_lat`, `schwinger`, `wightman`, `wightmanState`). The official Clay Mathematics
    Institute problem statement by Arthur Jaffe & Edward Witten (*Quantum Yang–Mills Theory*, §§3–6,
    Footnotes 1–2) additionally asks for four continuum quantum-field structures, hardened here
    against all Section 61, Section 63/64 (K49), Section 66 (`66.2–66.4`), Section 67 (`CP-1`, `CP-4..8`),
    Section 69 (`69.3`), Section 70 (`70.4c`), Section 76 (`CP-10`), and Section 83 audit findings:
      - **JW-1 (`MultiChannelCurvatureFieldSystem4D` — `CP-4`, `CP-5`, `CP-6`, §69.3, §83.1):**
        full separable quantum Hilbert space `H_full` with isometric Poincaré-equivariant embedding
        `iotaCore : core.H →ₗᵢ[ℂ] H_full` (resolving `CP-5` C-odd superselection orthogonality in
        `SU(N ≥ 3)` while enforcing dense multi-channel cyclicity `hMixedState_dense` and positive
        mass gap `0 < Δ_full ≤ core.Δ` across ALL channels), primary curvature tags (`0^{++}`, `0^{-+}`,
        `2^{++}`, and explicit 21-component rank-4 curvature-product tensor `curvQuad i j k l` for
        Jaffe–Witten's `Tr F_{ij} F_{kl}(x)` with non-vanishing continuum Weyl projections), disjoint
        towers `embedPoly` (`DisplacedPlaqMonomial4D`) and `embedLoopPoly` (`ClosedLoopPoly4D` with
        both C-even `Re Tr` and C-odd `Im Tr` of arbitrary closed lattice paths `pathHolonomy4D`),
        covariant `SO⁺(1,3)` Lorentz tensor laws using `Λ.mat` (fixing the fatal `Λ.invMat` sign bug
        of `53799994ab`), engineering dimension grading `chanDim : ChannelIdx → ℕ` (Footnote 1),
        two-sided `[1/2, 1]` Schwartz-ball normalization, and unbounded dimension-graded linear
        independence `hDim_filtration_unbounded` (refuting every finite-rank channel tower);
      - **JW-2 (`ShortDistanceAsymptoticFreedomClause4D` — `66.2–66.3`, `CP-7`, §83.1):**
        exact parameter-free one-loop bare-coupling slope `oneLoopBetaSlope4D G L := afOneLoopStep13 G L / Real.log 13`
        (verified at `SU(2)` via `killingRatio_su2_eq_four` `= 4` and `su2OneLoopStep / Real.log 2 = 11/(6π²)`),
        constant-term two-loop asymptotic pinning `Λ_YM` uniquely (`lambdaYM_unique_and_twoLoop_ratio`)
        with universal two-loop `log log` coefficient `51 / 121`, `ContinuousOn twoPointRadial (Set.Ioi 0)`
        eliminating Mathlib Bochner non-integrable junk zeros (`integrable_offDiag2_mul_radial`), and
        `r⁻⁸ (log(1/r))⁻²` short-distance scaling of the connected 2-point Schwinger functional;
      - **JW-3 (`ConservedContinuumStressTensorClause4D` — §63/64 K49, `CP-5`):**
        symmetric, distributionally conserved (`∂^μ T_{μν} = 0`) covariant continuum stress-energy
        tensor `T_{μν}` acting on `jw1.H_full` and grounded on multi-channel Borchers states in
        `jw1.wightman_mixed`, exhibiting a non-zero continuum quantum trace anomaly while bare
        `plaqStressTensorFieldCov` is traceless at every lattice rung, and generating covariant Poincaré
        four-momentum on `jw1.H_full` with `Complex.I * p_val` via spatial-plateau `spatialCutoffSeq`;
      - **JW-4 (`ShortDistanceWilsonOPEClause4D` — `CP-8`, §83.1):**
        short-distance Wilson Operator Product Expansion stated **directly on `jw1.schwinger_mixed (n + 2)`**
        across all spectator arities `n` and spectator channels `γs` (`opeBilinear` & free `dimDeficit`
        deleted), with prescribed engineering-dimension singularity exponents `chanDim C_k - chanDim A - chanDim B`,
        remainder exponent `M_rem K → +∞`, and exact asymptotic-freedom identity singularity
        `r^8 (log(1/r))^2 C_id(r • u) → jw2.c_AF` deriving `t^7 ‖C_id(t e₀)‖ → +∞` as a theorem;
      - **CP-10 (`ForwardTubeHolomorphyClause4D` — §76.2, §83.1):**
        closed-tube weak continuity and open-tube coordinatewise holomorphy on `core.U_tube` and
        `jw1.U_tube_full`, refusing §76.2's discontinuous stand-in `D`;
      - **CP-1 (`ClayYangMillsStatement4D` & `ClayYangMillsUniformCarrierStatement4D` — §70.4c):**
        Jaffe–Witten's exact group-level proposition (`∃ L`) alongside the stronger uniform-carrier
        proposition (`∀ L`), with the implication proved in the kernel.

  The stress pin since 2026-12-26: `hPin_stress2pp` reads `plaqStressTensorFieldCov`
    (`LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D`, root 2577), the lattice stress field with the
    sign of its four diagonal components changed, with two positive multipliers. Until that day it read
    `plaqStressTensorField` (root 383), whose diagonal and off-diagonal components carry opposite signs against one
    symmetric tensor at the second order: on constant fields of one colour of `SU(2)` a row typed on that field with
    two positive multipliers does not turn as a tensor (`rowSecondOrder_turn_ne_of_pos`, root 2580), and a row typed
    on the field of root 2577 with one multiplier does (`signChanged_row_turns`, root 2580).

  Exact Lean theorem declarations proved unconditionally in this file (`0` open hypotheses, `0` `sorryAx`):
    1. Helpers, closed-loop & `Tr F_{ij} F_{kl}` algebra, Lorentz covariance, Lie-algebra / `killingRatio`,
       Bochner integrability, & structural bridges:
       - `displacedPlaqMonomial_gauge_inv`
       - `displacedPlaqCombo_gauge_inv`
       - `pathHolonomy4D_gaugeTransform`
       - `closedLoopTraceObs_gauge_inv`
       - `closedLoopPolyCombo_gauge_inv`
       - `latticeCurvQuadRaw_gauge_inv_and_symm`
       - `su3_closedLoop_imTrace_nontrivial`
       - `latticeMixedSchwinger_const_eq`
       - `minkowskiTrace_wickPhase_eq_neg_euclidSum`
       - `covarLorentz_mat_vs_invMat_refutation`
       - `lieTangent_trace_eq_zero`
       - `killingRatio_su2_eq_four`
       - `oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2`
       - `integrable_offDiag2_mul_radial`
       - `clayCompleteYangMills4D_toGrounded`
       - `clayYangMillsUniformCarrier_implies_statement4D`
       - `clayYangMillsStatement4D_implies_grounded_exists`
       - `clayYangMillsUniformCarrier_implies_grounded`
       - `vacuum_and_mean_cluster_full_of_jw1`
       - `jw2_c_beta_log_pos_and_twoLoop_eq_51_121`
       - `lambdaYM_unique_and_twoLoop_ratio`
       - `jw4_scalar_identity_af_implies_t7_div`
    2. Eleven anti-stand-in / anti-vacuity refutations:
       - `zeroPseudoscalar_refused_by_jw1`
       - `oneScalarCopy_refused_by_jw1_parity`
       - `zeroWightmanMixed_refused_by_jw1`
       - `deadPolyTower_refused_by_jw1`
       - `finiteRankChannelTower_refused_by_jw1`
       - `freePowerLaw_r_neg8_refused_by_jw2`
       - `nonConservedStress_and_quantumTraceAnomaly_jw3`
       - `poincare_diag_deriv_re_eq_zero_and_real_without_I_refused`
       - `gaussianWick_and_zeroIdentityOPE_refused`
       - `zeroOPECorrelator_refused_by_jw4`
       - `discontinuousDegenerateTube_refused_by_cp10`
    3. Cross-tree foundation weld:
       - `iii_already_proven_jaffe_witten_pillars_and_brute_force_weld`
    4. Section 103 Phase B Post-Landing Blueprint Synthesis (`CP-9`, `CS-K55`/`CS-K56`/`CS-K57'`,
       `BP-X3`, `BP-K57'`, & 8-module Blueprint weld; zero mutation of `GroundedYangMills4DCore`
       or `ClayCompleteYangMills4D G L`):
       - `clayComplete_to_faithful`
       - `clayFaithfulStatement_implies_statement4D`
       - `g2_classical_tier_and_spin4k_cp9_witnesses`
       - `u2_refused_by_cp9_faithful`
       - `clayComplete_U_poincare_strong_continuous`
       - `clayComplete_wightmanFieldOp_covariant_domain`
       - `clayComplete_equalTime_exponential_cluster`
       - `clayComplete_refutes_gff_by_ursell4_and_af_log`
       - `clayComplete_admits_wilsonCutoffOPE`
       - `blueprint_2026_11_18_master_synthesis`

  Honest Status (Law 29 & Law 51):
    `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F`, `ClayYangMillsStatement4D`,
    and `ClayFaithfulYangMillsStatement4D` are the standing finish-line targets; no term of
    `ClayCompleteYangMills4D G L` (or `GroundedYangMills4D G L` or `ClayCompleteFaithfulYangMills4D G F`)
    is inhabited yet for any compact connected simple Lie group. Strictly flat `ℝ⁴` (`G_Newton = 0`).
    Zero unproved placeholders, zero custom postulates.
-/
import Aperanton.DekastylonClaySynthesis
import Aperanton.BalabanSeamCancellation4D
import Aperanton.UVSymanzikConeFlow4D
import Aperanton.TraceAmplitudeWeld4D
import Aperanton.Hurwitz24CellSphericalDesign
import Aperanton.SymanzikImprovedPropagator4D
import Aperanton.PuncturedBrillouinSOS4D
import Aperanton.ConstructiveCrossoverAndTreeRG4D
import Aperanton.CliffordOverlapIndex4D
import Aperanton.ThetaVacuumAndPredictiveGlueballs
import Aperanton.ChromodynamicsUnification
import Aperanton.ClaySpecFieldAlgebra4D
import Aperanton.ClaySpecMeanCluster4D
import Aperanton.WeingartenHaarBridge4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.BalabanMultiscaleDescent4D
import Aperanton.ColdBoxHighDimFibreAndSlope4D
import Aperanton.UniqueCauchyLimitAndFlow4D
import Aperanton.OSReconstructionAndJost4D
import Aperanton.SuzukiEMTAndNonTrivial4D
import Aperanton.LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.ClayCompleteJaffeWittenTarget4D

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.BalabanSeamCancellation4D
open Aperanton.TraceRung
open Aperanton.UVSymanzikConeFlow4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.TraceAmplitude
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SymanzikImprovedPropagator4D
open Aperanton.PuncturedBrillouinSOS4D
open Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.Chromodynamics
open Aperanton.SU2HaarBesselEnclosure4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.TemperedDistributionConeBridge4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressFieldDiagonalSignChanged4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DekastylonClaySynthesis
open Aperanton.ClaySpecVacuumUnique4D
open Aperanton.ClaySpecMeanCluster4D

/-! ## Section 1. Curvature Tags, Closed-Loop & `Tr F_{ij} F_{kl}` Lattice Algebra, Lorentz Covariance, & Mixed Lattice Schwinger -/

/-- Canonical physical tags in Jaffe–Witten's local gauge-invariant curvature algebra (`CP-6`):
    - `scalar0pp`: scalar action / trace-anomaly density `0^{++}` (`Tr(F_{μν} F^{μν})`, lattice `plaqCubeCellField`),
    - `pseudoscalar0mp`: topological density `0^{-+}` (`Tr(F_{μν} F̃^{μν})`, lattice `plaqDualPseudoscalarField`),
    - `stress2pp μ ν`: rank-2 symmetric covariant stress tensor `2^{++}` (`T_{μν}`, lattice `plaqStressTensorFieldCov μ ν` + `H(4)` singlet mixing),
    - `curvQuad i j k l`: Jaffe–Witten's named rank-4 curvature-product tensor `Tr(F_{ij} F_{kl})` (`21` independent components in `Sym²(Λ² ℝ⁴)`, spanning `0^{++} ⊕ 0^{-+} ⊕ 2^{++} ⊕ 10_Weyl`). -/
inductive CurvatureChannelTag4D : Type
  | scalar0pp : CurvatureChannelTag4D
  | pseudoscalar0mp : CurvatureChannelTag4D
  | stress2pp : Fin 4 → Fin 4 → CurvatureChannelTag4D
  | curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → CurvatureChannelTag4D
  deriving DecidableEq

/-- Standard Minkowski metric signature `(+1, -1, -1, -1)` on `Fin 4`. -/
def minkowskiMetricSign (μ : Fin 4) : ℤ :=
  if μ = 0 then 1 else -1

/-- Unit basis vector `e_μ` in `Spacetime4 = Fin 4 → ℝ`. -/
def basisVec4 (μ : Fin 4) : Spacetime4 :=
  fun ν ↦ if ν = μ then 1 else 0

/-- Euclidean norm `√(euclidNormSq4 x)` on `Spacetime4`. -/
noncomputable def euclidNorm4 (x : Spacetime4) : ℝ :=
  Real.sqrt (euclidNormSq4 x)

/-- Canonical Euclidean-to-Minkowski Wick-rotation phase on `CurvatureChannelTag4D`:
    `+1` on `0^{++}`, `-i` on `0^{-+}` (`ε^{0123}` carries one temporal index),
    `(-i)^{δ_{μ0} + δ_{ν0}}` on `T_{μν}`, and `(-i)^{δ_{i0} + δ_{j0} + δ_{k0} + δ_{l0}}` on `Tr(F_{ij} F_{kl})`. -/
def tagWickPhase : CurvatureChannelTag4D → ℂ
  | .scalar0pp => 1
  | .pseudoscalar0mp => -Complex.I
  | .stress2pp μ ν =>
      (if μ = 0 then -Complex.I else 1) * (if ν = 0 then -Complex.I else 1)
  | .curvQuad i j k l =>
      (if i = 0 then -Complex.I else 1) * (if j = 0 then -Complex.I else 1) *
        (if k = 0 then -Complex.I else 1) * (if l = 0 then -Complex.I else 1)

/-- **Exact Wick-Rotation Trace Identity (`minkowskiTrace_wickPhase_eq_neg_euclidSum`):**
    Under `tagWickPhase`, the Minkowski metric trace `∑_μ η^{μμ} ζ_{μμ} v_μ` equals `- ∑_μ v_μ`,
    reconciling Minkowski `(+, -, -, -)` signature with the Euclidean diagonal sum! -/
theorem minkowskiTrace_wickPhase_eq_neg_euclidSum (v : Fin 4 → ℂ) :
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tagWickPhase (.stress2pp μ μ) * v μ) =
      - ∑ μ : Fin 4, v μ := by
  simp only [Fin.sum_univ_four, minkowskiMetricSign, tagWickPhase]
  have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  norm_num [hI2]
  ring

/-- Canonical covariant gradient model `V_μ(z) = ∂_μ(minkowskiSq4 z) = 2 η_{μμ} z_μ` (index `μ` down). -/
def covarGradModel4D (μ : Fin 4) (z : Spacetime4) : ℝ :=
  2 * (minkowskiMetricSign μ : ℝ) * z μ

/-- **Covariant Lorentz Matrix Law & Refutation of `Λ.invMat` (`covarLorentz_mat_vs_invMat_refutation`, Section 83.1):**
    1. Under `(schwartzLorentzN n Λ F)(x) = F(Λ.mat *ᵥ x)`, changing variables `w = Λ x` (`x = Λ⁻¹ w`)
       transforms every covariant gradient `covarGradModel4D μ (Λ.invMat *ᵥ w)` by `∑_α Λ.mat α μ * covarGradModel4D α w`;
    2. `Λ.mat` preserves the covariant Minkowski divergence `∑_μ η^{μμ} Λ.mat γ μ * Λ.mat α μ = η_{γα}`;
    3. Replacing `Λ.mat α μ` by `Λ.invMat α μ` is **mathematically false** on `boost01 1` at `w = basisVec4 0`,
       `μ = 1` (`+2 sinh 1 ≠ -2 sinh 1`), proving why `hWightman_stress1_lorentz` MUST carry `Λ.mat`. -/
theorem covarLorentz_mat_vs_invMat_refutation :
    (∀ (Λ : ProperOrthochronousLorentz4) (μ : Fin 4) (w : Spacetime4),
      covarGradModel4D μ (Matrix.mulVec Λ.invMat w) =
        ∑ α : Fin 4, Λ.mat α μ * covarGradModel4D α w) ∧
    (∀ (Λ : ProperOrthochronousLorentz4) (γ α : Fin 4),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℝ) * Λ.mat γ μ * Λ.mat α μ) =
        if γ = α then (minkowskiMetricSign γ : ℝ) else 0) ∧
    covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) = 2 * Real.sinh 1 ∧
    (∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0)) = -2 * Real.sinh 1 ∧
    covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) ≠
      ∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0) := by
  have hmat : ∀ (Λ : ProperOrthochronousLorentz4) (μ : Fin 4) (w : Spacetime4),
      covarGradModel4D μ (Matrix.mulVec Λ.invMat w) =
        ∑ α : Fin 4, Λ.mat α μ * covarGradModel4D α w := by
    intro Λ μ w
    have hrel : minkowskiEta4 * Λ.invMat = Λ.mat.transpose * minkowskiEta4 := by
      rw [lorentz_invMat_eq Λ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        minkowskiEta4_sq, Matrix.one_mul]
    have hvec := congrFun (congrArg (fun M ↦ Matrix.mulVec M w) hrel) μ
    fin_cases μ <;>
    · norm_num [covarGradModel4D, minkowskiMetricSign, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta4, Matrix.diagonal_apply,
        Fin.sum_univ_four] at hvec ⊢
      linarith
  have hdiv : ∀ (Λ : ProperOrthochronousLorentz4) (γ α : Fin 4),
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℝ) * Λ.mat γ μ * Λ.mat α μ) =
        if γ = α then (minkowskiMetricSign γ : ℝ) else 0 := by
    intro Λ γ α
    have hrow : Λ.mat * minkowskiEta4 * Λ.mat.transpose = minkowskiEta4 := by
      have h1 : Λ.invMat = minkowskiEta4 * Λ.mat.transpose * minkowskiEta4 := lorentz_invMat_eq Λ
      have h2 := Λ.hmul_inv
      rw [h1] at h2
      have h3 := congrArg (fun M ↦ M * minkowskiEta4) h2
      simpa only [Matrix.mul_assoc, minkowskiEta4_sq, Matrix.mul_one, Matrix.one_mul] using h3
    have hent := congrFun (congrFun hrow γ) α
    fin_cases γ <;> fin_cases α <;>
    · norm_num [minkowskiMetricSign, Matrix.mul_apply, Matrix.transpose_apply,
        minkowskiEta4, Matrix.diagonal_apply, Fin.sum_univ_four] at hent ⊢
      linarith
  have hlhs : covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) =
      2 * Real.sinh 1 := by
    simp [covarGradModel4D, minkowskiMetricSign, boost01, boost01Mat, basisVec4,
      Matrix.mulVec, dotProduct, Real.sinh_neg]
  have hrhs : (∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0)) =
      -2 * Real.sinh 1 := by
    simp [covarGradModel4D, minkowskiMetricSign, boost01, boost01Mat, basisVec4, Real.sinh_neg]
    ring
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  refine ⟨hmat, hdiv, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  linarith

/-- Oriented plaquette holonomy `U(y, μ) U(y + e_μ, ν) U(y + e_ν, μ)⁻¹ U(y, ν)⁻¹` for arbitrary `μ, ν : Fin 4`. -/
def orientedPlaqHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (μ ν : Fin 4) : G :=
  U (y, μ) * U (shiftSite4D y μ, ν) * (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹

lemma orientedPlaqHolonomy4D_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (y : Site4D N) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D (gaugeTransform4D g U) y μ ν =
      g y * orientedPlaqHolonomy4D U y μ ν * (g y)⁻¹ := by
  by_cases hne : μ = ν
  · subst hne
    simp only [orientedPlaqHolonomy4D, gaugeTransform4D]
    group
  · simp only [orientedPlaqHolonomy4D, gaugeTransform4D]
    rw [shiftSite4D_comm y (Ne.symm hne)]
    group

lemma orientedPlaqHolonomy4D_swap_inv {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (μ ν : Fin 4) :
    orientedPlaqHolonomy4D U y ν μ = (orientedPlaqHolonomy4D U y μ ν)⁻¹ := by
  simp only [orientedPlaqHolonomy4D]
  group

/-- Word of displaced oriented plaquettes `(δ_j, μ_j, ν_j)` indexing a classical curvature /
    covariant-derivative monomial of classical engineering dimension `4 * w.length`. -/
abbrev DisplacedPlaqMonomial4D : Type :=
  List ((Fin 4 → ℤ) × Fin 4 × Fin 4)

/-- Gauge-invariant displaced-plaquette curvature monomial `∏_{(δ, μ, ν) ∈ w} s(U_{x + δ, μ ν})`. -/
def displacedPlaqMonomial {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (w : DisplacedPlaqMonomial4D)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (w.map fun item ↦ s (orientedPlaqHolonomy4D U (x + idxSite N item.1) item.2.1 item.2.2)).prod

/-- **Unconditional Gauge Invariance of Displaced-Plaquette Monomials (`displacedPlaqMonomial_gauge_inv`).** -/
theorem displacedPlaqMonomial_gauge_inv {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (w : DisplacedPlaqMonomial4D)
    (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    displacedPlaqMonomial s w x (gaugeTransform4D g U) = displacedPlaqMonomial s w x U := by
  unfold displacedPlaqMonomial
  congr 1
  refine List.map_congr_left fun item _ ↦ ?_
  rw [orientedPlaqHolonomy4D_gaugeTransform, hs_conj]

/-- Renormalized finite linear combination `M_w + ∑_{(c_v, v) ∈ mix} c_v M_v` of displaced-plaquette
    monomials allowing composite-operator mixing with lower-or-equal classical dimension. -/
def displacedPlaqCombo {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (w : DisplacedPlaqMonomial4D)
    (mix : List (ℝ × DisplacedPlaqMonomial4D))
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  displacedPlaqMonomial s w x U +
    (mix.map fun p ↦ p.1 * displacedPlaqMonomial s p.2 x U).sum

/-- **Unconditional Gauge Invariance of Mixed Displaced-Plaquette Combinations (`displacedPlaqCombo_gauge_inv`).** -/
theorem displacedPlaqCombo_gauge_inv {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (w : DisplacedPlaqMonomial4D)
    (mix : List (ℝ × DisplacedPlaqMonomial4D))
    (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    displacedPlaqCombo s w mix x (gaugeTransform4D g U) = displacedPlaqCombo s w mix x U := by
  unfold displacedPlaqCombo
  rw [displacedPlaqMonomial_gauge_inv s hs_conj]
  congr 2
  refine List.map_congr_left fun p _ ↦ ?_
  rw [displacedPlaqMonomial_gauge_inv s hs_conj]

/-! ### General Closed-Loop Holonomies, Real & Imaginary Traces (`CP-6`), and `Tr F_{ij} F_{kl}` -/

lemma shiftSite4D_eq_add_single {N : Fin 4 → ℕ} (y : Site4D N) (μ : Fin 4) :
    shiftSite4D y μ = y + Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite4D]
  · simp [shiftSite4D, h]

/-- Directed lattice step `y ± e_μ` on `Site4D N` (`true` = `+e_μ`, `false` = `-e_μ`). -/
def stepSite4D {N : Fin 4 → ℕ} (y : Site4D N) (st : Fin 4 × Bool) : Site4D N :=
  if st.2 then y + Pi.single st.1 1 else y - Pi.single st.1 1

/-- End site reached from `y` along a directed lattice walk `steps : List (Fin 4 × Bool)`. -/
def walkEndSite4D {N : Fin 4 → ℕ} (y : Site4D N) : List (Fin 4 × Bool) → Site4D N
  | [] => y
  | st :: rest => walkEndSite4D (stepSite4D y st) rest

/-- Single-step link parallel transport along `st = (μ, dir)`. -/
def stepLinkElem4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) (st : Fin 4 × Bool) : G :=
  if st.2 then U (y, st.1) else (U (y - Pi.single st.1 1, st.1))⁻¹

/-- Ordered lattice path holonomy `∏_{st ∈ steps} U(st)` starting at `y : Site4D N`. -/
def pathHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (y : Site4D N) : List (Fin 4 × Bool) → G
  | [] => 1
  | st :: rest => stepLinkElem4D U y st * pathHolonomy4D U (stepSite4D y st) rest

/-- Net integer displacement `∈ Fin 4 → ℤ` of a lattice walk (`= 0` iff closed on universal cover `ℤ⁴`). -/
def netLoopDisp4D : List (Fin 4 × Bool) → (Fin 4 → ℤ)
  | [] => 0
  | st :: rest =>
      (if st.2 then Pi.single st.1 (1 : ℤ) else -Pi.single st.1 (1 : ℤ)) + netLoopDisp4D rest

private lemma idxSite_add {N : Fin 4 → ℕ} (a b : Fin 4 → ℤ) :
    idxSite N (a + b) = idxSite N a + idxSite N b := by
  funext μ
  simp [idxSite]

private lemma idxSite_zero (N : Fin 4 → ℕ) : idxSite N 0 = 0 := by
  funext μ
  simp [idxSite]

private lemma stepSite4D_eq_add_idx {N : Fin 4 → ℕ} (y : Site4D N) (st : Fin 4 × Bool) :
    stepSite4D y st =
      y + idxSite N (if st.2 then Pi.single st.1 (1 : ℤ) else -Pi.single st.1 (1 : ℤ)) := by
  funext μ
  rcases st with ⟨ν, dir⟩
  cases dir <;> by_cases h : μ = ν
  · subst h; simp [stepSite4D, idxSite, sub_eq_add_neg]
  · simp [stepSite4D, idxSite, h, sub_eq_add_neg]
  · subst h; simp [stepSite4D, idxSite]
  · simp [stepSite4D, idxSite, h]

lemma walkEndSite4D_eq_add_disp {N : Fin 4 → ℕ} (y : Site4D N) (steps : List (Fin 4 × Bool)) :
    walkEndSite4D y steps = y + idxSite N (netLoopDisp4D steps) := by
  induction steps generalizing y with
  | nil =>
      simp [walkEndSite4D, netLoopDisp4D, idxSite_zero]
  | cons st rest ih =>
      simp only [walkEndSite4D, netLoopDisp4D]
      rw [ih (stepSite4D y st), stepSite4D_eq_add_idx, idxSite_add, add_assoc]

/-- **Exact Path-Holonomy Gauge Covariance (`pathHolonomy4D_gaugeTransform`):**
    Under `gaugeTransform4D g U`, every lattice walk transforms by endpoint conjugation
    `g y * pathHolonomy4D U y steps * (g (walkEndSite4D y steps))⁻¹`. -/
theorem pathHolonomy4D_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (y : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (gaugeTransform4D g U) y steps =
      g y * pathHolonomy4D U y steps * (g (walkEndSite4D y steps))⁻¹ := by
  induction steps generalizing y with
  | nil =>
      simp [pathHolonomy4D, walkEndSite4D]
  | cons st rest ih =>
      simp only [pathHolonomy4D, walkEndSite4D]
      rw [ih (stepSite4D y st)]
      rcases st with ⟨μ, dir⟩
      cases dir
      · have hsh : shiftSite4D (y - Pi.single μ 1) μ = y := by
          rw [shiftSite4D_eq_add_single, sub_add_cancel]
        simp only [stepLinkElem4D, stepSite4D, gaugeTransform4D, Bool.false_eq_true, ↓reduceIte, hsh]
        group
      · simp only [stepLinkElem4D, stepSite4D, gaugeTransform4D, ↓reduceIte,
          shiftSite4D_eq_add_single]
        group

private lemma rep_char_conj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (h u : G) :
    R.char (h * u * h⁻¹) = R.char u := by
  unfold ContUnitaryRep.char
  rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← R.ρ_mul, inv_mul_cancel, R.ρ_one, Matrix.one_mul]

/-- Closed-loop trace factor (`useIm = false` → C-even `Re Tr_R(U(γ))`; `useIm = true` → C-odd `Im Tr_R(U(γ))`),
    vanishing automatically if `netLoopDisp4D steps ≠ 0`. -/
def closedLoopTraceObs {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d)
    (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  if netLoopDisp4D steps = 0 then
    let c := R.char (pathHolonomy4D U (x + idxSite N δ) steps)
    if useIm then c.im else c.re
  else 0

/-- **Unconditional Gauge Invariance of Real & Imaginary Closed-Loop Traces (`closedLoopTraceObs_gauge_inv`).** -/
theorem closedLoopTraceObs_gauge_inv {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d)
    (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool)) (useIm : Bool)
    (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    closedLoopTraceObs R δ steps useIm x (gaugeTransform4D g U) =
      closedLoopTraceObs R δ steps useIm x U := by
  unfold closedLoopTraceObs
  by_cases hdisp : netLoopDisp4D steps = 0
  · have hend : walkEndSite4D (x + idxSite N δ) steps = x + idxSite N δ := by
      rw [walkEndSite4D_eq_add_disp, hdisp, idxSite_zero, add_zero]
    simp only [hdisp, ↓reduceIte]
    rw [pathHolonomy4D_gaugeTransform, hend, rep_char_conj]
  · simp only [hdisp, ↓reduceIte]

/-- Multi-factor closed-loop curvature & covariant-derivative polynomial code (`CP-6`):
    each factor `(δ, steps, useIm)` evaluates `Re Tr_ρ(U(γ))` or `Im Tr_ρ(U(γ))` on a closed loop `γ`,
    spanning multi-plaquette single-trace `Tr(F_{ij} F_{kl})`, C-odd `d_{abc} F^a F^b F^c`, and
    covariant derivatives `D_{α₁} ⋯ D_{α_r} F_{μν}`. -/
abbrev ClosedLoopPoly4D : Type :=
  List ((Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool)

/-- Predicate identifying non-empty closed-loop monomials whose factors are all genuine non-empty closed loops. -/
def IsActiveClosedLoopPoly4D (p : ClosedLoopPoly4D) : Prop :=
  p ≠ [] ∧ ∀ item ∈ p, netLoopDisp4D item.2.1 = 0 ∧ item.2.1 ≠ []

/-- Product of `closedLoopTraceObs` factors over `p : ClosedLoopPoly4D`. -/
def closedLoopMonomial {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (p.map fun item ↦ closedLoopTraceObs R item.1 item.2.1 item.2.2 x U).prod

/-- Renormalized closed-loop combination `M_p + ∑_{(c_q, q) ∈ mix} c_q M_q` (`CP-6` & Footnote 1). -/
def closedLoopPolyCombo {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  closedLoopMonomial R p x U +
    (mix.map fun q ↦ q.1 * closedLoopMonomial R q.2 x U).sum

/-- **Unconditional Gauge Invariance of Closed-Loop Polynomial Combinations (`closedLoopPolyCombo_gauge_inv`).** -/
theorem closedLoopPolyCombo_gauge_inv {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    closedLoopPolyCombo R p mix x (gaugeTransform4D g U) = closedLoopPolyCombo R p mix x U := by
  have hmon : ∀ (q : ClosedLoopPoly4D),
      closedLoopMonomial R q x (gaugeTransform4D g U) = closedLoopMonomial R q x U := by
    intro q
    unfold closedLoopMonomial
    congr 1
    refine List.map_congr_left fun item _ ↦ ?_
    exact closedLoopTraceObs_gauge_inv R item.1 item.2.1 item.2.2 x g U
  unfold closedLoopPolyCombo
  rw [hmon p]
  congr 2
  refine List.map_congr_left fun q _ ↦ ?_
  rw [hmon q.2]

/-- Bare lattice rank-4 curvature-product observable `- Re Tr_R((U_{x,ij} - U_{x,ji})(U_{x,kl} - U_{x,lk}))`
    for Jaffe–Witten's `Tr(F_{ij}(x) F_{kl}(x))` (`CP-6(iii)`). -/
def latticeCurvQuadRaw {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  -(((R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
      (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))).trace).re

/-- **Exact Gauge Invariance & Rank-4 Curvature Symmetries of `latticeCurvQuadRaw`
    (`latticeCurvQuadRaw_gauge_inv_and_symm`, `CP-6(iii)`):**
    At every finite lattice spacing, `latticeCurvQuadRaw` is strictly gauge-invariant, antisymmetric
    in `(i, j)`, antisymmetric in `(k, l)`, and pair-symmetric under `(i, j) ↔ (k, l)`. -/
theorem latticeCurvQuadRaw_gauge_inv_and_symm
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j k l : Fin 4)
    (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    latticeCurvQuadRaw R i j k l x (gaugeTransform4D g U) = latticeCurvQuadRaw R i j k l x U ∧
    latticeCurvQuadRaw R j i k l x U = -latticeCurvQuadRaw R i j k l x U ∧
    latticeCurvQuadRaw R i j l k x U = -latticeCurvQuadRaw R i j k l x U ∧
    latticeCurvQuadRaw R k l i j x U = latticeCurvQuadRaw R i j k l x U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold latticeCurvQuadRaw
    rw [orientedPlaqHolonomy4D_gaugeTransform, orientedPlaqHolonomy4D_gaugeTransform,
      orientedPlaqHolonomy4D_gaugeTransform, orientedPlaqHolonomy4D_gaugeTransform]
    have hconj : ∀ u : G, R.ρ (g x * u * (g x)⁻¹) = R.ρ (g x) * R.ρ u * R.ρ (g x)⁻¹ := fun u ↦ by
      rw [R.ρ_mul, R.ρ_mul]
    rw [hconj, hconj, hconj, hconj]
    set A := R.ρ (orientedPlaqHolonomy4D U x i j)
    set A' := R.ρ (orientedPlaqHolonomy4D U x j i)
    set B := R.ρ (orientedPlaqHolonomy4D U x k l)
    set B' := R.ρ (orientedPlaqHolonomy4D U x l k)
    have hgi : R.ρ (g x)⁻¹ * R.ρ (g x) = 1 := by
      rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
    have hmul :
        (R.ρ (g x) * A * R.ρ (g x)⁻¹ - R.ρ (g x) * A' * R.ρ (g x)⁻¹) *
          (R.ρ (g x) * B * R.ρ (g x)⁻¹ - R.ρ (g x) * B' * R.ρ (g x)⁻¹) =
        R.ρ (g x) * ((A - A') * (B - B')) * R.ρ (g x)⁻¹ := by
      have ha : R.ρ (g x) * A * R.ρ (g x)⁻¹ - R.ρ (g x) * A' * R.ρ (g x)⁻¹ =
          R.ρ (g x) * (A - A') * R.ρ (g x)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have hb : R.ρ (g x) * B * R.ρ (g x)⁻¹ - R.ρ (g x) * B' * R.ρ (g x)⁻¹ =
          R.ρ (g x) * (B - B') * R.ρ (g x)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [ha, hb]
      calc (R.ρ (g x) * (A - A') * R.ρ (g x)⁻¹) * (R.ρ (g x) * (B - B') * R.ρ (g x)⁻¹)
          = R.ρ (g x) * (A - A') * (R.ρ (g x)⁻¹ * R.ρ (g x)) * (B - B') * R.ρ (g x)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (R.ρ (g x) * (A - A') * 1) * (B - B') * R.ρ (g x)⁻¹ := by
              rw [hgi]
        _ = R.ρ (g x) * ((A - A') * (B - B')) * R.ρ (g x)⁻¹ := by
              rw [Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgi, Matrix.one_mul]
  · unfold latticeCurvQuadRaw
    have hneg :
        (R.ρ (orientedPlaqHolonomy4D U x j i) - R.ρ (orientedPlaqHolonomy4D U x i j)) *
          (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k)) =
        -((R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
          (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))) := by
      rw [← neg_sub (R.ρ (orientedPlaqHolonomy4D U x i j)), Matrix.neg_mul]
    rw [hneg, Matrix.trace_neg, Complex.neg_re, neg_neg]
  · unfold latticeCurvQuadRaw
    have hneg :
        (R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
          (R.ρ (orientedPlaqHolonomy4D U x l k) - R.ρ (orientedPlaqHolonomy4D U x k l)) =
        -((R.ρ (orientedPlaqHolonomy4D U x i j) - R.ρ (orientedPlaqHolonomy4D U x j i)) *
          (R.ρ (orientedPlaqHolonomy4D U x k l) - R.ρ (orientedPlaqHolonomy4D U x l k))) := by
      rw [← neg_sub (R.ρ (orientedPlaqHolonomy4D U x k l)), Matrix.mul_neg]
    rw [hneg, Matrix.trace_neg, Complex.neg_re, neg_neg]
  · unfold latticeCurvQuadRaw
    rw [Matrix.trace_mul_comm]

/-- **Non-Triviality of C-Odd Closed-Loop `Im Tr` on `SU3Group` vs. Identical Vanishing on `SU2Group`
    (`su3_closedLoop_imTrace_nontrivial`, `CP-5` & `CP-6`):**
    1. On `SU3Group` (`N = 3`), the single-plaquette closed loop `[(0, true), (1, true), (0, false), (1, false)]`
       evaluated on a concrete link configuration achieves `closedLoopTraceObs ... true = 2 ≠ 0` (C-odd odderon
       curvature sector is genuinely active for `SU(N ≥ 3)`);
    2. On `SU2Group`, `closedLoopTraceObs su2GaugeCarrier.rep δ steps true x U = 0` identically for every loop. -/
theorem su3_closedLoop_imTrace_nontrivial :
    let steps₀ : List (Fin 4 × Bool) := [((0 : Fin 4), true), (1, true), (0, false), (1, false)]
    netLoopDisp4D steps₀ = 0 ∧
    (∃ U : Link4D (cube4 2) → SU3Group,
      closedLoopTraceObs su3GaugeCarrier.rep 0 steps₀ true 0 U = 2) ∧
    (∀ (δ : Fin 4 → ℤ) (steps : List (Fin 4 × Bool))
       (x : Site4D (cube4 2)) (U : Link4D (cube4 2) → SU2Group),
      closedLoopTraceObs su2GaugeCarrier.rep δ steps true x U = 0) := by
  intro steps₀
  have hdisp : netLoopDisp4D steps₀ = 0 := by
    funext μ
    fin_cases μ <;> decide
  refine ⟨hdisp, ?_, ?_⟩
  · let dVec : Fin 3 → ℂ := ![Complex.I, Complex.I, -1]
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal dVec
    have hU : D ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [D, dVec, Matrix.mul_apply, Matrix.diagonal_apply]
    have hdet : D.det = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [dVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : (![Complex.I, Complex.I, (-1 : ℂ)] : Fin 3 → ℂ) 2 = -1 := rfl
      rw [h2]
      calc Complex.I * Complex.I * (-1 : ℂ) = -(Complex.I ^ 2) := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    let g_odd : SU3Group := ⟨⟨D, hU⟩, hdet⟩
    let e₀ : Link4D (cube4 2) := ((0 : Site4D (cube4 2)), (0 : Fin 4))
    let U : Link4D (cube4 2) → SU3Group := fun e ↦ if e = e₀ then g_odd else 1
    refine ⟨U, ?_⟩
    have h1 : stepLinkElem4D U 0 ((0 : Fin 4), true) = g_odd := by
      simp [stepLinkElem4D, U, e₀]
    have h2 : stepLinkElem4D U (stepSite4D 0 ((0 : Fin 4), true)) ((1 : Fin 4), true) = 1 := by
      have hne : (stepSite4D (0 : Site4D (cube4 2)) ((0 : Fin 4), true), (1 : Fin 4)) ≠ e₀ := by
        intro heq
        have hdir : (1 : Fin 4) = 0 := congrArg Prod.snd heq
        exact absurd hdir (by decide)
      simp [stepLinkElem4D, U, hne]
    let y₂ : Site4D (cube4 2) :=
      stepSite4D (stepSite4D 0 ((0 : Fin 4), true)) ((1 : Fin 4), true)
    have h3 : stepLinkElem4D U y₂ ((0 : Fin 4), false) = 1 := by
      have hne : (y₂ - Pi.single (0 : Fin 4) 1, (0 : Fin 4)) ≠ e₀ := by
        intro heq
        exact absurd (congrFun (congrArg Prod.fst heq) 1) (by decide)
      simp [stepLinkElem4D, U, hne]
    let y₃ : Site4D (cube4 2) := stepSite4D y₂ ((0 : Fin 4), false)
    have h4 : stepLinkElem4D U y₃ ((1 : Fin 4), false) = 1 := by
      have hne : (y₃ - Pi.single (1 : Fin 4) 1, (1 : Fin 4)) ≠ e₀ := by
        intro heq
        have hdir : (1 : Fin 4) = 0 := congrArg Prod.snd heq
        exact absurd hdir (by decide)
      simp [stepLinkElem4D, U, hne]
    have hhol : pathHolonomy4D U (0 + idxSite (cube4 2) 0) steps₀ = g_odd := by
      rw [idxSite_zero, add_zero]
      dsimp [steps₀, pathHolonomy4D]
      rw [h1, h2, h3, h4]
      simp
    simp only [closedLoopTraceObs, hdisp, ↓reduceIte, hhol]
    change (Matrix.trace D).im = 2
    rw [Matrix.trace, Fin.sum_univ_three]
    simp [D, dVec]
    norm_num
  · intro δ steps x U
    unfold closedLoopTraceObs
    by_cases h0 : netLoopDisp4D steps = 0
    · simp only [h0, ↓reduceIte]
      set u : SU2Group := pathHolonomy4D U (x + idxSite (cube4 2) δ) steps
      obtain ⟨p, hp⟩ := su2_conj_su2Diag u
      have hconj_eq : p * su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u) * p⁻¹ = u := by
        rw [← hp]
        group
      rw [← hconj_eq, rep_char_conj]
      change (Matrix.trace (su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u)).1.1).im = 0
      rw [Matrix.trace, Fin.sum_univ_two]
      simp [su2Diag, su2OfPair]
    · simp only [h0, ↓reduceIte]

/-- Mixed `n`-point Wilson expectation of `n` site observables `φs : Fin n → Site4D N → (Link4D N → G) → ℝ`. -/
noncomputable def latticeMixedSiteCorrSites
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (σ : Fin n → Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, φs i (σ i) U)

/-- Piecewise-constant `(ℝ^4)^n` lift of `latticeMixedSiteCorrSites` at lattice spacing `a`. -/
noncomputable def latticeMixedSiteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (x : SpacetimeN n) : ℝ :=
  latticeMixedSiteCorrSites s β N n φs (fun i ↦ idxSite N (cellIdx a n x i))

noncomputable def latticeMixedSiteCorrBound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ) : ℝ :=
  ∑ σ : Fin n → Site4D N, |latticeMixedSiteCorrSites s β N n φs σ|

lemma abs_latticeMixedSiteCorr_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN n) :
    |latticeMixedSiteCorr s β N a n φs x| ≤ latticeMixedSiteCorrBound s β N n φs := by
  unfold latticeMixedSiteCorr latticeMixedSiteCorrBound
  exact Finset.single_le_sum
    (f := fun σ : Fin n → Site4D N ↦ |latticeMixedSiteCorrSites s β N n φs σ|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (fun i ↦ idxSite N (cellIdx a n x i)))

lemma measurable_latticeMixedSiteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ) :
    Measurable (latticeMixedSiteCorr s β N a n φs) := by
  have h : Measurable (fun k : Fin n → Fin 4 → ℤ ↦
      latticeMixedSiteCorrSites s β N n φs (fun i ↦ idxSite N (k i))) := measurable_of_countable _
  exact h.comp (measurable_cellIdx a n)

lemma memLp_latticeMixedSiteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ) :
    MemLp (fun x : SpacetimeN n ↦ ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound ?_ (latticeMixedSiteCorrBound s β N n φs)
    (Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.measurable_ofReal.comp
      (measurable_latticeMixedSiteCorr s β N a n φs)).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le s β N a n φs x

/-- **Mixed Multi-Channel Wilson–Haar Lattice Schwinger Distribution (`latticeMixedSchwinger`).** -/
noncomputable def latticeMixedSchwinger
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ) :
    TemperedDistribution (SpacetimeN n) ℂ :=
  MeasureTheory.Lp.toTemperedDistribution
    (MemLp.toLp _ (memLp_latticeMixedSiteCorr s β N a n φs))

/-- **Exact Consistency With Single-Channel `Peristrophe.latticeSchwinger` (`latticeMixedSchwinger_const_eq`).** -/
theorem latticeMixedSchwinger_const_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) :
    latticeMixedSchwinger s β N a n (fun _ ↦ φ) = latticeSchwinger s β N a φ n :=
  rfl

/-- **Bochner Integrability on `OffDiagSchwartzSubmodule 2` (`integrable_offDiag2_mul_radial`, Section 83.1):**
    Whenever `g : ℝ → ℝ` is continuous on `(0, ∞)`, `x ↦ F.1 x * (g (euclidNorm4 (x 0 - x 1)) : ℂ)`
    is genuinely Bochner-integrable on `SpacetimeN 2` for every `F : OffDiagSchwartzSubmodule 2`,
    guaranteeing `hTwoPoint_conn_schwinger_rep` never hits Mathlib's non-integrable junk zero. -/
theorem integrable_offDiag2_mul_radial
    (F : OffDiagSchwartzSubmodule 2) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) :
    Integrable (fun x : SpacetimeN 2 ↦ F.1 x * (g (euclidNorm4 (x 0 - x 1)) : ℂ)) volume := by
  rcases F.2 with ⟨δ, R, hδ, hR, hsep⟩
  let lo : ℝ := δ / 2
  have hlo_pos : 0 < lo := half_pos hδ
  let hi' : ℝ := max lo (2 * R + 1)
  let clampR' : ℝ → ℝ := fun r ↦ max lo (min hi' r)
  have hclamp'_cont : Continuous clampR' :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp'_mem : ∀ r : ℝ, clampR' r ∈ Set.Icc lo hi' := fun r ↦
    ⟨le_max_left _ _, max_le (le_max_left _ _) (min_le_left _ _)⟩
  have hIcc_sub : Set.Icc lo hi' ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_lt_of_le hlo_pos hr.1
  have hg_cl_cont : Continuous (fun r : ℝ ↦ g (clampR' r)) :=
    hg.comp_continuous hclamp'_cont fun r ↦ hIcc_sub (hclamp'_mem r)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono hIcc_sub)
  let M₀ : ℝ := max 0 M
  have heucl_cont : Continuous (fun x : SpacetimeN 2 ↦ euclidNorm4 (x 0 - x 1)) := by
    unfold euclidNorm4 euclidNormSq4
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun μ _ ↦ ?_)
    exact (((continuous_apply μ).comp (continuous_apply 0)).sub
      ((continuous_apply μ).comp (continuous_apply 1))).pow 2
  have hfun_eq : (fun x : SpacetimeN 2 ↦ F.1 x * (g (euclidNorm4 (x 0 - x 1)) : ℂ)) =
      fun x : SpacetimeN 2 ↦ F.1 x * (g (clampR' (euclidNorm4 (x 0 - x 1))) : ℂ) := by
    funext x
    by_cases hx : F.1 x = 0
    · simp [hx]
    · obtain ⟨hb, hs⟩ := hsep x hx
      have hd_sq : δ ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := hs 0 1 (by decide)
      have hd_le : δ ≤ euclidNorm4 (x 0 - x 1) := by
        unfold euclidNorm4
        rw [← Real.sqrt_sq hδ.le]
        exact Real.sqrt_le_sqrt hd_sq
      have hr_sq : euclidNormSq4 (x 0 - x 1) ≤ (2 * R) ^ 2 := by
        have htri : euclidNormSq4 (x 0 - x 1) ≤ 2 * euclidNormSq4 (x 0) + 2 * euclidNormSq4 (-x 1) := by
          simpa only [sub_eq_add_neg] using euclidNormSq4_add_le_two_mul (x 0) (-x 1)
        rw [euclidNormSq4_neg] at htri
        have hb0 := hb 0
        have hb1 := hb 1
        nlinarith
      have hr_le : euclidNorm4 (x 0 - x 1) ≤ 2 * R := by
        unfold euclidNorm4
        have h2R : 0 ≤ 2 * R := by linarith
        rw [← Real.sqrt_sq h2R]
        exact Real.sqrt_le_sqrt hr_sq
      have hcl_eq : clampR' (euclidNorm4 (x 0 - x 1)) = euclidNorm4 (x 0 - x 1) := by
        dsimp [clampR', lo, hi']
        have hmin_eq : min (max (δ / 2) (2 * R + 1)) (euclidNorm4 (x 0 - x 1)) =
            euclidNorm4 (x 0 - x 1) :=
          min_eq_right (le_trans (by linarith) (le_max_right (δ / 2) (2 * R + 1)))
        rw [hmin_eq]
        exact max_eq_right (by linarith)
      rw [hcl_eq]
  rw [hfun_eq]
  refine Integrable.mono' ((F.1.integrable (μ := volume)).norm.mul_const M₀)
    (F.1.continuous.mul (Complex.continuous_ofReal.comp (hg_cl_cont.comp heucl_cont))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hbM := hM (clampR' (euclidNorm4 (x 0 - x 1))) (hclamp'_mem _)
  exact le_trans hbM (le_max_right 0 M)

section KillingRatioAndOneLoopSlope

open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D

/-- **Exact Universal Parameter-Free One-Loop Bare-Coupling Slope (`oneLoopBetaSlope4D`, Section 66.2 & CP-7a).** -/
noncomputable def oneLoopBetaSlope4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  afOneLoopStep13 G L / Real.log 13

/-- **Tracelessness of Every Simple Lie Tangent Element (`lieTangent_trace_eq_zero`).**
    Deduplicated alias onto `CompactSimpleGaugeData4D.lieTangent_trace_eq_zero_general`. -/
theorem lieTangent_trace_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {X : Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    Matrix.trace X = 0 :=
  Aperanton.CompactSimpleGaugeData4D.lieTangent_trace_eq_zero_general L hX

/-- **First Exact `killingRatio` Evaluation in the Kernel (`killingRatio_su2_eq_four`, Section 66.2 & CP-7a).**
    Deduplicated alias onto `CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1`. -/
theorem killingRatio_su2_eq_four :
    killingRatio su2IsCompactConnectedSimpleLieGroup = 4 :=
  Aperanton.CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1

/-- **Exact Agreement With `Klitys.su2OneLoopStep` (`oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2`).** -/
theorem oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2 :
    oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      Aperanton.Klitys.su2OneLoopStep / Real.log 2 ∧
    oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) := by
  have hlog13 : Real.log 13 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) := by
    unfold oneLoopBetaSlope4D afOneLoopStep13
    rw [killingRatio_su2_eq_four]
    field_simp
    ring
  have h2 : Aperanton.Klitys.su2OneLoopStep / Real.log 2 = 11 / (6 * Real.pi ^ 2) := by
    rw [Aperanton.Klitys.su2OneLoopStep_eq]
    field_simp
  exact ⟨h1.trans h2.symm, h1⟩

end KillingRatioAndOneLoopSlope


/-! ## Section 2. The Hardened Official Jaffe–Witten Clauses & Full `ClayCompleteYangMills4D G L` Target -/

/-- Non-degenerate displaced-plaquette word (`w ≠ []` and `μ ≠ ν` on every factor, excluding
    Section 81's trivial `orientedPlaqHolonomy4D U y μ μ = 1` constant factors). -/
def IsProperPlaqWord4D (w : DisplacedPlaqMonomial4D) : Prop :=
  w ≠ [] ∧ ∀ item ∈ w, item.2.1 ≠ item.2.2

/-- Non-constancy of a closed-loop curvature polynomial `p` on `(G, R)` at some finite torus side `M + 1`,
    excluding backtracking identity walks and identically-zero `SU(2)` `Im Tr` loops while admitting all
    C-even curvature loops and all `SU(N ≥ 3)` C-odd odderon loops (`su3_closedLoop_imTrace_nontrivial`). -/
def IsNontrivialClosedLoopPoly4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) : Prop :=
  IsActiveClosedLoopPoly4D p ∧
  ∃ (M : ℕ) (U₁ U₂ : Link4D (cube4 (M + 1)) → G),
    closedLoopMonomial R p 0 U₁ ≠ closedLoopMonomial R p 0 U₂

/-- **Clause JW-1 (`MultiChannelCurvatureFieldSystem4D`, Hardened per `CP-4`, `CP-5`, `CP-6`, §69.3, §81, & §83.1):**
    Continuum quantum operator-valued distributions and full relativistic Hilbert space `H_full` for the
    gauge-invariant local curvature & covariant-derivative polynomial algebra (Jaffe–Witten §§3–6, Footnote 1):
    - Full separable Hilbert space `H_full` with isometric Poincaré-equivariant embedding `iotaCore : core.H →ₗᵢ[ℂ] H_full`
      (`iotaCore core.Ω = Ω_full`), dense multi-channel `mixedState`, and positive mass gap `0 < Δ_full ≤ core.Δ`
      across ALL channels including C-odd glueball sectors in `SU(N ≥ 3)` (`CP-5`);
    - Disjoint primary tags (`0^{++}`, `0^{-+}`, `2^{++}`, and 21-component `curvQuad i j k l` for `Tr F_{ij} F_{kl}`
      with non-zero continuum Weyl projections), `embedPoly` (`DisplacedPlaqMonomial4D`), and `embedLoopPoly`
      (`ClosedLoopPoly4D` with both `Re Tr` and `Im Tr` of arbitrary closed lattice paths `pathHolonomy4D`);
    - Engineering dimension grading `chanDim : ChannelIdx → ℕ` (`= 4` on `embedTag`), two-sided `[1/2, 1]`
      unit Schwartz-seminorm-ball normalization (`CP-6(iv)`), and unbounded dimension-graded `ℂ`-linear
      independence `hDim_filtration_unbounded` (refusing §69.3's 6D collapse and §81's 1D `[(-1, w), (1, v₀)]` collapse);
    - Covariant `SO⁺(1,3)` Lorentz tensor laws on `wightman_mixed` using `Λ.mat` (`covarLorentz_mat_vs_invMat_refutation`). -/
structure MultiChannelCurvatureFieldSystem4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L) where
  /-- Full multi-channel separable Hilbert space `H_full` extending `core.H` (`CP-5`). -/
  H_full : SeparableComplexHilbert
  Ω_full : H_full
  hΩ_full_norm : ‖Ω_full‖ = 1
  iotaCore : core.H →ₗᵢ[ℂ] H_full
  hΩ_full_eq : iotaCore core.Ω = Ω_full
  U_full : PoincareProper4D → (H_full →L[ℂ] H_full)
  hU_full_one : U_full 1 = ContinuousLinearMap.id ℂ H_full
  hU_full_mul : ∀ g₁ g₂ : PoincareProper4D,
    U_full (g₁ * g₂) = (U_full g₁).comp (U_full g₂)
  hU_full_vacuum : ∀ g : PoincareProper4D, U_full g Ω_full = Ω_full
  hU_full_unitary : ∀ (g : PoincareProper4D) (φ ψ : H_full),
    ⟪U_full g φ, U_full g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
  hU_full_trans_cont : ∀ ψ : H_full, Continuous (fun a : Spacetime4 ↦ U_full ⟨a, 1⟩ ψ)
  hU_full_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
    U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ)
  Δ_full : ℝ
  hΔ_full_pos : 0 < Δ_full
  hΔ_full_le_core : Δ_full ≤ core.Δ
  hFourier_spec_all_full : ∀ (φ ψ : H_full) (f : SchwartzMap Spacetime4 ℂ),
    (∀ p ∈ VacuumOrMassShell4D Δ_full, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_full ⟨x, 1⟩ ψ⟫_ℂ) = 0
  hFourier_spec_perp_full : ∀ (φ ψ : H_full) (f : SchwartzMap Spacetime4 ℂ),
    ⟪Ω_full, ψ⟫_ℂ = 0 →
    (∀ p ∈ PositiveMassShell4D Δ_full, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_full ⟨x, 1⟩ ψ⟫_ℂ) = 0
  U_tube_full : Spacetime4 → Spacetime4 → (H_full →L[ℂ] H_full)
  hTube_full_real : ∀ x : Spacetime4, U_tube_full x 0 = U_full ⟨x, 1⟩
  hTube_full_semigroup : ∀ (x₁ y₁ x₂ y₂ : Spacetime4),
    y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube_full (x₁ + x₂) (y₁ + y₂) = (U_tube_full x₁ y₁).comp (U_tube_full x₂ y₂)
  hTube_full_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4),
    y ∈ ClosedForwardCone4D →
    (U_full ⟨0, Λ⟩).comp ((U_tube_full x y).comp (U_full ⟨0, Λ⁻¹⟩)) =
      U_tube_full (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y)
  hTube_full_massGap : ∀ (ψ : H_full) (x y : Spacetime4),
    ⟪Ω_full, ψ⟫_ℂ = 0 →
    y ∈ ClosedForwardCone4D →
    ‖U_tube_full x y ψ‖ ≤ Real.exp (-Δ_full * properTime4D y) * ‖ψ‖
  hTube_full_iota : ∀ (x y : Spacetime4) (ψ : core.H),
    U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ)
  /-- Disjoint channel embeddings & classical engineering dimension grading (`CP-6` & Footnote 1). -/
  ChannelIdx : Type
  embedTag : CurvatureChannelTag4D ↪ ChannelIdx
  embedPoly : DisplacedPlaqMonomial4D ↪ ChannelIdx
  embedLoopPoly : ClosedLoopPoly4D ↪ ChannelIdx
  hTag_disjoint_poly : ∀ (t : CurvatureChannelTag4D) (w : DisplacedPlaqMonomial4D),
    embedTag t ≠ embedPoly w
  hTag_disjoint_loopPoly : ∀ (t : CurvatureChannelTag4D) (p : ClosedLoopPoly4D),
    embedTag t ≠ embedLoopPoly p
  hPoly_disjoint_loopPoly : ∀ (w : DisplacedPlaqMonomial4D) (p : ClosedLoopPoly4D),
    embedPoly w ≠ embedLoopPoly p
  chanDim : ChannelIdx → ℕ
  hChanDim_tag : ∀ t : CurvatureChannelTag4D, chanDim (embedTag t) = 4
  /-- Wavefunction renormalization and finite lower-or-equal-dimension operator-mixing parameters. -/
  Z_0mp : ℕ → ℝ
  hZ_0mp_pos : ∀ m : ℕ, 0 < Z_0mp m
  Z_2pp_diag : ℕ → ℝ
  hZ_2pp_diag_pos : ∀ m : ℕ, 0 < Z_2pp_diag m
  Z_2pp_off : ℕ → ℝ
  hZ_2pp_off_pos : ∀ m : ℕ, 0 < Z_2pp_off m
  Z_trace_mix : ℕ → ℝ
  c_trace_sub : ℕ → ℝ
  Z_curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  hZ_curvQuad_pos : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z_curvQuad i j k l m
  curvQuadMix : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  c_curvQuad_trace : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  c_curvQuad_sub : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  Z_poly : DisplacedPlaqMonomial4D → ℕ → ℝ
  hZ_poly_pos : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), 0 < Z_poly w m
  polyMix : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)
  hPolyMix_len : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (p : ℝ × DisplacedPlaqMonomial4D),
    p ∈ polyMix w m → p.2.length ≤ w.length
  c_poly : DisplacedPlaqMonomial4D → ℕ → ℝ
  Z_loopPoly : ClosedLoopPoly4D → ℕ → ℝ
  hZ_loopPoly_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_loopPoly p m
  loopPolyMix : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  c_loopPoly : ClosedLoopPoly4D → ℕ → ℝ
  /-- Local gauge-invariant lattice curvature observable for every channel `α` and rung `m`. -/
  φ_chan : ChannelIdx → ∀ m : ℕ,
    Site4D (cube4 (core.N_lat m)) → (Link4D (cube4 (core.N_lat m)) → G) → ℝ
  r_chan : ChannelIdx → ℕ → ℕ
  hr_chan_tendsto_zero : ∀ α : ChannelIdx,
    Tendsto (fun m : ℕ ↦ (r_chan α m : ℝ) * core.a_lat m) atTop (𝓝 0)
  hφ_chan_gauge_inv : ∀ (α : ChannelIdx) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m)))
    (g : Site4D (cube4 (core.N_lat m)) → G)
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan α m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_chan α m x U
  hφ_chan_shift_cov : ∀ (α : ChannelIdx) (m : ℕ)
    (x v : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan α m (x + v) (shiftConfig v U) = φ_chan α m x U
  hφ_chan_local : ∀ (α : ChannelIdx) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m)))
    (U V : Link4D (cube4 (core.N_lat m)) → G),
    (∀ e : Link4D (cube4 (core.N_lat m)),
      SiteNear4D (cube4 (core.N_lat m)) (r_chan α m) x e.1 → U e = V e) →
    φ_chan α m x U = φ_chan α m x V
  hφ_chan_cont : ∀ (α : ChannelIdx) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m))),
    Continuous (φ_chan α m x)
  /-- Exact lattice pins for `0^{++}`, `0^{-+}`, `2^{++}`, `Tr F_{ij} F_{kl}`, `embedPoly`, & `embedLoopPoly`. -/
  hPin_scalar0pp : ∀ m : ℕ, φ_chan (embedTag .scalar0pp) m = core.φ_lat m
  hPin_pseudoscalar0mp : ∀ (m : ℕ) (x : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan (embedTag .pseudoscalar0mp) m x U =
      Z_0mp m * plaqDualPseudoscalarField L.carrier.wilsonPlaq x U
  hPin_stress2pp : ∀ (μ ν : Fin 4) (m : ℕ) (x : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan (embedTag (.stress2pp μ ν)) m x U =
      (if μ = ν then Z_2pp_diag m else Z_2pp_off m) *
        plaqStressTensorFieldCov L.carrier.wilsonPlaq μ ν x U +
      (if μ = ν then (1 / 4 : ℝ) * (Z_trace_mix m * core.φ_lat m x U - c_trace_sub m) else 0)
  hPin_curvQuad : ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan (embedTag (.curvQuad i j k l)) m x U =
      Z_curvQuad i j k l m * latticeCurvQuadRaw L.carrier.rep i j k l x U +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        curvQuadMix i j k l m a b c d * latticeCurvQuadRaw L.carrier.rep a b c d x U) +
      c_curvQuad_trace i j k l m * core.φ_lat m x U - c_curvQuad_sub i j k l m
  hPin_poly : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan (embedPoly w) m x U =
      Z_poly w m *
        (displacedPlaqCombo L.carrier.wilsonPlaq w (polyMix w m) x U - c_poly w m)
  hPin_loopPoly : ∀ (p : ClosedLoopPoly4D) (m : ℕ)
    (x : Site4D (cube4 (core.N_lat m)))
    (U : Link4D (cube4 (core.N_lat m)) → G),
    φ_chan (embedLoopPoly p) m x U =
      Z_loopPoly p m *
        (closedLoopPolyCombo L.carrier.rep p (loopPolyMix p m) x U - c_loopPoly p m)
  /-- Continuum mixed `n`-point Euclidean Schwinger functionals with Wilson–Haar lattice origin. -/
  schwinger_mixed : ∀ n : ℕ, (Fin n → ChannelIdx) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  hSchwinger_mixed_zero : ∀ (αs : Fin 0 → ChannelIdx) (F : OffDiagSchwartzSubmodule 0),
    schwinger_mixed 0 αs F = F.1 0
  hSchwinger_scalar_eq : ∀ n : ℕ,
    schwinger_mixed n (fun _ ↦ embedTag .scalar0pp) = core.schwinger n
  hSchwinger_mixed_shift : ∀ (n : ℕ) (αs : Fin n → ChannelIdx) (a : Spacetime4)
    (F : OffDiagSchwartzSubmodule n),
    schwinger_mixed n αs (offDiagShiftN n a F) = schwinger_mixed n αs F
  hLattice_origin_mixed : ∀ (n : ℕ) (αs : Fin n → ChannelIdx) (F : OffDiagSchwartzSubmodule n),
    Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (core.N_lat m) := ⟨(core.hN_pos m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq (core.β_lat m)
          (cube4 (core.N_lat m)) (core.a_lat m) n (fun i ↦ φ_chan (αs i) m) F.1)
      atTop (𝓝 (schwinger_mixed n αs F))
  /-- Wick-rotation phases and holomorphic forward-tube bridge from `schwinger_mixed` to `wightman_mixed`. -/
  channelWickPhase : ChannelIdx → ℂ
  hWickPhase_tag : ∀ t : CurvatureChannelTag4D, channelWickPhase (embedTag t) = tagWickPhase t
  hWickPhase_ne_zero : ∀ α : ChannelIdx, channelWickPhase α ≠ 0
  wightman_mixed : ∀ n : ℕ, (Fin n → ChannelIdx) → TemperedDistribution (SpacetimeN n) ℂ
  hWightman_mixed_zero : ∀ (αs : Fin 0 → ChannelIdx) (F : SchwartzMap (SpacetimeN 0) ℂ),
    wightman_mixed 0 αs F = F 0
  hWightman_scalar_eq : ∀ n : ℕ,
    wightman_mixed n (fun _ ↦ embedTag .scalar0pp) = core.wightman n
  tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → ChannelIdx) → (Fin m → Fin 4 → ℂ) → ℂ
  hTube_mixed_holo : ∀ (m : ℕ) (αs : Fin (m + 1) → ChannelIdx)
    (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
    (∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) →
    DifferentiableAt ℂ
      (fun z : ℂ ↦ tubeFn_mixed m αs (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀)
  hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → ChannelIdx)
    (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    (∏ i : Fin (m + 1), channelWickPhase (αs i)) * schwinger_mixed (m + 1) αs F =
      ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x)
  hTube_mixed_wightman_boundary : ∀ (m : ℕ) (αs : Fin (m + 1) → ChannelIdx) (η : Spacetime4),
    η ∈ ForwardCone4D →
    ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Tendsto
        (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * tubeFn_mixed m αs (minkowskiTubeDiff m η ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (wightman_mixed (m + 1) αs F))
  /-- Translation invariance, spacelike locality, and exact covariant `SO⁺(1,3)` Lorentz laws (`Λ.mat`!). -/
  hWightman_mixed_shift : ∀ (n : ℕ) (αs : Fin n → ChannelIdx) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman_mixed n αs (schwartzShiftN n a F) = wightman_mixed n αs F
  hWightman_mixed_locality : ∀ (n : ℕ) (αs : Fin n → ChannelIdx)
    (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    wightman_mixed n (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
      (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = wightman_mixed n αs F
  hWightman_pseudoscalar_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman_mixed n (fun _ ↦ embedTag .pseudoscalar0mp) (schwartzLorentzN n Λ F) =
      wightman_mixed n (fun _ ↦ embedTag .pseudoscalar0mp) F
  hWightman_stress1_lorentz : ∀ (n : ℕ) (γs : Fin n → ChannelIdx),
    (∀ i : Fin n, γs i = embedTag .scalar0pp ∨ γs i = embedTag .pseudoscalar0mp) →
    ∀ (μ ν : Fin 4) (Λ : ProperOrthochronousLorentz4)
      (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
    wightman_mixed (n + 1) (Fin.cons (embedTag (.stress2pp μ ν)) γs)
      (schwartzLorentzN (n + 1) Λ F) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ.mat α μ : ℂ) * (Λ.mat β ν : ℂ) *
          wightman_mixed (n + 1) (Fin.cons (embedTag (.stress2pp α β)) γs) F
  hWightman_curvQuad1_lorentz : ∀ (n : ℕ) (γs : Fin n → ChannelIdx),
    (∀ r : Fin n, γs r = embedTag .scalar0pp ∨ γs r = embedTag .pseudoscalar0mp) →
    ∀ (i j k l : Fin 4) (Λ : ProperOrthochronousLorentz4)
      (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
    wightman_mixed (n + 1) (Fin.cons (embedTag (.curvQuad i j k l)) γs)
      (schwartzLorentzN (n + 1) Λ F) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d l : ℂ) *
          wightman_mixed (n + 1) (Fin.cons (embedTag (.curvQuad a b c d)) γs) F
  /-- Grounded one-field and multi-point Borchers state maps on `H_full` (`CP-4` & `CP-5`). -/
  channelState : ChannelIdx → (SchwartzMap Spacetime4 ℂ →L[ℂ] H_full)
  hState_scalar0pp : ∀ (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    channelState (embedTag .scalar0pp) f =
      iotaCore (core.wightmanState 1 (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)))
  hState_chan_trans : ∀ (α : ChannelIdx) (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ),
    U_full ⟨a, 1⟩ (channelState α f) =
      channelState α (SchwartzMap.compSubConstCLM ℂ a f)
  hState_chan_vacuum_inner : ∀ (α : ChannelIdx) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪Ω_full, channelState α f⟫_ℂ =
      wightman_mixed 1 ![α] (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf))
  hState_chan_inner : ∀ (α β : ChannelIdx) (R : ℝ) (hR : 0 < R)
    (f g : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪channelState α f, channelState β g⟫_ℂ =
      wightman_mixed 2 ![α, β]
        (schwartzProdOfCpt 2 R
          (starRevAppend (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ g)) hR
          (starRevAppend_bdd (fun _ : Fin 1 ↦ hf) (fun _ : Fin 1 ↦ hg)))
  mixedState : ∀ n : ℕ, (Fin n → ChannelIdx) → (SchwartzMap (SpacetimeN n) ℂ →L[ℂ] H_full)
  hMixedState_zero : ∀ (αs : Fin 0 → ChannelIdx) (F : SchwartzMap (SpacetimeN 0) ℂ),
    mixedState 0 αs F = F 0 • Ω_full
  hMixedState_scalar : ∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
    mixedState n (fun _ ↦ embedTag .scalar0pp) F = iotaCore (core.wightmanState n F)
  hMixedState_one : ∀ (α : ChannelIdx) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    mixedState 1 ![α] (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)) = channelState α f
  hMixedState_dense :
    Dense (Submodule.span ℂ (⋃ (n : ℕ) (αs : Fin n → ChannelIdx), Set.range (mixedState n αs)) :
      Set H_full)
  hMixedState_trans : ∀ (n : ℕ) (αs : Fin n → ChannelIdx) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN n) ℂ),
    U_full ⟨a, 1⟩ (mixedState n αs F) = mixedState n αs (schwartzShiftN n a F)
  hMixedState_inner : ∀ (r s : ℕ) (αs : Fin r → ChannelIdx) (βs : Fin s → ChannelIdx)
    (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ)
    (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪mixedState r αs (schwartzProdOfCpt r R f hR hf),
      mixedState s βs (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      wightman_mixed (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  /-- Continuum `Tr F_{ij} F_{kl}` algebraic symmetries and non-zero 10D Weyl projection (`CP-6(iii)`). -/
  hCurvQuad_antisymm_left : ∀ i j k l : Fin 4,
    channelState (embedTag (.curvQuad j i k l)) = -channelState (embedTag (.curvQuad i j k l))
  hCurvQuad_antisymm_right : ∀ i j k l : Fin 4,
    channelState (embedTag (.curvQuad i j l k)) = -channelState (embedTag (.curvQuad i j k l))
  hCurvQuad_pair_symm : ∀ i j k l : Fin 4,
    channelState (embedTag (.curvQuad k l i j)) = channelState (embedTag (.curvQuad i j k l))
  hExcited_curvQuad_weyl :
    ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_full, channelState (embedTag (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
      ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
        channelState (embedTag (.curvQuad i j k l)) f ≠
          c₀ • channelState (embedTag .scalar0pp) f +
            c₁ • channelState (embedTag .pseudoscalar0mp) f +
            ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • channelState (embedTag (.stress2pp μ ν)) f
  /-- Parity orthogonality, excited states, two-sided `[1/2, 1]` Schwartz-ball normalization (`CP-6(iv)`),
      and unbounded dimension-graded `ℂ`-linear independence (`CP-6`, §69.3, & §81). -/
  hParity_orthog : ∀ f g : SchwartzMap Spacetime4 ℂ,
    ⟪channelState (embedTag .scalar0pp) f, channelState (embedTag .pseudoscalar0mp) g⟫_ℂ = 0
  hExcited_scalar0pp : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag .scalar0pp) f⟫_ℂ = 0 ∧
    channelState (embedTag .scalar0pp) f ≠ 0
  hExcited_pseudoscalar0mp : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag .pseudoscalar0mp) f⟫_ℂ = 0 ∧
    channelState (embedTag .pseudoscalar0mp) f ≠ 0
  hExcited_stress01 : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
    channelState (embedTag (.stress2pp 0 1)) f ≠ 0
  hPoly_excited : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
    ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_full, channelState (embedPoly w) f⟫_ℂ = 0 ∧
      channelState (embedPoly w) f ≠ 0
  q_norm : ℕ
  hLoopPoly_norm_upper : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
    ∀ f : SchwartzMap Spacetime4 ℂ,
      (Finset.Iic (q_norm * (chanDim (embedLoopPoly p) + 1),
        q_norm * (chanDim (embedLoopPoly p) + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
      ‖channelState (embedLoopPoly p) f -
        ⟪Ω_full, channelState (embedLoopPoly p) f⟫_ℂ • Ω_full‖ ≤ 1
  hLoopPoly_norm_lower : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
    ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      (Finset.Iic (q_norm * (chanDim (embedLoopPoly p) + 1),
        q_norm * (chanDim (embedLoopPoly p) + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
      ⟪Ω_full, channelState (embedLoopPoly p) f⟫_ℂ = 0 ∧
      (1 / 2 : ℝ) ≤ ‖channelState (embedLoopPoly p) f‖
  hDim_filtration_unbounded : ∀ D : ℕ,
    ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
      (f : Fin D → SchwartzMap Spacetime4 ℂ),
      (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
      (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
      (∀ i : Fin D, D ≤ chanDim (embedPoly (w i)) ∧ D ≤ chanDim (embedLoopPoly (p i))) ∧
      (∀ i : Fin D, ⟪Ω_full, channelState (embedPoly (w i)) (f i)⟫_ℂ = 0) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedPoly (w i))) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedLoopPoly (p i))) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedPoly (w i)) (f i))

/-- **Vacuum Uniqueness & Mean Clustering Across the Full Multi-Channel Hilbert Space `H_full`
    (`vacuum_and_mean_cluster_full_of_jw1`, `CP-5` & §83.2):**
    For every `jw1 : MultiChannelCurvatureFieldSystem4D G L core`:
    1. Every vector `ψ : jw1.H_full` fixed by all spacetime translations `jw1.U_full ⟨a, 1⟩` equals
       `⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full` (unique vacuum across all channels, including C-odd glueballs);
    2. Every Schwartz test `f` whose Minkowski Fourier transform vanishes on `PositiveMassShell4D jw1.Δ_full`
       clusters all matrix elements `∫ f(x) ⟪φ, jw1.U_full ⟨x, 1⟩ ψ⟫ dx = (∫ f) ⟪φ, Ω_full⟫ ⟪Ω_full, ψ⟫`. -/
theorem vacuum_and_mean_cluster_full_of_jw1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    (∀ ψ : jw1.H_full, (∀ a : Spacetime4, jw1.U_full ⟨a, 1⟩ ψ = ψ) →
      ψ = ⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full) ∧
    (∀ (φ ψ : jw1.H_full) (f : SchwartzMap Spacetime4 ℂ),
      (∀ p ∈ PositiveMassShell4D jw1.Δ_full, minkowskiFourier f p = 0) →
      (∫ x : Spacetime4, f x * ⟪φ, jw1.U_full ⟨x, 1⟩ ψ⟫_ℂ) =
        (∫ x : Spacetime4, f x) * (⟪φ, jw1.Ω_full⟫_ℂ * ⟪jw1.Ω_full, ψ⟫_ℂ)) := by
  have hnorm_U : ∀ (a : Spacetime4) (ψ : jw1.H_full), ‖jw1.U_full ⟨a, 1⟩ ψ‖ ≤ ‖ψ‖ := by
    intro a ψ
    have hu := congrArg RCLike.re (jw1.hU_full_unitary ⟨a, 1⟩ ψ ψ)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hu
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu)
  refine ⟨fun ψ hψ ↦
      invariant_eq_smul_of_spec_perp jw1.Ω_full jw1.hΩ_full_norm
        (fun a ↦ jw1.U_full ⟨a, 1⟩) (fun a ↦ jw1.hU_full_vacuum ⟨a, 1⟩)
        jw1.hΔ_full_pos
        (fun φ' ψ' f' h1 h2 ↦ jw1.hFourier_spec_perp_full φ' ψ' f' h1 h2) ψ hψ,
    fun φ ψ f hf ↦
      mean_cluster_of_spec_perp jw1.Ω_full jw1.hΩ_full_norm
        (fun a ↦ jw1.U_full ⟨a, 1⟩) (fun a ↦ jw1.hU_full_vacuum ⟨a, 1⟩)
        (fun ψ' ↦ jw1.hU_full_trans_cont ψ') hnorm_U
        (fun φ' ψ' f' h1 h2 ↦ jw1.hFourier_spec_perp_full φ' ψ' f' h1 h2) φ ψ f hf⟩

/-- **Clause JW-2 (`ShortDistanceAsymptoticFreedomClause4D`, Hardened per `66.2–66.3`, `CP-7`, & §83.1):**
    Short-distance UV agreement with non-Abelian perturbative asymptotic freedom:
    - Pins the parameter-free 1-loop bare-coupling slope directly to `oneLoopBetaSlope4D G L`;
    - Pins `Λ_YM > 0` uniquely via the constant-term two-loop asymptotic `hBeta_twoLoop_asymptotic`;
    - Enforces `ContinuousOn twoPointRadial (Set.Ioi 0)` (`integrable_offDiag2_mul_radial` eliminates
      Mathlib Bochner non-integrable junk zeros) and `r^8 (log(1/r))^2 twoPointRadial(r) → c_AF > 0`. -/
structure ShortDistanceAsymptoticFreedomClause4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L) where
  Λ_YM : ℝ
  hΛ_YM_pos : 0 < Λ_YM
  c_AF : ℝ
  hc_AF_pos : 0 < c_AF
  hBeta_log_scaling :
    Tendsto (fun m : ℕ ↦ core.β_lat m / Real.log (1 / core.a_lat m))
      atTop (𝓝 (oneLoopBetaSlope4D G L))
  hBeta_twoLoop_asymptotic :
    Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * core.a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * core.a_lat m))))
      atTop (𝓝 0)
  vac1 : ℂ
  hSchwinger1_const : ∀ f : OffDiagSchwartzSubmodule 1,
    core.schwinger 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x)
  twoPointRadial : ℝ → ℝ
  hTwoPointRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0)
  hTwoPoint_conn_schwinger_rep : ∀ F : OffDiagSchwartzSubmodule 2,
    core.schwinger 2 F - vac1 ^ 2 * (∫ x : SpacetimeN 2, F.1 x) =
      ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ)
  hShortDistance_af_limit :
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)

/-- Dot-notation projection returning the parameter-free 1-loop slope `oneLoopBetaSlope4D G L`. -/
noncomputable def ShortDistanceAsymptoticFreedomClause4D.c_beta_log
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (_ : ShortDistanceAsymptoticFreedomClause4D G L core) : ℝ :=
  oneLoopBetaSlope4D G L

/-- **Clause JW-3 (`ConservedContinuumStressTensorClause4D`, Hardened per §63/64 K49 & `CP-5`):**
    Conserved symmetric covariant continuum stress-energy tensor `T_{μν}` on `jw1.H_full`, grounded
    on ALL multi-channel Borchers states `jw1.mixedState` in `jw1.wightman_mixed` and generating
    covariant Poincaré four-momentum on `jw1.H_full` with `Complex.I * p_val`. -/
structure ConservedContinuumStressTensorClause4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) where
  stressMatrixElem : jw1.H_full → jw1.H_full → Fin 4 → Fin 4 → TemperedDistribution Spacetime4 ℂ
  hStress_vacuum_state : ∀ (ψ : jw1.H_full) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    stressMatrixElem ψ jw1.Ω_full μ ν f =
      ⟪ψ, jw1.channelState (jw1.embedTag (.stress2pp μ ν)) f⟫_ℂ
  hStress_borchers_matrix_elem :
    ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (R : ℝ) (hR : 0 < R)
      (f : Fin r → SchwartzMap Spacetime4 ℂ)
      (h : SchwartzMap Spacetime4 ℂ)
      (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hh : ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (μ ν : Fin 4),
      stressMatrixElem
        (jw1.mixedState r αs (schwartzProdOfCpt r R f hR hf))
        (jw1.mixedState s βs (schwartzProdOfCpt s R g hR hg))
        μ ν h =
      jw1.wightman_mixed (r + (s + 1))
        (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
          (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
        (schwartzProdOfCpt (r + (s + 1)) R (starRevAppend f (Fin.cons h g)) hR
          (starRevAppend_bdd hf (fun k ↦ by
            refine Fin.cases ?_ ?_ k
            · simpa using hh
            · intro j; simpa using hg j)))
  hStress_symm_state : ∀ (μ ν : Fin 4),
    jw1.channelState (jw1.embedTag (.stress2pp μ ν)) =
      jw1.channelState (jw1.embedTag (.stress2pp ν μ))
  hStress_symm_elem : ∀ (φ ψ : jw1.H_full) (μ ν : Fin 4),
    stressMatrixElem φ ψ μ ν = stressMatrixElem φ ψ ν μ
  hStress_conserved_state : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    HasDerivAt
      (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
      0 0
  hStress_conserved_elem : ∀ (φ ψ : jw1.H_full) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    HasDerivAt
      (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        stressMatrixElem φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
      0 0
  c_trace_anom : ℝ
  hc_trace_anom_ne_zero : c_trace_anom ≠ 0
  hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
      jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
      (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f
  hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
    jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0
  timeCutoff : ℝ → ℝ
  hTimeCutoff_int_one : (∫ t : ℝ, timeCutoff t) = 1
  hTimeCutoff_supp : ∀ t : ℝ, timeCutoff t ≠ 0 → |t| ≤ 1
  spatialCutoffSeq : ℕ → SchwartzMap Spacetime4 ℂ
  hSpatialCutoff_plateau : ∀ (R_idx : ℕ) (x : Spacetime4),
    (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≤ ((R_idx : ℝ) + 1) ^ 2 →
    spatialCutoffSeq R_idx x = (timeCutoff (x 0) : ℂ)
  hPoincare_momentum_gen : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
    (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
    let ψ := jw1.mixedState r αs F
    ∃ p_val : ℂ,
      HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ)
        (Complex.I * p_val) 0 ∧
      Tendsto (fun R_idx : ℕ ↦ stressMatrixElem φ ψ 0 ν (spatialCutoffSeq R_idx))
        atTop (𝓝 p_val)

/-- **Clause JW-4 (`ShortDistanceWilsonOPEClause4D`, Hardened per `CP-8` & §83.1):**
    Short-distance Wilson Operator Product Expansion stated **directly on `jw1.schwinger_mixed (n + 2)`**
    with NO free `dimDeficit` field: every Wilson coefficient `wilsonC a b K k z` obeys the prescribed
    engineering-dimension singularity bound `|z|^{chanDim C_k - chanDim A - chanDim B} (1 + |log |z||)^{logPower}`,
    and the scalar `0^{++} × 0^{++}` identity coefficient matches asymptotic freedom
    `r^8 (log(1/r))^2 C_id(r • u) → jw2.c_AF` across all Euclidean unit vectors `u`. -/
structure ShortDistanceWilsonOPEClause4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (base : GroundedYangMills4D G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore)
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore) where
  r_OPE : ℝ
  hr_OPE_pos : 0 < r_OPE
  M_rem : ℕ → ℝ
  hM_rem_zero_ge : -5 ≤ M_rem 0
  hM_rem_atTop : Tendsto M_rem atTop atTop
  opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → jw1.ChannelIdx
  wilsonIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ
  wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ
  logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ
  ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ
  hWilsonC_power_log_bound :
    ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
      ‖wilsonC a b K k z‖ ≤
        ampBound a b K k *
          (euclidNorm4 z) ^
            ((jw1.chanDim (opeBasis a b K k) : ℝ) -
              (jw1.chanDim (jw1.embedTag a) : ℝ) -
              (jw1.chanDim (jw1.embedTag b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k)
  remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
    (Fin n → jw1.ChannelIdx) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ
  hOPE_asymptotic_remainder :
    ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → jw1.ChannelIdx)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_OPE (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (M_rem K)) + 9) →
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
      ‖jw1.schwinger_mixed (n + 2) (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
        (wilsonIdentityC a b z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed n γs F_spec +
          ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (M_rem K)
  hIdentity_scalar_ne_zero : ∀ z : Spacetime4,
    0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
    wilsonIdentityC .scalar0pp .scalar0pp z ≠ 0
  hIdentity_scalar_af_limit :
    ∀ u : Spacetime4, euclidNorm4 u = 1 →
      Tendsto
        (fun r : ℝ ↦
          ((r ^ 8 * (Real.log (1 / r)) ^ 2 : ℝ) : ℂ) *
            wilsonIdentityC .scalar0pp .scalar0pp (r • u))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (jw2.c_AF : ℂ))

/-- **Clause CP-10 (`ForwardTubeHolomorphyClause4D`, Sections 76.2 & 83.1):**
    Weak closed-tube continuity on `Spacetime4 × ClosedForwardCone4D` and coordinatewise holomorphy
    on `ForwardCone4D` for BOTH `core.U_tube` and `jw1.U_tube_full`, closing Section 76.2's
    discontinuous stand-in `D x y = if y = 0 then U ⟨x, 1⟩ else 0`. -/
structure ForwardTubeHolomorphyClause4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) where
  hCoreTube_cont : ∀ (φ ψ : core.H),
    ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, core.U_tube p.1 p.2 ψ⟫_ℂ)
      (Set.univ ×ˢ ClosedForwardCone4D)
  hCoreTube_holo : ∀ (φ ψ : core.H) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
    imVec4 z₀ ∈ ForwardCone4D →
    DifferentiableAt ℂ
      (fun w : ℂ ↦
        let z := Function.update z₀ μ₀ w
        ⟪φ, core.U_tube (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
      (z₀ μ₀)
  hFullTube_cont : ∀ (φ ψ : jw1.H_full),
    ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, jw1.U_tube_full p.1 p.2 ψ⟫_ℂ)
      (Set.univ ×ˢ ClosedForwardCone4D)
  hFullTube_holo : ∀ (φ ψ : jw1.H_full) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
    imVec4 z₀ ∈ ForwardCone4D →
    DifferentiableAt ℂ
      (fun w : ℂ ↦
        let z := Function.update z₀ μ₀ w
        ⟪φ, jw1.U_tube_full (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
      (z₀ μ₀)

/-- **THE MANDATED CLAY-COMPLETE 4D YANG–MILLS TARGET (`ClayCompleteYangMills4D G L`):**
    Extends `GroundedYangMills4D G L` with all four hardened official Jaffe–Witten continuum
    quantum-field clauses (`jw1_local_poly`, `jw2_asymptotic_freedom`, `jw3_stress_tensor`,
    `jw4_wilson_ope`) plus `cp10_tube_holo` (`CP-10`). -/
structure ClayCompleteYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    extends GroundedYangMills4D G L where
  jw1_local_poly :
    MultiChannelCurvatureFieldSystem4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw2_asymptotic_freedom :
    ShortDistanceAsymptoticFreedomClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore
  jw3_stress_tensor :
    ConservedContinuumStressTensorClause4D G L
      toGroundedYangMills4D.toGroundedYangMills4DCore jw1_local_poly
  jw4_wilson_ope :
    ShortDistanceWilsonOPEClause4D G L toGroundedYangMills4D jw1_local_poly jw2_asymptotic_freedom
  cp10_tube_holo :
    ForwardTubeHolomorphyClause4D G L toGroundedYangMills4D.toGroundedYangMills4DCore jw1_local_poly

/-- Canonical projection from `ClayCompleteYangMills4D G L` to `GroundedYangMills4D G L`. -/
def clayCompleteYangMills4D_toGrounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) : GroundedYangMills4D G L :=
  Q.toGroundedYangMills4D

/-- **CP-1 (`ClayYangMillsForGroup4D`):**
    Single-group-and-carrier Clay Millennium Yang–Mills existence, Jaffe–Witten completeness, and
    mass-gap proposition for `(G, L)`. -/
def ClayYangMillsForGroup4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  Nonempty (ClayCompleteYangMills4D G L)

/-- **CP-1 (`ClayYangMillsStatement4D`, Section 70.4c & Section 83.1):**
    Jaffe–Witten's exact group-level Clay Millennium Yang–Mills & Mass Gap statement: for every
    compact connected simple Lie group `G`, there exists a faithful/admissible datum `L` whose
    continuum quantum Yang–Mills theory `ClayCompleteYangMills4D G L` exists with a mass gap. -/
def ClayYangMillsStatement4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
    Nonempty (IsCompactConnectedSimpleLieGroup G) →
    ∃ L : IsCompactConnectedSimpleLieGroup G,
      Nonempty (ClayCompleteYangMills4D G L)

/-- **CP-1 (`ClayYangMillsUniformCarrierStatement4D`, Section 70.4c & Section 83.1):**
    Stronger carrier-universal statement quantifying over EVERY `L : IsCompactConnectedSimpleLieGroup G`. -/
def ClayYangMillsUniformCarrierStatement4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G),
    Nonempty (ClayCompleteYangMills4D G L)

/-- `ClayYangMillsUniformCarrierStatement4D` (`∀ L`) implies `ClayYangMillsStatement4D` (`∃ L`). -/
theorem clayYangMillsUniformCarrier_implies_statement4D
    (h : ClayYangMillsUniformCarrierStatement4D) :
    ClayYangMillsStatement4D := by
  intro G _ _ _ _ _ _ _ _ ⟨L⟩
  exact ⟨L, h G L⟩

/-- Projection from `ClayYangMillsStatement4D` (`∃ L`) to `∃ L, Nonempty (GroundedYangMills4D G L)`. -/
theorem clayYangMillsStatement4D_implies_grounded_exists
    (h : ClayYangMillsStatement4D)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (hG : Nonempty (IsCompactConnectedSimpleLieGroup G)) :
    ∃ L : IsCompactConnectedSimpleLieGroup G, Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨L, ⟨Q⟩⟩ := h G hG
  exact ⟨L, ⟨clayCompleteYangMills4D_toGrounded Q⟩⟩

/-- Projection from `ClayYangMillsUniformCarrierStatement4D` (`∀ L`) to `Nonempty (GroundedYangMills4D G L)`. -/
theorem clayYangMillsUniformCarrier_implies_grounded
    (h : ClayYangMillsUniformCarrierStatement4D)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨Q⟩ := h G L
  exact ⟨clayCompleteYangMills4D_toGrounded Q⟩

/-- **Derived 1-Loop Positivity & Universal 2-Loop `51 / 121` Ratio (`jw2_c_beta_log_pos_and_twoLoop_eq_51_121`).** -/
theorem jw2_c_beta_log_pos_and_twoLoop_eq_51_121
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L core) :
    0 < jw2.c_beta_log ∧
    Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2) = 51 / 121 := by
  have haf := (connectedLieAsymptoticFreedom_pos G L).2.2.1
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  exact ⟨div_pos haf hlog13, twoLoop_exponent_ymBeta L.quotientDatum.root L.quotientDatum.hvalid⟩

private lemma tendsto_log_inv_scale_atTop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) {Λ : ℝ} (hΛ : 0 < Λ) :
    Tendsto (fun m : ℕ ↦ Real.log (1 / (Λ * core.a_lat m))) atTop atTop := by
  have hprod0 : Tendsto (fun m : ℕ ↦ Λ * core.a_lat m) atTop (𝓝 (Λ * 0)) :=
    tendsto_const_nhds.mul core.ha_tendsto_zero
  rw [mul_zero] at hprod0
  have hprod_gt : Tendsto (fun m : ℕ ↦ Λ * core.a_lat m) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hprod0, Eventually.of_forall fun m ↦ mul_pos hΛ (core.ha_pos m)⟩
  have hinv : Tendsto (fun m : ℕ ↦ (Λ * core.a_lat m)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hprod_gt
  have hcomp : Tendsto (fun m : ℕ ↦ Real.log ((Λ * core.a_lat m)⁻¹)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv
  exact hcomp.congr fun m ↦ by simp only [one_div]

/-- **Uniqueness of `Λ_YM` & Derived Two-Loop `log log` Ratio (`lambdaYM_unique_and_twoLoop_ratio`, `66.3` & `CP-7b`).** -/
theorem lambdaYM_unique_and_twoLoop_ratio
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L core) :
    let c₁ := oneLoopBetaSlope4D G L
    let r₂ := Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)
    Tendsto
      (fun m : ℕ ↦
        (core.β_lat m - c₁ * Real.log (1 / (jw2.Λ_YM * core.a_lat m))) /
          Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m))))
      atTop (𝓝 (c₁ * (51 / 121))) ∧
    (∀ (Λ' : ℝ), 0 < Λ' →
      Tendsto
        (fun m : ℕ ↦
          core.β_lat m - c₁ * Real.log (1 / (Λ' * core.a_lat m)) -
            c₁ * r₂ * Real.log (Real.log (1 / (Λ' * core.a_lat m))))
        atTop (𝓝 0) →
      Λ' = jw2.Λ_YM) ∧
    ¬ Tendsto
      (fun m : ℕ ↦
        core.β_lat m - c₁ * Real.log (1 / ((2 * jw2.Λ_YM) * core.a_lat m)) -
          c₁ * r₂ * Real.log (Real.log (1 / ((2 * jw2.Λ_YM) * core.a_lat m))))
      atTop (𝓝 0) := by
  intro c₁ r₂
  have hc1_pos : 0 < c₁ := (jw2_c_beta_log_pos_and_twoLoop_eq_51_121 jw2).1
  have hr2_eq : r₂ = 51 / 121 := (jw2_c_beta_log_pos_and_twoLoop_eq_51_121 jw2).2
  have hL1_top : Tendsto (fun m : ℕ ↦ Real.log (1 / (jw2.Λ_YM * core.a_lat m))) atTop atTop :=
    tendsto_log_inv_scale_atTop core jw2.hΛ_YM_pos
  have hLL1_top :
      Tendsto (fun m : ℕ ↦ Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL1_top
  have hratio : Tendsto
      (fun m : ℕ ↦
        (core.β_lat m - c₁ * Real.log (1 / (jw2.Λ_YM * core.a_lat m))) /
          Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m))))
      atTop (𝓝 (c₁ * (51 / 121))) := by
    have hinv_ll :
        Tendsto (fun m : ℕ ↦ (Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m))))⁻¹)
          atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hLL1_top
    have hmul0 :
        Tendsto
          (fun m : ℕ ↦
            (core.β_lat m - c₁ * Real.log (1 / (jw2.Λ_YM * core.a_lat m)) -
              c₁ * r₂ * Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m)))) *
              (Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m))))⁻¹)
          atTop (𝓝 (0 * 0)) :=
      jw2.hBeta_twoLoop_asymptotic.mul hinv_ll
    have hadd := hmul0.add (tendsto_const_nhds (x := c₁ * r₂))
    rw [mul_zero, zero_add, hr2_eq] at hadd
    refine hadd.congr' ?_
    filter_upwards [hLL1_top.eventually_gt_atTop 0] with m hm_pos
    have hm_ne : Real.log (Real.log (1 / (jw2.Λ_YM * core.a_lat m))) ≠ 0 := hm_pos.ne'
    field_simp [hm_ne]
    ring
  have huniq : ∀ (Λ' : ℝ), 0 < Λ' →
      Tendsto
        (fun m : ℕ ↦
          core.β_lat m - c₁ * Real.log (1 / (Λ' * core.a_lat m)) -
            c₁ * r₂ * Real.log (Real.log (1 / (Λ' * core.a_lat m))))
        atTop (𝓝 0) →
      Λ' = jw2.Λ_YM := by
    intro Λ' hΛ'_pos hAsymp'
    let L₁ : ℕ → ℝ := fun m ↦ Real.log (1 / (jw2.Λ_YM * core.a_lat m))
    let L₂ : ℕ → ℝ := fun m ↦ Real.log (1 / (Λ' * core.a_lat m))
    let ΔL : ℝ := Real.log (Λ' / jw2.Λ_YM)
    have hL2_top : Tendsto L₂ atTop atTop := tendsto_log_inv_scale_atTop core hΛ'_pos
    have hL_diff : ∀ m : ℕ, L₁ m = L₂ m + ΔL := by
      intro m
      have hu1 : 0 < 1 / (jw2.Λ_YM * core.a_lat m) :=
        one_div_pos.mpr (mul_pos jw2.hΛ_YM_pos (core.ha_pos m))
      have hu2 : 0 < 1 / (Λ' * core.a_lat m) :=
        one_div_pos.mpr (mul_pos hΛ'_pos (core.ha_pos m))
      have hsub : L₁ m - L₂ m = ΔL := by
        dsimp [L₁, L₂, ΔL]
        rw [← Real.log_div hu1.ne' hu2.ne']
        congr 1
        have ha := (core.ha_pos m).ne'
        have h1 := jw2.hΛ_YM_pos.ne'
        have h2 := hΛ'_pos.ne'
        field_simp
      linarith
    have hll_diff_zero : Tendsto (fun m : ℕ ↦ Real.log (L₁ m) - Real.log (L₂ m)) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun m : ℕ ↦ (L₂ m)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hL2_top
      have harg1 : Tendsto (fun m : ℕ ↦ 1 + ΔL * (L₂ m)⁻¹) atTop (𝓝 (1 + ΔL * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hinv2)
      rw [mul_zero, add_zero] at harg1
      have hlog_cont : Tendsto Real.log (𝓝 1) (𝓝 0) := by
        have hc := (Real.continuousAt_log one_ne_zero).tendsto
        rw [Real.log_one] at hc
        exact hc
      have hcomp := hlog_cont.comp harg1
      refine hcomp.congr' ?_
      filter_upwards [hL1_top.eventually_gt_atTop 0, hL2_top.eventually_gt_atTop 0]
        with m hm1 hm2
      change Real.log (1 + ΔL * (L₂ m)⁻¹) = Real.log (L₁ m) - Real.log (L₂ m)
      rw [← Real.log_div hm1.ne' hm2.ne']
      congr 1
      have hd : Real.log (1 / (jw2.Λ_YM * core.a_lat m)) = L₂ m + ΔL := hL_diff m
      rw [hd]
      have hm2_ne : L₂ m ≠ 0 := hm2.ne'
      field_simp [hm2_ne]
    have hsub_zero : Tendsto
        (fun m : ℕ ↦
          (core.β_lat m - c₁ * L₂ m - c₁ * r₂ * Real.log (L₂ m)) -
            (core.β_lat m - c₁ * L₁ m - c₁ * r₂ * Real.log (L₁ m)))
        atTop (𝓝 (0 - 0)) :=
      hAsymp'.sub jw2.hBeta_twoLoop_asymptotic
    rw [sub_zero] at hsub_zero
    have hsub_lim : Tendsto
        (fun m : ℕ ↦
          (core.β_lat m - c₁ * L₂ m - c₁ * r₂ * Real.log (L₂ m)) -
            (core.β_lat m - c₁ * L₁ m - c₁ * r₂ * Real.log (L₁ m)))
        atTop (𝓝 (c₁ * ΔL)) := by
      have hrhs : Tendsto
          (fun m : ℕ ↦ c₁ * ΔL + (c₁ * r₂) * (Real.log (L₁ m) - Real.log (L₂ m)))
          atTop (𝓝 (c₁ * ΔL + (c₁ * r₂) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hll_diff_zero)
      rw [mul_zero, add_zero] at hrhs
      refine hrhs.congr fun m ↦ ?_
      have hd : L₁ m = L₂ m + ΔL := hL_diff m
      rw [hd]
      ring
    have hcΔ0 : c₁ * ΔL = 0 := tendsto_nhds_unique hsub_lim hsub_zero
    have hΔ0 : ΔL = 0 := (mul_eq_zero.mp hcΔ0).resolve_left hc1_pos.ne'
    have hexp := congrArg Real.exp hΔ0
    dsimp [ΔL] at hexp
    rw [Real.exp_log (div_pos hΛ'_pos jw2.hΛ_YM_pos), Real.exp_zero] at hexp
    calc Λ' = (Λ' / jw2.Λ_YM) * jw2.Λ_YM := (div_mul_cancel₀ Λ' jw2.hΛ_YM_pos.ne').symm
      _ = 1 * jw2.Λ_YM := by rw [hexp]
      _ = jw2.Λ_YM := one_mul _
  refine ⟨hratio, huniq, fun hdouble ↦ ?_⟩
  have heq := huniq (2 * jw2.Λ_YM) (mul_pos (by norm_num) jw2.hΛ_YM_pos) hdouble
  linarith [jw2.hΛ_YM_pos]

/-- **Derived `t^7` Short-Distance Divergence from `CP-8` Asymptotic-Freedom Identity OPE
    (`jw4_scalar_identity_af_implies_t7_div`, Section 83.1):**
    From `hIdentity_scalar_af_limit` (`r^8 (log(1/r))^2 C_id(r • u) → jw2.c_AF > 0`), it follows
    unconditionally that `t^7 * ‖wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖ → +∞` as `t → 0⁺`. -/
theorem jw4_scalar_identity_af_implies_t7_div
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (jw4 : ShortDistanceWilsonOPEClause4D G L base jw1 jw2) :
    Tendsto
      (fun t : ℝ ↦ t ^ 7 * ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have he0_norm : euclidNorm4 (basisVec4 0) = 1 := by
    unfold euclidNorm4
    rw [euclidNormSq4_eq]
    simp [basisVec4]
  have hlim_norm := (jw4.hIdentity_scalar_af_limit (basisVec4 0) he0_norm).norm
  have hc_norm : ‖(jw2.c_AF : ℂ)‖ = jw2.c_AF := by
    rw [Complex.norm_real, Real.norm_of_nonneg jw2.hc_AF_pos.le]
  rw [hc_norm] at hlim_norm
  have hev_gt := hlim_norm.eventually (Ioi_mem_nhds (half_lt_self jw2.hc_AF_pos))
  have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hev_lt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hev_bd : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (jw2.c_AF / 32) * (Real.sqrt t)⁻¹ ≤
        t ^ 7 * ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖ := by
    filter_upwards [hev_gt, hev_pos, hev_lt1] with t hgt ht0 ht1
    let s : ℝ := Real.sqrt (Real.sqrt (1 / t))
    have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht0
    have hsq1_pos : 0 < Real.sqrt (1 / t) := Real.sqrt_pos.mpr hinv_pos
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq1_pos
    have hs2 : s ^ 2 = Real.sqrt (1 / t) := Real.sq_sqrt hsq1_pos.le
    have hs4 : s ^ 4 = 1 / t := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (1 / t)) ^ 2 := by rw [hs2]
        _ = 1 / t := Real.sq_sqrt hinv_pos.le
    have hlog_eq : Real.log (1 / t) = 4 * Real.log s := by
      rw [← hs4, Real.log_pow]
      ring
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht0 ht1)
    have hlogs_le : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hlog_le : Real.log (1 / t) ≤ 4 * s := by linarith
    have hlog_sq_le : (Real.log (1 / t)) ^ 2 ≤ 16 * Real.sqrt (1 / t) := by
      have hsq : (Real.log (1 / t)) ^ 2 ≤ (4 * s) ^ 2 := by nlinarith [hlog_pos, hlog_le]
      calc (Real.log (1 / t)) ^ 2 ≤ (4 * s) ^ 2 := hsq
        _ = 16 * s ^ 2 := by ring
        _ = 16 * Real.sqrt (1 / t) := by rw [hs2]
    have htsqrt : t * Real.sqrt (1 / t) = Real.sqrt t := by
      have hnn1 : 0 ≤ t * Real.sqrt (1 / t) := mul_nonneg ht0.le (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      rw [← sq_eq_sq₀ hnn1 hnn2, mul_pow, Real.sq_sqrt hinv_pos.le, Real.sq_sqrt ht0.le]
      field_simp [ht0.ne']
    have ht_log_le : t * (Real.log (1 / t)) ^ 2 ≤ 16 * Real.sqrt t := by
      calc t * (Real.log (1 / t)) ^ 2
          ≤ t * (16 * Real.sqrt (1 / t)) := mul_le_mul_of_nonneg_left hlog_sq_le ht0.le
        _ = 16 * (t * Real.sqrt (1 / t)) := by ring
        _ = 16 * Real.sqrt t := by rw [htsqrt]
    change jw2.c_AF / 2 <
        ‖((t ^ 8 * (Real.log (1 / t)) ^ 2 : ℝ) : ℂ) *
          jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖ at hgt
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le 8) (sq_nonneg _))] at hgt
    set X : ℝ := t ^ 7 * ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖
    have hX_nn : 0 ≤ X := mul_nonneg (pow_nonneg ht0.le 7) (norm_nonneg _)
    have hrew : (t ^ 8 * (Real.log (1 / t)) ^ 2) *
        ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖ =
        (t * (Real.log (1 / t)) ^ 2) * X := by
      dsimp [X]
      ring
    rw [hrew] at hgt
    have hle16 : (t * (Real.log (1 / t)) ^ 2) * X ≤ (16 * Real.sqrt t) * X :=
      mul_le_mul_of_nonneg_right ht_log_le hX_nn
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hmul_lt : jw2.c_AF / 2 < (16 * Real.sqrt t) * X := lt_of_lt_of_le hgt hle16
    have hdiv_le : (jw2.c_AF / 32) / Real.sqrt t ≤ X := by
      rw [div_le_iff₀ hsq_pos]
      linarith
    simpa only [div_eq_mul_inv] using hdiv_le
  have hsqrt_tendsto : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_pos.mono fun t ht ↦ Real.sqrt_pos.mpr ht⟩
    have hc0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [Real.sqrt_zero] at hc0
  have hinv_sqrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto
  have hmul_top :
      Tendsto (fun t : ℝ ↦ (jw2.c_AF / 32) * (Real.sqrt t)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Tendsto.const_mul_atTop (div_pos jw2.hc_AF_pos (by norm_num)) hinv_sqrt
  exact tendsto_atTop_mono' _ hev_bd hmul_top

/-! ## Section 3. Eleven Anti-Stand-In & Anti-Vacuity Refutation Theorems -/

/-- **REFUTATION 1 (`zeroPseudoscalar_refused_by_jw1`):**
    No `MultiChannelCurvatureFieldSystem4D` can fill `0^{-+}` with the zero state map. -/
theorem zeroPseudoscalar_refused_by_jw1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) :
    ¬ ∃ jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      jw1.channelState (jw1.embedTag .pseudoscalar0mp) = 0 := by
  rintro ⟨jw1, hzero⟩
  obtain ⟨_, _, f, _, _, hne⟩ := jw1.hExcited_pseudoscalar0mp
  rw [hzero] at hne
  exact hne rfl

/-- **REFUTATION 2 (`oneScalarCopy_refused_by_jw1_parity`):**
    No `MultiChannelCurvatureFieldSystem4D` can duplicate the `0^{++}` scalar state map as `0^{-+}`. -/
theorem oneScalarCopy_refused_by_jw1_parity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) :
    ¬ ∃ jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      jw1.channelState (jw1.embedTag .pseudoscalar0mp) =
        jw1.channelState (jw1.embedTag .scalar0pp) := by
  rintro ⟨jw1, hcopy⟩
  obtain ⟨_, _, f, _, _, hne⟩ := jw1.hExcited_scalar0pp
  have horth := jw1.hParity_orthog f f
  rw [hcopy] at horth
  exact hne (inner_self_eq_zero.mp horth)

/-- **REFUTATION 3 (`zeroWightmanMixed_refused_by_jw1`):**
    Because `hState_chan_inner` grounds `⟪channelState α f, channelState β g⟫` directly in
    `wightman_mixed 2 ![α, β]`, no `MultiChannelCurvatureFieldSystem4D` can fill the `0^{-+}`
    2-point Wightman distribution with `0`. -/
theorem zeroWightmanMixed_refused_by_jw1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) :
    ¬ ∃ jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      jw1.wightman_mixed 2 ![jw1.embedTag .pseudoscalar0mp, jw1.embedTag .pseudoscalar0mp] = 0 := by
  rintro ⟨jw1, hzero⟩
  obtain ⟨R, hR, f, hf_bdd, _, hne⟩ := jw1.hExcited_pseudoscalar0mp
  have hinn := jw1.hState_chan_inner
    (jw1.embedTag .pseudoscalar0mp) (jw1.embedTag .pseudoscalar0mp) R hR f f hf_bdd hf_bdd
  rw [hzero] at hinn
  exact hne (inner_self_eq_zero.mp hinn)

/-- **REFUTATION 4 (`deadPolyTower_refused_by_jw1`, Sections 66.4 & 81):**
    For EVERY proper displaced-plaquette word `IsProperPlaqWord4D w`, neither `channelState (embedPoly w)`
    nor its 2-point Wightman distribution `wightman_mixed 2 ![embedPoly w, embedPoly w]` can vanish. -/
theorem deadPolyTower_refused_by_jw1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L)
    (w : DisplacedPlaqMonomial4D) (hw : IsProperPlaqWord4D w) :
    (¬ ∃ jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      jw1.channelState (jw1.embedPoly w) = 0) ∧
    (¬ ∃ jw1 : MultiChannelCurvatureFieldSystem4D G L core,
      jw1.wightman_mixed 2 ![jw1.embedPoly w, jw1.embedPoly w] = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨jw1, hzero⟩
    obtain ⟨_, _, f, _, _, hne⟩ := jw1.hPoly_excited w hw
    rw [hzero] at hne
    exact hne rfl
  · rintro ⟨jw1, hzero⟩
    obtain ⟨R, hR, f, hf_bdd, _, hne⟩ := jw1.hPoly_excited w hw
    have hinn := jw1.hState_chan_inner
      (jw1.embedPoly w) (jw1.embedPoly w) R hR f f hf_bdd hf_bdd
    rw [hzero] at hinn
    exact hne (inner_self_eq_zero.mp hinn)

private lemma no_linIndep_succ_in_fin_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (B : Fin m → V) {v : Fin (m + 1) → V}
    (hv_ind : LinearIndependent ℂ v)
    (hv_mem : ∀ i : Fin (m + 1), v i ∈ Submodule.span ℂ (Set.range B)) : False := by
  let W : Submodule ℂ V :=
    { carrier := {x | ∃ c : Fin m → ℂ, ∑ j : Fin m, c j • B j = x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
        ⟨c₁ + c₂, by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, h₁, h₂]⟩
      smul_mem' := by
        intro a x hx
        rcases hx with ⟨c, h⟩
        exact ⟨fun j ↦ a * c j, by simp [mul_smul, ← Finset.smul_sum, h]⟩ }
  have hle : Submodule.span ℂ (Set.range B) ≤ W := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    rcases hx with ⟨j₀, rfl⟩
    refine ⟨fun j ↦ if j = j₀ then 1 else 0, ?_⟩
    simp
  have hex : ∀ i : Fin (m + 1), ∃ c : Fin m → ℂ, ∑ j : Fin m, c j • B j = v i :=
    fun i ↦ hle (hv_mem i)
  choose c hc using hex
  have hc_ind : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hlin : ∑ i : Fin (m + 1), a i • v i = 0 := by
      simp_rw [← hc, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin m, (∑ i : Fin (m + 1), a i • (c i j • B j)) =
          (∑ i : Fin (m + 1), a i * c i j) • B j := fun j ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul]
      simp_rw [hinner]
      have ha_pt : ∀ j : Fin m, (∑ i : Fin (m + 1), a i * c i j) = 0 := fun j ↦ by
        have hj := congrFun ha j
        simpa [Finset.sum_apply, Pi.smul_apply] using hj
      simp [ha_pt]
    exact Fintype.linearIndependent_iff.mp hv_ind a hlin
  have hcard := hc_ind.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- **REFUTATION 5 (`finiteRankChannelTower_refused_by_jw1`, `CP-6`, §69.3, §81, & §83.1):**
    For EVERY finite dimension bound `m : ℕ` (including `m = 1` of Section 81's `[(-1, w), (1, v₀)]`
    collapse and `m = 6` of Section 69.3's single-plaquette subspace):
    1. No `m`-element family `B` in `𝓢(ℝ⁴, ℂ) →L[ℂ] H_full` can span all proper `embedPoly` channels;
    2. No `m`-element family `B` in `𝓢(ℝ⁴, ℂ) →L[ℂ] H_full` can span all nontrivial `embedLoopPoly` channels;
    3. No `m`-element family `B` in `H_full` can span all vacuum-orthogonal `embedPoly` state vectors. -/
theorem finiteRankChannelTower_refused_by_jw1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) (m : ℕ) :
    (¬ ∃ (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
        (B : Fin m → (SchwartzMap Spacetime4 ℂ →L[ℂ] jw1.H_full)),
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        jw1.channelState (jw1.embedPoly w) ∈ Submodule.span ℂ (Set.range B)) ∧
    (¬ ∃ (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
        (B : Fin m → (SchwartzMap Spacetime4 ℂ →L[ℂ] jw1.H_full)),
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        jw1.channelState (jw1.embedLoopPoly p) ∈ Submodule.span ℂ (Set.range B)) ∧
    (¬ ∃ (jw1 : MultiChannelCurvatureFieldSystem4D G L core)
        (B : Fin m → jw1.H_full),
      ∀ (w : DisplacedPlaqMonomial4D) (f : SchwartzMap Spacetime4 ℂ),
        IsProperPlaqWord4D w →
        ⟪jw1.Ω_full, jw1.channelState (jw1.embedPoly w) f⟫_ℂ = 0 →
        jw1.channelState (jw1.embedPoly w) f ∈ Submodule.span ℂ (Set.range B)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨jw1, B, hspan⟩
    obtain ⟨w, _, _, hw, _, _, _, hind_w, _, _⟩ := jw1.hDim_filtration_unbounded (m + 1)
    exact no_linIndep_succ_in_fin_span B hind_w (fun i ↦ hspan (w i) (hw i))
  · rintro ⟨jw1, B, hspan⟩
    obtain ⟨_, p, _, _, hp, _, _, _, hind_p, _⟩ := jw1.hDim_filtration_unbounded (m + 1)
    exact no_linIndep_succ_in_fin_span B hind_p (fun i ↦ hspan (p i) (hp i))
  · rintro ⟨jw1, B, hspan⟩
    obtain ⟨w, _, f, hw, _, _, horth, _, _, hind_st⟩ := jw1.hDim_filtration_unbounded (m + 1)
    exact no_linIndep_succ_in_fin_span B hind_st (fun i ↦ hspan (w i) (f i) (hw i) (horth i))

/-- **REFUTATION 6 (`freePowerLaw_r_neg8_refused_by_jw2`):**
    No pure conformal/free-Gaussian `c_free / r^8` connected 2-point function (`r^8 * twoPointRadial r = c_free`
    for all `r > 0`, whether `c_free = 0` or `c_free ≠ 0`) can satisfy `ShortDistanceAsymptoticFreedomClause4D`. -/
theorem freePowerLaw_r_neg8_refused_by_jw2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) :
    ¬ ∃ (jw2 : ShortDistanceAsymptoticFreedomClause4D G L core) (c_free : ℝ),
      ∀ r : ℝ, 0 < r → r ^ 8 * jw2.twoPointRadial r = c_free := by
  rintro ⟨jw2, c_free, hpow⟩
  let seq : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 1))
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ Real.exp_pos _
  have hseq_tendsto : Tendsto seq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_pos⟩
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hcomp := jw2.hShortDistance_af_limit.comp hseq_tendsto
  have heval : (fun n : ℕ ↦
      (seq n) ^ 8 * (Real.log (1 / seq n)) ^ 2 * jw2.twoPointRadial (seq n)) =
      fun n : ℕ ↦ c_free * ((n : ℝ) + 1) ^ 2 := by
    ext n
    have hp := hpow (seq n) (hseq_pos n)
    have hlog : Real.log (1 / seq n) = (n : ℝ) + 1 := by
      dsimp [seq]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    calc (seq n) ^ 8 * (Real.log (1 / seq n)) ^ 2 * jw2.twoPointRadial (seq n)
        = ((seq n) ^ 8 * jw2.twoPointRadial (seq n)) * (Real.log (1 / seq n)) ^ 2 := by ring
      _ = c_free * ((n : ℝ) + 1) ^ 2 := by rw [hp, hlog]
  rw [Function.comp_def, heval] at hcomp
  by_cases hc0 : c_free = 0
  · simp only [hc0, zero_mul] at hcomp
    have heq : (0 : ℝ) = jw2.c_AF := tendsto_nhds_unique tendsto_const_nhds hcomp
    linarith [jw2.hc_AF_pos]
  · have habs_pos : 0 < |c_free| := abs_pos.mpr hc0
    have hnorm := hcomp.norm
    rw [Real.norm_eq_abs] at hnorm
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hnorm.eventually_lt_const (lt_add_one |jw2.c_AF|))
    let M : ℕ := max N (Nat.ceil ((|jw2.c_AF| + 1) / |c_free|) + 1)
    have hM_ge : N ≤ M := le_max_left _ _
    have hlt := hN M hM_ge
    rw [Real.norm_eq_abs, abs_mul, abs_sq] at hlt
    have hM_big : (|jw2.c_AF| + 1) / |c_free| < (M : ℝ) + 1 := by
      have hceil := Nat.le_ceil ((|jw2.c_AF| + 1) / |c_free|)
      have h2 : Nat.ceil ((|jw2.c_AF| + 1) / |c_free|) + 1 ≤ M := le_max_right _ _
      have h2R : (Nat.ceil ((|jw2.c_AF| + 1) / |c_free|) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
      linarith
    have h1_ge : 1 ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hsq_ge : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
    have hprod_gt : |jw2.c_AF| + 1 < |c_free| * ((M : ℝ) + 1) ^ 2 := by
      have hm1 := (div_lt_iff₀ habs_pos).mp (lt_of_lt_of_le hM_big hsq_ge)
      linarith
    linarith

/-- **REFUTATION 7 (`nonConservedStress_and_quantumTraceAnomaly_jw3`):**
    1. No stress tensor with non-zero directional divergence can inhabit `ConservedContinuumStressTensorClause4D`;
    2. At every lattice rung `m`, bare `plaqStressTensorFieldCov` is strictly traceless while the
       renormalized diagonal sum equals `Z_trace_mix m * core.φ_lat m x U - c_trace_sub m`, AND the
       continuum quantum trace anomaly `∑_μ η^{μμ} T_{μμ}(f)|Ω_full⟩` is non-identically-zero. -/
theorem nonConservedStress_and_quantumTraceAnomaly_jw3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) :
    (ConservedContinuumStressTensorClause4D G L core jw1 →
       ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ) (v : jw1.H_full),
         HasDerivAt
           (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
             jw1.channelState (jw1.embedTag (.stress2pp μ ν))
               (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
           v 0 → v = 0) ∧
    (ConservedContinuumStressTensorClause4D G L core jw1 →
       (∀ (m : ℕ) (x : Site4D (cube4 (core.N_lat m)))
          (U : Link4D (cube4 (core.N_lat m)) → G),
          (∑ μ : Fin 4, jw1.φ_chan (jw1.embedTag (.stress2pp μ μ)) m x U) =
            jw1.Z_trace_mix m * core.φ_lat m x U - jw1.c_trace_sub m) ∧
       (∃ f : SchwartzMap Spacetime4 ℂ,
          (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
            jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) ≠ 0)) := by
  refine ⟨fun jw3 ν f v hv ↦ hv.unique (jw3.hStress_conserved_state ν f), fun jw3 ↦ ⟨?_, ?_⟩⟩
  · intro m x U
    simp_rw [jw1.hPin_stress2pp, ite_true]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_diag_plaqStressTensorFieldCov_eq_zero L.carrier.wilsonPlaq x U, mul_zero, zero_add,
      Finset.sum_const, Finset.card_fin]
    ring
  · obtain ⟨_, _, f, _, _, hf_ne⟩ := jw1.hExcited_scalar0pp
    refine ⟨f, ?_⟩
    rw [jw3.hQuantum_trace_anomaly f]
    have hc_ne : (jw3.c_trace_anom : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr jw3.hc_trace_anom_ne_zero
    exact smul_ne_zero hc_ne hf_ne

/-- **REFUTATION 8 (`poincare_diag_deriv_re_eq_zero_and_real_without_I_refused`, Section 63/64 K49):**
    From `core.hU_one`, `core.hU_mul`, and `core.hU_unitary` alone, every diagonal translation
    derivative `HasDerivAt (fun t ↦ ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) d 0` has `d.re = 0`:
    hence no non-zero real generator expectation `E ≠ 0` can equal `d` without `Complex.I`, whereas
    `Complex.I * (E : ℂ)` has `.re = 0` and `.im = E`. -/
theorem poincare_diag_deriv_re_eq_zero_and_real_without_I_refused
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (core : GroundedYangMills4DCore G L) (ψ : core.H) (e : Spacetime4) :
    (∀ d : ℂ, HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) d 0 → d.re = 0) ∧
    (¬ ∃ E : ℝ, E ≠ 0 ∧
      HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) (E : ℂ) 0) ∧
    (∀ E : ℝ, (Complex.I * (E : ℂ)).re = 0 ∧ (Complex.I * (E : ℂ)).im = E) := by
  have htr_mul : ∀ a b : Spacetime4,
      (⟨a, 1⟩ : PoincareProper4D) * ⟨b, 1⟩ = ⟨a + b, 1⟩ := fun a b ↦ by
    refine PoincareProper4D.ext ?_ (one_mul _)
    change a + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) b = a + b
    rw [Matrix.one_mulVec]
  have hU_comp : ∀ (a b : Spacetime4) (v : core.H),
      core.U_poincare ⟨a, 1⟩ (core.U_poincare ⟨b, 1⟩ v) = core.U_poincare ⟨a + b, 1⟩ v := by
    intro a b v
    have hm := core.hU_mul ⟨a, 1⟩ ⟨b, 1⟩
    rw [htr_mul] at hm
    exact (DFunLike.congr_fun hm v).symm
  have hU_zero : ∀ v : core.H, core.U_poincare ⟨0, 1⟩ v = v :=
    fun v ↦ DFunLike.congr_fun core.hU_one v
  have hinner_neg : ∀ t : ℝ,
      ⟪ψ, core.U_poincare ⟨(-t) • e, 1⟩ ψ⟫_ℂ =
        star ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ := by
    intro t
    have h1 := core.hU_unitary ⟨t • e, 1⟩ ψ (core.U_poincare ⟨(-t) • e, 1⟩ ψ)
    have h0 : t • e + (-t) • e = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    rw [hU_comp, h0, hU_zero] at h1
    rw [← h1, ← starRingEnd_apply, inner_conj_symm]
  have hre_zero : ∀ d : ℂ,
      HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) d 0 → d.re = 0 := by
    intro d hd
    have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (0 : ℝ) := hasDerivAt_id' (0 : ℝ)
    have hn : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) (0 : ℝ) := hid.neg
    have hd' : HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ) d (-(0 : ℝ)) := by
      rw [neg_zero]; exact hd
    have hneg : HasDerivAt (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨(-t) • e, 1⟩ ψ⟫_ℂ)
        ((-1 : ℝ) • d) 0 := hd'.scomp (0 : ℝ) hn
    have hfun : (fun t : ℝ ↦ ⟪ψ, core.U_poincare ⟨(-t) • e, 1⟩ ψ⟫_ℂ) =
        fun t : ℝ ↦ star ⟪ψ, core.U_poincare ⟨t • e, 1⟩ ψ⟫_ℂ := funext hinner_neg
    rw [hfun] at hneg
    have huniq : (-1 : ℝ) • d = star d := hneg.unique hd.star
    have hre := congrArg Complex.re huniq
    have hs : (star d).re = d.re := Complex.conj_re d
    rw [hs, Complex.real_smul, Complex.re_ofReal_mul] at hre
    linarith
  refine ⟨hre_zero, ?_, fun E ↦ by simp⟩
  rintro ⟨E, hE_ne, hdE⟩
  have h0 := hre_zero (E : ℂ) hdE
  rw [Complex.ofReal_re] at h0
  exact hE_ne h0

/-- **REFUTATION 9 (`gaussianWick_and_zeroIdentityOPE_refused`):**
    1. Any `ClayCompleteYangMills4D G L` has `ursellCumulant4 ≠ 0`, refusing Gaussian Wick families;
    2. In `ShortDistanceWilsonOPEClause4D`, `wilsonIdentityC .scalar0pp .scalar0pp` cannot be `0`. -/
theorem gaussianWick_and_zeroIdentityOPE_refused
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (¬ ∃ Q : ClayCompleteYangMills4D G L,
      ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 Q.schwinger T = 0) ∧
    (∀ (base : GroundedYangMills4D G L)
       (jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore)
       (jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore),
       ¬ ∃ jw4 : ShortDistanceWilsonOPEClause4D G L base jw1 jw2,
         jw4.wilsonIdentityC .scalar0pp .scalar0pp = 0) := by
  refine ⟨?_, fun base jw1 jw2 ↦ ?_⟩
  · rintro ⟨Q, hwick⟩
    obtain ⟨T, hne⟩ := Q.hUrsell4_ne_zero
    exact hne (hwick T)
  · rintro ⟨jw4, hzero⟩
    let z₀ : Spacetime4 := (jw4.r_OPE / 2) • basisVec4 0
    have hz_sq : euclidNormSq4 z₀ = (jw4.r_OPE / 2) ^ 2 := by
      rw [euclidNormSq4_eq]
      have h0 : z₀ 0 = jw4.r_OPE / 2 := by simp [z₀, basisVec4]
      have h1 : z₀ 1 = 0 := by simp [z₀, basisVec4]
      have h2 : z₀ 2 = 0 := by simp [z₀, basisVec4]
      have h3 : z₀ 3 = 0 := by simp [z₀, basisVec4]
      rw [h0, h1, h2, h3]
      ring
    have hr2_pos : 0 < jw4.r_OPE / 2 := half_pos jw4.hr_OPE_pos
    have hz_norm : euclidNorm4 z₀ = jw4.r_OPE / 2 := by
      unfold euclidNorm4
      rw [hz_sq, Real.sqrt_sq hr2_pos.le]
    have hne := jw4.hIdentity_scalar_ne_zero z₀
      (by rw [hz_norm]; exact hr2_pos)
      (by rw [hz_norm]; linarith [jw4.hr_OPE_pos])
    rw [hzero] at hne
    exact hne rfl

private lemma cubeBump4D_integral_re_pos (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    0 < (∫ v : Spacetime4, cubeBump4D r hr c v).re := by
  have hint_re : (∫ v : Spacetime4, cubeBump4D r hr c v).re =
      ∫ v : Spacetime4, (cubeBump4D r hr c v).re :=
    (Complex.reCLM.integral_comp_comm ((cubeBump4D r hr c).integrable (μ := volume))).symm
  rw [hint_re]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
  · exact Complex.continuous_re.comp (cubeBump4D r hr c).continuous
  · exact Complex.reCLM.integrable_comp ((cubeBump4D r hr c).integrable (μ := volume))
  · exact fun v ↦ cubeBump4D_re_nonneg r hr c v
  · exact (cubeBump4D_re_center_pos r hr c).ne'

private lemma cubeBump4D_integral_norm_eq (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    (∫ v : Spacetime4, ‖cubeBump4D r hr c v‖) = ‖∫ v : Spacetime4, cubeBump4D r hr c v‖ ∧
    0 < ‖∫ v : Spacetime4, cubeBump4D r hr c v‖ := by
  have hpt : ∀ v : Spacetime4, ‖cubeBump4D r hr c v‖ = (cubeBump4D r hr c v).re := by
    intro v
    let y : ℝ := (cubeBump4D r hr c v).re
    have hcv : cubeBump4D r hr c v = (y : ℂ) :=
      Complex.ext (Complex.ofReal_re y).symm
        ((cubeBump4D_im_eq_zero r hr c v).trans (Complex.ofReal_im y).symm)
    calc ‖cubeBump4D r hr c v‖ = ‖(y : ℂ)‖ := by rw [hcv]
      _ = y := by rw [Complex.norm_real, Real.norm_of_nonneg (cubeBump4D_re_nonneg r hr c v)]
  have hint_re : (∫ v : Spacetime4, cubeBump4D r hr c v).re =
      ∫ v : Spacetime4, (cubeBump4D r hr c v).re :=
    (Complex.reCLM.integral_comp_comm ((cubeBump4D r hr c).integrable (μ := volume))).symm
  have hint_im : (∫ v : Spacetime4, cubeBump4D r hr c v).im = 0 := by
    have him := (Complex.imCLM.integral_comp_comm
      ((cubeBump4D r hr c).integrable (μ := volume))).symm
    simp only [Complex.imCLM_apply, cubeBump4D_im_eq_zero, integral_zero] at him
    exact him
  have hre_pos := cubeBump4D_integral_re_pos r hr c
  let I_re : ℝ := (∫ v : Spacetime4, cubeBump4D r hr c v).re
  have hint_eq_re : (∫ v : Spacetime4, cubeBump4D r hr c v) = (I_re : ℂ) :=
    Complex.ext (Complex.ofReal_re I_re).symm (hint_im.trans (Complex.ofReal_im I_re).symm)
  have hnorm_int : ‖∫ v : Spacetime4, cubeBump4D r hr c v‖ = I_re := by
    calc ‖∫ v : Spacetime4, cubeBump4D r hr c v‖ = ‖(I_re : ℂ)‖ := by rw [hint_eq_re]
      _ = I_re := by rw [Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
  refine ⟨?_, by rw [hnorm_int]; exact hre_pos⟩
  calc (∫ v : Spacetime4, ‖cubeBump4D r hr c v‖)
      = ∫ v : Spacetime4, (cubeBump4D r hr c v).re := by simp_rw [hpt]
    _ = I_re := hint_re.symm
    _ = ‖∫ v : Spacetime4, cubeBump4D r hr c v‖ := hnorm_int.symm

private lemma sq_le_of_abs_lt_real {d r : ℝ} (h : -r < d ∧ d < r) : d ^ 2 ≤ r ^ 2 := by
  nlinarith [h.1, h.2]

private lemma sq_le_of_near_half_real {x c r t : ℝ}
    (h : -r < x - c ∧ x - c < r) (hc : |c| ≤ t / 2) (hr : r < t / 4) (_ht : 0 < t) :
    x ^ 2 ≤ t ^ 2 := by
  have hc' := abs_le.mp hc
  have hx1 : -t < x := by linarith [h.1, hc'.1]
  have hx2 : x < t := by linarith [h.2, hc'.2]
  nlinarith

private lemma ope_twoPoint_bump_packages (t r_b ρ : ℝ)
    (ht : 0 < t) (hr_b : 0 < r_b) (hρ : ρ = 2 * r_b) (hrb_lt : r_b < t / 4) :
    let z : Spacetime4 := t • basisVec4 0
    ∃ (f_L f_R : SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule 2)
      (F_spec : OffDiagSchwartzSubmodule 0)
      (F_center : OffDiagSchwartzSubmodule 1),
      euclidNorm4 z = t ∧
      (∫ u : Spacetime4, ‖f_L u‖) = ‖∫ u : Spacetime4, f_L u‖ ∧
      0 < ‖∫ u : Spacetime4, f_L u‖ ∧
      (∫ v : Spacetime4, ‖f_R v‖) = ‖∫ v : Spacetime4, f_R v‖ ∧
      0 < ‖∫ v : Spacetime4, f_R v‖ ∧
      (∀ u : Spacetime4, f_L u ≠ 0 →
        euclidNormSq4 (u - ((0 : Spacetime4) + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) ∧
      (∀ v : Spacetime4, f_R v ≠ 0 →
        euclidNormSq4 (v - ((0 : Spacetime4) - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) ∧
      (∀ x : SpacetimeN 2,
        F_ab.1 x = f_L (x 0) * f_R (x 1) * ∏ j : Fin 0, (Fin.elim0 : Fin 0 → SchwartzMap Spacetime4 ℂ) j (x j.succ.succ)) ∧
      (∀ y : SpacetimeN 0, F_spec.1 y = ∏ j : Fin 0, (Fin.elim0 : Fin 0 → SchwartzMap Spacetime4 ℂ) j (y j)) ∧
      F_spec.1 0 = 1 ∧
      (∀ y : SpacetimeN 1,
        F_center.1 y = f_L (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin 0, (Fin.elim0 : Fin 0 → SchwartzMap Spacetime4 ℂ) j (y j.succ)) := by
  intro z
  have hz_sq : euclidNormSq4 z = t ^ 2 := by
    rw [euclidNormSq4_eq]
    have h0 : z 0 = t := by simp [z, basisVec4]
    have h1 : z 1 = 0 := by simp [z, basisVec4]
    have h2 : z 2 = 0 := by simp [z, basisVec4]
    have h3 : z 3 = 0 := by simp [z, basisVec4]
    rw [h0, h1, h2, h3]; ring
  have hz_norm : euclidNorm4 z = t := by
    unfold euclidNorm4
    rw [hz_sq, Real.sqrt_sq ht.le]
  let c_L : Spacetime4 := (1 / 2 : ℝ) • z
  let c_R : Spacetime4 := -((1 / 2 : ℝ) • z)
  let f_L : SchwartzMap Spacetime4 ℂ := cubeBump4D r_b hr_b c_L
  let f_R : SchwartzMap Spacetime4 ℂ := cubeBump4D r_b hr_b c_R
  have h4r : 4 * r_b ^ 2 = ρ ^ 2 := by rw [hρ]; ring
  have hfL_loc : ∀ u : Spacetime4, f_L u ≠ 0 →
      euclidNormSq4 (u - ((0 : Spacetime4) + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 := by
    intro u hu
    rw [zero_add, euclidNormSq4_eq]
    have s0 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 0))
    have s1 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 1))
    have s2 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 2))
    have s3 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 3))
    simp only [Pi.sub_apply]
    linarith
  have hfR_loc : ∀ v : Spacetime4, f_R v ≠ 0 →
      euclidNormSq4 (v - ((0 : Spacetime4) - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 := by
    intro v hv
    rw [zero_sub, euclidNormSq4_eq]
    have s0 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 0))
    have s1 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 1))
    have s2 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 2))
    have s3 := sq_le_of_abs_lt_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 3))
    simp only [Pi.sub_apply]
    linarith
  have hcL_abs : ∀ μ : Fin 4, |c_L μ| ≤ t / 2 := by
    intro μ
    fin_cases μ <;> simp [c_L, z, basisVec4, abs_of_pos ht] <;> linarith
  have hcR_abs : ∀ μ : Fin 4, |c_R μ| ≤ t / 2 := by
    intro μ
    fin_cases μ <;> simp [c_R, z, basisVec4, abs_of_pos ht] <;> linarith
  let R_tot : ℝ := 2 * t
  have hR_tot : 0 < R_tot := by linarith
  have h4t : 4 * t ^ 2 = R_tot ^ 2 := by dsimp [R_tot]; ring
  have hfL_bdd : ∀ u : Spacetime4, f_L u ≠ 0 → euclidNormSq4 u ≤ R_tot ^ 2 := by
    intro u hu
    rw [euclidNormSq4_eq]
    have b0 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 0)) (hcL_abs 0) hrb_lt ht
    have b1 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 1)) (hcL_abs 1) hrb_lt ht
    have b2 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 2)) (hcL_abs 2) hrb_lt ht
    have b3 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 3)) (hcL_abs 3) hrb_lt ht
    linarith
  have hfR_bdd : ∀ v : Spacetime4, f_R v ≠ 0 → euclidNormSq4 v ≤ R_tot ^ 2 := by
    intro v hv
    rw [euclidNormSq4_eq]
    have b0 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 0)) (hcR_abs 0) hrb_lt ht
    have b1 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 1)) (hcR_abs 1) hrb_lt ht
    have b2 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 2)) (hcR_abs 2) hrb_lt ht
    have b3 := sq_le_of_near_half_real (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 3)) (hcR_abs 3) hrb_lt ht
    linarith
  have hpair_bdd : ∀ k : Fin 2, ∀ w : Spacetime4, ![f_L, f_R] k w ≠ 0 → euclidNormSq4 w ≤ R_tot ^ 2 := by
    intro k; fin_cases k
    · exact hfL_bdd
    · exact hfR_bdd
  have hpair_sep : ∀ i j : Fin 2, i ≠ j → ∀ u v : Spacetime4,
      ![f_L, f_R] i u ≠ 0 → ![f_L, f_R] j v ≠ 0 → (t / 2) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    have hzL : c_L 0 = t / 2 := by simp [c_L, z, basisVec4]; ring
    have hzR : c_R 0 = -(t / 2) := by simp [c_R, z, basisVec4]; ring
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change f_L u ≠ 0 at hu; change f_R v ≠ 0 at hv
      have hu0 := (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 0)).1
      have hv0 := (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 0)).2
      rw [hzL] at hu0; rw [hzR] at hv0
      have hd : t / 2 ≤ u 0 - v 0 := by linarith
      have hsq0 : (t / 2) ^ 2 ≤ (u 0 - v 0) ^ 2 := by nlinarith [ht, hd]
      rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
      linarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · change f_R u ≠ 0 at hu; change f_L v ≠ 0 at hv
      have hu0 := (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hu 0)).2
      have hv0 := (abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_b hv 0)).1
      rw [hzR] at hu0; rw [hzL] at hv0
      have hd : t / 2 ≤ v 0 - u 0 := by linarith
      have hsq0 : (t / 2) ^ 2 ≤ (u 0 - v 0) ^ 2 := by nlinarith [ht, hd]
      rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
      linarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · exact (hij rfl).elim
  let F_ab : OffDiagSchwartzSubmodule 2 :=
    ⟨schwartzProdOfCpt 2 R_tot ![f_L, f_R] hR_tot hpair_bdd,
      ⟨t / 2, R_tot, schwartzProdOfCpt_isOffDiagWithSep 2 ![f_L, f_R]
        (half_pos ht) hR_tot hpair_bdd hpair_sep⟩⟩
  let F_spec : OffDiagSchwartzSubmodule 0 :=
    ⟨schwartzProdOfCpt 0 1 Fin.elim0 one_pos (fun k ↦ Fin.elim0 k),
      ⟨1, 1, schwartzProdOfCpt_isOffDiagWithSep 0 Fin.elim0 one_pos one_pos
        (fun k ↦ Fin.elim0 k) (fun i ↦ Fin.elim0 i)⟩⟩
  let f_cen : SchwartzMap Spacetime4 ℂ := SchwartzMap.compSubConstCLM ℂ (-((1 / 2 : ℝ) • z)) f_L
  have hρ_lt_R : ρ < R_tot := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hρ_le_R : ρ ^ 2 ≤ R_tot ^ 2 := by nlinarith
  have hfcen_bdd : ∀ _ : Fin 1, ∀ y : Spacetime4, f_cen y ≠ 0 → euclidNormSq4 y ≤ R_tot ^ 2 := by
    intro _ y hy
    have hsub : y - -((1 / 2 : ℝ) • z) = y + (1 / 2 : ℝ) • z := sub_neg_eq_add y _
    have hyL : f_L (y + (1 / 2 : ℝ) • z) ≠ 0 := by
      change f_L (y - -((1 / 2 : ℝ) • z)) ≠ 0 at hy
      rwa [hsub] at hy
    have hloc := hfL_loc (y + (1 / 2 : ℝ) • z) hyL
    have hsimp : y + (1 / 2 : ℝ) • z - (0 + (1 / 2 : ℝ) • z) = y := by abel
    rw [hsimp] at hloc
    exact le_trans hloc hρ_le_R
  let F_center : OffDiagSchwartzSubmodule 1 :=
    ⟨schwartzProdOfCpt 1 R_tot (fun _ ↦ f_cen) hR_tot hfcen_bdd,
      ⟨1, R_tot, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f_cen) one_pos hR_tot hfcen_bdd
        (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  obtain ⟨hIL_eq, hIL_pos⟩ := cubeBump4D_integral_norm_eq r_b hr_b c_L
  obtain ⟨hIR_eq, hIR_pos⟩ := cubeBump4D_integral_norm_eq r_b hr_b c_R
  exact ⟨f_L, f_R, F_ab, F_spec, F_center, hz_norm, hIL_eq, hIL_pos, hIR_eq, hIR_pos,
    hfL_loc, hfR_loc,
    fun x ↦ by simp [F_ab, schwartzProdOfCpt_apply, Fin.prod_univ_two],
    fun y ↦ by simp [F_spec, schwartzProdOfCpt_apply],
    by simp [F_spec, schwartzProdOfCpt_apply],
    fun y ↦ by simp [F_center, f_cen, schwartzProdOfCpt_apply, sub_neg_eq_add]⟩

/-- **REFUTATION 10 (`zeroOPECorrelator_refused_by_jw4`):**
    Because `ShortDistanceWilsonOPEClause4D` acts directly on `jw1.schwinger_mixed` with NO
    auxiliary bilinear stand-in, evaluating `hOPE_asymptotic_remainder` at `K = 0`, `n = 0` together
    with `jw4_scalar_identity_af_implies_t7_div` proves unconditionally that
    `jw1.schwinger_mixed 2 ![scalar0pp, scalar0pp]` CANNOT be `0`. -/
theorem zeroOPECorrelator_refused_by_jw4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (base : GroundedYangMills4D G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore)
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore) :
    ¬ ∃ _ : ShortDistanceWilsonOPEClause4D G L base jw1 jw2,
      jw1.schwinger_mixed 2 ![jw1.embedTag .scalar0pp, jw1.embedTag .scalar0pp] = 0 := by
  rintro ⟨jw4, hS2_zero⟩
  let δ_spec : ℝ := 2 * jw4.r_OPE + 2
  have hδ_pos : 0 < δ_spec := by linarith [jw4.hr_OPE_pos]
  let C₀ : ℝ := jw4.remConst .scalar0pp .scalar0pp 0 0 Fin.elim0 0 δ_spec Fin.elim0
  let B_cap : ℝ := max 0 C₀
  let E_pow : ℕ := Nat.ceil (max 0 (jw4.M_rem 0)) + 9
  have hbd_all : ∀ t : ℝ, 0 < t → t ≤ min 1 jw4.r_OPE →
      t ^ 7 * ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖ ≤ B_cap := by
    intro t ht ht_min
    have ht_le1 : t ≤ 1 := le_trans ht_min (min_le_left _ _)
    have ht_le_r : t ≤ jw4.r_OPE := le_trans ht_min (min_le_right _ _)
    let z : Spacetime4 := t • basisVec4 0
    have htpow_pos : 0 < t ^ E_pow := pow_pos ht E_pow
    have htpow_le_t : t ^ E_pow ≤ t := by
      have hE1 : 1 ≤ E_pow := by omega
      simpa using pow_le_pow_of_le_one ht.le ht_le1 hE1
    let r_b : ℝ := t ^ E_pow / 16
    have hr_b : 0 < r_b := div_pos htpow_pos (by norm_num)
    let ρ : ℝ := t ^ E_pow / 8
    have hρ_pos : 0 < ρ := div_pos htpow_pos (by norm_num)
    have hρ_eq : ρ = 2 * r_b := by dsimp [ρ, r_b]; ring
    have hrb_lt : r_b < t / 4 := by dsimp [r_b]; linarith
    obtain ⟨f_L, f_R, F_ab, F_spec, F_center, hz_norm,
      hIL_eq, hIL_pos, hIR_eq, hIR_pos, hfL_loc, hfR_loc,
      hFab_eq, hFspec_eq, hFspec0, hFcen_eq⟩ :=
      ope_twoPoint_bump_packages t r_b ρ ht hr_b hρ_eq hrb_lt
    have hope := jw4.hOPE_asymptotic_remainder .scalar0pp .scalar0pp 0 0 Fin.elim0
      0 z δ_spec ρ f_L f_R Fin.elim0 F_ab F_spec F_center
      hδ_pos
      (by rw [hz_norm]; exact ht)
      (by rw [hz_norm]; exact le_min ht_le_r (by dsimp [δ_spec]; linarith))
      hρ_pos
      (by rw [hz_norm]; dsimp [ρ]; linarith [htpow_le_t, htpow_pos])
      (by rw [hz_norm]; dsimp [ρ, E_pow]; linarith [htpow_pos])
      hfL_loc hfR_loc
      (fun j ↦ Fin.elim0 j)
      (fun i ↦ Fin.elim0 i)
      hFab_eq hFspec_eq hFcen_eq
    have hcons2 : (Fin.cons (jw1.embedTag .scalar0pp)
        (Fin.cons (jw1.embedTag .scalar0pp) Fin.elim0)) =
        ![jw1.embedTag .scalar0pp, jw1.embedTag .scalar0pp] := by
      ext i; fin_cases i <;> rfl
    have hFspec_one : jw1.schwinger_mixed 0 Fin.elim0 F_spec = 1 := by
      rw [jw1.hSchwinger_mixed_zero, hFspec0]
    rw [hcons2, hS2_zero, LinearMap.zero_apply, hFspec_one, mul_one,
      Fin.sum_univ_zero, add_zero, zero_sub, norm_neg, norm_mul, norm_mul, hz_norm] at hope
    change ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp z‖ *
        ‖∫ u : Spacetime4, f_L u‖ * ‖∫ v : Spacetime4, f_R v‖ ≤
      C₀ * ((∫ u : Spacetime4, ‖f_L u‖) * (∫ v : Spacetime4, ‖f_R v‖)) *
        t ^ (jw4.M_rem 0) at hope
    rw [hIL_eq, hIR_eq] at hope
    have hprod_pos : 0 < ‖∫ u : Spacetime4, f_L u‖ * ‖∫ v : Spacetime4, f_R v‖ :=
      mul_pos hIL_pos hIR_pos
    have hcid_le : ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp z‖ ≤ C₀ * t ^ (jw4.M_rem 0) := by
      have h1 : (‖∫ u : Spacetime4, f_L u‖ * ‖∫ v : Spacetime4, f_R v‖) *
          ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp z‖ ≤
          (‖∫ u : Spacetime4, f_L u‖ * ‖∫ v : Spacetime4, f_R v‖) * (C₀ * t ^ (jw4.M_rem 0)) := by
        linarith
      exact le_of_mul_le_mul_left h1 hprod_pos
    have hC_le_B : C₀ ≤ B_cap := le_max_right 0 C₀
    have hB_nn : 0 ≤ B_cap := le_max_left 0 C₀
    have hrpow_nn : 0 ≤ t ^ (jw4.M_rem 0) := Real.rpow_nonneg ht.le _
    have hcid_le_B : ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp z‖ ≤ B_cap * t ^ (jw4.M_rem 0) :=
      le_trans hcid_le (mul_le_mul_of_nonneg_right hC_le_B hrpow_nn)
    have ht7_pos : 0 ≤ t ^ (7 : ℕ) := pow_nonneg ht.le 7
    have hmul7 := mul_le_mul_of_nonneg_left hcid_le_B ht7_pos
    have hrpow_comb : (t ^ (7 : ℕ)) * t ^ (jw4.M_rem 0) = t ^ ((7 : ℝ) + jw4.M_rem 0) := by
      have h7 : (t ^ (7 : ℕ)) = t ^ (7 : ℝ) := by simp
      rw [h7, ← Real.rpow_add ht 7 (jw4.M_rem 0)]
    have hexp_nn : 0 ≤ (7 : ℝ) + jw4.M_rem 0 := by linarith [jw4.hM_rem_zero_ge]
    have hrpow_le1 : t ^ ((7 : ℝ) + jw4.M_rem 0) ≤ 1 :=
      Real.rpow_le_one ht.le ht_le1 hexp_nn
    calc t ^ 7 * ‖jw4.wilsonIdentityC .scalar0pp .scalar0pp z‖
        ≤ t ^ 7 * (B_cap * t ^ (jw4.M_rem 0)) := hmul7
      _ = B_cap * ((t ^ (7 : ℕ)) * t ^ (jw4.M_rem 0)) := by ring
      _ = B_cap * t ^ ((7 : ℝ) + jw4.M_rem 0) := by rw [hrpow_comb]
      _ ≤ B_cap * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hB_nn
      _ = B_cap := mul_one B_cap
  let r_min : ℝ := min 1 jw4.r_OPE
  have hr_min_pos : 0 < r_min := lt_min one_pos jw4.hr_OPE_pos
  let seq : ℕ → ℝ := fun m ↦ r_min / ((m : ℝ) + 2)
  have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m ↦
    div_pos hr_min_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hseq_le : ∀ m : ℕ, seq m ≤ r_min := by
    intro m
    dsimp [seq]
    exact div_le_self hr_min_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hseq_tendsto : Tendsto seq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_pos⟩
    have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq, div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
  have hdiv := (jw4_scalar_identity_af_implies_t7_div jw4).comp hseq_tendsto
  obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv (B_cap + 1))
  have hgt := hm m le_rfl
  have hle := hbd_all (seq m) (hseq_pos m) (hseq_le m)
  dsimp [Function.comp] at hgt
  linarith

/-- **REFUTATION 11 (`discontinuousDegenerateTube_refused_by_cp10`, `CP-10` & Section 76.2):**
    Section 76.2's discontinuous degenerate family (`U_tube 0 y = 0` for all `y ∈ ForwardCone4D`)
    is strictly refused by `ForwardTubeHolomorphyClause4D` (`hCoreTube_cont` at `(0, 0)`) and
    therefore cannot inhabit `ClayCompleteYangMills4D G L`. -/
theorem discontinuousDegenerateTube_refused_by_cp10
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ (core : GroundedYangMills4DCore G L)
       (jw1 : MultiChannelCurvatureFieldSystem4D G L core),
       ¬ ∃ _ : ForwardTubeHolomorphyClause4D G L core jw1,
         ∀ y ∈ ForwardCone4D, core.U_tube 0 y = 0) ∧
    (¬ ∃ Q : ClayCompleteYangMills4D G L,
      ∀ y ∈ ForwardCone4D, Q.U_tube 0 y = 0) := by
  have hcore_ref : ∀ (core : GroundedYangMills4DCore G L)
      (jw1 : MultiChannelCurvatureFieldSystem4D G L core),
      ¬ ∃ _ : ForwardTubeHolomorphyClause4D G L core jw1,
        ∀ y ∈ ForwardCone4D, core.U_tube 0 y = 0 := by
    intro core jw1 ⟨cp10, hdeg⟩
    let ySeq : ℕ → Spacetime4 := fun n ↦ (1 / ((n : ℝ) + 1)) • basisVec4 0
    have hy_cone : ∀ n : ℕ, ySeq n ∈ ForwardCone4D := by
      intro n
      have hn_den : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn_pos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := one_div_pos.mpr hn_den
      have hy0 : ySeq n 0 = 1 / ((n : ℝ) + 1) := by simp [ySeq, basisVec4]
      have hy_sq : minkowskiSq4 (ySeq n) = (1 / ((n : ℝ) + 1)) ^ 2 := by
        unfold minkowskiSq4
        simp [ySeq, basisVec4]
      exact ⟨hy0 ▸ hn_pos, hy_sq ▸ sq_pos_of_pos hn_pos⟩
    have hy_closed : ∀ n : ℕ, ySeq n ∈ ClosedForwardCone4D :=
      fun n ↦ ⟨(hy_cone n).1.le, (hy_cone n).2.le⟩
    have h0_closed : (0 : Spacetime4) ∈ ClosedForwardCone4D :=
      ⟨le_rfl, by simp [minkowskiSq4]⟩
    have h0_mem : ((0 : Spacetime4), (0 : Spacetime4)) ∈ Set.univ ×ˢ ClosedForwardCone4D :=
      ⟨trivial, h0_closed⟩
    have hy_lim : Tendsto ySeq atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun μ ↦ ?_
      have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv0.mul (tendsto_const_nhds (x := basisVec4 0 μ))
      rw [zero_mul] at hmul
      exact hmul.congr fun n ↦ by simp [ySeq, one_div]
    let pSeq : ℕ → Spacetime4 × Spacetime4 := fun n ↦ (0, ySeq n)
    have hp_cont : Continuous (fun y : Spacetime4 ↦ ((0 : Spacetime4), y)) :=
      continuous_const.prodMk continuous_id
    have hp_lim : Tendsto pSeq atTop (𝓝 ((0 : Spacetime4), (0 : Spacetime4))) :=
      (hp_cont.tendsto 0).comp hy_lim
    have hp_within : Tendsto pSeq atTop
        (nhdsWithin (0, 0) (Set.univ ×ˢ ClosedForwardCone4D)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hp_lim, Eventually.of_forall fun n ↦ ⟨trivial, hy_closed n⟩⟩
    have hcont0 := (cp10.hCoreTube_cont core.Ω core.Ω).continuousWithinAt h0_mem
    have hlim_inn := hcont0.tendsto.comp hp_within
    have heval0 : (fun n : ℕ ↦ ⟪core.Ω, core.U_tube 0 (ySeq n) core.Ω⟫_ℂ) = fun _ : ℕ ↦ 0 := by
      funext n
      rw [hdeg (ySeq n) (hy_cone n), _root_.zero_apply, inner_zero_right]
    have hval_orig : ⟪core.Ω, core.U_tube 0 0 core.Ω⟫_ℂ = 1 := by
      have hu0 : core.U_tube 0 0 core.Ω = core.Ω := by
        rw [core.hTube_real 0]
        exact core.hU_vacuum 1
      rw [hu0, inner_self_eq_norm_sq_to_K, core.hΩ_norm]
      simp
    change Tendsto (fun n : ℕ ↦ ⟪core.Ω, core.U_tube 0 (ySeq n) core.Ω⟫_ℂ)
        atTop (𝓝 ⟪core.Ω, core.U_tube 0 0 core.Ω⟫_ℂ) at hlim_inn
    rw [heval0, hval_orig] at hlim_inn
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim_inn)
  refine ⟨hcore_ref, ?_⟩
  rintro ⟨Q, hdeg⟩
  exact hcore_ref Q.toGroundedYangMills4D.toGroundedYangMills4DCore Q.jw1_local_poly
    ⟨Q.cp10_tube_holo, hdeg⟩

/-! ## Section 4. Unconditional Synthesis of III's Already-Proven Jaffe–Witten, Pillar I–IV, Run `e`, & Haar–Bessel Foundations -/

/-- **MASTER INVENTORY OF ALREADY-PROVEN 4D YANG–MILLS FOUNDATIONS IN III
    (`iii_already_proven_jaffe_witten_pillars_and_brute_force_weld`):**
    Unconditionally certifies (with ZERO open schedule/gap hypotheses) the proven building blocks
    already committed across III's Lean library for all four Jaffe–Witten clauses, Pillars I–IV,
    Katorthoma Run `e`, and the `SU(2)` / `SU(N)` Haar–Bessel & Casimir infrastructure. -/
theorem iii_already_proven_jaffe_witten_pillars_and_brute_force_weld
    (N : ℕ) (hN : 2 ≤ N) (k_cube : ℕ) :
    -- 1. JW-1 & Lie Groups (`SU(N)`, `SU(3)`, `0^{++}/0^{-+}/2^{++}`, Casimir)
    (Nat.card (Subgroup.center (SUNGroup N)) = N ∧
      Nat.card (Subgroup.center SU3Group) = 3 ∧
      IsSimpleGroup (SUNGroup N ⧸ Subgroup.center (SUNGroup N)) ∧
      IsEmpty (IsCompactConnectedSimpleLieGroup (SUNGroup 1)) ∧
      IsEmpty (IsCompactConnectedSimpleLieGroup (SU3Group × SU2Group)) ∧
      (∀ (x : Site4D (cube4 2)) (U : Link4D (cube4 2) → SU3Group),
        (∑ μ : Fin 4, plaqStressTensorField su3GaugeCarrier.wilsonPlaq μ μ x U) = 0) ∧
      plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
        (0 : Site4D (cube4 2)) (su2DualWitnessConfig (L := 2)) ≠ 0 ∧
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0
        (0 : Site4D (cube4 2)) (su2AnisoWitnessConfig (L := 2)) = -3 / 4 ∧
      su3CasimirDynkin 1 1 = 18) ∧
    -- 2. JW-2, UV Telescoping, & Katorthoma Run `e` Volume-Uniform Strong-Coupling Gap on `SU(3)`
    (0 < afOneLoopStep13 SU3Group su3IsCompactConnectedSimpleLieGroup ∧
      100 ≤ betaStarUV SU3Group su3IsCompactConnectedSimpleLieGroup ∧
      Hyperbaino.ymBeta1 ((CompactSimpleRootType.typeA 2).dualCoxeter : ℝ) /
        (2 * Hyperbaino.ymBeta0 ((CompactSimpleRootType.typeA 2).dualCoxeter : ℝ) ^ 2) = 51 / 121 ∧
      ((Finset.range 25).filter fun nf ↦ 0 < beta0SUNNum 3 nf).card = 17 ∧
      26 * (∑ j ∈ Finset.range 100, 1 / ((144 : ℝ) + (j : ℝ) * (12 / 100 : ℝ)) ^ 3) < 15 / 2800 ∧
      (∀ {β_sc : ℝ}, 0 ≤ β_sc → 15360 * (3 : ℝ) * β_sc ≤ 1 →
        let M_sl : ℕ := 2 ^ k_cube * 64
        haveI : NeZero M_sl := ⟨Nat.ne_of_gt (mul_pos (pow_pos (by norm_num) k_cube) (by norm_num))⟩
        haveI : NeZero (2 * M_sl) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne M_sl)⟩
        ∀ᶠ K : ℕ in atTop,
          ∀ i₀ i : SliceMode (fun _ : Fin 3 ↦ 2 * M_sl) 3 K,
            gramEig SU3Group (fun _ : Fin 3 ↦ 2 * M_sl) su3FundRep β_sc K i₀ =
              gramTopEig SU3Group (fun _ : Fin 3 ↦ 2 * M_sl) su3FundRep β_sc K → i ≠ i₀ →
            20 * gramEig SU3Group (fun _ : Fin 3 ↦ 2 * M_sl) su3FundRep β_sc K i ^ 64 ≤
              17 * gramTopEig SU3Group (fun _ : Fin 3 ↦ 2 * M_sl) su3FundRep β_sc K ^ 64)) ∧
    -- 3. JW-3, Pillar I (`Hurwitz24`, `O(a^4)` Symanzik), & Signed-Cone `tiltS` Separation
    (((1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, quarticHarmonic4 (hurwitz24Unit u)) = 0) ∧
      (∀ p : Euclid4, |latLaplacian4Imp 1 p - normSq4 p| ≤ (1 / 72 : ℝ) * (normSq4 p) ^ 3) ∧
      (¬ ∃ K₀ : TemperedConeKernel4D 0, ∀ F : OffDiagSchwartzSubmodule 1,
        tiltS 1 F = ∫ x : SpacetimeN 1, F.1 x * K₀.tubeFn (wickDiff 0 x))) ∧
    -- 4. JW-4, Pillars II & IV, & Brute-Force `SU(2)` Haar–Bessel `[1/860, 150]` Cover
    (shortDistanceSquareVertexRatio 8 = 3 / 32 ∧
      0 < shortDistanceSquareVertexRatio (lieDimOf SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
      checkSU2Spin12CoverBool (1 / 860) 150 su2Spin12FiveBoxCover = true ∧
      ¬ ConcaveOn ℝ (Set.Ici 0) su2CharRatio2 ∧
      (∀ u : PuncturedCube7, (7 / 10 : ℝ) * u.normSq ≤ u.energy) ∧
      Matrix.trace cl4Gamma5 = 0) := by
  haveI : NeZero (2 : ℕ) := ⟨by decide⟩
  have hdek1 := dekastylon_lane1_yang_mills_clay_synthesis N hN 1 2
  have haf := connectedLieAsymptoticFreedom_pos SU3Group su3IsCompactConnectedSimpleLieGroup
  have h2loop := twoLoop_exponent_ymBeta (.typeA 2) (by decide)
  have hcen_af := su3_asymptotic_freedom_census
  have huv := uv_telescoping_at_144_26x_below_budget
    (le_refl (144 : ℝ)) (by norm_num : (11911 / 100000 : ℝ) ≤ 12 / 100) 100
  have hhurw := (hurwitz24Cell_spherical_design (fun _ ↦ 0)).2.2.2.2
  have hsym : ∀ p : Euclid4,
      |latLaplacian4Imp 1 p - normSq4 p| ≤ (1 / 72 : ℝ) * (normSq4 p) ^ 3 := by
    intro p
    have hs := (latLaplacian4Imp_o4_quartic_cancel one_ne_zero
      (R := (1 : Matrix (Fin 4) (Fin 4) ℝ)) (by simp) p).1
    simpa using hs
  have hsqv := squareVertexRatio_su2_su3_e8_and_universal_pos SU3Group su3IsCompactConnectedSimpleLieGroup
  have hcas := suN_casimir2_row_eq_dynkin_su3.2.1.2.2.2.2.1
  have hcl4 := cl4Gamma_clifford_and_chiral.2.2.2.2.2
  refine ⟨⟨hdek1.2.2.2.1, hdek1.2.2.2.2.1, hdek1.2.2.2.2.2.1,
      hdek1.2.2.2.2.2.2.2.1, hdek1.2.2.2.2.2.2.2.2,
      hdek1.2.2.1.1, hdek1.2.2.1.2.2.2.1, hdek1.2.2.1.2.2.2.2, hcas⟩,
    ⟨haf.2.2.1, haf.2.2.2, h2loop, hcen_af.1, huv.2, fun {β_sc} hβ0 hβ_sm ↦ ?_⟩,
    ⟨hhurw, hsym, hdek1.2.1.2.1⟩,
    ⟨hsqv.2.1, hsqv.2.2.2, hdek1.1.2.2.2.1, hdek1.1.2.1,
      fun u ↦ (punctured_cube_q3_exact_sos u).2, hcl4⟩⟩
  let M_sl : ℕ := 2 ^ k_cube * 64
  haveI : NeZero M_sl := ⟨Nat.ne_of_gt (mul_pos (pow_pos (by norm_num) k_cube) (by norm_num))⟩
  haveI : NeZero (2 * M_sl) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne M_sl)⟩
  have hgap := (strong_coupling_uniform_gap SU3Group su3FundRep hβ0 hβ_sm k_cube M_sl rfl).2
  exact hgap.mono fun _ hK ↦ hK.2

/-! ## Section 7. Phase B Post-Landing Blueprint Synthesis (Section 103: `CP-9`, `CS-K55..K57'`, `BP-X3`, `BP-K57'`, & 8-Module Weld) -/

/-- **`CP-9` Faithful Non-Irreducible Companion Target (`ClayCompleteFaithfulYangMills4D`, Section 103):**
    Companion target parameterized by any `F : CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d`
    (admitting reducible faithful carriers such as `Spin(4k)`'s Dirac carrier `S_+ ⊕ S_-`, where
    `spin4k_no_faithful_irred_rep` blocks every irreducible faithful representation). Pairs `F` with
    a `G2` simple-group datum `L`, a full `ClayCompleteYangMills4D G L` continuum QFT, matching
    Lie-algebra dimension, and faithful closed-loop holonomy polynomial channels grounded directly
    on `closedLoopPolyCombo F.rep` inside `clay.jw1_local_poly`.
    Preserves `ClayCompleteYangMills4D G L` and `GroundedYangMills4DCore G L` 100% unmutated! -/
structure ClayCompleteFaithfulYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) where
  L : IsCompactConnectedSimpleLieGroup G
  clay : ClayCompleteYangMills4D G L
  hLieDim_eq : Module.finrank ℝ F.lieAlg =
    Module.finrank ℝ
      (Aperanton.SimpleLieMatrixReduction4D.lieTangent
        (Aperanton.SimpleLieMatrixReduction4D.carrierRange L)
        (Aperanton.SimpleLieMatrixReduction4D.isClosed_carrierRange L))
  faithfulLoopChan : ClosedLoopPoly4D → clay.jw1_local_poly.ChannelIdx
  Z_faithfulLoop : ClosedLoopPoly4D → ℕ → ℝ
  hZ_faithfulLoop_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_faithfulLoop p m
  faithfulLoopMix : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  c_faithfulLoop : ClosedLoopPoly4D → ℕ → ℝ
  hPin_faithfulLoop : ∀ (p : ClosedLoopPoly4D) (m : ℕ)
    (x : Site4D (cube4 (clay.N_lat m)))
    (U : Link4D (cube4 (clay.N_lat m)) → G),
    clay.jw1_local_poly.φ_chan (faithfulLoopChan p) m x U =
      Z_faithfulLoop p m *
        (closedLoopPolyCombo F.rep p (faithfulLoopMix p m) x U - c_faithfulLoop p m)

/-- **`CP-9` Group-Level Faithful Companion Statement (`ClayFaithfulYangMillsStatement4D`):**
    For every compact connected simple Lie group `G`, there exists a faithful carrier
    `F : FaithfulGaugeCarrier G d` (possibly reducible, e.g. `Spin(4k)` Dirac `S_+ ⊕ S_-`)
    supporting `ClayCompleteFaithfulYangMills4D G F`. -/
def ClayFaithfulYangMillsStatement4D : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G],
    Nonempty (IsCompactConnectedSimpleLieGroup G) →
    ∃ (d : ℕ) (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d),
      Nonempty (ClayCompleteFaithfulYangMills4D G F)

/-- **Canonical Coercion from Faithful `ClayCompleteYangMills4D` (`clayComplete_to_faithful`):**
    Every faithful `IsCompactConnectedSimpleLieGroup G` (`Function.Injective L.carrier.rep.ρ`,
    e.g. `SU(N)` for all `N ≥ 2`) canonically upgrades any `Q : ClayCompleteYangMills4D G L`
    to `ClayCompleteFaithfulYangMills4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)`. -/
def clayComplete_to_faithful
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (Q : ClayCompleteYangMills4D G L) :
    ClayCompleteFaithfulYangMills4D G
      (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) where
  L := L
  clay := Q
  hLieDim_eq := rfl
  faithfulLoopChan := Q.jw1_local_poly.embedLoopPoly
  Z_faithfulLoop := Q.jw1_local_poly.Z_loopPoly
  hZ_faithfulLoop_pos := Q.jw1_local_poly.hZ_loopPoly_pos
  faithfulLoopMix := Q.jw1_local_poly.loopPolyMix
  c_faithfulLoop := Q.jw1_local_poly.c_loopPoly
  hPin_faithfulLoop := Q.jw1_local_poly.hPin_loopPoly

/-- `ClayFaithfulYangMillsStatement4D` implies Jaffe–Witten's `ClayYangMillsStatement4D`. -/
theorem clayFaithfulStatement_implies_statement4D
    (h : ClayFaithfulYangMillsStatement4D) :
    ClayYangMillsStatement4D := by
  intro G _ _ _ _ _ _ _ _ hG
  obtain ⟨_, _, ⟨QF⟩⟩ := h G hG
  exact ⟨QF.L, ⟨QF.clay⟩⟩

/-- **Concrete `G2` Classical Lie-Group Tier & `Spin(4k)` `CP-9` Witnesses
    (`g2_classical_tier_and_spin4k_cp9_witnesses`):**
    Certifies concrete `IsCompactConnectedSimpleLieGroup` + `FaithfulGaugeCarrier` witnesses
    across `SU(N)` (`2 ≤ N`), `SO(N)` (`3 ≤ N, N ≠ 4`), `Sp(1)`, and `Spin(4k)` (`2 ≤ k`),
    paired with the proof that NO irreducible unitary representation of `Spin(4k)` is faithful. -/
theorem g2_classical_tier_and_spin4k_cp9_witnesses :
    (∀ (N : ℕ), 2 ≤ N →
      Nonempty (IsCompactConnectedSimpleLieGroup (SUNGroup N)) ∧
      Nonempty (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier (SUNGroup N) N)) ∧
    (∀ (N : ℕ), 3 ≤ N → N ≠ 4 →
      Nonempty (IsCompactConnectedSimpleLieGroup (Aperanton.CompactSimpleGaugeData4D.SONGroup N)) ∧
      Nonempty (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
        (Aperanton.CompactSimpleGaugeData4D.SONGroup N) N)) ∧
    (Nonempty (IsCompactConnectedSimpleLieGroup (Aperanton.CompactSimpleGaugeData4D.SpGroup 1)) ∧
      Nonempty (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
        (Aperanton.CompactSimpleGaugeData4D.SpGroup 1) 2)) ∧
    (∀ (k : ℕ), 2 ≤ k →
      Nonempty (IsCompactConnectedSimpleLieGroup (Aperanton.CompactSimpleGaugeData4D.Spin4kGroup k)) ∧
      Nonempty (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
        (Aperanton.CompactSimpleGaugeData4D.Spin4kGroup k) (2 ^ (2 * k))) ∧
      (∀ {d : ℕ} (R : ContUnitaryRep (Aperanton.CompactSimpleGaugeData4D.Spin4kGroup k) d),
        IsSubspaceIrreducible R → ¬ Function.Injective R.ρ)) :=
  ⟨fun N hN ↦ ⟨⟨sunIsCompactConnectedSimpleLieGroup N hN⟩,
      ⟨Aperanton.CompactSimpleGaugeData4D.sunFaithfulGaugeCarrier N hN⟩⟩,
   fun N hN hN4 ↦ ⟨⟨Aperanton.CompactSimpleGaugeData4D.sonIsCompactConnectedSimpleLieGroup N hN hN4⟩,
      ⟨Aperanton.CompactSimpleGaugeData4D.sonFaithfulGaugeCarrier N hN⟩⟩,
   ⟨⟨Aperanton.CompactSimpleGaugeData4D.sp1IsCompactConnectedSimpleLieGroup⟩,
      ⟨Aperanton.CompactSimpleGaugeData4D.spFaithfulGaugeCarrier 1 le_rfl⟩⟩,
   fun k hk ↦ ⟨⟨Aperanton.CompactSimpleGaugeData4D.spin4kIsCompactConnectedSimpleLieGroup k hk⟩,
      ⟨Aperanton.CompactSimpleGaugeData4D.spin4kDiracFaithfulCarrier k hk⟩,
      fun R hirr ↦ Aperanton.CompactSimpleGaugeData4D.spin4k_no_faithful_irred_rep k hk R hirr⟩⟩

/-- **Two-Sided `CP-9` Non-Simple Exclusion (`u2_refused_by_cp9_faithful`):**
    The defining 2D representation of non-simple `U(2)` cannot inhabit `CP-9`'s
    `FaithfulGaugeCarrier` (excluded by its nontrivial `U(1)` center). -/
theorem u2_refused_by_cp9_faithful :
    ∀ C : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
      (Matrix.unitaryGroup (Fin 2) ℂ) 2,
      C.rep.ρ ≠ fun u ↦ u.1 :=
  Aperanton.CompactSimpleGaugeData4D.u2_defining_no_faithfulGaugeCarrier

/-- **`CS-K55` Whole-Poincaré Strong Continuity (`clayComplete_U_poincare_strong_continuous`):**
    Derived UNCONDITIONALLY for every `Q : ClayCompleteYangMills4D G L` via `OSReconstructionAndJost4D`
    with zero added fields on `ClayCompleteYangMills4D` or `GroundedYangMills4DCore`. -/
theorem clayComplete_U_poincare_strong_continuous
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) (ψ : Q.H) :
    Continuous (fun g : PoincareProper4D ↦ Q.U_poincare g ψ) :=
  Aperanton.OSReconstructionAndJost4D.core_U_poincare_strong_continuous
    Q.toGroundedYangMills4DCore ψ

/-- **`CS-K56` Covariant Local Wightman Field Operators on `BorchersDomain`
    (`clayComplete_wightmanFieldOp_covariant_domain`):**
    Derived UNCONDITIONALLY for every `Q : ClayCompleteYangMills4D G L` via `OSReconstructionAndJost4D`:
    vacuum action, formal adjoint, exact Poincaré covariance, and spacelike microcausality `[Φ(f), Φ(g)] = 0`. -/
theorem clayComplete_wightmanFieldOp_covariant_domain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) :
    (∀ φ : Aperanton.OSReconstructionAndJost4D.CptTest4D,
      (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore φ
        ⟨Q.Ω, Aperanton.OSReconstructionAndJost4D.borchersVacuum_mem Q.toGroundedYangMills4DCore⟩).1 =
        Aperanton.OSReconstructionAndJost4D.borchersProdState Q.toGroundedYangMills4DCore
          (Aperanton.OSReconstructionAndJost4D.cptCons φ Fin.elim0)) ∧
    (∀ (φ : Aperanton.OSReconstructionAndJost4D.CptTest4D)
      (u v : Aperanton.OSReconstructionAndJost4D.BorchersDomain Q.toGroundedYangMills4DCore),
      ⟪u.1, (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore φ v).1⟫_ℂ =
        ⟪(Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore φ.conj u).1,
          v.1⟫_ℂ) ∧
    (∀ (g : PoincareProper4D) (φ : Aperanton.OSReconstructionAndJost4D.CptTest4D)
      (v : Aperanton.OSReconstructionAndJost4D.BorchersDomain Q.toGroundedYangMills4DCore),
      Q.U_poincare g
        (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore φ v).1 =
        (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore
          (φ.poincareAct g)
          ⟨Q.U_poincare g v.1,
            Aperanton.OSReconstructionAndJost4D.poincare_mem_borchersDomain
              Q.toGroundedYangMills4DCore g v⟩).1) ∧
    (∀ (f g : Aperanton.OSReconstructionAndJost4D.CptTest4D),
      (∀ x y : Spacetime4, f.fn x ≠ 0 → g.fn y ≠ 0 → minkowskiSq4 (x - y) < 0) →
      ∀ v : Aperanton.OSReconstructionAndJost4D.BorchersDomain Q.toGroundedYangMills4DCore,
        Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore f
          (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore g v) =
        Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore g
          (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore f v)) :=
  Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp_covariant_domain
    Q.toGroundedYangMills4DCore

/-- **`CS-K57'` Fredenhagen Equal-Time Exponential Clustering (`clayComplete_equalTime_exponential_cluster`):**
    Derived UNCONDITIONALLY for every `Q : ClayCompleteYangMills4D G L` via `OSReconstructionAndJost4D`:
    equal-time spectral-gap correlators separated by spacelike locality radius `r ≥ 1 / Q.Δ` decay
    exponentially as `O(exp(-(Q.Δ / 2) r))` with zero moment hypothesis. -/
theorem clayComplete_equalTime_exponential_cluster
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L)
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
        Real.exp (-(Q.Δ / 2) * r) :=
  Aperanton.OSReconstructionAndJost4D.core_equalTime_exponential_cluster
    Q.toGroundedYangMills4DCore ψ₁ ψ₂ μ_plus μ_minus hr hspec_p hspec_m hloc

/-- **`BP-X3` Non-GFF Exclusion Derived from `ClayCompleteYangMills4D G L`
    (`clayComplete_refutes_gff_by_ursell4_and_af_log`):**
    Derived UNCONDITIONALLY for every `Q : ClayCompleteYangMills4D G L` with ZERO over-constraint
    (no false finite-distance `tetraRatio = 0` added to `ClayCompleteYangMills4D`):
    1. `Q.hUrsell4_ne_zero` refutes every free single-field Gaussian theory (`U_4 = 0`);
    2. `Q.jw2_asymptotic_freedom.hc_AF_pos` refutes EVERY `M`-component power-law GFF
       (`G(s) = c s^{-2Δ_φ}`) and EVERY finite-spectral-weight Källén–Lehmann GFF (`|G(s)| ≤ C / s²`)
       under `JW-2`'s `s⁸ (ln(1/s))² → Q.jw2_asymptotic_freedom.c_AF` UV asymptotic-freedom scaling;
    3. Leading-order `r → 0⁺` perturbative Wick ratios for `L.quotientDatum.root` match
       `shortDistanceSquareVertexRatio d_L = 3 / (4 d_L)` on the square and `0` on the regular
       tetrahedron, excluding EVERY `M`-component composite GFF (`12 / M > 0` on the tetrahedron)
       at short distance. -/
theorem clayComplete_refutes_gff_by_ursell4_and_af_log
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) {r : ℝ} (hr : 0 < r) :
    (∃ T : SeparatedTestQuadruple4D, ursellCumulant4 Q.schwinger T ≠ 0) ∧
    (∀ (M : ℕ) {c : ℝ}, 0 < c → ∀ Δ_φ : ℝ,
      ¬ Tendsto
          (fun s : ℝ ↦ s ^ 8 * (Real.log (1 / s)) ^ 2 *
            Aperanton.SuzukiEMTAndNonTrivial4D.gffTwoPoint M (fun t ↦ c * t ^ (-2 * Δ_φ)) s)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Q.jw2_asymptotic_freedom.c_AF)) ∧
    (∀ (M : ℕ) {C : ℝ} (G_rad : ℝ → ℝ),
      (∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), |G_rad s| ≤ C / s ^ 2) →
      ¬ Tendsto
          (fun s : ℝ ↦ s ^ 8 * (Real.log (1 / s)) ^ 2 *
            Aperanton.SuzukiEMTAndNonTrivial4D.gffTwoPoint M G_rad s)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Q.jw2_asymptotic_freedom.c_AF)) ∧
    (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4 L.quotientDatum.root.lieDim
        (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r) /
        (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeTwoPoint L.quotientDatum.root.lieDim
          (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r 0 -
            Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r 1)) ^ 2 =
      shortDistanceSquareVertexRatio L.quotientDatum.root.lieDim ∧
      Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4 L.quotientDatum.root.lieDim
        (Aperanton.SuzukiEMTAndNonTrivial4D.tetraConfig4D r) /
        (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeTwoPoint L.quotientDatum.root.lieDim
          (Aperanton.SuzukiEMTAndNonTrivial4D.tetraConfig4D r 0 -
            Aperanton.SuzukiEMTAndNonTrivial4D.tetraConfig4D r 1)) ^ 2 = 0 ∧
      ∀ (M : ℕ) (G_rad : ℝ → ℝ), 0 < M → (∀ s : ℝ, 0 < s → G_rad s ≠ 0) →
        ¬ Tendsto (fun s : ℝ ↦ Aperanton.SuzukiEMTAndNonTrivial4D.gffTetraRatio M G_rad s)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) := by
  have hx3 := Aperanton.SuzukiEMTAndNonTrivial4D.x3_dutsch_rehren_gff_exclusion_master
    L.quotientDatum.root L.quotientDatum.hvalid hr
  refine ⟨Q.hUrsell4_ne_zero,
    fun M _ hc Δ_φ ↦ Aperanton.SuzukiEMTAndNonTrivial4D.x3_powerLaw_gff_refused_by_af_log
      M hc Δ_φ Q.jw2_asymptotic_freedom.hc_AF_pos,
    fun M _ G_rad hbd ↦
      (Aperanton.SuzukiEMTAndNonTrivial4D.x3_finiteWeight_kl_gff_refused_by_af_log
        M Q.jw2_asymptotic_freedom.hc_AF_pos G_rad hbd).2,
    ⟨hx3.1, hx3.2.1, hx3.2.2.2⟩⟩

/-- **`BP-K57'` Hard-Cutoff `μ_F`-Factorized Wilsonian OPE Witness (`K57WilsonianCutoffOPE4D`):**
    Concrete renormalon-safe hard-cutoff OPE contract at one-loop coefficient `b₀ > 0`, scale `Λ > 0`,
    cutoff `μ_F ∈ (Λ, Q_scale)`, and momentum `Q_scale`, explicitly distinct from `ClaySpec`
    `CS-K57` mean clustering (`ClaySpecMeanCluster4D`) and `CS-K57'` Fredenhagen clustering. -/
structure K57WilsonianCutoffOPE4D (b₀ Λ μ_F Q_scale : ℝ) where
  hb₀_pos : 0 < b₀
  hΛ_pos : 0 < Λ
  hΛμ : Λ < μ_F
  hμQ : μ_F < Q_scale
  hGeomRatio_mem :
    0 < Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffGeomRatio Λ μ_F Q_scale ∧
    Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffGeomRatio Λ μ_F Q_scale < 1
  hCoeff_pos : 0 < Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff b₀ Λ μ_F Q_scale
  hPartial_tendsto :
    Tendsto (Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffPartialSum b₀ Λ μ_F Q_scale)
      atTop (𝓝 (Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff b₀ Λ μ_F Q_scale))
  hScale_indep : ∀ μ₀ : ℝ, Λ < μ₀ → μ₀ < Q_scale →
    HasDerivAt
      (fun μ : ℝ ↦
        Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff b₀ Λ μ Q_scale +
          (1 / Q_scale ^ 4) *
            Aperanton.SuzukiEMTAndNonTrivial4D.condensateShift b₀ Λ μ_F μ)
      0 μ₀
  hNaive_renormalon_div :
    Tendsto (Aperanton.SuzukiEMTAndNonTrivial4D.naiveRenormalonTerm b₀ 1) atTop atTop

/-- **`BP-K57'` Unconditional Construction from `ClayCompleteYangMills4D G L`
    (`clayComplete_admits_wilsonCutoffOPE`):**
    Every `Q : ClayCompleteYangMills4D G L` (with `b₀ = TraceAmplitude.betaZero L.quotientDatum.root > 0`
    and `Λ = Q.jw2_asymptotic_freedom.Λ_YM > 0`) unconditionally admits a renormalon-safe
    `K57WilsonianCutoffOPE4D` witness at every scale window `Λ < μ_F < Q_scale`. -/
theorem clayComplete_admits_wilsonCutoffOPE
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) {μ_F Q_scale : ℝ}
    (hΛμ : Q.jw2_asymptotic_freedom.Λ_YM < μ_F) (hμQ : μ_F < Q_scale) :
    K57WilsonianCutoffOPE4D
      (TraceAmplitude.betaZero L.quotientDatum.root)
      Q.jw2_asymptotic_freedom.Λ_YM μ_F Q_scale where
  hb₀_pos := TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid
  hΛ_pos := Q.jw2_asymptotic_freedom.hΛ_YM_pos
  hΛμ := hΛμ
  hμQ := hμQ
  hGeomRatio_mem :=
    Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffGeomRatio_mem_Ioo
      Q.jw2_asymptotic_freedom.hΛ_YM_pos hΛμ hμQ
  hCoeff_pos :=
    (Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff_integrable_and_bounds
      (TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid)
      Q.jw2_asymptotic_freedom.hΛ_YM_pos hΛμ hμQ).2.2.2
  hPartial_tendsto :=
    (Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffPartialSum_remainder_bound_and_tendsto
      (TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid)
      Q.jw2_asymptotic_freedom.hΛ_YM_pos hΛμ hμQ).2
  hScale_indep := fun _ hΛμ₀ hμ₀Q ↦
    Aperanton.SuzukiEMTAndNonTrivial4D.hasDerivAt_wilsonCutoff_plus_condensate_eq_zero
      (TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid)
      Q.jw2_asymptotic_freedom.hΛ_YM_pos hΛμ hΛμ₀ hμ₀Q
  hNaive_renormalon_div :=
    (Aperanton.SuzukiEMTAndNonTrivial4D.naiveRenormalonTerm_tendsto_atTop
      (TraceAmplitude.betaZero_pos L.quotientDatum.root L.quotientDatum.hvalid) one_pos).1

/-- **2026-11-18 Blueprint 8-Module Master Conditional Synthesis
    (`blueprint_2026_11_18_master_synthesis`, Section 103):**
    Welds all eight landed Phase-A Blueprint modules (`WeingartenHaarBridge4D`,
    `CompactSimpleGaugeData4D`, `MonopoleFreeOpenCylinder4D`, `BalabanMultiscaleDescent4D`,
    `ColdBoxHighDimFibreAndSlope4D`, `UniqueCauchyLimitAndFlow4D`, `OSReconstructionAndJost4D`,
    `SuzukiEMTAndNonTrivial4D`) on strictly flat `ℝ⁴` (`G_Newton = 0`).
    Explicitly separates `JW-1`/`JW-3`'s local lattice `plaqStressTensorFieldCov` channel from
    Suzuki's continuum small-flow-time `t → 0⁺` EMT route (`zero_family_not_suzukiEMT`) and
    maintains strict Law-51 candor: conditional inputs (`InterfaceIRung3`, `C_slope * ln(2N)`,
    `StepI3ContinuumInput4D`, `SuzukiSmallFlowTimeEMT4D`, `ClayCompleteYangMills4D`) remain
    explicit open inputs, and the 4D continuum Yang–Mills mass gap is NOT proved here. -/
theorem blueprint_2026_11_18_master_synthesis
    (Q_grp : CentralQuotientDatum) {Λ μ_F Q_scale r : ℝ}
    (hΛ : 0 < Λ) (hΛμ : Λ < μ_F) (hμQ : μ_F < Q_scale) (hr : 0 < r) :
    -- 1. Module 1 + CP-9 (`CompactSimpleGaugeData4D` & `WeingartenHaarBridge4D`):
    --    20-family Cartan-quotient census, `SU(2)=4`, `SU(3)=6`, `Spin(4k)` Dirac vs no faithful
    --    irrep, `G_2` blister vs `SU(3)` triality, and Moore–Penrose axioms 1–4 for `wgPseudo_n3_d2`.
    (Fintype.card Aperanton.CompactSimpleGaugeData4D.CompactSimpleFamilyTag20 = 20 ∧
      Aperanton.SimpleLieKillingCasimir4D.killingRatio su2IsCompactConnectedSimpleLieGroup = 4 ∧
      Aperanton.SimpleLieKillingCasimir4D.killingRatio su3IsCompactConnectedSimpleLieGroup = 6 ∧
      (Aperanton.WeingartenHaarBridge4D.wgToMatrix (Aperanton.WeingartenHaarBridge4D.wgGram 3 2) 6 6 *
          Aperanton.WeingartenHaarBridge4D.wgToMatrix Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2 6 6 *
          Aperanton.WeingartenHaarBridge4D.wgToMatrix (Aperanton.WeingartenHaarBridge4D.wgGram 3 2) 6 6 =
        Aperanton.WeingartenHaarBridge4D.wgToMatrix (Aperanton.WeingartenHaarBridge4D.wgGram 3 2) 6 6 ∧
        (Aperanton.WeingartenHaarBridge4D.wgToMatrix (Aperanton.WeingartenHaarBridge4D.wgGram 3 2) 6 6 *
          Aperanton.WeingartenHaarBridge4D.wgToMatrix Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2 6 6)ᵀ =
        Aperanton.WeingartenHaarBridge4D.wgToMatrix (Aperanton.WeingartenHaarBridge4D.wgGram 3 2) 6 6 *
          Aperanton.WeingartenHaarBridge4D.wgToMatrix Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2 6 6)) ∧
    -- 2. Module 2 (`MonopoleFreeOpenCylinder4D`):
    --    exact `SO(3)` monopole action minimum `(23 - 5√5)/8`, open-cylinder `H² = 0` vs `T⁴` `|H²| ≥ 64`,
    --    and volume-uniform periodic-torus `SO(3)` monopole-cube Peierls bound.
    ((1477457 : ℝ) / 1000000 < Aperanton.MonopoleFreeOpenCylinder4D.so3MonopoleMin ∧
      Subsingleton (Aperanton.MonopoleFreeOpenCylinder4D.BoxH2
        (Aperanton.MonopoleFreeOpenCylinder4D.openCylinderDims 2 2) (ZMod 2)) ∧
      64 ≤ Nat.card (Aperanton.MonopoleFreeOpenCylinder4D.TorusH2 (boxFull4D 1) (ZMod 2)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
        ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
          ymExpect4D SU2Group Aperanton.MonopoleFreeOpenCylinder4D.su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
              (fun U ↦ Aperanton.MonopoleFreeOpenCylinder4D.monopoleCubeCutoff ε U x₀) ≤
            C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε)))) ∧
    -- 3. Modules 3 & 4 (`BalabanMultiscaleDescent4D` & `ColdBoxHighDimFibreAndSlope4D`):
    --    exact dyadic AF step counts, `U(1)` no-descent refusal, `17/1600 + 3/1600 = 1/80` Peierls
    --    slack, cubic-log slope cap `≤ 1/(1050 c)`, and conditional `UR4` & `UR6b` `(UNB)` bridges.
    ((2236 : ℝ) < 144 / Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopStep 2 ∧
      (∀ β₀ : ℝ, ∀ k : ℕ, Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopBeta 0 β₀ k = β₀) ∧
      (17 / 1600 : ℝ) + 3 / 1600 = 1 / 80 ∧
      (∀ {c : ℝ}, 0 < c → ∀ n : ℕ,
        (∑ k ∈ Finset.range n, 1 / (1200 * (c * (8 : ℝ) ^ k * ((k : ℝ) + 1)))) ≤ 1 / (1050 * c)) ∧
      (∀ (R3 : InterfaceIRung3 (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) 0)
        {δ_step : ℝ}, 0 < δ_step → (∀ b : ℝ, 0 ≤ b → b + δ_step ≤ R3.step b) →
        Aperanton.UnboundedCold.UnboundedCold
          (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)) ∧
      (∀ {M : ℕ} {C_slope : ℝ}, 0 < M → 0 < C_slope →
        (∀ (k : ℕ) (β : ℝ),
          Aperanton.SimpleLieMatrixReduction4D.lastColdOf SU2Group
              su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
          swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            1 / 75 →
          Aperanton.Klitys.defectSlope
              su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_slope * Real.log (2 * ((2 ^ k * M : ℕ) : ℝ))) →
        Aperanton.UnboundedCold.UnboundedCold
          (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq))) ∧
    -- 4. Modules 5 & 6 (`UniqueCauchyLimitAndFlow4D` & `OSReconstructionAndJost4D`):
    --    `Irrational (arccos(3/5)/π)`, `|B_4^+| = 192`, conditional `StepI3ContinuumInput4D` → unique
    --    `SO(4)`-invariant OS-II-tempered non-Gaussian limit + anti-vacuity control, and 2-directional
    --    `BP-W3` Jost Real-Point Theorem.
    (Irrational (Real.arccos (3 / 5) / Real.pi) ∧
      Nat.card Aperanton.UniqueCauchyLimitAndFlow4D.evenSignedPerm4Subgroup = 192 ∧
      (∀ (I : Aperanton.UniqueCauchyLimitAndFlow4D.StepI3ContinuumInput4D
          SU3Group su3IsCompactConnectedSimpleLieGroup),
        (∃! S_cont : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
          (∀ n F, Tendsto (fun m : ℕ ↦
            haveI : NeZero (I.N_lat m) := ⟨(I.hN_pos m).ne'⟩
            latticeSchwinger su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (I.β_lat m) (cube4 (I.N_lat m)) (I.a_lat m) (I.φ_lat m) n F.1)
            atTop (𝓝 (S_cont n F))) ∧
          Aperanton.OSReconstructionAndJost4D.SatisfiesOSLinearGrowth
            S_cont (I.C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          (∀ (n : ℕ) (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
            S_cont n (offDiagO4N n ⟨Q.1, Q.2.1⟩ F) = S_cont n F) ∧
          ursellCumulant4 S_cont I.T_quad ≠ 0) ∧
        ¬ (∀ᶠ m : ℕ in atTop, ∃ c : ℝ,
          ∀ (x : Site4D (cube4 (I.N_lat m))) (U : Link4D (cube4 (I.N_lat m)) → SU3Group),
            I.φ_lat m x U = c)) ∧
      (∀ (m : ℕ) (ξ : Fin m → Spacetime4),
        Aperanton.OSReconstructionAndJost4D.ofRealTuple m ξ ∈
          Aperanton.OSReconstructionAndJost4D.ExtendedTubeSet m ↔
        Aperanton.OSReconstructionAndJost4D.IsRealJostTuple m ξ)) ∧
    -- 5. Module 7 (`SuzukiEMTAndNonTrivial4D`):
    --    Suzuki small-flow-time order-of-limits & non-vacuity (`zero_family_not_suzukiEMT`, separate
    --    from `JW-1`/`JW-3`'s local `plaqStressTensorFieldCov` channel), 1/2-loop CDJ UV law across
    --    `CentralQuotientDatum`, `BP-X3` square/tetrahedron GFF exclusion, and `BP-K57'` hard-cutoff OPE.
    ((9 / Real.pi ^ 4 ≤ Aperanton.SuzukiEMTAndNonTrivial4D.cdjUVConst Q_grp.root ∧
        Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4 Q_grp.root.lieDim
          (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r) /
          (Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeTwoPoint Q_grp.root.lieDim
            (Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r 0 -
              Aperanton.SuzukiEMTAndNonTrivial4D.squareConfig4D r 1)) ^ 2 =
          shortDistanceSquareVertexRatio Q_grp.root.lieDim ∧
        Aperanton.SuzukiEMTAndNonTrivial4D.ymFreeUrsell4 Q_grp.root.lieDim
          (Aperanton.SuzukiEMTAndNonTrivial4D.tetraConfig4D r) = 0 ∧
        0 < Aperanton.SuzukiEMTAndNonTrivial4D.wilsonCutoffCoeff
          (TraceAmplitude.betaZero Q_grp.root) Λ μ_F Q_scale) ∧
      ¬ ∃ S : Aperanton.SuzukiEMTAndNonTrivial4D.SuzukiSmallFlowTimeEMT4D
          Q_grp.root Q_grp.hvalid ℂ,
        ∀ (φ ψ : ℂ) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ), S.T_cont φ ψ μ ν f = 0) := by
  have hm1 := Aperanton.CompactSimpleGaugeData4D.blueprint_module1_master_synthesis
  have hmono_b := Aperanton.MonopoleFreeOpenCylinder4D.so3MonopoleMin_bounds
  have hmono_c := Aperanton.MonopoleFreeOpenCylinder4D.torus4D_z2_vs_openCylinder_contrast 2 2
  have hbal := Aperanton.BalabanMultiscaleDescent4D.dyadic_step_count_su2_su3_from_144
  have hsuz := Aperanton.SuzukiEMTAndNonTrivial4D.suzuki_emt_nontrivial_bpk57_master
    Q_grp hΛ hΛμ hμQ hr
  exact ⟨⟨hm1.1, hm1.2.2.1, hm1.2.2.2.1,
      ⟨Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose1,
       Aperanton.WeingartenHaarBridge4D.wgPseudo_n3_d2_penrose3⟩⟩,
    ⟨hmono_b.1, hmono_c.2.2.2, hmono_c.1,
      fun hε ↦ Aperanton.MonopoleFreeOpenCylinder4D.wilson4D_so3_monopole_cube_peierls_bound hε⟩,
    ⟨hbal.1,
      fun β₀ ↦ (Aperanton.BalabanMultiscaleDescent4D.dyadicSteps_eq_zero_at_hDual_zero β₀).2.2.1,
      Aperanton.ColdBoxHighDimFibreAndSlope4D.peierls_3_1600_slack_exact,
      fun hc n ↦ Aperanton.ColdBoxHighDimFibreAndSlope4D.cubic_log_slope_doubling_gains_bounded hc n,
      fun R3 _ hδ hgrow ↦
        Aperanton.BalabanMultiscaleDescent4D.carrier_unboundedCold_of_rung3_from_zero_of_linear_growth
          SU2Group su2GaugeCarrier R3 hδ hgrow,
      fun hM hC hslope ↦
        Aperanton.ColdBoxHighDimFibreAndSlope4D.unboundedCold_of_log_2N_sublevel_slope
          SU2Group su2IsCompactConnectedSimpleLieGroup hM hC hslope⟩,
    ⟨Aperanton.UniqueCauchyLimitAndFlow4D.irrational_arccos_three_fifths_div_pi,
      Aperanton.UniqueCauchyLimitAndFlow4D.card_evenSignedPerm4,
      fun I ↦ ⟨Aperanton.OSReconstructionAndJost4D.stepI3_unique_limit_satisfies_os_linear_growth I,
        Aperanton.UniqueCauchyLimitAndFlow4D.const_field_not_StepI3ContinuumInput4D I⟩,
      Aperanton.OSReconstructionAndJost4D.real_mem_extendedTube_iff_isRealJostTuple⟩,
    ⟨⟨hsuz.2.1.1, hsuz.2.2.1.1, hsuz.2.2.1.2.1, hsuz.2.2.2.2.1⟩,
      (Aperanton.SuzukiEMTAndNonTrivial4D.zero_family_not_suzukiEMT Q_grp.root Q_grp.hvalid ℂ).1⟩⟩

end Aperanton.ClayCompleteJaffeWittenTarget4D

#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.displacedPlaqMonomial_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.displacedPlaqCombo_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.pathHolonomy4D_gaugeTransform
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.closedLoopTraceObs_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.closedLoopPolyCombo_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.latticeCurvQuadRaw_gauge_inv_and_symm
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.su3_closedLoop_imTrace_nontrivial
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.latticeMixedSchwinger_const_eq
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.minkowskiTrace_wickPhase_eq_neg_euclidSum
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.covarLorentz_mat_vs_invMat_refutation
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.lieTangent_trace_eq_zero
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.killingRatio_su2_eq_four
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.integrable_offDiag2_mul_radial
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayCompleteYangMills4D_toGrounded
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsUniformCarrier_implies_statement4D
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsStatement4D_implies_grounded_exists
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsUniformCarrier_implies_grounded
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.vacuum_and_mean_cluster_full_of_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.jw2_c_beta_log_pos_and_twoLoop_eq_51_121
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.lambdaYM_unique_and_twoLoop_ratio
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.jw4_scalar_identity_af_implies_t7_div
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroPseudoscalar_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.oneScalarCopy_refused_by_jw1_parity
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroWightmanMixed_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.deadPolyTower_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.finiteRankChannelTower_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.freePowerLaw_r_neg8_refused_by_jw2
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.nonConservedStress_and_quantumTraceAnomaly_jw3
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.poincare_diag_deriv_re_eq_zero_and_real_without_I_refused
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.gaussianWick_and_zeroIdentityOPE_refused
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroOPECorrelator_refused_by_jw4
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.discontinuousDegenerateTube_refused_by_cp10
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.iii_already_proven_jaffe_witten_pillars_and_brute_force_weld
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_to_faithful
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayFaithfulStatement_implies_statement4D
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.g2_classical_tier_and_spin4k_cp9_witnesses
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.u2_refused_by_cp9_faithful
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_U_poincare_strong_continuous
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_wightmanFieldOp_covariant_domain
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_equalTime_exponential_cluster
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_refutes_gff_by_ursell4_and_af_log
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_admits_wilsonCutoffOPE
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.blueprint_2026_11_18_master_synthesis
