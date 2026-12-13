/-
  Aperanton/TemperedDistributionConeBridge4D.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module YM-2:
    Curing `§50`'s Second Continuum Defect (`GroundedScheduleBundleEmpty4D`):
    Jordan–Hahn Signed/Complex Multi-Point Spectral Cone Kernels `SignedComplexConeKernel4D m`,
    Exact `ℂ`-Linear Closure, Explicit Separation from `TemperedConeKernel4D` at `m = 0` (`tiltS 1`)
    and `m ≥ 2` (Multi-Point Interference), Forward-Tube Holomorphy, Minkowski Boundary
    `TemperedDistribution` Limits, Mass-Shell Contraction, and Subsequential `OSHasMassGap`
    Bridge into `GroundedYangMills4DCore G L` & `GroundedYangMills4D G L`.

  1. `SignedComplexConeKernel4D m` & `signedComplexConeKernel_linear_comb`:
     Carries a quartet `(μ_re_pos, μ_re_neg, μ_im_pos, μ_im_neg)` of `SigmaFinite` positive
     measures of `HasTemperateGrowth` a.e. supported in `(ClosedForwardCone4D)^m` implementing
     the Jordan–Hahn complex spectral decomposition `dν = (dμ₁ - dμ₂) + i (dμ₃ - dμ₄)`, defines
     its Laplace–Fourier forward-tube integral `complexTubeFn` and Minkowski `TemperedDistribution`
     `wightman`, and proves exact closure under `ℂ`-linear combinations `α • K₁ + β • K₂`.
  2. `one_point_complex_representation_and_tiltS_separation` &
     `signed_interference_not_temperedConeKernel` & `multiPoint_interference_neg_real_part`:
     Proves strict separation from `TemperedConeKernel4D`:
     - At `m = 0` (`n = 1`), `constSignedConeKernel0 c` represents `c * ∫ F` for EVERY `c ∈ ℂ`
       (including `tiltS 1 F = -(1 / 2) * ∫ F`), whereas NO `TemperedConeKernel4D 0` can represent
       `tiltS 1`;
     - For EVERY `m : ℕ` (in particular all `m ≥ 2`) and EVERY `p₁ ≠ p₂` in `(ClosedForwardCone4D)^m`,
       the signed interference kernel `e^{i p₁ · ζ} - e^{i p₂ · ζ}` is inhabited in
       `SignedComplexConeKernel4D m` yet impossible for ANY positive `TemperedConeKernel4D m`
       (violating `‖K_pos.tubeFn (x + i y)‖ ≤ (K_pos.tubeFn (i y)).re`), and for `m ≥ 2` exhibits
       strictly negative real part on the purely imaginary forward tube.
  3. `complexTubeFn_holo`, `tube_wightman_boundary`, `massShell_shifted_tube_contraction`, &
     `massShell_finite_tube_contraction`:
     Proves coordinate-wise forward-tube holomorphy `DifferentiableAt ℂ` on `ForwardTubeSet m`,
     Minkowski boundary `Tendsto` as `ε → 0⁺` to `K.wightman : TemperedDistribution (SpacetimeN (m + 1)) ℂ`,
     and exponential `exp(-Δ ∑_j τ_j)` contraction when supported on `(PositiveMassShell4D Δ)^m`.
  4. `SignedConeRelativisticWitnessFor`, `groundedCore_of_signedSpectralConeBridge`,
     `signedSpectralConeBridge_and_ursell4_gives_groundedYangMills4D`, &
     `groundedYangMills4D_of_subsequentialSignedConeSchedule`:
     Pairs positive Källén–Lehmann `cone2 : TemperedConeKernel4D 1` at `m = 1` with general
     `SignedComplexConeKernel4D m`, derives relativistic `SO⁺(1, 3)` invariance automatically from
     Euclidean `O(4)` invariance via `tubeFn_lorentz_of_schwinger_bridge`, constructs
     `GroundedYangMills4DCore G L` and `GroundedYangMills4D G L` directly, and establishes the
     `§50`-immune continuum schedule theorem asking the witness ONLY on subsequential lattice
     limits `(ν, S)` carrying `OffDiagOSHyp S` and `OSHasMassGap (osDataOfOffDiag hS) Δ`.

  Serves: `DOCS/III-DEKASTYLON-...-PREREGISTRATION.md` (commit `70669b0a34`, Row YM-2).
  Law 51 Scope: Conditional on the explicit multiscale lattice schedule inputs (`hoffB`,
  asymptotic `R_{3,4,5}` isotropy / Symanzik decay, lattice contraction `hgap`, subsequential
  `SignedConeRelativisticWitnessFor`, and short-distance OPE / `hUrsell4_lb`); `UNB` and the
  unconditional 4D continuum Yang–Mills mass gap are not claimed without discharging those inputs.
  No proof holes, no custom postulates, no kernel-bypass evaluators.
-/
import Aperanton.GroundedScheduleBundleEmpty4D
import Aperanton.ContinuumO4Restoration4D
import Aperanton.ContinuumUrsell4NonVanishing4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.TemperedDistributionConeBridge4D

open Filter Set Topology MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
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
open Aperanton.GroundedContinuumSynthesis4D
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ContinuumUrsell4NonVanishing4D

noncomputable section

/-! ## Section 1. Measure-Algebra Helpers for `HasTemperateGrowth` & Cone Support -/

/-- Sum of two measures of temperate growth has temperate growth. -/
lemma hasTemperateGrowth_add {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν : Measure E)
    [hμ : μ.HasTemperateGrowth] [hν : ν.HasTemperateGrowth] :
    (μ + ν).HasTemperateGrowth := by
  let l₁ : ℕ := μ.integrablePower
  let l₂ : ℕ := ν.integrablePower
  let N : ℕ := max l₁ l₂
  have hmeas_μ : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) μ :=
    (Continuous.rpow_const (by fun_prop) (fun x ↦ Or.inl (by positivity))).aestronglyMeasurable
  have hmeas_ν : AEStronglyMeasurable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) ν :=
    (Continuous.rpow_const (by fun_prop) (fun x ↦ Or.inl (by positivity))).aestronglyMeasurable
  have hint_μ : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) μ := by
    refine (Measure.integrable_pow_neg_integrablePower μ).mono' hmeas_μ
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hexp : -(N : ℝ) ≤ -(l₁ : ℝ) := neg_le_neg (Nat.cast_le.mpr (le_max_left l₁ l₂))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_exponent_le h1 hexp
  have hint_ν : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(N : ℝ))) ν := by
    refine (Measure.integrable_pow_neg_integrablePower ν).mono' hmeas_ν
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hexp : -(N : ℝ) ≤ -(l₂ : ℝ) := neg_le_neg (Nat.cast_le.mpr (le_max_right l₁ l₂))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_exponent_le h1 hexp
  exact ⟨⟨N, hint_μ.add_measure hint_ν⟩⟩

/-- `ℝ≥0`-scaling of a measure of temperate growth has temperate growth. -/
lemma hasTemperateGrowth_smul_nnreal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (c : ℝ≥0) (μ : Measure E) [hμ : μ.HasTemperateGrowth] :
    (c • μ).HasTemperateGrowth :=
  ⟨⟨μ.integrablePower, (Measure.integrable_pow_neg_integrablePower μ).smul_measure_nnreal⟩⟩

lemma ae_cone_add {m : ℕ} {μ ν : Measure (SpacetimeN m)}
    (hμ : ∀ᵐ p ∂μ, ∀ j : Fin m, p j ∈ ClosedForwardCone4D)
    (hν : ∀ᵐ p ∂ν, ∀ j : Fin m, p j ∈ ClosedForwardCone4D) :
    ∀ᵐ p ∂(μ + ν), ∀ j : Fin m, p j ∈ ClosedForwardCone4D :=
  ae_add_measure_iff.mpr ⟨hμ, hν⟩

lemma ae_cone_smul_nnreal {m : ℕ} (c : ℝ≥0) {μ : Measure (SpacetimeN m)}
    (hμ : ∀ᵐ p ∂μ, ∀ j : Fin m, p j ∈ ClosedForwardCone4D) :
    ∀ᵐ p ∂(c • μ), ∀ j : Fin m, p j ∈ ClosedForwardCone4D :=
  Measure.ae_smul_measure hμ c

/-! ## Section 2. `SignedComplexConeKernel4D m` — Jordan–Hahn Quartet & Exact `ℂ`-Linear Closure -/

/-- **SIGNED / COMPLEX MULTI-POINT SPECTRAL CONE KERNEL (`SignedComplexConeKernel4D`, YM-2(a)):**
    Carries a Jordan–Hahn quartet `(μ_re_pos, μ_re_neg, μ_im_pos, μ_im_neg)` of `SigmaFinite`
    positive measures of temperate growth on `SpacetimeN m = (ℝ⁴)^m`, each supported a.e. in
    `(ClosedForwardCone4D)^m`, representing the signed/complex spectral measure
    `dν = (dμ_re_pos - dμ_re_neg) + i (dμ_im_pos - dμ_im_neg)`. -/
structure SignedComplexConeKernel4D (m : ℕ) where
  μ_re_pos : Measure (SpacetimeN m)
  μ_re_neg : Measure (SpacetimeN m)
  μ_im_pos : Measure (SpacetimeN m)
  μ_im_neg : Measure (SpacetimeN m)
  [hSigma_re_pos : SigmaFinite μ_re_pos]
  [hSigma_re_neg : SigmaFinite μ_re_neg]
  [hSigma_im_pos : SigmaFinite μ_im_pos]
  [hSigma_im_neg : SigmaFinite μ_im_neg]
  [hTemp_re_pos : μ_re_pos.HasTemperateGrowth]
  [hTemp_re_neg : μ_re_neg.HasTemperateGrowth]
  [hTemp_im_pos : μ_im_pos.HasTemperateGrowth]
  [hTemp_im_neg : μ_im_neg.HasTemperateGrowth]
  hCone_re_pos : ∀ᵐ p ∂μ_re_pos, ∀ j : Fin m, p j ∈ ClosedForwardCone4D
  hCone_re_neg : ∀ᵐ p ∂μ_re_neg, ∀ j : Fin m, p j ∈ ClosedForwardCone4D
  hCone_im_pos : ∀ᵐ p ∂μ_im_pos, ∀ j : Fin m, p j ∈ ClosedForwardCone4D
  hCone_im_neg : ∀ᵐ p ∂μ_im_neg, ∀ j : Fin m, p j ∈ ClosedForwardCone4D

attribute [instance]
  SignedComplexConeKernel4D.hSigma_re_pos
  SignedComplexConeKernel4D.hSigma_re_neg
  SignedComplexConeKernel4D.hSigma_im_pos
  SignedComplexConeKernel4D.hSigma_im_neg
  SignedComplexConeKernel4D.hTemp_re_pos
  SignedComplexConeKernel4D.hTemp_re_neg
  SignedComplexConeKernel4D.hTemp_im_pos
  SignedComplexConeKernel4D.hTemp_im_neg

/-- Positive real Jordan–Hahn component as a `TemperedConeKernel4D m`. -/
def SignedComplexConeKernel4D.rePosKernel {m : ℕ} (K : SignedComplexConeKernel4D m) :
    TemperedConeKernel4D m where
  μ := K.μ_re_pos
  hCone := K.hCone_re_pos

/-- Negative real Jordan–Hahn component as a `TemperedConeKernel4D m`. -/
def SignedComplexConeKernel4D.reNegKernel {m : ℕ} (K : SignedComplexConeKernel4D m) :
    TemperedConeKernel4D m where
  μ := K.μ_re_neg
  hCone := K.hCone_re_neg

/-- Positive imaginary Jordan–Hahn component as a `TemperedConeKernel4D m`. -/
def SignedComplexConeKernel4D.imPosKernel {m : ℕ} (K : SignedComplexConeKernel4D m) :
    TemperedConeKernel4D m where
  μ := K.μ_im_pos
  hCone := K.hCone_im_pos

/-- Negative imaginary Jordan–Hahn component as a `TemperedConeKernel4D m`. -/
def SignedComplexConeKernel4D.imNegKernel {m : ℕ} (K : SignedComplexConeKernel4D m) :
    TemperedConeKernel4D m where
  μ := K.μ_im_neg
  hCone := K.hCone_im_neg

/-- Laplace–Fourier forward-tube function
    `complexTubeFn ζ = (∫ e^{i p·ζ} dμ₁ - ∫ e^{i p·ζ} dμ₂) + i (∫ e^{i p·ζ} dμ₃ - ∫ e^{i p·ζ} dμ₄)`. -/
def SignedComplexConeKernel4D.complexTubeFn {m : ℕ} (K : SignedComplexConeKernel4D m)
    (ζ : Fin m → Fin 4 → ℂ) : ℂ :=
  (∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_re_pos -
   ∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_re_neg) +
  Complex.I *
  (∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_pos -
   ∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_neg)

lemma SignedComplexConeKernel4D.complexTubeFn_eq_components {m : ℕ}
    (K : SignedComplexConeKernel4D m) (ζ : Fin m → Fin 4 → ℂ) :
    K.complexTubeFn ζ =
      (K.rePosKernel.tubeFn ζ - K.reNegKernel.tubeFn ζ) +
      Complex.I * (K.imPosKernel.tubeFn ζ - K.imNegKernel.tubeFn ζ) := rfl

/-- Global `(m + 1)`-point Minkowski Wightman `TemperedDistribution` of `K`. -/
def SignedComplexConeKernel4D.wightman {m : ℕ} (K : SignedComplexConeKernel4D m) :
    TemperedDistribution (SpacetimeN (m + 1)) ℂ :=
  (K.rePosKernel.wightman - K.reNegKernel.wightman) +
  Complex.I • (K.imPosKernel.wightman - K.imNegKernel.wightman)

@[simp]
lemma SignedComplexConeKernel4D.wightman_apply {m : ℕ} (K : SignedComplexConeKernel4D m)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    K.wightman F =
      (∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p ∂K.μ_re_pos -
       ∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p ∂K.μ_re_neg) +
      Complex.I *
      (∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p ∂K.μ_im_pos -
       ∫ p : SpacetimeN m, diffMinkowskiFourierCLM m F p ∂K.μ_im_neg) := rfl

theorem SignedComplexConeKernel4D.wightman_shift {m : ℕ} (K : SignedComplexConeKernel4D m)
    (a : Spacetime4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    K.wightman (schwartzShiftN (m + 1) a F) = K.wightman F := by
  simp only [wightman_apply, diffMinkowskiFourierCLM_shift]

/-- Canonical embedding of a single positive `TemperedConeKernel4D m` as `(K.μ, 0, 0, 0)`. -/
def ofTemperedConeKernel {m : ℕ} (K : TemperedConeKernel4D m) :
    SignedComplexConeKernel4D m where
  μ_re_pos := K.μ
  μ_re_neg := 0
  μ_im_pos := 0
  μ_im_neg := 0
  hCone_re_pos := K.hCone
  hCone_re_neg := by simp
  hCone_im_pos := by simp
  hCone_im_neg := by simp

@[simp]
theorem ofTemperedConeKernel_complexTubeFn {m : ℕ} (K : TemperedConeKernel4D m)
    (ζ : Fin m → Fin 4 → ℂ) :
    (ofTemperedConeKernel K).complexTubeFn ζ = K.tubeFn ζ := by
  simp [SignedComplexConeKernel4D.complexTubeFn, ofTemperedConeKernel,
    TemperedConeKernel4D.tubeFn]

@[simp]
theorem ofTemperedConeKernel_wightman {m : ℕ} (K : TemperedConeKernel4D m) :
    (ofTemperedConeKernel K).wightman = K.wightman := by
  ext F
  simp [SignedComplexConeKernel4D.wightman_apply, ofTemperedConeKernel,
    TemperedConeKernel4D.wightman_apply]

instance instZeroSignedComplexConeKernel4D (m : ℕ) : Zero (SignedComplexConeKernel4D m) where
  zero :=
    { μ_re_pos := 0
      μ_re_neg := 0
      μ_im_pos := 0
      μ_im_neg := 0
      hCone_re_pos := by simp
      hCone_re_neg := by simp
      hCone_im_pos := by simp
      hCone_im_neg := by simp }

@[simp]
lemma zero_complexTubeFn {m : ℕ} (ζ : Fin m → Fin 4 → ℂ) :
    (0 : SignedComplexConeKernel4D m).complexTubeFn ζ = 0 := by
  change (∫ p, _ ∂(0 : Measure (SpacetimeN m)) - ∫ p, _ ∂(0 : Measure (SpacetimeN m))) +
    Complex.I * (∫ p, _ ∂(0 : Measure (SpacetimeN m)) - ∫ p, _ ∂(0 : Measure (SpacetimeN m))) = 0
  simp

@[simp]
lemma zero_wightman {m : ℕ} :
    (0 : SignedComplexConeKernel4D m).wightman = 0 := by
  ext F
  change (∫ p, _ ∂(0 : Measure (SpacetimeN m)) - ∫ p, _ ∂(0 : Measure (SpacetimeN m))) +
    Complex.I * (∫ p, _ ∂(0 : Measure (SpacetimeN m)) - ∫ p, _ ∂(0 : Measure (SpacetimeN m))) = 0
  simp

instance instAddSignedComplexConeKernel4D (m : ℕ) : Add (SignedComplexConeKernel4D m) where
  add K₁ K₂ :=
    { μ_re_pos := K₁.μ_re_pos + K₂.μ_re_pos
      μ_re_neg := K₁.μ_re_neg + K₂.μ_re_neg
      μ_im_pos := K₁.μ_im_pos + K₂.μ_im_pos
      μ_im_neg := K₁.μ_im_neg + K₂.μ_im_neg
      hTemp_re_pos := hasTemperateGrowth_add K₁.μ_re_pos K₂.μ_re_pos
      hTemp_re_neg := hasTemperateGrowth_add K₁.μ_re_neg K₂.μ_re_neg
      hTemp_im_pos := hasTemperateGrowth_add K₁.μ_im_pos K₂.μ_im_pos
      hTemp_im_neg := hasTemperateGrowth_add K₁.μ_im_neg K₂.μ_im_neg
      hCone_re_pos := ae_cone_add K₁.hCone_re_pos K₂.hCone_re_pos
      hCone_re_neg := ae_cone_add K₁.hCone_re_neg K₂.hCone_re_neg
      hCone_im_pos := ae_cone_add K₁.hCone_im_pos K₂.hCone_im_pos
      hCone_im_neg := ae_cone_add K₁.hCone_im_neg K₂.hCone_im_neg }

theorem add_complexTubeFn {m : ℕ} (K₁ K₂ : SignedComplexConeKernel4D m)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    (K₁ + K₂).complexTubeFn ζ = K₁.complexTubeFn ζ + K₂.complexTubeFn ζ := by
  have h1 := integral_add_measure (K₁.rePosKernel.integrable_tubeExp hζ)
    (K₂.rePosKernel.integrable_tubeExp hζ)
  have h2 := integral_add_measure (K₁.reNegKernel.integrable_tubeExp hζ)
    (K₂.reNegKernel.integrable_tubeExp hζ)
  have h3 := integral_add_measure (K₁.imPosKernel.integrable_tubeExp hζ)
    (K₂.imPosKernel.integrable_tubeExp hζ)
  have h4 := integral_add_measure (K₁.imNegKernel.integrable_tubeExp hζ)
    (K₂.imNegKernel.integrable_tubeExp hζ)
  dsimp [SignedComplexConeKernel4D.rePosKernel, SignedComplexConeKernel4D.reNegKernel,
    SignedComplexConeKernel4D.imPosKernel, SignedComplexConeKernel4D.imNegKernel] at h1 h2 h3 h4
  change (∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂(K₁.μ_re_pos + K₂.μ_re_pos) -
      ∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂(K₁.μ_re_neg + K₂.μ_re_neg)) +
    Complex.I *
      (∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂(K₁.μ_im_pos + K₂.μ_im_pos) -
       ∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂(K₁.μ_im_neg + K₂.μ_im_neg)) = _
  rw [h1, h2, h3, h4]
  unfold SignedComplexConeKernel4D.complexTubeFn
  ring

theorem add_wightman {m : ℕ} (K₁ K₂ : SignedComplexConeKernel4D m) :
    (K₁ + K₂).wightman = K₁.wightman + K₂.wightman := by
  ext F
  let G := diffMinkowskiFourierCLM m F
  have h1 := integral_add_measure (G.integrable (μ := K₁.μ_re_pos)) (G.integrable (μ := K₂.μ_re_pos))
  have h2 := integral_add_measure (G.integrable (μ := K₁.μ_re_neg)) (G.integrable (μ := K₂.μ_re_neg))
  have h3 := integral_add_measure (G.integrable (μ := K₁.μ_im_pos)) (G.integrable (μ := K₂.μ_im_pos))
  have h4 := integral_add_measure (G.integrable (μ := K₁.μ_im_neg)) (G.integrable (μ := K₂.μ_im_neg))
  change (∫ p, G p ∂(K₁.μ_re_pos + K₂.μ_re_pos) - ∫ p, G p ∂(K₁.μ_re_neg + K₂.μ_re_neg)) +
    Complex.I * (∫ p, G p ∂(K₁.μ_im_pos + K₂.μ_im_pos) - ∫ p, G p ∂(K₁.μ_im_neg + K₂.μ_im_neg)) =
    K₁.wightman F + K₂.wightman F
  rw [h1, h2, h3, h4, K₁.wightman_apply, K₂.wightman_apply]
  ring

instance instNegSignedComplexConeKernel4D (m : ℕ) : Neg (SignedComplexConeKernel4D m) where
  neg K :=
    { μ_re_pos := K.μ_re_neg
      μ_re_neg := K.μ_re_pos
      μ_im_pos := K.μ_im_neg
      μ_im_neg := K.μ_im_pos
      hCone_re_pos := K.hCone_re_neg
      hCone_re_neg := K.hCone_re_pos
      hCone_im_pos := K.hCone_im_neg
      hCone_im_neg := K.hCone_im_pos }

@[simp]
theorem neg_complexTubeFn {m : ℕ} (K : SignedComplexConeKernel4D m)
    (ζ : Fin m → Fin 4 → ℂ) :
    (-K).complexTubeFn ζ = -K.complexTubeFn ζ := by
  change (∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_re_neg -
      ∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_re_pos) +
    Complex.I *
      (∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_neg -
       ∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_pos) = _
  unfold SignedComplexConeKernel4D.complexTubeFn
  ring

@[simp]
theorem neg_wightman {m : ℕ} (K : SignedComplexConeKernel4D m) :
    (-K).wightman = -K.wightman := by
  ext F
  change (∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_re_neg -
      ∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_re_pos) +
    Complex.I *
      (∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_im_neg -
       ∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_im_pos) = -(K.wightman F)
  rw [K.wightman_apply]
  ring

instance instSubSignedComplexConeKernel4D (m : ℕ) : Sub (SignedComplexConeKernel4D m) where
  sub K₁ K₂ := K₁ + (-K₂)

theorem sub_complexTubeFn {m : ℕ} (K₁ K₂ : SignedComplexConeKernel4D m)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    (K₁ - K₂).complexTubeFn ζ = K₁.complexTubeFn ζ - K₂.complexTubeFn ζ := by
  change (K₁ + (-K₂)).complexTubeFn ζ = _
  rw [add_complexTubeFn K₁ (-K₂) hζ, neg_complexTubeFn, sub_eq_add_neg]

theorem sub_wightman {m : ℕ} (K₁ K₂ : SignedComplexConeKernel4D m) :
    (K₁ - K₂).wightman = K₁.wightman - K₂.wightman := by
  change (K₁ + (-K₂)).wightman = _
  rw [add_wightman, neg_wightman, sub_eq_add_neg]

/-- Multiplication of a Jordan–Hahn quartet by `Complex.I`:
    `i * ((A - B) + i (C - D)) = (D - C) + i (A - B)`. -/
def mulISignedConeKernel {m : ℕ} (K : SignedComplexConeKernel4D m) :
    SignedComplexConeKernel4D m where
  μ_re_pos := K.μ_im_neg
  μ_re_neg := K.μ_im_pos
  μ_im_pos := K.μ_re_pos
  μ_im_neg := K.μ_re_neg
  hCone_re_pos := K.hCone_im_neg
  hCone_re_neg := K.hCone_im_pos
  hCone_im_pos := K.hCone_re_pos
  hCone_im_neg := K.hCone_re_neg

@[simp]
lemma mulISignedConeKernel_complexTubeFn {m : ℕ} (K : SignedComplexConeKernel4D m)
    (ζ : Fin m → Fin 4 → ℂ) :
    (mulISignedConeKernel K).complexTubeFn ζ = Complex.I * K.complexTubeFn ζ := by
  unfold mulISignedConeKernel SignedComplexConeKernel4D.complexTubeFn
  dsimp only
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_pos -
    ∫ p, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ_im_neg) * hI2

@[simp]
lemma mulISignedConeKernel_wightman {m : ℕ} (K : SignedComplexConeKernel4D m) :
    (mulISignedConeKernel K).wightman = Complex.I • K.wightman := by
  ext F
  change (mulISignedConeKernel K).wightman F = Complex.I * K.wightman F
  simp only [SignedComplexConeKernel4D.wightman_apply, mulISignedConeKernel]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_im_pos -
    ∫ p, diffMinkowskiFourierCLM m F p ∂K.μ_im_neg) * hI2

/-- Nonnegative `ℝ≥0`-scaling of all four component measures. -/
def smulNNRealSignedConeKernel {m : ℕ} (c : ℝ≥0) (K : SignedComplexConeKernel4D m) :
    SignedComplexConeKernel4D m where
  μ_re_pos := c • K.μ_re_pos
  μ_re_neg := c • K.μ_re_neg
  μ_im_pos := c • K.μ_im_pos
  μ_im_neg := c • K.μ_im_neg
  hTemp_re_pos := hasTemperateGrowth_smul_nnreal c K.μ_re_pos
  hTemp_re_neg := hasTemperateGrowth_smul_nnreal c K.μ_re_neg
  hTemp_im_pos := hasTemperateGrowth_smul_nnreal c K.μ_im_pos
  hTemp_im_neg := hasTemperateGrowth_smul_nnreal c K.μ_im_neg
  hCone_re_pos := ae_cone_smul_nnreal c K.hCone_re_pos
  hCone_re_neg := ae_cone_smul_nnreal c K.hCone_re_neg
  hCone_im_pos := ae_cone_smul_nnreal c K.hCone_im_pos
  hCone_im_neg := ae_cone_smul_nnreal c K.hCone_im_neg

lemma smulNNRealSignedConeKernel_complexTubeFn {m : ℕ} (c : ℝ≥0)
    (K : SignedComplexConeKernel4D m) (ζ : Fin m → Fin 4 → ℂ) :
    (smulNNRealSignedConeKernel c K).complexTubeFn ζ = ((c : ℝ) : ℂ) * K.complexTubeFn ζ := by
  unfold smulNNRealSignedConeKernel SignedComplexConeKernel4D.complexTubeFn
  dsimp only
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  ring

lemma smulNNRealSignedConeKernel_wightman {m : ℕ} (c : ℝ≥0)
    (K : SignedComplexConeKernel4D m) :
    (smulNNRealSignedConeKernel c K).wightman = ((c : ℝ) : ℂ) • K.wightman := by
  ext F
  change (smulNNRealSignedConeKernel c K).wightman F = ((c : ℝ) : ℂ) * K.wightman F
  simp only [SignedComplexConeKernel4D.wightman_apply, smulNNRealSignedConeKernel,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  ring

/-- Signed real scalar multiplication `r • K` (`r ∈ ℝ`). -/
def smulRealSignedConeKernel {m : ℕ} (r : ℝ) (K : SignedComplexConeKernel4D m) :
    SignedComplexConeKernel4D m :=
  if 0 ≤ r then smulNNRealSignedConeKernel (Real.toNNReal r) K
  else smulNNRealSignedConeKernel (Real.toNNReal (-r)) (-K)

lemma smulRealSignedConeKernel_complexTubeFn {m : ℕ} (r : ℝ)
    (K : SignedComplexConeKernel4D m) (ζ : Fin m → Fin 4 → ℂ) :
    (smulRealSignedConeKernel r K).complexTubeFn ζ = (r : ℂ) * K.complexTubeFn ζ := by
  unfold smulRealSignedConeKernel
  split_ifs with hr
  · rw [smulNNRealSignedConeKernel_complexTubeFn, Real.coe_toNNReal r hr]
  · have hnr : 0 ≤ -r := by linarith
    rw [smulNNRealSignedConeKernel_complexTubeFn, Real.coe_toNNReal (-r) hnr, neg_complexTubeFn]
    push_cast
    ring

lemma smulRealSignedConeKernel_wightman {m : ℕ} (r : ℝ)
    (K : SignedComplexConeKernel4D m) :
    (smulRealSignedConeKernel r K).wightman = (r : ℂ) • K.wightman := by
  unfold smulRealSignedConeKernel
  split_ifs with hr
  · rw [smulNNRealSignedConeKernel_wightman, Real.coe_toNNReal r hr]
  · have hnr : 0 ≤ -r := by linarith
    rw [smulNNRealSignedConeKernel_wightman, Real.coe_toNNReal (-r) hnr, neg_wightman]
    ext F
    change ((-r : ℝ) : ℂ) * -(K.wightman F) = (r : ℂ) * K.wightman F
    push_cast
    ring

/-- Full complex scalar multiplication `α • K = α.re • K + i • (α.im • K)`. -/
instance instSMulComplexSignedComplexConeKernel4D (m : ℕ) :
    SMul ℂ (SignedComplexConeKernel4D m) where
  smul α K :=
    smulRealSignedConeKernel α.re K + mulISignedConeKernel (smulRealSignedConeKernel α.im K)

theorem smul_complexTubeFn {m : ℕ} (α : ℂ) (K : SignedComplexConeKernel4D m)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    (α • K).complexTubeFn ζ = α * K.complexTubeFn ζ := by
  change (smulRealSignedConeKernel α.re K +
    mulISignedConeKernel (smulRealSignedConeKernel α.im K)).complexTubeFn ζ = _
  rw [add_complexTubeFn _ _ hζ, smulRealSignedConeKernel_complexTubeFn,
    mulISignedConeKernel_complexTubeFn, smulRealSignedConeKernel_complexTubeFn]
  have hα : (α.re : ℂ) + Complex.I * (α.im : ℂ) = α := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  linear_combination K.complexTubeFn ζ * hα

theorem smul_wightman {m : ℕ} (α : ℂ) (K : SignedComplexConeKernel4D m) :
    (α • K).wightman = α • K.wightman := by
  ext F
  change (smulRealSignedConeKernel α.re K +
    mulISignedConeKernel (smulRealSignedConeKernel α.im K)).wightman F = α * K.wightman F
  rw [add_wightman]
  change (smulRealSignedConeKernel α.re K).wightman F +
    (mulISignedConeKernel (smulRealSignedConeKernel α.im K)).wightman F = _
  rw [smulRealSignedConeKernel_wightman, mulISignedConeKernel_wightman,
    smulRealSignedConeKernel_wightman]
  change (α.re : ℂ) * K.wightman F + Complex.I * ((α.im : ℂ) * K.wightman F) = α * K.wightman F
  have hα : (α.re : ℂ) + Complex.I * (α.im : ℂ) = α := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  linear_combination K.wightman F * hα

/-- **EXACT `ℂ`-LINEAR COMBINATION CLOSURE OF `SignedComplexConeKernel4D`
    (`signedComplexConeKernel_linear_comb`, YM-2(a)):**
    For ALL `m : ℕ`, `α β : ℂ`, and `K₁ K₂ : SignedComplexConeKernel4D m`:
    1. `(α • K₁ + β • K₂).complexTubeFn ζ = α * K₁.complexTubeFn ζ + β * K₂.complexTubeFn ζ`
       for every `ζ ∈ ForwardTubeSet m`;
    2. `(α • K₁ + β • K₂).wightman = α • K₁.wightman + β • K₂.wightman` globally in
       `TemperedDistribution (SpacetimeN (m + 1)) ℂ`. -/
theorem signedComplexConeKernel_linear_comb {m : ℕ} (α β : ℂ)
    (K₁ K₂ : SignedComplexConeKernel4D m) :
    (∀ {ζ : Fin m → Fin 4 → ℂ}, ζ ∈ ForwardTubeSet m →
      (α • K₁ + β • K₂).complexTubeFn ζ =
        α * K₁.complexTubeFn ζ + β * K₂.complexTubeFn ζ) ∧
    (α • K₁ + β • K₂).wightman = α • K₁.wightman + β • K₂.wightman :=
  ⟨fun hζ ↦ by rw [add_complexTubeFn _ _ hζ, smul_complexTubeFn α K₁ hζ, smul_complexTubeFn β K₂ hζ],
   by rw [add_wightman, smul_wightman, smul_wightman]⟩

/-! ## Section 3. Point-Mass Kernels & Explicit Separation from `TemperedConeKernel4D` (`m = 0` & `m ≥ 2`) -/

/-- Positive Dirac spectral kernel `δ_p` at `p ∈ (ClosedForwardCone4D)^m`. -/
def diracConeKernel (m : ℕ) (p : SpacetimeN m)
    (hp : ∀ j : Fin m, p j ∈ ClosedForwardCone4D) : TemperedConeKernel4D m where
  μ := Measure.dirac p
  hCone := by
    rw [ae_dirac_eq]
    exact hp

@[simp]
lemma diracConeKernel_tubeFn (m : ℕ) (p : SpacetimeN m)
    (hp : ∀ j : Fin m, p j ∈ ClosedForwardCone4D) (ζ : Fin m → Fin 4 → ℂ) :
    (diracConeKernel m p hp).tubeFn ζ = Complex.exp (tubePhaseCLM m p ζ) := by
  unfold TemperedConeKernel4D.tubeFn diracConeKernel
  dsimp only
  exact integral_dirac _ p

/-- Signed/complex Dirac spectral kernel `δ_p` embedded into `SignedComplexConeKernel4D m`. -/
def diracSignedConeKernel (m : ℕ) (p : SpacetimeN m)
    (hp : ∀ j : Fin m, p j ∈ ClosedForwardCone4D) : SignedComplexConeKernel4D m :=
  ofTemperedConeKernel (diracConeKernel m p hp)

@[simp]
lemma diracSignedConeKernel_complexTubeFn (m : ℕ) (p : SpacetimeN m)
    (hp : ∀ j : Fin m, p j ∈ ClosedForwardCone4D) (ζ : Fin m → Fin 4 → ℂ) :
    (diracSignedConeKernel m p hp).complexTubeFn ζ = Complex.exp (tubePhaseCLM m p ζ) := by
  rw [diracSignedConeKernel, ofTemperedConeKernel_complexTubeFn, diracConeKernel_tubeFn]

/-- Order-`0` signed/complex cone kernel representing ANY complex constant `c ∈ ℂ`. -/
def constSignedConeKernel0 (c : ℂ) : SignedComplexConeKernel4D 0 :=
  c • diracSignedConeKernel 0 0 (fun j ↦ j.elim0)

@[simp]
theorem constSignedConeKernel0_complexTubeFn (c : ℂ) (ζ : Fin 0 → Fin 4 → ℂ) :
    (constSignedConeKernel0 c).complexTubeFn ζ = c := by
  have hζ : ζ ∈ ForwardTubeSet 0 := fun j ↦ j.elim0
  rw [constSignedConeKernel0, smul_complexTubeFn c _ hζ, diracSignedConeKernel_complexTubeFn]
  have h0 : tubePhaseCLM 0 0 ζ = 0 := by simp [tubePhaseCLM]
  rw [h0, Complex.exp_zero, mul_one]

/-- No positive `TemperedConeKernel4D 0` can represent `GroundedScheduleBundleEmpty4D.tiltS 1`. -/
theorem tiltS_one_not_temperedConeKernel0 :
    ¬ ∃ K₀ : TemperedConeKernel4D 0, ∀ F : OffDiagSchwartzSubmodule 1,
      tiltS 1 F = ∫ x : SpacetimeN 1, F.1 x * K₀.tubeFn (wickDiff 0 x) := by
  rintro ⟨K₀, hK₀⟩
  obtain ⟨F, hF⟩ := exists_positive_integral_offDiagTest 1
  have h := hK₀ F
  simp only [GroundedScheduleBundleEmpty4D.tubeFn_zero_eq, integral_mul_const] at h
  rw [tiltS_apply, tiltWeight_one] at h
  have hc : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  rw [hc, mul_comm (∫ x : SpacetimeN 1, F.1 x)] at h
  have hre := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  have hκ : 0 ≤ K₀.μ.real Set.univ := measureReal_nonneg
  have hprod : 0 ≤ K₀.μ.real Set.univ * (∫ x : SpacetimeN 1, F.1 x).re := mul_nonneg hκ hF.le
  linarith

/-- **ORDER `m = 0` COMPLEX REPRESENTATION & `§50` `tiltS 1` SEPARATION
    (`one_point_complex_representation_and_tiltS_separation`, YM-2(a)):**
    1. Every `c ∈ ℂ` is represented by `constSignedConeKernel0 c : SignedComplexConeKernel4D 0`
       (`∫ F * complexTubeFn = c * ∫ F` for all `F : OffDiagSchwartzSubmodule 1`);
    2. In particular, `constSignedConeKernel0 (-(1 / 2))` represents `tiltS 1` identically;
    3. By contrast, NO `TemperedConeKernel4D 0` can represent `tiltS 1`! -/
theorem one_point_complex_representation_and_tiltS_separation :
    (∀ (c : ℂ) (F : OffDiagSchwartzSubmodule 1),
      ∫ x : SpacetimeN 1, F.1 x * (constSignedConeKernel0 c).complexTubeFn (wickDiff 0 x) =
        c * ∫ x : SpacetimeN 1, F.1 x) ∧
    (∀ F : OffDiagSchwartzSubmodule 1,
      tiltS 1 F =
        ∫ x : SpacetimeN 1,
          F.1 x * (constSignedConeKernel0 (-(1 / 2))).complexTubeFn (wickDiff 0 x)) ∧
    (¬ ∃ K₀ : TemperedConeKernel4D 0, ∀ F : OffDiagSchwartzSubmodule 1,
      tiltS 1 F = ∫ x : SpacetimeN 1, F.1 x * K₀.tubeFn (wickDiff 0 x)) := by
  refine ⟨fun c F ↦ ?_, fun F ↦ ?_, tiltS_one_not_temperedConeKernel0⟩
  · simp only [constSignedConeKernel0_complexTubeFn, integral_mul_const]
    exact mul_comm _ _
  · rw [tiltS_apply, tiltWeight_one]
    simp only [constSignedConeKernel0_complexTubeFn, integral_mul_const]
    exact mul_comm _ _

/-- Purely imaginary forward-tube configuration `ζ_j = i y_j`. -/
def pureImagTube (m : ℕ) (y : Fin m → Spacetime4) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ Complex.I * (y j μ : ℂ)

/-- Real-shifted forward-tube configuration `ζ_j = x_j + i y_j`. -/
def shiftRealTube (m : ℕ) (x y : Fin m → Spacetime4) : Fin m → Fin 4 → ℂ :=
  fun j μ ↦ (x j μ : ℂ) + Complex.I * (y j μ : ℂ)

@[simp]
lemma imVec4_pureImagTube (m : ℕ) (y : Fin m → Spacetime4) (j : Fin m) :
    imVec4 (pureImagTube m y j) = y j := by
  ext μ
  simp [imVec4, pureImagTube]

@[simp]
lemma imVec4_shiftRealTube (m : ℕ) (x y : Fin m → Spacetime4) (j : Fin m) :
    imVec4 (shiftRealTube m x y j) = y j := by
  ext μ
  simp [imVec4, shiftRealTube]

lemma pureImagTube_mem_forwardTubeSet {m : ℕ} {y : Fin m → Spacetime4}
    (hy : ∀ j : Fin m, y j ∈ ForwardCone4D) :
    pureImagTube m y ∈ ForwardTubeSet m := by
  intro j
  rw [imVec4_pureImagTube]
  exact hy j

lemma shiftRealTube_mem_forwardTubeSet {m : ℕ} (x : Fin m → Spacetime4)
    {y : Fin m → Spacetime4} (hy : ∀ j : Fin m, y j ∈ ForwardCone4D) :
    shiftRealTube m x y ∈ ForwardTubeSet m := by
  intro j
  rw [imVec4_shiftRealTube]
  exact hy j

lemma tubePhaseCLM_pureImagTube (m : ℕ) (p : SpacetimeN m) (y : Fin m → Spacetime4) :
    tubePhaseCLM m p (pureImagTube m y) =
      -(((∑ j : Fin m, minkowskiInner4 (p j) (y j)) : ℝ) : ℂ) := by
  change Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (pureImagTube m y j) = _
  have hterm : ∀ j : Fin m,
      complexMinkowskiInner4 (p j) (pureImagTube m y j) =
        Complex.I * (minkowskiInner4 (p j) (y j) : ℂ) := by
    intro j
    unfold complexMinkowskiInner4 pureImagTube minkowskiInner4
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (∑ j : Fin m, (minkowskiInner4 (p j) (y j) : ℂ)) * hI2

lemma tubePhaseCLM_shiftRealTube (m : ℕ) (p : SpacetimeN m) (x y : Fin m → Spacetime4) :
    tubePhaseCLM m p (shiftRealTube m x y) =
      Complex.I * (((∑ j : Fin m, minkowskiInner4 (p j) (x j)) : ℝ) : ℂ) -
        (((∑ j : Fin m, minkowskiInner4 (p j) (y j)) : ℝ) : ℂ) := by
  change Complex.I * ∑ j : Fin m, complexMinkowskiInner4 (p j) (shiftRealTube m x y j) = _
  have hterm : ∀ j : Fin m,
      complexMinkowskiInner4 (p j) (shiftRealTube m x y j) =
        (minkowskiInner4 (p j) (x j) : ℂ) + Complex.I * (minkowskiInner4 (p j) (y j) : ℂ) := by
    intro j
    unfold complexMinkowskiInner4 shiftRealTube minkowskiInner4
    push_cast
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (∑ j : Fin m, (minkowskiInner4 (p j) (y j) : ℂ)) * hI2

/-- **POSITIVE-MEASURE FORWARD-TUBE POSITIVITY & MAXIMUM-MODULUS BOUND
    (`temperedConeKernel_norm_le_pureImag_re`):**
    For EVERY positive `K_pos : TemperedConeKernel4D m`, `x : Fin m → Spacetime4`, and
    `y : Fin m → Spacetime4` with `∀ j, y j ∈ ForwardCone4D`:
    1. `0 ≤ (K_pos.tubeFn (pureImagTube m y)).re`;
    2. `‖K_pos.tubeFn (shiftRealTube m x y)‖ ≤ (K_pos.tubeFn (pureImagTube m y)).re`! -/
theorem temperedConeKernel_norm_le_pureImag_re {m : ℕ} (K_pos : TemperedConeKernel4D m)
    (x : Fin m → Spacetime4) {y : Fin m → Spacetime4}
    (hy : ∀ j : Fin m, y j ∈ ForwardCone4D) :
    0 ≤ (K_pos.tubeFn (pureImagTube m y)).re ∧
    ‖K_pos.tubeFn (shiftRealTube m x y)‖ ≤ (K_pos.tubeFn (pureImagTube m y)).re := by
  have hpure_mem : pureImagTube m y ∈ ForwardTubeSet m := pureImagTube_mem_forwardTubeSet hy
  have hint_pure := K_pos.integrable_tubeExp hpure_mem
  let g : SpacetimeN m → ℝ :=
    fun p ↦ Real.exp (-∑ j : Fin m, minkowskiInner4 (p j) (y j))
  have hpt_pure : ∀ p : SpacetimeN m,
      Complex.exp (tubePhaseCLM m p (pureImagTube m y)) = ((g p : ℝ) : ℂ) := by
    intro p
    rw [tubePhaseCLM_pureImagTube, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have hg_int : Integrable g K_pos.μ := by
    have h := Complex.reCLM.integrable_comp hint_pure
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hpt_pure p, Complex.ofReal_re]
  have hre_eq : (K_pos.tubeFn (pureImagTube m y)).re = ∫ p : SpacetimeN m, g p ∂K_pos.μ := by
    unfold TemperedConeKernel4D.tubeFn
    simp_rw [hpt_pure]
    have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hg_int)
    simpa using h.symm
  have hre_nn : 0 ≤ (K_pos.tubeFn (pureImagTube m y)).re := by
    rw [hre_eq]
    exact integral_nonneg fun p ↦ (Real.exp_pos _).le
  refine ⟨hre_nn, ?_⟩
  rw [hre_eq]
  unfold TemperedConeKernel4D.tubeFn
  calc ‖∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p (shiftRealTube m x y)) ∂K_pos.μ‖
      ≤ ∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p (shiftRealTube m x y))‖ ∂K_pos.μ :=
        norm_integral_le_integral_norm _
    _ = ∫ p : SpacetimeN m, g p ∂K_pos.μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [norm_cexp_tubePhaseCLM]
        dsimp [g]
        simp only [imVec4_shiftRealTube]

/-- Signed two-momentum interference kernel `δ_{p₁} - δ_{p₂} : SignedComplexConeKernel4D m`. -/
def signedInterferenceKernel (m : ℕ) (p₁ p₂ : SpacetimeN m)
    (hp₁ : ∀ j : Fin m, p₁ j ∈ ClosedForwardCone4D)
    (hp₂ : ∀ j : Fin m, p₂ j ∈ ClosedForwardCone4D) :
    SignedComplexConeKernel4D m :=
  diracSignedConeKernel m p₁ hp₁ - diracSignedConeKernel m p₂ hp₂

@[simp]
theorem signedInterferenceKernel_complexTubeFn (m : ℕ) (p₁ p₂ : SpacetimeN m)
    (hp₁ : ∀ j : Fin m, p₁ j ∈ ClosedForwardCone4D)
    (hp₂ : ∀ j : Fin m, p₂ j ∈ ClosedForwardCone4D)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    (signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn ζ =
      Complex.exp (tubePhaseCLM m p₁ ζ) - Complex.exp (tubePhaseCLM m p₂ ζ) := by
  rw [signedInterferenceKernel, sub_complexTubeFn _ _ hζ,
    diracSignedConeKernel_complexTubeFn, diracSignedConeKernel_complexTubeFn]

/-- **UNIVERSAL MULTI-POINT INTERFERENCE SEPARATION FROM `TemperedConeKernel4D`
    (`signed_interference_not_temperedConeKernel`, YM-2(a)):**
    For EVERY order `m : ℕ` (in particular EVERY multi-point order `m ≥ 2`) and EVERY pair of
    distinct cone momenta `p₁ ≠ p₂` in `(ClosedForwardCone4D)^m`, the signed interference kernel
    `e^{i p₁ · ζ} - e^{i p₂ · ζ}` in `SignedComplexConeKernel4D m` CANNOT be represented on
    `ForwardTubeSet m` by ANY single positive measure `TemperedConeKernel4D m`! -/
theorem signed_interference_not_temperedConeKernel {m : ℕ}
    {p₁ p₂ : SpacetimeN m}
    (hp₁ : ∀ j : Fin m, p₁ j ∈ ClosedForwardCone4D)
    (hp₂ : ∀ j : Fin m, p₂ j ∈ ClosedForwardCone4D)
    (hne : p₁ ≠ p₂) :
    ¬ ∃ K_pos : TemperedConeKernel4D m, ∀ ζ ∈ ForwardTubeSet m,
      K_pos.tubeFn ζ = (signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn ζ := by
  rintro ⟨K_pos, hK⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  obtain ⟨μ₀, hμ₀⟩ := Function.ne_iff.mp hj₀
  let d : ℝ := p₁ j₀ μ₀ - p₂ j₀ μ₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hμ₀
  let s : ℝ := if μ₀ = 0 then 1 else -1
  let v₀ : Spacetime4 := fun μ ↦ if μ = μ₀ then s * (Real.pi / d) else 0
  let x : Fin m → Spacetime4 := fun j ↦ if j = j₀ then v₀ else 0
  let y : Fin m → Spacetime4 := fun _ ↦ ![1, 0, 0, 0]
  have hy : ∀ j : Fin m, y j ∈ ForwardCone4D := by
    intro _
    refine ⟨by simp [y], ?_⟩
    simp [y, minkowskiSq4]
  have hinner_v₀ : ∀ u : Spacetime4, minkowskiInner4 u v₀ = u μ₀ * (Real.pi / d) := by
    intro u
    unfold minkowskiInner4
    fin_cases μ₀ <;> simp [v₀, s]
  have hsum_x : ∀ p : SpacetimeN m,
      (∑ j : Fin m, minkowskiInner4 (p j) (x j)) = p j₀ μ₀ * (Real.pi / d) := by
    intro p
    have hterm : ∀ j : Fin m,
        minkowskiInner4 (p j) (x j) = if j = j₀ then p j₀ μ₀ * (Real.pi / d) else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp [x, hinner_v₀]
      · have hz : minkowskiInner4 (p j) 0 = 0 := by unfold minkowskiInner4; simp
        simp [x, hj, hz]
    simp_rw [hterm]
    simp
  let θ₂ : ℝ := ∑ j : Fin m, minkowskiInner4 (p₂ j) (x j)
  have hθ₁ : (∑ j : Fin m, minkowskiInner4 (p₁ j) (x j)) = θ₂ + Real.pi := by
    dsimp [θ₂]
    rw [hsum_x p₁, hsum_x p₂]
    have hdiff : p₁ j₀ μ₀ * (Real.pi / d) - p₂ j₀ μ₀ * (Real.pi / d) = Real.pi := by
      calc p₁ j₀ μ₀ * (Real.pi / d) - p₂ j₀ μ₀ * (Real.pi / d)
          = d * (Real.pi / d) := by dsimp [d]; ring
        _ = Real.pi := mul_div_cancel₀ Real.pi hd
    linarith
  let a₁ : ℝ := ∑ j : Fin m, minkowskiInner4 (p₁ j) (y j)
  let a₂ : ℝ := ∑ j : Fin m, minkowskiInner4 (p₂ j) (y j)
  have hmem_pure := pureImagTube_mem_forwardTubeSet hy
  have hmem_shift := shiftRealTube_mem_forwardTubeSet x hy
  have hbound := (temperedConeKernel_norm_le_pureImag_re K_pos x hy).2
  rw [hK _ hmem_shift, hK _ hmem_pure,
    signedInterferenceKernel_complexTubeFn m p₁ p₂ hp₁ hp₂ hmem_shift,
    signedInterferenceKernel_complexTubeFn m p₁ p₂ hp₁ hp₂ hmem_pure] at hbound
  have hpure_val :
      (Complex.exp (tubePhaseCLM m p₁ (pureImagTube m y)) -
        Complex.exp (tubePhaseCLM m p₂ (pureImagTube m y))).re =
      Real.exp (-a₁) - Real.exp (-a₂) := by
    rw [tubePhaseCLM_pureImagTube, tubePhaseCLM_pureImagTube]
    change (Complex.exp (-((a₁ : ℝ) : ℂ)) - Complex.exp (-((a₂ : ℝ) : ℂ))).re = _
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  have hshift_val :
      Complex.exp (tubePhaseCLM m p₁ (shiftRealTube m x y)) -
        Complex.exp (tubePhaseCLM m p₂ (shiftRealTube m x y)) =
      -(Complex.exp (Complex.I * (θ₂ : ℂ)) * (((Real.exp (-a₁) + Real.exp (-a₂)) : ℝ) : ℂ)) := by
    rw [tubePhaseCLM_shiftRealTube, tubePhaseCLM_shiftRealTube, hθ₁]
    change Complex.exp (Complex.I * (((θ₂ + Real.pi) : ℝ) : ℂ) - (a₁ : ℂ)) -
      Complex.exp (Complex.I * (θ₂ : ℂ) - (a₂ : ℂ)) = _
    have hexp1 : Complex.exp (Complex.I * (((θ₂ + Real.pi) : ℝ) : ℂ) - (a₁ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) * Complex.exp ((Real.pi : ℂ) * Complex.I) *
          ((Real.exp (-a₁) : ℝ) : ℂ) := by
      have harg : Complex.I * (((θ₂ + Real.pi) : ℝ) : ℂ) - (a₁ : ℂ) =
          (Complex.I * (θ₂ : ℂ) + (Real.pi : ℂ) * Complex.I) + ((-a₁ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
    have hexp2 : Complex.exp (Complex.I * (θ₂ : ℂ) - (a₂ : ℂ)) =
        Complex.exp (Complex.I * (θ₂ : ℂ)) * ((Real.exp (-a₂) : ℝ) : ℂ) := by
      have harg : Complex.I * (θ₂ : ℂ) - (a₂ : ℂ) =
          Complex.I * (θ₂ : ℂ) + ((-a₂ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
    rw [hexp1, hexp2, Complex.exp_pi_mul_I]
    push_cast
    ring
  have hnorm_shift :
      ‖Complex.exp (tubePhaseCLM m p₁ (shiftRealTube m x y)) -
        Complex.exp (tubePhaseCLM m p₂ (shiftRealTube m x y))‖ =
      Real.exp (-a₁) + Real.exp (-a₂) := by
    rw [hshift_val, norm_neg, norm_mul, mul_comm Complex.I (θ₂ : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rw [hnorm_shift, hpure_val] at hbound
  linarith [Real.exp_pos (-a₂)]

/-- **EXPLICIT `m ≥ 2` MASS-SHELL INTERFERENCE WITH NEGATIVE SPECTRAL WEIGHT
    (`multiPoint_interference_neg_real_part`, YM-2(a)):**
    For EVERY `m ≥ 2` and `Δ > 0`, on `(PositiveMassShell4D Δ)^m` at `p₁ = fun _ ↦ ![2 * Δ, 0, 0, 0]`
    and `p₂ = fun _ ↦ ![Δ, 0, 0, 0]`, `signedInterferenceKernel` takes the strictly negative real
    value `Real.exp (-2 * m * Δ) - Real.exp (-m * Δ) < 0` on the imaginary time axis
    `pureImagTube m (fun _ ↦ ![1, 0, 0, 0]) ∈ ForwardTubeSet m`, refuting `0 ≤ (K_pos.tubeFn _).re`! -/
theorem multiPoint_interference_neg_real_part {m : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ) :
    let p₁ : SpacetimeN m := fun _ ↦ ![2 * Δ, 0, 0, 0]
    let p₂ : SpacetimeN m := fun _ ↦ ![Δ, 0, 0, 0]
    have hp₁ : ∀ j : Fin m, p₁ j ∈ ClosedForwardCone4D := fun _ ↦
      ⟨by dsimp [p₁]; linarith, by unfold minkowskiSq4; dsimp [p₁]; nlinarith [sq_pos_of_pos hΔ]⟩
    have hp₂ : ∀ j : Fin m, p₂ j ∈ ClosedForwardCone4D := fun _ ↦
      ⟨by dsimp [p₂]; linarith, by unfold minkowskiSq4; dsimp [p₂]; nlinarith [sq_pos_of_pos hΔ]⟩
    let y : Fin m → Spacetime4 := fun _ ↦ ![1, 0, 0, 0]
    (∀ j : Fin m, p₁ j ∈ PositiveMassShell4D Δ ∧ p₂ j ∈ PositiveMassShell4D Δ) ∧
    ((signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn (pureImagTube m y)).re =
      Real.exp (-(2 * (m : ℝ) * Δ)) - Real.exp (-((m : ℝ) * Δ)) ∧
    ((signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn (pureImagTube m y)).re < 0 ∧
    ¬ ∃ K_pos : TemperedConeKernel4D m, ∀ ζ ∈ ForwardTubeSet m,
      K_pos.tubeFn ζ = (signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn ζ := by
  intro p₁ p₂ hp₁ hp₂ y
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hshell : ∀ j : Fin m, p₁ j ∈ PositiveMassShell4D Δ ∧ p₂ j ∈ PositiveMassShell4D Δ := by
    intro _
    refine ⟨⟨by dsimp [p₁]; positivity, ?_⟩, ⟨by dsimp [p₂]; positivity, ?_⟩⟩
    · unfold minkowskiSq4; dsimp [p₁]; nlinarith [sq_pos_of_pos hΔ]
    · unfold minkowskiSq4; dsimp [p₂]; nlinarith
  have hy : ∀ j : Fin m, y j ∈ ForwardCone4D := by
    intro _
    refine ⟨by simp [y], ?_⟩
    simp [y, minkowskiSq4]
  have hmem := pureImagTube_mem_forwardTubeSet hy
  have hval : ((signedInterferenceKernel m p₁ p₂ hp₁ hp₂).complexTubeFn (pureImagTube m y)).re =
      Real.exp (-(2 * (m : ℝ) * Δ)) - Real.exp (-((m : ℝ) * Δ)) := by
    rw [signedInterferenceKernel_complexTubeFn m p₁ p₂ hp₁ hp₂ hmem,
      tubePhaseCLM_pureImagTube, tubePhaseCLM_pureImagTube]
    have hs1 : (∑ j : Fin m, minkowskiInner4 (p₁ j) (y j)) = 2 * (m : ℝ) * Δ := by
      have ht : ∀ j : Fin m, minkowskiInner4 (p₁ j) (y j) = 2 * Δ := by
        intro _; unfold minkowskiInner4; simp [p₁, y]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hs2 : (∑ j : Fin m, minkowskiInner4 (p₂ j) (y j)) = (m : ℝ) * Δ := by
      have ht : ∀ j : Fin m, minkowskiInner4 (p₂ j) (y j) = Δ := by
        intro _; unfold minkowskiInner4; simp [p₂, y]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re]
  have hlt : Real.exp (-(2 * (m : ℝ) * Δ)) - Real.exp (-((m : ℝ) * Δ)) < 0 := by
    have hexp_lt : Real.exp (-(2 * (m : ℝ) * Δ)) < Real.exp (-((m : ℝ) * Δ)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hne : p₁ ≠ p₂ := by
    intro heq
    have h0 := congrFun (congrFun heq ⟨0, hm_pos⟩) 0
    dsimp [p₁, p₂] at h0
    linarith
  exact ⟨hshell, hval, hval ▸ hlt, signed_interference_not_temperedConeKernel hp₁ hp₂ hne⟩

/-! ## Section 4. Forward-Tube Holomorphy, Minkowski Boundary Limit, & Mass-Shell Contraction -/

/-- Joint forward-tube holomorphy of `SignedComplexConeKernel4D.complexTubeFn`. -/
theorem SignedComplexConeKernel4D.complexTubeFn_differentiableOn {m : ℕ}
    (K : SignedComplexConeKernel4D m) :
    DifferentiableOn ℂ K.complexTubeFn (ForwardTubeSet m) := by
  have h1 := K.rePosKernel.tubeFn_differentiableOn.sub K.reNegKernel.tubeFn_differentiableOn
  have h2 := (K.imPosKernel.tubeFn_differentiableOn.sub
    K.imNegKernel.tubeFn_differentiableOn).const_mul Complex.I
  exact h1.add h2

/-- **COORDINATE-WISE FORWARD-TUBE HOLOMORPHY (`SignedComplexConeKernel4D.complexTubeFn_holo`, YM-2(a)):**
    Matches `GroundedYangMills4DCore.hTube_holo` directly. -/
theorem SignedComplexConeKernel4D.complexTubeFn_holo {m : ℕ}
    (K : SignedComplexConeKernel4D m)
    (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ)
    (hζ₀ : ∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ K.complexTubeFn (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀) := by
  have h1 := (K.rePosKernel.tubeFn_holo j₀ μ₀ ζ₀ hζ₀).sub (K.reNegKernel.tubeFn_holo j₀ μ₀ ζ₀ hζ₀)
  have h2 := ((K.imPosKernel.tubeFn_holo j₀ μ₀ ζ₀ hζ₀).sub
    (K.imNegKernel.tubeFn_holo j₀ μ₀ ζ₀ hζ₀)).const_mul Complex.I
  exact h1.add h2

/-- Integrability of `x ↦ F x * K.tubeFn (minkowskiTubeDiff m η ε x)` for every `ε > 0`. -/
lemma integrable_schwartz_mul_tubeFn {m : ℕ} (K : TemperedConeKernel4D m)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * K.tubeFn (minkowskiTubeDiff m η ε x)) volume := by
  have hmem : ∀ x : SpacetimeN (m + 1), minkowskiTubeDiff m η ε x ∈ ForwardTubeSet m := by
    intro x j
    have him : imVec4 (minkowskiTubeDiff m η ε x j) = ε • η := by
      ext μ; simp [imVec4, minkowskiTubeDiff]
    rw [him]
    refine ⟨mul_pos hε hη.1, ?_⟩
    have hsq : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by
      unfold minkowskiSq4; simp; ring
    rw [hsq]
    exact mul_pos (sq_pos_of_pos hε) hη.2
  have hcont_diff : Continuous (minkowskiTubeDiff m η ε) := by
    unfold minkowskiTubeDiff
    fun_prop
  have hcont_T : Continuous (fun x : SpacetimeN (m + 1) ↦ K.tubeFn (minkowskiTubeDiff m η ε x)) :=
    K.tubeFn_differentiableOn.continuousOn.comp_continuous hcont_diff hmem
  let c : ℝ := ε * coneGap4D η
  have hc_pos : 0 < c := mul_pos hε (coneGap4D_pos hη)
  have hdom_int : Integrable (fun p : SpacetimeN m ↦ Real.exp (-c * ∑ j : Fin m, p j 0)) K.μ := by
    simpa using K.integrable_pow_exp_neg hc_pos 0
  let M : ℝ := ∫ p : SpacetimeN m, Real.exp (-c * ∑ j : Fin m, p j 0) ∂K.μ
  have hbdd : ∀ x : SpacetimeN (m + 1), ‖K.tubeFn (minkowskiTubeDiff m η ε x)‖ ≤ M := by
    intro x
    unfold TemperedConeKernel4D.tubeFn
    calc ‖∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p (minkowskiTubeDiff m η ε x)) ∂K.μ‖
        ≤ ∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p (minkowskiTubeDiff m η ε x))‖ ∂K.μ :=
          norm_integral_le_integral_norm _
      _ ≤ M := by
          refine integral_mono_ae (K.integrable_tubeExp (hmem x)).norm hdom_int ?_
          filter_upwards [K.hCone] with p hp
          rw [norm_cexp_tubePhaseCLM]
          refine Real.exp_le_exp.mpr ?_
          rw [neg_mul]
          refine neg_le_neg ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have him : imVec4 (minkowskiTubeDiff m η ε x j) = ε • η := by
            ext μ; simp [imVec4, minkowskiTubeDiff]
          have hlin : minkowskiInner4 (p j) (ε • η) = ε * minkowskiInner4 (p j) η := by
            unfold minkowskiInner4; simp; ring
          rw [him, hlin]
          dsimp [c]
          calc (ε * coneGap4D η) * p j 0 = ε * (coneGap4D η * p j 0) := by ring
            _ ≤ ε * minkowskiInner4 (p j) η :=
                mul_le_mul_of_nonneg_left (minkowskiInner4_ge_cone_gap (hp j) hη) hε.le
  exact ((F.integrable (μ := volume)).bdd_mul hcont_T.aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **MINKOWSKI BOUNDARY `TemperedDistribution` LIMIT
    (`SignedComplexConeKernel4D.tube_wightman_boundary`, YM-2(a)):**
    Along EVERY direction `η ∈ ForwardCone4D`, the forward-tube pairing of `K.complexTubeFn`
    converges as `ε → 0⁺` to `K.wightman F`! -/
theorem SignedComplexConeKernel4D.tube_wightman_boundary {m : ℕ}
    (K : SignedComplexConeKernel4D m)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * K.complexTubeFn (minkowskiTubeDiff m η ε x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (K.wightman F)) := by
  have ht1 := K.rePosKernel.tube_wightman_boundary η hη F
  have ht2 := K.reNegKernel.tube_wightman_boundary η hη F
  have ht3 := K.imPosKernel.tube_wightman_boundary η hη F
  have ht4 := K.imNegKernel.tube_wightman_boundary η hη F
  have hcomb := (ht1.sub ht2).add ((ht3.sub ht4).const_mul Complex.I)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let f₁ : SpacetimeN (m + 1) → ℂ := fun x ↦ F x * K.rePosKernel.tubeFn (minkowskiTubeDiff m η ε x)
  let f₂ : SpacetimeN (m + 1) → ℂ := fun x ↦ F x * K.reNegKernel.tubeFn (minkowskiTubeDiff m η ε x)
  let f₃ : SpacetimeN (m + 1) → ℂ := fun x ↦ F x * K.imPosKernel.tubeFn (minkowskiTubeDiff m η ε x)
  let f₄ : SpacetimeN (m + 1) → ℂ := fun x ↦ F x * K.imNegKernel.tubeFn (minkowskiTubeDiff m η ε x)
  have hi1 : Integrable f₁ volume := integrable_schwartz_mul_tubeFn K.rePosKernel hη hε F
  have hi2 : Integrable f₂ volume := integrable_schwartz_mul_tubeFn K.reNegKernel hη hε F
  have hi3 : Integrable f₃ volume := integrable_schwartz_mul_tubeFn K.imPosKernel hη hε F
  have hi4 : Integrable f₄ volume := integrable_schwartz_mul_tubeFn K.imNegKernel hη hε F
  have hi12 : Integrable (fun x ↦ f₁ x - f₂ x) volume := hi1.sub hi2
  have hi34 : Integrable (fun x ↦ Complex.I * (f₃ x - f₄ x)) volume :=
    (hi3.sub hi4).const_mul Complex.I
  have hpt : (fun x : SpacetimeN (m + 1) ↦ F x * K.complexTubeFn (minkowskiTubeDiff m η ε x)) =
      fun x ↦ (f₁ x - f₂ x) + Complex.I * (f₃ x - f₄ x) := by
    funext x
    dsimp [f₁, f₂, f₃, f₄]
    rw [K.complexTubeFn_eq_components]
    ring
  symm
  rw [hpt, integral_add hi12 hi34, integral_sub hi1 hi2, integral_const_mul, integral_sub hi3 hi4]

/-- Support predicate stating all four Jordan–Hahn component measures live on
    `(PositiveMassShell4D Δ)^m`. -/
def SupportedOnMassShell (Δ : ℝ) {m : ℕ} (K : SignedComplexConeKernel4D m) : Prop :=
  (∀ᵐ p ∂K.μ_re_pos, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ) ∧
  (∀ᵐ p ∂K.μ_re_neg, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ) ∧
  (∀ᵐ p ∂K.μ_im_pos, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ) ∧
  (∀ᵐ p ∂K.μ_im_neg, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ)

/-- Imaginary-cone translation `ζ_j + i y_j` inside the forward tube. -/
def tubeAddImag (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) (y : Fin m → Spacetime4) :
    Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ζ j μ + Complex.I * (y j μ : ℂ)

@[simp]
lemma imVec4_tubeAddImag (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) (y : Fin m → Spacetime4) (j : Fin m) :
    imVec4 (tubeAddImag m ζ y j) = imVec4 (ζ j) + y j := by
  ext μ
  simp [imVec4, tubeAddImag]

lemma add_mem_forwardCone4D_of_closed {u v : Spacetime4}
    (hu : u ∈ ForwardCone4D) (hv : v ∈ ClosedForwardCone4D) :
    u + v ∈ ForwardCone4D := by
  have hu_closed : u ∈ ClosedForwardCone4D := ⟨hu.1.le, hu.2.le⟩
  have hsum_closed : u + v ∈ ClosedForwardCone4D := add_mem_closedForwardCone4D hu_closed hv
  refine ⟨by change 0 < u 0 + v 0; linarith [hu.1, hv.1], ?_⟩
  have hge := properTime4D_add_ge hu_closed hv
  have hpt_u : 0 < properTime4D u := Real.sqrt_pos.mpr hu.2
  have hpt_v : 0 ≤ properTime4D v := Real.sqrt_nonneg _
  have hpt_sum : 0 < properTime4D (u + v) := by linarith
  have hsq : 0 < (properTime4D (u + v)) ^ 2 := sq_pos_of_pos hpt_sum
  unfold properTime4D at hsq
  rwa [Real.sq_sqrt hsum_closed.2] at hsq

/-- Total `L¹` tube norm of the four Jordan–Hahn component measures at a base point `ζ₀`. -/
def SignedComplexConeKernel4D.baseTubeL1 {m : ℕ} (K : SignedComplexConeKernel4D m)
    (ζ₀ : Fin m → Fin 4 → ℂ) : ℝ :=
  (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ_re_pos) +
  (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ_re_neg) +
  (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ_im_pos) +
  (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ_im_neg)

/-- Total variation mass of `K` when its four component measures are finite. -/
def SignedComplexConeKernel4D.totalVariationMass {m : ℕ} (K : SignedComplexConeKernel4D m) : ℝ :=
  K.μ_re_pos.real Set.univ + K.μ_re_neg.real Set.univ +
  K.μ_im_pos.real Set.univ + K.μ_im_neg.real Set.univ

private lemma norm_tubeFn_addImag_le_of_massShell {m : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (K : TemperedConeKernel4D m)
    (hShell : ∀ᵐ p ∂K.μ, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ)
    {ζ₀ : Fin m → Fin 4 → ℂ} (hζ₀ : ζ₀ ∈ ForwardTubeSet m)
    {y : Fin m → Spacetime4} (hy : ∀ j : Fin m, y j ∈ ClosedForwardCone4D) :
    ‖K.tubeFn (tubeAddImag m ζ₀ y)‖ ≤
      (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ) *
        Real.exp (-Δ * ∑ j : Fin m, properTime4D (y j)) := by
  have hmem : tubeAddImag m ζ₀ y ∈ ForwardTubeSet m := fun j ↦ by
    rw [imVec4_tubeAddImag]
    exact add_mem_forwardCone4D_of_closed (hζ₀ j) (hy j)
  let damp : ℝ := Real.exp (-Δ * ∑ j : Fin m, properTime4D (y j))
  unfold TemperedConeKernel4D.tubeFn
  calc ‖∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p (tubeAddImag m ζ₀ y)) ∂K.μ‖
      ≤ ∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p (tubeAddImag m ζ₀ y))‖ ∂K.μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ * damp ∂K.μ := by
        refine integral_mono_ae (K.integrable_tubeExp hmem).norm
          ((K.integrable_tubeExp hζ₀).norm.mul_const damp) ?_
        filter_upwards [hShell] with p hp
        rw [norm_cexp_tubePhaseCLM, norm_cexp_tubePhaseCLM]
        dsimp [damp]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlin : (∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (tubeAddImag m ζ₀ y j))) =
            (∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (ζ₀ j))) +
            (∑ j : Fin m, minkowskiInner4 (p j) (y j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [imVec4_tubeAddImag]
          unfold minkowskiInner4
          simp only [Pi.add_apply]
          ring
        have hgap_sum : Δ * ∑ j : Fin m, properTime4D (y j) ≤
            ∑ j : Fin m, minkowskiInner4 (p j) (y j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            minkowskiInner4_ge_massGap_properTime hΔ (hp j) (hy j)
        linarith
    _ = (∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ₀)‖ ∂K.μ) * damp :=
        integral_mul_const damp _

/-- **GENERAL TEMPERED MASS-SHELL EXPONENTIAL CONTRACTION
    (`massShell_shifted_tube_contraction`, YM-2(a)):**
    For EVERY `SignedComplexConeKernel4D m` (including infinite-total-mass hyperboloid measures
    such as `klConeKernel Δ`) supported on `(PositiveMassShell4D Δ)^m` (`0 ≤ Δ`), shifting any
    base point `ζ₀ ∈ ForwardTubeSet m` by `+ i y` (`y ∈ (ClosedForwardCone4D)^m`) stays inside
    `ForwardTubeSet m` and contracts `‖K.complexTubeFn (ζ₀ + i y)‖` exponentially by
    `Real.exp (-Δ * ∑_j properTime4D (y j))`! -/
theorem massShell_shifted_tube_contraction {m : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (K : SignedComplexConeKernel4D m) (hShell : SupportedOnMassShell Δ K)
    {ζ₀ : Fin m → Fin 4 → ℂ} (hζ₀ : ζ₀ ∈ ForwardTubeSet m)
    {y : Fin m → Spacetime4} (hy : ∀ j : Fin m, y j ∈ ClosedForwardCone4D) :
    tubeAddImag m ζ₀ y ∈ ForwardTubeSet m ∧
    ‖K.complexTubeFn (tubeAddImag m ζ₀ y)‖ ≤
      K.baseTubeL1 ζ₀ * Real.exp (-Δ * ∑ j : Fin m, properTime4D (y j)) := by
  have hmem : tubeAddImag m ζ₀ y ∈ ForwardTubeSet m := fun j ↦ by
    rw [imVec4_tubeAddImag]
    exact add_mem_forwardCone4D_of_closed (hζ₀ j) (hy j)
  refine ⟨hmem, ?_⟩
  have hb1 := norm_tubeFn_addImag_le_of_massShell hΔ K.rePosKernel hShell.1 hζ₀ hy
  have hb2 := norm_tubeFn_addImag_le_of_massShell hΔ K.reNegKernel hShell.2.1 hζ₀ hy
  have hb3 := norm_tubeFn_addImag_le_of_massShell hΔ K.imPosKernel hShell.2.2.1 hζ₀ hy
  have hb4 := norm_tubeFn_addImag_le_of_massShell hΔ K.imNegKernel hShell.2.2.2 hζ₀ hy
  rw [K.complexTubeFn_eq_components]
  have htri : ‖(K.rePosKernel.tubeFn (tubeAddImag m ζ₀ y) -
        K.reNegKernel.tubeFn (tubeAddImag m ζ₀ y)) +
      Complex.I * (K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y) -
        K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y))‖ ≤
      ‖K.rePosKernel.tubeFn (tubeAddImag m ζ₀ y)‖ +
      ‖K.reNegKernel.tubeFn (tubeAddImag m ζ₀ y)‖ +
      ‖K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y)‖ +
      ‖K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y)‖ := by
    have t1 := norm_add_le
      (K.rePosKernel.tubeFn (tubeAddImag m ζ₀ y) - K.reNegKernel.tubeFn (tubeAddImag m ζ₀ y))
      (Complex.I * (K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y) -
        K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y)))
    have t2 := norm_sub_le
      (K.rePosKernel.tubeFn (tubeAddImag m ζ₀ y)) (K.reNegKernel.tubeFn (tubeAddImag m ζ₀ y))
    have t3 : ‖Complex.I * (K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y) -
        K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y))‖ =
        ‖K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y) -
          K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have t4 := norm_sub_le
      (K.imPosKernel.tubeFn (tubeAddImag m ζ₀ y)) (K.imNegKernel.tubeFn (tubeAddImag m ζ₀ y))
    linarith
  unfold SignedComplexConeKernel4D.baseTubeL1
  change _ ≤ ((∫ p, _ ∂K.rePosKernel.μ) + (∫ p, _ ∂K.reNegKernel.μ) +
    (∫ p, _ ∂K.imPosKernel.μ) + (∫ p, _ ∂K.imNegKernel.μ)) * _
  linarith

private lemma norm_tubeFn_finite_le_of_massShell {m : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (K : TemperedConeKernel4D m) [IsFiniteMeasure K.μ]
    (hShell : ∀ᵐ p ∂K.μ, ∀ j : Fin m, p j ∈ PositiveMassShell4D Δ)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    ‖K.tubeFn ζ‖ ≤
      K.μ.real Set.univ * Real.exp (-Δ * ∑ j : Fin m, properTime4D (imVec4 (ζ j))) := by
  let damp : ℝ := Real.exp (-Δ * ∑ j : Fin m, properTime4D (imVec4 (ζ j)))
  unfold TemperedConeKernel4D.tubeFn
  calc ‖∫ p : SpacetimeN m, Complex.exp (tubePhaseCLM m p ζ) ∂K.μ‖
      ≤ ∫ p : SpacetimeN m, ‖Complex.exp (tubePhaseCLM m p ζ)‖ ∂K.μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _p : SpacetimeN m, damp ∂K.μ := by
        refine integral_mono_ae (K.integrable_tubeExp hζ).norm (integrable_const damp) ?_
        filter_upwards [hShell] with p hp
        rw [norm_cexp_tubePhaseCLM]
        dsimp [damp]
        refine Real.exp_le_exp.mpr ?_
        have hgap_sum : Δ * ∑ j : Fin m, properTime4D (imVec4 (ζ j)) ≤
            ∑ j : Fin m, minkowskiInner4 (p j) (imVec4 (ζ j)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            minkowskiInner4_ge_massGap_properTime hΔ (hp j) ⟨(hζ j).1.le, (hζ j).2.le⟩
        linarith
    _ = K.μ.real Set.univ * damp := by
        rw [integral_const, smul_eq_mul]

/-- **FINITE-MEASURE MASS-SHELL CONTRACTION (`massShell_finite_tube_contraction`, YM-2(a)):**
    When the four component measures of `K : SignedComplexConeKernel4D m` are finite and supported
    on `(PositiveMassShell4D Δ)^m` (`0 < Δ`), `‖K.complexTubeFn ζ‖ ≤ K.totalVariationMass *
    Real.exp (-Δ * ∑_j properTime4D (imVec4 (ζ j)))` on `ForwardTubeSet m`, with strict damping
    factor `< 1` whenever `0 < m`! -/
theorem massShell_finite_tube_contraction {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 0 < Δ)
    (K : SignedComplexConeKernel4D m)
    [IsFiniteMeasure K.μ_re_pos] [IsFiniteMeasure K.μ_re_neg]
    [IsFiniteMeasure K.μ_im_pos] [IsFiniteMeasure K.μ_im_neg]
    (hShell : SupportedOnMassShell Δ K)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) :
    ‖K.complexTubeFn ζ‖ ≤
      K.totalVariationMass * Real.exp (-Δ * ∑ j : Fin m, properTime4D (imVec4 (ζ j))) ∧
    Real.exp (-Δ * ∑ j : Fin m, properTime4D (imVec4 (ζ j))) < 1 := by
  haveI : IsFiniteMeasure K.rePosKernel.μ := ‹_›
  haveI : IsFiniteMeasure K.reNegKernel.μ := ‹_›
  haveI : IsFiniteMeasure K.imPosKernel.μ := ‹_›
  haveI : IsFiniteMeasure K.imNegKernel.μ := ‹_›
  have hb1 := norm_tubeFn_finite_le_of_massShell hΔ.le K.rePosKernel hShell.1 hζ
  have hb2 := norm_tubeFn_finite_le_of_massShell hΔ.le K.reNegKernel hShell.2.1 hζ
  have hb3 := norm_tubeFn_finite_le_of_massShell hΔ.le K.imPosKernel hShell.2.2.1 hζ
  have hb4 := norm_tubeFn_finite_le_of_massShell hΔ.le K.imNegKernel hShell.2.2.2 hζ
  have htri : ‖K.complexTubeFn ζ‖ ≤
      ‖K.rePosKernel.tubeFn ζ‖ + ‖K.reNegKernel.tubeFn ζ‖ +
      ‖K.imPosKernel.tubeFn ζ‖ + ‖K.imNegKernel.tubeFn ζ‖ := by
    rw [K.complexTubeFn_eq_components]
    have t1 := norm_add_le
      (K.rePosKernel.tubeFn ζ - K.reNegKernel.tubeFn ζ)
      (Complex.I * (K.imPosKernel.tubeFn ζ - K.imNegKernel.tubeFn ζ))
    have t2 := norm_sub_le (K.rePosKernel.tubeFn ζ) (K.reNegKernel.tubeFn ζ)
    have t3 : ‖Complex.I * (K.imPosKernel.tubeFn ζ - K.imNegKernel.tubeFn ζ)‖ =
        ‖K.imPosKernel.tubeFn ζ - K.imNegKernel.tubeFn ζ‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    have t4 := norm_sub_le (K.imPosKernel.tubeFn ζ) (K.imNegKernel.tubeFn ζ)
    linarith
  have hsum_pos : 0 < ∑ j : Fin m, properTime4D (imVec4 (ζ j)) := by
    let j₀ : Fin m := ⟨0, hm⟩
    have hj₀ : 0 < properTime4D (imVec4 (ζ j₀)) := Real.sqrt_pos.mpr (hζ j₀).2
    exact lt_of_lt_of_le hj₀
      (Finset.single_le_sum (f := fun j : Fin m ↦ properTime4D (imVec4 (ζ j)))
        (fun j _ ↦ by unfold properTime4D; exact Real.sqrt_nonneg _) (Finset.mem_univ j₀))
  refine ⟨?_, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  unfold SignedComplexConeKernel4D.totalVariationMass
  change _ ≤ (K.rePosKernel.μ.real Set.univ + K.reNegKernel.μ.real Set.univ +
    K.imPosKernel.μ.real Set.univ + K.imNegKernel.μ.real Set.univ) * _
  linarith

/-! ## Section 5. `SignedConeRelativisticWitnessFor` & `§50`-Immune Bridge into `GroundedYangMills4D G L` -/

/-- Global `n`-point Minkowski Wightman distribution assembled from `SignedComplexConeKernel4D`. -/
def signedConeWightman (cone : ∀ m : ℕ, SignedComplexConeKernel4D m) :
    ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  | 0 => lebesgueTD 0
  | m + 1 => (cone m).wightman

/-- **SIGNED-CONE RELATIVISTIC WITNESS (`SignedConeRelativisticWitnessFor`, YM-2(b)):**
    Pairs positive Källén–Lehmann `cone2 : TemperedConeKernel4D 1` at 2-point (`m = 1`) with
    general signed/complex `SignedComplexConeKernel4D m` across all orders `m : ℕ`. Notice that
    proper orthochronous Lorentz invariance on `ForwardTubeSet m` is NOT even needed as a field:
    it is derived automatically from Euclidean `O(4)` invariance of `S` via
    `LorentzForwardTube4D.tubeFn_lorentz_of_schwinger_bridge`! -/
structure SignedConeRelativisticWitnessFor
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (Δ : ℝ) (hΔ_pos : 0 < Δ) where
  fiber : MassShellFiber4D Δ
  cone2 : TemperedConeKernel4D 1
  cone : ∀ m : ℕ, SignedComplexConeKernel4D m
  hCone2_kl : cone 1 = ofTemperedConeKernel cone2
  hTube_schwinger_bridge : ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * (cone m).complexTubeFn (wickDiff m x)
  hCone_locality : ∀ (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    signedConeWightman cone n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
      signedConeWightman cone n F
  wightmanState : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] fiberHilbert fiber
  hState_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightmanState 0 F = F 0 • fiberVacuum fiber
  hState_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanState r)) : Set (fiberHilbert fiber))
  hState_poincare : ∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN r) ℂ),
    fiberUPoincare hΔ_pos.le fiber ⟨a, Λ⟩ (wightmanState r F) =
      wightmanState r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))
  hState_vacuum_inner : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
    ⟪fiberVacuum fiber, wightmanState r F⟫_ℂ = signedConeWightman cone r F
  hState_inner : ∀ (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪wightmanState r (schwartzProdOfCpt r R f hR hf),
      wightmanState s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      signedConeWightman cone (r + s)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  r₀ : ℕ
  F₀ : SchwartzMap (SpacetimeN r₀) ℂ
  hStateVar : 0 < ‖wightmanState r₀ F₀‖ ^ 2 - ‖⟪fiberVacuum fiber, wightmanState r₀ F₀⟫_ℂ‖ ^ 2

/-- At 2-point (`m = 1`, `n = 2`), `SignedConeRelativisticWitnessFor` reduces directly to the
    positive Källén–Lehmann `TemperedConeKernel4D 1` measure `W.cone2`. -/
theorem SignedConeRelativisticWitnessFor.twoPoint_eq_kl_positive
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {Δ : ℝ} {hΔ_pos : 0 < Δ}
    (W : SignedConeRelativisticWitnessFor S Δ hΔ_pos) :
    signedConeWightman W.cone 2 = W.cone2.wightman ∧
    ∀ F : OffDiagSchwartzSubmodule 2,
      (∀ x : SpacetimeN 2, F.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0) →
      S 2 F = ∫ x : SpacetimeN 2, F.1 x * W.cone2.tubeFn (wickDiff 1 x) := by
  refine ⟨?_, fun F hF ↦ ?_⟩
  · change (W.cone 1).wightman = W.cone2.wightman
    rw [W.hCone2_kl, ofTemperedConeKernel_wightman]
  · rw [W.hTube_schwinger_bridge 1 F hF, W.hCone2_kl]
    simp only [ofTemperedConeKernel_complexTubeFn]

/-- Canonical upgrade of any legacy positive `RelativisticConeWitnessFor` into
    `SignedConeRelativisticWitnessFor`. -/
def SignedConeRelativisticWitnessFor.ofPositive
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {Δ : ℝ} {hΔ_pos : 0 < Δ}
    (W : RelativisticConeWitnessFor S Δ hΔ_pos) :
    SignedConeRelativisticWitnessFor S Δ hΔ_pos :=
  have hw_eq : signedConeWightman (fun m ↦ ofTemperedConeKernel (W.cone m)) = coneWightman W.cone := by
    funext n
    cases n with
    | zero => rfl
    | succ m => exact ofTemperedConeKernel_wightman (W.cone m)
  { fiber := W.fiber
    cone2 := W.cone 1
    cone := fun m ↦ ofTemperedConeKernel (W.cone m)
    hCone2_kl := rfl
    hTube_schwinger_bridge := fun m F hF ↦ by
      simp only [ofTemperedConeKernel_complexTubeFn]
      exact W.hTube_schwinger_bridge m F hF
    hCone_locality := fun n i hi F hF ↦ by
      rw [hw_eq]
      exact W.hCone_locality n i hi F hF
    wightmanState := W.wightmanState
    hState_zero := W.hState_zero
    hState_dense := W.hState_dense
    hState_poincare := W.hState_poincare
    hState_vacuum_inner := fun r F ↦ by
      rw [hw_eq]
      exact W.hState_vacuum_inner r F
    hState_inner := fun r s R hR f g hf hg ↦ by
      rw [hw_eq]
      exact W.hState_inner r s R hR f g hf hg
    r₀ := W.r₀
    F₀ := W.F₀
    hStateVar := W.hStateVar }

/-- **SIGNED SPECTRAL-CONE BORCHERS BRIDGE (`SignedSpectralConeBorchersBridge`, YM-2(b)):**
    Full lattice-origin + signed/complex spectral-cone bridge into `GroundedYangMills4DCore G L`. -/
structure SignedSpectralConeBorchersBridge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  N_lat : ℕ → ℕ
  hN_pos : ∀ m : ℕ, 0 < N_lat m
  a_lat : ℕ → ℝ
  ha_pos : ∀ m : ℕ, 0 < a_lat m
  ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0)
  hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop
  β_lat : ℕ → ℝ
  hβ_pos : ∀ m : ℕ, 0 < β_lat m
  hβ_tendsto_atTop : Tendsto β_lat atTop atTop
  φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ
  hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
    (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U
  hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U
  r_loc : ℕ → ℕ
  hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0)
  hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
    (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
    φ_lat m x U = φ_lat m x V
  hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x)
  schwinger : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
      atTop (𝓝 (schwinger n F))
  C_OS : ℝ
  q_OS : ℕ
  hEuclid : EuclideanFields schwinger C_OS q_OS
  Δ : ℝ
  hΔ_pos : 0 < Δ
  witness : SignedConeRelativisticWitnessFor schwinger Δ hΔ_pos

/-- **DIRECT ASSEMBLY INTO `GroundedYangMills4DCore G L` FROM `SignedComplexConeKernel4D`
    (`groundedCore_of_signedSpectralConeBridge`, YM-2(b)):**
    Constructs `GroundedYangMills4DCore G L` directly from `SignedSpectralConeBorchersBridge G L`,
    deriving relativistic `SO⁺(1, 3)` invariance of `(B.witness.cone m).complexTubeFn` and
    `(B.witness.cone m).wightman` automatically from `B.hEuclid`'s `O(4)` invariance! -/
def groundedCore_of_signedSpectralConeBridge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (B : SignedSpectralConeBorchersBridge G L) : GroundedYangMills4DCore G L where
  N_lat := B.N_lat
  hN_pos := B.hN_pos
  a_lat := B.a_lat
  ha_pos := B.ha_pos
  ha_tendsto_zero := B.ha_tendsto_zero
  hIR_tendsto_atTop := B.hIR_tendsto_atTop
  β_lat := B.β_lat
  hβ_pos := B.hβ_pos
  hβ_tendsto_atTop := B.hβ_tendsto_atTop
  φ_lat := B.φ_lat
  hφ_gauge_inv := B.hφ_gauge_inv
  hφ_shift_cov := B.hφ_shift_cov
  r_loc := B.r_loc
  hr_loc_tendsto_zero := B.hr_loc_tendsto_zero
  hφ_local := B.hφ_local
  hφ_cont := B.hφ_cont
  schwinger := B.schwinger
  hLattice_origin := B.hLattice_origin
  hSchwinger_zero := B.hEuclid.1
  C_OS := B.C_OS
  q_OS := B.q_OS
  hC_OS_pos := B.hEuclid.2.1
  hSchwinger_tempered := B.hEuclid.2.2.1
  hSchwinger_shift := B.hEuclid.2.2.2.1
  hSchwinger_o4 := B.hEuclid.2.2.2.2.1
  hSchwinger_perm := B.hEuclid.2.2.2.2.2.1
  hSchwinger_rp2 := B.hEuclid.2.2.2.2.2.2.1
  H := fiberHilbert B.witness.fiber
  Ω := fiberVacuum B.witness.fiber
  hΩ_norm := fiberVacuum_norm B.witness.fiber
  U_poincare := fiberUPoincare B.hΔ_pos.le B.witness.fiber
  hU_one := fiberUPoincare_one B.hΔ_pos.le B.witness.fiber
  hU_mul := fiberUPoincare_mul B.hΔ_pos.le B.witness.fiber
  hU_vacuum := fiberUPoincare_vacuum B.hΔ_pos.le B.witness.fiber
  hU_unitary := fiberUPoincare_unitary B.hΔ_pos.le B.witness.fiber
  hU_trans_cont := fiberUPoincare_trans_cont B.hΔ_pos.le B.witness.fiber
  wightman := signedConeWightman B.witness.cone
  hWightman_zero := Peristrophe.lebesgue_zero_apply
  hWightman_shift := fun n a F ↦ by
    cases n with
    | zero => exact Peristrophe.lebesgue_shift_invariant 0 a F
    | succ m => exact (B.witness.cone m).wightman_shift a F
  hWightman_lorentz := fun n Λ F ↦ by
    cases n with
    | zero => exact ClaySpecTrivialCore4D.lebesgue_lorentz_invariant 0 Λ F
    | succ m =>
      have hT_lorentz : ∀ (Λ' : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ},
          ζ ∈ ForwardTubeSet m →
          (B.witness.cone m).complexTubeFn (lorentzTubeAct m Λ' ζ) =
            (B.witness.cone m).complexTubeFn ζ :=
        fun Λ' {ζ} hζ ↦
          tubeFn_lorentz_of_schwinger_bridge
            (B.witness.cone m).complexTubeFn_differentiableOn
            (B.hEuclid.2.2.2.2.1 (m + 1))
            (B.witness.hTube_schwinger_bridge m) Λ' hζ
      exact wightman_lorentz_of_tube_lorentz hT_lorentz
        (fun η hη ↦ (B.witness.cone m).tube_wightman_boundary η hη) Λ F
  hWightman_locality := B.witness.hCone_locality
  wightmanState := B.witness.wightmanState
  hState_zero := B.witness.hState_zero
  hState_dense := B.witness.hState_dense
  hState_poincare := B.witness.hState_poincare
  hState_vacuum_inner := B.witness.hState_vacuum_inner
  hState_inner := B.witness.hState_inner
  tubeFn := fun m ↦ (B.witness.cone m).complexTubeFn
  hTube_holo := fun m j₀ μ₀ ζ₀ hζ₀ ↦ (B.witness.cone m).complexTubeFn_holo j₀ μ₀ ζ₀ hζ₀
  hTube_schwinger_bridge := B.witness.hTube_schwinger_bridge
  hTube_wightman_boundary := fun m η hη F ↦ (B.witness.cone m).tube_wightman_boundary η hη F
  Δ := B.Δ
  hΔ_pos := B.hΔ_pos
  hFourier_spec_all := fiber_fourier_spec_all B.hΔ_pos.le B.witness.fiber
  hFourier_spec_perp := fiber_fourier_spec_perp B.hΔ_pos.le B.witness.fiber
  U_tube := fiberUTube B.hΔ_pos.le B.witness.fiber
  hTube_real := fiberUTube_real B.hΔ_pos.le B.witness.fiber
  hTube_semigroup := fiberUTube_semigroup B.hΔ_pos.le B.witness.fiber
  hTube_lorentz := fiberUTube_lorentz B.hΔ_pos.le B.witness.fiber
  hTube_massGap := fiberUTube_massGap B.hΔ_pos.le B.witness.fiber

/-- **DIRECT ASSEMBLY INTO `GroundedYangMills4D G L` FROM `SignedSpectralConeBorchersBridge`
    (`signedSpectralConeBridge_and_ursell4_gives_groundedYangMills4D`, YM-2(b)).** -/
def signedSpectralConeBridge_and_ursell4_gives_groundedYangMills4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (B : SignedSpectralConeBorchersBridge G L)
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
  let core := groundedCore_of_signedSpectralConeBridge B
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
    excited_of_state_variance_pos (fiberVacuum_norm B.witness.fiber) B.witness.hStateVar
  have hUrs : ursellCumulant4 B.schwinger T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy S_seq B.schwinger T₀ B.hLattice_origin hδ4 hUrsell_lb).2.2
  { core with
    hPos_variance := B.hEuclid.2.2.2.2.2.2.2
    hExcited_nonempty := hExc
    hUrsell4_ne_zero := ⟨T₀, hUrs⟩ }

/-- **`§50`-IMMUNE SUBSEQUENTIAL SIGNED-CONE SCHEDULE BUNDLE
    (`SubsequentialSignedConeScheduleHypotheses`, YM-2(b)):**
    Repairs BOTH defects of `GroundedContinuumScheduleHypotheses G L` (`§50`,
    `GroundedScheduleBundleEmpty4D`):
    1. Replaces universal quantification over ALL `EuclideanFields` (which included the unclustered
       negative-mean `tiltS`) with quantification ONLY over actual subsequential continuum limits
       `(ν, S)` of `latticeSchwinger` carrying all-order `OffDiagOSHyp S` and
       `OSHasMassGap (osDataOfOffDiag hS) Δ` (extracted from `hgap` via
       `carrier_cube_euclidean_gap_ball`);
    2. Replaces single-positive-measure `TemperedConeKernel4D m` (`RelativisticConeWitnessFor`)
       with `SignedConeRelativisticWitnessFor S Δ hΔ_pos`, admitting signed/complex multi-point
       spectral weights! -/
structure SubsequentialSignedConeScheduleHypotheses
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
  hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
    |form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
        (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x
          (Finsupp.single vac 1)) ^ 2| ≤
      (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
        (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x
          (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t)
  hCone_subseq : ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun j : ℕ ↦ latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν j))
          (cube4 (N_lat (ν j))) (a_lat (ν j))
          (selfNorm L.carrier.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1)
          atTop (𝓝 (S n F))) →
      EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
      ∀ (hS : OffDiagOSHyp S),
        Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ →
        SignedConeRelativisticWitnessFor S Δ hΔ_pos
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

/-- **`§50`-IMMUNE END-TO-END CONTINUUM SCHEDULE THEOREM
    (`groundedYangMills4D_of_subsequentialSignedConeSchedule`, YM-2(b)):**
    Extracts `(ν, S, hS, hOSGap)` via `carrier_cube_euclidean_gap_ball`, invokes `H.hCone_subseq`
    solely on that reflection-positive gapped subsequential limit `(ν, S)`, derives `SO⁺(1, 3)`
    invariance, and inhabits `GroundedYangMills4D G L`! -/
theorem groundedYangMills4D_of_subsequentialSignedConeSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (H : SubsequentialSignedConeScheduleHypotheses G L) :
    Nonempty (GroundedYangMills4D G L) := by
  letI : ∀ m : ℕ, NeZero (H.N_lat m) := H.neZeroN
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hOSGap, _⟩ :=
    carrier_cube_euclidean_gap_ball L.carrier H.N_lat H.hN_even H.a_lat H.ha_pos H.ha_zero
      H.hIR H.β_lat H.R H.hR H.t₀ H.ht₀ H.f H.hf_im H.hf_bdd H.hf_pos H.hV H.C₀ H.hC₀
      H.hoffB H.hrot H.hΔ_pos H.hgap
  let W := H.hCone_subseq ν hν S hconv hEuc hS hOSGap
  let φ_norm : ∀ k : ℕ, Site4D (cube4 (H.N_lat (ν k))) → (Link4D (cube4 (H.N_lat (ν k))) → G) → ℝ :=
    fun k ↦ selfNorm L.carrier.wilsonPlaq (H.β_lat (ν k)) (cube4 (H.N_lat (ν k))) (H.a_lat (ν k))
      (plaqCubeCellField L.carrier.wilsonPlaq) H.R H.hR H.t₀ H.ht₀ H.f H.hf_bdd H.hf_pos
  have hN_pos_sub : ∀ k : ℕ, 0 < H.N_lat (ν k) :=
    fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (H.N_lat (ν k)))
  have hr_loc_sub : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * H.a_lat (ν k)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ ↦ H.a_lat (ν k)) atTop (𝓝 0) := H.ha_zero.comp hν.tendsto_atTop
    simpa only [Nat.cast_one, one_mul] using hc
  let B : SignedSpectralConeBorchersBridge G L :=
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
      witness := W }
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
  exact ⟨signedSpectralConeBridge_and_ursell4_gives_groundedYangMills4D B H.T₀ H.hδ4 hUrs_ev⟩

/-- **SYMANZIK + SHORT-DISTANCE OPE + SIGNED-CONE SUBSEQUENTIAL SYNTHESIS
    (`groundedYangMills4D_of_signedCone_symanzik_and_ope`, YM-2(b)):**
    Unpacks `SubsequentialSignedConeScheduleHypotheses` directly into Symanzik
    `O(|a_m|) + O(a_m^2)` single-rotation decay, lattice `OSHasMassGap` contraction `hgap`,
    subsequential `SignedConeRelativisticWitnessFor`, and short-distance square-vertex OPE
    `3 / (4 * lieDimOf G L) > 0` on `ursellCumulant4`. -/
theorem groundedYangMills4D_of_signedCone_symanzik_and_ope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (C_round C_dim6 : ∀ k : ℕ, OffDiagSchwartzSubmodule k → ℝ)
    (hsym_rot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      ∀ᶠ m : ℕ in atTop,
        ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k F.1‖ ≤
          C_round k F * |a_lat m| + C_dim6 k F * (a_lat m) ^ 2)
    (Δ : ℝ) (hΔ_pos : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x
            (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)) x
            (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t))
    (hCone_subseq : ∀ (ν : ℕ → ℕ), StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun j : ℕ ↦ latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm L.carrier.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1)
            atTop (𝓝 (S n F))) →
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
        ∀ (hS : OffDiagOSHyp S),
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ →
          SignedConeRelativisticWitnessFor S Δ hΔ_pos)
    (T₀ : SeparatedTestQuadruple4D)
    {s2_floor : ℝ} (hs2_pos : 0 < s2_floor)
    (S2_lat rem_lat : ℕ → ℝ)
    (hope_lat : ∀ᶠ m : ℕ in atTop,
      ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1
            map_add' := fun F₁ F₂ ↦ map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ map_smul _ c F₁.1 })
        T₀ =
          (((shortDistanceSquareVertexRatio (lieDimOf G L) * (S2_lat m) ^ 2 + rem_lat m) : ℝ) : ℂ) ∧
      s2_floor ≤ |S2_lat m| ∧
      |rem_lat m| ≤ (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) :
    Nonempty (GroundedYangMills4D G L) := by
  have hd_ratio_pos := (squareVertexRatio_su2_su3_e8_and_universal_pos G L).2.2.2
  have hd_pos : 0 < lieDimOf G L := by
    unfold shortDistanceSquareVertexRatio at hd_ratio_pos
    by_contra h0
    have hz : lieDimOf G L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero, mul_zero, div_zero] at hd_ratio_pos
    exact lt_irrefl 0 hd_ratio_pos
  have hdR_pos : (0 : ℝ) < (lieDimOf G L : ℝ) := Nat.cast_pos.mpr hd_pos
  set δ4 : ℝ := (3 / (8 * (lieDimOf G L : ℝ))) * s2_floor ^ 2
  have hδ4_pos : 0 < δ4 := by dsimp [δ4]; positivity
  have hUrs_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1
            map_add' := fun F₁ F₂ ↦ map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ map_smul _ c F₁.1 })
        T₀‖ := by
    filter_upwards [hope_lat] with m ⟨heq, hs2_m, hrem_m⟩
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_ge : s2_floor ^ 2 ≤ (S2_lat m) ^ 2 := by
      have h1 : s2_floor ^ 2 ≤ |S2_lat m| ^ 2 := pow_le_pow_left₀ hs2_pos.le hs2_m 2
      rwa [sq_abs] at h1
    have hrem_lo : -((3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) ≤ rem_lat m :=
      (abs_le.mp hrem_m).1
    have hmain : (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 ≤
        shortDistanceSquareVertexRatio (lieDimOf G L) * (S2_lat m) ^ 2 + rem_lat m := by
      unfold shortDistanceSquareVertexRatio
      have hhalf : (3 / (4 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 =
          2 * ((3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) := by ring
      rw [hhalf]
      linarith
    have hfloor : δ4 ≤ (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    exact le_trans (hfloor.trans hmain) (le_abs_self _)
  -- `hrot` from the hypothesis `hsym_rot`, by a squeeze: `C |a_m| + C' a_m ^ 2` tends to zero.
  have hsqueeze : ∀ (r : ℕ → ℂ) (C₁ C₂ : ℝ),
      (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C₁ * |a_lat m| + C₂ * (a_lat m) ^ 2) →
        Tendsto r atTop (𝓝 0) := by
    intro r C₁ C₂ hbd
    have habs : Tendsto (fun m ↦ |a_lat m|) atTop (𝓝 0) := by
      simpa using ha_zero.abs
    have hsq : Tendsto (fun m ↦ (a_lat m) ^ 2) atTop (𝓝 0) := by
      simpa using ha_zero.pow 2
    have hrhs : Tendsto (fun m ↦ C₁ * |a_lat m| + C₂ * (a_lat m) ^ 2) atTop (𝓝 0) := by
      have h := (habs.const_mul C₁).add (hsq.const_mul C₂)
      simpa using h
    exact squeeze_zero_norm' hbd hrhs
  have hrot := fun k F ↦ hsqueeze _ (C_round k F) (C_dim6 k F) (hsym_rot k F)
  exact groundedYangMills4D_of_subsequentialSignedConeSchedule
    { N_lat := N_lat
      hN_even := hN_even
      a_lat := a_lat
      ha_pos := ha_pos
      ha_zero := ha_zero
      hIR := hIR
      β_lat := β_lat
      hβ_pos := hβ_pos
      hβ_atTop := hβ_atTop
      R := R
      hR := hR
      t₀ := t₀
      ht₀ := ht₀
      f := f
      hf_im := hf_im
      hf_bdd := hf_bdd
      hf_pos := hf_pos
      hV := hV
      C₀ := C₀
      hC₀ := hC₀
      hoffB := hoffB
      hrot := hrot
      Δ := Δ
      hΔ_pos := hΔ_pos
      hgap := hgap
      hCone_subseq := hCone_subseq
      T₀ := T₀
      δ4 := δ4
      hδ4 := hδ4_pos
      hUrsell4_lb := hUrs_lb }

/-- At `n = 2` (`m = 1`), the relativistic Wightman 2-point distribution of
    `groundedCore_of_signedSpectralConeBridge B` agrees identically with the positive
    Källén–Lehmann measure `B.witness.cone2.wightman`, while `tiltS` is excluded from all
    subsequential `selfNorm` limits at `witnessF` (`tiltS 1 ≠ 0` vs `selfNorm` mean `0`). -/
theorem groundedCore_twoPoint_wightman_and_tiltS_exclusion
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (B : SignedSpectralConeBorchersBridge G L) :
    (groundedCore_of_signedSpectralConeBridge B).wightman 2 = B.witness.cone2.wightman ∧
    tiltS 1 (oneOffDiag 3 (by norm_num) witnessF witnessF_bdd) ≠ 0 := by
  refine ⟨B.witness.twoPoint_eq_kl_positive.1, ?_⟩
  have heq : oneOffDiag 3 (by norm_num) witnessF witnessF_bdd =
      ⟨schwartzProdOfCpt 1 3 (fun _ ↦ witnessF) (by norm_num) (fun _ ↦ witnessF_bdd),
        ⟨1, 3, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ witnessF) one_pos (by norm_num)
          (fun _ ↦ witnessF_bdd) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩ := rfl
  rw [heq, tiltS_one_witness]
  exact mul_ne_zero (by norm_num) witnessF_integral_ne_zero

end

end Aperanton.TemperedDistributionConeBridge4D

#print axioms Aperanton.TemperedDistributionConeBridge4D.SignedComplexConeKernel4D.wightman_shift
#print axioms Aperanton.TemperedDistributionConeBridge4D.ofTemperedConeKernel_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.ofTemperedConeKernel_wightman
#print axioms Aperanton.TemperedDistributionConeBridge4D.add_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.add_wightman
#print axioms Aperanton.TemperedDistributionConeBridge4D.neg_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.neg_wightman
#print axioms Aperanton.TemperedDistributionConeBridge4D.sub_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.sub_wightman
#print axioms Aperanton.TemperedDistributionConeBridge4D.smul_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.smul_wightman
#print axioms Aperanton.TemperedDistributionConeBridge4D.signedComplexConeKernel_linear_comb
#print axioms Aperanton.TemperedDistributionConeBridge4D.constSignedConeKernel0_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.tiltS_one_not_temperedConeKernel0
#print axioms Aperanton.TemperedDistributionConeBridge4D.one_point_complex_representation_and_tiltS_separation
#print axioms Aperanton.TemperedDistributionConeBridge4D.temperedConeKernel_norm_le_pureImag_re
#print axioms Aperanton.TemperedDistributionConeBridge4D.signedInterferenceKernel_complexTubeFn
#print axioms Aperanton.TemperedDistributionConeBridge4D.signed_interference_not_temperedConeKernel
#print axioms Aperanton.TemperedDistributionConeBridge4D.multiPoint_interference_neg_real_part
#print axioms Aperanton.TemperedDistributionConeBridge4D.SignedComplexConeKernel4D.complexTubeFn_differentiableOn
#print axioms Aperanton.TemperedDistributionConeBridge4D.SignedComplexConeKernel4D.complexTubeFn_holo
#print axioms Aperanton.TemperedDistributionConeBridge4D.SignedComplexConeKernel4D.tube_wightman_boundary
#print axioms Aperanton.TemperedDistributionConeBridge4D.massShell_shifted_tube_contraction
#print axioms Aperanton.TemperedDistributionConeBridge4D.massShell_finite_tube_contraction
#print axioms Aperanton.TemperedDistributionConeBridge4D.SignedConeRelativisticWitnessFor.twoPoint_eq_kl_positive
#print axioms Aperanton.TemperedDistributionConeBridge4D.groundedCore_of_signedSpectralConeBridge
#print axioms Aperanton.TemperedDistributionConeBridge4D.signedSpectralConeBridge_and_ursell4_gives_groundedYangMills4D
#print axioms Aperanton.TemperedDistributionConeBridge4D.groundedYangMills4D_of_subsequentialSignedConeSchedule
#print axioms Aperanton.TemperedDistributionConeBridge4D.groundedYangMills4D_of_signedCone_symanzik_and_ope
#print axioms Aperanton.TemperedDistributionConeBridge4D.groundedCore_twoPoint_wightman_and_tiltS_exclusion
