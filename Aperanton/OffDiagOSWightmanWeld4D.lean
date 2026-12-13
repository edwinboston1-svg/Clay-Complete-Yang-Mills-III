/-
  Aperanton/OffDiagOSWightmanWeld4D.lean -- ΠΑΛΙΝΣΥΝΘΕΣΙΣ (`palinsynthesis`):
    Spectral Mass-Shell Hilbert Fiber Weld, Poincaré-Covariant Forward-Tube Semigroup,
    Universal `GroundedYangMills4DCore` Reconstruction Bridge, and Moving Relativistic
    Källén–Lehmann Verification with Two-Sided Sub-Gap Control.

  Serves: `DOCS/III-OFF-DIAG-OS-WIGHTMAN-WELD-4D-THE-RELATIVISTIC-RECONSTRUCTION-PREREGISTRATION.md`
  (staked at commit ac4fc435d7 strictly before this module).

  What is proved here:
    1. `P1` (`MassShellFiber4D`, `fiberHilbert`, `fiberVacuum`, `fiberUTube`, `fiberUPoincare`,
       `fiberVacuum_norm`, `fiberUPoincare_one`, `fiberUPoincare_mul`, `fiberUPoincare_vacuum`,
       `fiberUPoincare_unitary`, `fiberUPoincare_trans_cont`, `fiberUTube_real`,
       `fiberUTube_semigroup`, `fiberUTube_lorentz`, `fiberUTube_massGap`,
       `fiber_fourier_spec_all`, `fiber_fourier_spec_perp`):
       For any `0 < Δ` and any Borel `MassShellFiber4D Δ` (`Ξ`, `SigmaFinite ν`, `π : Ξ → M_Δ^+`,
       measure-preserving `ProperOrthochronousLorentz4` action intertwining `π`), the direct-sum
       Hilbert space `WithLp 2 (ℂ × Lp ℂ 2 ν)` is a `SeparableComplexHilbert` satisfying all
       Poincaré representation, translational strong continuity, Streater–Wightman distributional
       Fourier spectral-support, and holomorphic forward-tube mass-gap contraction laws at gap `Δ`.
    2. `P2` (`SpectralConeBorchersBridge`, `groundedCore_of_spectralConeBridge`,
       `excited_of_state_variance_pos`):
       Universal relativistic assembly welding any Euclidean lattice-origin Schwinger family and
       `SpectralConeBorchersBridge` directly into `GroundedYangMills4DCore G L`, together with the
       orthogonal-projection theorem deriving `hExcited_nonempty` from positive state variance.
    3. `P3` (`klMassShellFiber`, `klMassShellFiber_moves`, `klMassShellFiber_excited_nonempty`):
       Lorentz-invariant 4D Källén–Lehmann mass-shell fiber (`klMeasure Δ`, `0 < Δ`), proving
       both `hExcited_nonempty` and genuine spatial-temporal motion `∃ a ψ, U(a, 1) ψ ≠ ψ`
       (complementing the stationary trivial model of `ClaySpecTrivialCore4D`).
    4. `P4` (`subGapFiber_refutes_tube_massGap`):
       Two-sided sharpness control: for `0 < m₀ < Δ`, `klMassShellFiber m₀` obeys all unitary
       Poincaré and positive-energy contraction laws yet strictly violates `hTube_massGap` at `Δ`.

  Honest Scope Boundary (Law 51):
    Classical mathematical physics (`W = 0`: Streater–Wightman 1964, Osterwalder–Schrader 1973/1975).
    Proving the universal spectral-cone bridge and moving relativistic mass-shell Hilbert model does
    not by itself construct `hLattice_origin` with `hPos_variance` for 4D Wilson gauge theory; the
    4D non-abelian continuum mass gap is not proved in this module alone.
  No sorry, no axiom, no native_decide. -/
import Aperanton.LorentzForwardTube4D
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.lambdaSyntax false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 3

open Filter Set Topology MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Aperanton.OffDiagOSWightmanWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecTrivialCore4D
open Aperanton.LorentzForwardTube4D

noncomputable section

/-! ## Part 1. Relativistic Mass-Shell Fiber & `SeparableComplexHilbert` Semigroup (`P1`) -/

/-- **LORENTZ-COVARIANT MASS-SHELL BOREL FIBER (`MassShellFiber4D`, `P1`):**
    A second-countable Borel measure space `(Ξ, ν)` with `SigmaFinite ν`, measurable momentum map
    `π : Ξ → Spacetime4` a.e. supported in `PositiveMassShell4D Δ`, and measure-preserving
    `ProperOrthochronousLorentz4` action intertwining `π`. -/
structure MassShellFiber4D (Δ : ℝ) where
  Ξ : Type
  [instTop : TopologicalSpace Ξ]
  [instSecCount : SecondCountableTopology Ξ]
  [instMeas : MeasurableSpace Ξ]
  [instBorel : BorelSpace Ξ]
  ν : Measure Ξ
  [instSigma : SigmaFinite ν]
  π : Ξ → Spacetime4
  hπ_meas : Measurable π
  hπ_shell : ∀ᵐ ξ ∂ν, π ξ ∈ PositiveMassShell4D Δ
  act : ProperOrthochronousLorentz4 → (Ξ ≃ᵐ Ξ)
  hact_one : ∀ ξ : Ξ, act 1 ξ = ξ
  hact_mul : ∀ (Λ₁ Λ₂ : ProperOrthochronousLorentz4) (ξ : Ξ),
    act (Λ₁ * Λ₂) ξ = act Λ₁ (act Λ₂ ξ)
  hact_mp : ∀ Λ : ProperOrthochronousLorentz4, MeasurePreserving (act Λ) ν ν
  hact_π : ∀ (Λ : ProperOrthochronousLorentz4) (ξ : Ξ),
    π (act Λ ξ) = Matrix.mulVec Λ.mat (π ξ)

attribute [instance] MassShellFiber4D.instTop
  MassShellFiber4D.instSecCount
  MassShellFiber4D.instMeas
  MassShellFiber4D.instBorel
  MassShellFiber4D.instSigma

instance instSeparableSpaceFiberLp {Δ : ℝ} (F : MassShellFiber4D Δ) :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 F.ν) := by
  haveI : MeasurableSpace.CountablyGenerated F.Ξ := BorelSpace.countablyGenerated
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  haveI : SecondCountableTopology (Lp ℂ 2 F.ν) := inferInstance
  infer_instance

instance instSeparableWithLp2Prod {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace (WithLp 2 (E × F)) :=
  (WithLp.toLp_surjective (p := 2) (V := E × F)).denseRange.separableSpace
    (WithLp.prod_continuous_toLp 2 E F)

/-- Direct-sum separable complex Hilbert space `ℂ ⊕_2 L^2(Ξ, ν; ℂ)` of a `MassShellFiber4D`. -/
@[reducible] def fiberHilbert {Δ : ℝ} (F : MassShellFiber4D Δ) : SeparableComplexHilbert where
  carrier := WithLp 2 (ℂ × Lp ℂ 2 F.ν)

/-- Unit vacuum vector `Ω = (1, 0)` in `fiberHilbert F`. -/
def fiberVacuum {Δ : ℝ} (F : MassShellFiber4D Δ) : fiberHilbert F :=
  WithLp.toLp 2 ((1 : ℂ), (0 : Lp ℂ 2 F.ν))

theorem fiberVacuum_norm {Δ : ℝ} (F : MassShellFiber4D Δ) :
    ‖fiberVacuum F‖ = 1 := by
  have hsq : ‖fiberVacuum F‖ ^ 2 = 1 := by
    unfold fiberVacuum
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hnn : 0 ≤ ‖fiberVacuum F‖ := norm_nonneg _
  nlinarith [hsq, hnn]

lemma inner_fiberVacuum_eq {Δ : ℝ} (F : MassShellFiber4D Δ) (ψ : fiberHilbert F) :
    ⟪fiberVacuum F, ψ⟫_ℂ = (WithLp.ofLp ψ).1 := by
  change ⟪(WithLp.toLp 2 ((1 : ℂ), (0 : Lp ℂ 2 F.ν)) : WithLp 2 (ℂ × Lp ℂ 2 F.ν)), ψ⟫_ℂ = _
  rw [WithLp.prod_inner_apply]
  simp

/-- Relativistic mass-hyperboloid Cauchy–Schwarz inequality on `ClosedForwardCone4D`:
    for `0 ≤ Δ`, `p ∈ PositiveMassShell4D Δ`, and `y ∈ ClosedForwardCone4D`,
    `Δ * properTime4D y ≤ minkowskiInner4 p y`. -/
theorem minkowskiInner4_ge_massGap_properTime {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {p y : Spacetime4} (hp : p ∈ PositiveMassShell4D Δ) (hy : y ∈ ClosedForwardCone4D) :
    Δ * properTime4D y ≤ minkowskiInner4 p y := by
  have hp_cone : p ∈ ClosedForwardCone4D := ⟨hp.1.le, (sq_nonneg Δ).trans hp.2⟩
  have hge := properTime4D_add_ge hp_cone hy
  have hsum_cone : p + y ∈ ClosedForwardCone4D := add_mem_closedForwardCone4D hp_cone hy
  have hpt_p : 0 ≤ properTime4D p := Real.sqrt_nonneg _
  have hpt_y : 0 ≤ properTime4D y := Real.sqrt_nonneg _
  have hsq_le : (properTime4D p + properTime4D y) ^ 2 ≤ (properTime4D (p + y)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hpt_p hpt_y) hge 2
  have h1 : (properTime4D (p + y)) ^ 2 = minkowskiSq4 (p + y) :=
    Real.sq_sqrt hsum_cone.2
  have h2 : (properTime4D p) ^ 2 = minkowskiSq4 p := Real.sq_sqrt hp_cone.2
  have h3 : (properTime4D y) ^ 2 = minkowskiSq4 y := Real.sq_sqrt hy.2
  have h4 : minkowskiSq4 (p + y) = minkowskiSq4 p + minkowskiSq4 y + 2 * minkowskiInner4 p y := by
    simp only [minkowskiSq4, minkowskiInner4, Pi.add_apply]
    ring
  have hprod : properTime4D p * properTime4D y ≤ minkowskiInner4 p y := by
    nlinarith [hsq_le, h1, h2, h3, h4]
  have hp_ge : Δ ≤ properTime4D p := by
    rw [properTime4D, ← Real.sqrt_sq hΔ]
    exact Real.sqrt_le_sqrt hp.2
  exact (mul_le_mul_of_nonneg_right hp_ge hpt_y).trans hprod

/-- Clamped forward-cone projection `coneClamp y`: equals `y` for `y ∈ ClosedForwardCone4D`
    and `0` outside, ensuring boundedness of `fiberUTube x y` for all `(x, y)` globally. -/
private def coneClamp (y : Spacetime4) : Spacetime4 :=
  open Classical in
  if y ∈ ClosedForwardCone4D then y else 0

private lemma coneClamp_of_mem {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D) :
    coneClamp y = y := by
  unfold coneClamp
  simp [hy]

private lemma coneClamp_zero : coneClamp 0 = 0 := by
  unfold coneClamp
  simp

private lemma coneClamp_mem (y : Spacetime4) : coneClamp y ∈ ClosedForwardCone4D := by
  unfold coneClamp
  split_ifs with hy
  · exact hy
  · exact ⟨le_rfl, by simp [minkowskiSq4]⟩

/-- Complex forward-tube phase multiplier `exp(i p·x - p·(coneClamp y))` on the fiber `Ξ`. -/
def tubePhaseMult {Δ : ℝ} (F : MassShellFiber4D Δ) (x y : Spacetime4) (ξ : F.Ξ) : ℂ :=
  Complex.exp (Complex.I * (minkowskiInner4 (F.π ξ) x : ℂ) -
    (minkowskiInner4 (F.π ξ) (coneClamp y) : ℂ))

lemma measurable_minkowskiInner4_left (x : Spacetime4) :
    Measurable (fun p : Spacetime4 ↦ minkowskiInner4 p x) := by
  unfold minkowskiInner4
  fun_prop

lemma measurable_tubePhaseMult {Δ : ℝ} (F : MassShellFiber4D Δ) (x y : Spacetime4) :
    Measurable (tubePhaseMult F x y) := by
  unfold tubePhaseMult
  have hm1 : Measurable (fun ξ : F.Ξ ↦ (minkowskiInner4 (F.π ξ) x : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_minkowskiInner4_left x).comp F.hπ_meas)
  have hm2 : Measurable (fun ξ : F.Ξ ↦ (minkowskiInner4 (F.π ξ) (coneClamp y) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_minkowskiInner4_left (coneClamp y)).comp F.hπ_meas)
  exact Complex.measurable_exp.comp ((measurable_const.mul hm1).sub hm2)

lemma norm_tubePhaseMult_eq {Δ : ℝ} (F : MassShellFiber4D Δ) (x y : Spacetime4) (ξ : F.Ξ) :
    ‖tubePhaseMult F x y ξ‖ = Real.exp (-minkowskiInner4 (F.π ξ) (coneClamp y)) := by
  unfold tubePhaseMult
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re]

lemma norm_tubePhaseMult_ae_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ) (x y : Spacetime4) :
    ∀ᵐ ξ ∂F.ν, ‖tubePhaseMult F x y ξ‖ ≤ Real.exp (-Δ * properTime4D (coneClamp y)) := by
  filter_upwards [F.hπ_shell] with ξ hξ
  rw [norm_tubePhaseMult_eq]
  exact Real.exp_le_exp.mpr
    (by linarith [minkowskiInner4_ge_massGap_properTime hΔ hξ (coneClamp_mem y)])

lemma norm_tubePhaseMult_ae_le_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (x y : Spacetime4) :
    ∀ᵐ ξ ∂F.ν, ‖tubePhaseMult F x y ξ‖ ≤ 1 := by
  filter_upwards [norm_tubePhaseMult_ae_le hΔ F x y] with ξ hξ
  refine hξ.trans (Real.exp_le_one_iff.mpr ?_)
  have hpt : 0 ≤ properTime4D (coneClamp y) := Real.sqrt_nonneg _
  nlinarith

private lemma memLp_mult_l2 {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (m : Ξ → ℂ) (hm : Measurable m) (C : ℝ) (hbdd : ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ C) (g : Lp ℂ 2 μ) :
    MemLp (m * (g : Ξ → ℂ)) 2 μ :=
  (Lp.memLp g).of_le_mul (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (by
      filter_upwards [hbdd] with ξ hξ
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))

/-- General bounded measurable multiplier CLM on `Lp ℂ 2 μ`. -/
def boundedMultLpCLM {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (m : Ξ → ℂ) (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mult_l2 m hm C hbdd g).toLp (m * (g : Ξ → ℂ))
      map_add' := fun g₁ g₂ ↦ by
        rw [Lp.ext_iff]
        have h1 := (memLp_mult_l2 m hm C hbdd (g₁ + g₂)).coeFn_toLp
        have h2 := (memLp_mult_l2 m hm C hbdd g₁).coeFn_toLp
        have h3 := (memLp_mult_l2 m hm C hbdd g₂).coeFn_toLp
        filter_upwards [h1, h2, h3, Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add
            ((memLp_mult_l2 m hm C hbdd g₁).toLp _)
            ((memLp_mult_l2 m hm C hbdd g₂).toLp _)]
          with ξ e1 e2 e3 ea eb
        rw [e1, eb, Pi.mul_apply, Pi.add_apply, e2, e3, Pi.mul_apply, Pi.mul_apply, ea,
          Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        have h1 := (memLp_mult_l2 m hm C hbdd (c • g)).coeFn_toLp
        have h2 := (memLp_mult_l2 m hm C hbdd g).coeFn_toLp
        filter_upwards [h1, h2, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_mult_l2 m hm C hbdd g).toLp _)]
          with ξ e1 e2 es1 es2
        rw [e1, es2, Pi.mul_apply, Pi.smul_apply, e2, Pi.mul_apply, es1, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
    C
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hpt_ae : ∀ᵐ ξ ∂μ, ‖(m * (g : Ξ → ℂ)) ξ‖ ≤ ‖(C • (g : Ξ → ℂ)) ξ‖ := by
        filter_upwards [hbdd] with ξ hξ
        rw [Pi.mul_apply, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
      have hmono : eLpNorm (m * (g : Ξ → ℂ)) 2 μ ≤ eLpNorm (C • (g : Ξ → ℂ)) 2 μ :=
        eLpNorm_mono_ae (memLp_mult_l2 m hm C hbdd g).aestronglyMeasurable hpt_ae
      have hsmul : eLpNorm (C • (g : Ξ → ℂ)) 2 μ = ENNReal.ofReal C * eLpNorm g 2 μ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC]
      have hfin : ENNReal.ofReal C * eLpNorm g 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)
      have hle_real := (ENNReal.toReal_le_toReal
        (memLp_mult_l2 m hm C hbdd g).eLpNorm_ne_top hfin).mpr (hsmul ▸ hmono)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hle_real)

lemma coeFn_boundedMultLpCLM {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (m : Ξ → ℂ) (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ C) (g : Lp ℂ 2 μ) :
    boundedMultLpCLM m hm C hC hbdd g =ᵐ[μ] fun ξ ↦ m ξ * g ξ :=
  (memLp_mult_l2 m hm C hbdd g).coeFn_toLp

lemma norm_boundedMultLpCLM_le {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (m : Ξ → ℂ) (hm : Measurable m) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ C) (g : Lp ℂ 2 μ) :
    ‖boundedMultLpCLM m hm C hC hbdd g‖ ≤ C * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ hC _ |> fun h ↦
    (ContinuousLinearMap.le_opNorm _ g).trans (mul_le_mul_of_nonneg_right h (norm_nonneg g))

/-- Direct-sum CLM constructor `(A, B)` on `WithLp 2 (ℂ × Lp ℂ 2 ν)`. -/
def prodWithLp2CLM {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) :
    WithLp 2 (ℂ × E) →L[ℂ] WithLp 2 (ℂ × E) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (A (WithLp.ofLp v).1, B (WithLp.ofLp v).2)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective
        ext <;> simp [map_add]
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective
        ext
        · simpa [smul_eq_mul] using A.map_smul c (WithLp.ofLp v).1
        · simp [map_smul] }
    (‖A‖ + ‖B‖)
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hv1 : ‖(WithLp.ofLp v).1‖ ≤ ‖v‖ := by
        have hsq : ‖v‖ ^ 2 = ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 v
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).1, sq_nonneg ‖(WithLp.ofLp v).2‖]
      have hv2 : ‖(WithLp.ofLp v).2‖ ≤ ‖v‖ := by
        have hsq : ‖v‖ ^ 2 = ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 v
        nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).2, sq_nonneg ‖(WithLp.ofLp v).1‖]
      have ha : ‖A (WithLp.ofLp v).1‖ ≤ ‖A‖ * ‖v‖ :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv1 (norm_nonneg A))
      have hb : ‖B (WithLp.ofLp v).2‖ ≤ ‖B‖ * ‖v‖ :=
        (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv2 (norm_nonneg B))
      have hsq_out : ‖(WithLp.toLp 2 (A (WithLp.ofLp v).1, B (WithLp.ofLp v).2) : WithLp 2 (ℂ × E))‖ ^ 2 =
          ‖A (WithLp.ofLp v).1‖ ^ 2 + ‖B (WithLp.ofLp v).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (A (WithLp.ofLp v).1, B (WithLp.ofLp v).2))
      have hsum_sq : ‖A (WithLp.ofLp v).1‖ ^ 2 + ‖B (WithLp.ofLp v).2‖ ^ 2 ≤
          ((‖A‖ + ‖B‖) * ‖v‖) ^ 2 := by
        have ha2 : ‖A (WithLp.ofLp v).1‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ha 2
        have hb2 : ‖B (WithLp.ofLp v).2‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        have hcross : 0 ≤ (‖A‖ * ‖B‖) * ‖v‖ ^ 2 :=
          mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (sq_nonneg ‖v‖)
        linarith [ha2, hb2, hcross,
          show ((‖A‖ + ‖B‖) * ‖v‖) ^ 2 = (‖A‖ * ‖v‖) ^ 2 + (‖B‖ * ‖v‖) ^ 2 + 2 * ((‖A‖ * ‖B‖) * ‖v‖ ^ 2) by ring]
      have hnn : 0 ≤ (‖A‖ + ‖B‖) * ‖v‖ := mul_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_nonneg v)
      nlinarith [norm_nonneg (WithLp.toLp 2 (A (WithLp.ofLp v).1, B (WithLp.ofLp v).2) : WithLp 2 (ℂ × E)),
        hsq_out, hsum_sq])

@[simp]
lemma ofLp_prodWithLp2CLM {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) (v : WithLp 2 (ℂ × E)) :
    WithLp.ofLp (prodWithLp2CLM A B v) = (A (WithLp.ofLp v).1, B (WithLp.ofLp v).2) := rfl

@[simp]
lemma ofLp_fst_prodWithLp2CLM {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) (v : WithLp 2 (ℂ × E)) :
    (WithLp.ofLp (prodWithLp2CLM A B v)).1 = A (WithLp.ofLp v).1 := rfl

@[simp]
lemma ofLp_snd_prodWithLp2CLM {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) (v : WithLp 2 (ℂ × E)) :
    (WithLp.ofLp (prodWithLp2CLM A B v)).2 = B (WithLp.ofLp v).2 := rfl

@[simp]
lemma prodWithLp2CLM_fst {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) (v : WithLp 2 (ℂ × E)) :
    (prodWithLp2CLM A B v).fst = A v.fst := rfl

@[simp]
lemma prodWithLp2CLM_snd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℂ →L[ℂ] ℂ) (B : E →L[ℂ] E) (v : WithLp 2 (ℂ × E)) :
    (prodWithLp2CLM A B v).snd = B v.snd := rfl

/-- Forward-tube contraction operator `fiberUTube` on `fiberHilbert F` (`0 ≤ Δ`). -/
def fiberUTube {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (x y : Spacetime4) : fiberHilbert F →L[ℂ] fiberHilbert F :=
  prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ)
    (boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y)
      (Real.exp (-Δ * properTime4D (coneClamp y))) (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F x y))

/-- Unitary Lorentz pullback `g ↦ g ∘ act Λ⁻¹` on `Lp ℂ 2 F.ν`. -/
def lorentzLpCLM {Δ : ℝ} (F : MassShellFiber4D Δ) (Λ : ProperOrthochronousLorentz4) :
    Lp ℂ 2 F.ν →L[ℂ] Lp ℂ 2 F.ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ (F.act Λ⁻¹) (F.hact_mp Λ⁻¹)).toContinuousLinearMap

/-- Unitary Poincaré representation `fiberUPoincare` on `fiberHilbert F` (`0 ≤ Δ`). -/
def fiberUPoincare {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (g : PoincareProper4D) : fiberHilbert F →L[ℂ] fiberHilbert F :=
  (fiberUTube hΔ F g.a 0).comp (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g.Λ))

theorem fiberUTube_real {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ) (x : Spacetime4) :
    fiberUTube hΔ F x 0 = fiberUPoincare hΔ F ⟨x, 1⟩ := by
  have harg : ∀ ψ : fiberHilbert F, lorentzLpCLM F 1 ψ.snd = ψ.snd := by
    intro ψ
    unfold lorentzLpCLM
    change Lp.compMeasurePreserving (F.act (1 : ProperOrthochronousLorentz4)⁻¹)
      (F.hact_mp (1 : ProperOrthochronousLorentz4)⁻¹) ψ.snd = ψ.snd
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_compMeasurePreserving ψ.snd (F.hact_mp (1 : ProperOrthochronousLorentz4)⁻¹)] with ξ hξ
    rw [inv_one] at hξ
    simpa [Function.comp_apply, F.hact_one] using hξ
  ext ψ : 1
  dsimp only [fiberUPoincare, ContinuousLinearMap.comp_apply]
  congr 1
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · rw [ofLp_snd_prodWithLp2CLM]
    exact (harg ψ).symm

theorem fiberUPoincare_one {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ) :
    fiberUPoincare hΔ F 1 = ContinuousLinearMap.id ℂ (fiberHilbert F) := by
  change fiberUPoincare hΔ F ⟨0, 1⟩ = _
  rw [← fiberUTube_real hΔ F 0]
  ext ψ : 1
  apply WithLp.ofLp_injective
  ext
  · rfl
  · simp [fiberUTube]
    have hc := coeFn_boundedMultLpCLM (tubePhaseMult F 0 0) (measurable_tubePhaseMult F 0 0)
      (Real.exp (-Δ * properTime4D (coneClamp 0))) (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F 0 0) ψ.snd
    filter_upwards [hc] with ξ hξ
    simp only [neg_mul] at hξ
    rw [hξ]
    have hm1 : tubePhaseMult F 0 0 ξ = 1 := by
      unfold tubePhaseMult
      rw [coneClamp_zero]
      simp [minkowskiInner4]
    rw [hm1, one_mul]

theorem fiberUPoincare_vacuum {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (g : PoincareProper4D) :
    fiberUPoincare hΔ F g (fiberVacuum F) = fiberVacuum F := by
  apply WithLp.ofLp_injective
  ext
  · rfl
  · simp [fiberUPoincare, fiberUTube, fiberVacuum, lorentzLpCLM]

theorem fiberUTube_semigroup {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (x₁ y₁ x₂ y₂ : Spacetime4)
    (hy₁ : y₁ ∈ ClosedForwardCone4D) (hy₂ : y₂ ∈ ClosedForwardCone4D) :
    fiberUTube hΔ F (x₁ + x₂) (y₁ + y₂) =
      (fiberUTube hΔ F x₁ y₁).comp (fiberUTube hΔ F x₂ y₂) := by
  have hy12 : y₁ + y₂ ∈ ClosedForwardCone4D := add_mem_closedForwardCone4D hy₁ hy₂
  ext ψ : 1
  apply WithLp.ofLp_injective
  ext
  · rfl
  · simp [fiberUTube]
    have hL := coeFn_boundedMultLpCLM (tubePhaseMult F (x₁ + x₂) (y₁ + y₂))
      (measurable_tubePhaseMult F (x₁ + x₂) (y₁ + y₂)) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F (x₁ + x₂) (y₁ + y₂)) ψ.snd
    let g₂ := boundedMultLpCLM (tubePhaseMult F x₂ y₂) (measurable_tubePhaseMult F x₂ y₂) _
      (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x₂ y₂) ψ.snd
    have hR1 := coeFn_boundedMultLpCLM (tubePhaseMult F x₁ y₁) (measurable_tubePhaseMult F x₁ y₁) _
      (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x₁ y₁) g₂
    have hR2 := coeFn_boundedMultLpCLM (tubePhaseMult F x₂ y₂) (measurable_tubePhaseMult F x₂ y₂) _
      (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x₂ y₂) ψ.snd
    filter_upwards [hL, hR1, hR2] with ξ eL eR1 eR2
    simp only [neg_mul, g₂] at eL eR1 eR2
    rw [eL, eR1, eR2, ← mul_assoc]
    congr 1
    unfold tubePhaseMult
    rw [coneClamp_of_mem hy₁, coneClamp_of_mem hy₂, coneClamp_of_mem hy12, ← Complex.exp_add]
    congr 1
    simp only [minkowskiInner4, Pi.add_apply]
    push_cast; ring

theorem fiberUTube_lorentz {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4)
    (hy : y ∈ ClosedForwardCone4D) :
    (fiberUPoincare hΔ F ⟨0, Λ⟩).comp
        ((fiberUTube hΔ F x y).comp (fiberUPoincare hΔ F ⟨0, Λ⁻¹⟩)) =
      fiberUTube hΔ F (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y) := by
  have hyΛ : Matrix.mulVec Λ.mat y ∈ ClosedForwardCone4D := mem_closedForwardCone4D_mulVec Λ hy
  have hU0 : ∀ Λ' : ProperOrthochronousLorentz4,
      fiberUPoincare hΔ F ⟨0, Λ'⟩ = prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F Λ') := by
    intro Λ'
    ext v : 1
    apply WithLp.ofLp_injective
    ext
    · rfl
    · simp [fiberUPoincare, fiberUTube]
      have hc := coeFn_boundedMultLpCLM (tubePhaseMult F 0 0) (measurable_tubePhaseMult F 0 0) _
        (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F 0 0) (lorentzLpCLM F Λ' v.snd)
      filter_upwards [hc] with ξ hξ
      simp only [neg_mul] at hξ
      rw [hξ]
      have hm1 : tubePhaseMult F 0 0 ξ = 1 := by
        unfold tubePhaseMult; rw [coneClamp_zero]; simp [minkowskiInner4]
      rw [hm1, one_mul]
  rw [hU0 Λ, hU0 Λ⁻¹]
  ext ψ : 1
  apply WithLp.ofLp_injective
  ext
  · rfl
  · dsimp only [fiberUTube, lorentzLpCLM, ContinuousLinearMap.comp_apply, ofLp_snd_prodWithLp2CLM]
    let g_inv := Lp.compMeasurePreserving (F.act Λ⁻¹⁻¹) (F.hact_mp Λ⁻¹⁻¹) ψ.snd
    let g_mid := boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y) _
      (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x y) g_inv
    change (Lp.compMeasurePreserving (F.act Λ⁻¹) (F.hact_mp Λ⁻¹) g_mid : F.Ξ → ℂ) =ᵐ[F.ν] _
    have h1 := Lp.coeFn_compMeasurePreserving g_mid (F.hact_mp Λ⁻¹)
    have h2 := (F.hact_mp Λ⁻¹).quasiMeasurePreserving.ae
      (coeFn_boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y) _
        (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x y) g_inv)
    have h3 := (F.hact_mp Λ⁻¹).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving ψ.snd (F.hact_mp Λ⁻¹⁻¹))
    have hR := coeFn_boundedMultLpCLM (tubePhaseMult F (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y))
      (measurable_tubePhaseMult F _ _) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F _ _) ψ.snd
    filter_upwards [h1, h2, h3, hR] with ξ e1 e2 e3 eR
    have e1' : (Lp.compMeasurePreserving (F.act Λ⁻¹) (F.hact_mp Λ⁻¹) g_mid : F.Ξ → ℂ) ξ =
        g_mid (F.act Λ⁻¹ ξ) := e1
    have e2' : g_mid (F.act Λ⁻¹ ξ) =
        tubePhaseMult F x y (F.act Λ⁻¹ ξ) * g_inv (F.act Λ⁻¹ ξ) := e2
    have e3' : g_inv (F.act Λ⁻¹ ξ) = ψ.snd (F.act Λ⁻¹⁻¹ (F.act Λ⁻¹ ξ)) := e3
    have eR' : (boundedMultLpCLM (tubePhaseMult F (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y))
        (measurable_tubePhaseMult F _ _) _ (Real.exp_pos _).le
        (norm_tubePhaseMult_ae_le hΔ F _ _) ψ.ofLp.2 : F.Ξ → ℂ) ξ =
        tubePhaseMult F (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y) ξ * ψ.snd ξ := eR
    rw [e1', e2', e3', eR']
    have hact_cancel : F.act Λ⁻¹⁻¹ (F.act Λ⁻¹ ξ) = ξ := by
      rw [inv_inv, ← F.hact_mul Λ Λ⁻¹ ξ, mul_inv_cancel, F.hact_one]
    rw [hact_cancel]
    congr 1
    unfold tubePhaseMult
    rw [coneClamp_of_mem hy, coneClamp_of_mem hyΛ, F.hact_π Λ⁻¹ ξ]
    have hmx : minkowskiInner4 (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) x =
        minkowskiInner4 (F.π ξ) (Matrix.mulVec Λ.mat x) := by
      have hm := minkowskiInner4_mulVec Λ (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) x
      have hmul : Matrix.mulVec Λ.mat (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) = F.π ξ := by
        change Matrix.mulVec Λ.mat (Matrix.mulVec Λ.invMat (F.π ξ)) = _
        rw [Matrix.mulVec_mulVec, Λ.hmul_inv, Matrix.one_mulVec]
      rw [hmul] at hm
      exact hm.symm
    have hmy : minkowskiInner4 (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) y =
        minkowskiInner4 (F.π ξ) (Matrix.mulVec Λ.mat y) := by
      have hm := minkowskiInner4_mulVec Λ (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) y
      have hmul : Matrix.mulVec Λ.mat (Matrix.mulVec (Λ⁻¹).mat (F.π ξ)) = F.π ξ := by
        change Matrix.mulVec Λ.mat (Matrix.mulVec Λ.invMat (F.π ξ)) = _
        rw [Matrix.mulVec_mulVec, Λ.hmul_inv, Matrix.one_mulVec]
      rw [hmul] at hm
      exact hm.symm
    rw [hmx, hmy]

theorem fiberUPoincare_mul {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (g₁ g₂ : PoincareProper4D) :
    fiberUPoincare hΔ F (g₁ * g₂) = (fiberUPoincare hΔ F g₁).comp (fiberUPoincare hΔ F g₂) := by
  have hzero_cone : (0 : Spacetime4) ∈ ClosedForwardCone4D := ⟨le_rfl, by simp [minkowskiSq4]⟩
  have hconj := fiberUTube_lorentz hΔ F g₁.Λ g₂.a 0 hzero_cone
  have hmul_zero : Matrix.mulVec g₁.Λ.mat (0 : Spacetime4) = 0 := Matrix.mulVec_zero _
  rw [hmul_zero] at hconj
  have hLor_mul : ∀ Λ₁ Λ₂ : ProperOrthochronousLorentz4,
      (lorentzLpCLM F Λ₁).comp (lorentzLpCLM F Λ₂) = lorentzLpCLM F (Λ₁ * Λ₂) := by
    intro Λ₁ Λ₂
    ext v : 1
    change Lp.compMeasurePreserving (F.act Λ₁⁻¹) (F.hact_mp Λ₁⁻¹)
        (Lp.compMeasurePreserving (F.act Λ₂⁻¹) (F.hact_mp Λ₂⁻¹) v) =
      Lp.compMeasurePreserving (F.act (Λ₁ * Λ₂)⁻¹) (F.hact_mp (Λ₁ * Λ₂)⁻¹) v
    rw [Lp.ext_iff]
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (F.act Λ₂⁻¹) (F.hact_mp Λ₂⁻¹) v) (F.hact_mp Λ₁⁻¹)
    have h2 := (F.hact_mp Λ₁⁻¹).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving v (F.hact_mp Λ₂⁻¹))
    have h3 := Lp.coeFn_compMeasurePreserving v (F.hact_mp (Λ₁ * Λ₂)⁻¹)
    filter_upwards [h1, h2, h3] with ξ e1 e2 e3
    have e1' : (Lp.compMeasurePreserving (F.act Λ₁⁻¹) (F.hact_mp Λ₁⁻¹)
        (Lp.compMeasurePreserving (F.act Λ₂⁻¹) (F.hact_mp Λ₂⁻¹) v)) ξ =
        (Lp.compMeasurePreserving (F.act Λ₂⁻¹) (F.hact_mp Λ₂⁻¹) v) (F.act Λ₁⁻¹ ξ) := e1
    have e2' : (Lp.compMeasurePreserving (F.act Λ₂⁻¹) (F.hact_mp Λ₂⁻¹) v) (F.act Λ₁⁻¹ ξ) =
        v (F.act Λ₂⁻¹ (F.act Λ₁⁻¹ ξ)) := e2
    have e3' : (Lp.compMeasurePreserving (F.act (Λ₁ * Λ₂)⁻¹) (F.hact_mp (Λ₁ * Λ₂)⁻¹) v) ξ =
        v (F.act (Λ₁ * Λ₂)⁻¹ ξ) := e3
    rw [e1', e2', e3', _root_.mul_inv_rev, F.hact_mul]
  have hU0 : ∀ Λ' : ProperOrthochronousLorentz4,
      prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F Λ') =
        fiberUPoincare hΔ F ⟨0, Λ'⟩ := by
    intro Λ'
    ext v : 1
    apply WithLp.ofLp_injective
    ext
    · rfl
    · simp [fiberUPoincare, fiberUTube]
      have hc := coeFn_boundedMultLpCLM (tubePhaseMult F 0 0) (measurable_tubePhaseMult F 0 0) _
        (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F 0 0) (lorentzLpCLM F Λ' v.snd)
      filter_upwards [hc] with ξ hξ
      simp only [neg_mul] at hξ
      rw [hξ]
      have hm1 : tubePhaseMult F 0 0 ξ = 1 := by
        unfold tubePhaseMult; rw [coneClamp_zero]; simp [minkowskiInner4]
      rw [hm1, one_mul]
  change (fiberUTube hΔ F (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) 0).comp
      (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F (g₁.Λ * g₂.Λ))) =
    ((fiberUTube hΔ F g₁.a 0).comp (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g₁.Λ))).comp
      ((fiberUTube hΔ F g₂.a 0).comp (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g₂.Λ)))
  have hsemi := fiberUTube_semigroup hΔ F g₁.a 0 (Matrix.mulVec g₁.Λ.mat g₂.a) 0 hzero_cone hzero_cone
  rw [add_zero] at hsemi
  rw [hsemi, ← hLor_mul g₁.Λ g₂.Λ]
  have hprod_comp : ∀ B₁ B₂ : Lp ℂ 2 F.ν →L[ℂ] Lp ℂ 2 F.ν,
      prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (B₁.comp B₂) =
        (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) B₁).comp
          (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) B₂) := by
    intro B₁ B₂; ext v : 1; apply WithLp.ofLp_injective; ext <;> rfl
  rw [hprod_comp, ← hconj, ← hU0 g₁.Λ, ← hU0 g₁.Λ⁻¹]
  have hid_inv : (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g₁.Λ⁻¹)).comp
      (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g₁.Λ)) =
      ContinuousLinearMap.id ℂ (fiberHilbert F) := by
    rw [← hprod_comp, hLor_mul, inv_mul_cancel, hU0 1]
    have h01 : (⟨0, 1⟩ : PoincareProper4D) = 1 := rfl
    rw [h01, fiberUPoincare_one]
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply]
  have happ := DFunLike.congr_fun hid_inv (prodWithLp2CLM (ContinuousLinearMap.id ℂ ℂ) (lorentzLpCLM F g₂.Λ) v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
  rw [happ]

theorem fiberUPoincare_unitary {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (g : PoincareProper4D) (φ ψ : fiberHilbert F) :
    ⟪fiberUPoincare hΔ F g φ, fiberUPoincare hΔ F g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  dsimp only [fiberUPoincare, fiberUTube, fiberHilbert]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [ContinuousLinearMap.comp_apply, prodWithLp2CLM_fst, prodWithLp2CLM_snd,
    ofLp_fst_prodWithLp2CLM, ofLp_snd_prodWithLp2CLM, ContinuousLinearMap.id_apply]
  congr 1
  let u := lorentzLpCLM F g.Λ (WithLp.ofLp φ).2
  let v := lorentzLpCLM F g.Λ (WithLp.ofLp ψ).2
  have h_lor : ⟪u, v⟫_ℂ = ⟪(WithLp.ofLp φ).2, (WithLp.ofLp ψ).2⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hc_u := Lp.coeFn_compMeasurePreserving (WithLp.ofLp φ).2 (F.hact_mp g.Λ⁻¹)
    have hc_v := Lp.coeFn_compMeasurePreserving (WithLp.ofLp ψ).2 (F.hact_mp g.Λ⁻¹)
    have hint_eq : (∫ ξ : F.Ξ, ⟪u ξ, v ξ⟫_ℂ ∂F.ν) =
        ∫ ξ : F.Ξ, ⟪(WithLp.ofLp φ).2 (F.act g.Λ⁻¹ ξ), (WithLp.ofLp ψ).2 (F.act g.Λ⁻¹ ξ)⟫_ℂ ∂F.ν := by
      refine integral_congr_ae ?_
      filter_upwards [hc_u, hc_v] with ξ eu ev
      have eu' : u ξ = (WithLp.ofLp φ).2 (F.act g.Λ⁻¹ ξ) := eu
      have ev' : v ξ = (WithLp.ofLp ψ).2 (F.act g.Λ⁻¹ ξ) := ev
      rw [eu', ev']
    rw [hint_eq]
    exact (F.hact_mp g.Λ⁻¹).integral_comp (F.act g.Λ⁻¹).measurableEmbedding
      (fun ξ ↦ ⟪(WithLp.ofLp φ).2 ξ, (WithLp.ofLp ψ).2 ξ⟫_ℂ)
  rw [← h_lor, L2.inner_def, L2.inner_def]
  have hu := coeFn_boundedMultLpCLM (tubePhaseMult F g.a 0) (measurable_tubePhaseMult F g.a 0) _
    (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F g.a 0) u
  have hv := coeFn_boundedMultLpCLM (tubePhaseMult F g.a 0) (measurable_tubePhaseMult F g.a 0) _
    (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F g.a 0) v
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with ξ eu ev
  rw [eu, ev, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  have hnorm1 : starRingEnd ℂ (tubePhaseMult F g.a 0 ξ) * tubePhaseMult F g.a 0 ξ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_tubePhaseMult_eq, coneClamp_zero]
    simp [minkowskiInner4]
  linear_combination (v ξ) * starRingEnd ℂ (u ξ) * hnorm1

theorem fiberUPoincare_trans_cont {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (ψ : fiberHilbert F) :
    Continuous (fun a : Spacetime4 ↦ fiberUPoincare hΔ F ⟨a, 1⟩ ψ) := by
  have heq : (fun a : Spacetime4 ↦ fiberUPoincare hΔ F ⟨a, 1⟩ ψ) =
      fun a : Spacetime4 ↦ fiberUTube hΔ F a 0 ψ :=
    funext fun a ↦ (DFunLike.congr_fun (fiberUTube_real hΔ F a) ψ).symm
  rw [heq]
  refine SeqContinuous.continuous fun aseq a₀ haseq ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g := (WithLp.ofLp ψ).2
  let T : Spacetime4 → Lp ℂ 2 F.ν := fun a ↦
    boundedMultLpCLM (tubePhaseMult F a 0) (measurable_tubePhaseMult F a 0) _
      (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F a 0) g
  have hnorm_eq : ∀ n : ℕ,
      ‖fiberUTube hΔ F (aseq n) 0 ψ - fiberUTube hΔ F a₀ 0 ψ‖ = ‖T (aseq n) - T a₀‖ := by
    intro n
    let diff_n := fiberUTube hΔ F (aseq n) 0 ψ - fiberUTube hΔ F a₀ 0 ψ
    have hsq : ‖diff_n‖ ^ 2 = ‖(WithLp.ofLp diff_n).1‖ ^ 2 + ‖(WithLp.ofLp diff_n).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 diff_n
    have hfst : (WithLp.ofLp diff_n).1 = 0 := by
      change (WithLp.ofLp ψ).1 - (WithLp.ofLp ψ).1 = 0
      exact sub_self _
    have hsnd : (WithLp.ofLp diff_n).2 = T (aseq n) - T a₀ := rfl
    rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg diff_n, norm_nonneg (T (aseq n) - T a₀), hsq]
  have hfun : (fun n : ℕ ↦ ‖fiberUTube hΔ F (aseq n) 0 ψ - fiberUTube hΔ F a₀ 0 ψ‖) =
      fun n ↦ ‖T (aseq n) - T a₀‖ := funext hnorm_eq
  dsimp only [Function.comp_apply]
  rw [hfun]
  suffices hsq_tend : Tendsto (fun n : ℕ ↦ ‖T (aseq n) - T a₀‖ ^ 2) atTop (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hsq_int : ∀ n : ℕ, ‖T (aseq n) - T a₀‖ ^ 2 =
      ∫ ξ : F.Ξ, ‖(tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ‖ ^ 2 ∂F.ν := by
    intro n
    let d := T (aseq n) - T a₀
    have hd_sq : ‖d‖ ^ 2 = (⟪d, d⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) d
    rw [hd_sq, L2.inner_def]
    have hre := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) d d)).symm
    dsimp only [Complex.reCLM_apply, Function.comp_apply] at hre
    rw [hre]
    have hc_n := coeFn_boundedMultLpCLM (tubePhaseMult F (aseq n) 0)
      (measurable_tubePhaseMult F (aseq n) 0) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F (aseq n) 0) g
    have hc_0 := coeFn_boundedMultLpCLM (tubePhaseMult F a₀ 0)
      (measurable_tubePhaseMult F a₀ 0) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ F a₀ 0) g
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (T (aseq n)) (T a₀), hc_n, hc_0] with ξ es en e0
    have hdξ : d ξ = (tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ := by
      change (T (aseq n) - T a₀) ξ = _
      rw [es, Pi.sub_apply, en, e0, sub_mul]
    change RCLike.re ⟪d ξ, d ξ⟫_ℂ = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hdξ]
  simp_rw [hsq_int]
  have hg_sq : Integrable (fun ξ : F.Ξ ↦ 4 * ‖g ξ‖ ^ 2) F.ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).const_mul 4
  have hzero_int : (0 : ℝ) = ∫ _ξ : F.Ξ, (0 : ℝ) ∂F.ν := by simp
  rw [hzero_int]
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ 4 * ‖g ξ‖ ^ 2) ?_ hg_sq ?_ ?_
  · intro n
    exact (((measurable_tubePhaseMult F (aseq n) 0).sub
      (measurable_tubePhaseMult F a₀ 0)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)).norm.pow 2
  · intro n
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hm_n : ‖tubePhaseMult F (aseq n) 0 ξ‖ = 1 := by
      rw [norm_tubePhaseMult_eq, coneClamp_zero]; simp [minkowskiInner4]
    have hm_0 : ‖tubePhaseMult F a₀ 0 ξ‖ = 1 := by
      rw [norm_tubePhaseMult_eq, coneClamp_zero]; simp [minkowskiInner4]
    have htri : ‖tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ‖ ≤ 2 := by
      calc ‖tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ‖
          ≤ ‖tubePhaseMult F (aseq n) 0 ξ‖ + ‖tubePhaseMult F a₀ 0 ξ‖ := norm_sub_le _ _
        _ = 2 := by rw [hm_n, hm_0]; norm_num
    have hsq4 : ‖tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ‖ ^ 2 ≤ 4 := by
      calc ‖tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ‖ ^ 2
          ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = 4 := by norm_num
    exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hcont : Continuous (fun a : Spacetime4 ↦
        ‖(tubePhaseMult F a 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ‖ ^ 2) := by
      unfold tubePhaseMult minkowskiInner4
      simp only [coneClamp_zero]
      fun_prop
    have ht : Tendsto
        (fun n : ℕ ↦ ‖(tubePhaseMult F (aseq n) 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ‖ ^ 2)
        atTop (𝓝 (‖(tubePhaseMult F a₀ 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ‖ ^ 2)) :=
      (hcont.tendsto a₀).comp haseq
    have h0 : ‖(tubePhaseMult F a₀ 0 ξ - tubePhaseMult F a₀ 0 ξ) * g ξ‖ ^ 2 = 0 := by
      simp [sub_self]
    rwa [h0] at ht

/-- **FORWARD-TUBE MASS-GAP CONTRACTION (`fiberUTube_massGap`, `P1`):**
    On `Ω^⊥`, `‖fiberUTube hΔ F x y ψ‖ ≤ exp(-Δ * properTime4D y) * ‖ψ‖` for all `y ∈ ClosedForwardCone4D`. -/
theorem fiberUTube_massGap {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (ψ : fiberHilbert F) (x y : Spacetime4)
    (hperp : ⟪fiberVacuum F, ψ⟫_ℂ = 0) (hy : y ∈ ClosedForwardCone4D) :
    ‖fiberUTube hΔ F x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ := by
  have hψ1 : (WithLp.ofLp ψ).1 = 0 := by rwa [inner_fiberVacuum_eq] at hperp
  have hnorm_ψ : ‖ψ‖ = ‖(WithLp.ofLp ψ).2‖ := by
    have hsq : ‖ψ‖ ^ 2 = ‖(WithLp.ofLp ψ).1‖ ^ 2 + ‖(WithLp.ofLp ψ).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 ψ
    rw [hψ1, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.ofLp ψ).2, hsq]
  have hnorm_out : ‖fiberUTube hΔ F x y ψ‖ =
      ‖boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y)
        (Real.exp (-Δ * properTime4D (coneClamp y))) (Real.exp_pos _).le
        (norm_tubePhaseMult_ae_le hΔ F x y) (WithLp.ofLp ψ).2‖ := by
    have hsq : ‖fiberUTube hΔ F x y ψ‖ ^ 2 =
        ‖(WithLp.ofLp (fiberUTube hΔ F x y ψ)).1‖ ^ 2 +
          ‖(WithLp.ofLp (fiberUTube hΔ F x y ψ)).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (fiberUTube hΔ F x y ψ)
    have h1 : (WithLp.ofLp (fiberUTube hΔ F x y ψ)).1 = 0 := by
      change (WithLp.ofLp ψ).1 = 0; exact hψ1
    have h2 : (WithLp.ofLp (fiberUTube hΔ F x y ψ)).2 =
        boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y)
          (Real.exp (-Δ * properTime4D (coneClamp y))) (Real.exp_pos _).le
          (norm_tubePhaseMult_ae_le hΔ F x y) (WithLp.ofLp ψ).2 := rfl
    rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg (fiberUTube hΔ F x y ψ),
      norm_nonneg (boundedMultLpCLM (tubePhaseMult F x y) (measurable_tubePhaseMult F x y)
        (Real.exp (-Δ * properTime4D (coneClamp y))) (Real.exp_pos _).le
        (norm_tubePhaseMult_ae_le hΔ F x y) (WithLp.ofLp ψ).2), hsq]
  rw [hnorm_out, hnorm_ψ]
  have hb := norm_boundedMultLpCLM_le (tubePhaseMult F x y) (measurable_tubePhaseMult F x y)
    (Real.exp (-Δ * properTime4D (coneClamp y))) (Real.exp_pos _).le
    (norm_tubePhaseMult_ae_le hΔ F x y) (WithLp.ofLp ψ).2
  exact hb.trans (by rw [coneClamp_of_mem hy])

/-- Exact Fubini decomposition of `∫ x, f(x) ⟪φ, U(x, 1) ψ⟫` into vacuum and `PositiveMassShell4D`
    Fourier components. -/
lemma fiber_fourier_pairing_eq {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (φ ψ : fiberHilbert F) (f : SchwartzMap Spacetime4 ℂ) :
    (∫ x : Spacetime4, f x * ⟪φ, fiberUPoincare hΔ F ⟨x, 1⟩ ψ⟫_ℂ) =
      star (WithLp.ofLp φ).1 * (WithLp.ofLp ψ).1 * minkowskiFourier f 0 +
        ∫ ξ : F.Ξ, inner ℂ ((WithLp.ofLp φ).2 ξ) ((WithLp.ofLp ψ).2 ξ) *
          minkowskiFourier f (F.π ξ) ∂F.ν := by
  let c₀ : ℂ := star (WithLp.ofLp φ).1 * (WithLp.ofLp ψ).1
  let w : F.Ξ → ℂ := fun ξ ↦ inner ℂ ((WithLp.ofLp φ).2 ξ) ((WithLp.ofLp ψ).2 ξ)
  have hw_int : Integrable w F.ν := L2.integrable_inner (WithLp.ofLp φ).2 (WithLp.ofLp ψ).2
  have hf_int : Integrable (fun x : Spacetime4 ↦ f x) volume := f.integrable (μ := volume)
  have hinner_x : ∀ x : Spacetime4,
      ⟪φ, fiberUPoincare hΔ F ⟨x, 1⟩ ψ⟫_ℂ =
        c₀ + ∫ ξ : F.Ξ, w ξ * Complex.exp (Complex.I * (minkowskiInner4 (F.π ξ) x : ℂ)) ∂F.ν := by
    intro x
    rw [← fiberUTube_real hΔ F x]
    dsimp only [fiberHilbert]
    rw [WithLp.prod_inner_apply]
    simp only [fiberUTube, prodWithLp2CLM_fst, prodWithLp2CLM_snd,
      ofLp_fst_prodWithLp2CLM, ofLp_snd_prodWithLp2CLM, ContinuousLinearMap.id_apply, c₀]
    congr 1
    · exact mul_comm _ _
    · rw [L2.inner_def]
      have hc := coeFn_boundedMultLpCLM (tubePhaseMult F x 0) (measurable_tubePhaseMult F x 0) _
        (Real.exp_pos _).le (norm_tubePhaseMult_ae_le hΔ F x 0) (WithLp.ofLp ψ).2
      refine integral_congr_ae ?_
      filter_upwards [hc] with ξ hξ
      rw [hξ]
      have htm : tubePhaseMult F x 0 ξ =
          Complex.exp (Complex.I * (minkowskiInner4 (F.π ξ) x : ℂ)) := by
        unfold tubePhaseMult; rw [coneClamp_zero]; simp [minkowskiInner4]
      rw [htm]
      simp only [w, RCLike.inner_apply]
      ring
  let H : Spacetime4 × F.Ξ → ℂ := fun q ↦
    f q.1 * (w q.2 * Complex.exp (Complex.I * (minkowskiInner4 (F.π q.2) q.1 : ℂ)))
  have hH_int : Integrable H (volume.prod F.ν) := by
    have hdom : Integrable (fun q : Spacetime4 × F.Ξ ↦ ‖f q.1‖ * ‖w q.2‖) (volume.prod F.ν) :=
      hf_int.norm.mul_prod hw_int.norm
    have hph_meas : Measurable (fun q : Spacetime4 × F.Ξ ↦
        Complex.exp (Complex.I * (minkowskiInner4 (F.π q.2) q.1 : ℂ))) := by
      refine Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
      unfold minkowskiInner4
      have hp : Measurable (fun q : Spacetime4 × F.Ξ ↦ F.π q.2) := F.hπ_meas.comp measurable_snd
      have hx : Measurable (fun q : Spacetime4 × F.Ξ ↦ q.1) := measurable_fst
      have hp0 := (measurable_pi_apply 0).comp hp
      have hp1 := (measurable_pi_apply 1).comp hp
      have hp2 := (measurable_pi_apply 2).comp hp
      have hp3 := (measurable_pi_apply 3).comp hp
      have hx0 := (measurable_pi_apply 0).comp hx
      have hx1 := (measurable_pi_apply 1).comp hx
      have hx2 := (measurable_pi_apply 2).comp hx
      have hx3 := (measurable_pi_apply 3).comp hx
      exact (((hp0.mul hx0).sub (hp1.mul hx1)).sub (hp2.mul hx2)).sub (hp3.mul hx3)
    have hH_meas : AEStronglyMeasurable H (volume.prod F.ν) :=
      (f.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hw_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          hph_meas.aestronglyMeasurable)
    refine hdom.mono' hH_meas (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [H]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre0 : (Complex.I * (minkowskiInner4 (F.π q.2) q.1 : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one]
  have h1_int : Integrable (fun x : Spacetime4 ↦ f x * c₀) volume := hf_int.mul_const c₀
  have h2_int : Integrable (fun x : Spacetime4 ↦ ∫ ξ : F.Ξ, H (x, ξ) ∂F.ν) volume :=
    hH_int.integral_prod_left
  have hsplit : (fun x : Spacetime4 ↦ f x * ⟪φ, fiberUPoincare hΔ F ⟨x, 1⟩ ψ⟫_ℂ) =
      fun x : Spacetime4 ↦ f x * c₀ + ∫ ξ : F.Ξ, H (x, ξ) ∂F.ν := by
    funext x
    rw [hinner_x x, mul_add, ← integral_const_mul]
  rw [hsplit, integral_add h1_int h2_int, MeasureTheory.integral_integral_swap hH_int]
  congr 1
  · have hm0 : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
      unfold minkowskiFourier
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [minkowskiInner4]
    rw [hm0]
    have heq : (fun x : Spacetime4 ↦ f x * c₀) = fun x : Spacetime4 ↦ c₀ * f x :=
      funext fun x ↦ mul_comm _ _
    rw [heq, integral_const_mul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have heq : (fun x : Spacetime4 ↦ H (x, ξ)) =
        fun x : Spacetime4 ↦ w ξ * (f x * Complex.exp (Complex.I * (minkowskiInner4 (F.π ξ) x : ℂ))) :=
      funext fun x ↦ by dsimp [H]; ring
    rw [heq, integral_const_mul]
    rfl

theorem fiber_fourier_spec_all {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (φ ψ : fiberHilbert F) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪φ, fiberUPoincare hΔ F ⟨x, 1⟩ ψ⟫_ℂ) = 0 := by
  rw [fiber_fourier_pairing_eq hΔ F φ ψ f]
  have h0 : minkowskiFourier f 0 = 0 := hf 0 (Set.mem_union_left _ (Set.mem_singleton 0))
  rw [h0, mul_zero, zero_add]
  have hae : (fun ξ : F.Ξ ↦ inner ℂ ((WithLp.ofLp φ).2 ξ) ((WithLp.ofLp ψ).2 ξ) *
      minkowskiFourier f (F.π ξ)) =ᵐ[F.ν] 0 := by
    filter_upwards [F.hπ_shell] with ξ hξ
    rw [hf (F.π ξ) (Set.mem_union_right _ hξ), mul_zero]
    rfl
  rw [integral_congr_ae hae]
  simp

theorem fiber_fourier_spec_perp {Δ : ℝ} (hΔ : 0 ≤ Δ) (F : MassShellFiber4D Δ)
    (φ ψ : fiberHilbert F) (f : SchwartzMap Spacetime4 ℂ)
    (hperp : ⟪fiberVacuum F, ψ⟫_ℂ = 0)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    (∫ x : Spacetime4, f x * ⟪φ, fiberUPoincare hΔ F ⟨x, 1⟩ ψ⟫_ℂ) = 0 := by
  rw [fiber_fourier_pairing_eq hΔ F φ ψ f]
  have hψ1 : (WithLp.ofLp ψ).1 = 0 := by rwa [inner_fiberVacuum_eq] at hperp
  rw [hψ1, mul_zero, zero_mul, zero_add]
  have hae : (fun ξ : F.Ξ ↦ inner ℂ ((WithLp.ofLp φ).2 ξ) ((WithLp.ofLp ψ).2 ξ) *
      minkowskiFourier f (F.π ξ)) =ᵐ[F.ν] 0 := by
    filter_upwards [F.hπ_shell] with ξ hξ
    rw [hf (F.π ξ) hξ, mul_zero]
    rfl
  rw [integral_congr_ae hae]
  simp

/-! ## Part 2. Universal `SpectralConeBorchersBridge` to `GroundedYangMills4DCore` (`P2`) -/

/-- Extract the `n`-point global Minkowski Wightman distribution from a `TemperedConeKernel4D`
    family (`lebesgueTD 0` at `n = 0`, `(cone m).wightman` at `n = m + 1`). -/
def coneWightman (cone : ∀ m : ℕ, TemperedConeKernel4D m) :
    ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  | 0 => lebesgueTD 0
  | m + 1 => (cone m).wightman

/-- **SPECTRAL-CONE BORCHERS BRIDGE (`SpectralConeBorchersBridge`, `P2`):**
    Packages a lattice-origin Euclidean Schwinger family satisfying `EuclideanFields`, a
    `MassShellFiber4D Δ` (`0 < Δ`), Lorentz-invariant `TemperedConeKernel4D m` kernels bridging
    time-ordered Euclidean support and satisfying Einstein locality, and a covariant cyclic Borchers
    state map `wightmanState`. -/
structure SpectralConeBorchersBridge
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
  fiber : MassShellFiber4D Δ
  cone : ∀ m : ℕ, TemperedConeKernel4D m
  hCone_lorentz : ∀ (m : ℕ) (Λ : ProperOrthochronousLorentz4) {ζ : Fin m → Fin 4 → ℂ},
    ζ ∈ ForwardTubeSet m → (cone m).tubeFn (lorentzTubeAct m Λ ζ) = (cone m).tubeFn ζ
  hTube_schwinger_bridge : ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    schwinger (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * (cone m).tubeFn (wickDiff m x)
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

/-- **UNIVERSAL ASSEMBLY INTO `GroundedYangMills4DCore G L` (`groundedCore_of_spectralConeBridge`, `P2`).** -/
def groundedCore_of_spectralConeBridge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (B : SpectralConeBorchersBridge G L) : GroundedYangMills4DCore G L where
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
  H := fiberHilbert B.fiber
  Ω := fiberVacuum B.fiber
  hΩ_norm := fiberVacuum_norm B.fiber
  U_poincare := fiberUPoincare B.hΔ_pos.le B.fiber
  hU_one := fiberUPoincare_one B.hΔ_pos.le B.fiber
  hU_mul := fiberUPoincare_mul B.hΔ_pos.le B.fiber
  hU_vacuum := fiberUPoincare_vacuum B.hΔ_pos.le B.fiber
  hU_unitary := fiberUPoincare_unitary B.hΔ_pos.le B.fiber
  hU_trans_cont := fiberUPoincare_trans_cont B.hΔ_pos.le B.fiber
  wightman := coneWightman B.cone
  hWightman_zero := Peristrophe.lebesgue_zero_apply
  hWightman_shift := fun n a F ↦ by
    cases n with
    | zero => exact Peristrophe.lebesgue_shift_invariant 0 a F
    | succ m => exact (B.cone m).wightman_shift a F
  hWightman_lorentz := fun n Λ F ↦ by
    cases n with
    | zero => exact ClaySpecTrivialCore4D.lebesgue_lorentz_invariant 0 Λ F
    | succ m =>
      exact wightman_lorentz_of_tube_lorentz (B.hCone_lorentz m)
        (fun η hη ↦ (B.cone m).tube_wightman_boundary η hη) Λ F
  hWightman_locality := B.hCone_locality
  wightmanState := B.wightmanState
  hState_zero := B.hState_zero
  hState_dense := B.hState_dense
  hState_poincare := B.hState_poincare
  hState_vacuum_inner := B.hState_vacuum_inner
  hState_inner := B.hState_inner
  tubeFn := fun m ↦ (B.cone m).tubeFn
  hTube_holo := fun m j₀ μ₀ ζ₀ hζ₀ ↦ (B.cone m).tubeFn_holo j₀ μ₀ ζ₀ hζ₀
  hTube_schwinger_bridge := B.hTube_schwinger_bridge
  hTube_wightman_boundary := fun m η hη F ↦ (B.cone m).tube_wightman_boundary η hη F
  Δ := B.Δ
  hΔ_pos := B.hΔ_pos
  hFourier_spec_all := fiber_fourier_spec_all B.hΔ_pos.le B.fiber
  hFourier_spec_perp := fiber_fourier_spec_perp B.hΔ_pos.le B.fiber
  U_tube := fiberUTube B.hΔ_pos.le B.fiber
  hTube_real := fiberUTube_real B.hΔ_pos.le B.fiber
  hTube_semigroup := fiberUTube_semigroup B.hΔ_pos.le B.fiber
  hTube_lorentz := fiberUTube_lorentz B.hΔ_pos.le B.fiber
  hTube_massGap := fiberUTube_massGap B.hΔ_pos.le B.fiber

/-- **ORTHOGONAL EXCITED-STATE EXTRACTION (`excited_of_state_variance_pos`, `P2`):**
    In any complex Hilbert space `H` with unit vector `Ω` (`‖Ω‖ = 1`), any vector `ψ : H` with
    strictly positive vacuum-subtracted variance `0 < ‖ψ‖^2 - ‖⟪Ω, ψ⟫_ℂ‖^2` yields a nonzero
    orthogonal excited state `ψ_perp = ψ - ⟪Ω, ψ⟫_ℂ • Ω ∈ Ω^⊥`. -/
theorem excited_of_state_variance_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω ψ : H} (hΩ : ‖Ω‖ = 1) (hvar : 0 < ‖ψ‖ ^ 2 - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2) :
    ∃ ψ_perp : H, ⟪Ω, ψ_perp⟫_ℂ = 0 ∧ ψ_perp ≠ 0 := by
  let c : ℂ := ⟪Ω, ψ⟫_ℂ
  let ψ_perp : H := ψ - c • Ω
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]
    simp
  have hperp : ⟪Ω, ψ_perp⟫_ℂ = 0 := by
    dsimp [ψ_perp]
    rw [inner_sub_right, inner_smul_right, hΩ_inner, mul_one]
    exact sub_self c
  refine ⟨ψ_perp, hperp, fun h0 ↦ ?_⟩
  have hψ_eq : ψ = c • Ω := sub_eq_zero.mp h0
  have hn1 : ‖ψ‖ = ‖c‖ := by rw [hψ_eq, norm_smul, hΩ, mul_one]
  have hn2 : ⟪Ω, ψ⟫_ℂ = c := rfl
  rw [hn1, hn2, sub_self] at hvar
  exact lt_irrefl 0 hvar

/-! ## Part 3. Moving Relativistic Källén–Lehmann `MassShellFiber4D` (`P3`) -/

private def so3MeasEquiv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (ContinuousLinearEquiv.mk
    (LinearEquiv.mk
      (LinearMap.mk ⟨fun k ↦ Matrix.mulVec R.1 k, Matrix.mulVec_add R.1⟩
        (fun (c : ℝ) v ↦ by simp [Matrix.mulVec_smul]) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      (fun k ↦ Matrix.mulVec R.1.transpose k)
      (fun k ↦ by
        dsimp only
        have horth : R.1.transpose * R.1 = 1 := by
          have hstar : star R.1 = R.1.transpose := by ext i j; simp
          exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
        rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec])
      (fun k ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, so3_mul_transpose R, Matrix.one_mulVec]))
    (by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun k : Fin 3 → ℝ ↦ ∑ j : Fin 3, R.1 i j * k j)
      fun_prop)
    (by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun k : Fin 3 → ℝ ↦ ∑ j : Fin 3, R.1.transpose i j * k j)
      fun_prop)).toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_so3_klBase (Δ : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (so3MeasEquiv R) (klBaseMeasure Δ) (klBaseMeasure Δ) := by
  have hvol : MeasurePreserving (so3MeasEquiv R) volume volume := by
    have hdet1 : R.1.det = 1 := R.2.2
    have hdet_ne : R.1.det ≠ 0 := by rw [hdet1]; exact one_ne_zero
    have habs : |R.1.det⁻¹| = 1 := by rw [hdet1, inv_one, abs_one]
    have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
    rw [habs, ENNReal.ofReal_one, one_smul] at hmap
    have hfun : (so3MeasEquiv R : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = ⇑(Matrix.toLin' R.1) := by
      funext k; rw [Matrix.toLin'_apply]; simp [so3MeasEquiv]
    rw [hfun]
    exact ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩
  refine ⟨(so3MeasEquiv R).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (so3MeasEquiv R).measurable hs, klBaseMeasure,
      withDensity_apply _ (hs.preimage (so3MeasEquiv R).measurable),
      withDensity_apply _ hs,
      ← hvol.setLIntegral_comp_preimage_emb (so3MeasEquiv R).measurableEmbedding _ s]
  refine setLIntegral_congr_fun (hs.preimage (so3MeasEquiv R).measurable) fun k _ ↦ ?_
  have horth : R.1.transpose * R.1 = 1 := by
    have hstar : star R.1 = R.1.transpose := by ext i j; simp
    exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
  have hdot : dotProduct (Matrix.mulVec R.1 k) (Matrix.mulVec R.1 k) = dotProduct k k := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
  have hom : omegaDispersion Δ (so3MeasEquiv R k) = omegaDispersion Δ k := by
    unfold omegaDispersion
    congr 1
    have hsq : (so3MeasEquiv R k 0) ^ 2 + (so3MeasEquiv R k 1) ^ 2 + (so3MeasEquiv R k 2) ^ 2 =
        (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
      simpa [so3MeasEquiv, dotProduct, Fin.sum_univ_three, sq] using hdot
    linarith
  unfold klDensityNN
  simp only [Function.comp_apply, hom]

private def boost1dAux (M χ k₀ : ℝ) : ℝ :=
  k₀ * Real.cosh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.sinh χ

private lemma boost1dAux_omega {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    Real.sqrt (M ^ 2 + (boost1dAux M χ k₀) ^ 2) =
      k₀ * Real.sinh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.cosh χ := by
  let ω : ℝ := Real.sqrt (M ^ 2 + k₀ ^ 2)
  have hω_sq : ω ^ 2 = M ^ 2 + k₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hid := Real.cosh_sq_sub_sinh_sq χ
  have hsq_eq : M ^ 2 + (boost1dAux M χ k₀) ^ 2 =
      (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by
    dsimp [boost1dAux, ω] at hω_sq ⊢
    calc M ^ 2 + (k₀ * Real.cosh χ + ω * Real.sinh χ) ^ 2
        = M ^ 2 * ((Real.cosh χ) ^ 2 - (Real.sinh χ) ^ 2) +
            (k₀ * Real.cosh χ + ω * Real.sinh χ) ^ 2 := by rw [hid, mul_one]
      _ = (M ^ 2 + k₀ ^ 2 - ω ^ 2) * (Real.cosh χ) ^ 2 +
            (ω ^ 2 - k₀ ^ 2 - M ^ 2) * (Real.sinh χ) ^ 2 +
            (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by ring
      _ = (k₀ * Real.sinh χ + ω * Real.cosh χ) ^ 2 := by
            have h1 : M ^ 2 + k₀ ^ 2 - ω ^ 2 = 0 := by linarith
            have h2 : ω ^ 2 - k₀ ^ 2 - M ^ 2 = 0 := by linarith
            rw [h1, h2]; ring
  have hrhs_pos : 0 < k₀ * Real.sinh χ + ω * Real.cosh χ := by
    have hlt_sq : (k₀ * Real.sinh χ) ^ 2 < (ω * Real.cosh χ) ^ 2 := by
      have hk_lt : k₀ ^ 2 < ω ^ 2 := by nlinarith [hω_sq, sq_pos_of_pos hM]
      have hs_lt : (Real.sinh χ) ^ 2 < (Real.cosh χ) ^ 2 := by linarith [hid]
      have h1 : k₀ ^ 2 * (Real.sinh χ) ^ 2 ≤ k₀ ^ 2 * (Real.cosh χ) ^ 2 :=
        mul_le_mul_of_nonneg_left hs_lt.le (sq_nonneg k₀)
      have h2 : k₀ ^ 2 * (Real.cosh χ) ^ 2 < ω ^ 2 * (Real.cosh χ) ^ 2 :=
        mul_lt_mul_of_pos_right hk_lt (sq_pos_of_pos (Real.cosh_pos χ))
      nlinarith
    have habs := sq_lt_sq.mp hlt_sq
    rw [abs_of_pos (mul_pos hω_pos (Real.cosh_pos χ))] at habs
    linarith [neg_le_abs (k₀ * Real.sinh χ)]
  rw [hsq_eq, Real.sqrt_sq hrhs_pos.le]

private lemma boost1dAux_neg_cancel {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    boost1dAux M (-χ) (boost1dAux M χ k₀) = k₀ := by
  have hom := boost1dAux_omega hM χ k₀
  dsimp [boost1dAux] at hom ⊢
  rw [hom, Real.cosh_neg, Real.sinh_neg]
  have hid := Real.cosh_sq_sub_sinh_sq χ
  calc (k₀ * Real.cosh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.sinh χ) * Real.cosh χ +
        (k₀ * Real.sinh χ + Real.sqrt (M ^ 2 + k₀ ^ 2) * Real.cosh χ) * -Real.sinh χ
      = k₀ * ((Real.cosh χ) ^ 2 - (Real.sinh χ) ^ 2) := by ring
    _ = k₀ := by rw [hid, mul_one]

private lemma boost1dAux_hasDerivAt {M : ℝ} (hM : 0 < M) (χ k₀ : ℝ) :
    HasDerivAt (boost1dAux M χ)
      (Real.sqrt (M ^ 2 + (boost1dAux M χ k₀) ^ 2) / Real.sqrt (M ^ 2 + k₀ ^ 2)) k₀ := by
  have hpos : M ^ 2 + k₀ ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ M ^ 2 + t ^ 2) (2 * k₀) k₀ := by
    simpa using ((hasDerivAt_pow 2 k₀).const_add (M ^ 2))
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (M ^ 2 + t ^ 2))
      ((2 * k₀) / (2 * Real.sqrt (M ^ 2 + k₀ ^ 2))) k₀ :=
    hsq.sqrt hpos
  have htot : HasDerivAt (boost1dAux M χ)
      (1 * Real.cosh χ + ((2 * k₀) / (2 * Real.sqrt (M ^ 2 + k₀ ^ 2))) * Real.sinh χ) k₀ :=
    ((hasDerivAt_id k₀).mul_const (Real.cosh χ)).add (hsqrt.mul_const (Real.sinh χ))
  refine htot.congr_deriv ?_
  rw [boost1dAux_omega hM χ k₀]
  have hsqrt_ne : Real.sqrt (M ^ 2 + k₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]
  ring

private def boost3dMap (Δ χ : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![boost1dAux (Real.sqrt (Δ ^ 2 + (k 1) ^ 2 + (k 2) ^ 2)) χ (k 0), k 1, k 2]

private def boost3dMeasEquiv {Δ : ℝ} (hΔ : 0 < Δ) (χ : ℝ) :
    (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  (Homeomorph.mk
    ⟨boost3dMap Δ χ, fun k ↦ boost3dMap Δ (-χ) k,
      fun k ↦ by
        have hM : 0 < Real.sqrt (Δ ^ 2 + (k 1) ^ 2 + (k 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
        ext i; fin_cases i
        · exact boost1dAux_neg_cancel hM χ (k 0)
        · rfl
        · rfl,
      fun k ↦ by
        have hM : 0 < Real.sqrt (Δ ^ 2 + (k 1) ^ 2 + (k 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
        ext i; fin_cases i
        · have h := boost1dAux_neg_cancel hM (-χ) (k 0)
          rwa [neg_neg] at h
        · rfl
        · rfl⟩
    (by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun k : Fin 3 → ℝ ↦ boost3dMap Δ χ k i)
      fin_cases i <;> dsimp [boost3dMap, boost1dAux] <;> fun_prop)
    (by
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun k : Fin 3 → ℝ ↦ boost3dMap Δ (-χ) k i)
      fin_cases i <;> dsimp [boost3dMap, boost1dAux] <;> fun_prop)).toMeasurableEquiv

private lemma measurePreserving_boost3d_klBase {Δ : ℝ} (hΔ : 0 < Δ) (χ : ℝ) :
    MeasurePreserving (boost3dMeasEquiv hΔ χ) (klBaseMeasure Δ) (klBaseMeasure Δ) := by
  let B := boost3dMeasEquiv hΔ χ
  refine ⟨B.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply B.measurable hs, klBaseMeasure,
      withDensity_apply _ (hs.preimage B.measurable),
      withDensity_apply _ hs,
      ← lintegral_indicator (hs.preimage B.measurable),
      ← lintegral_indicator hs]
  let splitEq : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have hmp : MeasurePreserving splitEq (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have hmeas_L : Measurable ((B ⁻¹' s).indicator (fun k ↦ (klDensityNN Δ k : ENNReal))) :=
    ((measurable_klDensityNN Δ).comp measurable_id |> Measurable.coe_nnreal_ennreal).indicator
      (hs.preimage B.measurable)
  have hmeas_R : Measurable (s.indicator (fun k ↦ (klDensityNN Δ k : ENNReal))) :=
    ((measurable_klDensityNN Δ).comp measurable_id |> Measurable.coe_nnreal_ennreal).indicator hs
  rw [← hmp.lintegral_comp_emb splitEq.measurableEmbedding,
      ← hmp.lintegral_comp_emb splitEq.measurableEmbedding]
  rw [MeasureTheory.lintegral_prod_symm'
        (fun a : ℝ × (Fin 2 → ℝ) ↦ ((B ⁻¹' s).indicator (fun k ↦ (klDensityNN Δ k : ENNReal))) (splitEq a))
        (hmeas_L.comp splitEq.measurable),
      MeasureTheory.lintegral_prod_symm'
        (fun a : ℝ × (Fin 2 → ℝ) ↦ (s.indicator (fun k ↦ (klDensityNN Δ k : ENNReal))) (splitEq a))
        (hmeas_R.comp splitEq.measurable)]
  refine lintegral_congr fun k_perp ↦ ?_
  let M : ℝ := Real.sqrt (Δ ^ 2 + (k_perp 0) ^ 2 + (k_perp 1) ^ 2)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = Δ ^ 2 + (k_perp 0) ^ 2 + (k_perp 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hom_split : ∀ t : ℝ, omegaDispersion Δ (splitEq (t, k_perp)) = Real.sqrt (M ^ 2 + t ^ 2) := by
    intro t
    unfold omegaDispersion
    congr 1
    have hs0 : splitEq (t, k_perp) 0 = t := rfl
    have hs1 : splitEq (t, k_perp) 1 = k_perp 0 := rfl
    have hs2 : splitEq (t, k_perp) 2 = k_perp 1 := rfl
    rw [hs0, hs1, hs2, hM_sq]; ring
  have hB_split : ∀ t : ℝ, B (splitEq (t, k_perp)) = splitEq (boost1dAux M χ t, k_perp) := by
    intro t
    ext i; fin_cases i <;> rfl
  let g_slice : ℝ → ENNReal := fun u ↦
    s.indicator (fun k ↦ (klDensityNN Δ k : ENNReal)) (splitEq (u, k_perp))
  have himg : boost1dAux M χ '' (Set.univ : Set ℝ) = Set.univ := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    refine ⟨boost1dAux M (-χ) u, ?_⟩
    have h := boost1dAux_neg_cancel hM_pos (-χ) u
    rwa [neg_neg] at h
  have hinj : Set.InjOn (boost1dAux M χ) Set.univ := by
    intro t₁ _ t₂ _ heq
    have h1 := congrArg (boost1dAux M (-χ)) heq
    rwa [boost1dAux_neg_cancel hM_pos χ t₁, boost1dAux_neg_cancel hM_pos χ t₂] at h1
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun t _ ↦ (boost1dAux_hasDerivAt hM_pos χ t).hasDerivWithinAt) hinj g_slice
  rw [himg, Measure.restrict_univ] at hjac
  change (∫⁻ t : ℝ, (B ⁻¹' s).indicator (fun k ↦ (klDensityNN Δ k : ENNReal)) (splitEq (t, k_perp))) =
    ∫⁻ u : ℝ, g_slice u
  rw [hjac]
  refine lintegral_congr fun t ↦ ?_
  let u : ℝ := boost1dAux M χ t
  have hderiv_pos : 0 < Real.sqrt (M ^ 2 + u ^ 2) / Real.sqrt (M ^ 2 + t ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  rw [abs_of_pos hderiv_pos]
  by_cases hmem : splitEq (u, k_perp) ∈ s
  · have hmem_pre : splitEq (t, k_perp) ∈ B ⁻¹' s := by
      rw [Set.mem_preimage, hB_split t]; exact hmem
    dsimp only [g_slice]
    rw [Set.indicator_of_mem hmem_pre, Set.indicator_of_mem hmem]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ((2 * omegaDispersion Δ (splitEq (t, k_perp)))⁻¹) =
      ENNReal.ofReal (Real.sqrt (M ^ 2 + u ^ 2) / Real.sqrt (M ^ 2 + t ^ 2)) *
        ENNReal.ofReal ((2 * omegaDispersion Δ (splitEq (u, k_perp)))⁻¹)
    rw [← ENNReal.ofReal_mul hderiv_pos.le, hom_split t, hom_split u]
    congr 1
    have hu_ne : Real.sqrt (M ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have ht_ne : Real.sqrt (M ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hu_ne, ht_ne]
  · have hnot_pre : splitEq (t, k_perp) ∉ B ⁻¹' s := by
      rw [Set.mem_preimage, hB_split t]; exact hmem
    dsimp only [g_slice]
    rw [Set.indicator_of_notMem hnot_pre, Set.indicator_of_notMem hmem, mul_zero]

/-- `klMeasure Δ` on `SpacetimeN 1` is `MeasurePreserving` under every `Λ ∈ SO⁺(1, 3)`. -/
theorem measurePreserving_lorentz_klMeasure {Δ : ℝ} (hΔ : 0 < Δ)
    (Λ : ProperOrthochronousLorentz4) :
    MeasurePreserving (lorentzEquivN 1 Λ) (klMeasure Δ) (klMeasure Δ) := by
  have hSO3 : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      MeasurePreserving (lorentzEquivN 1 (blockSO3Lorentz R)) (klMeasure Δ) (klMeasure Δ) := by
    intro R
    refine ⟨(lorentzEquivN 1 (blockSO3Lorentz R)).continuous.measurable, ?_⟩
    rw [klMeasure, Measure.map_map (lorentzEquivN 1 (blockSO3Lorentz R)).continuous.measurable
      (continuous_massShellEmbed Δ).measurable]
    have hinter : (lorentzEquivN 1 (blockSO3Lorentz R) ∘ massShellEmbed Δ) =
        massShellEmbed Δ ∘ so3MeasEquiv R := by
      funext k; ext j μ; fin_cases j
      fin_cases μ
      · change Matrix.mulVec (blockSO3Mat R.1) (massShellEmbed Δ k 0) 0 = _
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, blockSO3Mat_zero_zero,
          blockSO3Mat_zero_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
        unfold massShellEmbed omegaDispersion
        simp only [Function.comp_apply, Matrix.cons_val_zero]
        congr 1
        have horth : R.1.transpose * R.1 = 1 := by
          have hstar : star R.1 = R.1.transpose := by ext a b; simp
          exact hstar ▸ (Unitary.mem_iff.mp R.2.1).1
        have hdot : dotProduct (Matrix.mulVec R.1 k) (Matrix.mulVec R.1 k) = dotProduct k k := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
        have hsq : (so3MeasEquiv R k 0) ^ 2 + (so3MeasEquiv R k 1) ^ 2 + (so3MeasEquiv R k 2) ^ 2 =
            (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
          simpa [so3MeasEquiv, dotProduct, Fin.sum_univ_three, sq] using hdot
        linarith
      · change Matrix.mulVec (blockSO3Mat R.1) (massShellEmbed Δ k 0) (0 : Fin 3).succ =
          (Matrix.mulVec R.1 k) 0
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_three, blockSO3Mat_succ_zero, blockSO3Mat_succ_succ, massShellEmbed,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
      · change Matrix.mulVec (blockSO3Mat R.1) (massShellEmbed Δ k 0) (1 : Fin 3).succ =
          (Matrix.mulVec R.1 k) 1
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_three, blockSO3Mat_succ_zero, blockSO3Mat_succ_succ, massShellEmbed,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
      · change Matrix.mulVec (blockSO3Mat R.1) (massShellEmbed Δ k 0) (2 : Fin 3).succ =
          (Matrix.mulVec R.1 k) 2
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_three, blockSO3Mat_succ_zero, blockSO3Mat_succ_succ, massShellEmbed,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    rw [hinter, ← Measure.map_map (continuous_massShellEmbed Δ).measurable (so3MeasEquiv R).measurable,
        (measurePreserving_so3_klBase Δ R).map_eq]
  have hBoost : ∀ χ : ℝ,
      MeasurePreserving (lorentzEquivN 1 (boost01 χ)) (klMeasure Δ) (klMeasure Δ) := by
    intro χ
    refine ⟨(lorentzEquivN 1 (boost01 χ)).continuous.measurable, ?_⟩
    rw [klMeasure, Measure.map_map (lorentzEquivN 1 (boost01 χ)).continuous.measurable
      (continuous_massShellEmbed Δ).measurable]
    have hinter : (lorentzEquivN 1 (boost01 χ) ∘ massShellEmbed Δ) =
        massShellEmbed Δ ∘ boost3dMeasEquiv hΔ χ := by
      funext k; ext j μ; fin_cases j
      let M : ℝ := Real.sqrt (Δ ^ 2 + (k 1) ^ 2 + (k 2) ^ 2)
      have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
      have hM_sq : M ^ 2 = Δ ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := Real.sq_sqrt (by positivity)
      have hom_eq : omegaDispersion Δ k = Real.sqrt (M ^ 2 + (k 0) ^ 2) := by
        unfold omegaDispersion; congr 1; linarith
      fin_cases μ
      · change Matrix.mulVec (boost01Mat χ) (massShellEmbed Δ k 0) 0 =
          omegaDispersion Δ (boost3dMap Δ χ k)
        have hom_out : omegaDispersion Δ (boost3dMap Δ χ k) =
            Real.sqrt (M ^ 2 + (boost1dAux M χ (k 0)) ^ 2) := by
          unfold omegaDispersion boost3dMap
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          congr 1; linarith
        rw [hom_out, boost1dAux_omega hM_pos χ (k 0), ← hom_eq]
        simp [boost01Mat, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      · change Matrix.mulVec (boost01Mat χ) (massShellEmbed Δ k 0) 1 = boost3dMap Δ χ k 0
        have hb0 : boost3dMap Δ χ k 0 =
            k 0 * Real.cosh χ + omegaDispersion Δ k * Real.sinh χ := by
          dsimp [boost3dMap, boost1dAux]
          rw [hom_eq]
        rw [hb0]
        simp [boost01Mat, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      · change Matrix.mulVec (boost01Mat χ) (massShellEmbed Δ k 0) 2 = k 1
        simp [boost01Mat, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · change Matrix.mulVec (boost01Mat χ) (massShellEmbed Δ k 0) 3 = k 2
        simp [boost01Mat, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hinter, ← Measure.map_map (continuous_massShellEmbed Δ).measurable
      (boost3dMeasEquiv hΔ χ).measurable, (measurePreserving_boost3d_klBase hΔ χ).map_eq]
  obtain ⟨R₁, R₂, χ, _, _, hCartan⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 Λ
  have hcomp : (lorentzEquivN 1 Λ : SpacetimeN 1 → SpacetimeN 1) =
      (lorentzEquivN 1 (blockSO3Lorentz R₁) ∘ lorentzEquivN 1 (boost01 χ)) ∘
        lorentzEquivN 1 (blockSO3Lorentz R₂) := by
    funext p; ext j μ; fin_cases j; dsimp only
    change Matrix.mulVec Λ.mat (p 0) μ =
      Matrix.mulVec (blockSO3Lorentz R₁).mat
        (Matrix.mulVec (boost01 χ).mat (Matrix.mulVec (blockSO3Lorentz R₂).mat (p 0))) μ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCartan]
    rfl
  rw [hcomp]
  exact ((hSO3 R₁).comp (hBoost χ)).comp (hSO3 R₂)

/-- **LORENTZ-INVARIANT 4D KÄLLÉN–LEHMANN `MassShellFiber4D` (`klMassShellFiber`, `P3`).** -/
@[reducible] def klMassShellFiber (Δ : ℝ) (hΔ : 0 < Δ) : MassShellFiber4D Δ where
  Ξ := SpacetimeN 1
  ν := klMeasure Δ
  instSigma := klMeasure_sigmaFinite hΔ
  π := fun p ↦ p 0
  hπ_meas := measurable_pi_apply 0
  hπ_shell := by
    have hset : MeasurableSet {p : SpacetimeN 1 | p 0 ∈ PositiveMassShell4D Δ} := by
      have heq : {p : SpacetimeN 1 | p 0 ∈ PositiveMassShell4D Δ} =
          {p : SpacetimeN 1 | 0 < p 0 0} ∩ {p : SpacetimeN 1 | Δ ^ 2 ≤ minkowskiSq4 (p 0)} := by
        ext p; rfl
      rw [heq]
      have hc0 : Continuous (fun p : SpacetimeN 1 ↦ p 0 0) := by fun_prop
      have hc1 : Continuous (fun p : SpacetimeN 1 ↦ minkowskiSq4 (p 0)) :=
        continuous_minkowskiSq4.comp (continuous_apply 0)
      exact (isOpen_lt continuous_const hc0).measurableSet.inter
        (isClosed_le continuous_const hc1).measurableSet
    rw [klMeasure, ae_map_iff (continuous_massShellEmbed Δ).aemeasurable hset]
    refine Filter.Eventually.of_forall fun k ↦ ⟨omegaDispersion_pos hΔ k, ?_⟩
    change Δ ^ 2 ≤ minkowskiSq4 (massShellEmbed Δ k 0)
    unfold minkowskiSq4 massShellEmbed
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have hom_sq : (omegaDispersion Δ k) ^ 2 = Δ ^ 2 + (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    linarith
  act := fun Λ ↦ (lorentzEquivN 1 Λ).toHomeomorph.toMeasurableEquiv
  hact_one := fun p ↦ by
    ext j μ; fin_cases j; dsimp only
    change Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (p 0) μ = p 0 μ
    rw [Matrix.one_mulVec]
  hact_mul := fun Λ₁ Λ₂ p ↦ by
    ext j μ; fin_cases j; dsimp only
    change Matrix.mulVec (Λ₁.mat * Λ₂.mat) (p 0) μ = Matrix.mulVec Λ₁.mat (Matrix.mulVec Λ₂.mat (p 0)) μ
    rw [Matrix.mulVec_mulVec]
  hact_mp := fun Λ ↦ measurePreserving_lorentz_klMeasure hΔ Λ
  hact_π := fun Λ p ↦ rfl

private lemma klMeasure_energyCap_pos_and_lt_top {Δ E_max : ℝ} (hΔ : 0 < Δ) (hE : Δ < E_max) :
    MeasurableSet {p : SpacetimeN 1 | p 0 0 ≤ E_max} ∧
      0 < klMeasure Δ {p : SpacetimeN 1 | p 0 0 ≤ E_max} ∧
      klMeasure Δ {p : SpacetimeN 1 | p 0 0 ≤ E_max} < ⊤ := by
  let S_E : Set (SpacetimeN 1) := {p : SpacetimeN 1 | p 0 0 ≤ E_max}
  have hS_meas : MeasurableSet S_E := by
    have hc : Continuous (fun p : SpacetimeN 1 ↦ p 0 0) := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet
  refine ⟨hS_meas, ?_, ?_⟩
  · rw [klMeasure, Measure.map_apply (continuous_massShellEmbed Δ).measurable hS_meas,
        klBaseMeasure, withDensity_apply _ (hS_meas.preimage (continuous_massShellEmbed Δ).measurable)]
    let r₀ : ℝ := (E_max - Δ) / 4
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
    have hball_sub : Metric.ball (0 : Fin 3 → ℝ) r₀ ⊆ massShellEmbed Δ ⁻¹' S_E := by
      intro k hk
      rw [Metric.mem_ball, dist_zero_right] at hk
      have hk0 : |k 0| ≤ r₀ := (Real.norm_eq_abs _ ▸ norm_le_pi_norm k 0).trans hk.le
      have hk1 : |k 1| ≤ r₀ := (Real.norm_eq_abs _ ▸ norm_le_pi_norm k 1).trans hk.le
      have hk2 : |k 2| ≤ r₀ := (Real.norm_eq_abs _ ▸ norm_le_pi_norm k 2).trans hk.le
      change omegaDispersion Δ k ≤ E_max
      have hE_pos : 0 ≤ E_max := by linarith
      rw [← Real.sqrt_sq hE_pos]
      refine Real.sqrt_le_sqrt ?_
      have s0 : (k 0) ^ 2 ≤ r₀ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₀])
      have s1 : (k 1) ^ 2 ≤ r₀ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₀])
      have s2 : (k 2) ^ 2 ≤ r₀ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₀])
      dsimp [r₀] at s0 s1 s2
      nlinarith
    have hlow : ∀ k ∈ Metric.ball (0 : Fin 3 → ℝ) r₀,
        ENNReal.ofReal ((2 * E_max)⁻¹) ≤ (klDensityNN Δ k : ENNReal) := by
      intro k hk
      have hom_le : omegaDispersion Δ k ≤ E_max := hball_sub hk
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (by linarith [omegaDispersion_pos hΔ k]) (by linarith))
    calc 0 < ENNReal.ofReal ((2 * E_max)⁻¹) * volume (Metric.ball (0 : Fin 3 → ℝ) r₀) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))).ne'
            (Metric.measure_ball_pos volume 0 hr₀).ne'
      _ = ∫⁻ _k in Metric.ball (0 : Fin 3 → ℝ) r₀, ENNReal.ofReal ((2 * E_max)⁻¹) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ k in Metric.ball (0 : Fin 3 → ℝ) r₀, (klDensityNN Δ k : ENNReal) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hlow
      _ ≤ ∫⁻ k in massShellEmbed Δ ⁻¹' S_E, (klDensityNN Δ k : ENNReal) :=
          lintegral_mono_set hball_sub
  · rw [klMeasure, Measure.map_apply (continuous_massShellEmbed Δ).measurable hS_meas]
    have hsub : massShellEmbed Δ ⁻¹' S_E ⊆ Metric.closedBall (0 : Fin 3 → ℝ) E_max := by
      intro k hk
      rw [Metric.mem_closedBall, dist_zero_right]
      have hom_le : omegaDispersion Δ k ≤ E_max := hk
      have hpi : ‖k‖ ≤ omegaDispersion Δ k := by
        refine pi_norm_le_iff_of_nonneg (omegaDispersion_pos hΔ k).le |>.mpr fun i ↦ ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl <;>
          nlinarith [sq_nonneg Δ, sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
      exact hpi.trans hom_le
    have hle1 : klBaseMeasure Δ (massShellEmbed Δ ⁻¹' S_E) ≤
        klBaseMeasure Δ (Metric.closedBall (0 : Fin 3 → ℝ) E_max) := measure_mono hsub
    have hle2 : klBaseMeasure Δ (Metric.closedBall (0 : Fin 3 → ℝ) E_max) ≤
        ENNReal.ofReal ((2 * Δ)⁻¹) * volume (Metric.closedBall (0 : Fin 3 → ℝ) E_max) := by
      rw [klBaseMeasure, withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      calc ∫⁻ k in Metric.closedBall (0 : Fin 3 → ℝ) E_max, (klDensityNN Δ k : ENNReal)
          ≤ ∫⁻ _k in Metric.closedBall (0 : Fin 3 → ℝ) E_max, ENNReal.ofReal ((2 * Δ)⁻¹) :=
            lintegral_mono fun k ↦ by
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (klDensityNN_le_inv_two_mul hΔ k)
        _ = ENNReal.ofReal ((2 * Δ)⁻¹) * volume (Metric.closedBall (0 : Fin 3 → ℝ) E_max) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (hle1.trans hle2)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (isCompact_closedBall (0 : Fin 3 → ℝ) E_max).measure_lt_top)

/-- **NON-EMPTY EXCITED SECTOR OF `klMassShellFiber` (`klMassShellFiber_excited_nonempty`, `P3`).** -/
theorem klMassShellFiber_excited_nonempty {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ψ : fiberHilbert (klMassShellFiber Δ hΔ),
      ⟪fiberVacuum (klMassShellFiber Δ hΔ), ψ⟫_ℂ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨hS_meas, hS_pos, hS_lt⟩ := klMeasure_energyCap_pos_and_lt_top hΔ (by linarith : Δ < Δ + 1)
  let g_ind : Lp ℂ 2 (klMeasure Δ) := indicatorConstLp 2 hS_meas hS_lt.ne (1 : ℂ)
  let ψ : fiberHilbert (klMassShellFiber Δ hΔ) := WithLp.toLp 2 ((0 : ℂ), g_ind)
  refine ⟨ψ, by rw [inner_fiberVacuum_eq], fun h0 ↦ ?_⟩
  have hg0 : g_ind = 0 := congrArg (fun v ↦ (WithLp.ofLp v).2) h0
  have hinner := L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℂ) hS_meas hS_meas
    hS_lt.ne hS_lt.ne (1 : ℂ) (1 : ℂ)
  change ⟪g_ind, g_ind⟫_ℂ = _ at hinner
  rw [hg0, inner_zero_left, Set.inter_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (1 : ℂ)] at hinner
  simp only [norm_one, RCLike.ofReal_one, one_pow, Complex.real_smul, mul_one] at hinner
  have hreal_pos : 0 < (klMeasure Δ).real {p : SpacetimeN 1 | p 0 0 ≤ Δ + 1} :=
    ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hre := congrArg Complex.re hinner
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith

/-- **GENUINE RELATIVISTIC MOTION OF `klMassShellFiber` (`klMassShellFiber_moves`, `P3`):**
    Unlike `ClaySpecTrivialCore4D`, `fiberUPoincare` on `klMassShellFiber Δ hΔ` moves states
    non-trivially under spacetime translations. -/
theorem klMassShellFiber_moves {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (a : Spacetime4) (ψ : fiberHilbert (klMassShellFiber Δ hΔ)),
      fiberUPoincare hΔ.le (klMassShellFiber Δ hΔ) ⟨a, 1⟩ ψ ≠ ψ := by
  let S_E : Set (SpacetimeN 1) := {p : SpacetimeN 1 | p 0 0 ≤ Δ + 1}
  obtain ⟨hS_meas, hS_pos, hS_lt⟩ := klMeasure_energyCap_pos_and_lt_top hΔ (by linarith : Δ < Δ + 1)
  let g_ind : Lp ℂ 2 (klMeasure Δ) := indicatorConstLp 2 hS_meas hS_lt.ne (1 : ℂ)
  let ψ : fiberHilbert (klMassShellFiber Δ hΔ) := WithLp.toLp 2 ((0 : ℂ), g_ind)
  let t₁ : ℝ := 1 / (Δ + 2)
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  let a₁ : Spacetime4 := ![t₁, 0, 0, 0]
  refine ⟨a₁, ψ, fun heq ↦ ?_⟩
  have hpair := congrArg (fun v ↦ (⟪ψ, v⟫_ℂ).re) heq
  rw [← fiberUTube_real hΔ.le (klMassShellFiber Δ hΔ) a₁] at hpair
  have hself : (⟪ψ, ψ⟫_ℂ).re = (klMeasure Δ).real S_E := by
    dsimp only [fiberHilbert]
    rw [WithLp.prod_inner_apply]
    simp only [ψ, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, inner_zero_left, zero_mul, add_zero, zero_add]
    have hi := L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℂ) hS_meas hS_meas
      hS_lt.ne hS_lt.ne (1 : ℂ) (1 : ℂ)
    change ⟪g_ind, g_ind⟫_ℂ = _ at hi
    rw [Set.inter_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (1 : ℂ)] at hi
    simp only [norm_one, RCLike.ofReal_one, one_pow, Complex.real_smul, mul_one] at hi
    rw [hi, Complex.ofReal_re]
  have hshift_le : (⟪ψ, fiberUTube hΔ.le (klMassShellFiber Δ hΔ) a₁ 0 ψ⟫_ℂ).re ≤
      Real.cos (Δ * t₁) * (klMeasure Δ).real S_E := by
    dsimp only [fiberHilbert]
    rw [WithLp.prod_inner_apply]
    simp only [ψ, fiberUTube, prodWithLp2CLM_fst, prodWithLp2CLM_snd,
      ofLp_fst_prodWithLp2CLM, ofLp_snd_prodWithLp2CLM, ContinuousLinearMap.id_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, inner_zero_left, map_zero, zero_mul, zero_add, L2.inner_def]
    let T_g := boundedMultLpCLM (tubePhaseMult (klMassShellFiber Δ hΔ) a₁ 0)
      (measurable_tubePhaseMult (klMassShellFiber Δ hΔ) a₁ 0) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ.le (klMassShellFiber Δ hΔ) a₁ 0) g_ind
    have hre := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) g_ind T_g)).symm
    dsimp only [Complex.reCLM_apply, Function.comp_apply] at hre
    rw [hre]
    have hc_m := coeFn_boundedMultLpCLM (tubePhaseMult (klMassShellFiber Δ hΔ) a₁ 0)
      (measurable_tubePhaseMult (klMassShellFiber Δ hΔ) a₁ 0) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hΔ.le (klMassShellFiber Δ hΔ) a₁ 0) g_ind
    have hc_i := @indicatorConstLp_coeFn _ _ _ 2 (klMeasure Δ) _ S_E hS_meas hS_lt.ne (1 : ℂ)
    have hint_cos : Integrable (S_E.indicator (fun _ : SpacetimeN 1 ↦ Real.cos (Δ * t₁))) (klMeasure Δ) :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_lt.ne)
    have hmono := integral_mono_ae
      (Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) g_ind T_g)) hint_cos ?_
    · rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at hmono
      exact hmono
    · filter_upwards [(klMassShellFiber Δ hΔ).hπ_shell, hc_m, hc_i] with p hp em ei
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [em, ei]
      by_cases hpS : p ∈ S_E
      · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpS]
        have htm : tubePhaseMult (klMassShellFiber Δ hΔ) a₁ 0 p =
            Complex.exp (Complex.I * ((p 0 0 * t₁ : ℝ) : ℂ)) := by
          unfold tubePhaseMult klMassShellFiber
          rw [coneClamp_zero]
          simp [a₁, minkowskiInner4]
        rw [htm, mul_one, RCLike.inner_apply, map_one, mul_one, mul_comm Complex.I, Complex.exp_mul_I]
        have hre_cos : (Complex.cos ((p 0 0 * t₁ : ℝ) : ℂ) +
            Complex.sin ((p 0 0 * t₁ : ℝ) : ℂ) * Complex.I).re = Real.cos (p 0 0 * t₁) := by
          rw [Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hre_cos]
        have hp_ge_Δ : Δ ≤ p 0 0 := by
          have hp_cone : p 0 ∈ ClosedForwardCone4D := ⟨hp.1.le, (sq_nonneg Δ).trans hp.2⟩
          have hsq : Δ ^ 2 ≤ (p 0 0) ^ 2 := by
            have hm := hp.2
            rw [minkowskiSq4] at hm
            nlinarith [sq_nonneg (p 0 1), sq_nonneg (p 0 2), sq_nonneg (p 0 3)]
          have habs := sq_le_sq.mp hsq
          rwa [abs_of_pos hΔ, abs_of_pos hp.1] at habs
        have hp_le : p 0 0 ≤ Δ + 1 := hpS
        have hpt1 : p 0 0 * t₁ ≤ 1 := by
          dsimp [t₁]; rw [mul_one_div, div_le_one (by positivity)]; linarith
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_gt_three]) (mul_le_mul_of_nonneg_right hp_ge_Δ ht₁_pos.le)
      · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS, mul_zero, inner_zero_left,
          Complex.zero_re]
  have hcos_lt : Real.cos (Δ * t₁) < 1 := by
    rw [← Real.cos_zero]
    have hlt1 : Δ * t₁ < 1 := by
      dsimp [t₁]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three])
      (mul_pos hΔ ht₁_pos)
  have hS_real_pos : 0 < (klMeasure Δ).real S_E := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hstrict : Real.cos (Δ * t₁) * (klMeasure Δ).real S_E < 1 * (klMeasure Δ).real S_E :=
    mul_lt_mul_of_pos_right hcos_lt hS_real_pos
  linarith [hpair, hself, hshift_le, hstrict]

/-! ## Part 4. Two-Sided Sub-Gap Sharpness Control (`subGapFiber_refutes_tube_massGap`, `P4`) -/

/-- **TWO-SIDED SHARPNESS CONTROL (`subGapFiber_refutes_tube_massGap`, `P4`):**
    For any `0 < m₀ < Δ`, the Lorentz-covariant Källén–Lehmann fiber `klMassShellFiber m₀ hm₀`
    satisfies all unitary Poincaré and positive-energy contraction axioms, yet strictly violates
    the forward-tube mass-gap contraction bound at `Δ` along `y₁ = ![1, 0, 0, 0]`. -/
theorem subGapFiber_refutes_tube_massGap {m₀ Δ : ℝ} (hm₀ : 0 < m₀) (hlt : m₀ < Δ) :
    ∃ ψ : fiberHilbert (klMassShellFiber m₀ hm₀),
      ⟪fiberVacuum (klMassShellFiber m₀ hm₀), ψ⟫_ℂ = 0 ∧
      ψ ≠ 0 ∧
      Real.exp (-Δ * properTime4D ![1, 0, 0, 0]) * ‖ψ‖ <
        ‖fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 ![1, 0, 0, 0] ψ‖ := by
  let E_mid : ℝ := (m₀ + Δ) / 2
  have hE_gt : m₀ < E_mid := by dsimp [E_mid]; linarith
  have hE_lt : E_mid < Δ := by dsimp [E_mid]; linarith
  let S_mid : Set (SpacetimeN 1) := {p : SpacetimeN 1 | p 0 0 ≤ E_mid}
  obtain ⟨hS_meas, hS_pos, hS_lt⟩ := klMeasure_energyCap_pos_and_lt_top hm₀ hE_gt
  let g_ind : Lp ℂ 2 (klMeasure m₀) := indicatorConstLp 2 hS_meas hS_lt.ne (1 : ℂ)
  let ψ : fiberHilbert (klMassShellFiber m₀ hm₀) := WithLp.toLp 2 ((0 : ℂ), g_ind)
  have hperp : ⟪fiberVacuum (klMassShellFiber m₀ hm₀), ψ⟫_ℂ = 0 := by
    rw [inner_fiberVacuum_eq]
  have hψ_sq : ‖ψ‖ ^ 2 = (klMeasure m₀).real S_mid := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    dsimp [ψ]
    rw [norm_zero, zero_pow two_ne_zero, zero_add, norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hi := L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℂ) hS_meas hS_meas
      hS_lt.ne hS_lt.ne (1 : ℂ) (1 : ℂ)
    change ⟪g_ind, g_ind⟫_ℂ = _ at hi
    rw [Set.inter_self, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (1 : ℂ)] at hi
    simp only [norm_one, RCLike.ofReal_one, one_pow, Complex.real_smul, mul_one] at hi
    rw [hi]; simp; rfl
  have hS_real_pos : 0 < (klMeasure m₀).real S_mid := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hψ_pos : 0 < ‖ψ‖ := by
    by_contra hle
    have h0 : ‖ψ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hψ_sq
    linarith
  refine ⟨ψ, hperp, norm_pos_iff.mp hψ_pos, ?_⟩
  let y₁ : Spacetime4 := ![1, 0, 0, 0]
  have hy₁ : y₁ ∈ ClosedForwardCone4D := ⟨by simp [y₁], by simp [y₁, minkowskiSq4]⟩
  have hpt1 : properTime4D y₁ = 1 := by
    rw [properTime4D, minkowskiSq4]; simp [y₁]
  rw [hpt1, mul_one]
  let T_y := boundedMultLpCLM (tubePhaseMult (klMassShellFiber m₀ hm₀) 0 y₁)
    (measurable_tubePhaseMult (klMassShellFiber m₀ hm₀) 0 y₁) _ (Real.exp_pos _).le
    (norm_tubePhaseMult_ae_le hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁) g_ind
  have hout_sq : ‖fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁ ψ‖ ^ 2 =
      ∫ p : SpacetimeN 1, ‖T_y p‖ ^ 2 ∂(klMeasure m₀) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [ψ, fiberUTube, prodWithLp2CLM_fst, prodWithLp2CLM_snd,
      ofLp_fst_prodWithLp2CLM, ofLp_snd_prodWithLp2CLM, ContinuousLinearMap.id_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, norm_zero, zero_pow two_ne_zero, zero_add,
      norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change (∫ p : SpacetimeN 1, inner ℂ (T_y p) (T_y p) ∂(klMeasure m₀)).re = _
    have hre := (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) T_y T_y)).symm
    dsimp only [Complex.reCLM_apply, Function.comp_apply] at hre
    rw [hre]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ rfl)
  have hout_ge : Real.exp (-2 * E_mid) * (klMeasure m₀).real S_mid ≤
      ‖fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁ ψ‖ ^ 2 := by
    rw [hout_sq]
    have hc_m := coeFn_boundedMultLpCLM (tubePhaseMult (klMassShellFiber m₀ hm₀) 0 y₁)
      (measurable_tubePhaseMult (klMassShellFiber m₀ hm₀) 0 y₁) _ (Real.exp_pos _).le
      (norm_tubePhaseMult_ae_le hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁) g_ind
    have hc_i := @indicatorConstLp_coeFn _ _ _ 2 (klMeasure m₀) _ S_mid hS_meas hS_lt.ne (1 : ℂ)
    have hint_lo : Integrable (S_mid.indicator (fun _ : SpacetimeN 1 ↦ Real.exp (-2 * E_mid)))
        (klMeasure m₀) :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_lt.ne)
    have hint_hi : Integrable (fun p : SpacetimeN 1 ↦ ‖T_y p‖ ^ 2) (klMeasure m₀) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable T_y)).mp (Lp.memLp T_y)
    have hmono := integral_mono_ae hint_lo hint_hi ?_
    · rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at hmono
      exact hmono
    · filter_upwards [hc_m, hc_i] with p em ei
      rw [em, ei]
      by_cases hpS : p ∈ S_mid
      · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpS, mul_one,
            norm_tubePhaseMult_eq, coneClamp_of_mem hy₁]
        have hmy : minkowskiInner4 ((klMassShellFiber m₀ hm₀).π p) y₁ = p 0 0 := by
          unfold klMassShellFiber minkowskiInner4; simp [y₁]
        rw [hmy, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith [show p 0 0 ≤ E_mid from hpS])
      · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS, mul_zero, norm_zero,
            zero_pow two_ne_zero]
  have hexp_sq : (Real.exp (-E_mid) * ‖ψ‖) ^ 2 = Real.exp (-2 * E_mid) * (klMeasure m₀).real S_mid := by
    rw [mul_pow, hψ_sq, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hge_norm : Real.exp (-E_mid) * ‖ψ‖ ≤ ‖fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁ ψ‖ := by
    have hsq_le : (Real.exp (-E_mid) * ‖ψ‖) ^ 2 ≤
        ‖fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁ ψ‖ ^ 2 := hexp_sq ▸ hout_ge
    nlinarith [norm_nonneg (fiberUTube hm₀.le (klMassShellFiber m₀ hm₀) 0 y₁ ψ),
      mul_pos (Real.exp_pos (-E_mid)) hψ_pos, hsq_le]
  have hstrict : Real.exp (-Δ) * ‖ψ‖ < Real.exp (-E_mid) * ‖ψ‖ :=
    mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) hψ_pos
  exact hstrict.trans_le hge_norm

end

end Aperanton.OffDiagOSWightmanWeld4D
