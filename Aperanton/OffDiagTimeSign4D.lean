/-
  Aperanton/OffDiagTimeSign4D.lean -- THE SIGN OF THE TIME: THE TARGET'S TRANSLATION BY THE TIME `t`
  IS `osRealTime (-t)`, DECIDED BY THE TARGET'S OWN SPECTRAL FIELD ON A FAMILY WHERE THE ANSWER IS
  KNOWN, ON BOTH SIDES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 43.2
  (staked alone, `3dae763f95`, before any line of this file), rows T1, T2, T3.

  Lane A7's `osRealTime t` is `e^{-itH}`: a vector of the energy `Δ` is turned by `e^{-iΔt}`
  (`tele_realTime_phase`).  The target's `minkowskiFourier` is `∫ f(x) e^{i(p₀x₀ - p·x)} dx` and
  its mass shell has `p₀ > 0`.  So the operator the target's spectral fields admit at the time `t`
  is `e^{+itH} = osRealTime (-t)`.

  What is proved.
   T1  `exists_minkowskiFourier_eq`: every Schwartz function on Euclidean `ℝ⁴` is the Minkowski
       transform, read at `ξ(p) = (-p₀, p₁, p₂, p₃)/(2π)`, of a Schwartz function on spacetime.
   T2  `tele_spec_perp`: for the flipping sign at `Δ > 0`, with `U(x) = osRealTime(-x₀)·V(x_space)`,
       the statement of the target's `hFourier_spec_perp` holds.
   T3  `tele_spec_perp_wrong_sign`: with `U'(x) = osRealTime(+x₀)·V(x_space)` it fails.

  NOT proved: the field for a limit of the lattice (it needs the momenta and the boosts).  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSpaceRotControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D

noncomputable section

/-- The part of a vector of spacetime in the space. -/
def spacePart (a : Spacetime4) : Fin 3 → ℝ := fun k ↦ a k.succ

/-! ## T1. A Schwartz function with a prescribed Minkowski transform -/

/-- Spacetime as Euclidean `ℝ⁴`. -/
def toEuc : Spacetime4 ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 x
      invFun := fun v ↦ WithLp.ofLp v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

lemma toEuc_apply (x : Spacetime4) (μ : Fin 4) : toEuc x μ = x μ := rfl

lemma measurePreserving_toEuc :
    MeasurePreserving (toEuc : Spacetime4 → EuclideanSpace ℝ (Fin 4)) volume volume :=
  PiLp.volume_preserving_toLp (Fin 4)

/-- The frequency of Mathlib's Fourier transform that the momentum `p` reads. -/
def xiVec (p : Spacetime4) : Spacetime4 :=
  fun μ ↦ (if μ = 0 then -p 0 else p μ) / (2 * Real.pi)

/-- The same, as a point of Euclidean `ℝ⁴`. -/
def xi (p : Spacetime4) : EuclideanSpace ℝ (Fin 4) := toEuc (xiVec p)

lemma xi_apply (p : Spacetime4) (μ : Fin 4) : xi p μ = xiVec p μ := rfl

lemma xiVec_zero (p : Spacetime4) : xiVec p 0 = -p 0 / (2 * Real.pi) := by
  simp [xiVec]

lemma xiVec_one (p : Spacetime4) : xiVec p 1 = p 1 / (2 * Real.pi) := by
  simp [xiVec]

lemma xiVec_two (p : Spacetime4) : xiVec p 2 = p 2 / (2 * Real.pi) := by
  simp [xiVec]

lemma xiVec_three (p : Spacetime4) : xiVec p 3 = p 3 / (2 * Real.pi) := by
  simp [xiVec]

/-- The phase of Mathlib's transform at `ξ(p)` is the Minkowski phase at `p`. -/
lemma inner_toEuc_xi (x p : Spacetime4) :
    -2 * Real.pi * inner ℝ (toEuc x) (xi p) = minkowskiInner4 p x := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ μ : Fin 4, inner ℝ (toEuc x μ) (xi p μ) = x μ * xiVec p μ := fun μ ↦ by
    show inner ℝ (x μ) (xiVec p μ) = x μ * xiVec p μ
    simp [mul_comm]
  have h : inner ℝ (toEuc x) (xi p) =
      x 0 * xiVec p 0 + x 1 * xiVec p 1 + x 2 * xiVec p 2 + x 3 * xiVec p 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four, e, e, e, e]
  rw [h, xiVec_zero, xiVec_one, xiVec_two, xiVec_three]
  unfold minkowskiInner4
  field_simp
  ring

/-- **T1 (page 43.2): EVERY SCHWARTZ FUNCTION ON EUCLIDEAN `ℝ⁴` IS A MINKOWSKI TRANSFORM.**  For
every Schwartz `h` there is a Schwartz `f` on spacetime with `minkowskiFourier f p = h (ξ(p))` at
every `p`. -/
theorem exists_minkowskiFourier_eq (h : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ) :
    ∃ f : SchwartzMap Spacetime4 ℂ, ∀ p : Spacetime4, minkowskiFourier f p = h (xi p) := by
  obtain ⟨g, hinv⟩ : ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ, 𝓕 g = h :=
    ⟨𝓕⁻ h, FourierTransform.fourier_fourierInv_eq h⟩
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toEuc g, fun p ↦ ?_⟩
  have e := MeasurePreserving.integral_comp' (f := toEuc.toHomeomorph.toMeasurableEquiv)
    measurePreserving_toEuc
    (fun v : EuclideanSpace ℝ (Fin 4) ↦
      Complex.exp ((↑(-2 * Real.pi * inner ℝ v (xi p)) : ℂ) * Complex.I) • g v)
  have hF : (𝓕 g) (xi p) =
      ∫ v : EuclideanSpace ℝ (Fin 4),
        Complex.exp ((↑(-2 * Real.pi * inner ℝ v (xi p)) : ℂ) * Complex.I) • g v :=
    Real.fourier_eq' (⇑g) (xi p)
  have hh : h (xi p) = (𝓕 g) (xi p) := by rw [hinv]
  rw [hh, hF, ← e]
  unfold minkowskiFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show g (toEuc x) * Complex.exp (Complex.I * (minkowskiInner4 p x : ℂ)) =
    Complex.exp ((↑(-2 * Real.pi * inner ℝ (toEuc x) (xi p)) : ℂ) * Complex.I) •
      g (toEuc x)
  rw [inner_toEuc_xi, smul_eq_mul, mul_comm ((minkowskiInner4 p x : ℝ) : ℂ) Complex.I]
  exact mul_comm _ _

/-! ## The flipping sign: its space translations are the identity, its vectors have the energy `Δ` -/

lemma wInt_transFn_space (c : ℝ) (s : Fin 3 → ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    wInt c (transFn (spaceVec s) f) = wInt c f := by
  unfold wInt
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ f w * ((Real.exp (c * w 0) : ℝ) : ℂ)) (spaceVec s)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (v - spaceVec s) * ((Real.exp (c * v 0) : ℝ) : ℂ) =
    f (v - spaceVec s) * ((Real.exp (c * (v - spaceVec s) 0) : ℝ) : ℂ)
  have e : (v - spaceVec s) 0 = v 0 := by
    show v 0 - spaceVec s 0 = v 0
    rw [spaceVec_time, sub_zero]
  rw [e]

lemma teleA_strans (Δ : ℝ) (s : Fin 3 → ℝ) (Q : PChain) :
    teleA Δ (Q.strans s).toChain = teleA Δ Q.toChain := by
  show (∏ i : Fin Q.r, wInt (sg Q.r * sg i * Δ) (transFn (spaceVec s) (Q.f i))).re =
    (∏ i : Fin Q.r, wInt (sg Q.r * sg i * Δ) (Q.f i)).re
  rw [Finset.prod_congr rfl fun i _ ↦ wInt_transFn_space _ s (Q.f i)]

lemma tele_pairVal (Δ : ℝ) (hΔ : 0 ≤ Δ) (P Q : PChain) :
    pairVal (teleS Δ hΔ) P Q =
      ((ewR (P.r + Q.r) * (teleA Δ P.toChain * teleA Δ Q.toChain) : ℝ) : ℂ) :=
  teleS_pair_real Δ hΔ P.toChain Q.toChain

lemma tele_kern_strans (Δ : ℝ) (hΔ : 0 ≤ Δ) (s : Fin 3 → ℝ) (P Q : PChain) :
    kern (teleS Δ hΔ) P (Q.strans s) = kern (teleS Δ hΔ) P Q := by
  unfold kern
  rw [tele_pairVal Δ hΔ P (Q.strans s), tele_pairVal Δ hΔ (Q.strans s) P,
    tele_pairVal Δ hΔ P Q, tele_pairVal Δ hΔ Q P, teleA_strans]

/-- The flipping sign has the identity at every translation of the space: its kernel reads the
times only. -/
theorem tele_spaceOp_eq_one (Δ : ℝ) (hΔ : 0 ≤ Δ) (s : Fin 3 → ℝ) :
    spaceOp (tele_osHyp Δ hΔ) s = 1 :=
  spaceOp_eq_one_of_kern (tele_osHyp Δ hΔ) s (tele_kern_strans Δ hΔ s)

/-- A vector of the complexified space is its real part plus `i` times its imaginary part. -/
lemma cx_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : Cx H) :
    u = Cx.ofReal u.re + Complex.I • Cx.ofReal u.im := by
  ext <;> simp

/-- The real time of the flipping sign turns every COMPLEX vector orthogonal to the vacuum by the
phase `e^{-iΔt}`. -/
theorem tele_realTime_phase_complex (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) (t : ℝ) :
    osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ)) t ψ =
      Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • ψ := by
  have hre : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ.re = 0 := by
    have h := congrArg Complex.re hψ
    rw [Cx.inner_re, Complex.zero_re] at h
    have h0 : inner ℝ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))).im ψ.im = 0 := by
      show inner ℝ (0 : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ.im = 0
      exact inner_zero_left _
    rw [h0, add_zero] at h
    exact h
  have him : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ.im = 0 := by
    have h := congrArg Complex.im hψ
    rw [Cx.inner_im, Complex.zero_im] at h
    have h0 : inner ℝ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))).im ψ.re = 0 := by
      show inner ℝ (0 : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ.re = 0
      exact inner_zero_left _
    rw [h0, sub_zero] at h
    exact h
  have h1 := tele_realTime_phase Δ hΔ ψ.re hre t
  have h2 := tele_realTime_phase Δ hΔ ψ.im him t
  calc osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ)) t ψ
      = osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ)) t
          (Cx.ofReal ψ.re + Complex.I • Cx.ofReal ψ.im) := by rw [← cx_decomp ψ]
    _ = Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • Cx.ofReal ψ.re +
          Complex.I • (Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • Cx.ofReal ψ.im) := by
        rw [map_add, map_smul, h1, h2]
    _ = Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) •
          (Cx.ofReal ψ.re + Complex.I • Cx.ofReal ψ.im) := by
        rw [smul_add, smul_comm]
    _ = Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • ψ := by rw [← cx_decomp ψ]

/-- The translation by the time `t` and the vector `s` of the space, on a vector of the flipping
sign orthogonal to the vacuum. -/
lemma tele_osST_apply (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) (t : ℝ)
    (s : Fin 3 → ℝ) :
    osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ)) t s ψ =
      Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • ψ := by
  rw [osST_apply, tele_spaceOp_eq_one, Cx.map_one]
  exact tele_realTime_phase_complex Δ hΔ ψ hψ t

/-- The Minkowski phase at a momentum on the time axis. -/
lemma minkowskiInner4_timeVec (E : ℝ) (x : Spacetime4) :
    minkowskiInner4 (timeVec E) x = E * x 0 := by
  unfold minkowskiInner4 timeVec
  simp

/-! ## T2. The side that passes -/

/-- With the sign `osRealTime (-x₀)`, the pairing of a test function with a matrix element of the
flipping sign is the Minkowski transform at the momentum `(Δ, 0, 0, 0)`. -/
theorem tele_pairing_eq (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (φ ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ)) (-(x 0))
          (spacePart x) ψ) =
      minkowskiFourier f (timeVec Δ) * inner ℂ φ ψ := by
  unfold minkowskiFourier
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show f x * inner ℂ φ
      (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ)) (-(x 0))
        (spacePart x) ψ) =
    f x * Complex.exp (Complex.I * (minkowskiInner4 (timeVec Δ) x : ℂ)) * inner ℂ φ ψ
  rw [tele_osST_apply Δ hΔ ψ hψ, inner_smul_right, minkowskiInner4_timeVec]
  have e : -(Δ : ℂ) * (((-(x 0) : ℝ) : ℂ) * Complex.I) = Complex.I * ((Δ * x 0 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  ring

/-- **T2 (page 43.2): THE FLIPPING SIGN PASSES THE TARGET'S `hFourier_spec_perp` WITH THE SIGN
`osRealTime (-x₀)`.**  For every `φ`, every `ψ` orthogonal to the vacuum and every test function
whose Minkowski transform vanishes on the positive mass shell of the mass `Δ`, the pairing with
`⟪φ, U(x) ψ⟫`, `U(x) = osRealTime(-x₀)·V(x_space)`, is `0`. -/
theorem tele_spec_perp (Δ : ℝ) (hΔ : 0 < Δ)
    (φ ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ.le)))
    (f : SchwartzMap Spacetime4 ℂ)
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) ψ = 0)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (spaceOp (tele_osHyp Δ hΔ.le)) (-(x 0))
          (spacePart x) ψ) = 0 := by
  rw [tele_pairing_eq Δ hΔ.le φ ψ hψ f]
  have hmem : timeVec Δ ∈ PositiveMassShell4D Δ := by
    refine ⟨?_, ?_⟩
    · show 0 < timeVec Δ 0
      unfold timeVec
      simpa using hΔ
    · show Δ ^ 2 ≤ minkowskiSq4 (timeVec Δ)
      unfold minkowskiSq4 timeVec
      simp
  rw [hf _ hmem, zero_mul]

/-! ## T3. The side that fails -/

/-- With the sign `osRealTime (+x₀)` the pairing is the Minkowski transform at `(-Δ, 0, 0, 0)`. -/
theorem tele_pairing_eq_wrong (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (φ ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ)) (x 0)
          (spacePart x) ψ) =
      minkowskiFourier f (timeVec (-Δ)) * inner ℂ φ ψ := by
  unfold minkowskiFourier
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show f x * inner ℂ φ
      (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ)) (x 0)
        (spacePart x) ψ) =
    f x * Complex.exp (Complex.I * (minkowskiInner4 (timeVec (-Δ)) x : ℂ)) * inner ℂ φ ψ
  rw [tele_osST_apply Δ hΔ ψ hψ, inner_smul_right, minkowskiInner4_timeVec]
  have e : -(Δ : ℂ) * (((x 0 : ℝ) : ℂ) * Complex.I) = Complex.I * ((-Δ * x 0 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  ring

/-- A bump on Euclidean `ℝ⁴` at the centre `c`, as a Schwartz function: `1` at `c`, `0` at the
distance `1` and beyond, scaled by the radius. -/
def eucBump (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r) :
    SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ :=
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  HasCompactSupport.toSchwartzMap
    (f := fun v : EuclideanSpace ℝ (Fin 4) ↦ ((b v : ℝ) : ℂ))
    (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

lemma eucBump_center (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r) :
    eucBump c r hr c = 1 := by
  show (((⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump c) c : ℝ) : ℂ) = 1
  rw [ContDiffBump.one_of_mem_closedBall]
  · rfl
  · exact Metric.mem_closedBall_self (half_pos hr).le

lemma eucBump_far (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin 4)) (hv : r ≤ dist v c) : eucBump c r hr v = 0 := by
  show (((⟨r / 2, r, half_pos hr, half_lt_self hr⟩ : ContDiffBump c) v : ℝ) : ℂ) = 0
  rw [ContDiffBump.zero_of_le_dist]
  · rfl
  · exact hv

/-- **T3 (page 43.2): WITH THE OTHER SIGN THE FLIPPING SIGN FAILS THE TARGET'S
`hFourier_spec_perp`.**  There are a vector `ψ` orthogonal to the vacuum and a test function whose
Minkowski transform vanishes on the positive mass shell of the mass `Δ`, with a pairing with
`⟪ψ, U'(x) ψ⟫`, `U'(x) = osRealTime(+x₀)·V(x_space)`, that is not `0`. -/
theorem tele_spec_perp_wrong_sign (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ (ψ : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) (f : SchwartzMap Spacetime4 ℂ),
      inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) ψ = 0 ∧
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) ∧
      ∫ x : Spacetime4, f x * inner ℂ ψ
          (osST (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (spaceOp (tele_osHyp Δ hΔ.le)) (x 0)
            (spacePart x) ψ) ≠ 0 := by
  obtain ⟨ψ₀, hperp, hne⟩ := tele_excited Δ hΔ.le
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr : (0 : ℝ) < Δ / (2 * Real.pi) := div_pos hΔ hπ
  obtain ⟨f, hf⟩ := exists_minkowskiFourier_eq (eucBump (xi (timeVec (-Δ))) (Δ / (2 * Real.pi)) hr)
  have hψ : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) (Cx.ofReal ψ₀) = 0 := by
    show inner ℂ (Cx.ofReal (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ.le)))) (Cx.ofReal ψ₀) = 0
    rw [Cx.inner_ofReal, hperp, Complex.ofReal_zero]
  refine ⟨Cx.ofReal ψ₀, f, hψ, ?_, ?_⟩
  · intro p hp
    rw [hf p]
    refine eucBump_far _ _ hr _ ?_
    -- the first coordinates of `ξ(p)` and of the centre differ by more than the radius
    have h0 : ‖(xi p - xi (timeVec (-Δ))) 0‖ ≤ ‖xi p - xi (timeVec (-Δ))‖ :=
      PiLp.norm_apply_le (xi p - xi (timeVec (-Δ))) 0
    have e0 : (xi p - xi (timeVec (-Δ))) 0 = -p 0 / (2 * Real.pi) - Δ / (2 * Real.pi) := by
      show xi p 0 - xi (timeVec (-Δ)) 0 = _
      rw [xi_apply, xi_apply, xiVec_zero, xiVec_zero]
      have ht : timeVec (-Δ) 0 = -Δ := by
        unfold timeVec
        simp
      rw [ht, neg_neg]
    rw [e0, Real.norm_eq_abs] at h0
    have hp0 : 0 < p 0 := hp.1
    have hneg : -p 0 / (2 * Real.pi) - Δ / (2 * Real.pi) < 0 := by
      have h1 : -p 0 / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) hπ
      linarith
    rw [abs_of_neg hneg] at h0
    rw [dist_eq_norm]
    have h2 : 0 < p 0 / (2 * Real.pi) := div_pos hp0 hπ
    have h3 : -(-p 0 / (2 * Real.pi) - Δ / (2 * Real.pi)) =
        p 0 / (2 * Real.pi) + Δ / (2 * Real.pi) := by ring
    rw [h3] at h0
    linarith
  · rw [tele_pairing_eq_wrong Δ hΔ.le (Cx.ofReal ψ₀) (Cx.ofReal ψ₀) hψ f, hf,
      eucBump_center, one_mul, Cx.inner_ofReal]
    have hpos : 0 < inner ℝ ψ₀ ψ₀ := real_inner_self_pos.mpr hne
    exact_mod_cast hpos.ne'

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.exists_minkowskiFourier_eq
#print axioms Aperanton.OffDiagOSDatum.tele_spaceOp_eq_one
#print axioms Aperanton.OffDiagOSDatum.tele_realTime_phase_complex
#print axioms Aperanton.OffDiagOSDatum.tele_pairing_eq
#print axioms Aperanton.OffDiagOSDatum.tele_spec_perp
#print axioms Aperanton.OffDiagOSDatum.tele_pairing_eq_wrong
#print axioms Aperanton.OffDiagOSDatum.tele_spec_perp_wrong_sign
