/-
  Aperanton/OffDiagBumpSectorControl4D.lean -- THE LIVE SIDE OF SECTION 45: THE SIGN WITH A PHASE
  IN THE SPACE IS NOT INVARIANT UNDER `O(4)` AT THE ORDER 2, AND THE MEASURE OF THE VECTOR OF ITS
  RADIAL BUMP GIVES ALL ITS MASS TO TWO POINTS OUTSIDE THE CLOSED FORWARD CONE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), row W1.

  The family is `waveS 1` of section 43's control, which has the four properties (`wave_osHyp 1`).
  `u = bumpC (wave_osHyp 1) ε t₁` is the vector of its radial bump of radius `ε` at `t₁e₀`.

  What is proved, for `0 < ε < t₁`.
   W1  `wave_bump_momentumMeasure`: `μ_u = (‖u‖²/2)·(δ_{(0,1,0,0)} + δ_{(0,-1,0,0)})`.
       `wave_bump_norm_pos`: `‖u‖² > 0` when `ε ≤ 1`.
       `wave_bump_cone_null`: `μ_u` gives no mass to the closed forward cone.
       `wave_not_o4Inv2`: `waveS 1` is not invariant under `O(4)` at the order 2 (by C1: were it
       invariant, the measure would be carried by the cone).

  So the hypothesis `O4Inv2` of C1 is not idle: a family with the four properties that lacks it has
  a bump whose measure is outside the cone.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpSector4D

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
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment

noncomputable section

/-! ## The radial bump: its sign and its value at the centre -/

lemma radialRaw_re_nonneg (ε : ℝ) (c v : Spacetime4) : 0 ≤ (radialRaw ε c v).re := by
  unfold radialRaw
  rw [Complex.ofReal_re]
  exact Real.smoothTransition.nonneg _

lemma radialRaw_re_center_pos {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    0 < (radialRaw ε c c).re := by
  unfold radialRaw
  rw [Complex.ofReal_re, sub_self, euclidNormSq4_zero, sub_zero,
    div_self (pow_ne_zero 2 hε.ne')]
  exact Real.smoothTransition.pos_of_pos one_pos

/-- The coefficient of a radial bump of radius at most `1` centred on the time axis, at the wave
number `1`, is not zero: its real part is the integral of a non-negative bump against a cosine
that is positive on its support. -/
lemma cInt_radialBump_re_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (c : Spacetime4)
    (hc1 : c 1 = 0) : 0 < (cInt (-1) (radialBump ε hε c)).re := by
  unfold cInt
  have hcont : Continuous (fun v : Spacetime4 ↦ radialBump ε hε c v * ph (-1 * v 1)) :=
    (radialBump ε hε c).continuous.mul
      (continuous_ph.comp (continuous_const.mul (continuous_apply 1)))
  have hsupp0 : HasCompactSupport (fun v : Spacetime4 ↦ radialBump ε hε c v) :=
    radialRaw_hasCompactSupport hε c
  have hsupp : HasCompactSupport (fun v : Spacetime4 ↦ radialBump ε hε c v * ph (-1 * v 1)) :=
    hsupp0.mul_right
  have hint : Integrable (fun v : Spacetime4 ↦ radialBump ε hε c v * ph (-1 * v 1)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hpt : ∀ v : Spacetime4, (radialBump ε hε c v * ph (-1 * v 1)).re =
      (radialBump ε hε c v).re * Real.cos (v 1) := fun v ↦ by
    have him : (radialBump ε hε c v).im = 0 := radialRaw_im ε c v
    have e : -1 * v 1 = -(v 1) := by ring
    rw [Complex.mul_re, him, zero_mul, sub_zero, ph_re, e, Real.cos_neg]
  have hre : (∫ v : Spacetime4, radialBump ε hε c v * ph (-1 * v 1)).re =
      ∫ v : Spacetime4, (radialBump ε hε c v).re * Real.cos (v 1) := by
    have h := (Complex.reCLM.integral_comp_comm hint).symm
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hpt v))
  rw [hre]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
  · exact (Complex.continuous_re.comp (radialBump ε hε c).continuous).mul
      (Real.continuous_cos.comp (continuous_apply 1))
  · exact (Complex.reCLM.integrable_comp hint).congr
      (Filter.Eventually.of_forall fun v ↦ hpt v)
  · intro v
    show 0 ≤ (radialBump ε hε c v).re * Real.cos (v 1)
    by_cases hv : radialBump ε hε c v = 0
    · rw [hv, Complex.zero_re, zero_mul]
    · have h1 := abs_lt.mp (abs_coord_lt_of_radialRaw_ne_zero hε hv 1)
      rw [hc1, sub_zero] at h1
      have hpi := Real.pi_gt_three
      have hcos : 0 < Real.cos (v 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], by linarith [h1.2]⟩
      exact mul_nonneg (radialRaw_re_nonneg ε c v) hcos.le
  · show (radialBump ε hε c c).re * Real.cos (c 1) ≠ 0
    rw [hc1, Real.cos_zero, mul_one]
    exact (radialRaw_re_center_pos hε c).ne'

lemma cInt_radialBump_ne_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (c : Spacetime4)
    (hc1 : c 1 = 0) : cInt (-1) (radialBump ε hε c) ≠ 0 := by
  intro h
  have hp := cInt_radialBump_re_pos hε hε1 c hc1
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-! ## The wave on a radial bump -/

section Wave


lemma waveA_bumpAdm {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) (κ : ℝ) :
    waveA κ (bumpAdm ε hε c hc).toChain = cInt (-κ) (radialBump ε hε c) := by
  show (∏ i : Fin 1, cInt (sg 1 * sg i * κ) (radialBump ε hε c)) = _
  rw [Fin.prod_univ_one]
  show cInt (sg 1 * sg 0 * κ) (radialBump ε hε c) = _
  have e : sg 1 * sg 0 * κ = -κ := by
    rw [sg_zero, sg_one]
    ring
  rw [e]

lemma waveA_strans_bumpAdm {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) (κ : ℝ)
    (s : Fin 3 → ℝ) :
    waveA κ ((bumpAdm ε hε c hc).strans s).toChain =
      ph (-(κ * s 0)) * cInt (-κ) (radialBump ε hε c) := by
  show (∏ i : Fin 1, cInt (sg 1 * sg i * κ) (transFn (spaceVec s) (radialBump ε hε c))) = _
  rw [Fin.prod_univ_one]
  show cInt (sg 1 * sg 0 * κ) (transFn (spaceVec s) (radialBump ε hε c)) = _
  have e : sg 1 * sg 0 * κ = -κ := by
    rw [sg_zero, sg_one]
    ring
  rw [e, cInt_transFn, neg_mul]

/-- The kernel of the bump's generator with its translate by `s`: `|a|² cos s₁`. -/
lemma wave_kern_bump_strans {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0)
    (s : Fin 3 → ℝ) :
    kern (waveS 1) (bumpGen ε c) ((bumpGen ε c).strans s) =
      Complex.normSq (cInt (-1) (radialBump ε hε c)) * Real.cos (s 0) := by
  rw [bumpGen_of hε c hc]
  have h2 : Even ((bumpAdm ε hε c hc).r + ((bumpAdm ε hε c hc).strans s).r) := ⟨1, rfl⟩
  have h2' : Even (((bumpAdm ε hε c hc).strans s).r + (bumpAdm ε hε c hc).r) := ⟨1, rfl⟩
  have hp1 : pairVal (waveS 1) (bumpAdm ε hε c hc) ((bumpAdm ε hε c hc).strans s) =
      ((Complex.normSq (cInt (-1) (radialBump ε hε c)) : ℝ) : ℂ) * ph (-(s 0)) := by
    rw [wave_pairVal, ite_eq_left h2, waveA_bumpAdm, waveA_strans_bumpAdm, one_mul,
      Complex.normSq_eq_conj_mul_self]
    ring
  have hp2 : pairVal (waveS 1) ((bumpAdm ε hε c hc).strans s) (bumpAdm ε hε c hc) =
      ((Complex.normSq (cInt (-1) (radialBump ε hε c)) : ℝ) : ℂ) * ph (s 0) := by
    rw [wave_pairVal, ite_eq_left h2', waveA_bumpAdm, waveA_strans_bumpAdm, one_mul, map_mul,
      ← ph_neg, neg_neg, Complex.normSq_eq_conj_mul_self]
    ring
  unfold kern
  rw [hp1, hp2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ph_re, ph_re, Real.cos_neg]
  ring

end Wave

/-! ## W1. The measure of the wave's bump -/

section Measure


lemma norm_sq_wave_bump {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    ‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 =
      Complex.normSq (cInt (-1) (radialBump ε hε (ctr t₁ 0))) := by
  have h := wave_kern_bump_strans hε (ctr t₁ 0) ht₁ 0
  have z : ((0 : Fin 3 → ℝ)) 0 = 0 := rfl
  rw [PChain.strans_zero, z, Real.cos_zero, mul_one] at h
  unfold bumpC
  rw [Cx.norm_ofReal, ← real_inner_self_eq_norm_sq, inner_bumpVec, h]

/-- **W1: THE BUMP'S VECTOR IS NOT ZERO**, for a radius at most `1`. -/
theorem wave_bump_norm_pos {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (hε1 : ε ≤ 1) :
    0 < ‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 := by
  rw [norm_sq_wave_bump hε ht₁]
  exact Complex.normSq_pos.mpr (cInt_radialBump_ne_zero hε hε1 (ctr t₁ 0) rfl)

/-- The matrix element of a translation in the vector of the bump: `‖u‖² cos x₁`. -/
lemma wave_inner_stOp_bump {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (x : Spacetime4) :
    inner ℂ (bumpC (wave_osHyp 1) ε t₁)
        (stOp (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1))) x
          (bumpC (wave_osHyp 1) ε t₁)) =
      ((‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 * Real.cos (x 1) : ℝ) : ℂ) := by
  show inner ℂ (bumpC (wave_osHyp 1) ε t₁)
    (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1)) (-(x 0)) (spacePart x)
      (bumpC (wave_osHyp 1) ε t₁)) = _
  rw [osST_apply, wave_realTime_eq_one]
  show inner ℂ (Cx.ofReal (bumpVec (wave_osHyp 1) ε (ctr t₁ 0)))
    (Cx.map (spaceOp (wave_osHyp 1) (spacePart x))
      (Cx.ofReal (bumpVec (wave_osHyp 1) ε (ctr t₁ 0)))) = _
  rw [Cx.map_ofReal, Cx.inner_ofReal,
    spaceOp_bumpVec (wave_osHyp 1) hε (ctr t₁ 0) ht₁ (spacePart x), inner_bumpVec,
    ← bumpGen_strans hε (ctr t₁ 0) ht₁ (spacePart x),
    wave_kern_bump_strans hε (ctr t₁ 0) ht₁ (spacePart x), norm_sq_wave_bump hε ht₁]
  rfl

/-- **W1: THE MEASURE OF THE VECTOR OF THE WAVE'S RADIAL BUMP IS HALF ITS MASS AT EACH OF
`(0, 1, 0, 0)` AND `(0, -1, 0, 0)`.** -/
theorem wave_bump_momentumMeasure {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) (bumpC (wave_osHyp 1) ε t₁) =
      ENNReal.ofReal (‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 / 2) •
        (Measure.dirac (waveMom 1) + Measure.dirac (waveMom (-1))) := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal (‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 / 2) •
      (Measure.dirac (waveMom 1) + Measure.dirac (waveMom (-1)))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine momentumMeasure_unique _ (bumpC (wave_osHyp 1) ε t₁) fun x ↦ ?_
  rw [wave_inner_stOp_bump hε ht₁, integral_smul_two_dirac _ (by positivity) _ _,
    minkowski_waveMom, minkowski_waveMom]
  have hcos : Complex.exp (Complex.I * ((-(1 * x 1) : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((-(-1 * x 1) : ℝ) : ℂ)) = 2 * ((Real.cos (x 1) : ℝ) : ℂ) := by
    have e1 : Complex.I * ((-(1 * x 1) : ℝ) : ℂ) = -((x 1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have e2 : Complex.I * ((-(-1 * x 1) : ℝ) : ℂ) = ((x 1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e1, e2, Complex.ofReal_cos, Complex.two_cos]
    exact add_comm _ _
  rw [hcos]
  push_cast
  ring

lemma waveMom_two (σ : ℝ) : waveMom σ 2 = 0 := by simp [waveMom]

lemma waveMom_three (σ : ℝ) : waveMom σ 3 = 0 := by simp [waveMom]

/-- A momentum `(0, σ, 0, 0)` with `σ ≠ 0` is outside the closed forward cone. -/
lemma waveMom_not_mem_cone {σ : ℝ} (hσ : σ ≠ 0) : waveMom σ ∉ ClosedForwardCone4D := by
  intro h
  have h2 : 0 ≤ minkowskiSq4 (waveMom σ) := h.2
  unfold minkowskiSq4 at h2
  rw [waveMom_zero, waveMom_one, waveMom_two, waveMom_three] at h2
  have hpos : 0 < σ ^ 2 := by positivity
  linarith

/-- **W1: THE MEASURE GIVES NO MASS TO THE CLOSED FORWARD CONE.** -/
theorem wave_bump_cone_null {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) (bumpC (wave_osHyp 1) ε t₁)
      ClosedForwardCone4D = 0 := by
  rw [wave_bump_momentumMeasure hε ht₁, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_of_notMem (waveMom_not_mem_cone one_ne_zero),
    Set.indicator_of_notMem (waveMom_not_mem_cone (by norm_num : (-1 : ℝ) ≠ 0)), add_zero,
    smul_zero]

end Measure

/-- **W1: THE SIGN WITH A PHASE IN THE SPACE IS NOT INVARIANT UNDER `O(4)` AT THE ORDER 2.**  Were
it invariant, C1 would put the measure of its radial bump on the closed forward cone; that measure
has all its mass outside it, and the mass is not `0`. -/
theorem wave_not_o4Inv2 : ¬ O4Inv2 (waveS 1) := by
  intro hinv
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have ht₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hcone := bump_cone (wave_osHyp 1) hinv hε ht₁
  have hnull := wave_bump_cone_null hε ht₁
  have huniv : momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1))
      (bumpC (wave_osHyp 1) (1 / 2) 1) Set.univ = 0 := by
    rw [← Set.union_compl_self ClosedForwardCone4D]
    exact measure_union_null hnull hcone
  have hmass := momentumMeasure_real_univ (offDiag_spaceTimeLaws (wave_osHyp 1))
    (bumpC (wave_osHyp 1) (1 / 2) 1)
  rw [measureReal_def, huniv, ENNReal.toReal_zero] at hmass
  have hpos := wave_bump_norm_pos hε ht₁ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  linarith

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.wave_bump_momentumMeasure
#print axioms Aperanton.OffDiagOSDatum.wave_bump_norm_pos
#print axioms Aperanton.OffDiagOSDatum.wave_bump_cone_null
#print axioms Aperanton.OffDiagOSDatum.wave_not_o4Inv2
