/-
  Aperanton/OffDiagTimeSpaceRotControl4D.lean -- THE LIVE SIDE OF SECTION 47: FOR THE SIGN WITH A
  PHASE IN THE SPACE THE RELATION OF R5 FAILS.  MOVING THE FIRST OF TWO BUMPS ON THE TIME AXIS BY
  THE PLANAR ROTATION (3/5, 4/5) READS THE TIME OF THE FIRST, MOVING THE SECOND READS THE TIME OF
  THE SECOND.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 47
  (staked alone, `08a54b715f`, before any line of this file was elaborated), row R8.

  The family is `waveS 1` (the four properties: `wave_osHyp 1`; not invariant under `O(4)`:
  section 45's `wave_not_o4Inv2`).  `waveRot` is the planar rotation with `(c, s) = (3/5, 4/5)`.
  `N = Complex.normSq (cInt (-1) (radialBump (1/2) _ 0))`, positive.

  What is proved.
   `o4Fn_radialBump`, `bumpGen_o4Adm`, `bumpGen_o4`: a bump moved by `A` is the bump at the moved
       centre, when both centres are above the radius in the time.
   `wave_kern_bump_bump`: the wave's kernel of two bumps at the centres `x`, `y` is
       `N cos(x₁ − y₁)`.
   `wave_kern_o4_left`, `wave_kern_o4_right`: for bumps on the time axis at the times `t`, `t′`,
       moving the first reads `N cos(4t/5)` and moving the second reads `N cos(4t′/5)`.
   R8  `wave_o4_sides`: at `t = 5π/8`, `t′ = 5π/4` both bumps are admissible at `waveRot`, the
       first side is `0` and the second is `−N`, and `N > 0`.
       `wave_kern_o4_ne`: the two sides of R5 differ.  `wave_not_o4LocalSym`: the wave does not
       have the record of R9.

  So the hypothesis of R5 (the invariance under `O(4)` at every order) is not idle.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeSpaceRot4D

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
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Matrix)

noncomputable section

/-! ## A bump moved by a rotation is the bump at the moved centre -/

/-- The rotated bump is the bump at the rotated centre. -/
lemma o4Fn_radialBump (A : Matrix.orthogonalGroup (Fin 4) ℝ) {ε : ℝ} (hε : 0 < ε)
    (c : Spacetime4) : o4Fn A (radialBump ε hε c) = radialBump ε hε (o4Equiv4 A c) := by
  ext v
  show radialRaw ε c (o4Equiv4 A⁻¹ v) = radialRaw ε (o4Equiv4 A c) v
  rw [radialRaw_o4 A ε c (o4Equiv4 A⁻¹ v), o4_apply_inv]

/-- A bump is admissible at `A` when its moved centre is above the radius in the time. -/
theorem bumpGen_o4Adm (A : Matrix.orthogonalGroup (Fin 4) ℝ) {ε : ℝ} (hε : 0 < ε)
    (c : Spacetime4) (hc : ε < c 0) (hc' : ε < (o4Equiv4 A c) 0) : (bumpGen ε c).O4Adm A := by
  rw [bumpGen_of hε c hc]
  have e : (fun _ : Fin 1 ↦ o4Fn A (radialBump ε hε c)) =
      fun _ ↦ radialBump ε hε (o4Equiv4 A c) := funext fun _ ↦ o4Fn_radialBump A hε c
  show ∃ (tLow tHigh : Fin 1 → ℝ) (R : ℝ),
    SlabBounds (fun _ : Fin 1 ↦ o4Fn A (radialBump ε hε c)) tLow tHigh R
  rw [e]
  exact (bumpAdm ε hε (o4Equiv4 A c) hc').hex

/-- **THE BUMP MOVED BY `A` IS THE BUMP AT THE MOVED CENTRE.** -/
theorem bumpGen_o4 (A : Matrix.orthogonalGroup (Fin 4) ℝ) {ε : ℝ} (hε : 0 < ε)
    (c : Spacetime4) (hc : ε < c 0) (hc' : ε < (o4Equiv4 A c) 0) :
    (bumpGen ε c).o4 A = bumpGen ε (o4Equiv4 A c) := by
  have hadm := bumpGen_o4Adm A hε c hc hc'
  rw [bumpGen_of hε c hc] at hadm ⊢
  rw [bumpGen_of hε (o4Equiv4 A c) hc', PChain.o4_of hadm]
  exact PChain.eq_of_f (funext fun _ ↦ o4Fn_radialBump A hε c)

/-! ## The wave's kernel of two bumps -/

/-- The bump at `c` is the translate by `c` of the bump at the origin. -/
lemma radialBump_eq_transFn {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    radialBump ε hε c = transFn c (radialBump ε hε 0) := by
  ext v
  show radialRaw ε c v = radialRaw ε 0 (v - c)
  unfold radialRaw
  rw [sub_zero]

/-- The integral against the wave's phase of a translate by any vector. -/
lemma cInt_transFn_gen (c : ℝ) (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) :
    cInt c (transFn a f) = ph (c * a 1) * cInt c f := by
  unfold cInt
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ f w * ph (c * (w 1 + a 1))) a
  have e1 : ∫ v : Spacetime4, transFn a f v * ph (c * v 1) =
      ∫ w : Spacetime4, f w * ph (c * (w 1 + a 1)) := by
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show f (v - a) * ph (c * v 1) = f (v - a) * ph (c * ((v - a) 1 + a 1))
    have e0 : (v - a) 1 + a 1 = v 1 := by
      show v 1 - a 1 + a 1 = v 1
      ring
    rw [e0]
  rw [e1]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)).trans
    (integral_const_mul _ _)
  show f w * ph (c * (w 1 + a 1)) = ph (c * a 1) * (f w * ph (c * w 1))
  rw [mul_add, ph_add]
  ring

lemma cInt_radialBump_center {ε : ℝ} (hε : 0 < ε) (κ : ℝ) (c : Spacetime4) :
    cInt κ (radialBump ε hε c) = ph (κ * c 1) * cInt κ (radialBump ε hε 0) := by
  rw [radialBump_eq_transFn hε c, cInt_transFn_gen]

/-- The square of the modulus of the bump's integral does not depend on its centre. -/
lemma normSq_cInt_radialBump {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    Complex.normSq (cInt (-1) (radialBump ε hε c)) =
      Complex.normSq (cInt (-1) (radialBump ε hε 0)) := by
  rw [cInt_radialBump_center hε (-1) c, Complex.normSq_mul, Complex.normSq_eq_norm_sq (ph _),
    norm_ph, one_pow, one_mul]

/-- `N` is the square of the norm of the vector of the wave's bump on the time axis. -/
lemma wave_bump_norm_sq_eq {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    ‖bumpC (wave_osHyp 1) ε t₁‖ ^ 2 = Complex.normSq (cInt (-1) (radialBump ε hε 0)) := by
  rw [norm_sq_wave_bump hε ht₁, normSq_cInt_radialBump hε (ctr t₁ 0)]

/-- **THE WAVE'S KERNEL OF TWO BUMPS AT THE CENTRES `x`, `y` IS `N cos(x₁ − y₁)`.** -/
theorem wave_kern_bump_bump {ε : ℝ} (hε : 0 < ε) (x y : Spacetime4) (hx : ε < x 0)
    (hy : ε < y 0) :
    kern (waveS 1) (bumpGen ε x) (bumpGen ε y) =
      Complex.normSq (cInt (-1) (radialBump ε hε 0)) * Real.cos (x 1 - y 1) := by
  rw [bumpGen_of hε x hx, bumpGen_of hε y hy]
  have h2 : Even ((bumpAdm ε hε x hx).r + (bumpAdm ε hε y hy).r) := ⟨1, rfl⟩
  have h2' : Even ((bumpAdm ε hε y hy).r + (bumpAdm ε hε x hx).r) := ⟨1, rfl⟩
  have hp1 : pairVal (waveS 1) (bumpAdm ε hε x hx) (bumpAdm ε hε y hy) =
      ((Complex.normSq (cInt (-1) (radialBump ε hε 0)) : ℝ) : ℂ) * ph (x 1 - y 1) := by
    rw [wave_pairVal, ite_eq_left h2, waveA_bumpAdm, waveA_bumpAdm,
      cInt_radialBump_center hε (-1) x, cInt_radialBump_center hε (-1) y, map_mul, ← ph_neg,
      Complex.normSq_eq_conj_mul_self]
    have e : x 1 - y 1 = -(-1 * x 1) + -1 * y 1 := by ring
    rw [e, ph_add]
    ring
  have hp2 : pairVal (waveS 1) (bumpAdm ε hε y hy) (bumpAdm ε hε x hx) =
      ((Complex.normSq (cInt (-1) (radialBump ε hε 0)) : ℝ) : ℂ) * ph (y 1 - x 1) := by
    rw [wave_pairVal, ite_eq_left h2', waveA_bumpAdm, waveA_bumpAdm,
      cInt_radialBump_center hε (-1) y, cInt_radialBump_center hε (-1) x, map_mul, ← ph_neg,
      Complex.normSq_eq_conj_mul_self]
    have e : y 1 - x 1 = -(-1 * y 1) + -1 * x 1 := by ring
    rw [e, ph_add]
    ring
  unfold kern
  rw [hp1, hp2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ph_re, ph_re]
  have e : y 1 - x 1 = -(x 1 - y 1) := by ring
  rw [e, Real.cos_neg]
  ring

/-! ## R8. The two sides of the symmetric relation, for the wave -/

/-- The planar rotation with `(c, s) = (3/5, 4/5)`. -/
def waveRot : Matrix.orthogonalGroup (Fin 4) ℝ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)

lemma waveRot_timeRev : TimeRev waveRot := rot01_timeRev _ _ _

lemma waveRot_time (t : ℝ) : (o4Equiv4 waveRot (ctr t 0)) 0 = 3 / 5 * t := by
  unfold waveRot
  rw [rot01_apply_zero]
  show 3 / 5 * t - 4 / 5 * (0 : ℝ) = 3 / 5 * t
  ring

lemma waveRot_space (t : ℝ) : (o4Equiv4 waveRot (ctr t 0)) 1 = 4 / 5 * t := by
  unfold waveRot
  rw [rot01_apply_one]
  show 4 / 5 * t + 3 / 5 * (0 : ℝ) = 4 / 5 * t
  ring

/-- Moving the first bump: the kernel reads the time of the first. -/
theorem wave_kern_o4_left {t t' : ℝ} (ht : 5 / 6 < t) (ht' : 1 / 2 < t') :
    kern (waveS 1) ((bumpGen (1 / 2) (ctr t 0)).o4 waveRot) (bumpGen (1 / 2) (ctr t' 0)) =
      Complex.normSq (cInt (-1) (radialBump (1 / 2) one_half_pos 0)) *
        Real.cos (4 / 5 * t) := by
  have hc : (1 / 2 : ℝ) < (ctr t 0) 0 := by
    show (1 / 2 : ℝ) < t
    linarith
  have hc' : (1 / 2 : ℝ) < (o4Equiv4 waveRot (ctr t 0)) 0 := by
    rw [waveRot_time]
    linarith
  have hd : (1 / 2 : ℝ) < (ctr t' 0) 0 := ht'
  rw [bumpGen_o4 waveRot one_half_pos (ctr t 0) hc hc',
    wave_kern_bump_bump one_half_pos _ _ hc' hd, waveRot_space]
  have e : 4 / 5 * t - (ctr t' (0 : Fin 3 → ℝ)) 1 = 4 / 5 * t := by
    show 4 / 5 * t - (0 : ℝ) = 4 / 5 * t
    ring
  rw [e]

/-- Moving the second bump: the kernel reads the time of the second. -/
theorem wave_kern_o4_right {t t' : ℝ} (ht : 1 / 2 < t) (ht' : 5 / 6 < t') :
    kern (waveS 1) (bumpGen (1 / 2) (ctr t 0)) ((bumpGen (1 / 2) (ctr t' 0)).o4 waveRot) =
      Complex.normSq (cInt (-1) (radialBump (1 / 2) one_half_pos 0)) *
        Real.cos (4 / 5 * t') := by
  have hc : (1 / 2 : ℝ) < (ctr t 0) 0 := ht
  have hd : (1 / 2 : ℝ) < (ctr t' 0) 0 := by
    show (1 / 2 : ℝ) < t'
    linarith
  have hd' : (1 / 2 : ℝ) < (o4Equiv4 waveRot (ctr t' 0)) 0 := by
    rw [waveRot_time]
    linarith
  rw [bumpGen_o4 waveRot one_half_pos (ctr t' 0) hd hd',
    wave_kern_bump_bump one_half_pos _ _ hc hd', waveRot_space]
  have e : (ctr t (0 : Fin 3 → ℝ)) 1 - 4 / 5 * t' = -(4 / 5 * t') := by
    show (0 : ℝ) - 4 / 5 * t' = -(4 / 5 * t')
    ring
  rw [e, Real.cos_neg]

/-- **R8: THE TWO SIDES.**  At the times `5π/8` and `5π/4` both bumps are admissible at
`waveRot`; moving the first gives `0`, moving the second gives `−N`; and `N > 0`. -/
theorem wave_o4_sides :
    (bumpGen (1 / 2) (ctr (5 * Real.pi / 8) 0)).O4Adm waveRot ∧
    (bumpGen (1 / 2) (ctr (5 * Real.pi / 4) 0)).O4Adm waveRot ∧
    kern (waveS 1) ((bumpGen (1 / 2) (ctr (5 * Real.pi / 8) 0)).o4 waveRot)
        (bumpGen (1 / 2) (ctr (5 * Real.pi / 4) 0)) = 0 ∧
    kern (waveS 1) (bumpGen (1 / 2) (ctr (5 * Real.pi / 8) 0))
        ((bumpGen (1 / 2) (ctr (5 * Real.pi / 4) 0)).o4 waveRot) =
      -Complex.normSq (cInt (-1) (radialBump (1 / 2) one_half_pos 0)) ∧
    0 < Complex.normSq (cInt (-1) (radialBump (1 / 2) one_half_pos 0)) := by
  have hπ := Real.pi_gt_three
  have h1 : (5 / 6 : ℝ) < 5 * Real.pi / 8 := by linarith
  have h2 : (5 / 6 : ℝ) < 5 * Real.pi / 4 := by linarith
  have h1' : (1 / 2 : ℝ) < 5 * Real.pi / 8 := by linarith
  have h2' : (1 / 2 : ℝ) < 5 * Real.pi / 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine bumpGen_o4Adm waveRot one_half_pos _ h1' ?_
    rw [waveRot_time]
    linarith
  · refine bumpGen_o4Adm waveRot one_half_pos _ h2' ?_
    rw [waveRot_time]
    linarith
  · rw [wave_kern_o4_left h1 h2']
    have e : 4 / 5 * (5 * Real.pi / 8) = Real.pi / 2 := by ring
    rw [e, Real.cos_pi_div_two, mul_zero]
  · rw [wave_kern_o4_right h1' h2]
    have e : 4 / 5 * (5 * Real.pi / 4) = Real.pi := by ring
    rw [e, Real.cos_pi, mul_neg, mul_one]
  · exact Complex.normSq_pos.mpr
      (cInt_radialBump_ne_zero one_half_pos (by norm_num) (0 : Spacetime4) rfl)

/-- **R8: THE TWO SIDES OF R5 DIFFER FOR THE WAVE.** -/
theorem wave_kern_o4_ne :
    kern (waveS 1) ((bumpGen (1 / 2) (ctr (5 * Real.pi / 8) 0)).o4 waveRot)
        (bumpGen (1 / 2) (ctr (5 * Real.pi / 4) 0)) ≠
      kern (waveS 1) (bumpGen (1 / 2) (ctr (5 * Real.pi / 8) 0))
        ((bumpGen (1 / 2) (ctr (5 * Real.pi / 4) 0)).o4 waveRot) := by
  obtain ⟨-, -, h0, hN, hpos⟩ := wave_o4_sides
  rw [h0, hN]
  intro h
  linarith

/-- **R8: THE WAVE DOES NOT HAVE THE RECORD OF R9.** -/
theorem wave_not_o4LocalSym : ¬ O4LocalSym (waveS 1) := by
  intro h
  obtain ⟨ha, hb, -, -, -⟩ := wave_o4_sides
  exact wave_kern_o4_ne (h.symm waveRot_timeRev ha hb)

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.bumpGen_o4
#print axioms Aperanton.OffDiagOSDatum.wave_kern_bump_bump
#print axioms Aperanton.OffDiagOSDatum.wave_kern_o4_left
#print axioms Aperanton.OffDiagOSDatum.wave_kern_o4_right
#print axioms Aperanton.OffDiagOSDatum.wave_o4_sides
#print axioms Aperanton.OffDiagOSDatum.wave_kern_o4_ne
#print axioms Aperanton.OffDiagOSDatum.wave_not_o4LocalSym
