/-
  Aperanton/OffDiagMomentumControl4D.lean -- THE TWO SIDES OF SECTION 44: THE MEASURE THE THEOREM
  RETURNS IS IDENTIFIED EXACTLY ON TWO FAMILIES, AND THE SLAB CANNOT BE THE CONE WITHOUT THE BOOSTS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 44
  (staked alone, `cdf149f3e3`, before any line of this file), rows K1 to K3.

  What is proved.
   K1  `tele_momentumMeasure`: for the flipping sign and every complex `v` orthogonal to the
       vacuum, the measure of `v` is `‖v‖²·δ` at `(Δ, 0, 0, 0)`; `tele_momentum_witness`: at
       `Δ > 0` there is such a `v ≠ 0`, and the point is on the positive mass shell.
   K2  `wave_momentumMeasure`: for the sign with a phase in the space at `κ = 1` and the vector
       `vW` of its witness generator, the measure is `(‖vW‖²/2)·(δ_{(0,1,0,0)} + δ_{(0,-1,0,0)})`;
       `norm_sq_vW_pos`.
   K3  `wave_spec_cone_fails`: for that family there is a test function whose Minkowski transform
       vanishes on the closed forward cone and whose pairing with `⟪vW, U(x) vW⟫` is not `0`;
       `wave_spec_all_fails`: so the statement of the target's `hFourier_spec_all` fails for it at
       every `Δ`; `wave_spec_all_slab`: the statement with the slab holds for the same family.

  The wave has no gap (its energy is `0`): K3 parts the slab from the cone for the ALL form
  only.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagMomentumMeasure4D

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

noncomputable section

/-! ## Point masses -/

/-- `⟪v, v⟫` is the cast of `‖v‖²`. -/
lemma inner_self_ofReal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : K) :
    inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  · rw [Complex.ofReal_im]
    exact inner_self_im (𝕜 := ℂ) v

/-- The integral against a multiple of a point mass. -/
lemma integral_smul_dirac (c : ℝ) (hc : 0 ≤ c) (a : Spacetime4) (G : Spacetime4 → ℂ) :
    ∫ q, G q ∂(ENNReal.ofReal c • Measure.dirac a) = (c : ℂ) * G a := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, Complex.real_smul]

/-- The integral against a multiple of two point masses. -/
lemma integral_smul_two_dirac (c : ℝ) (hc : 0 ≤ c) (a b : Spacetime4) (G : Spacetime4 → ℂ) :
    ∫ q, G q ∂(ENNReal.ofReal c • (Measure.dirac a + Measure.dirac b)) =
      (c : ℂ) * (G a + G b) := by
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc, Complex.real_smul]

/-! ## K1. The flipping sign: a point of the mass shell -/

section Tele

variable (Δ : ℝ) (hΔ : 0 ≤ Δ)

/-- The matrix element of a translation in a vector of the flipping sign orthogonal to the
vacuum. -/
lemma tele_inner_stOp (v : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hv : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) v = 0) (x : Spacetime4) :
    inner ℂ v (stOp (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ))) x v) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δ * x 0 : ℝ) : ℂ)) := by
  show inner ℂ v (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ))
    (-(x 0)) (spacePart x) v) = _
  rw [tele_osST_apply Δ hΔ v hv, inner_smul_right, inner_self_ofReal,
    mul_comm (Complex.exp _) _]
  congr 2
  push_cast
  ring

/-- **K1: THE MEASURE OF A VECTOR OF THE FLIPPING SIGN ORTHOGONAL TO THE VACUUM IS `‖v‖²` TIMES
THE POINT MASS AT `(Δ, 0, 0, 0)`.** -/
theorem tele_momentumMeasure (v : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hv : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) v = 0) :
    momentumMeasure (offDiag_spaceTimeLaws (tele_osHyp Δ hΔ)) v =
      ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (timeVec Δ) := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (timeVec Δ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine momentumMeasure_unique _ v fun x ↦ ?_
  rw [tele_inner_stOp Δ hΔ v hv x, integral_smul_dirac _ (by positivity) _ _,
    minkowskiInner4_timeVec]

end Tele

/-- At `Δ > 0` the point `(Δ, 0, 0, 0)` is on the positive mass shell. -/
lemma timeVec_mem_shell {Δ : ℝ} (hΔ : 0 < Δ) : timeVec Δ ∈ PositiveMassShell4D Δ := by
  have e0 : timeVec Δ 0 = Δ := by
    unfold timeVec
    simp
  refine ⟨by rw [e0]; exact hΔ, ?_⟩
  unfold minkowskiSq4 timeVec
  simp

/-- **K1, WITH A VECTOR**: at `Δ > 0` the flipping sign has a vector orthogonal to the vacuum, not
`0`, whose measure is a point mass of positive mass at a point of the positive mass shell. -/
theorem tele_momentum_witness (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ v : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ.le)),
      inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) v = 0 ∧ 0 < ‖v‖ ^ 2 ∧
      momentumMeasure (offDiag_spaceTimeLaws (tele_osHyp Δ hΔ.le)) v =
        ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac (timeVec Δ) ∧
      timeVec Δ ∈ PositiveMassShell4D Δ := by
  obtain ⟨ψ, hperp, hne⟩ := tele_excited Δ hΔ.le
  have hperpC : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) (Cx.ofReal ψ) = 0 := by
    unfold osVacuumC
    rw [Cx.inner_ofReal, hperp, Complex.ofReal_zero]
  refine ⟨Cx.ofReal ψ, hperpC, ?_, tele_momentumMeasure Δ hΔ.le _ hperpC, timeVec_mem_shell hΔ⟩
  rw [Cx.norm_ofReal]
  exact pow_pos (norm_pos_iff.mpr hne) 2

/-! ## K2. The sign with a phase in the space: two points outside the closed cone -/

section Wave

/-- The vector of the witness generator of the sign with a phase in the space at `κ = 1`, in the
complexified space. -/
def vW : OSHilbertC (osDataOfOffDiag (wave_osHyp 1)) :=
  Cx.ofReal (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW)

/-- The momentum `(0, σ, 0, 0)`. -/
def waveMom (σ : ℝ) : Spacetime4 := fun μ ↦ if μ = 1 then σ else 0

lemma waveMom_zero (σ : ℝ) : waveMom σ 0 = 0 := by simp [waveMom]

lemma waveMom_one (σ : ℝ) : waveMom σ 1 = σ := by simp [waveMom]

lemma minkowski_waveMom (σ : ℝ) (x : Spacetime4) :
    minkowskiInner4 (waveMom σ) x = -(σ * x 1) := by
  unfold minkowskiInner4 waveMom
  simp

/-- The kernel of the witness generator with its translate by `s`: `|a|² cos s₁`. -/
lemma wave_kern_witness_strans_gen (s : Fin 3 → ℝ) :
    kern (waveS 1) witnessP (witnessP.strans s) =
      Complex.normSq (cInt (-1) witnessF) * Real.cos (s 0) := by
  have h2 : Even (witnessP.r + (witnessP.strans s).r) := ⟨1, rfl⟩
  have h2' : Even ((witnessP.strans s).r + witnessP.r) := ⟨1, rfl⟩
  have hp1 : pairVal (waveS 1) witnessP (witnessP.strans s) =
      ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ) * ph (-(s 0)) := by
    rw [wave_pairVal, ite_eq_left h2, waveA_witnessP, waveA_strans_witnessP, one_mul,
      Complex.normSq_eq_conj_mul_self]
    ring
  have hp2 : pairVal (waveS 1) (witnessP.strans s) witnessP =
      ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ) * ph (s 0) := by
    rw [wave_pairVal, ite_eq_left h2', waveA_witnessP, waveA_strans_witnessP, one_mul, map_mul,
      ← ph_neg, neg_neg, Complex.normSq_eq_conj_mul_self]
    ring
  unfold kern
  rw [hp1, hp2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ph_re, ph_re, Real.cos_neg]
  ring

lemma wave_inner_spaceOp (s : Fin 3 → ℝ) :
    inner ℝ (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW)
        (spaceOp (wave_osHyp 1) s (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW)) =
      Complex.normSq (cInt (-1) witnessF) * Real.cos (s 0) := by
  rw [spaceOp_embed, osEmbed_inner]
  have hx : stransLin s xW = Finsupp.single (witnessP.strans s) 1 := by
    unfold xW
    rw [stransLin_apply, Finsupp.mapDomain_single]
  show form (waveS 1) xW (stransLin s xW) = _
  rw [hx]
  unfold xW
  rw [form_single, wave_kern_witness_strans_gen]
  ring

lemma norm_sq_vW : ‖vW‖ ^ 2 = Complex.normSq (cInt (-1) witnessF) := by
  unfold vW
  rw [Cx.norm_ofReal, osEmbed_norm_sq]
  show form (waveS 1) xW xW = _
  unfold xW
  rw [form_single, wave_kern_witness]
  ring

lemma norm_sq_vW_pos : 0 < ‖vW‖ ^ 2 := by
  rw [norm_sq_vW]
  exact Complex.normSq_pos.mpr cInt_witnessF_ne_zero

/-- The matrix element of a translation in the vector of the witness: `‖vW‖² cos x₁`. -/
lemma wave_inner_stOp (x : Spacetime4) :
    inner ℂ vW (stOp (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1))) x vW) =
      ((‖vW‖ ^ 2 * Real.cos (x 1) : ℝ) : ℂ) := by
  show inner ℂ vW (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1))
    (-(x 0)) (spacePart x) vW) = _
  rw [osST_apply, wave_realTime_eq_one]
  show inner ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW))
    (Cx.map (spaceOp (wave_osHyp 1) (spacePart x))
      (Cx.ofReal (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW))) = _
  rw [Cx.map_ofReal, Cx.inner_ofReal, wave_inner_spaceOp, norm_sq_vW]
  rfl

/-- **K2: THE MEASURE OF THE VECTOR OF THE WITNESS OF THE WAVE IS HALF ITS MASS AT EACH OF
`(0, 1, 0, 0)` AND `(0, -1, 0, 0)`.** -/
theorem wave_momentumMeasure :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) vW =
      ENNReal.ofReal (‖vW‖ ^ 2 / 2) •
        (Measure.dirac (waveMom 1) + Measure.dirac (waveMom (-1))) := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal (‖vW‖ ^ 2 / 2) •
      (Measure.dirac (waveMom 1) + Measure.dirac (waveMom (-1)))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine momentumMeasure_unique _ vW fun x ↦ ?_
  rw [wave_inner_stOp, integral_smul_two_dirac _ (by positivity) _ _, minkowski_waveMom,
    minkowski_waveMom]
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

/-! ## K3. The slab is not the cone -/

/-- A coordinate of the difference of two frequencies is at most their distance. -/
lemma abs_xiVec_sub_le_dist (p c : Spacetime4) (μ : Fin 4) :
    |xiVec p μ - xiVec c μ| ≤ dist (xi p) (xi c) := by
  have h := PiLp.norm_apply_le (xi p - xi c) μ
  rw [dist_eq_norm]
  have e : ‖(xi p - xi c).ofLp μ‖ = |xiVec p μ - xiVec c μ| := by
    rw [Real.norm_eq_abs]
    rfl
  rw [← e]
  exact h

/-- The frequencies of the closed forward cone stay at the distance `1/(4π)` from the frequency
of `(0, 1, 0, 0)`. -/
lemma dist_xi_ge_of_cone {p : Spacetime4} (h0 : 0 ≤ p 0)
    (hc : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2) :
    1 / (4 * Real.pi) ≤ dist (xi p) (xi (waveMom 1)) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hp1 : p 1 ≤ p 0 := by
    have hsq : p 1 ^ 2 ≤ p 0 ^ 2 := by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
    exact (abs_le_of_sq_le_sq' hsq h0).2
  by_cases hhalf : 1 / 2 ≤ p 0
  · have key : 1 / (4 * Real.pi) ≤ p 0 / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 1 / (4 * Real.pi) ≤ p 0 / (2 * Real.pi) := key
      _ = -(xiVec p 0 - xiVec (waveMom 1) 0) := by
          rw [xiVec_zero, xiVec_zero, waveMom_zero]
          ring
      _ ≤ |xiVec p 0 - xiVec (waveMom 1) 0| := neg_le_abs _
      _ ≤ dist (xi p) (xi (waveMom 1)) := abs_xiVec_sub_le_dist p (waveMom 1) 0
  · have hlt : p 0 < 1 / 2 := not_le.mp hhalf
    have key : 1 / (4 * Real.pi) ≤ (1 - p 1) / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 1 / (4 * Real.pi) ≤ (1 - p 1) / (2 * Real.pi) := key
      _ = -(xiVec p 1 - xiVec (waveMom 1) 1) := by
          rw [xiVec_one, xiVec_one, waveMom_one]
          ring
      _ ≤ |xiVec p 1 - xiVec (waveMom 1) 1| := neg_le_abs _
      _ ≤ dist (xi p) (xi (waveMom 1)) := abs_xiVec_sub_le_dist p (waveMom 1) 1

/-- The frequency of `(0, -1, 0, 0)` is at the distance at least `1/(4π)` from that of
`(0, 1, 0, 0)`. -/
lemma dist_xi_waveMom_neg :
    1 / (4 * Real.pi) ≤ dist (xi (waveMom (-1))) (xi (waveMom 1)) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have key : 1 / (4 * Real.pi) ≤ 2 / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 / (4 * Real.pi) ≤ 2 / (2 * Real.pi) := key
    _ = -(xiVec (waveMom (-1)) 1 - xiVec (waveMom 1) 1) := by
        rw [xiVec_one, xiVec_one, waveMom_one, waveMom_one]
        ring
    _ ≤ |xiVec (waveMom (-1)) 1 - xiVec (waveMom 1) 1| := neg_le_abs _
    _ ≤ dist (xi (waveMom (-1))) (xi (waveMom 1)) :=
        abs_xiVec_sub_le_dist (waveMom (-1)) (waveMom 1) 1

/-- **K3: FOR THE SIGN WITH A PHASE IN THE SPACE, THE CONE IN PLACE OF THE SLAB FAILS.**  There is
a test function whose Minkowski transform vanishes at every momentum of the closed forward cone
and whose pairing with the matrix element of the vector of the witness is not `0`. -/
theorem wave_spec_cone_fails :
    ∃ f : SchwartzMap Spacetime4 ℂ,
      (∀ p : Spacetime4, 0 ≤ p 0 → p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 →
        minkowskiFourier f p = 0) ∧
      ∫ x : Spacetime4, f x * inner ℂ vW
        (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1)) (-(x 0)) (spacePart x)
          vW) ≠ 0 := by
  have hr : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  obtain ⟨f, hf⟩ := exists_minkowskiFourier_eq (eucBump (xi (waveMom 1)) (1 / (4 * Real.pi)) hr)
  refine ⟨f, fun p h0 hc ↦ ?_, ?_⟩
  · rw [hf p]
    exact eucBump_far _ _ hr _ (dist_xi_ge_of_cone h0 hc)
  · have hval : ∫ x : Spacetime4, f x * inner ℂ vW
        (stOp (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1))) x vW) =
        ((‖vW‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [integral_mul_inner_stOp (offDiag_spaceTimeLaws (wave_osHyp 1)) vW f,
        wave_momentumMeasure, integral_smul_two_dirac _ (by positivity) _ _, hf, hf,
        eucBump_center, eucBump_far _ _ hr _ dist_xi_waveMom_neg, add_zero, mul_one]
    have hne : ((‖vW‖ ^ 2 / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos norm_sq_vW_pos two_pos).ne'
    intro h
    exact hne (hval.symm.trans h)

/-- **K3, IN THE TARGET'S WORDS: THE STATEMENT OF `hFourier_spec_all` FAILS FOR THE SIGN WITH A
PHASE IN THE SPACE, AT EVERY `Δ`.** -/
theorem wave_spec_all_fails (Δ : ℝ) :
    ∃ (φ ψ : OSHilbertC (osDataOfOffDiag (wave_osHyp 1))) (f : SchwartzMap Spacetime4 ℂ),
      (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) ∧
      ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1)) (-(x 0)) (spacePart x)
          ψ) ≠ 0 := by
  obtain ⟨f, hf, hne⟩ := wave_spec_cone_fails
  refine ⟨vW, vW, f, fun p hp ↦ ?_, hne⟩
  rcases hp with hp | hp
  · have hp0 : p = 0 := hp
    rw [hp0]
    refine hf 0 (le_refl _) ?_
    show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2
    norm_num
  · obtain ⟨hp0, hm⟩ := hp
    refine hf p hp0.le ?_
    unfold minkowskiSq4 at hm
    nlinarith [sq_nonneg Δ]

/-- **K3, THE OTHER SIDE: THE STATEMENT WITH THE SLAB HOLDS FOR THE SAME FAMILY.** -/
theorem wave_spec_all_slab (φ ψ : OSHilbertC (osDataOfOffDiag (wave_osHyp 1)))
    (f : SchwartzMap Spacetime4 ℂ) (hf : ∀ q : Spacetime4, 0 ≤ q 0 → minkowskiFourier f q = 0) :
    ∫ x : Spacetime4, f x * inner ℂ φ
      (osST (osDataOfOffDiag (wave_osHyp 1)) (spaceOp (wave_osHyp 1)) (-(x 0)) (spacePart x)
        ψ) = 0 :=
  spec_all_slab (offDiag_spaceTimeLaws (wave_osHyp 1))
    (fun v ↦ energyMeasure_zero_eq_zero _ (offDiag_hcont (wave_osHyp 1)) v) φ ψ f hf

end Wave

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.tele_momentumMeasure
#print axioms Aperanton.OffDiagOSDatum.tele_momentum_witness
#print axioms Aperanton.OffDiagOSDatum.wave_momentumMeasure
#print axioms Aperanton.OffDiagOSDatum.norm_sq_vW_pos
#print axioms Aperanton.OffDiagOSDatum.wave_spec_cone_fails
#print axioms Aperanton.OffDiagOSDatum.wave_spec_all_fails
#print axioms Aperanton.OffDiagOSDatum.wave_spec_all_slab
