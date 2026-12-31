/-
  Aperanton/SymmetricCurvesControl.lean -- TWO ROWS IN `ℂ` FOR THE CURVES OF SECTION 49: THE
  CURVE `θ ↦ e^{λθ}` GIVES THE GROUP `e^{itλ}`; THE CURVE `θ ↦ e^{iθ}` IS THE LIVE SIDE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 49
  (staked alone, `84fde69100`, before any line of this file), rows M9 and M10.  No datum.

  What is proved.
   M9   `expCurve_sumCurves`: the curve `θ ↦ e^{λθ}` (`λ` real, radius `1`) has the hypothesis
        `SumCurves`.  `molJet_expCurve`: its mollified jets are `n ↦ a λⁿ`.  `expCurve_group`:
        the group of its family is the multiplication by `e^{itλ}`.
   M10  `rotCurve_continuous`, `rotCurve_gram_ne`: the curve `θ ↦ e^{iθ}` is continuous and
        `⟪v 1, v 0⟫ ≠ ⟪v 0, v 1⟫`, two pairs of angles with the same sum.
        `rotCurve_jet_not_sym`: there is a kernel of radius below `1` whose jet is not symmetric
        to itself.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.SymmetricCurves

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Aperanton.SymmetricJet

noncomputable section

/-! ## A mollified curve with an exponential law -/

/-- A curve on `[−1, 1]` that is multiplied by `E s` under the shift by `s`: its mollified curve
is multiplied by `E s`. -/
lemma mol_of_mul_law {f : ℝ → ℂ} {E : ℝ → ℂ}
    (hlaw : ∀ θ s : ℝ, |θ| ≤ 1 → |θ + s| ≤ 1 → f (θ + s) = E s * f θ) {r : ℝ} {k : ℝ → ℝ}
    (hk : IsKer r k) {s : ℝ} (hs : r + |s| ≤ 1) :
    mol (cutIcc 1 f) k s = E s * mol (cutIcc 1 f) k 0 := by
  have h1 : mol (cutIcc 1 f) k s = ∫ θ, k θ • cutIcc 1 f (θ + s) := by
    have h0 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun θ : ℝ ↦ k θ • cutIcc 1 f (θ + s)) s
    rw [← h0]
    unfold mol
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    show k (θ - s) • cutIcc 1 f θ = k (θ - s) • cutIcc 1 f (θ - s + s)
    rw [sub_add_cancel]
  have h2 : mol (cutIcc 1 f) k 0 = ∫ θ, k θ • cutIcc 1 f θ := by
    unfold mol
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    show k (θ - 0) • cutIcc 1 f θ = k θ • cutIcc 1 f θ
    rw [sub_zero]
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  show k θ • cutIcc 1 f (θ + s) = E s * (k θ • cutIcc 1 f θ)
  by_cases hkθ : k θ = 0
  · rw [hkθ, zero_smul, zero_smul, mul_zero]
  · have hθ : |θ| ≤ r := hk.supp θ hkθ
    have hs0 := abs_nonneg s
    have a1 : |θ| ≤ 1 := by linarith
    have a2 : |θ + s| ≤ 1 := by
      have := abs_add_le θ s
      linarith
    rw [cutIcc_of_abs_le a1, cutIcc_of_abs_le a2, hlaw θ s a1 a2, Complex.real_smul,
      Complex.real_smul]
    ring

/-- With a derivative of `E` at `0`: the mollified vector of `D k` is `c` times that of `k`. -/
lemma mol_kD_of_mul_law {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1) 1)) {E : ℝ → ℂ} {c : ℂ}
    (hlaw : ∀ θ s : ℝ, |θ| ≤ 1 → |θ + s| ≤ 1 → f (θ + s) = E s * f θ)
    (hE : HasDerivAt E c 0) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < 1) :
    mol (cutIcc 1 f) (kD k) 0 = c * mol (cutIcc 1 f) k 0 := by
  have hw : Integrable (cutIcc 1 f) := integrable_cutIcc hf
  have h1 : HasDerivAt (mol (cutIcc 1 f) k) (mol (cutIcc 1 f) (kD k) 0) 0 := hasDerivAt_mol hw hk 0
  have h2 : HasDerivAt (fun s : ℝ ↦ E s * mol (cutIcc 1 f) k 0) (c * mol (cutIcc 1 f) k 0) 0 :=
    hE.mul_const _
  have hη : 0 < 1 - r := by linarith
  have hev : (fun s : ℝ ↦ E s * mol (cutIcc 1 f) k 0) =ᶠ[𝓝 0] mol (cutIcc 1 f) k := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact (mol_of_mul_law hlaw hk (by linarith)).symm
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- The jet of a kernel is then `n ↦ a cⁿ`. -/
lemma molJet_of_mul_law {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1) 1)) {E : ℝ → ℂ} {c : ℂ}
    (hlaw : ∀ θ s : ℝ, |θ| ≤ 1 → |θ + s| ≤ 1 → f (θ + s) = E s * f θ)
    (hE : HasDerivAt E c 0) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < 1) :
    ∀ n : ℕ, molJet (cutIcc 1 f) k n = mol (cutIcc 1 f) k 0 * c ^ n
  | 0 => by
      show mol (cutIcc 1 f) (kD^[0] k) 0 = mol (cutIcc 1 f) k 0 * c ^ 0
      rw [pow_zero, mul_one, Function.iterate_zero_apply]
  | n + 1 => by
      have ih := molJet_of_mul_law hf hlaw hE hk hr n
      show mol (cutIcc 1 f) (kD^[n + 1] k) 0 = mol (cutIcc 1 f) k 0 * c ^ (n + 1)
      rw [Function.iterate_succ_apply', mol_kD_of_mul_law hf hlaw hE (hk.iterate n) hr]
      have ih' : mol (cutIcc 1 f) (kD^[n] k) 0 = mol (cutIcc 1 f) k 0 * c ^ n := ih
      rw [ih', pow_succ]
      ring

/-! ## M9. A known answer: the curve `θ ↦ e^{λθ}` -/

/-- The curve `θ ↦ e^{λθ}`. -/
def expCurve (lam : ℝ) : Unit → ℝ → ℂ := fun _ θ ↦ Complex.exp ((lam * θ : ℝ) : ℂ)

lemma expCurve_continuous (lam : ℝ) (x : Unit) : Continuous (expCurve lam x) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

/-- **M9: IT HAS THE HYPOTHESIS.** -/
theorem expCurve_sumCurves (lam : ℝ) : SumCurves (expCurve lam) (fun _ ↦ (1 : ℝ)) where
  pos := fun _ ↦ one_pos
  cont := fun x ↦ (expCurve_continuous lam x).continuousOn
  sum := by
    intro _ _ θ θ' φ φ' _ _ _ _ h
    show inner ℂ (Complex.exp ((lam * θ : ℝ) : ℂ)) (Complex.exp ((lam * φ : ℝ) : ℂ)) =
      inner ℂ (Complex.exp ((lam * θ' : ℝ) : ℂ)) (Complex.exp ((lam * φ' : ℝ) : ℂ))
    rw [RCLike.inner_apply, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h1 : lam * φ + lam * θ = lam * φ' + lam * θ' := by
      linear_combination lam * h
    exact_mod_cast h1
  dense := by
    have h1 : (1 : ℂ) ∈ Set.range fun x : Unit ↦ expCurve lam x 0 := by
      refine ⟨(), ?_⟩
      show Complex.exp ((lam * 0 : ℝ) : ℂ) = 1
      rw [mul_zero, Complex.ofReal_zero, Complex.exp_zero]
    have htop : Submodule.span ℂ (Set.range fun x : Unit ↦ expCurve lam x 0) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = z • (1 : ℂ) := by rw [smul_eq_mul, mul_one]
      rw [hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span h1)
    rw [htop, Submodule.top_coe]
    exact dense_univ

/-- The law of the exponential curve under a shift. -/
lemma expCurve_law (lam : ℝ) (θ s : ℝ) :
    expCurve lam () (θ + s) = Complex.exp ((lam * s : ℝ) : ℂ) * expCurve lam () θ := by
  show Complex.exp ((lam * (θ + s) : ℝ) : ℂ) =
    Complex.exp ((lam * s : ℝ) : ℂ) * Complex.exp ((lam * θ : ℝ) : ℂ)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma hasDerivAt_exp_real_mul (lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((lam * s : ℝ) : ℂ)) (lam : ℂ) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((lam * s : ℝ) : ℂ)) (lam : ℂ) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul lam).ofReal_comp
    simpa using h0
  have h2 := HasDerivAt.scomp (h := fun s : ℝ ↦ ((lam * s : ℝ) : ℂ)) (0 : ℝ)
    (Complex.hasDerivAt_exp _) h1
  have e : (lam : ℂ) • Complex.exp (((lam * 0 : ℝ) : ℂ)) = (lam : ℂ) := by
    rw [mul_zero, Complex.ofReal_zero, Complex.exp_zero, smul_eq_mul, mul_one]
  exact h2.congr_deriv e

/-- **M9: THE MOLLIFIED JETS ARE `n ↦ a λⁿ`.** -/
theorem molJet_expCurve (lam : ℝ) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < 1) (n : ℕ) :
    molJet (wc (expCurve lam) (fun _ ↦ (1 : ℝ)) ()) k n =
      mol (wc (expCurve lam) (fun _ ↦ (1 : ℝ)) ()) k 0 * (lam : ℂ) ^ n :=
  molJet_of_mul_law (expCurve_continuous lam ()).continuousOn
    (fun θ s _ _ ↦ expCurve_law lam θ s) (hasDerivAt_exp_real_mul lam) hk hr n

/-- **M9: THE GROUP IS THE MULTIPLICATION BY `e^{itλ}`.** -/
theorem expCurve_group (lam t : ℝ) (a : ℂ) :
    jetGroup (molFamily_jetFamily (expCurve_sumCurves lam)) t a =
      Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * a := by
  have hT : ∀ y ∈ molFamily (expCurve lam) (fun _ ↦ (1 : ℝ)),
      (fun n ↦ (ContinuousLinearMap.id ℂ ℂ) (y n)) ∈ expJets lam := by
    rintro _ ⟨x, r, k, hr, hk, rfl⟩
    refine ⟨mol (wc (expCurve lam) (fun _ ↦ (1 : ℝ)) x) k 0, funext fun n ↦ ?_⟩
    exact molJet_expCurve lam hk hr n
  have h := jetGroup_intertwine (molFamily_jetFamily (expCurve_sumCurves lam))
    (expJets_family lam) (ContinuousLinearMap.id ℂ ℂ) hT t
  have h2 : jetGroup (molFamily_jetFamily (expCurve_sumCurves lam)) t a =
      jetGroup (expJets_family lam) t a := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L a) h
  rw [h2, expJets_group]

/-! ## M10. The live side: the curve `θ ↦ e^{iθ}` -/

/-- The curve `θ ↦ e^{iθ}`. -/
def rotCurve : Unit → ℝ → ℂ := fun _ θ ↦ Complex.exp ((θ : ℂ) * Complex.I)

/-- **M10: IT IS CONTINUOUS.** -/
theorem rotCurve_continuous (x : Unit) : Continuous (rotCurve x) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

/-- **M10: ITS GRAM DOES NOT DEPEND ON THE SUM OF THE ANGLES ALONE.**  The pairs of angles
`(1, 0)` and `(0, 1)` have the same sum and different inner products. -/
theorem rotCurve_gram_ne :
    inner ℂ (rotCurve () 1) (rotCurve () 0) ≠ inner ℂ (rotCurve () 0) (rotCurve () 1) := by
  intro h
  have e1 : inner ℂ (rotCurve () 1) (rotCurve () 0) =
      (starRingEnd ℂ) (Complex.exp (((1 : ℝ) : ℂ) * Complex.I)) := by
    show inner ℂ (Complex.exp (((1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = _
    rw [RCLike.inner_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have e2 : inner ℂ (rotCurve () 0) (rotCurve () 1) =
      Complex.exp (((1 : ℝ) : ℂ) * Complex.I) := by
    show inner ℂ (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((1 : ℝ) : ℂ) * Complex.I)) = _
    rw [RCLike.inner_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, map_one, mul_one]
  rw [e1, e2] at h
  have h3 := congrArg Complex.im h
  rw [Complex.conj_im, Complex.exp_ofReal_mul_I_im] at h3
  have hs : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  linarith

/-- The law of the curve under a shift. -/
lemma rotCurve_law (θ s : ℝ) :
    rotCurve () (θ + s) = Complex.exp ((s : ℂ) * Complex.I) * rotCurve () θ := by
  show Complex.exp (((θ + s : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma hasDerivAt_exp_mul_I :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
    simpa using h0
  have h2 := HasDerivAt.scomp (h := fun s : ℝ ↦ (s : ℂ) * Complex.I) (0 : ℝ)
    (Complex.hasDerivAt_exp _) h1
  have e : Complex.I • Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one]
  exact h2.congr_deriv e

/-- **M10: THERE IS A KERNEL WHOSE JET IS NOT SYMMETRIC TO ITSELF.** -/
theorem rotCurve_jet_not_sym :
    ∃ (r : ℝ) (k : ℝ → ℝ), r < 1 ∧ IsKer r k ∧
      ¬ JetSym (molJet (cutIcc 1 (rotCurve ())) k) (molJet (cutIcc 1 (rotCurve ())) k) := by
  have hcont : ContinuousOn (rotCurve ()) (Set.Icc (-1) 1) := (rotCurve_continuous ()).continuousOn
  have hw : Integrable (cutIcc 1 (rotCurve ())) := integrable_cutIcc hcont
  have hc : ContinuousAt (cutIcc 1 (rotCurve ())) 0 := continuousAt_cutIcc_zero one_pos hcont
  have hw0 : cutIcc 1 (rotCurve ()) 0 = 1 := by
    rw [cutIcc_of_abs_le (by rw [abs_zero]; exact zero_le_one)]
    show Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  obtain ⟨r, k, hr0, hr, hk, hle⟩ := exists_ker_approx hw hc one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨r, k, hr, hk, fun hsym ↦ ?_⟩
  -- the jet at `0` and at `1`
  have hj := molJet_of_mul_law hcont (fun θ s _ _ ↦ rotCurve_law θ s) hasDerivAt_exp_mul_I hk hr
  have h1 := hsym 0 0
  rw [hj (0 + 1), hj 0, pow_zero, mul_one, zero_add, pow_one, RCLike.inner_apply,
    RCLike.inner_apply, map_mul, Complex.conj_I] at h1
  rw [hw0] at hle
  generalize mol (cutIcc 1 (rotCurve ())) k 0 = c at h1 hle
  -- the first vector is not `0`
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hle
    linarith
  -- `c * (conj c * -I) = c * I * conj c`
  have h2 : 2 * (Complex.I * (c * (starRingEnd ℂ) c)) = 0 := by
    linear_combination (-1 : ℂ) * h1
  rw [Complex.mul_conj] at h2
  have h3 : ((Complex.normSq c : ℝ) : ℂ) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h two_ne_zero
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' Complex.I_ne_zero
      · exact h'
  exact hc0 (Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp h3))

end

end Aperanton.SymmetricJet

#print axioms Aperanton.SymmetricJet.expCurve_sumCurves
#print axioms Aperanton.SymmetricJet.molJet_expCurve
#print axioms Aperanton.SymmetricJet.expCurve_group
#print axioms Aperanton.SymmetricJet.rotCurve_continuous
#print axioms Aperanton.SymmetricJet.rotCurve_gram_ne
#print axioms Aperanton.SymmetricJet.rotCurve_jet_not_sym
