/-
  Aperanton/OSRealTimeEigenvectors.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    fourth module: the two-point function of a vector, the eigenvectors, the tree's two-point
    series, and the sighted control.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-III-THE-EIGENVECTORS-AND-THE-CONTROL.md`.

  What is built on `Aperanton/OSRealTimeReconstruction.lean`,
  `Aperanton/OSRealTimeDistributions.lean` and `Aperanton/OSRealTimeSymmetries.lean`:
    1. `evo_apply_eigen`: a vector on which the real powers of a positive contraction act by
       `e^{-E t}` is carried by the evolution to `e^{-E z}` times itself, for every `0 ≤ Re z`;
       on the imaginary axis this is the phase `e^{-i E t}`;
    2. `osEvolve_eigen`, `osRealTime_eigen`: the same for an eigenvector of the OS semigroup;
    3. `inner_osEvolve_sum_eigen`, `hasSum_inner_osEvolve_eigen`: on a finite or a countable sum
       of pairwise orthogonal eigenvectors the two-point tube function is `∑ ‖v_n‖² e^{-z E_n}`;
    4. `wightmanTwoPoint_eq_inner_osEvolve`, `wightmanTwoPoint_eq_inner_osRealTime`: the tree's
       series `wightmanTwoPoint` with the weights `‖v_n‖²` IS then the tube function of the vector
       `∑ v_n`, and on the imaginary axis its real-time two-point function;
    5. `osTwoPoint D φ z = ⟪φ, e^{-zH} φ⟫`, the two-point function of a vector, with no spectral
       decomposition asked: `osTwoPoint_ofReal` (the Euclidean two-point function at `t > 0`),
       `osTwoPoint_imag` (the real-time one), and, with NO hypothesis,
       `differentiableOn_osTwoPoint`, `continuousOn_osTwoPoint`, `osTwoPoint_posDef`;
       GIVEN the contraction of the complement of the vacuum at the rate `Δ`,
       `norm_osTwoPoint_le_of_gap`; together, `osTwoPoint_wightman_clauses` and
       `osTwoPoint_wightman_clauses_of_hasMassGap`: the four two-point clauses that
       `ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare` states for the series hold for the
       two-point function of `Ω + ψ`, `ψ` orthogonal to the vacuum;
    6. `wightmanTwoPoint_channels_eq_inner_osEvolve`: item 4 for the channels and the energies of
       a `WightmanQFT4D`, UNDER THE HYPOTHESIS, which the structure does not ask, that the
       channels are pairwise orthogonal eigenvectors of the semigroup with those energies;
    7. THE CONTROL: on `LatticeGaugeModel4D.twoStateMassiveOSData` the excited vector `[(0, 1)]`
       evolves by `e^{-z}`, in real time by the phase `e^{-i t}`
       (`twoState_osEvolve`, `twoState_osRealTime`, `twoState_osRealTime_pi`); the hypotheses of
       item 4 hold there (`twoStateChannel_hasSum`, `twoStateChannel_semigroup`,
       `twoStateChannel_orth`) and the series is `1 + e^{-z}` (`twoState_wightmanTwoPoint_value`);
       the four clauses hold there with `Δ = 1` (`twoState_osTwoPoint_clauses`) and the decay
       clause is an equality (`twoState_gap_bound_attained`).

  Scope (Law 51). Classical, `W = 0`; the claim is the build and the control. Nothing here
  concerns the space directions.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.OSRealTimeDistributions
import Aperanton.OSRealTimeSymmetries

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.OSRealTime

noncomputable section

section AbstractEigen

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {A : K →L[ℂ] K}

/-- An eigenvector of the real powers is an eigenvector of the complex powers. -/
theorem hpow_apply_eigen (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {v : K} {E : ℝ}
    (hv : ∀ t : ℝ, 0 < t → hpow A (t : ℂ) v = ((Real.exp (-E * t) : ℝ) : ℂ) • v) {z : ℂ}
    (hz : 0 < z.re) : hpow A z v = Complex.exp (-(E : ℂ) * z) • v := by
  have hF : DifferentiableOn ℂ (fun z ↦ hpow A z v) {z : ℂ | 0 < z.re} :=
    (differentiableOn_hpow hA hA1).clm_apply (differentiableOn_const v)
  have hG : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-(E : ℂ) * z) • v)
      {z : ℂ | 0 < z.re} := by
    have h1 : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(E : ℂ) * z) :=
      Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
    exact (h1.smul_const v).differentiableOn
  refine eq_of_eq_ofReal_of_differentiableOn hF hG (fun t ht ↦ ?_) hz
  show hpow A (t : ℂ) v = Complex.exp (-(E : ℂ) * (t : ℂ)) • v
  rw [hv t ht, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- **Eigenvectors.** A vector on which the real powers act by `e^{-E t}` is carried by the
evolution to `e^{-E z}` times itself on the whole closed right half plane; on the imaginary axis
this is a phase. -/
theorem evo_apply_eigen (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) {v : K} {E : ℝ}
    (hv : ∀ t : ℝ, 0 < t → hpow A (t : ℂ) v = ((Real.exp (-E * t) : ℝ) : ℂ) • v) {z : ℂ}
    (hz : 0 ≤ z.re) : evo A z v = Complex.exp (-(E : ℂ) * z) • v := by
  rcases hz.eq_or_lt with h | h
  · rw [evo_of_re_eq_zero h.symm]
    have hzeq : z = ⟨0, z.im⟩ := eq_mk_zero_of_re_eq_zero h.symm
    have hc : Continuous fun ε : ℝ ↦ Complex.exp (-(E : ℂ) * (⟨ε, z.im⟩ : ℂ)) • v :=
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_mk_left z.im))).smul
        continuous_const
    have hlim : Tendsto (fun ε : ℝ ↦ Complex.exp (-(E : ℂ) * (⟨ε, z.im⟩ : ℂ)) • v)
        (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-(E : ℂ) * (⟨0, z.im⟩ : ℂ)) • v)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    rw [← hzeq] at hlim
    refine tendsto_nhds_unique (tendsto_bdryOp hA hA1 z.im v) (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hpow_apply_eigen hA hA1 hv (z := ⟨ε, z.im⟩) (Set.mem_Ioi.mp hε)).symm
  · rw [evo_of_pos h]
    exact hpow_apply_eigen hA hA1 hv h

end AbstractEigen

section OSEigen

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **An eigenvector of the OS semigroup evolves by `e^{-E z}`.** -/
theorem osEvolve_eigen (D : OSData E) {ψ : OSHilbert D} {En : ℝ}
    (hψ : ∀ t : ℝ, 0 < t → osSemigroup D t ψ = Real.exp (-En * t) • ψ) {z : ℂ}
    (hz : 0 ≤ z.re) :
    osEvolve D z (Cx.ofReal ψ) = Complex.exp (-(En : ℂ) * z) • Cx.ofReal ψ := by
  refine evo_apply_eigen (osGen_nonneg D) (osGen_norm_le D) (fun t ht ↦ ?_) hz
  rw [hpow_osGen_ofReal D ht, Cx.map_ofReal, hψ t ht, Cx.ofReal_smul]

/-- **In real time an eigenvector of energy `En` turns by the phase `e^{-i En t}`.** -/
theorem osRealTime_eigen (D : OSData E) {ψ : OSHilbert D} {En : ℝ}
    (hψ : ∀ t : ℝ, 0 < t → osSemigroup D t ψ = Real.exp (-En * t) • ψ) (t : ℝ) :
    osRealTime D t (Cx.ofReal ψ) =
      Complex.exp (-(En : ℂ) * ((t : ℂ) * Complex.I)) • Cx.ofReal ψ := by
  have h := osEvolve_eigen D hψ (z := ⟨0, t⟩) le_rfl
  rw [osEvolve_imag] at h
  rw [h]
  congr 3
  apply Complex.ext <;> simp

/-- The embedding of a real Hilbert space in its complexification carries finite sums to finite
sums. -/
theorem Cx.ofReal_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
    (s : Finset ι) (v : ι → H) :
    Cx.ofReal (∑ n ∈ s, v n) = ∑ n ∈ s, Cx.ofReal (v n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Cx.ofReal_add, ih]

/-- **Finite spectral sums.** On a finite sum of pairwise orthogonal eigenvectors of the OS
semigroup the two-point tube function is `∑ ‖v_n‖² e^{-z E_n}`. -/
theorem inner_osEvolve_sum_eigen (D : OSData E) {ι : Type*} (s : Finset ι)
    (v : ι → OSHilbert D) (En : ι → ℝ)
    (hv : ∀ n ∈ s, ∀ t : ℝ, 0 < t → osSemigroup D t (v n) = Real.exp (-En n * t) • v n)
    (horth : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ⟪v m, v n⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ⟪Cx.ofReal (∑ n ∈ s, v n), osEvolve D z (Cx.ofReal (∑ n ∈ s, v n))⟫_ℂ =
      ∑ n ∈ s, ((‖v n‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(En n : ℂ) * z) := by
  rw [Cx.ofReal_sum s v, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [osEvolve_eigen D (hv m hm) hz, inner_smul_right, Cx.inner_ofReal,
      real_inner_self_eq_norm_sq]
    ring
  · intro n hn hnm
    rw [osEvolve_eigen D (hv n hn) hz, inner_smul_right, Cx.inner_ofReal,
      horth m hm n hn (Ne.symm hnm), Complex.ofReal_zero, mul_zero]
  · intro hm'
    exact absurd hm hm'

end OSEigen

section InfiniteSums

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The embedding of a real Hilbert space in its complexification, as an additive map. -/
def Cx.ofRealAddHom (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : H →+ Cx H where
  toFun := Cx.ofReal
  map_zero' := rfl
  map_add' := Cx.ofReal_add

/-- The embedding of a real Hilbert space in its complexification is an isometry. -/
theorem Cx.isometry_ofReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Isometry (Cx.ofReal : H → Cx H) :=
  AddMonoidHomClass.isometry_of_norm (Cx.ofRealAddHom H) Cx.norm_ofReal

/-- The embedding carries convergent sums to convergent sums. -/
theorem Cx.hasSum_ofReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
    {v : ι → H} {φ : H} (h : HasSum v φ) :
    HasSum (fun n ↦ Cx.ofReal (v n)) (Cx.ofReal φ) :=
  h.map (Cx.ofRealAddHom H) Cx.isometry_ofReal.continuous

/-- **Countable spectral sums.** If `φ = ∑ v_n` with the `v_n` pairwise orthogonal eigenvectors
of the OS semigroup of energies `E_n`, then the two-point tube function of `φ` is the convergent
series `∑ ‖v_n‖² e^{-z E_n}` on the closed right half plane. -/
theorem hasSum_inner_osEvolve_eigen (D : OSData E) {v : ℕ → OSHilbert D} {En : ℕ → ℝ}
    {φ : OSHilbert D} (hφ : HasSum v φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup D t (v n) = Real.exp (-En n * t) • v n)
    (horth : ∀ m n, m ≠ n → ⟪v m, v n⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    HasSum (fun n ↦ ((‖v n‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(En n : ℂ) * z))
      ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ := by
  have h0 : HasSum (fun n ↦ Cx.ofReal (v n)) (Cx.ofReal φ) := Cx.hasSum_ofReal hφ
  have h1 : HasSum (fun n ↦ osEvolve D z (Cx.ofReal (v n))) (osEvolve D z (Cx.ofReal φ)) :=
    (osEvolve D z).hasSum h0
  have h2 : HasSum (fun n ↦ ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal (v n))⟫_ℂ)
      ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ := by
    have h := (innerSL ℂ (Cx.ofReal φ)).hasSum h1
    simpa only [innerSL_apply_apply] using h
  have h3 : ∀ n, ⟪φ, v n⟫_ℝ = ‖v n‖ ^ 2 := by
    intro n
    have ha : HasSum (fun m ↦ ⟪v n, v m⟫_ℝ) ⟪v n, φ⟫_ℝ := by
      have h := (innerSL ℝ (v n)).hasSum hφ
      simpa only [innerSL_apply_apply] using h
    have hb : HasSum (fun m ↦ ⟪v n, v m⟫_ℝ) ⟪v n, v n⟫_ℝ :=
      hasSum_single n fun m hm ↦ horth n m (Ne.symm hm)
    rw [real_inner_comm, ha.unique hb, real_inner_self_eq_norm_sq]
  have h4 : (fun n ↦ ((‖v n‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(En n : ℂ) * z)) =
      fun n ↦ ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal (v n))⟫_ℂ := by
    funext n
    rw [osEvolve_eigen D (hv n) hz, inner_smul_right, Cx.inner_ofReal, h3 n]
    ring
  rw [h4]
  exact h2

/-- **The tree's two-point series is the tube function of a vector.** Under the hypotheses of
`hasSum_inner_osEvolve_eigen` the series `wightmanTwoPoint` of `OSWightmanHilbert` with the
weights `‖v_n‖²` and the energies `E_n` is `⟪φ, e^{-zH} φ⟫` on the closed right half plane. -/
theorem wightmanTwoPoint_eq_inner_osEvolve (D : OSData E) {v : ℕ → OSHilbert D} {En : ℕ → ℝ}
    {φ : OSHilbert D} (hφ : HasSum v φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup D t (v n) = Real.exp (-En n * t) • v n)
    (horth : ∀ m n, m ≠ n → ⟪v m, v n⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    wightmanTwoPoint (fun n ↦ ‖v n‖ ^ 2) En z =
      ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ := by
  rw [← (hasSum_inner_osEvolve_eigen D hφ hv horth hz).tsum_eq]
  show ∑' n : ℕ, ((‖v n‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-z * (En n : ℂ)) =
    ∑' n : ℕ, ((‖v n‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(En n : ℂ) * z)
  refine tsum_congr fun n ↦ ?_
  congr 2
  ring

/-- **On the imaginary axis the tree's two-point series is the real-time two-point function** of
the vector `φ = ∑ v_n`, under the same hypotheses. -/
theorem wightmanTwoPoint_eq_inner_osRealTime (D : OSData E) {v : ℕ → OSHilbert D} {En : ℕ → ℝ}
    {φ : OSHilbert D} (hφ : HasSum v φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup D t (v n) = Real.exp (-En n * t) • v n)
    (horth : ∀ m n, m ≠ n → ⟪v m, v n⟫_ℝ = 0) (t : ℝ) :
    wightmanTwoPoint (fun n ↦ ‖v n‖ ^ 2) En (Complex.I * (t : ℂ)) =
      ⟪Cx.ofReal φ, osRealTime D t (Cx.ofReal φ)⟫_ℂ := by
  have h := wightmanTwoPoint_eq_inner_osEvolve D hφ hv horth (z := ⟨0, t⟩) le_rfl
  rw [osEvolve_imag] at h
  rw [← h]
  congr 1
  apply Complex.ext <;> simp

end InfiniteSums

section TwoPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The two-point function of a vector** `φ` of the OS Hilbert space on the closed right half
plane, `⟪φ, e^{-zH} φ⟫`. No spectral decomposition of `φ` is asked. -/
def osTwoPoint (D : OSData E) (φ : OSHilbert D) (z : ℂ) : ℂ :=
  ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ

/-- At a Euclidean time `t > 0` it is the Euclidean two-point function `⟪φ, T(t) φ⟫`. -/
theorem osTwoPoint_ofReal (D : OSData E) (φ : OSHilbert D) {t : ℝ} (ht : 0 < t) :
    osTwoPoint D φ (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ) := by
  show ⟪Cx.ofReal φ, osEvolve D (t : ℂ) (Cx.ofReal φ)⟫_ℂ = _
  rw [osEvolve_ofReal D ht, Cx.map_ofReal, Cx.inner_ofReal]

/-- On the imaginary axis it is the real-time two-point function `⟪φ, U(t) φ⟫`. -/
theorem osTwoPoint_imag (D : OSData E) (φ : OSHilbert D) (t : ℝ) :
    osTwoPoint D φ (Complex.I * (t : ℂ)) =
      ⟪Cx.ofReal φ, osRealTime D t (Cx.ofReal φ)⟫_ℂ := by
  have hz : Complex.I * (t : ℂ) = ⟨0, t⟩ := by apply Complex.ext <;> simp
  rw [hz, ← osEvolve_imag]
  rfl

/-- **Holomorphy** of the two-point function on the open right half plane. -/
theorem differentiableOn_osTwoPoint (D : OSData E) (φ : OSHilbert D) :
    DifferentiableOn ℂ (osTwoPoint D φ) {z : ℂ | 0 < z.re} := by
  have h1 : DifferentiableOn ℂ (fun z ↦ osEvolve D z (Cx.ofReal φ)) {z : ℂ | 0 < z.re} :=
    (differentiableOn_osEvolve D).clm_apply (differentiableOn_const _)
  have h2 : DifferentiableOn ℂ
      (fun z ↦ innerSL ℂ (Cx.ofReal φ) (osEvolve D z (Cx.ofReal φ))) {z : ℂ | 0 < z.re} :=
    (innerSL ℂ (Cx.ofReal φ)).differentiable.comp_differentiableOn h1
  show DifferentiableOn ℂ (fun z ↦ ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ)
    {z : ℂ | 0 < z.re}
  simpa only [innerSL_apply_apply] using h2

/-- **Boundary continuity** of the two-point function on the closed right half plane. -/
theorem continuousOn_osTwoPoint (D : OSData E) (φ : OSHilbert D) :
    ContinuousOn (osTwoPoint D φ) {z : ℂ | 0 ≤ z.re} := by
  have h1 := continuousOn_osEvolve_apply D (Cx.ofReal φ)
  have h2 : ContinuousOn (fun z ↦ innerSL ℂ (Cx.ofReal φ) (osEvolve D z (Cx.ofReal φ)))
      {z : ℂ | 0 ≤ z.re} :=
    (innerSL ℂ (Cx.ofReal φ)).continuous.comp_continuousOn h1
  show ContinuousOn (fun z ↦ ⟪Cx.ofReal φ, osEvolve D z (Cx.ofReal φ)⟫_ℂ) {z : ℂ | 0 ≤ z.re}
  simpa only [innerSL_apply_apply] using h2

/-- **Positivity on the Minkowski axis**, in the form of the tree's Wightman predicate. -/
theorem osTwoPoint_posDef (D : OSData E) (φ : OSHilbert D) (m : ℕ) (s : Fin m → ℝ)
    (ξ : Fin m → ℂ) :
    0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
      osTwoPoint D φ (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re := by
  have hpt : ∀ p q, osTwoPoint D φ (Complex.I * ((s p : ℂ) - (s q : ℂ))) =
      ⟪Cx.ofReal φ, osRealTime D (-(s q) - -(s p)) (Cx.ofReal φ)⟫_ℂ := by
    intro p q
    have hz : Complex.I * ((s p : ℂ) - (s q : ℂ)) = ⟨0, -(s q) - -(s p)⟩ := by
      apply Complex.ext <;> simp <;> ring
    rw [hz, ← osEvolve_imag]
    rfl
  have h : 0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
      ⟪Cx.ofReal φ, osRealTime D (-(s q) - -(s p)) (Cx.ofReal φ)⟫_ℂ).re :=
    osRealTime_posDef D (Cx.ofReal φ) m (fun p ↦ -(s p)) ξ
  simp only [hpt]
  exact h

/-- **Decay under a gap.** If the OS semigroup contracts the orthogonal complement of the vacuum
at the rate `Δ`, the two-point function of a vector orthogonal to the vacuum is bounded by
`‖ψ‖² e^{-Δ Re z}` on the closed right half plane. -/
theorem norm_osTwoPoint_le_of_gap (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    {ψ : OSHilbert D} (hψ : ⟪osVacuum D, ψ⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖osTwoPoint D ψ z‖ ≤ ‖ψ‖ ^ 2 * Real.exp (-Δ * z.re) := by
  have hx : ⟪osVacuumC D, Cx.ofReal ψ⟫_ℂ = 0 := by
    show ⟪Cx.ofReal (osVacuum D), Cx.ofReal ψ⟫_ℂ = 0
    rw [Cx.inner_ofReal, hψ, Complex.ofReal_zero]
  have hev : ‖osEvolve D z (Cx.ofReal ψ)‖ ≤ Real.exp (-Δ * z.re) * ‖ψ‖ := by
    rcases hz.eq_or_lt with h | h
    · rw [← h, mul_zero, Real.exp_zero, one_mul]
      calc ‖osEvolve D z (Cx.ofReal ψ)‖ ≤ ‖osEvolve D z‖ * ‖Cx.ofReal ψ‖ :=
            (osEvolve D z).le_opNorm _
        _ ≤ 1 * ‖Cx.ofReal ψ‖ :=
            mul_le_mul_of_nonneg_right (norm_osEvolve_le D hz) (norm_nonneg _)
        _ = ‖ψ‖ := by rw [one_mul, Cx.norm_ofReal]
    · have h' := norm_osEvolve_apply_le_of_gap D hgap hx h
      rwa [Cx.norm_ofReal] at h'
  calc ‖osTwoPoint D ψ z‖ = ‖⟪Cx.ofReal ψ, osEvolve D z (Cx.ofReal ψ)⟫_ℂ‖ := rfl
    _ ≤ ‖Cx.ofReal ψ‖ * ‖osEvolve D z (Cx.ofReal ψ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (Real.exp (-Δ * z.re) * ‖ψ‖) := by
        rw [Cx.norm_ofReal]
        exact mul_le_mul_of_nonneg_left hev (norm_nonneg _)
    _ = ‖ψ‖ ^ 2 * Real.exp (-Δ * z.re) := by ring

/-- The vacuum splits off: for `ψ` orthogonal to the vacuum, the two-point function of `Ω + ψ`
is `1` plus the two-point function of `ψ`. -/
theorem osTwoPoint_vacuum_add (D : OSData E) {ψ : OSHilbert D} (hψ : ⟪osVacuum D, ψ⟫_ℝ = 0)
    {z : ℂ} (hz : 0 ≤ z.re) :
    osTwoPoint D (osVacuum D + ψ) z = 1 + osTwoPoint D ψ z := by
  have hΩz : osEvolve D z (osVacuumC D) = osVacuumC D := osEvolve_vacuum D hz
  have hΩc : osEvolve D (conj z) (osVacuumC D) = osVacuumC D :=
    osEvolve_vacuum D (by rw [Complex.conj_re]; exact hz)
  have hcross : ⟪osVacuumC D, osEvolve D z (Cx.ofReal ψ)⟫_ℂ = 0 := by
    have hadj : ⟪osVacuumC D, osEvolve D z (Cx.ofReal ψ)⟫_ℂ =
        ⟪ContinuousLinearMap.adjoint (osEvolve D z) (osVacuumC D), Cx.ofReal ψ⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (osEvolve D z) (Cx.ofReal ψ) (osVacuumC D)).symm
    rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, osEvolve_star D hz, hΩc]
    show ⟪Cx.ofReal (osVacuum D), Cx.ofReal ψ⟫_ℂ = 0
    rw [Cx.inner_ofReal, hψ, Complex.ofReal_zero]
  have h11 : ⟪osVacuumC D, osVacuumC D⟫_ℂ = 1 := by
    show ⟪Cx.ofReal (osVacuum D), Cx.ofReal (osVacuum D)⟫_ℂ = 1
    rw [Cx.inner_ofReal, real_inner_self_eq_norm_sq, osVacuum_norm]
    norm_num
  have h21 : ⟪Cx.ofReal ψ, osVacuumC D⟫_ℂ = 0 := by
    show ⟪Cx.ofReal ψ, Cx.ofReal (osVacuum D)⟫_ℂ = 0
    rw [Cx.inner_ofReal, real_inner_comm, hψ, Complex.ofReal_zero]
  have hsplit : Cx.ofReal (osVacuum D + ψ) = osVacuumC D + Cx.ofReal ψ := Cx.ofReal_add _ _
  show ⟪Cx.ofReal (osVacuum D + ψ), osEvolve D z (Cx.ofReal (osVacuum D + ψ))⟫_ℂ =
    1 + ⟪Cx.ofReal ψ, osEvolve D z (Cx.ofReal ψ)⟫_ℂ
  rw [hsplit, map_add, hΩz]
  simp only [inner_add_left, inner_add_right, h11, hcross, h21]
  ring

/-- **The four two-point clauses of the tree's Wightman predicate, for the derived function.**
`ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare` states holomorphy, boundary continuity,
positivity on the Minkowski axis and the decay `‖W(z) - c_0‖ ≤ (∑_{k ≥ 1} c_k) e^{-Δ Re z}` for
the series `wightmanTwoPoint`. The same four statements hold for the two-point function
`osTwoPoint D (Ω + ψ)` of the vector `Ω + ψ`, `ψ` orthogonal to the vacuum, with `c_0 = 1` and
`∑_{k ≥ 1} c_k = ‖ψ‖²`, as soon as the semigroup contracts the complement of the vacuum at the
rate `Δ`. No eigenvector is asked. -/
theorem osTwoPoint_wightman_clauses (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    {ψ : OSHilbert D} (hψ : ⟪osVacuum D, ψ⟫_ℝ = 0) :
    DifferentiableOn ℂ (osTwoPoint D (osVacuum D + ψ)) {z : ℂ | 0 < z.re} ∧
    ContinuousOn (osTwoPoint D (osVacuum D + ψ)) {z : ℂ | 0 ≤ z.re} ∧
    (∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
      0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
        osTwoPoint D (osVacuum D + ψ) (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re) ∧
    (∀ {z : ℂ}, 0 ≤ z.re →
      ‖osTwoPoint D (osVacuum D + ψ) z - 1‖ ≤ ‖ψ‖ ^ 2 * Real.exp (-Δ * z.re)) := by
  refine ⟨differentiableOn_osTwoPoint D _, continuousOn_osTwoPoint D _,
    osTwoPoint_posDef D _, fun {z} hz ↦ ?_⟩
  rw [osTwoPoint_vacuum_add D hψ hz, add_sub_cancel_left]
  exact norm_osTwoPoint_le_of_gap D hgap hψ hz

/-- The same for a `EuclideanDatum` with the mass gap `Δ` of `MassGapChain`. -/
theorem osTwoPoint_wightman_clauses_of_hasMassGap (𝔇 : EuclideanDatum) {Δ : ℝ}
    (h : 𝔇.HasMassGap Δ) {ψ : OSHilbert 𝔇.toOSData}
    (hψ : ⟪osVacuum 𝔇.toOSData, ψ⟫_ℝ = 0) :
    DifferentiableOn ℂ (osTwoPoint 𝔇.toOSData (osVacuum 𝔇.toOSData + ψ)) {z : ℂ | 0 < z.re} ∧
    ContinuousOn (osTwoPoint 𝔇.toOSData (osVacuum 𝔇.toOSData + ψ)) {z : ℂ | 0 ≤ z.re} ∧
    (∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
      0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
        osTwoPoint 𝔇.toOSData (osVacuum 𝔇.toOSData + ψ)
          (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re) ∧
    (∀ {z : ℂ}, 0 ≤ z.re →
      ‖osTwoPoint 𝔇.toOSData (osVacuum 𝔇.toOSData + ψ) z - 1‖ ≤
        ‖ψ‖ ^ 2 * Real.exp (-Δ * z.re)) :=
  osTwoPoint_wightman_clauses 𝔇.toOSData (fun {t} ht ψ hψ ↦ (h.2.1 ht ψ hψ).1) hψ

/-- Under the eigenvector hypotheses the tree's series is this two-point function. -/
theorem wightmanTwoPoint_eq_osTwoPoint (D : OSData E) {v : ℕ → OSHilbert D} {En : ℕ → ℝ}
    {φ : OSHilbert D} (hφ : HasSum v φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup D t (v n) = Real.exp (-En n * t) • v n)
    (horth : ∀ m n, m ≠ n → ⟪v m, v n⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    wightmanTwoPoint (fun n ↦ ‖v n‖ ^ 2) En z = osTwoPoint D φ z :=
  wightmanTwoPoint_eq_inner_osEvolve D hφ hv horth hz

end TwoPoint

section Channels

open Aperanton.ClayYangMillsDefs

variable {G : Type*}

/-- **The two-point series of a `WightmanQFT4D`, tied to the dynamics under a hypothesis the
structure does not ask.** If the channels `𝒬.osChannel n` are pairwise orthogonal eigenvectors of
the OS semigroup with the energies `𝒬.spectralEnergies n`, and `φ` is their sum, then the series
`wightmanTwoPoint (osSpectralWeight 𝒬) 𝒬.spectralEnergies` of the structure's Wightman clauses is
the two-point tube function `⟪φ, e^{-zH} φ⟫` of `φ`. -/
theorem wightmanTwoPoint_channels_eq_inner_osEvolve (𝒬 : WightmanQFT4D G)
    {φ : OSHilbert 𝒬.datum.toOSData} (hφ : HasSum 𝒬.osChannel φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup 𝒬.datum.toOSData t (𝒬.osChannel n) =
      Real.exp (-𝒬.spectralEnergies n * t) • 𝒬.osChannel n)
    (horth : ∀ m n, m ≠ n → ⟪𝒬.osChannel m, 𝒬.osChannel n⟫_ℝ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    wightmanTwoPoint (osSpectralWeight 𝒬) 𝒬.spectralEnergies z =
      ⟪Cx.ofReal φ, osEvolve 𝒬.datum.toOSData z (Cx.ofReal φ)⟫_ℂ :=
  wightmanTwoPoint_eq_inner_osEvolve 𝒬.datum.toOSData hφ hv horth hz

/-- The same on the imaginary axis: the series of the structure's positivity clause is the
real-time two-point function of `φ`, under the same hypothesis. -/
theorem wightmanTwoPoint_channels_eq_inner_osRealTime (𝒬 : WightmanQFT4D G)
    {φ : OSHilbert 𝒬.datum.toOSData} (hφ : HasSum 𝒬.osChannel φ)
    (hv : ∀ n, ∀ t : ℝ, 0 < t → osSemigroup 𝒬.datum.toOSData t (𝒬.osChannel n) =
      Real.exp (-𝒬.spectralEnergies n * t) • 𝒬.osChannel n)
    (horth : ∀ m n, m ≠ n → ⟪𝒬.osChannel m, 𝒬.osChannel n⟫_ℝ = 0) (t : ℝ) :
    wightmanTwoPoint (osSpectralWeight 𝒬) 𝒬.spectralEnergies (Complex.I * (t : ℂ)) =
      ⟪Cx.ofReal φ, osRealTime 𝒬.datum.toOSData t (Cx.ofReal φ)⟫_ℂ :=
  wightmanTwoPoint_eq_inner_osRealTime 𝒬.datum.toOSData hφ hv horth t

end Channels

section Control

open Aperanton.LatticeGaugeModel4D

/-- The excited vector `[(0, 1)]` of the two-state massive OS datum of the tree. -/
def twoStateExcited : OSHilbert twoStateMassiveOSData := osEmbed twoStateMassiveOSData (0, 1)

theorem twoStateExcited_norm : ‖twoStateExcited‖ = 1 := by
  have hsq : ‖twoStateExcited‖ ^ 2 = 1 := by
    rw [twoStateExcited, osEmbed_norm_sq]
    change (0 : ℝ) * 0 + 1 * 1 = 1
    norm_num
  have hnn : 0 ≤ ‖twoStateExcited‖ := norm_nonneg _
  nlinarith

/-- The excited vector is an eigenvector of the semigroup: `T(t) [(0, 1)] = e^{-t} [(0, 1)]`. -/
theorem twoStateExcited_semigroup (t : ℝ) (ht : 0 < t) :
    osSemigroup twoStateMassiveOSData t twoStateExcited =
      Real.exp (-(1 : ℝ) * t) • twoStateExcited := by
  rw [twoStateExcited, osSemigroup_embed twoStateMassiveOSData ht.le, ← map_smul]
  congr 1
  show ((0 : ℝ), Real.exp (-max t 0) * 1) = Real.exp (-(1 : ℝ) * t) • ((0 : ℝ), (1 : ℝ))
  rw [max_eq_left ht.le]
  ext <;> simp

/-- **THE CONTROL, in complex time**: the excited vector evolves by `e^{-z}`. -/
theorem twoState_osEvolve {z : ℂ} (hz : 0 ≤ z.re) :
    osEvolve twoStateMassiveOSData z (Cx.ofReal twoStateExcited) =
      Complex.exp (-z) • Cx.ofReal twoStateExcited := by
  have h := osEvolve_eigen twoStateMassiveOSData (En := 1) twoStateExcited_semigroup hz
  rw [h]
  congr 2
  push_cast
  ring

/-- **THE CONTROL, in real time**: the excited vector turns by the phase `e^{-i t}`. -/
theorem twoState_osRealTime (t : ℝ) :
    osRealTime twoStateMassiveOSData t (Cx.ofReal twoStateExcited) =
      Complex.exp (-((t : ℂ) * Complex.I)) • Cx.ofReal twoStateExcited := by
  have h := osRealTime_eigen twoStateMassiveOSData (En := 1) twoStateExcited_semigroup t
  rw [h]
  congr 2
  push_cast
  ring

/-- At the time `π` the excited vector has turned to its opposite: the real-time evolution is
not the identity. -/
theorem twoState_osRealTime_pi :
    osRealTime twoStateMassiveOSData Real.pi (Cx.ofReal twoStateExcited) =
      -Cx.ofReal twoStateExcited := by
  rw [twoState_osRealTime]
  have hexp : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, neg_one_smul]

/-- **THE CONTROL, the real-time two-point function**: `⟪ψ, U(t) ψ⟫ = e^{-i t}` on the excited
vector. -/
theorem twoState_realTime_twoPoint (t : ℝ) :
    ⟪Cx.ofReal twoStateExcited,
      osRealTime twoStateMassiveOSData t (Cx.ofReal twoStateExcited)⟫_ℂ =
      Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [twoState_osRealTime, inner_smul_right, Cx.inner_ofReal, real_inner_self_eq_norm_sq,
    twoStateExcited_norm]
  norm_num

/-- The vacuum and the excited vector are orthogonal. -/
theorem twoState_vacuum_excited_inner :
    ⟪osVacuum twoStateMassiveOSData, twoStateExcited⟫_ℝ = 0 := by
  rw [osVacuum, twoStateExcited, osEmbed_inner]
  change (1 : ℝ) * 0 + 0 * 1 = 0
  norm_num

/-- The two channels of the two-state datum: the vacuum, the excited vector, then zero. -/
def twoStateChannel : ℕ → OSHilbert twoStateMassiveOSData
  | 0 => osVacuum twoStateMassiveOSData
  | 1 => twoStateExcited
  | _ + 2 => 0

/-- The energies of the channels: `0, 1, 0, 0, …`. -/
def twoStateEnergy : ℕ → ℝ
  | 1 => 1
  | _ => 0

theorem twoStateChannel_hasSum :
    HasSum twoStateChannel (osVacuum twoStateMassiveOSData + twoStateExcited) := by
  have h : HasSum twoStateChannel (∑ b ∈ Finset.range 2, twoStateChannel b) :=
    hasSum_sum_of_ne_finset_zero (fun b hb ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by
        have hb' := Finset.mem_range.not.mp hb
        omega⟩
      rfl)
  have hs : ∑ b ∈ Finset.range 2, twoStateChannel b =
      osVacuum twoStateMassiveOSData + twoStateExcited := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rfl
  rwa [hs] at h

theorem twoStateChannel_semigroup (n : ℕ) (t : ℝ) (ht : 0 < t) :
    osSemigroup twoStateMassiveOSData t (twoStateChannel n) =
      Real.exp (-twoStateEnergy n * t) • twoStateChannel n := by
  match n with
  | 0 =>
    show osSemigroup twoStateMassiveOSData t (osVacuum twoStateMassiveOSData) =
      Real.exp (-(0 : ℝ) * t) • osVacuum twoStateMassiveOSData
    rw [osSemigroup_vacuum twoStateMassiveOSData ht.le, neg_zero, zero_mul, Real.exp_zero,
      one_smul]
  | 1 => exact twoStateExcited_semigroup t ht
  | k + 2 =>
    show osSemigroup twoStateMassiveOSData t 0 =
      Real.exp (-(0 : ℝ) * t) • (0 : OSHilbert twoStateMassiveOSData)
    rw [map_zero, smul_zero]

theorem twoStateChannel_orth (m n : ℕ) (hmn : m ≠ n) :
    ⟪twoStateChannel m, twoStateChannel n⟫_ℝ = 0 := by
  match m, n, hmn with
  | 0, 0, h => exact absurd rfl h
  | 1, 1, h => exact absurd rfl h
  | 0, 1, _ => exact twoState_vacuum_excited_inner
  | 1, 0, _ =>
    show ⟪twoStateExcited, osVacuum twoStateMassiveOSData⟫_ℝ = 0
    rw [real_inner_comm]
    exact twoState_vacuum_excited_inner
  | k + 2, _, _ => exact inner_zero_left _
  | 0, k + 2, _ => exact inner_zero_right _
  | 1, k + 2, _ => exact inner_zero_right _

/-- **THE CONTROL of the series form.** The hypotheses of `wightmanTwoPoint_eq_inner_osEvolve`
hold on the two-state datum: the tree's series with the weights and the energies of its two
channels is the two-point tube function of the vector `Ω + [(0, 1)]`. -/
theorem twoState_wightmanTwoPoint {z : ℂ} (hz : 0 ≤ z.re) :
    wightmanTwoPoint (fun n ↦ ‖twoStateChannel n‖ ^ 2) twoStateEnergy z =
      ⟪Cx.ofReal (osVacuum twoStateMassiveOSData + twoStateExcited),
        osEvolve twoStateMassiveOSData z
          (Cx.ofReal (osVacuum twoStateMassiveOSData + twoStateExcited))⟫_ℂ :=
  wightmanTwoPoint_eq_inner_osEvolve twoStateMassiveOSData twoStateChannel_hasSum
    twoStateChannel_semigroup twoStateChannel_orth hz

/-- The two-point tube function of `Ω + [(0, 1)]` is `1 + e^{-z}`. -/
theorem twoState_twoPoint_tube {z : ℂ} (hz : 0 ≤ z.re) :
    ⟪Cx.ofReal (osVacuum twoStateMassiveOSData + twoStateExcited),
      osEvolve twoStateMassiveOSData z
        (Cx.ofReal (osVacuum twoStateMassiveOSData + twoStateExcited))⟫_ℂ =
      1 + Complex.exp (-z) := by
  have hΩ : osEvolve twoStateMassiveOSData z (Cx.ofReal (osVacuum twoStateMassiveOSData)) =
      Cx.ofReal (osVacuum twoStateMassiveOSData) := osEvolve_vacuum twoStateMassiveOSData hz
  have h11 : ⟪Cx.ofReal (osVacuum twoStateMassiveOSData),
      Cx.ofReal (osVacuum twoStateMassiveOSData)⟫_ℂ = 1 := by
    rw [Cx.inner_ofReal, real_inner_self_eq_norm_sq, osVacuum_norm]
    norm_num
  have h12 : ⟪Cx.ofReal (osVacuum twoStateMassiveOSData), Cx.ofReal twoStateExcited⟫_ℂ = 0 := by
    rw [Cx.inner_ofReal, twoState_vacuum_excited_inner, Complex.ofReal_zero]
  have h21 : ⟪Cx.ofReal twoStateExcited, Cx.ofReal (osVacuum twoStateMassiveOSData)⟫_ℂ = 0 := by
    rw [Cx.inner_ofReal, real_inner_comm, twoState_vacuum_excited_inner, Complex.ofReal_zero]
  have h22 : ⟪Cx.ofReal twoStateExcited, Cx.ofReal twoStateExcited⟫_ℂ = 1 := by
    rw [Cx.inner_ofReal, real_inner_self_eq_norm_sq, twoStateExcited_norm]
    norm_num
  rw [Cx.ofReal_add, map_add, hΩ, twoState_osEvolve hz]
  simp only [inner_add_left, inner_add_right, inner_smul_right, h11, h12, h21, h22]
  ring

/-- **THE CONTROL, the value of the series**: `1 + e^{-z}` on the closed right half plane. -/
theorem twoState_wightmanTwoPoint_value {z : ℂ} (hz : 0 ≤ z.re) :
    wightmanTwoPoint (fun n ↦ ‖twoStateChannel n‖ ^ 2) twoStateEnergy z =
      1 + Complex.exp (-z) := by
  rw [twoState_wightmanTwoPoint hz, twoState_twoPoint_tube hz]

/-- The two-point function of `Ω + [(0, 1)]` in the two-state datum. -/
theorem twoState_osTwoPoint {z : ℂ} (hz : 0 ≤ z.re) :
    osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited) z =
      1 + Complex.exp (-z) :=
  twoState_twoPoint_tube hz

/-- The gap of the two-state datum, in the form the clauses ask. -/
theorem twoState_gap {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert twoStateMassiveOSData)
    (hψ : ⟪osVacuum twoStateMassiveOSData, ψ⟫_ℝ = 0) :
    ‖osSemigroup twoStateMassiveOSData t ψ‖ ≤ Real.exp (-(1 : ℝ) * t) * ‖ψ‖ := by
  have h := twoStateMassiveOSData_nonvacuous_mass_gap.2 ht ψ hψ
  rwa [neg_one_mul]

/-- **THE CONTROL of the four clauses**: they hold on the two-state datum with `Δ = 1`. -/
theorem twoState_osTwoPoint_clauses :
    DifferentiableOn ℂ
      (osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited))
      {z : ℂ | 0 < z.re} ∧
    ContinuousOn
      (osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited))
      {z : ℂ | 0 ≤ z.re} ∧
    (∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
      0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
        osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited)
          (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re) ∧
    (∀ {z : ℂ}, 0 ≤ z.re →
      ‖osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited) z -
          1‖ ≤ ‖twoStateExcited‖ ^ 2 * Real.exp (-(1 : ℝ) * z.re)) :=
  osTwoPoint_wightman_clauses twoStateMassiveOSData (Δ := 1)
    (fun {t} ht ψ hψ ↦ twoState_gap ht ψ hψ) twoState_vacuum_excited_inner

/-- **The decay clause is attained** on the two-state datum: the bound is an equality there. -/
theorem twoState_gap_bound_attained {z : ℂ} (hz : 0 ≤ z.re) :
    ‖osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited) z -
        1‖ = ‖twoStateExcited‖ ^ 2 * Real.exp (-(1 : ℝ) * z.re) := by
  rw [twoState_osTwoPoint hz, add_sub_cancel_left, Complex.norm_exp, twoStateExcited_norm]
  simp

end Control

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.hpow_apply_eigen
#print axioms Aperanton.OSRealTime.evo_apply_eigen
#print axioms Aperanton.OSRealTime.osEvolve_eigen
#print axioms Aperanton.OSRealTime.osRealTime_eigen
#print axioms Aperanton.OSRealTime.Cx.ofReal_sum
#print axioms Aperanton.OSRealTime.inner_osEvolve_sum_eigen
#print axioms Aperanton.OSRealTime.Cx.isometry_ofReal
#print axioms Aperanton.OSRealTime.Cx.hasSum_ofReal
#print axioms Aperanton.OSRealTime.hasSum_inner_osEvolve_eigen
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_eq_inner_osEvolve
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_eq_inner_osRealTime
#print axioms Aperanton.OSRealTime.osTwoPoint_ofReal
#print axioms Aperanton.OSRealTime.osTwoPoint_imag
#print axioms Aperanton.OSRealTime.differentiableOn_osTwoPoint
#print axioms Aperanton.OSRealTime.continuousOn_osTwoPoint
#print axioms Aperanton.OSRealTime.osTwoPoint_posDef
#print axioms Aperanton.OSRealTime.norm_osTwoPoint_le_of_gap
#print axioms Aperanton.OSRealTime.osTwoPoint_vacuum_add
#print axioms Aperanton.OSRealTime.osTwoPoint_wightman_clauses
#print axioms Aperanton.OSRealTime.osTwoPoint_wightman_clauses_of_hasMassGap
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_eq_osTwoPoint
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_channels_eq_inner_osEvolve
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_channels_eq_inner_osRealTime
#print axioms Aperanton.OSRealTime.twoStateExcited_norm
#print axioms Aperanton.OSRealTime.twoStateExcited_semigroup
#print axioms Aperanton.OSRealTime.twoState_osEvolve
#print axioms Aperanton.OSRealTime.twoState_osRealTime
#print axioms Aperanton.OSRealTime.twoState_osRealTime_pi
#print axioms Aperanton.OSRealTime.twoState_realTime_twoPoint
#print axioms Aperanton.OSRealTime.twoState_vacuum_excited_inner
#print axioms Aperanton.OSRealTime.twoStateChannel_hasSum
#print axioms Aperanton.OSRealTime.twoStateChannel_semigroup
#print axioms Aperanton.OSRealTime.twoStateChannel_orth
#print axioms Aperanton.OSRealTime.twoState_wightmanTwoPoint
#print axioms Aperanton.OSRealTime.twoState_twoPoint_tube
#print axioms Aperanton.OSRealTime.twoState_wightmanTwoPoint_value
#print axioms Aperanton.OSRealTime.twoState_osTwoPoint
#print axioms Aperanton.OSRealTime.twoState_gap
#print axioms Aperanton.OSRealTime.twoState_osTwoPoint_clauses
#print axioms Aperanton.OSRealTime.twoState_gap_bound_attained
