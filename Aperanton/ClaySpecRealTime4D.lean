/-
  Aperanton/ClaySpecRealTime4D.lean -- THE LIMIT STATE IS CONTINUOUS IN THE TIME, AND THE REAL TIME
  OF THE LIMIT IS A UNITARY GROUP.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 16
  (staked before this module, commit ddeef9a0e5).

  Part 1.  One rung, bounds that do not see the rung.
    `sum_norm_cellCoeff_le`, `sum_abs_cellCoeffR_le`: the cell integrals of a test function sum
       to at most its `L¹` norm.
    `abs_smeared_le`, `abs_smeared_sub_le`: for a site field with `|φ x U| ≤ B`,
       `|smeared φ f U| ≤ B ∫ ‖f‖` and `|smeared φ f U − smeared φ g U| ≤ B ∫ ‖f − g‖`.

  Part 2.  The symbols.
    `tendsto_integral_norm_comp_sub_sub4`: `∫ ‖y(w − v) − y(w)‖ dw → 0` as `v → 0` (lane B3's
       `tendsto_integral_norm_comp_sub_sub` at one point).
    `tendsto_integral_norm_shiftFn_sub`: the time translation of a symbol is continuous in `L¹`.

  Part 3.  Polynomials on a box.
    `exists_bound_eval`, `exists_modulus_eval`: a polynomial in finitely many variables is bounded
       and uniformly continuous on a box.

  Part 4.  The equicontinuity of the rungs, and the continuity of a limit.
    `eventually_abs_rungEv_shift_sub_le`: for polynomials `a, b`, a time `t₀` and `ε > 0` there
       is a neighbourhood of `t₀` on which `|rungEv (a · trans_t b) − rungEv (a · trans_{t₀} b)| ≤ ε`
       for EVERY torus, spacing, coupling and field bounded by `B`.
    `continuous_of_tendsto_rungEv`: a pointwise limit of the states of rungs with fields bounded
       by `B` is continuous in the time.

  Part 5.  The real time.
    `fieldDatum_realTime_unitary`: for a field state continuous in the time, the tree's real-time
       evolution `OSRealTime.osRealTime` of its datum is unitary (lane A7's `osRealTime_unitary`).
    `exists_realTime`: along the subsequence of section 12 the limit state is continuous in the
       time and its real-time evolution is a strongly continuous one-parameter unitary group that
       fixes the vacuum.
    `plaqCell_exists_realTime`: the hypotheses are met by the plaquette cell field of every
       compact connected simple Lie group at every sequence of couplings.

  What is NOT in this module.  A Hamiltonian as an operator; a mass gap; a Hilbert space shown to
  be more than the line of the vacuum; the space directions; the rotations; the Wightman
  distributions.  No term of the structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecTimeAxisLimit4D
import Aperanton.OSRealTimeReconstruction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecRealTime4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D Aperanton.OSRealTime

noncomputable section

/-! ## Part 1. One rung, bounds that do not see the rung -/

/-- **THE CELL INTEGRALS OF A TEST FUNCTION SUM TO AT MOST ITS `L¹` NORM.** -/
theorem sum_norm_cellCoeff_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∑ σ : Site4D N, ‖cellCoeff N a f σ‖ ≤ ∫ v : Spacetime4, ‖f v‖ := by
  have hint : ∀ σ : Site4D N,
      Integrable (fun v : Spacetime4 ↦ ‖f v‖ * ‖cellInd N a σ v‖) volume := by
    intro σ
    exact (integrable_mul_cellInd N a f σ).norm.congr
      (Filter.Eventually.of_forall fun v ↦ norm_mul _ _)
  have h1 : ∀ σ : Site4D N,
      ‖cellCoeff N a f σ‖ ≤ ∫ v : Spacetime4, ‖f v‖ * ‖cellInd N a σ v‖ := by
    intro σ
    unfold cellCoeff
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ norm_mul _ _)
  have hsum : ∀ v : Spacetime4, ∑ σ : Site4D N, ‖f v‖ * ‖cellInd N a σ v‖ = ‖f v‖ := by
    intro v
    rw [Finset.sum_eq_single (cellSite N a v)]
    · rw [cellInd_of_eq rfl, norm_one, mul_one]
    · intro σ _ hσ
      rw [cellInd_of_ne (Ne.symm hσ), norm_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ σ : Site4D N, ‖cellCoeff N a f σ‖
      ≤ ∑ σ : Site4D N, ∫ v : Spacetime4, ‖f v‖ * ‖cellInd N a σ v‖ :=
        Finset.sum_le_sum fun σ _ ↦ h1 σ
    _ = ∫ v : Spacetime4, ∑ σ : Site4D N, ‖f v‖ * ‖cellInd N a σ v‖ :=
        (integral_finsetSum _ fun σ _ ↦ hint σ).symm
    _ = ∫ v : Spacetime4, ‖f v‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hsum v)

theorem sum_abs_cellCoeffR_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∑ σ : Site4D N, |cellCoeffR N a f σ| ≤ ∫ v : Spacetime4, ‖f v‖ :=
  (Finset.sum_le_sum fun σ _ ↦ Complex.abs_re_le_norm (cellCoeff N a f σ)).trans
    (sum_norm_cellCoeff_le N a f)

lemma cellCoeff_sub (N : Fin 4 → ℕ) (a : ℝ) (f g : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) :
    cellCoeff N a (f - g) σ = cellCoeff N a f σ - cellCoeff N a g σ := by
  unfold cellCoeff
  rw [← integral_sub (integrable_mul_cellInd N a f σ) (integrable_mul_cellInd N a g σ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show (f - g) v * cellInd N a σ v = f v * cellInd N a σ v - g v * cellInd N a σ v
  have hfg : (f - g) v = f v - g v := rfl
  rw [hfg, sub_mul]

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma smeared_sub (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (f g : SchwartzMap Spacetime4 ℂ)
    (U : Link4D N → G) :
    smeared N a φ (f - g) U = smeared N a φ f U - smeared N a φ g U := by
  unfold smeared
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  unfold cellCoeffR
  rw [cellCoeff_sub, Complex.sub_re, sub_mul]

/-- **THE SMEARED FIELD OF A BOUNDED SITE FIELD IS BOUNDED BY THE `L¹` NORM OF THE TEST FUNCTION**,
at every configuration, on every torus, at every spacing. -/
theorem abs_smeared_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B)
    (f : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    |smeared N a φ f U| ≤ B * ∫ v : Spacetime4, ‖f v‖ := by
  unfold smeared
  calc |∑ σ : Site4D N, cellCoeffR N a f σ * φ σ U|
      ≤ ∑ σ : Site4D N, |cellCoeffR N a f σ * φ σ U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Site4D N, |cellCoeffR N a f σ| * B := Finset.sum_le_sum fun σ _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbound σ U) (abs_nonneg _)
    _ = (∑ σ : Site4D N, |cellCoeffR N a f σ|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∫ v : Spacetime4, ‖f v‖) * B :=
        mul_le_mul_of_nonneg_right (sum_abs_cellCoeffR_le N a f) hB
    _ = B * ∫ v : Spacetime4, ‖f v‖ := mul_comm _ _

/-- **THE SMEARED FIELD IS LIPSCHITZ IN THE `L¹` NORM OF THE TEST FUNCTION**, with the constant of
the bound of the site field. -/
theorem abs_smeared_sub_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B)
    (f g : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    |smeared N a φ f U - smeared N a φ g U| ≤ B * ∫ v : Spacetime4, ‖f v - g v‖ := by
  have h := abs_smeared_le N a φ hB hbound (f - g) U
  rw [smeared_sub] at h
  have hint : (∫ v : Spacetime4, ‖(f - g) v‖) = ∫ v : Spacetime4, ‖f v - g v‖ :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ rfl)
  rwa [hint] at h

end Rung

/-! ## Part 2. The symbols -/

/-- `∫ ‖y(w − v) − y(w)‖ dw → 0` as `v → 0`, for a symbol `y`: lane B3's
`tendsto_integral_norm_comp_sub_sub` at one point. -/
theorem tendsto_integral_norm_comp_sub_sub4 (y : Sym) :
    Tendsto (fun v : Spacetime4 ↦ ∫ w : Spacetime4, ‖y.1 (w - v) - y.1 w‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨R, hR, hf⟩ := y.2.2
  obtain ⟨F, hF⟩ : ∃ F : SchwartzMap (SpacetimeN 1) ℂ,
      F = schwartzProdOfCpt 1 R (fun _ ↦ y.1) hR (fun _ ↦ hf) := ⟨_, rfl⟩
  have hFapp : ∀ X : SpacetimeN 1, F X = y.1 (X 0) := by
    intro X
    rw [hF, schwartzProdOfCpt_apply, Fin.prod_univ_one]
  have hB3 := Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub 1 F
  have hc : Tendsto (fun v : Spacetime4 ↦ (fun _ : Fin 1 ↦ v : SpacetimeN 1)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun v : Spacetime4 ↦ (fun _ : Fin 1 ↦ v : SpacetimeN 1)) :=
      continuous_pi fun _ ↦ continuous_id
    exact hcont.tendsto 0
  refine (hB3.comp hc).congr fun v ↦ ?_
  show (∫ X : SpacetimeN 1, ‖F (X - fun _ ↦ v) - F X‖) =
    ∫ w : Spacetime4, ‖y.1 (w - v) - y.1 w‖
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) Spacetime4
  have h1 := hmp.integral_comp' (fun w : Spacetime4 ↦ ‖y.1 (w - v) - y.1 w‖)
  refine Eq.trans ?_ h1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  show ‖F (X - fun _ ↦ v) - F X‖ = ‖y.1 (X 0 - v) - y.1 (X 0)‖
  rw [hFapp, hFapp]
  rfl

/-- **THE TIME TRANSLATION OF A SYMBOL IS CONTINUOUS IN `L¹`.** -/
theorem tendsto_integral_norm_shiftFn_sub (y : Sym) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ v : Spacetime4, ‖shiftFn t y.1 v - shiftFn t₀ y.1 v‖)
      (𝓝 t₀) (𝓝 0) := by
  have h0 := tendsto_integral_norm_comp_sub_sub4 y
  have hc : Tendsto (fun t : ℝ ↦ timeVec (t - t₀)) (𝓝 t₀) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ timeVec (t - t₀)) := by
      refine continuous_pi fun μ ↦ ?_
      by_cases hμ : μ = 0
      · have h : (fun t : ℝ ↦ timeVec (t - t₀) μ) = fun t ↦ t - t₀ := by
          funext t
          simp [timeVec, hμ]
        rw [h]
        exact continuous_id.sub continuous_const
      · have h : (fun t : ℝ ↦ timeVec (t - t₀) μ) = fun _ ↦ (0 : ℝ) := by
          funext t
          simp [timeVec, hμ]
        rw [h]
        exact continuous_const
    have h := hcont.tendsto t₀
    rwa [sub_self, timeVec_zero] at h
  refine (h0.comp hc).congr fun t ↦ ?_
  show (∫ w : Spacetime4, ‖y.1 (w - timeVec (t - t₀)) - y.1 w‖) =
    ∫ v : Spacetime4, ‖shiftFn t y.1 v - shiftFn t₀ y.1 v‖
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ ‖y.1 (w - timeVec (t - t₀)) - y.1 w‖) (timeVec t₀)
  refine h1.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_))
  show ‖y.1 (v - timeVec t₀ - timeVec (t - t₀)) - y.1 (v - timeVec t₀)‖ =
    ‖y.1 (v - timeVec t) - y.1 (v - timeVec t₀)‖
  have hv : v - timeVec t₀ - timeVec (t - t₀) = v - timeVec t := by
    rw [sub_sub, ← timeVec_add]
    congr 2
    ring
  rw [hv]

/-! ## Part 3. Polynomials on a box -/

lemma mem_box {K : ℕ} {M : ℝ} {z : Fin K → ℝ} (hz : ∀ k, |z k| ≤ M) :
    z ∈ Metric.closedBall (0 : Fin K → ℝ) (max M 0) := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right M 0)]
  intro k
  rw [Real.norm_eq_abs]
  exact (hz k).trans (le_max_left M 0)

/-- A polynomial in finitely many variables is bounded on a box. -/
lemma exists_bound_eval {K : ℕ} (q : MvPolynomial (Fin K) ℝ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin K → ℝ, (∀ k, |z k| ≤ M) → |MvPolynomial.eval z q| ≤ C := by
  have hcpt : IsCompact (Metric.closedBall (0 : Fin K → ℝ) (max M 0)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval q).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have h := hC z (mem_box hz)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- A polynomial in finitely many variables is uniformly continuous on a box. -/
lemma exists_modulus_eval {K : ℕ} (q : MvPolynomial (Fin K) ℝ) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z z' : Fin K → ℝ, (∀ k, |z k| ≤ M) → (∀ k, |z' k| ≤ M) →
      (∀ k, |z k - z' k| < δ) → |MvPolynomial.eval z q - MvPolynomial.eval z' q| < ε := by
  have hcpt : IsCompact (Metric.closedBall (0 : Fin K → ℝ) (max M 0)) := isCompact_closedBall _ _
  have huc := hcpt.uniformContinuousOn_of_continuous
    (MvPolynomial.continuous_eval q).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun z z' hz hz' hzz' ↦ ?_⟩
  have hdist : dist z z' < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k
    rw [Real.dist_eq]
    exact hzz' k
  have h' := h z (mem_box hz) z' (mem_box hz') hdist
  rwa [Real.dist_eq] at h'

/-! ## Part 4. The equicontinuity of the rungs, and the continuity of a limit -/

section Equi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE STATES OF THE RUNGS ARE EQUICONTINUOUS IN THE TIME TRANSLATION.**  For polynomials
`a, b`, a time `t₀` and `ε > 0` there is a neighbourhood of `t₀` on which the state of EVERY rung
(every torus, spacing, coupling, and field bounded by `B`) moves by at most `ε`. -/
theorem eventually_abs_rungEv_shift_sub_le {B : ℝ} (hB : 0 ≤ B) (a b : MvPolynomial Sym ℝ)
    (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 t₀, ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (alat : ℝ)
      (φ : Site4D N → (Link4D N → G) → ℝ), (∀ x, Continuous (φ x)) →
      (∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B) → ∀ (s : G → ℝ), Continuous s →
      ∀ β : ℝ,
      |rungEv N alat φ s β (a * MvPolynomial.rename (symShift t) b) -
        rungEv N alat φ s β (a * MvPolynomial.rename (symShift t₀) b)| ≤ ε := by
  classical
  obtain ⟨J, x, _, qa, rfl⟩ := MvPolynomial.exists_fin_rename a
  obtain ⟨K, y, _, qb, rfl⟩ := MvPolynomial.exists_fin_rename b
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = B * ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖ := ⟨_, rfl⟩
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = B * ∑ k : Fin K, ∫ v : Spacetime4, ‖(y k).1 v‖ := ⟨_, rfl⟩
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_eval qa Ma
  have hCa1 : 0 < Ca + 1 := by linarith
  have hε' : 0 < ε / (Ca + 1) := div_pos hε hCa1
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus_eval qb Mb hε'
  -- eventually the translated symbols are close in `L¹`
  have hev : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ k : Fin K,
      B * ∫ v : Spacetime4, ‖shiftFn t (y k).1 v - shiftFn t₀ (y k).1 v‖ < δ := by
    rw [Filter.eventually_all]
    intro k
    have h := (tendsto_integral_norm_shiftFn_sub (y k) t₀).const_mul B
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 δ hδ
  filter_upwards [hev] with t ht N _ alat φ hcont hbound s hs β
  have hint_nonneg : ∀ f : SchwartzMap Spacetime4 ℂ, 0 ≤ ∫ v : Spacetime4, ‖f v‖ :=
    fun f ↦ integral_nonneg fun v ↦ norm_nonneg _
  have hza : ∀ (U : Link4D N → G) (j : Fin J), |smeared N alat φ (x j).1 U| ≤ Ma := by
    intro U j
    refine (abs_smeared_le N alat φ hB hbound (x j).1 U).trans ?_
    rw [hMa]
    refine mul_le_mul_of_nonneg_left ?_ hB
    exact Finset.single_le_sum (f := fun j : Fin J ↦ ∫ v : Spacetime4, ‖(x j).1 v‖)
      (fun i _ ↦ hint_nonneg _) (Finset.mem_univ j)
  have hshift_int : ∀ (τ : ℝ) (k : Fin K),
      (∫ v : Spacetime4, ‖shiftFn τ (y k).1 v‖) = ∫ v : Spacetime4, ‖(y k).1 v‖ := by
    intro τ k
    exact integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
      (fun v : Spacetime4 ↦ ‖(y k).1 v‖) (timeVec τ)
  have hzb : ∀ (τ : ℝ) (U : Link4D N → G) (k : Fin K),
      |smeared N alat φ (shiftFn τ (y k).1) U| ≤ Mb := by
    intro τ U k
    refine (abs_smeared_le N alat φ hB hbound (shiftFn τ (y k).1) U).trans ?_
    rw [hMb, hshift_int τ k]
    refine mul_le_mul_of_nonneg_left ?_ hB
    exact Finset.single_le_sum (f := fun k : Fin K ↦ ∫ v : Spacetime4, ‖(y k).1 v‖)
      (fun i _ ↦ hint_nonneg _) (Finset.mem_univ k)
  have hzz : ∀ (U : Link4D N → G) (k : Fin K),
      |smeared N alat φ (shiftFn t (y k).1) U - smeared N alat φ (shiftFn t₀ (y k).1) U| < δ :=
    fun U k ↦ (abs_smeared_sub_le N alat φ hB hbound (shiftFn t (y k).1)
      (shiftFn t₀ (y k).1) U).trans_lt (ht k)
  have hfunU : ∀ (τ : ℝ) (U : Link4D N → G),
      rungFn N alat φ (MvPolynomial.rename x qa *
        MvPolynomial.rename (symShift τ) (MvPolynomial.rename y qb)) U =
      MvPolynomial.eval (fun j ↦ smeared N alat φ (x j).1 U) qa *
        MvPolynomial.eval (fun k ↦ smeared N alat φ (shiftFn τ (y k).1) U) qb := by
    intro τ U
    rw [rungFn_mul]
    unfold rungFn
    rw [MvPolynomial.rename_rename, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rfl
  unfold rungEv
  refine Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_sub_le G hs β N
    (continuous_rungFn N alat φ hcont _) (continuous_rungFn N alat φ hcont _) fun U ↦ ?_
  rw [hfunU t U, hfunU t₀ U, ← mul_sub, abs_mul]
  have h1 := hCa (fun j ↦ smeared N alat φ (x j).1 U) (hza U)
  have h2 := hmod (fun k ↦ smeared N alat φ (shiftFn t (y k).1) U)
    (fun k ↦ smeared N alat φ (shiftFn t₀ (y k).1) U) (hzb t U) (hzb t₀ U) (hzz U)
  have h3 : Ca * (ε / (Ca + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hCa1]
    nlinarith
  exact (mul_le_mul h1 h2.le (abs_nonneg _) hCa0).trans h3

/-- **A LIMIT OF THE STATES OF THE RUNGS IS CONTINUOUS IN THE TIME**, for fields bounded pointwise
by one constant. -/
theorem continuous_of_tendsto_rungEv {B : ℝ} (hB : 0 ≤ B)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ) (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hbound : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      |φ_lat m x U| ≤ B)
    (ν : ℕ → ℕ) (ev : MvPolynomial Sym ℝ → ℝ)
    (hev : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s
        (β_lat (ν k)) p) atTop (𝓝 (ev p)))
    (a b : MvPolynomial Sym ℝ) :
    Continuous (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  show Tendsto (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b)) (𝓝 t₀)
    (𝓝 (ev (a * MvPolynomial.rename (symShift t₀) b)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [eventually_abs_rungEv_shift_sub_le (G := G) hB a b t₀ hhalf] with t ht
  rw [Real.dist_eq]
  have hlim := ((hev (a * MvPolynomial.rename (symShift t) b)).sub
    (hev (a * MvPolynomial.rename (symShift t₀) b))).abs
  have hle : |ev (a * MvPolynomial.rename (symShift t) b) -
      ev (a * MvPolynomial.rename (symShift t₀) b)| ≤ ε / 2 :=
    le_of_tendsto' hlim fun k ↦ ht (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
      (hcont (ν k)) (hbound (ν k)) s hs (β_lat (ν k))
  linarith

end Equi

/-! ## Part 5. The real time -/

/-- **THE REAL TIME OF A FIELD STATE CONTINUOUS IN THE TIME IS UNITARY**: lane A7's
`osRealTime_unitary` at the datum of the field state. -/
theorem fieldDatum_realTime_unitary (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev)
    (hct : ∀ a b : MvPolynomial Sym ℝ,
      Continuous (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b))) (t : ℝ) :
    star (osRealTime (fieldDatum ev h).toOSData t) * osRealTime (fieldDatum ev h).toOSData t = 1 ∧
      osRealTime (fieldDatum ev h).toOSData t *
        star (osRealTime (fieldDatum ev h).toOSData t) = 1 := by
  refine osRealTime_unitary (fieldDatum ev h).toOSData (fun (x : posAlg) ↦ ?_) t
  have key : ∀ ε : ℝ, 0 ≤ ε →
      (fieldDatum ev h).toOSData.S x ((fieldDatum ev h).toOSData.shift ε x) =
        ev (MvPolynomial.rename symRefl (x : MvPolynomial Sym ℝ) *
          MvPolynomial.rename (symShift ε) (x : MvPolynomial Sym ℝ)) := by
    intro ε hε0
    exact (Aperanton.W4Bridge.TimeAxisDatum.rpForm_apply (fieldDatum ev h) x
      ((fieldDatum ev h).posShift ε x)).trans
      (congrArg (fun z : MvPolynomial Sym ℝ ↦
        ev (MvPolynomial.rename symRefl (x : MvPolynomial Sym ℝ) * z))
        ((fieldDatum ev h).posShift_coe hε0 x))
  have hSxx : (fieldDatum ev h).toOSData.S x x =
      ev (MvPolynomial.rename symRefl (x : MvPolynomial Sym ℝ) * (x : MvPolynomial Sym ℝ)) :=
    Aperanton.W4Bridge.TimeAxisDatum.rpForm_apply (fieldDatum ev h) x x
  rw [hSxx]
  have hc : Tendsto (fun τ : ℝ ↦ ev (MvPolynomial.rename symRefl (x : MvPolynomial Sym ℝ) *
      MvPolynomial.rename (symShift τ) (x : MvPolynomial Sym ℝ))) (𝓝 0)
      (𝓝 (ev (MvPolynomial.rename symRefl (x : MvPolynomial Sym ℝ) *
        MvPolynomial.rename (symShift 0) (x : MvPolynomial Sym ℝ)))) :=
    (hct _ _).tendsto 0
  rw [rename_symShift_zero] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (key ε (le_of_lt (Set.mem_Ioi.mp hε))).symm

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE REAL TIME OF THE LIMIT OF THE LATTICE.**  For fields bounded pointwise by one constant,
along the subsequence of section 12 the limit state is continuous in the time, and on the
complexification of the Hilbert space of its datum the real-time evolution is a strongly
continuous one-parameter unitary group that fixes the vacuum. -/
theorem exists_realTime
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (B : ℝ) (hB : 1 ≤ B)
    (hbound : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      |φ_lat m x U| ≤ B) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s
          (β_lat (ν k)) p) atTop (𝓝 (ev p))) ∧
      (∀ a b : MvPolynomial Sym ℝ,
        Continuous (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b))) ∧
      (∀ t : ℝ,
        star (osRealTime (fieldDatum ev h).toOSData t) *
            osRealTime (fieldDatum ev h).toOSData t = 1 ∧
          osRealTime (fieldDatum ev h).toOSData t *
            star (osRealTime (fieldDatum ev h).toOSData t) = 1) ∧
      (∀ t₁ t₂ : ℝ, osRealTime (fieldDatum ev h).toOSData (t₁ + t₂) =
        osRealTime (fieldDatum ev h).toOSData t₁ * osRealTime (fieldDatum ev h).toOSData t₂) ∧
      (∀ ψ : OSHilbertC (fieldDatum ev h).toOSData,
        Continuous fun t : ℝ ↦ osRealTime (fieldDatum ev h).toOSData t ψ) ∧
      (∀ t : ℝ, osRealTime (fieldDatum ev h).toOSData t
        (osVacuumC (fieldDatum ev h).toOSData) = osVacuumC (fieldDatum ev h).toOSData) := by
  obtain ⟨ν, hν, ev, h, hconv⟩ := exists_fieldState N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
    hs hs_conj hs_inv φ_lat r_loc hr hloc hcont hcov hcell B hB
    (fun n m x ↦ Aperanton.RungSchwingerLimit.abs_siteCorr_le_pow hs (β_lat m)
      (cube4 (N_lat m)) (a_lat m) (φ_lat m) (hbound m) n x)
  have hct : ∀ a b : MvPolynomial Sym ℝ,
      Continuous (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b)) :=
    continuous_of_tendsto_rungEv (le_trans zero_le_one hB) N_lat a_lat β_lat hs φ_lat hcont
      hbound ν (fun p ↦ ev p) hconv
  exact ⟨ν, hν, ev, h, hconv, hct, fun t ↦ fieldDatum_realTime_unitary ev h hct t,
    fun t₁ t₂ ↦ osRealTime_add _ t₁ t₂, fun ψ ↦ continuous_osRealTime_apply _ ψ,
    fun t ↦ osRealTime_vacuum _ t⟩

/-- **THE HYPOTHESES ARE MET BY THE PLAQUETTE CELL FIELD** of every compact connected simple Lie
group, at every sequence of couplings. -/
theorem plaqCell_exists_realTime
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k))
          (fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U) L.carrier.wilsonPlaq
          (β_lat (ν k)) p) atTop (𝓝 (ev p))) ∧
      (∀ a b : MvPolynomial Sym ℝ,
        Continuous (fun t : ℝ ↦ ev (a * MvPolynomial.rename (symShift t) b))) ∧
      (∀ t : ℝ,
        star (osRealTime (fieldDatum ev h).toOSData t) *
            osRealTime (fieldDatum ev h).toOSData t = 1 ∧
          osRealTime (fieldDatum ev h).toOSData t *
            star (osRealTime (fieldDatum ev h).toOSData t) = 1) ∧
      (∀ t₁ t₂ : ℝ, osRealTime (fieldDatum ev h).toOSData (t₁ + t₂) =
        osRealTime (fieldDatum ev h).toOSData t₁ * osRealTime (fieldDatum ev h).toOSData t₂) ∧
      (∀ ψ : OSHilbertC (fieldDatum ev h).toOSData,
        Continuous fun t : ℝ ↦ osRealTime (fieldDatum ev h).toOSData t ψ) ∧
      (∀ t : ℝ, osRealTime (fieldDatum ev h).toOSData t
        (osVacuumC (fieldDatum ev h).toOSData) = osVacuumC (fieldDatum ev h).toOSData) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L.carrier
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_realTime N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m x U ↦ plaqCellField L.carrier.wilsonPlaq x U)
    (fun _ ↦ 1) hr
    (fun m x U V h ↦ plaqCellField_local _ x U V h)
    (fun m x ↦ continuous_plaqCellField hs x)
    (fun m x v U ↦ plaqCellField_shift _ x v U)
    (fun m x U ↦ plaqCellField_cellRefl0 _
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv x U)
    1 le_rfl
    (fun m y U ↦ Aperanton.ClaySpecLatticeVariance4D.abs_plaqCellField_le_one habs hs1 y U)

end Limit

end

end Aperanton.ClaySpecRealTime4D

#print axioms Aperanton.ClaySpecRealTime4D.sum_abs_cellCoeffR_le
#print axioms Aperanton.ClaySpecRealTime4D.abs_smeared_le
#print axioms Aperanton.ClaySpecRealTime4D.abs_smeared_sub_le
#print axioms Aperanton.ClaySpecRealTime4D.tendsto_integral_norm_shiftFn_sub
#print axioms Aperanton.ClaySpecRealTime4D.eventually_abs_rungEv_shift_sub_le
#print axioms Aperanton.ClaySpecRealTime4D.continuous_of_tendsto_rungEv
#print axioms Aperanton.ClaySpecRealTime4D.fieldDatum_realTime_unitary
#print axioms Aperanton.ClaySpecRealTime4D.exists_realTime
#print axioms Aperanton.ClaySpecRealTime4D.plaqCell_exists_realTime
