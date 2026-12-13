/-
  Aperanton/OSRealTimeClustering.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    fifth module: the connected multi-time functions, for every number of points.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-IV-THE-CONNECTED-MULTI-TIME-FUNCTIONS.md`.

  What is built on `Aperanton/OSRealTimeReconstruction.lean` and
  `Aperanton/OSRealTimeEigenvectors.lean`:
    1. `norm_chain_le_of_decay`: if the evolution contracts a set of vectors at the rate `Δ` and
       every inserted operator maps into that set, the multi-time chain decays like
       `e^{-Δ ∑ Re z_j}` on the closed tube, for every number of times;
       `differentiableOn_chain_update`: the chain is holomorphic in each time separately, the
       other times anywhere;
    2. `osPerpL`: the projection onto the orthogonal complement of the vacuum as a bounded
       operator; `osMultiStepPerpChain_eq`: the tree's connected Euclidean chain
       `osMultiStepPerpChain` is its chain `osMultiStepChain` of the operators `P A_j`;
    3. `osTubePerp D m A φ ψ`, the connected multi-time tube function: `osTubePerp_ofReal` (at
       Euclidean times it is the tree's connected chain), and, with NO hypothesis, continuity
       on the closed tube and holomorphy in each time; GIVEN the contraction of the complement
       of the vacuum at the rate `Δ`, `norm_osTubePerp_le_of_gap`; together,
       `osTubePerp_wightman_clauses`: the three statements that
       `ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare` makes for the series
       `wightmanMultiTube`, for the derived function;
    4. THE CONTROL on `LatticeGaugeModel4D.twoStateMassiveOSData`: the clauses hold there with
       `Δ = 1` for every number of times (`twoState_osTubePerp_clauses`), and with one time the
       bound is an equality (`twoState_osTubePerp_one`, `twoState_osTubePerp_bound_attained`).

  Scope (Law 51). Classical, `W = 0`; the claim is the build and the control. The decay is a
  transfer from the Euclidean contraction: no gap is proved. Nothing here concerns the space
  directions.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.OSRealTimeEigenvectors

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

section AbstractDecay

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Decay of the multi-time chain.** If the evolution contracts the vectors of a set `S` at the
rate `Δ` on the closed right half plane, and every inserted operator maps into `S`, then the
chain decays like `e^{-Δ ∑ Re z_j}` on the closed tube. -/
theorem norm_chain_le_of_decay {A : K →L[ℂ] K} {Δ : ℝ} {S : K → Prop}
    (hdec : ∀ {z : ℂ}, 0 ≤ z.re → ∀ x : K, S x → ‖evo A z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖) :
    ∀ (m : ℕ) (B : Fin m → (K →L[ℂ] K)) (z : Fin m → ℂ) (x : K),
      (∀ j y, S (B j y)) → (∀ j, 0 ≤ (z j).re) →
      ‖chain A m B z x‖ ≤ Real.exp (-Δ * ∑ j, (z j).re) * (∏ j, ‖B j‖) * ‖x‖
  | 0, B, z, x, _, _ => by
    rw [chain_zero, Fin.sum_univ_zero, Fin.prod_univ_zero, mul_zero, Real.exp_zero, one_mul,
      one_mul]
  | m + 1, B, z, x, hB, hz => by
    have ih := norm_chain_le_of_decay hdec m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x
      (fun j y ↦ hB j.succ y) (fun j ↦ hz j.succ)
    rw [chain_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h1 : ‖evo A (z 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x))‖ ≤
        Real.exp (-Δ * (z 0).re) *
          ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ :=
      hdec (hz 0) _ (hB 0 _)
    have h2 : ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ ≤
        ‖B 0‖ * ‖chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x‖ := (B 0).le_opNorm _
    have hexp : Real.exp (-Δ * ((z 0).re + ∑ j : Fin m, (z j.succ).re)) =
        Real.exp (-Δ * (z 0).re) * Real.exp (-Δ * ∑ j : Fin m, (z j.succ).re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    calc ‖evo A (z 0) (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x))‖
        ≤ Real.exp (-Δ * (z 0).re) *
            ‖B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)‖ := h1
      _ ≤ Real.exp (-Δ * (z 0).re) *
            (‖B 0‖ * ‖chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-Δ * (z 0).re) *
            (‖B 0‖ * (Real.exp (-Δ * ∑ j : Fin m, (z j.succ).re) *
              (∏ j : Fin m, ‖B j.succ‖) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
            (Real.exp_pos _).le
      _ = Real.exp (-Δ * (z 0).re) * Real.exp (-Δ * ∑ j : Fin m, (z j.succ).re) *
            (‖B 0‖ * ∏ j : Fin m, ‖B j.succ‖) * ‖x‖ := by ring

/-- **Holomorphy in each time separately.** With the other times fixed anywhere, the chain is
complex differentiable in one time on the open right half plane. -/
theorem differentiableOn_chain_update {A : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1) :
    ∀ (m : ℕ) (B : Fin m → (K →L[ℂ] K)) (x : K) (j₀ : Fin m) (z₀ : Fin m → ℂ),
      DifferentiableOn ℂ (fun ζ : ℂ ↦ chain A m B (Function.update z₀ j₀ ζ) x)
        {ζ : ℂ | 0 < ζ.re}
  | 0, B, x, j₀, z₀ => j₀.elim0
  | m + 1, B, x, j₀, z₀ => by
    cases j₀ using Fin.cases with
    | zero =>
      have hfun : (fun ζ : ℂ ↦ chain A (m + 1) B (Function.update z₀ 0 ζ) x) =
          fun ζ : ℂ ↦ evo A ζ (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z₀ j.succ) x)) := by
        funext ζ
        have htail : (fun j : Fin m ↦ Function.update z₀ 0 ζ j.succ) = fun j ↦ z₀ j.succ :=
          funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _
        rw [chain_succ, Function.update_self, htail]
      rw [hfun]
      exact (differentiableOn_evo hA hA1).clm_apply (differentiableOn_const _)
    | succ j =>
      have ih := differentiableOn_chain_update hA hA1 m (fun i ↦ B i.succ) x j
        (fun i ↦ z₀ i.succ)
      have hfun : (fun ζ : ℂ ↦ chain A (m + 1) B (Function.update z₀ j.succ ζ) x) =
          fun ζ : ℂ ↦ (evo A (z₀ 0) * B 0)
            (chain A m (fun i ↦ B i.succ) (Function.update (fun i ↦ z₀ i.succ) j ζ) x) := by
        funext ζ
        have htail : (fun i : Fin m ↦ Function.update z₀ j.succ ζ i.succ) =
            Function.update (fun i ↦ z₀ i.succ) j ζ := by
          funext i
          by_cases h : i = j
          · rw [h, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h,
              Function.update_of_ne (fun h' ↦ h (Fin.succ_inj.mp h'))]
        rw [chain_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm, htail]
        rfl
      rw [hfun]
      exact (evo A (z₀ 0) * B 0).differentiable.comp_differentiableOn ih

end AbstractDecay

section OSClustering

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The projection onto the orthogonal complement of the vacuum, as a bounded operator. -/
def osPerpL (D : OSData E) : OSHilbert D →L[ℝ] OSHilbert D :=
  ContinuousLinearMap.id ℝ (OSHilbert D) - (innerSL ℝ (osVacuum D)).smulRight (osVacuum D)

theorem osPerpL_apply (D : OSData E) (ψ : OSHilbert D) : osPerpL D ψ = osPerp D ψ := rfl

theorem osPerpL_orth (D : OSData E) (ψ : OSHilbert D) : ⟪osVacuum D, osPerpL D ψ⟫_ℝ = 0 := by
  rw [osPerpL_apply]
  exact (MultiPointOSWightman.osPerp_orth_and_norm_le D ψ).1

theorem norm_osPerpL_le (D : OSData E) : ‖osPerpL D‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [one_mul, osPerpL_apply]
    exact (MultiPointOSWightman.osPerp_orth_and_norm_le D ψ).2

/-- **The tree's connected Euclidean chain is a chain of the tree.** `osMultiStepPerpChain` with
the operators `A_j` is `osMultiStepChain` with the operators `P A_j`. -/
theorem osMultiStepPerpChain_eq (D : OSData E) :
    ∀ (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (t : Fin m → ℝ) (ψ : OSHilbert D),
      MultiPointOSWightman.osMultiStepPerpChain D m A t ψ =
        MultiPointOSWightman.osMultiStepChain D m (fun j ↦ osPerpL D * A j) t ψ
  | 0, A, t, ψ => rfl
  | m + 1, A, t, ψ => by
    have ih := osMultiStepPerpChain_eq D m (fun j ↦ A j.succ) (fun j ↦ t j.succ) ψ
    show osSemigroup D (t 0) (osPerp D (A 0
        (MultiPointOSWightman.osMultiStepPerpChain D m (fun j ↦ A j.succ) (fun j ↦ t j.succ)
          ψ))) =
      osSemigroup D (t 0) ((osPerpL D * A 0)
        (MultiPointOSWightman.osMultiStepChain D m (fun j ↦ osPerpL D * A j.succ)
          (fun j ↦ t j.succ) ψ))
    rw [ih]
    rfl

/-- The operators `Cx.map (P T)` map into the orthogonal complement of the complex vacuum. -/
theorem inner_osVacuumC_map_perp (D : OSData E) (T : OSHilbert D →L[ℝ] OSHilbert D)
    (x : OSHilbertC D) : ⟪osVacuumC D, Cx.map (osPerpL D * T) x⟫_ℂ = 0 := by
  apply Complex.ext
  · rw [Cx.inner_re, Complex.zero_re]
    show ⟪osVacuum D, osPerpL D (T x.re)⟫_ℝ + ⟪(0 : OSHilbert D), osPerpL D (T x.im)⟫_ℝ = 0
    rw [osPerpL_orth, inner_zero_left, add_zero]
  · rw [Cx.inner_im, Complex.zero_im]
    show ⟪osVacuum D, osPerpL D (T x.im)⟫_ℝ - ⟪(0 : OSHilbert D), osPerpL D (T x.re)⟫_ℝ = 0
    rw [osPerpL_orth, inner_zero_left, sub_zero]

/-- The contraction of the complement of the vacuum on the closed right half plane. -/
theorem norm_osEvolve_apply_le_of_gap_closed (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    {z : ℂ} (hz : 0 ≤ z.re) (x : OSHilbertC D) (hx : ⟪osVacuumC D, x⟫_ℂ = 0) :
    ‖osEvolve D z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ := by
  rcases hz.eq_or_lt with h | h
  · rw [← h, mul_zero, Real.exp_zero, one_mul]
    calc ‖osEvolve D z x‖ ≤ ‖osEvolve D z‖ * ‖x‖ := (osEvolve D z).le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_osEvolve_le D hz) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  · exact norm_osEvolve_apply_le_of_gap D hgap hx h

/-- **The connected multi-time tube function**: the tube function of the operators `P A_j`,
`P` the projection onto the orthogonal complement of the vacuum. -/
def osTubePerp (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (z : Fin m → ℂ) : ℂ :=
  osTube D m (fun j ↦ osPerpL D * A j) φ ψ z

/-- **Euclidean points.** At positive real times the connected tube function is the tree's
connected Euclidean multi-step function. -/
theorem osTubePerp_ofReal (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (t : Fin m → ℝ) (ht : ∀ j, 0 < t j) :
    osTubePerp D m A φ ψ (fun j ↦ ((t j : ℝ) : ℂ)) =
      ((⟪φ, MultiPointOSWightman.osMultiStepPerpChain D m A t ψ⟫_ℝ : ℝ) : ℂ) := by
  rw [osMultiStepPerpChain_eq]
  exact osTube_ofReal D m (fun j ↦ osPerpL D * A j) φ ψ t ht

/-- Continuity of the connected tube function on the closed tube. -/
theorem continuousOn_osTubePerp (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    ContinuousOn (osTubePerp D m A φ ψ) {z : Fin m → ℂ | ∀ j, 0 ≤ (z j).re} :=
  continuousOn_osTube D m (fun j ↦ osPerpL D * A j) φ ψ

/-- Joint holomorphy of the connected tube function on the open tube. -/
theorem differentiableOn_osTubePerp (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    DifferentiableOn ℂ (osTubePerp D m A φ ψ) {z : Fin m → ℂ | ∀ j, 0 < (z j).re} :=
  differentiableOn_osTube D m (fun j ↦ osPerpL D * A j) φ ψ

/-- **Holomorphy of the tube function in each time separately**, the other times anywhere. -/
theorem differentiableOn_osTube_update (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) (j₀ : Fin m)
    (z₀ : Fin m → ℂ) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ osTube D m A φ ψ (Function.update z₀ j₀ ζ))
      {ζ : ℂ | 0 < ζ.re} :=
  (innerSL ℂ (Cx.ofReal φ)).differentiable.comp_differentiableOn
    (differentiableOn_chain_update (osGen_nonneg D) (osGen_norm_le D) m
      (fun j ↦ Cx.map (A j)) (Cx.ofReal ψ) j₀ z₀)

/-- **Decay of the connected tube function under a gap**, for every number of times. If the OS
semigroup contracts the orthogonal complement of the vacuum at the rate `Δ`, then on the closed
tube `|osTubePerp| ≤ ‖φ‖ (∏ ‖A_j‖) ‖ψ‖ e^{-Δ ∑ Re z_j}`. -/
theorem norm_osTubePerp_le_of_gap (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D)
    {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    ‖osTubePerp D m A φ ψ z‖ ≤
      ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) * Real.exp (-Δ * ∑ j, (z j).re) := by
  have h := norm_chain_le_of_decay (A := osGen D) (Δ := Δ)
    (S := fun x : OSHilbertC D ↦ ⟪osVacuumC D, x⟫_ℂ = 0)
    (fun {w} hw x hx ↦ norm_osEvolve_apply_le_of_gap_closed D hgap hw x hx)
    m (fun j ↦ Cx.map (osPerpL D * A j)) z (Cx.ofReal ψ)
    (fun j y ↦ inner_osVacuumC_map_perp D (A j) y) hz
  have hprod : (∏ j, ‖Cx.map (osPerpL D * A j)‖) ≤ ∏ j, ‖A j‖ :=
    Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦
      (Cx.norm_map_le _).trans ((norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_osPerpL_le D) (norm_nonneg _)).trans
          (one_mul _).le)))
  rw [Cx.norm_ofReal] at h
  have hchain : ‖chain (osGen D) m (fun j ↦ Cx.map (osPerpL D * A j)) z (Cx.ofReal ψ)‖ ≤
      Real.exp (-Δ * ∑ j, (z j).re) * (∏ j, ‖A j‖) * ‖ψ‖ :=
    h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le) (norm_nonneg _))
  calc ‖osTubePerp D m A φ ψ z‖
      = ‖⟪Cx.ofReal φ, chain (osGen D) m (fun j ↦ Cx.map (osPerpL D * A j)) z
          (Cx.ofReal ψ)⟫_ℂ‖ := rfl
    _ ≤ ‖Cx.ofReal φ‖ *
          ‖chain (osGen D) m (fun j ↦ Cx.map (osPerpL D * A j)) z (Cx.ofReal ψ)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * (Real.exp (-Δ * ∑ j, (z j).re) * (∏ j, ‖A j‖) * ‖ψ‖) := by
        rw [Cx.norm_ofReal]
        exact mul_le_mul_of_nonneg_left hchain (norm_nonneg _)
    _ = ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) * Real.exp (-Δ * ∑ j, (z j).re) := by ring

/-- **The multi-point clause of the tree's Wightman predicate, for the derived function.**
`ClayYangMillsDefs.SatisfiesWightmanW0ToW5WithPoincare` states, for every `m`, continuity on the
closed tube, holomorphy in each variable separately and the decay `e^{-Δ ∑ Re z_j}` for the
series `wightmanMultiTube`. The same three statements hold for the connected tube function
`osTubePerp D m A φ ψ`: the first two with no hypothesis, the third as soon as the semigroup
contracts the complement of the vacuum at the rate `Δ`. -/
theorem osTubePerp_wightman_clauses (D : OSData E) {Δ : ℝ}
    (hgap : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, ⟪osVacuum D, ψ⟫_ℝ = 0 →
      ‖osSemigroup D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖)
    (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    ContinuousOn (osTubePerp D m A φ ψ) {z : Fin m → ℂ | ∀ j : Fin m, 0 ≤ (z j).re} ∧
    (∀ (j₀ : Fin m) (z₀ : Fin m → ℂ), (∀ j : Fin m, 0 ≤ (z₀ j).re) →
      DifferentiableOn ℂ (fun ζ : ℂ ↦ osTubePerp D m A φ ψ (Function.update z₀ j₀ ζ))
        {ζ : ℂ | 0 < ζ.re}) ∧
    (∀ {z : Fin m → ℂ}, (∀ j : Fin m, 0 ≤ (z j).re) →
      ‖osTubePerp D m A φ ψ z‖ ≤
        ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) * Real.exp (-Δ * ∑ j : Fin m, (z j).re)) :=
  ⟨continuousOn_osTubePerp D m A φ ψ,
    fun j₀ z₀ _ ↦ differentiableOn_osTube_update D m (fun j ↦ osPerpL D * A j) φ ψ j₀ z₀,
    fun {z} hz ↦ norm_osTubePerp_le_of_gap D hgap m A φ ψ hz⟩

/-- The same for a `EuclideanDatum` with the mass gap `Δ` of `MassGapChain`. -/
theorem osTubePerp_wightman_clauses_of_hasMassGap (𝔇 : EuclideanDatum) {Δ : ℝ}
    (h : 𝔇.HasMassGap Δ) (m : ℕ)
    (A : Fin m → (OSHilbert 𝔇.toOSData →L[ℝ] OSHilbert 𝔇.toOSData))
    (φ ψ : OSHilbert 𝔇.toOSData) :
    ContinuousOn (osTubePerp 𝔇.toOSData m A φ ψ)
      {z : Fin m → ℂ | ∀ j : Fin m, 0 ≤ (z j).re} ∧
    (∀ (j₀ : Fin m) (z₀ : Fin m → ℂ), (∀ j : Fin m, 0 ≤ (z₀ j).re) →
      DifferentiableOn ℂ
        (fun ζ : ℂ ↦ osTubePerp 𝔇.toOSData m A φ ψ (Function.update z₀ j₀ ζ))
        {ζ : ℂ | 0 < ζ.re}) ∧
    (∀ {z : Fin m → ℂ}, (∀ j : Fin m, 0 ≤ (z j).re) →
      ‖osTubePerp 𝔇.toOSData m A φ ψ z‖ ≤
        ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) * Real.exp (-Δ * ∑ j : Fin m, (z j).re)) :=
  osTubePerp_wightman_clauses 𝔇.toOSData (fun {t} ht ψ hψ ↦ (h.2.1 ht ψ hψ).1) m A φ ψ

end OSClustering

section Control

open Aperanton.LatticeGaugeModel4D

/-- **THE CONTROL of the multi-point clause**: it holds on the two-state datum with `Δ = 1`, for
every number of times, every operators and every pair of vectors. -/
theorem twoState_osTubePerp_clauses (m : ℕ)
    (A : Fin m → (OSHilbert twoStateMassiveOSData →L[ℝ] OSHilbert twoStateMassiveOSData))
    (φ ψ : OSHilbert twoStateMassiveOSData) :
    ContinuousOn (osTubePerp twoStateMassiveOSData m A φ ψ)
      {z : Fin m → ℂ | ∀ j : Fin m, 0 ≤ (z j).re} ∧
    (∀ (j₀ : Fin m) (z₀ : Fin m → ℂ), (∀ j : Fin m, 0 ≤ (z₀ j).re) →
      DifferentiableOn ℂ
        (fun ζ : ℂ ↦ osTubePerp twoStateMassiveOSData m A φ ψ (Function.update z₀ j₀ ζ))
        {ζ : ℂ | 0 < ζ.re}) ∧
    (∀ {z : Fin m → ℂ}, (∀ j : Fin m, 0 ≤ (z j).re) →
      ‖osTubePerp twoStateMassiveOSData m A φ ψ z‖ ≤
        ‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖) * Real.exp (-(1 : ℝ) * ∑ j : Fin m, (z j).re)) :=
  osTubePerp_wightman_clauses twoStateMassiveOSData (Δ := 1)
    (fun {t} ht ψ hψ ↦ twoState_gap ht ψ hψ) m A φ ψ

/-- The projection fixes the excited vector of the two-state datum. -/
theorem twoState_osPerpL_excited :
    osPerpL twoStateMassiveOSData twoStateExcited = twoStateExcited := by
  rw [osPerpL_apply]
  show twoStateExcited -
      ⟪osVacuum twoStateMassiveOSData, twoStateExcited⟫_ℝ • osVacuum twoStateMassiveOSData =
    twoStateExcited
  rw [twoState_vacuum_excited_inner, zero_smul, sub_zero]

/-- With one time and the identity operator, the connected tube function of the excited vector
is `e^{-z}`. -/
theorem twoState_osTubePerp_one (z : Fin 1 → ℂ) (hz : 0 ≤ (z 0).re) :
    osTubePerp twoStateMassiveOSData 1 (fun _ ↦ 1) twoStateExcited twoStateExcited z =
      Complex.exp (-(z 0)) := by
  show ⟪Cx.ofReal twoStateExcited,
    osEvolve twoStateMassiveOSData (z 0)
      (Cx.map (osPerpL twoStateMassiveOSData * 1) (Cx.ofReal twoStateExcited))⟫_ℂ = _
  rw [Cx.map_ofReal, mul_one, twoState_osPerpL_excited, twoState_osEvolve hz, inner_smul_right,
    Cx.inner_ofReal, real_inner_self_eq_norm_sq, twoStateExcited_norm]
  norm_num

/-- **The decay bound is attained** on the two-state datum with one time. -/
theorem twoState_osTubePerp_bound_attained (z : Fin 1 → ℂ) (hz : 0 ≤ (z 0).re) :
    ‖osTubePerp twoStateMassiveOSData 1 (fun _ ↦ 1) twoStateExcited twoStateExcited z‖ =
      ‖twoStateExcited‖ * ((∏ j : Fin 1, ‖(1 : OSHilbert twoStateMassiveOSData →L[ℝ]
        OSHilbert twoStateMassiveOSData)‖) * ‖twoStateExcited‖) *
        Real.exp (-(1 : ℝ) * ∑ j : Fin 1, (z j).re) := by
  have hne : Nontrivial (OSHilbert twoStateMassiveOSData) :=
    ⟨⟨twoStateExcited, 0, fun h ↦ by
      have h1 := twoStateExcited_norm
      rw [h, norm_zero] at h1
      exact zero_ne_one h1⟩⟩
  rw [twoState_osTubePerp_one z hz, Complex.norm_exp, twoStateExcited_norm,
    Fin.prod_univ_one, Fin.sum_univ_one, norm_one]
  simp

end Control

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.norm_chain_le_of_decay
#print axioms Aperanton.OSRealTime.differentiableOn_chain_update
#print axioms Aperanton.OSRealTime.osPerpL_apply
#print axioms Aperanton.OSRealTime.osPerpL_orth
#print axioms Aperanton.OSRealTime.norm_osPerpL_le
#print axioms Aperanton.OSRealTime.osMultiStepPerpChain_eq
#print axioms Aperanton.OSRealTime.inner_osVacuumC_map_perp
#print axioms Aperanton.OSRealTime.norm_osEvolve_apply_le_of_gap_closed
#print axioms Aperanton.OSRealTime.osTubePerp_ofReal
#print axioms Aperanton.OSRealTime.continuousOn_osTubePerp
#print axioms Aperanton.OSRealTime.differentiableOn_osTubePerp
#print axioms Aperanton.OSRealTime.differentiableOn_osTube_update
#print axioms Aperanton.OSRealTime.norm_osTubePerp_le_of_gap
#print axioms Aperanton.OSRealTime.osTubePerp_wightman_clauses
#print axioms Aperanton.OSRealTime.osTubePerp_wightman_clauses_of_hasMassGap
#print axioms Aperanton.OSRealTime.twoState_osTubePerp_clauses
#print axioms Aperanton.OSRealTime.twoState_osPerpL_excited
#print axioms Aperanton.OSRealTime.twoState_osTubePerp_one
#print axioms Aperanton.OSRealTime.twoState_osTubePerp_bound_attained
