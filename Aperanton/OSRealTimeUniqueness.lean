/-
  Aperanton/OSRealTimeUniqueness.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    seventh module: the real-time two-point function is determined by the Euclidean one.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-VI-THE-UNIQUENESS-OF-THE-CONTINUATION.md`.

  What is built on `Aperanton/OSRealTimeEigenvectors.lean`:
    1. `osTwoPoint_unique`, `osTwoPoint_unique_closed`, `osRealTime_twoPoint_unique`: a function
       holomorphic on `Re z > 0` and continuous on `Re z ≥ 0` that is the Euclidean two-point
       function `⟪φ, T(t) φ⟫` at every real `t > 0` IS `osTwoPoint D φ` on the closed half plane;
       on the imaginary axis it is `⟪φ, U(t) φ⟫`. The continuation is unique: the real-time
       two-point function is determined by the Euclidean one;
    2. `wightmanTwoPoint_eq_osTwoPoint_iff`: THE CRITERION for the tree's series. Under the
       hypotheses of the tree's own theorems on `wightmanTwoPoint c E`, the series is the
       two-point function of `φ` on the closed half plane if and only if it is the Euclidean
       two-point function of `φ` at every positive time. No eigenvector is asked;
    3. `inner_osVacuumC_osEvolve`, `osTube_vacuum_first`, `osWightman_vacuum_first`: in the
       vacuum the multi-time functions do not depend on the first time;
    4. THE CONTROL on `LatticeGaugeModel4D.twoStateMassiveOSData`: the semigroup contracts the
       complement of the vacuum at the rate `1/2` (`twoState_gap_half`); the series with the
       weights of the two channels and the energies `n/2` satisfies the hypotheses of the
       tree's four theorems (`twoState_halfSeries_hyp`), hence its four two-point clauses
       (`twoState_halfSeries_clauses`); it is `1 + e^{-z/2}` (`twoState_halfSeries_value`); and
       it is NOT the two-point function of `Ω + [(0, 1)]`, which is `1 + e^{-z}`
       (`twoState_halfSeries_ne`, `twoState_halfSeries_not_euclidean`).

  Scope (Law 51). Classical, `W = 0`; the claim is the build and the control. Nothing here
  concerns the space directions.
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

section Uniqueness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Uniqueness on the open half plane.** A function holomorphic on `Re z > 0` that is the
Euclidean two-point function of `φ` at every real `t > 0` is `osTwoPoint D φ` there. -/
theorem osTwoPoint_unique (D : OSData E) (φ : OSHilbert D) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hEucl : ∀ t : ℝ, 0 < t → F (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ))
    {z : ℂ} (hz : 0 < z.re) : F z = osTwoPoint D φ z :=
  eq_of_eq_ofReal_of_differentiableOn hF (differentiableOn_osTwoPoint D φ)
    (fun t ht ↦ by rw [hEucl t ht, osTwoPoint_ofReal D φ ht]) hz

/-- **Uniqueness on the closed half plane.** If moreover the function is continuous on
`Re z ≥ 0`, it is `osTwoPoint D φ` on the closed half plane. -/
theorem osTwoPoint_unique_closed (D : OSData E) (φ : OSHilbert D) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hEucl : ∀ t : ℝ, 0 < t → F (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ))
    {z : ℂ} (hz : 0 ≤ z.re) : F z = osTwoPoint D φ z := by
  have hEq : Set.EqOn F (osTwoPoint D φ) {z : ℂ | 0 < z.re} :=
    fun w hw ↦ osTwoPoint_unique D φ hF hEucl hw
  have hsub : {z : ℂ | 0 ≤ z.re} ⊆ closure {z : ℂ | 0 < z.re} :=
    (Complex.closure_setOfPred_lt_re 0).symm.subset
  have hst : {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
    Set.ofPred_subset_ofPred.mpr fun w hw ↦ le_of_lt hw
  exact hEq.of_subset_closure hFc (continuousOn_osTwoPoint D φ) hst hsub hz

/-- **The real-time two-point function is determined by the Euclidean one.** The boundary value
on the imaginary axis of any such continuation is `⟪φ, U(t) φ⟫`. -/
theorem osRealTime_twoPoint_unique (D : OSData E) (φ : OSHilbert D) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.re})
    (hEucl : ∀ t : ℝ, 0 < t → F (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ)) (t : ℝ) :
    F (Complex.I * (t : ℂ)) = ⟪Cx.ofReal φ, osRealTime D t (Cx.ofReal φ)⟫_ℂ := by
  rw [← osTwoPoint_imag]
  exact osTwoPoint_unique_closed D φ hF hFc hEucl (by simp)

/-- The tree's series is the two-point function of `φ` as soon as it is its Euclidean two-point
function at every positive time. -/
theorem wightmanTwoPoint_eq_osTwoPoint_of_euclidean (D : OSData E) (φ : OSHilbert D)
    {c En : ℕ → ℝ} {Δ : ℝ} (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hE0 : En 0 = 0)
    (hΔ : 0 < Δ) (hgap : ∀ n, 1 ≤ n → Δ ≤ En n)
    (hEucl : ∀ t : ℝ, 0 < t →
      wightmanTwoPoint c En (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ))
    {z : ℂ} (hz : 0 ≤ z.re) : wightmanTwoPoint c En z = osTwoPoint D φ z :=
  osTwoPoint_unique_closed D φ (wightman_differentiableOn_open_rhp hc hsum hE0 hΔ hgap)
    (wightman_continuousOn_closed_rhp hc hsum hE0 hΔ hgap) hEucl hz

/-- **THE CRITERION.** Under the hypotheses of the tree's theorems on the series
`wightmanTwoPoint c E`, the series is the two-point function of the vector `φ` on the closed
right half plane if and only if it is the Euclidean two-point function of `φ` at every positive
time. -/
theorem wightmanTwoPoint_eq_osTwoPoint_iff (D : OSData E) (φ : OSHilbert D)
    {c En : ℕ → ℝ} {Δ : ℝ} (hc : ∀ n, 0 ≤ c n) (hsum : Summable c) (hE0 : En 0 = 0)
    (hΔ : 0 < Δ) (hgap : ∀ n, 1 ≤ n → Δ ≤ En n) :
    (∀ z : ℂ, 0 ≤ z.re → wightmanTwoPoint c En z = osTwoPoint D φ z) ↔
      (∀ t : ℝ, 0 < t →
        wightmanTwoPoint c En (t : ℂ) = ((⟪φ, osSemigroup D t φ⟫_ℝ : ℝ) : ℂ)) :=
  ⟨fun h t ht ↦ by
      rw [h (t : ℂ) (by rw [Complex.ofReal_re]; exact ht.le), osTwoPoint_ofReal D φ ht],
    fun h z hz ↦ wightmanTwoPoint_eq_osTwoPoint_of_euclidean D φ hc hsum hE0 hΔ hgap h hz⟩

end Uniqueness

section VacuumFirstTime

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The evolution drops out against the vacuum. -/
theorem inner_osVacuumC_osEvolve (D : OSData E) {ζ : ℂ} (hζ : 0 ≤ ζ.re) (y : OSHilbertC D) :
    ⟪osVacuumC D, osEvolve D ζ y⟫_ℂ = ⟪osVacuumC D, y⟫_ℂ := by
  have hΩc : osEvolve D (conj ζ) (osVacuumC D) = osVacuumC D :=
    osEvolve_vacuum D (by rw [Complex.conj_re]; exact hζ)
  have hadj : ⟪osVacuumC D, osEvolve D ζ y⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (osEvolve D ζ) (osVacuumC D), y⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (osEvolve D ζ) y (osVacuumC D)).symm
  rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, osEvolve_star D hζ, hΩc]

/-- **In the vacuum the multi-time function does not depend on the first time**, on the closed
right half plane. -/
theorem osTube_vacuum_first (D : OSData E) (m : ℕ)
    (A : Fin (m + 1) → (OSHilbert D →L[ℝ] OSHilbert D)) (ψ : OSHilbert D)
    {z : Fin (m + 1) → ℂ} (hz : 0 ≤ (z 0).re) {w : ℂ} (hw : 0 ≤ w.re) :
    osTube D (m + 1) A (osVacuum D) ψ (Function.update z 0 w) =
      osTube D (m + 1) A (osVacuum D) ψ z := by
  have key : ∀ u : Fin (m + 1) → ℂ, 0 ≤ (u 0).re →
      osTube D (m + 1) A (osVacuum D) ψ u =
        ⟪osVacuumC D, Cx.map (A 0) (chain (osGen D) m (fun j ↦ Cx.map (A j.succ))
          (fun j ↦ u j.succ) (Cx.ofReal ψ))⟫_ℂ := by
    intro u hu
    show ⟪osVacuumC D, osEvolve D (u 0) (Cx.map (A 0) (chain (osGen D) m
      (fun j ↦ Cx.map (A j.succ)) (fun j ↦ u j.succ) (Cx.ofReal ψ)))⟫_ℂ = _
    exact inner_osVacuumC_osEvolve D hu _
  have htail : (fun j : Fin m ↦ Function.update z 0 w j.succ) = fun j ↦ z j.succ :=
    funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _
  rw [key z hz, key (Function.update z 0 w) (by rw [Function.update_self]; exact hw), htail]

/-- The same at real times: the vacuum real-time function does not depend on the first time. -/
theorem osWightman_vacuum_first (D : OSData E) (m : ℕ)
    (A : Fin (m + 1) → (OSHilbert D →L[ℝ] OSHilbert D)) (ψ : OSHilbert D)
    (t : Fin (m + 1) → ℝ) (s : ℝ) :
    osWightman D (m + 1) A (osVacuum D) ψ (Function.update t 0 s) =
      osWightman D (m + 1) A (osVacuum D) ψ t := by
  have h := osTube_vacuum_first D m A ψ (z := fun j ↦ (⟨0, t j⟩ : ℂ)) le_rfl
    (w := (⟨0, s⟩ : ℂ)) le_rfl
  have hupd : (fun j : Fin (m + 1) ↦ (⟨0, Function.update t 0 s j⟩ : ℂ)) =
      Function.update (fun j ↦ (⟨0, t j⟩ : ℂ)) 0 ⟨0, s⟩ := by
    funext j
    by_cases hj : j = 0
    · rw [hj, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  show osTube D (m + 1) A (osVacuum D) ψ (fun j ↦ (⟨0, Function.update t 0 s j⟩ : ℂ)) =
    osTube D (m + 1) A (osVacuum D) ψ (fun j ↦ (⟨0, t j⟩ : ℂ))
  rw [hupd]
  exact h

end VacuumFirstTime

section Control

open Aperanton.LatticeGaugeModel4D

/-- The two-state datum contracts the complement of the vacuum at the rate `1/2` as well: a
valid gap that is not the energy of the excited vector. -/
theorem twoState_gap_half {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert twoStateMassiveOSData)
    (hψ : ⟪osVacuum twoStateMassiveOSData, ψ⟫_ℝ = 0) :
    ‖osSemigroup twoStateMassiveOSData t ψ‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) * ‖ψ‖ := by
  have h := twoState_gap ht ψ hψ
  have hexp : Real.exp (-(1 : ℝ) * t) ≤ Real.exp (-(1 / 2 : ℝ) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact h.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- The weights of the two channels. -/
def twoStateWeight (n : ℕ) : ℝ := ‖twoStateChannel n‖ ^ 2

/-- The energies `n/2`: the recipe `n · Δ` with the valid gap `Δ = 1/2`. -/
def twoStateHalfEnergy (n : ℕ) : ℝ := (n : ℝ) / 2

theorem twoStateWeight_of_two_le (n : ℕ) (hn : n ∉ Finset.range 2) : twoStateWeight n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
    have hn' := Finset.mem_range.not.mp hn
    omega⟩
  show ‖(0 : OSHilbert twoStateMassiveOSData)‖ ^ 2 = 0
  rw [norm_zero]
  norm_num

/-- The series with the weights of the two channels and the energies `n/2` satisfies the
hypotheses of the tree's theorems on `wightmanTwoPoint`, with `Δ = 1/2`. -/
theorem twoState_halfSeries_hyp :
    (∀ n, 0 ≤ twoStateWeight n) ∧ Summable twoStateWeight ∧ twoStateHalfEnergy 0 = 0 ∧
      (0 : ℝ) < 1 / 2 ∧ ∀ n, 1 ≤ n → (1 / 2 : ℝ) ≤ twoStateHalfEnergy n := by
  refine ⟨fun n ↦ sq_nonneg _, summable_of_ne_finset_zero twoStateWeight_of_two_le, ?_, by norm_num,
    fun n hn ↦ ?_⟩
  · show ((0 : ℕ) : ℝ) / 2 = 0
    norm_num
  · show (1 / 2 : ℝ) ≤ (n : ℝ) / 2
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith

/-- Hence, by the tree's own theorems, the four two-point clauses hold for this series with
`Δ = 1/2`. -/
theorem twoState_halfSeries_clauses :
    DifferentiableOn ℂ (wightmanTwoPoint twoStateWeight twoStateHalfEnergy) {z : ℂ | 0 < z.re} ∧
    ContinuousOn (wightmanTwoPoint twoStateWeight twoStateHalfEnergy) {z : ℂ | 0 ≤ z.re} ∧
    (∀ (m : ℕ) (s : Fin m → ℝ) (ξ : Fin m → ℂ),
      0 ≤ (∑ p : Fin m, ∑ q : Fin m, conj (ξ p) * ξ q *
        wightmanTwoPoint twoStateWeight twoStateHalfEnergy
          (Complex.I * ((s p : ℂ) - (s q : ℂ)))).re) ∧
    (∀ {z : ℂ}, 0 ≤ z.re →
      ‖wightmanTwoPoint twoStateWeight twoStateHalfEnergy z - (twoStateWeight 0 : ℂ)‖ ≤
        (∑' k : ℕ, twoStateWeight (k + 1)) * Real.exp (-(1 / 2 : ℝ) * z.re)) := by
  obtain ⟨hc, hsum, hE0, hΔ, hgap⟩ := twoState_halfSeries_hyp
  exact ⟨wightman_differentiableOn_open_rhp hc hsum hE0 hΔ hgap,
    wightman_continuousOn_closed_rhp hc hsum hE0 hΔ hgap,
    fun m s ξ ↦ (wightman_minkowski_pos_def hc hsum m s ξ).1,
    fun {z} hz ↦ wightman_tube_gap_decay hc hsum hE0 hΔ hgap hz⟩

/-- The value of the series: `1 + e^{-z/2}`. -/
theorem twoState_halfSeries_value (z : ℂ) :
    wightmanTwoPoint twoStateWeight twoStateHalfEnergy z = 1 + Complex.exp (-z * (1 / 2)) := by
  show ∑' n : ℕ, ((twoStateWeight n : ℝ) : ℂ) *
    Complex.exp (-z * ((twoStateHalfEnergy n : ℝ) : ℂ)) = _
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ by
    rw [twoStateWeight_of_two_le n hn, Complex.ofReal_zero, zero_mul])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hw0 : twoStateWeight 0 = 1 := by
    show ‖osVacuum twoStateMassiveOSData‖ ^ 2 = 1
    rw [osVacuum_norm]
    norm_num
  have hw1 : twoStateWeight 1 = 1 := by
    show ‖twoStateExcited‖ ^ 2 = 1
    rw [twoStateExcited_norm]
    norm_num
  have he0 : twoStateHalfEnergy 0 = 0 := by
    show ((0 : ℕ) : ℝ) / 2 = 0
    norm_num
  have he1 : twoStateHalfEnergy 1 = 1 / 2 := by
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2
    norm_num
  rw [hw0, hw1, he0, he1]
  norm_num

/-- **THE CONTROL: a series that passes the four clauses and is not the two-point function.** At
`z = 1` the series reads `1 + e^{-1/2}` and the two-point function of `Ω + [(0, 1)]` reads
`1 + e^{-1}`. -/
theorem twoState_halfSeries_ne :
    wightmanTwoPoint twoStateWeight twoStateHalfEnergy 1 ≠
      osTwoPoint twoStateMassiveOSData (osVacuum twoStateMassiveOSData + twoStateExcited) 1 := by
  rw [twoState_halfSeries_value, twoState_osTwoPoint (z := 1) (by norm_num)]
  intro h
  have h1 : Complex.exp (-(1 : ℂ) * (1 / 2)) = Complex.exp (-1) := add_left_cancel h
  have h2 := congrArg norm h1
  rw [Complex.norm_exp, Complex.norm_exp] at h2
  have h3 : (-(1 : ℂ) * (1 / 2)).re = (-1 : ℂ).re := Real.exp_injective h2
  norm_num at h3

/-- By the criterion, the series is not the Euclidean two-point function of `Ω + [(0, 1)]` at
every positive time. -/
theorem twoState_halfSeries_not_euclidean :
    ¬ (∀ t : ℝ, 0 < t →
      wightmanTwoPoint twoStateWeight twoStateHalfEnergy (t : ℂ) =
        ((⟪osVacuum twoStateMassiveOSData + twoStateExcited,
          osSemigroup twoStateMassiveOSData t
            (osVacuum twoStateMassiveOSData + twoStateExcited)⟫_ℝ : ℝ) : ℂ)) := fun hE ↦ by
  obtain ⟨hc, hsum, hE0, hΔ, hgap⟩ := twoState_halfSeries_hyp
  exact twoState_halfSeries_ne
    (wightmanTwoPoint_eq_osTwoPoint_of_euclidean twoStateMassiveOSData _ hc hsum hE0 hΔ hgap hE
      (z := 1) (by norm_num))

end Control

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.osTwoPoint_unique
#print axioms Aperanton.OSRealTime.osTwoPoint_unique_closed
#print axioms Aperanton.OSRealTime.osRealTime_twoPoint_unique
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_eq_osTwoPoint_of_euclidean
#print axioms Aperanton.OSRealTime.wightmanTwoPoint_eq_osTwoPoint_iff
#print axioms Aperanton.OSRealTime.inner_osVacuumC_osEvolve
#print axioms Aperanton.OSRealTime.osTube_vacuum_first
#print axioms Aperanton.OSRealTime.osWightman_vacuum_first
#print axioms Aperanton.OSRealTime.twoState_gap_half
#print axioms Aperanton.OSRealTime.twoStateWeight_of_two_le
#print axioms Aperanton.OSRealTime.twoState_halfSeries_hyp
#print axioms Aperanton.OSRealTime.twoState_halfSeries_clauses
#print axioms Aperanton.OSRealTime.twoState_halfSeries_value
#print axioms Aperanton.OSRealTime.twoState_halfSeries_ne
#print axioms Aperanton.OSRealTime.twoState_halfSeries_not_euclidean
