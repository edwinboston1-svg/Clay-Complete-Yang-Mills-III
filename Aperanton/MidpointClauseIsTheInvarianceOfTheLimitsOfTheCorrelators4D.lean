/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MidpointClauseIsInvarianceOfTheCorrelatorsAtALogarithmicResolution4D

/-!
# The midpoint clause is the invariance of the limits of the correlators

Namespace `Aperanton.MidpointClauseFromTheLimits4D`.

The module before (`kernelClause_iff_resolutionInvariance`) turns the midpoint clause of the
second premise, at one number `k` of points, into a statement on the `k`-point functions at every
rung. Here, for functions with a bound and a common modulus on the shells, it becomes a statement
on their limits alone: every limit along a subsequence of the rungs is invariant under `O(4)`.

* `CellLimit a S φ G`: `G` IS A LIMIT of the functions `S m` of `k` cells along `φ`: for every
  configuration `x` of pairwise distinct points and all cells `n j` whose midpoints at the
  spacing `a (φ j)` tend to `x`, `S (φ j) (n j)` tends to `G x`.
* `ShellBound a S`: on every shell `|S m| ≤ C`, eventually in the rung. `ShellModulus a S`: on
  every shell, for every `ε > 0` there is `η > 0` with, eventually in the rung, `S m` at two
  tuples of cells within `ε` if their midpoints are within `η`.
* `exists_cellLimit_subseq`: THE EXTRACTION. With a bound and a modulus on the shells every
  subsequence of the rungs has a further one along which there is a limit.
* `CellLimit.continuousAt`: with the modulus, a limit is continuous at every configuration of
  pairwise distinct points.
* `InvariantLimits a S`: every limit is invariant under `O(4)`.
* `resolutionInvariance_iff_invariantLimits` and `kernelClause_iff_invariantLimits`: THE STATEMENT
  at one number of points: with a bound and a modulus on the shells, the clause holds if and only
  if every limit is invariant.
* `shellBound_rungCorr_of_offDiag_bound`: the bound on the shells FROM the bound of the `k`-point
  functions off the diagonal in the form in which the library derives it from the moment clause.
* `kernelClause_rungCorr_iff_invariantLimits` and `testFreeOffDiagMidpoint_iff_invariantLimits`:
  the same for Wilson's correlators along any schedule, at one `k` and at every `k ≥ 2`.

FROM WHICH HYPOTHESES: the bound and the common modulus on the shells, and the invariance of the
limits; no coupling is asked to be large or small.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no constant enters: the resolution is
`resol a 1`, the inverse of `1 + |log a|`, and the kernel is bounded with the power `4` of the
logarithm (`p = 0`, `q = 1` in the module before).

THE CONTROLS: the invariance of the limits is necessary (`invariantLimits_of_resolutionInvariance`
asks neither the bound nor the modulus); functions `S m` that take one value satisfy all four
statements; a limit that is not a function of the distances for `k = 2` refuses the clause.

THE FIELD IT WORKS TOWARDS: the second conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626) and
of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the premise `h2A` of the end theorems.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology Set

namespace Aperanton.MidpointClauseFromTheLimits4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.OneRotationDistribution4D
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
  (injective_o4EquivN)
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MidpointClauseAtALogarithmicResolution4D

noncomputable section

variable {k : ℕ}

/-! ## Section 1. Configurations of pairwise distinct points and the shells -/

theorem injective_of_mem_offDiagShell4D {δ : ℝ} (hδ : 0 < δ) {x : SpacetimeN k}
    (hx : x ∈ offDiagShell4D k δ) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := hx i j hne
  rw [hij, sub_self, euclidNormSq4_zero] at h
  exact absurd h (not_le.mpr (pow_pos hδ 2))

/-- A configuration of pairwise distinct points lies on a shell. -/
theorem exists_shell_of_injective {x : SpacetimeN k} (hx : Function.Injective x) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ x ∈ offDiagShell4D k δ ∧
      ∀ i, euclidNormSq4 (x i) ≤ R ^ 2 := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j : Fin k, i ≠ j →
      δ ^ 2 ≤ euclidNormSq4 (x i - x j) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · have hpos : 0 < euclidNormSq4 (x i - x j) :=
        lt_of_le_of_ne (euclidNormSq4_nonneg _) fun h0 ↦
          hij (hx (sub_eq_zero.mp ((euclidNormSq4_eq_zero_iff _).mp h0.symm)))
      have ht : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [zero_pow two_ne_zero] at h1
      filter_upwards [ht.eventually (gt_mem_nhds hpos)] with δ h _
      exact h.le
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨δ, 2 * ‖x‖ + 1, h2, by positivity, h1, fun i ↦ ?_⟩
  have h3 := euclidNormSq4_le_of_norm_le (norm_le_pi_norm x i)
  nlinarith [norm_nonneg x]

theorem euclidNormSq4_o4EquivN_le {R : ℝ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    {x : SpacetimeN k} (hx : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2) (i : Fin k) :
    euclidNormSq4 (o4EquivN k Q x i) ≤ R ^ 2 :=
  (euclidNormSq4_o4Equiv4 Q (x i)).trans_le (hx i)

theorem onShell_of_near {a δ R ρ : ℝ} (hR : 0 < R) {x : SpacetimeN k}
    (hx : x ∈ offDiagShell4D k δ) (hxR : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2)
    {n : Fin k → Fin 4 → ℤ} (h : ‖gridMidpointN a k n - x‖ ≤ ρ) (h1 : 8 * ρ ≤ δ)
    (h2 : 2 * ρ ≤ 1) : OnShell a (δ / 2) (R + 1) n :=
  ⟨mem_offDiagShell4D_half_of_near ((norm_nonneg _).trans h) h1 hx h,
    fun i ↦ euclidNormSq4_le_of_near hR ((norm_nonneg _).trans h) h2 hxR h i⟩

/-! ## Section 2. Cells whose midpoints tend to a configuration -/

/-- The midpoints of the cells of a configuration tend to it. -/
theorem tendsto_midpoint_cell {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (x : SpacetimeN k) :
    Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k x)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j ↦ a (φ j) / 2) atTop (𝓝 0) := by
    have h := (ha0.comp hφ).div_const 2
    rwa [zero_div] at h
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_midpoint_cell_sub_le (ha (φ j)) x) h1

theorem eventually_onShell_of_tendsto {a : ℕ → ℝ} {φ : ℕ → ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (hR : 0 < R) {x : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ)
    (hxR : ∀ i, euclidNormSq4 (x i) ≤ R ^ 2) {n : ℕ → Fin k → Fin 4 → ℤ}
    (hn : Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (n j)) atTop (𝓝 x)) :
    ∀ᶠ j in atTop, OnShell (a (φ j)) (δ / 2) (R + 1) (n j) := by
  have hρ : 0 < min (δ / 8) (1 / 2) := lt_min (by positivity) (by norm_num)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hn).eventually (gt_mem_nhds hρ)]
    with j hj
  have h1 := min_le_left (δ / 8) (1 / 2)
  have h2 := min_le_right (δ / 8) (1 / 2)
  exact onShell_of_near hR hx hxR hj.le (by linarith) (by linarith)

theorem eventually_mul_le_resol {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) (c : ℝ) (q : ℕ) :
    ∀ᶠ m in atTop, c * a m ≤ resol (a m) q := by
  filter_upwards [eventually_le_resol ha ha0 (q + 1),
    (tendsto_logBase ha ha0).eventually (eventually_ge_atTop c)] with m h1 h2
  have hx : 0 < 1 + |Real.log (a m)| := lt_of_lt_of_le one_pos (one_le_logBase _)
  have e : (1 + |Real.log (a m)|) * resol (a m) (q + 1) = resol (a m) q := by
    unfold resol
    rw [pow_succ]
    field_simp
  calc c * a m ≤ (1 + |Real.log (a m)|) * resol (a m) (q + 1) :=
        mul_le_mul h2 h1 (ha m).le hx.le
    _ = _ := e

/-! ## Section 3. The bound, the modulus and the limits -/

/-- **THE BOUND ON THE SHELLS.** -/
def ShellBound (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → 0 < R → ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ n : Fin k → Fin 4 → ℤ, OnShell (a m) δ R n → |S m n| ≤ C

/-- **THE COMMON MODULUS ON THE SHELLS.** -/
def ShellModulus (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ {δ R : ℝ}, 0 < δ → 0 < R → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
    ∀ n n' : Fin k → Fin 4 → ℤ, OnShell (a m) δ R n → OnShell (a m) δ R n' →
      ‖gridMidpointN (a m) k n' - gridMidpointN (a m) k n‖ ≤ η → |S m n - S m n'| ≤ ε

/-- **A LIMIT ALONG `φ`**: at every configuration of pairwise distinct points, along all cells
    whose midpoints tend to it. -/
def CellLimit (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) (φ : ℕ → ℕ)
    (G : SpacetimeN k → ℝ) : Prop :=
  ∀ x : SpacetimeN k, Function.Injective x → ∀ n : ℕ → Fin k → Fin 4 → ℤ,
    Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (n j)) atTop (𝓝 x) →
      Tendsto (fun j ↦ S (φ j) (n j)) atTop (𝓝 (G x))

theorem cauchySeq_of_eventually_near {v : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ᶠ j in atTop, |v j - c| ≤ ε) : CauchySeq v := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := abs_le.mp (hN m hm)
  have h2 := abs_le.mp (hN n hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **THE EXTRACTION.** With a bound and a common modulus on the shells, every subsequence of the
    rungs has a further subsequence along which there is a limit. -/
theorem exists_cellLimit_subseq {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hb : ShellBound a S)
    (hmod : ShellModulus a S) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ G : SpacetimeN k → ℝ,
      CellLimit a S (fun j ↦ φ (χ j)) G := by
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
      (Function.Injective (TopologicalSpace.denseSeq (SpacetimeN k) i) → ∀ᶠ m in atTop,
        |S m (cellIdx (a m) k (TopologicalSpace.denseSeq (SpacetimeN k) i))| ≤ C) := by
    intro i
    by_cases hi : Function.Injective (TopologicalSpace.denseSeq (SpacetimeN k) i)
    · obtain ⟨δ, R, hδ, hR, hx, hxR⟩ := exists_shell_of_injective hi
      obtain ⟨C, hC⟩ := hb (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
      refine ⟨max C 0, le_max_right _ _, fun _ ↦ ?_⟩
      filter_upwards [hC, eventually_onShell_of_tendsto (φ := fun j ↦ j) hδ hR hx hxR
        (tendsto_midpoint_cell ha ha0 tendsto_id _)] with m h1 h2
      exact (h1 _ h2).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h ↦ absurd h hi⟩
  choose C hC0 hCb using hC
  have hmem : ∀ j, (fun i ↦ max (-C i) (min (C i) (S (φ j) (cellIdx (a (φ j)) k
      (TopologicalSpace.denseSeq (SpacetimeN k) i))))) ∈
      Set.pi univ fun i ↦ Icc (-C i) (C i) := fun j i _ ↦
    ⟨le_max_left _ _, max_le (by linarith [hC0 i]) (min_le_left _ _)⟩
  obtain ⟨ℓ, _, χ, hχ, hlim⟩ :=
    (isCompact_univ_pi fun i : ℕ ↦ isCompact_Icc (a := -C i) (b := C i)).tendsto_subseq hmem
  have hψ : Tendsto (fun j ↦ φ (χ j)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have hD : ∀ i, Function.Injective (TopologicalSpace.denseSeq (SpacetimeN k) i) →
      Tendsto (fun j ↦ S (φ (χ j)) (cellIdx (a (φ (χ j))) k
        (TopologicalSpace.denseSeq (SpacetimeN k) i))) atTop (𝓝 (ℓ i)) := by
    intro i hi
    refine (tendsto_pi_nhds.mp hlim i).congr' ?_
    filter_upwards [hψ.eventually (hCb i hi)] with j hj
    have h1 := abs_le.mp hj
    change max (-C i) (min (C i) (S (φ (χ j)) (cellIdx (a (φ (χ j))) k
      (TopologicalSpace.denseSeq (SpacetimeN k) i)))) = _
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hcau : ∀ x : SpacetimeN k, Function.Injective x →
      CauchySeq fun j ↦ S (φ (χ j)) (cellIdx (a (φ (χ j))) k x) := by
    intro x hx
    obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
    refine cauchySeq_of_eventually_near fun ε hε ↦ ?_
    obtain ⟨η, hη, hm⟩ := hmod (half_pos hδ) (by linarith : (0 : ℝ) < R + 1) (ε / 2)
      (half_pos hε)
    have hρ : 0 < min (min (δ / 16) (1 / 4)) (η / 2) :=
      lt_min (lt_min (by positivity) (by norm_num)) (half_pos hη)
    have r1 : min (min (δ / 16) (1 / 4)) (η / 2) ≤ δ / 16 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have r2 : min (min (δ / 16) (1 / 4)) (η / 2) ≤ 1 / 4 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have r3 : min (min (δ / 16) (1 / 4)) (η / 2) ≤ η / 2 := min_le_right _ _
    obtain ⟨i, hi⟩ :=
      (TopologicalSpace.denseRange_denseSeq (SpacetimeN k)).exists_dist_lt x hρ
    rw [dist_comm, dist_eq_norm] at hi
    have hinj : Function.Injective (TopologicalSpace.denseSeq (SpacetimeN k) i) :=
      injective_of_mem_offDiagShell4D (half_pos hδ)
        (mem_offDiagShell4D_half_of_near (norm_nonneg _) (by linarith) hxδ le_rfl)
    refine ⟨ℓ i, ?_⟩
    filter_upwards [hψ.eventually hm, (ha0.comp hψ).eventually (gt_mem_nhds hρ),
      (tendsto_iff_norm_sub_tendsto_zero.mp (hD i hinj)).eventually
        (gt_mem_nhds (half_pos hε))] with j hj haj hlj
    have haj' : a (φ (χ j)) < min (min (δ / 16) (1 / 4)) (η / 2) := haj
    have t1 := norm_midpoint_cell_sub_le (ha (φ (χ j))) x
    have t2 := norm_midpoint_cell_sub_le (ha (φ (χ j)))
      (TopologicalSpace.denseSeq (SpacetimeN k) i)
    have t3 : ‖gridMidpointN (a (φ (χ j))) k (cellIdx (a (φ (χ j))) k
        (TopologicalSpace.denseSeq (SpacetimeN k) i)) - x‖ ≤
        a (φ (χ j)) / 2 + ‖TopologicalSpace.denseSeq (SpacetimeN k) i - x‖ := by
      rw [← sub_add_sub_cancel _ (TopologicalSpace.denseSeq (SpacetimeN k) i) x]
      exact (norm_add_le _ _).trans (add_le_add t2 le_rfl)
    have t4 : ‖gridMidpointN (a (φ (χ j))) k (cellIdx (a (φ (χ j))) k
        (TopologicalSpace.denseSeq (SpacetimeN k) i)) -
        gridMidpointN (a (φ (χ j))) k (cellIdx (a (φ (χ j))) k x)‖ ≤ η := by
      rw [← sub_add_sub_cancel _ x _]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev x]
      linarith
    have g1 := hj _ _ (onShell_of_near hR hxδ hxR t1 (by linarith) (by linarith))
      (onShell_of_near hR hxδ hxR t3 (by linarith) (by linarith)) t4
    rw [Real.norm_eq_abs] at hlj
    have g2 := abs_le.mp g1
    have g3 := abs_le.mp hlj.le
    rw [abs_le]
    constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]
  choose! G hG using fun (x : SpacetimeN k) (hx : Function.Injective x) ↦
    cauchySeq_tendsto_of_complete (hcau x hx)
  refine ⟨χ, hχ, G, fun x hx n hn ↦ ?_⟩
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  have hcell := tendsto_midpoint_cell ha ha0 hψ x
  have hsub : Tendsto (fun j ↦ S (φ (χ j)) (n j) -
      S (φ (χ j)) (cellIdx (a (φ (χ j))) k x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hm⟩ := hmod (half_pos hδ) (by linarith : (0 : ℝ) < R + 1) (ε / 2)
      (half_pos hε)
    have hd : Tendsto (fun j ↦ ‖gridMidpointN (a (φ (χ j))) k (cellIdx (a (φ (χ j))) k x) -
        gridMidpointN (a (φ (χ j))) k (n j)‖) atTop (𝓝 0) := by
      have h := (hcell.sub hn).norm
      rwa [sub_self, norm_zero] at h
    filter_upwards [hψ.eventually hm, eventually_onShell_of_tendsto hδ hR hxδ hxR hn,
      eventually_onShell_of_tendsto hδ hR hxδ hxR hcell,
      hd.eventually (gt_mem_nhds hη)] with j h1 h2 h3 h4
    rw [Real.dist_eq, sub_zero]
    exact (h1 _ _ h2 h3 h4.le).trans_lt (half_lt_self hε)
  have h := hsub.add (hG x hx)
  rw [zero_add] at h
  exact h.congr fun j ↦ sub_add_cancel _ _

/-- With the modulus, a limit is continuous at every configuration of pairwise distinct
    points. -/
theorem CellLimit.continuousAt {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (ha0 : Tendsto a atTop (𝓝 0))
    {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hmod : ShellModulus a S) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {G : SpacetimeN k → ℝ} (hG : CellLimit a S φ G)
    {x : SpacetimeN k} (hx : Function.Injective x) : ContinuousAt G x := by
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hm⟩ := hmod (half_pos hδ) (by linarith : (0 : ℝ) < R + 1) (ε / 2)
    (half_pos hε)
  refine ⟨min (min (δ / 16) (1 / 4)) (η / 2),
    lt_min (lt_min (by positivity) (by norm_num)) (half_pos hη), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have r1 : ‖y - x‖ < δ / 16 :=
    hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : ‖y - x‖ < 1 / 4 := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : ‖y - x‖ < η / 2 := hy.trans_le (min_le_right _ _)
  have hyi : Function.Injective y := injective_of_mem_offDiagShell4D (half_pos hδ)
    (mem_offDiagShell4D_half_of_near (norm_nonneg _) (by linarith) hxδ le_rfl)
  have hcx := tendsto_midpoint_cell ha ha0 hφ x
  have hcy := tendsto_midpoint_cell ha ha0 hφ y
  have hdx := tendsto_iff_norm_sub_tendsto_zero.mp hcx
  have hdy := tendsto_iff_norm_sub_tendsto_zero.mp hcy
  have hρ : 0 < min (min (δ / 16) (1 / 4)) (η / 4) :=
    lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have q1 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ δ / 16 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have q2 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ 1 / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have q3 : min (min (δ / 16) (1 / 4)) (η / 4) ≤ η / 4 := min_le_right _ _
  have hle : |G y - G x| ≤ ε / 2 := by
    refine le_of_tendsto ((hG y hyi _ hcy).sub (hG x hx _ hcx)).abs ?_
    filter_upwards [hφ.eventually hm, hdx.eventually (gt_mem_nhds hρ),
      hdy.eventually (gt_mem_nhds hρ)] with j h1 h2 h3
    have t3 : ‖gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k y) - x‖ ≤
        ‖gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k y) - y‖ + ‖y - x‖ := by
      rw [← sub_add_sub_cancel _ y x]
      exact norm_add_le _ _
    have t4 : ‖gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k x) -
        gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k y)‖ ≤ η := by
      rw [← sub_add_sub_cancel _ x _]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev x]
      linarith
    exact h1 _ _ (onShell_of_near hR hxδ hxR t3 (by linarith) (by linarith))
      (onShell_of_near hR hxδ hxR h2.le (by linarith) (by linarith)) t4
  rw [Real.dist_eq]
  exact hle.trans_lt (half_lt_self hε)

/-! ## Section 4. The invariance of the correlators and the invariance of the limits -/

/-- **EVERY LIMIT IS INVARIANT UNDER `O(4)`.** -/
def InvariantLimits (a : ℕ → ℝ) (S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ G : SpacetimeN k → ℝ, CellLimit a S φ G →
    ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k), Function.Injective x →
      G (o4EquivN k Q x) = G x

/-- The invariance at a logarithmic resolution passes to every limit. -/
theorem invariantLimits_of_resolutionInvariance {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ}
    (H : ResolutionInvariance a S) : InvariantLimits a S := by
  intro φ hφ G hG Q x hx
  obtain ⟨δ, R, hδ, hR, hxδ, hxR⟩ := exists_shell_of_injective hx
  have hQδ := o4EquivN_mem_offDiagShell4D Q hxδ
  have hQR := euclidNormSq4_o4EquivN_le Q hxR
  obtain ⟨_, _, q, _, _, hosc⟩ := H (half_pos hδ) (by linarith : (0 : ℝ) < R + 1)
  have hφt := hφ.tendsto_atTop
  have h1 := tendsto_midpoint_cell ha ha0 hφt x
  have h2 := tendsto_midpoint_cell ha ha0 hφt (o4EquivN k Q x)
  have e3 := ((hG x hx _ h1).sub
    (hG _ (injective_of_mem_offDiagShell4D hδ hQδ) _ h2)).abs
  have hle : |G x - G (o4EquivN k Q x)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine le_of_tendsto e3 ?_
    filter_upwards [hφt.eventually (hosc ε hε),
      eventually_onShell_of_tendsto hδ hR hxδ hxR h1,
      eventually_onShell_of_tendsto hδ hR hQδ hQR h2,
      hφt.eventually (eventually_mul_le_resol ha ha0 (3 / 2) q)] with j g1 g2 g3 g4
    refine g1 _ _ Q g2 g3 (le_trans ?_ g4)
    have t1 := norm_midpoint_cell_sub_le (ha (φ j)) (o4EquivN k Q x)
    have t2 : ‖o4EquivN k Q x -
        o4EquivN k Q (gridMidpointN (a (φ j)) k (cellIdx (a (φ j)) k x))‖ ≤ a (φ j) := by
      rw [← map_sub]
      refine (norm_o4EquivN_le Q _).trans ?_
      rw [norm_sub_rev]
      linarith [norm_midpoint_cell_sub_le (ha (φ j)) x]
    rw [← sub_add_sub_cancel _ (o4EquivN k Q x) _]
    refine (norm_add_le _ _).trans ?_
    linarith
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))).symm

/-- Cells on a shell along a subsequence of the rungs: along a further subsequence their midpoints
    tend to a configuration of the shell. -/
theorem exists_subseq_midpoints {a : ℕ → ℝ} {φ : ℕ → ℕ} {δ R : ℝ} (hR : 0 < R)
    {n : ℕ → Fin k → Fin 4 → ℤ} (hn : ∀ j, OnShell (a (φ j)) δ R (n j)) :
    ∃ x ∈ offDiagShell4D k δ, ∃ θ : ℕ → ℕ, StrictMono θ ∧
      Tendsto (fun j ↦ gridMidpointN (a (φ (θ j))) k (n (θ j))) atTop (𝓝 x) := by
  have hbdd : ∀ j, gridMidpointN (a (φ j)) k (n j) ∈
      Metric.closedBall (0 : SpacetimeN k) R := fun j ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [pi_norm_le_iff_of_nonneg hR.le]
    intro μ
    have h2 : (gridMidpointN (a (φ j)) k (n j) i μ) ^ 2 ≤
        euclidNormSq4 (gridMidpointN (a (φ j)) k (n j) i) :=
      Finset.single_le_sum (f := fun ν : Fin 4 ↦ (gridMidpointN (a (φ j)) k (n j) i ν) ^ 2)
        (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ μ)
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (h2.trans ((hn j).2 i)) hR.le
  obtain ⟨x, _, θ, hθ, hx⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd
  exact ⟨x, (isClosed_offDiagShell4D k δ).mem_of_tendsto hx
    (Eventually.of_forall fun j ↦ (hn (θ j)).1), θ, hθ, hx⟩

/-- A sequence of elements of `O(4)` has a convergent subsequence. -/
theorem exists_subseq_turns (Q : ℕ → Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ (Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ) (θ : ℕ → ℕ), StrictMono θ ∧
      Tendsto (fun j ↦ Q (θ j)) atTop (𝓝 Q₀) := by
  have hfc : FirstCountableTopology (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 4 → Fin 4 → ℝ))
  have hfO : FirstCountableTopology (Matrix.orthogonalGroup (Fin 4) ℝ) :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  exact CompactSpace.tendsto_subseq Q

/-- Turned sequences: if `Q j` tends to `Q₀` and `P j` to `x`, then `Q j (P j)` tends to `Q₀ x`. -/
theorem tendsto_turned {Q : ℕ → Matrix.orthogonalGroup (Fin 4) ℝ}
    {Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ} {P : ℕ → SpacetimeN k} {x : SpacetimeN k}
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hP : Tendsto P atTop (𝓝 x)) :
    Tendsto (fun j ↦ o4EquivN k (Q j) (P j)) atTop (𝓝 (o4EquivN k Q₀ x)) := by
  have h := ((continuous_o4EquivN_eval k).tendsto (Q₀, x)).comp (hQ.prodMk_nhds hP)
  exact h

/-- Along a limit that a turn leaves as it is at `x`: the values at cells whose midpoints tend to
    `x` and at cells whose midpoints are within the resolution of the turned midpoints part by a
    difference that tends to zero. -/
theorem tendsto_abs_sub_of_cellLimit {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {G : SpacetimeN k → ℝ} (hG : CellLimit a S φ G)
    {x : SpacetimeN k} (hx : Function.Injective x)
    {Q : ℕ → Matrix.orthogonalGroup (Fin 4) ℝ} {Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (hinv : G (o4EquivN k Q₀ x) = G x)
    {n n' : ℕ → Fin k → Fin 4 → ℤ}
    (hP : Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (n j)) atTop (𝓝 x))
    (hd : ∀ j, ‖gridMidpointN (a (φ j)) k (n' j) -
      o4EquivN k (Q j) (gridMidpointN (a (φ j)) k (n j))‖ ≤ resol (a (φ j)) 1) :
    Tendsto (fun j ↦ |S (φ j) (n j) - S (φ j) (n' j)|) atTop (𝓝 0) := by
  have hQP : Tendsto (fun j ↦ o4EquivN k (Q j) (gridMidpointN (a (φ j)) k (n j))) atTop
      (𝓝 (o4EquivN k Q₀ x)) :=
    tendsto_turned hQ hP
  have h0 : Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (n' j) -
      o4EquivN k (Q j) (gridMidpointN (a (φ j)) k (n j))) atTop (𝓝 0) :=
    squeeze_zero_norm hd ((tendsto_resol_succ ha ha0 0).comp hφ)
  have hP2 : Tendsto (fun j ↦ gridMidpointN (a (φ j)) k (n' j)) atTop
      (𝓝 (o4EquivN k Q₀ x)) := by
    have h := h0.add hQP
    rw [zero_add] at h
    exact h.congr fun j ↦ sub_add_cancel _ _
  have e1 := hG x hx n hP
  have e2 := hG _ (injective_o4EquivN Q₀ hx) n' hP2
  rw [hinv] at e2
  have e3 := (e1.sub e2).abs
  rwa [sub_self, abs_zero] at e3

/-- **FROM THE LIMITS TO THE CORRELATORS.** With a bound and a common modulus on the shells, the
    invariance of every limit gives the invariance at the resolution `resol a 1`. -/
theorem resolutionInvariance_of_invariantLimits {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hb : ShellBound a S)
    (hmod : ShellModulus a S) (H : InvariantLimits a S) : ResolutionInvariance a S := by
  intro δ R hδ hR
  obtain ⟨C, hC⟩ := hb hδ hR
  refine ⟨max C 0, 0, 1, le_max_right _ _, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hC] with m h n hn
    rw [pow_zero, mul_one]
    exact (h n hn).trans (le_max_left _ _)
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hcon
  simp only [not_forall, not_le, exists_prop] at hP
  choose n n' Q hn hn' hd hgt using hP
  obtain ⟨x, hxδ, θ₁, hθ₁, hx⟩ := exists_subseq_midpoints hR hn
  obtain ⟨Q₀, θ₂, hθ₂, hQ⟩ := exists_subseq_turns fun j ↦ Q (θ₁ j)
  have hφ₂ : StrictMono fun j ↦ φ (θ₁ (θ₂ j)) := hφ.comp (hθ₁.comp hθ₂)
  obtain ⟨θ₃, hθ₃, G, hG⟩ := exists_cellLimit_subseq ha ha0 hb hmod hφ₂
  have hinj := injective_of_mem_offDiagShell4D hδ hxδ
  have hφ₃ : StrictMono fun j ↦ φ (θ₁ (θ₂ (θ₃ j))) := hφ₂.comp hθ₃
  have e := tendsto_abs_sub_of_cellLimit ha ha0 hφ₃.tendsto_atTop hG hinj
    (Q := fun j ↦ Q (θ₁ (θ₂ (θ₃ j)))) (hQ.comp hθ₃.tendsto_atTop) (H _ hφ₃ G hG Q₀ x hinj)
    (n := fun j ↦ n (θ₁ (θ₂ (θ₃ j)))) (n' := fun j ↦ n' (θ₁ (θ₂ (θ₃ j))))
    (hx.comp (hθ₂.comp hθ₃).tendsto_atTop) fun j ↦ hd (θ₁ (θ₂ (θ₃ j)))
  exact absurd (ge_of_tendsto' e fun j ↦ (hgt (θ₁ (θ₂ (θ₃ j)))).le) (not_le.mpr hε)

/-- **THE INVARIANCE OF THE CORRELATORS IS THE INVARIANCE OF THE LIMITS**, for functions of the
    cells with a bound and a common modulus on the shells. -/
theorem resolutionInvariance_iff_invariantLimits {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ} (hb : ShellBound a S)
    (hmod : ShellModulus a S) : ResolutionInvariance a S ↔ InvariantLimits a S :=
  ⟨invariantLimits_of_resolutionInvariance ha ha0,
    resolutionInvariance_of_invariantLimits ha ha0 hb hmod⟩

/-- **THE CLAUSE IS THE INVARIANCE OF THE LIMITS, AT ONE NUMBER OF POINTS.** -/
theorem kernelClause_iff_invariantLimits {a : ℕ → ℝ} (ha : ∀ m, 0 < a m)
    (ha0 : Tendsto a atTop (𝓝 0)) {S : ℕ → (Fin k → Fin 4 → ℤ) → ℝ}
    (hS : ∀ m, ∃ B : ℝ, ∀ n, |S m n| ≤ B) (hb : ShellBound a S) (hmod : ShellModulus a S) :
    KernelClause a S ↔ InvariantLimits a S :=
  (kernelClause_iff_resolutionInvariance ha ha0 hS).trans
    (resolutionInvariance_iff_invariantLimits ha ha0 hb hmod)

/-! ## Section 5. Wilson's correlators along a schedule -/

section Wilson

variable {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
  [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc] {d_sc : ℕ}

/-- **THE BOUND ON THE SHELLS** from the bound off the diagonal on the balls of a quarter of the
    physical side of the torus, the form in which the library derives it from the moment clause;
    the exponents `K` of the tori tend to infinity. -/
theorem shellBound_rungCorr_of_offDiag_bound (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ) (k : ℕ) {B : ℝ → ℝ}
    (hoff : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
      |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ B δ) :
    ShellBound (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) := by
  intro δ R hδ hR
  obtain ⟨hpos, _, _, _⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hside := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK).2
  refine ⟨B δ, ?_⟩
  filter_upwards [hoff hδ, hside.eventually (eventually_ge_atTop (4 * R))] with m h1 h2 n hn
  have h3 := h1 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n) hn.1 fun i ↦
    (hn.2 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)
  unfold siteCorr at h3
  rw [cellIdx_midpoint (hpos m) n] at h3
  exact h3

/-- **THE CLAUSE FOR WILSON'S CORRELATORS AT ONE NUMBER OF POINTS** is the invariance of the
    limits, with a bound and a common modulus on the shells. -/
theorem kernelClause_rungCorr_iff_invariantLimits (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (k : ℕ)
    (hb : ShellBound (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k))
    (hmod : ShellModulus (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k)) :
    KernelClause (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) ↔
      InvariantLimits (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) := by
  obtain ⟨hpos, _, _, hzero⟩ := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  exact kernelClause_iff_invariantLimits hpos hzero
    (exists_bound_rungCorr F_sc ℓ_conf M₁ K β_sc k) hb hmod

/-- **THE MIDPOINT CLAUSE IS THE INVARIANCE OF THE LIMITS OF THE CORRELATORS.** For `0 < ℓ`, with
    a bound and a common modulus of the `k`-point functions on the shells for every `k ≥ 2`:
    `TestFreeOffDiagMidpointHyp` holds if and only if, for every `k ≥ 2`, every limit of the
    `k`-point functions along a subsequence of the rungs is invariant under `O(4)`. -/
theorem testFreeOffDiagMidpoint_iff_invariantLimits (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hb : ∀ k : ℕ, 2 ≤ k →
      ShellBound (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k))
    (hmod : ∀ k : ℕ, 2 ≤ k →
      ShellModulus (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k)) :
    TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc ↔
      ∀ k : ℕ, 2 ≤ k →
        InvariantLimits (twoLoopSpacing ℓ_conf M₁) (rungCorr F_sc ℓ_conf M₁ K β_sc k) := by
  rw [testFreeOffDiagMidpoint_iff_kernelClause]
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦
    kernelClause_rungCorr_iff_invariantLimits F_sc hℓ M₁ K β_sc k (hb k hk) (hmod k hk)

end Wilson

end

end Aperanton.MidpointClauseFromTheLimits4D
