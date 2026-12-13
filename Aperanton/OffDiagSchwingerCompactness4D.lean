/-
  Aperanton/OffDiagSchwingerCompactness4D.lean -- ΣΥΜΠΑΓΕΙΑ: OFF-DIAGONAL SHELL COMPACTNESS,
  DIAGONAL-SINGULARITY BYPASS, AND ALL-ORDER POSITIVE-TIME OSTERWALDER-SCHRADER REFLECTION POSITIVITY.

  Page (strictly before code):
    DOCS/III-OFF-DIAG-SCHWINGER-COMPACTNESS-4D-THE-SHELL-EXTRACTION-PREREGISTRATION.md

  In d = 4 spacetime dimensions, any relativistic scalar field satisfying `GroundedYangMills4D`
  has short-distance Euclidean correlations that diverge on the coincidence diagonal while remaining
  uniformly bounded on every fixed off-diagonal shell
    `offDiagShell4D n δ = {x ∈ (ℝ⁴)ⁿ | ∀ i ≠ j, δ² ≤ euclidNormSq4 (x i - x j)}`.

  What is proved in this module:
   1. `isClosed_offDiagShell4D`, `measurableSet_offDiagShell4D`, `offDiagShell4D_sub_const`,
      `offDiagShell4D_o4`, `offDiagShell4D_perm`: closedness, Borel measurability, and exact
      invariance of `offDiagShell4D n δ` under diagonal translations, O(4) rotations, and site
      permutations.
   2. `exists_subseq_offDiag_kernel_pairing`: countable-product Banach-Alaoglu subsequence
      extraction on `ℕ × ℕ` for arbitrary measurable real kernels eventually bounded by `M n δ`
      on `offDiagShell4D n δ` (`δ > 0`), yielding ONE `StrictMono ν` and complex-linear
      functionals `S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` with sharp L¹ shell control
      `‖S n F‖ ≤ max 0 (M n δ) * ∫ ‖F.1‖` (zero δ-discretisation loss).
   3. `exists_subseq_offDiag_euclidean_limit`: full 4D lattice-to-continuum Euclidean transfer
      along `ν` (`hLattice_origin`, `hSchwinger_zero`, `hSchwinger_tempered` at `q_OS = 8` and
      `C_OS = C₀ * (2 ^ 16 * π ^ 4)`, `hSchwinger_shift`, `hSchwinger_perm`, `hSchwinger_rp2`)
      requiring ONLY eventual off-diagonal `siteCorr` bounds.
   4. `selfNorm_offDiag_variance_eq_one`: exact continuum positive-time connected variance `= 1`
      (`hPos_variance`) for self-normalised lattice fields via `OffDiagSchwartzSubmodule` limits.
   5. `SlabOrderedChain4D`, `timeOrderedOSPairOffDiag`, `offDiag_timeOrdered_os_positive`:
      slab-ordered positive-time one-point chains, proof that every pair `(C₁, C₂)` lands in
      `OffDiagSchwartzSubmodule (C₁.r + C₂.r)` with strictly increasing Euclidean times
      `0 < x j.succ 0 - x j.castSucc 0`, and continuum all-order Osterwalder-Schrader reflection
      positivity over arbitrary finite complex linear combinations.
   6. `diagonal_explosion_refutes_global_bound`, `diagonal_explosion_admitted_offDiag`:
      two-sided control demonstrating a sequence of measurable 2-point kernels blowing up like
      `(m + 1) ^ 4` on the coincidence diagonal `‖x₀ - x₁‖² < (m + 1)⁻²` that refutes every
      uniform global bound while converging cleanly on `OffDiagSchwartzSubmodule 2`.

  No sorry, no axiom, no native_decide. -/
import Aperanton.ClaySpecCompactness4D
import Aperanton.ClaySpecFieldAlgebra4D

/-! # Off-Diagonal Schwinger Compactness and All-Order OS Positivity in 4D -/

set_option maxSynthPendingDepth 3
set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Aperanton.OffDiagSchwingerCompactness4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

/-! ## Part 1. Off-diagonal shells `offDiagShell4D n δ` and their exact symmetries -/

/-- Continuity of `euclidNormSq4 : Spacetime4 → ℝ`. -/
lemma continuous_euclidNormSq4 : Continuous euclidNormSq4 := by
  unfold euclidNormSq4
  exact continuous_finsetSum _ fun μ _ ↦ (continuous_apply μ).pow 2

/-- **THE OFF-DIAGONAL SHELL** of order `n` and Euclidean separation `δ`:
    all configurations `x : SpacetimeN n` whose distinct points lie at Euclidean distance `≥ δ`
    (expressed via `δ ^ 2 ≤ euclidNormSq4 (x i - x j)`). -/
def offDiagShell4D (n : ℕ) (δ : ℝ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (x i - x j)}

/-- `offDiagShell4D n δ` is closed in `SpacetimeN n`. -/
theorem isClosed_offDiagShell4D (n : ℕ) (δ : ℝ) : IsClosed (offDiagShell4D n δ) := by
  have heq : offDiagShell4D n δ =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
        {x : SpacetimeN n | δ ^ 2 ≤ euclidNormSq4 (x i - x j)} := by
    ext x
    simp [offDiagShell4D]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const
    (continuous_euclidNormSq4.comp ((continuous_apply i).sub (continuous_apply j)))

/-- `offDiagShell4D n δ` is Borel-measurable in `SpacetimeN n`. -/
theorem measurableSet_offDiagShell4D (n : ℕ) (δ : ℝ) : MeasurableSet (offDiagShell4D n δ) :=
  (isClosed_offDiagShell4D n δ).measurableSet

/-- Larger separation shells sit inside smaller non-negative separation shells. -/
lemma offDiagShell4D_anti (n : ℕ) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) :
    offDiagShell4D n δ₂ ⊆ offDiagShell4D n δ₁ := by
  intro x hx i j hij
  exact (pow_le_pow_left₀ h₁ hle 2).trans (hx i j hij)

/-- At orders `n ≤ 1`, there are no distinct indices, so `offDiagShell4D n δ = Set.univ`. -/
lemma offDiagShell4D_of_le_one {n : ℕ} (hn : n ≤ 1) (δ : ℝ) :
    offDiagShell4D n δ = Set.univ := by
  ext x
  simp only [offDiagShell4D, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro i j hij
  exfalso
  apply hij
  ext
  omega

/-- Every `F` satisfying `IsOffDiagWithSep n δ R F` vanishes outside `offDiagShell4D n δ`. -/
lemma mem_offDiagShell4D_of_sep {n : ℕ} {δ R : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (hF : IsOffDiagWithSep n δ R F) {x : SpacetimeN n} (hx : F x ≠ 0) :
    x ∈ offDiagShell4D n δ :=
  (hF.2.2 x hx).2

/-- **DIAGONAL SHIFT INVARIANCE OF THE SHELL:** shifting every coordinate by the same vector `c`
    leaves all pairwise differences `x i - x j` unchanged, preserving `offDiagShell4D n δ`. -/
theorem offDiagShell4D_sub_const (n : ℕ) (δ : ℝ) (c : Spacetime4) (x : SpacetimeN n) :
    (x - fun _ : Fin n ↦ c) ∈ offDiagShell4D n δ ↔ x ∈ offDiagShell4D n δ := by
  simp only [offDiagShell4D, Set.mem_ofPred_eq, Pi.sub_apply]
  constructor <;> intro h i j hij <;> specialize h i j hij
  · rwa [sub_sub_sub_cancel_right] at h
  · rw [sub_sub_sub_cancel_right]
    exact h

/-- **ORTHOGONAL INVARIANCE OF THE SHELL:** every `Q ∈ O(4)` preserves `euclidNormSq4` on
    differences, hence preserves `offDiagShell4D n δ`. -/
theorem offDiagShell4D_o4 (n : ℕ) (δ : ℝ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    {x : SpacetimeN n} (hx : x ∈ offDiagShell4D n δ) :
    (fun i : Fin n ↦ o4Equiv4 Q (x i)) ∈ offDiagShell4D n δ := by
  intro i j hij
  have hdiff : o4Equiv4 Q (x i) - o4Equiv4 Q (x j) =
      o4Equiv4 Q (x i - x j) := (map_sub (o4Equiv4 Q) (x i) (x j)).symm
  rw [hdiff, euclidNormSq4_o4Equiv4]
  exact hx i j hij

/-- **PERMUTATION INVARIANCE OF THE SHELL:** permuting site indices preserves `offDiagShell4D n δ`. -/
theorem offDiagShell4D_perm (n : ℕ) (δ : ℝ) (σ : Equiv.Perm (Fin n))
    {x : SpacetimeN n} (hx : x ∈ offDiagShell4D n δ) :
    (fun i : Fin n ↦ x (σ i)) ∈ offDiagShell4D n δ := by
  intro i j hij
  exact hx (σ i) (σ j) (fun h ↦ hij (σ.injective h))

/-! ## Part 2. Countable-shell Banach-Alaoglu extraction without diagonal bounds -/

/-- Harmonic sequence of shell separations `shellSep q = 1 / (q + 1) > 0`. -/
def shellSep (q : ℕ) : ℝ := 1 / ((q : ℝ) + 1)

lemma shellSep_pos (q : ℕ) : 0 < shellSep q := by
  unfold shellSep
  positivity

/-- Every `δ > 0` dominates `shellSep q` for `q = ⌈1 / δ⌉₊`. -/
lemma exists_shellSep_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, shellSep q ≤ δ := by
  refine ⟨Nat.ceil (1 / δ), ?_⟩
  unfold shellSep
  have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
  have h2 : 1 / δ < (Nat.ceil (1 / δ) : ℝ) + 1 := by linarith
  have hpos : 0 < (Nat.ceil (1 / δ) : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hmul : (1 / δ) * δ ≤ ((Nat.ceil (1 / δ) : ℝ) + 1) * δ :=
    mul_le_mul_of_nonneg_right h2.le hδ.le
  rw [one_div_mul_cancel hδ.ne'] at hmul
  linarith

/-- Pointwise bound on the indicator of `K` on `offDiagShell4D n δ`. -/
lemma abs_indicator_offDiagShell4D_le {n : ℕ} (δ : ℝ) (K : SpacetimeN n → ℝ)
    {C : ℝ} (hC0 : 0 ≤ C) (hK_shell : ∀ x ∈ offDiagShell4D n δ, |K x| ≤ C)
    (x : SpacetimeN n) :
    |(offDiagShell4D n δ).indicator K x| ≤ C := by
  by_cases hx : x ∈ offDiagShell4D n δ
  · rw [Set.indicator_of_mem hx]
    exact hK_shell x hx
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact hC0

/-- Pairing equality on a shell: if `F` vanishes outside `offDiagShell4D n δ` and `|K x| ≤ C` on
    `offDiagShell4D n δ`, then `∫ F · K` equals `pairCLM` of the shell-truncated kernel. -/
lemma integral_eq_pairCLM_indicator {n : ℕ} (δ : ℝ) (K : SpacetimeN n → ℝ) (hK : Measurable K)
    (C : ℝ) (hC0 : 0 ≤ C) (hK_shell : ∀ x ∈ offDiagShell4D n δ, |K x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF_supp : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ offDiagShell4D n δ) :
    (∫ x : SpacetimeN n, F x * ((K x : ℝ) : ℂ)) =
      pairCLM ((offDiagShell4D n δ).indicator K)
        (hK.indicator (measurableSet_offDiagShell4D n δ)) C
        (abs_indicator_offDiagShell4D_le δ K hC0 hK_shell)
        (F.toLp 1 volume) := by
  rw [pairCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_toLp 1 volume] with x hx
  rw [hx]
  by_cases hFx : F x = 0
  · rw [hFx, zero_mul, zero_mul]
  · rw [Set.indicator_of_mem (hF_supp x hFx)]

/-- Norm bound for `∫ F · K` when `F` is supported in `offDiagShell4D n δ` and `|K| ≤ C` there. -/
lemma norm_integral_le_of_shell_bound {n : ℕ} (δ : ℝ) (K : SpacetimeN n → ℝ) (hK : Measurable K)
    {C : ℝ} (hC0 : 0 ≤ C) (hK_shell : ∀ x ∈ offDiagShell4D n δ, |K x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF_supp : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ offDiagShell4D n δ) :
    ‖∫ x : SpacetimeN n, F x * ((K x : ℝ) : ℂ)‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ := by
  have hC_ind := abs_indicator_offDiagShell4D_le δ K hC0 hK_shell
  rw [integral_eq_pairCLM_indicator δ K hK C hC0 hK_shell F hF_supp]
  have hle := (pairCLM ((offDiagShell4D n δ).indicator K)
    (hK.indicator (measurableSet_offDiagShell4D n δ)) C hC_ind).le_opNorm (F.toLp 1 volume)
  have hop := norm_pairCLM_le ((offDiagShell4D n δ).indicator K)
    (hK.indicator (measurableSet_offDiagShell4D n δ)) C hC_ind hC0
  rw [SchwartzMap.norm_toLp_one] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hop (integral_nonneg fun _ ↦ norm_nonneg _))

/-- **ABSTRACT OFF-DIAGONAL SHELL COMPACTNESS (`exists_subseq_offDiag_kernel_pairing`).**
    Given measurable real kernels `K m n : SpacetimeN n → ℝ` eventually bounded on each
    `offDiagShell4D n δ` (`δ > 0`) by `M n δ` as `m → ∞`, there exist ONE strictly increasing
    subsequence `ν : ℕ → ℕ` and complex-linear functionals
    `S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` such that:
    1. `∫ F.1(x) K(ν k, n, x) dx → S n F` for every `n : ℕ` and `F : OffDiagSchwartzSubmodule n`;
    2. For every `δ > 0` and `F : OffDiagSchwartzSubmodule n` supported in `offDiagShell4D n δ`,
       `‖S n F‖ ≤ max 0 (M n δ) * ∫ ‖F.1‖` with ZERO discretisation loss in `δ`. -/
theorem exists_subseq_offDiag_kernel_pairing
    (K : ∀ (m n : ℕ), SpacetimeN n → ℝ)
    (hK_meas : ∀ m n : ℕ, Measurable (K m n))
    (M : ℕ → ℝ → ℝ)
    (hM : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, |K m n x| ≤ M n δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n x : ℝ) : ℂ))
            atTop (𝓝 (S n F))) ∧
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S n F‖ ≤ max 0 (M n δ) * ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let B : ℕ × ℕ → ℝ := fun p ↦ max 0 (M p.1 (shellSep p.2))
  have hB0 : ∀ p : ℕ × ℕ, 0 ≤ B p := fun p ↦ le_max_left 0 _
  have hev : ∀ p : ℕ × ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ x ∈ offDiagShell4D p.1 (shellSep p.2), |K m p.1 x| ≤ B p := by
    intro p
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hM p.1 (shellSep_pos p.2))
    exact ⟨m₀, fun m hm x hx ↦ (hm₀ m hm x hx).trans (le_max_right 0 _)⟩
  choose m₀ hm₀ using hev
  let truncK : ∀ (p : ℕ × ℕ) (m : ℕ), SpacetimeN p.1 → ℝ := fun p m ↦
    if m₀ p ≤ m then (offDiagShell4D p.1 (shellSep p.2)).indicator (K m p.1) else 0
  have htrunc_meas : ∀ (p : ℕ × ℕ) (m : ℕ), Measurable (truncK p m) := by
    intro p m
    dsimp only [truncK]
    split_ifs
    · exact (hK_meas m p.1).indicator (measurableSet_offDiagShell4D p.1 (shellSep p.2))
    · exact measurable_const
  have htrunc_bdd : ∀ (p : ℕ × ℕ) (m : ℕ) (x : SpacetimeN p.1), |truncK p m x| ≤ B p := by
    intro p m x
    dsimp only [truncK]
    split_ifs with hm
    · by_cases hx : x ∈ offDiagShell4D p.1 (shellSep p.2)
      · rw [Set.indicator_of_mem hx]
        exact hm₀ p m hm x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact hB0 p
    · simp [hB0 p]
  let Λ : ∀ (p : ℕ × ℕ) (m : ℕ),
      StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1))) :=
    fun p m ↦ pairCLM (truncK p m) (htrunc_meas p m) (B p) (htrunc_bdd p m)
  let Ball : ∀ p : ℕ × ℕ,
      Set (WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) :=
    fun p ↦ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) (B p)
  have hBc : ∀ p : ℕ × ℕ, IsCompact (Ball p) := fun p ↦
    WeakDual.isCompact_closedBall
      (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) (B p)
  have : ∀ p : ℕ × ℕ, CompactSpace (Ball p) := fun p ↦ isCompact_iff_compactSpace.mp (hBc p)
  have : ∀ p : ℕ × ℕ, TopologicalSpace.MetrizableSpace (Ball p) := fun p ↦
    WeakDual.metrizable_of_isCompact ℂ _ (Ball p) (hBc p)
  have : ∀ p : ℕ × ℕ, FirstCountableTopology (Ball p) := fun _ ↦
    TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology
  have : FirstCountableTopology (∀ p : ℕ × ℕ, Ball p) := inferInstance
  let seq : ℕ → ∀ p : ℕ × ℕ, Ball p := fun m p ↦
    ⟨StrongDual.toWeakDual (Λ p m), by
      show WeakDual.toStrongDual (StrongDual.toWeakDual (Λ p m)) ∈ Metric.closedBall 0 (B p)
      rw [mem_closedBall_zero_iff]
      exact norm_pairCLM_le _ _ _ _ (hB0 p)⟩
  obtain ⟨lim, ν, hν, hlim⟩ := CompactSpace.tendsto_subseq seq
  -- Pointwise convergence on every off-diagonal test function along `ν`
  have hconv_pt : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ∃ z : ℂ, Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n x : ℝ) : ℂ))
        atTop (𝓝 z) := by
    intro n F
    obtain ⟨δ, R, hsep⟩ := F.2
    obtain ⟨q, hq⟩ := exists_shellSep_le hsep.1
    let p : ℕ × ℕ := (n, q)
    have hF_q : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n (shellSep q) :=
      fun x hx ↦ offDiagShell4D_anti n (shellSep_pos q).le hq (mem_offDiagShell4D_of_sep hsep hx)
    refine ⟨(lim p).1 (F.1.toLp 1 volume), ?_⟩
    have h1 : Tendsto (fun k : ℕ ↦ seq (ν k) p) atTop (𝓝 (lim p)) :=
      ((continuous_apply p).tendsto lim).comp hlim
    have h2 : Tendsto (fun k : ℕ ↦ ((seq (ν k) p : Ball p) :
        WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n))))) atTop (𝓝 (lim p).1) :=
      (continuous_subtype_val.tendsto (lim p)).comp h1
    have h3 := ((WeakDual.eval_continuous (F.1.toLp 1 volume)).tendsto (lim p).1).comp h2
    refine h3.congr' ?_
    filter_upwards [hν.tendsto_atTop.eventually (eventually_ge_atTop (m₀ p))] with k hk
    show Λ p (ν k) (F.1.toLp 1 volume) = ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n x : ℝ) : ℂ)
    rw [pairCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [F.1.coeFn_toLp 1 volume] with x hx
    rw [hx]
    dsimp only [truncK]
    rw [ite_eq_left hk]
    by_cases hFx : F.1 x = 0
    · rw [hFx, zero_mul, zero_mul]
    · rw [Set.indicator_of_mem (hF_q x hFx)]
  choose Sfun hSfun using hconv_pt
  -- Integrability of `F.1 * K (ν k) n` for sufficiently large `k`
  have hint_ev : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ∀ᶠ k : ℕ in atTop,
        Integrable (fun x : SpacetimeN n ↦ F.1 x * ((K (ν k) n x : ℝ) : ℂ)) volume := by
    intro n F
    obtain ⟨δ, R, hsep⟩ := F.2
    have hsupp : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
      fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx
    filter_upwards [hν.tendsto_atTop.eventually (hM n hsep.1)] with k hk
    let Ck : ℝ := max 0 (M n δ)
    have hKm : AEStronglyMeasurable
        (fun x : SpacetimeN n ↦ (((offDiagShell4D n δ).indicator (K (ν k) n) x : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp
        ((hK_meas (ν k) n).indicator (measurableSet_offDiagShell4D n δ))).aestronglyMeasurable
    have hbdd : Integrable (fun x : SpacetimeN n ↦
        (((offDiagShell4D n δ).indicator (K (ν k) n) x : ℝ) : ℂ) * F.1 x) volume :=
      (F.1.integrable (μ := volume)).bdd_mul (c := Ck) hKm (Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_indicator_offDiagShell4D_le δ (K (ν k) n) (le_max_left 0 _)
          (fun y hy ↦ (hk y hy).trans (le_max_right 0 _)) x)
    refine hbdd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · rw [Set.indicator_of_mem (hsupp x hFx), mul_comm]
  let S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun n ↦
    { toFun := Sfun n
      map_add' := fun F₁ F₂ ↦ by
        refine tendsto_nhds_unique (hSfun n (F₁ + F₂))
          (((hSfun n F₁).add (hSfun n F₂)).congr' ?_)
        filter_upwards [hint_ev n F₁, hint_ev n F₂] with k hi₁ hi₂
        rw [← integral_add hi₁ hi₂]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hadd : (F₁ + F₂).1 x = F₁.1 x + F₂.1 x := rfl
        rw [hadd, add_mul]
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        refine tendsto_nhds_unique (hSfun n (c • F))
          (((hSfun n F).const_mul c).congr fun k ↦ ?_)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hsmul : (c • F).1 x = c * F.1 x := rfl
        rw [hsmul, mul_assoc] }
  refine ⟨ν, hν, S, hSfun, fun n {δ} hδ F hF_supp ↦ ?_⟩
  have hnorm_tendsto : Tendsto
      (fun k : ℕ ↦ ‖∫ x : SpacetimeN n, F.1 x * ((K (ν k) n x : ℝ) : ℂ)‖)
      atTop (𝓝 ‖S n F‖) :=
    (continuous_norm.tendsto (S n F)).comp (hSfun n F)
  refine le_of_tendsto hnorm_tendsto ?_
  filter_upwards [hν.tendsto_atTop.eventually (hM n hδ)] with k hk
  exact norm_integral_le_of_shell_bound δ (K (ν k) n) (hK_meas (ν k) n) (le_max_left 0 _)
    (fun x hx ↦ (hk x hx).trans (le_max_right 0 _)) F.1 hF_supp

/-! ## Part 3. Full 4D Euclidean transfer on `OffDiagSchwartzSubmodule` -/

section LatticeOffDiag

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Lattice Schwinger bound on an off-diagonal shell `offDiagShell4D n δ`. -/
lemma norm_latticeSchwinger_le_of_shell_bound (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    {δ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ offDiagShell4D n δ, |siteCorr s β N a φ n x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF_supp : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ offDiagShell4D n δ) :
    ‖latticeSchwinger s β N a φ n F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr]
  exact norm_integral_le_of_shell_bound δ (siteCorr s β N a φ n)
    (measurable_siteCorr s β N a φ n) hC0 hC F hF_supp

/-- **THE 4D OFF-DIAGONAL EUCLIDEAN CONTINUUM LIMIT (`exists_subseq_offDiag_euclidean_limit`).**
    For a schedule of even sides with `a_lat m → 0` and `N_lat m · a_lat m → ∞`, continuous
    translation-covariant local fields reading the cell (`r_loc m · a_lat m → 0`), and eventual
    off-diagonal correlation bounds
      `|siteCorr_m n x| ≤ C₀ ^ n * (n!) ^ 2 * (1 + δ ^ (-(4n + 3)))` on `offDiagShell4D n δ`
    for `1 ≤ C₀`, there exist ONE strictly increasing `ν : ℕ → ℕ` and continuum off-diagonal
    Schwinger functionals `S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` satisfying:
    1. `hLattice_origin` along `ν`;
    2. `hSchwinger_zero`: `S 0 F = F.1 0`;
    3. `hSchwinger_tempered` with `C_OS = C₀ * (2 ^ 16 * π ^ 4)` and `q_OS = 8`;
    4. Sharp shell L¹ control on every `offDiagShell4D n δ`;
    5. `hSchwinger_shift`: full `ℝ⁴` translation invariance `S n (offDiagShiftN n c F) = S n F`;
    6. `hSchwinger_perm`: Bose permutation invariance `S n (offDiagPermN n σ F) = S n F`;
    7. `hSchwinger_rp2`: two-point positive-time reflection positivity. -/
theorem exists_subseq_offDiag_euclidean_limit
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
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        (∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0) ∧
        (∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
          IsOffDiagWithSep n δ R F.1 →
          ‖S n F‖ ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1) ∧
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S n F‖ ≤ C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * ∫ x : SpacetimeN n, ‖F.1 x‖) ∧
        (∀ (n : ℕ) (c : Spacetime4) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagShiftN n c F) = S n F) ∧
        (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagPermN n σ F) = S n F) ∧
        (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
          (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
          (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
          0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) := by
  let M : ℕ → ℝ → ℝ := fun n δ ↦
    C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))
  have hM_nonneg : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → 0 ≤ M n δ := by
    intro n δ hδ
    dsimp only [M]
    have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    positivity
  obtain ⟨ν, hν, S, hconv_int, hL1_max⟩ :=
    exists_subseq_offDiag_kernel_pairing
      (fun m n ↦ siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n)
      (fun m n ↦ measurable_siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n)
      M hoff
  have hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)) := by
    intro n F
    refine (hconv_int n F).congr fun k ↦ ?_
    exact (latticeSchwinger_apply_siteCorr s (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) (φ_lat (ν k)) n F.1).symm
  have hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n F‖ ≤ M n δ * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
    intro n δ hδ F hsupp
    have hb := hL1_max n hδ F hsupp
    rwa [max_eq_right (hM_nonneg n hδ)] at hb
  have hzero : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0 := by
    intro F
    have hconst : (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) 0 F.1) = fun _ ↦ F.1 0 :=
      funext fun k ↦ Aperanton.RungSchwingerLimit.latticeSchwinger_zero_apply hs (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) F.1
    have h := hconv 0 F
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨ν, hν, S, hconv, hzero, ?_, hL1, ?_, ?_, ?_⟩
  · -- `hSchwinger_tempered`
    intro n δ R F hsep
    have hδ : 0 < δ := hsep.1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hN : 0 ≤ schwartzNorm8 0 F.1 := schwartzNorm8_nonneg 0 F.1
      have hzp : 0 < δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3)) := zpow_pos hδ _
      have hval : ‖S 0 F‖ ≤ schwartzNorm8 0 F.1 := by
        rw [hzero F]
        have h := SchwartzMap.le_seminorm ℂ 0 0 F.1 0
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (seminorm00_le_schwartzNorm8 0 F.1)
      have hcoef : (1 : ℝ) ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ 0 * (Nat.factorial 0 : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3))) := by
        rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, one_mul]
        linarith
      exact hval.trans (le_mul_of_one_le_left hN hcoef)
    · have hb := hL1 n hδ F (fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx)
      have hI := integral_norm_le_schwartzNorm8 n F.1
      have hpow : (2 : ℝ) ^ (8 * (n + 1)) ≤ (2 ^ 16) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hpi4 : (0 : ℝ) ≤ (Real.pi ^ 4) ^ n := by positivity
      have hN : 0 ≤ schwartzNorm8 n F.1 := schwartzNorm8_nonneg n F.1
      have hM0 : 0 ≤ M n δ := hM_nonneg n hδ
      have hC0n : 0 ≤ C₀ ^ n := pow_nonneg (zero_le_one.trans hC₀) n
      have hfac0 : 0 ≤ (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
        have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
        positivity
      calc ‖S n F‖
          ≤ M n δ * ∫ x : SpacetimeN n, ‖F.1 x‖ := hb
        _ ≤ M n δ * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * (Real.pi ^ 4) ^ n) :=
            mul_le_mul_of_nonneg_left hI hM0
        _ = C₀ ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) *
              schwartzNorm8 n F.1 := by
            dsimp only [M]
            ring
        _ ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) *
              schwartzNorm8 n F.1 := by
            have hK : C₀ ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) ≤
                (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hpi4) hC0n
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hfac0) hN
        _ = (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1 := by ring
  · -- `hSchwinger_shift`: diagonal shifts stay inside the fixed shell `offDiagShell4D n δ`
    intro n c F
    obtain ⟨δ, R, hsep⟩ := F.2
    have hδ : 0 < δ := hsep.1
    have hF_shell : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
      fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx
    have hex : ∀ k : ℕ, ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ |a_lat (ν k)|) ∧
        ∀ H : SchwartzMap (SpacetimeN n) ℂ,
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzShiftN n c' H) =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n H :=
      fun k ↦ Aperanton.RungSchwingerLimit.exists_near_shift_invariant s (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) (hcov (ν k)) n c
    choose c' hc' hinv using hex
    have hH_shell : ∀ (k : ℕ) (x : SpacetimeN n),
        (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) x ≠ 0 →
        x ∈ offDiagShell4D n δ := by
      intro k x hx
      change F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k) ≠ 0 at hx
      by_cases h1 : F.1 (x - fun _ : Fin n ↦ c) = 0
      · rw [h1, zero_sub, neg_ne_zero] at hx
        exact (offDiagShell4D_sub_const n δ (c' k) x).mp (hF_shell _ hx)
      · exact (offDiagShell4D_sub_const n δ c x).mp (hF_shell _ h1)
    have hdiff_ev : ∀ᶠ k : ℕ in atTop,
        ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (offDiagShiftN n c F).1 -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            F.1‖ ≤
        M n δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖ := by
      filter_upwards [hν.tendsto_atTop.eventually (hoff n hδ)] with k hk
      change ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
          (schwartzShiftN n c F.1) - _‖ ≤ _
      have e1 : latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F.1) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n F.1 =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) := by
        rw [map_sub, hinv k F.1]
      rw [e1]
      refine (norm_latticeSchwinger_le_of_shell_bound s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n (hM_nonneg n hδ) hk _ (hH_shell k)).trans (le_of_eq ?_)
      congr 1
      have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
        (fun y : SpacetimeN n ↦ ‖F.1 (y - fun _ : Fin n ↦ c - c' k) - F.1 y‖)
        (fun _ : Fin n ↦ c' k)
      refine Eq.trans ?_ h
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      show ‖F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k)‖ =
        ‖F.1 (x - (fun _ : Fin n ↦ c' k) - fun _ : Fin n ↦ c - c' k) -
          F.1 (x - fun _ : Fin n ↦ c' k)‖
      have e2 : x - (fun _ : Fin n ↦ c' k) - (fun _ : Fin n ↦ c - c' k) =
          x - fun _ : Fin n ↦ c := by
        funext i μ
        simp only [Pi.sub_apply]
        ring
      rw [e2]
    have hspacing : Tendsto (fun k : ℕ ↦ |a_lat (ν k)|) atTop (𝓝 0) := by
      have h2 := (ha_zero.comp hν.tendsto_atTop).abs
      rw [abs_zero] at h2
      exact h2
    have hvec : Tendsto (fun k : ℕ ↦ (fun _ : Fin n ↦ c - c' k : SpacetimeN n)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro μ
      show Tendsto (fun k : ℕ ↦ c μ - c' k μ) atTop (𝓝 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hspacing
      rw [Real.norm_eq_abs]
      exact hc' k μ
    have hL1_zero : Tendsto (fun k : ℕ ↦
        M n δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖)
        atTop (𝓝 0) := by
      have h := ((Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub n F.1).comp
        hvec).const_mul (M n δ)
      rw [mul_zero] at h
      exact h
    have hlim0 := squeeze_zero_norm' hdiff_ev hL1_zero
    have hlim1 := (hconv n (offDiagShiftN n c F)).sub (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
  · -- `hSchwinger_perm`
    intro n σ F
    refine tendsto_nhds_unique (hconv n (offDiagPermN n σ F)) ((hconv n F).congr fun k ↦ ?_)
    exact (Aperanton.RungSchwingerLimit.latticeSchwinger_perm s (β_lat (ν k))
      (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n σ F.1).symm
  · -- `hSchwinger_rp2`
    intro R hR t₀ ht₀ f hf_bdd hf_pos
    exact rp2_of_lattice_origin
      (fun k ↦ N_lat (ν k)) (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k))))
      (fun k ↦ hN_even (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k))
      (hIR.comp hν.tendsto_atTop) (fun k ↦ β_lat (ν k)) hs hs_conj hs_inv
      (fun k ↦ φ_lat (ν k)) (fun k ↦ r_loc (ν k)) (hr.comp hν.tendsto_atTop)
      (fun k ↦ hloc (ν k)) (fun k ↦ hcont (ν k)) (fun k ↦ hcell (ν k))
      R hR t₀ ht₀ f hf_bdd hf_pos _ (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))

/-- **SELF-NORMALISED POSITIVE VARIANCE ON `OffDiagSchwartzSubmodule` (`selfNorm_offDiag_variance_eq_one`).**
    Whenever `0 < latVar_m` along `ν` and `selfNorm` converges on `OffDiagSchwartzSubmodule` to `S`,
    the continuum connected positive-time variance at `f` equals `1` (hence `> 0`, discharging
    `hPos_variance`). -/
theorem selfNorm_offDiag_variance_eq_one
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (ν : ℕ → ℕ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (selfNorm s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
          R hR t₀ ht₀ f hf_bdd hf_pos) n F.1) atTop (𝓝 (S n F))) :
    (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 = 1 :=
  selfNormalised_variance_eq_one
    (fun k ↦ N_lat (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ β_lat (ν k)) hs
    (fun k ↦ φ_lat (ν k)) (fun k ↦ hcont (ν k)) (fun k ↦ hcov (ν k))
    R hR t₀ ht₀ f hf_bdd hf_pos (fun k ↦ hV (ν k))
    (S 1 (oneOffDiag R hR f hf_bdd))
    (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))
    (hconv 1 (oneOffDiag R hR f hf_bdd))
    (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))

end LatticeOffDiag

/-! ## Part 4. All-order positive-time slab-ordered Osterwalder-Schrader reflection positivity -/

/-- **A SLAB-ORDERED POSITIVE-TIME CHAIN (`SlabOrderedChain4D`):**
    `r` real-valued compactly supported Schwartz test functions on `ℝ⁴` whose supports lie in
    strictly increasing positive-time slabs `0 < tLow 0 ≤ tHigh 0 < tLow 1 ≤ tHigh 1 < ⋯`. -/
structure SlabOrderedChain4D where
  r : ℕ
  f : Fin r → SchwartzMap Spacetime4 ℂ
  tLow : Fin r → ℝ
  tHigh : Fin r → ℝ
  R : ℝ
  hR : 0 < R
  hReal : ∀ (k : Fin r) (v : Spacetime4), (f k v).im = 0
  hBdd : ∀ (k : Fin r) (v : Spacetime4), f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  hSlab : ∀ (k : Fin r) (v : Spacetime4), f k v ≠ 0 → tLow k ≤ v 0 ∧ v 0 ≤ tHigh k
  hPos : ∀ k : Fin r, 0 < tLow k
  hLowHigh : ∀ k : Fin r, tLow k ≤ tHigh k
  hOrder : ∀ i j : Fin r, i < j → tHigh i < tLow j

/-- The empty (`r = 0`) vacuum chain. -/
def vacuumSlabChain4D : SlabOrderedChain4D where
  r := 0
  f := Fin.elim0
  tLow := Fin.elim0
  tHigh := Fin.elim0
  R := 1
  hR := one_pos
  hReal := fun k ↦ k.elim0
  hBdd := fun k ↦ k.elim0
  hSlab := fun k ↦ k.elim0
  hPos := fun k ↦ k.elim0
  hLowHigh := fun k ↦ k.elim0
  hOrder := fun i ↦ i.elim0

/-- Forward Euclidean time translation `t ≥ 0` of a `SlabOrderedChain4D`. -/
def shiftSlabChain4D (t : ℝ) (ht : 0 ≤ t) (C : SlabOrderedChain4D) : SlabOrderedChain4D where
  r := C.r
  f := fun k ↦ shiftFn t (C.f k)
  tLow := fun k ↦ C.tLow k + t
  tHigh := fun k ↦ C.tHigh k + t
  R := C.R + |t|
  hR := by have := C.hR; positivity
  hReal := fun k v ↦ C.hReal k (v - timeVec t)
  hBdd := fun k ↦ shiftFn_bdd C.hR (C.hBdd k) t
  hSlab := by
    intro k v hv
    have hs := C.hSlab k (v - timeVec t) hv
    have e0 : (v - timeVec t) 0 = v 0 - t := by simp [timeVec]
    rw [e0] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  hPos := fun k ↦ by have := C.hPos k; linarith
  hLowHigh := fun k ↦ by have := C.hLowHigh k; linarith
  hOrder := fun i j hij ↦ by have := C.hOrder i j hij; linarith

/-- Combined `(C₁.r + C₂.r)`-point factor list `(θ f_{1, r₁-1}, …, θ f_{1, 0}, f_{2, 0}, …, f_{2, r₂-1})`. -/
def osPairFactors (C₁ C₂ : SlabOrderedChain4D) :
    Fin (C₁.r + C₂.r) → SchwartzMap Spacetime4 ℂ :=
  Fin.append (fun i : Fin C₁.r ↦ reflFn (C₁.f (Fin.rev i))) C₂.f

/-- Combined lower slab endpoints of `osPairFactors C₁ C₂`. -/
def osPairLow (C₁ C₂ : SlabOrderedChain4D) : Fin (C₁.r + C₂.r) → ℝ :=
  Fin.append (fun i : Fin C₁.r ↦ -C₁.tHigh (Fin.rev i)) C₂.tLow

/-- Combined upper slab endpoints of `osPairFactors C₁ C₂`. -/
def osPairHigh (C₁ C₂ : SlabOrderedChain4D) : Fin (C₁.r + C₂.r) → ℝ :=
  Fin.append (fun i : Fin C₁.r ↦ -C₁.tLow (Fin.rev i)) C₂.tHigh

lemma osPairFactors_real (C₁ C₂ : SlabOrderedChain4D) (l : Fin (C₁.r + C₂.r)) (v : Spacetime4) :
    (osPairFactors C₁ C₂ l v).im = 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · simp only [osPairFactors, Fin.append_left, reflFn_apply]
    exact C₁.hReal (Fin.rev i) (timeReflEquiv4 v)
  · simp only [osPairFactors, Fin.append_right]
    exact C₂.hReal j v

lemma osPairFactors_bdd (C₁ C₂ : SlabOrderedChain4D) (l : Fin (C₁.r + C₂.r)) (v : Spacetime4)
    (hv : osPairFactors C₁ C₂ l v ≠ 0) :
    euclidNormSq4 v ≤ (max C₁.R C₂.R) ^ 2 := by
  revert hv
  refine Fin.addCases (fun i hv' ↦ ?_) (fun j hv' ↦ ?_) l
  · simp only [osPairFactors, Fin.append_left] at hv'
    have h1 : euclidNormSq4 v ≤ C₁.R ^ 2 := reflFn_bdd (C₁.hBdd (Fin.rev i)) v hv'
    exact h1.trans (pow_le_pow_left₀ C₁.hR.le (le_max_left C₁.R C₂.R) 2)
  · simp only [osPairFactors, Fin.append_right] at hv'
    have h2 : euclidNormSq4 v ≤ C₂.R ^ 2 := C₂.hBdd j v hv'
    exact h2.trans (pow_le_pow_left₀ C₂.hR.le (le_max_right C₁.R C₂.R) 2)

lemma osPairFactors_slab (C₁ C₂ : SlabOrderedChain4D) (l : Fin (C₁.r + C₂.r)) (v : Spacetime4)
    (hv : osPairFactors C₁ C₂ l v ≠ 0) :
    osPairLow C₁ C₂ l ≤ v 0 ∧ v 0 ≤ osPairHigh C₁ C₂ l := by
  revert hv
  refine Fin.addCases (fun i hv ↦ ?_) (fun j hv ↦ ?_) l
  · simp only [osPairFactors, osPairLow, osPairHigh, Fin.append_left, reflFn_apply] at hv ⊢
    have hs := C₁.hSlab (Fin.rev i) (timeReflEquiv4 v) hv
    have e0 : (timeReflEquiv4 v) 0 = -v 0 := by simp [timeRefl_apply]
    rw [e0] at hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · simp only [osPairFactors, osPairLow, osPairHigh, Fin.append_right] at hv ⊢
    exact C₂.hSlab j v hv

lemma osPair_strict_order (C₁ C₂ : SlabOrderedChain4D) {l₁ l₂ : Fin (C₁.r + C₂.r)}
    (hlt : l₁ < l₂) :
    osPairHigh C₁ C₂ l₁ < osPairLow C₁ C₂ l₂ := by
  revert hlt
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) l₁
  · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) l₂
    · simp only [osPairHigh, osPairLow, Fin.append_left]
      have hi : i₁ < i₂ := Fin.lt_def.mpr (Fin.lt_def.mp hlt)
      have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hi
      linarith [C₁.hOrder (Fin.rev i₂) (Fin.rev i₁) hrev]
    · simp only [osPairHigh, osPairLow, Fin.append_left, Fin.append_right]
      linarith [C₁.hPos (Fin.rev i₁), C₂.hPos j₂]
  · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) l₂
    · exfalso
      have h1 : (Fin.castAdd C₂.r i₂ : Fin (C₁.r + C₂.r)).1 < C₁.r := i₂.2
      have h2 : C₁.r ≤ (Fin.natAdd C₁.r j₁ : Fin (C₁.r + C₂.r)).1 := Nat.le_add_right C₁.r j₁.1
      exact absurd (Fin.lt_def.mp hlt) (by omega)
    · simp only [osPairHigh, osPairLow, Fin.append_right]
      have hj : j₁ < j₂ := Fin.lt_def.mpr (by
        have h := Fin.lt_def.mp hlt
        simp only [Fin.val_natAdd] at h
        omega)
      exact C₂.hOrder j₁ j₂ hj

/-- Harmonic positive separation gap of `(C₁, C₂)` (always `> 0`, with zero emptiness splits). -/
def osPairSep (C₁ C₂ : SlabOrderedChain4D) : ℝ :=
  (1 + ∑ p ∈ Finset.univ.filter (fun p : Fin (C₁.r + C₂.r) × Fin (C₁.r + C₂.r) ↦ p.1 < p.2),
    (osPairLow C₁ C₂ p.2 - osPairHigh C₁ C₂ p.1)⁻¹)⁻¹

lemma osPairSep_pos (C₁ C₂ : SlabOrderedChain4D) : 0 < osPairSep C₁ C₂ := by
  unfold osPairSep
  have hsum : 0 ≤ ∑ p ∈ Finset.univ.filter
      (fun p : Fin (C₁.r + C₂.r) × Fin (C₁.r + C₂.r) ↦ p.1 < p.2),
      (osPairLow C₁ C₂ p.2 - osPairHigh C₁ C₂ p.1)⁻¹ := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hgap : 0 < osPairLow C₁ C₂ p.2 - osPairHigh C₁ C₂ p.1 :=
      sub_pos.mpr (osPair_strict_order C₁ C₂ hlt)
    exact (inv_pos.mpr hgap).le
  exact inv_pos.mpr (by linarith)

lemma osPairSep_le_gap (C₁ C₂ : SlabOrderedChain4D) {l₁ l₂ : Fin (C₁.r + C₂.r)}
    (hlt : l₁ < l₂) :
    osPairSep C₁ C₂ ≤ osPairLow C₁ C₂ l₂ - osPairHigh C₁ C₂ l₁ := by
  unfold osPairSep
  let S := Finset.univ.filter (fun p : Fin (C₁.r + C₂.r) × Fin (C₁.r + C₂.r) ↦ p.1 < p.2)
  have hmem : (l₁, l₂) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hgap : 0 < osPairLow C₁ C₂ l₂ - osPairHigh C₁ C₂ l₁ :=
    sub_pos.mpr (osPair_strict_order C₁ C₂ hlt)
  have hle : (osPairLow C₁ C₂ l₂ - osPairHigh C₁ C₂ l₁)⁻¹ ≤
      1 + ∑ p ∈ S, (osPairLow C₁ C₂ p.2 - osPairHigh C₁ C₂ p.1)⁻¹ := by
    have hs := Finset.single_le_sum
      (f := fun p : Fin (C₁.r + C₂.r) × Fin (C₁.r + C₂.r) ↦
        (osPairLow C₁ C₂ p.2 - osPairHigh C₁ C₂ p.1)⁻¹)
      (fun p hp ↦ (inv_pos.mpr (sub_pos.mpr (osPair_strict_order C₁ C₂ (Finset.mem_filter.mp hp).2))).le)
      hmem
    linarith
  have hinv := inv_anti₀ (inv_pos.mpr hgap) hle
  rwa [inv_inv] at hinv

/-- **THE REFLECTED PRODUCT OF ANY TWO SLAB-ORDERED CHAINS LIES IN `OffDiagSchwartzSubmodule`**,
    with NO mutual separation condition between `C₁` and `C₂`. -/
def timeOrderedOSPairOffDiag (C₁ C₂ : SlabOrderedChain4D) :
    OffDiagSchwartzSubmodule (C₁.r + C₂.r) := by
  let R := max C₁.R C₂.R
  have hR : 0 < R := lt_of_lt_of_le C₁.hR (le_max_left C₁.R C₂.R)
  refine ⟨schwartzProdOfCpt (C₁.r + C₂.r) R (osPairFactors C₁ C₂) hR (osPairFactors_bdd C₁ C₂),
    ⟨osPairSep C₁ C₂, R, schwartzProdOfCpt_isOffDiagWithSep (C₁.r + C₂.r) (osPairFactors C₁ C₂)
      (osPairSep_pos C₁ C₂) hR (osPairFactors_bdd C₁ C₂) ?_⟩⟩
  intro l₁ l₂ hne u v hu hv
  have hu_s := osPairFactors_slab C₁ C₂ l₁ u hu
  have hv_s := osPairFactors_slab C₁ C₂ l₂ v hv
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have hsep := osPairSep_le_gap C₁ C₂ hlt
    have hpos := (osPairSep_pos C₁ C₂).le
    have hdiff : osPairSep C₁ C₂ ≤ v 0 - u 0 := by linarith [hu_s.2, hv_s.1]
    have hsq : osPairSep C₁ C₂ ^ 2 ≤ (u 0 - v 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (u μ - v μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  · exact (hne rfl).elim
  · have hsep := osPairSep_le_gap C₁ C₂ hgt
    have hpos := (osPairSep_pos C₁ C₂).le
    have hdiff : osPairSep C₁ C₂ ≤ u 0 - v 0 := by linarith [hv_s.2, hu_s.1]
    have hsq : osPairSep C₁ C₂ ^ 2 ≤ (u 0 - v 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (u μ - v μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

lemma timeOrderedOSPairOffDiag_apply (C₁ C₂ : SlabOrderedChain4D)
    (x : SpacetimeN (C₁.r + C₂.r)) :
    (timeOrderedOSPairOffDiag C₁ C₂).1 x =
      ∏ k : Fin (C₁.r + C₂.r), osPairFactors C₁ C₂ k (x k) :=
  schwartzProdOfCpt_apply (C₁.r + C₂.r) (max C₁.R C₂.R) (osPairFactors C₁ C₂)
    (lt_of_lt_of_le C₁.hR (le_max_left C₁.R C₂.R)) (osPairFactors_bdd C₁ C₂) x

lemma timeOrderedOSPairOffDiag_cast_lt (C₁ C₂ : SlabOrderedChain4D) {n : ℕ}
    (hn : C₁.r + C₂.r = n) (x : SpacetimeN n)
    (hx : (hn ▸ timeOrderedOSPairOffDiag C₁ C₂ : OffDiagSchwartzSubmodule n).1 x ≠ 0)
    {l₁ l₂ : Fin n} (hlt : l₁ < l₂) :
    0 < x l₂ 0 - x l₁ 0 := by
  subst hn
  have hfac : ∀ l : Fin (C₁.r + C₂.r), osPairFactors C₁ C₂ l (x l) ≠ 0 := by
    intro l h0
    apply hx
    change (timeOrderedOSPairOffDiag C₁ C₂).1 x = 0
    rw [timeOrderedOSPairOffDiag_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (f := fun k ↦ osPairFactors C₁ C₂ k (x k)) h0
  have h1 := (osPairFactors_slab C₁ C₂ l₁ (x l₁) (hfac l₁)).2
  have h2 := (osPairFactors_slab C₁ C₂ l₂ (x l₂) (hfac l₂)).1
  have hord := osPair_strict_order C₁ C₂ hlt
  linarith

/-- Every point in the support of `timeOrderedOSPairOffDiag C₁ C₂` has strictly increasing
    Euclidean time coordinates `0 < x j.succ 0 - x j.castSucc 0` (matching the hypothesis of
    `hTube_schwinger_bridge` when `C₁.r + C₂.r = m + 1`). -/
theorem timeOrderedOSPairOffDiag_timeOrdered (C₁ C₂ : SlabOrderedChain4D) {m : ℕ}
    (hm : C₁.r + C₂.r = m + 1) (x : SpacetimeN (m + 1))
    (hx : (hm ▸ timeOrderedOSPairOffDiag C₁ C₂ : OffDiagSchwartzSubmodule (m + 1)).1 x ≠ 0)
    (j : Fin m) :
    0 < x j.succ 0 - x j.castSucc 0 :=
  timeOrderedOSPairOffDiag_cast_lt C₁ C₂ hm x hx j.castSucc_lt_succ

section AllOrderOSPositivity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- At any lattice rung, `latticeSchwinger` at `timeOrderedOSPairOffDiag C₁ C₂` equals the Wilson
    expectation of `(∏ i, smeared (reflFn (C₁.f i))) * (∏ j, smeared (C₂.f j))`. -/
lemma latticeSchwinger_timeOrderedOSPair {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (C₁ C₂ : SlabOrderedChain4D) :
    latticeSchwinger s β N a φ (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂).1 =
      ((ymExpect4D G s β N (fun U ↦
        (∏ i : Fin C₁.r, smeared N a φ (reflFn (C₁.f i)) U) *
          (∏ j : Fin C₂.r, smeared N a φ (C₂.f j) U)) : ℝ) : ℂ) := by
  have hRmax : 0 < max C₁.R C₂.R := lt_of_lt_of_le C₁.hR (le_max_left C₁.R C₂.R)
  change latticeSchwinger s β N a φ (C₁.r + C₂.r)
    (schwartzProdOfCpt (C₁.r + C₂.r) (max C₁.R C₂.R) (osPairFactors C₁ C₂)
      hRmax (osPairFactors_bdd C₁ C₂)) = _
  rw [latticeSchwinger_prod_eq_expect hs β N a φ hcont (C₁.r + C₂.r) (max C₁.R C₂.R) hRmax
    (osPairFactors C₁ C₂) (osPairFactors_bdd C₁ C₂) (osPairFactors_real C₁ C₂)]
  congr 2
  funext U
  rw [Fin.prod_univ_add]
  simp only [osPairFactors, Fin.append_left, Fin.append_right]
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin C₁.r ↦ smeared N a φ (reflFn (C₁.f i)) U)

lemma continuous_poly_smeared_pair {K : ℕ} {N : Fin 4 → ℕ} [∀ μ : Fin 4, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (f : Fin K → SchwartzMap Spacetime4 ℂ) (P : (Fin K → ℝ) → ℝ) (hP : Continuous P) :
    Continuous (fun U : Link4D N → G ↦
      P (fun k ↦ smeared N a φ (reflFn (f k)) U) *
        P (fun k ↦ smeared N a φ (f k) U)) := by
  have h1 : Continuous (fun U : Link4D N → G ↦ P (fun k ↦ smeared N a φ (reflFn (f k)) U)) :=
    hP.comp (continuous_pi fun k ↦ continuous_smeared N a φ hcont (reflFn (f k)))
  have h2 : Continuous (fun U : Link4D N → G ↦ P (fun k ↦ smeared N a φ (f k) U)) :=
    hP.comp (continuous_pi fun k ↦ continuous_smeared N a φ hcont (f k))
  exact Continuous.mul h1 h2

/-- **ALL-ORDER POSITIVE-TIME OSTERWALDER-SCHRADER REFLECTION POSITIVITY IN THE OFF-DIAGONAL LIMIT.**
    Along ANY schedule of even sides with `N_lat m · a_lat m → ∞` and `r_loc m · a_lat m → 0`
    whose lattice Schwinger distributions converge on `OffDiagSchwartzSubmodule` to `S`
    (with NO diagonal boundedness required!), for EVERY finite family `C : Fin M → SlabOrderedChain4D`
    and EVERY complex weight vector `α : Fin M → ℂ`:
      `0 ≤ ∑ p : Fin M, ∑ q : Fin M, (star (α p) * α q * S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re`. -/
theorem offDiag_timeOrdered_os_positive
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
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
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦ latticeSchwinger s (β_lat m) (cube4 (N_lat m))
        (a_lat m) (φ_lat m) n F.1) atTop (𝓝 (S n F)))
    {M : ℕ} (C : Fin M → SlabOrderedChain4D) (α : Fin M → ℂ) :
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re := by
  classical
  -- Flatten the finite index type `Σ p : Fin M, Fin (C p).r` to an abstract `Fin K`
  obtain ⟨K, ⟨eIdx⟩⟩ : ∃ (K : ℕ), Nonempty ((Σ p : Fin M, Fin (C p).r) ≃ Fin K) :=
    ⟨Fintype.card (Σ p : Fin M, Fin (C p).r), ⟨Fintype.equivFin (Σ p : Fin M, Fin (C p).r)⟩⟩
  let fFlat : Fin K → SchwartzMap Spacetime4 ℂ := fun k ↦ (C (eIdx.symm k).1).f (eIdx.symm k).2
  let Rtot : ℝ := 1 + ∑ p : Fin M, (C p).R
  have hRtot : 0 < Rtot := by
    have hs0 : 0 ≤ ∑ p : Fin M, (C p).R := Finset.sum_nonneg fun p _ ↦ (C p).hR.le
    linarith
  have hfFlat_bdd : ∀ (k : Fin K) (v : Spacetime4), fFlat k v ≠ 0 → euclidNormSq4 v ≤ Rtot ^ 2 := by
    intro k v hv
    let p := (eIdx.symm k).1
    let j := (eIdx.symm k).2
    have h1 : euclidNormSq4 v ≤ (C p).R ^ 2 := (C p).hBdd j v hv
    have h2 : (C p).R ≤ Rtot := by
      have h3 := Finset.single_le_sum (f := fun p : Fin M ↦ (C p).R)
        (fun i _ ↦ (C i).hR.le) (Finset.mem_univ p)
      dsimp only [Rtot]
      linarith
    exact h1.trans (pow_le_pow_left₀ (C p).hR.le h2 2)
  let tMin : ℝ := (1 + ∑ k : Fin K, ((C (eIdx.symm k).1).tLow (eIdx.symm k).2)⁻¹)⁻¹
  have htMin : 0 < tMin := by
    have hsum : 0 ≤ ∑ k : Fin K, ((C (eIdx.symm k).1).tLow (eIdx.symm k).2)⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ (inv_pos.mpr ((C (eIdx.symm k).1).hPos _)).le
    exact inv_pos.mpr (by linarith)
  have hfFlat_pos : ∀ (k : Fin K) (v : Spacetime4), fFlat k v ≠ 0 → tMin ≤ v 0 := by
    intro k v hv
    have hpos_k := (C (eIdx.symm k).1).hPos (eIdx.symm k).2
    have hslab_k := ((C (eIdx.symm k).1).hSlab (eIdx.symm k).2 v hv).1
    have hle : ((C (eIdx.symm k).1).tLow (eIdx.symm k).2)⁻¹ ≤
        1 + ∑ i : Fin K, ((C (eIdx.symm i).1).tLow (eIdx.symm i).2)⁻¹ := by
      have hs0 := Finset.single_le_sum
        (f := fun i : Fin K ↦ ((C (eIdx.symm i).1).tLow (eIdx.symm i).2)⁻¹)
        (fun i _ ↦ (inv_pos.mpr ((C (eIdx.symm i).1).hPos _)).le) (Finset.mem_univ k)
      linarith
    have hinv := inv_anti₀ (inv_pos.mpr hpos_k) hle
    rw [inv_inv] at hinv
    exact hinv.trans hslab_k
  let Pre : (Fin K → ℝ) → ℝ := fun y ↦
    ∑ p : Fin M, (α p).re * ∏ j : Fin (C p).r, y (eIdx ⟨p, j⟩)
  let Pim : (Fin K → ℝ) → ℝ := fun y ↦
    ∑ p : Fin M, (α p).im * ∏ j : Fin (C p).r, y (eIdx ⟨p, j⟩)
  have hPre_cont : Continuous Pre :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦ continuous_apply _)
  have hPim_cont : Continuous Pim :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦ continuous_apply _)
  -- Convergence of the finite sum along `m → ∞`
  have hsum_tendsto : Tendsto
      (fun m : ℕ ↦ ∑ p : Fin M, ∑ q : Fin M,
        (star (α p) * α q *
          latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
            ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)).1).re)
      atTop
      (𝓝 (∑ p : Fin M, ∑ q : Fin M,
        (star (α p) * α q *
          S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re)) :=
    tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦
      (Complex.continuous_re.tendsto _).comp
        ((hconv ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).const_mul _)
  refine ge_of_tendsto hsum_tendsto ?_
  have hev1 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m ≤ tMin :=
    hr.eventually (eventually_le_nhds htMin)
  have hev2 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m < 1 :=
    hr.eventually (eventually_lt_nhds one_pos)
  have hev3 : ∀ᶠ m : ℕ in atTop, 2 * (Rtot + 1) < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop _)
  filter_upwards [hev1, hev2, hev3] with m h1 h2 h3
  have hN0 : cube4 (N_lat m) 0 = 2 * (N_lat m / 2) :=
    (Nat.two_mul_div_two_of_even (hN_even m)).symm
  have hcast : (N_lat m : ℝ) = 2 * ((N_lat m / 2 : ℕ) : ℝ) := by
    have h := Nat.two_mul_div_two_of_even (hN_even m)
    exact_mod_cast h.symm
  have hhigh : Rtot + (r_loc m : ℝ) * a_lat m < ((N_lat m / 2 : ℕ) : ℝ) * a_lat m := by
    rw [hcast] at h3
    linarith
  have hpos_re := smeared_os_positive hN0 hs hs_conj hs_inv (β_lat m) (ha_pos m) (φ_lat m)
    (hcont m) (r_loc m) (hloc m) (hcell m) fFlat hRtot hfFlat_bdd hfFlat_pos h1 hhigh Pre hPre_cont
  have hpos_im := smeared_os_positive hN0 hs hs_conj hs_inv (β_lat m) (ha_pos m) (φ_lat m)
    (hcont m) (r_loc m) (hloc m) (hcell m) fFlat hRtot hfFlat_bdd hfFlat_pos h1 hhigh Pim hPim_cont
  have hsum_eq : ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
          ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)).1).re =
      ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦
        Pre (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn (fFlat k)) U) *
          Pre (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (fFlat k) U)) +
      ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦
        Pim (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn (fFlat k)) U) *
          Pim (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (fFlat k) U)) := by
    have hfFlat_eq : ∀ (p : Fin M) (j : Fin (C p).r), fFlat (eIdx ⟨p, j⟩) = (C p).f j := by
      intro p j
      dsimp only [fFlat]
      rw [Equiv.symm_apply_apply]
    have hcont_prod : ∀ p : Fin M, Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin (C p).r, smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn ((C p).f i)) U) :=
      fun p ↦ continuous_finsetProd _ fun i _ ↦
        continuous_smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (hcont m) (reflFn ((C p).f i))
    have hcont_prodR : ∀ q : Fin M, Continuous (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ j : Fin (C q).r, smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) ((C q).f j) U) :=
      fun q ↦ continuous_finsetProd _ fun j _ ↦
        continuous_smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (hcont m) ((C q).f j)
    have hadd_ym := (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (G := G) hs (β_lat m)
      (cube4 (N_lat m))
      (continuous_poly_smeared_pair (a_lat m) (φ_lat m) (hcont m) fFlat Pre hPre_cont)
      (continuous_poly_smeared_pair (a_lat m) (φ_lat m) (hcont m) fFlat Pim hPim_cont)).symm
    rw [hadd_ym]
    let termPQ : Fin M → Fin M → (Link4D (cube4 (N_lat m)) → G) → ℝ := fun p q U ↦
      ((α p).re * (α q).re + (α p).im * (α q).im) *
        ((∏ i : Fin (C p).r,
            smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn ((C p).f i)) U) *
          (∏ j : Fin (C q).r,
            smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) ((C q).f j) U))
    have hcont_termPQ : ∀ (p q : Fin M), Continuous (termPQ p q) := fun p q ↦
      continuous_const.mul ((hcont_prod p).mul (hcont_prodR q))
    have hexpand : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        Pre (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn (fFlat k)) U) *
          Pre (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (fFlat k) U) +
        Pim (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn (fFlat k)) U) *
          Pim (fun k ↦ smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (fFlat k) U)) =
        fun U ↦ ∑ p ∈ (Finset.univ : Finset (Fin M)),
          ∑ q ∈ (Finset.univ : Finset (Fin M)), termPQ p q U := by
      funext U
      dsimp only [Pre, Pim, termPQ]
      simp_rw [hfFlat_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hexpand, Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ
      (fun p U ↦ ∑ q ∈ (Finset.univ : Finset (Fin M)), termPQ p q U)
      (fun p _ ↦ continuous_finsetSum _ fun q _ ↦ hcont_termPQ p q)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ (termPQ p)
      (fun q _ ↦ hcont_termPQ p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [termPQ]
    rw [latticeSchwinger_timeOrderedOSPair hs (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (φ_lat m) (hcont m) (C p) (C q),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m) (cube4 (N_lat m))]
    set E := ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦
      (∏ i : Fin (C p).r, smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) (reflFn ((C p).f i)) U) *
        (∏ j : Fin (C q).r, smeared (cube4 (N_lat m)) (a_lat m) (φ_lat m) ((C q).f j) U))
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hsum_eq]
  linarith

end AllOrderOSPositivity

/-! ## Part 5. Two-sided diagonal-explosion control (`diagonal_explosion_*`) -/

/-- Explicit measurable kernel sequence that explodes like `(m + 1) ^ 4` inside the shrinking
    coincidence tube `‖x 0 - x 1‖² < (m + 1)⁻²` at `n = 2` (and vanishes for `n ≠ 2`). -/
def diagExplosionKernel (m n : ℕ) (x : SpacetimeN n) : ℝ :=
  if h : n = 2 then
    ({y : SpacetimeN 2 |
      euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2}).indicator
      (fun _ ↦ ((m : ℝ) + 1) ^ 4) (h ▸ x)
  else 0

lemma diagExplosionKernel_two (m : ℕ) (x : SpacetimeN 2) :
    diagExplosionKernel m 2 x =
      ({y : SpacetimeN 2 |
        euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2}).indicator
        (fun _ : SpacetimeN 2 ↦ ((m : ℝ) + 1) ^ 4) x := rfl

lemma diagExplosionKernel_ne_two (m : ℕ) {n : ℕ} (hn : n ≠ 2) (x : SpacetimeN n) :
    diagExplosionKernel m n x = 0 := by
  unfold diagExplosionKernel
  split_ifs with h2
  · exact (hn h2).elim
  · rfl

lemma measurable_diagExplosionKernel (m n : ℕ) : Measurable (diagExplosionKernel m n) := by
  by_cases h : n = 2
  · subst h
    have heq : diagExplosionKernel m 2 =
        ({y : SpacetimeN 2 |
          euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2}).indicator
          (fun _ ↦ ((m : ℝ) + 1) ^ 4) :=
      funext (diagExplosionKernel_two m)
    rw [heq]
    have hopen : IsOpen {y : SpacetimeN 2 |
        euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2} :=
      isOpen_lt (continuous_euclidNormSq4.comp ((continuous_apply 0).sub (continuous_apply 1)))
        continuous_const
    exact measurable_const.indicator hopen.measurableSet
  · have heq : diagExplosionKernel m n = fun _ ↦ 0 := funext (diagExplosionKernel_ne_two m h)
    rw [heq]
    exact measurable_const

/-- **NEGATIVE CONTROL (`diagonal_explosion_refutes_global_bound`):**
    `diagExplosionKernel` admits NO uniform coincidence-inclusive bound `C` at order `n = 2`,
    so `ClaySpecCompactness4D.exists_subseq_tendsto_latticeSchwinger`'s uniform bound hypothesis
    cannot hold. -/
theorem diagonal_explosion_refutes_global_bound :
    ¬ ∃ C : ℝ, ∀ (m : ℕ) (x : SpacetimeN 2), |diagExplosionKernel m 2 x| ≤ C := by
  rintro ⟨C, hC⟩
  let m : ℕ := Nat.ceil (max 0 C) + 1
  have h0 := hC m 0
  have hmem : (0 : SpacetimeN 2) ∈
      {y : SpacetimeN 2 | euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2} := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_self, euclidNormSq4, sq, mul_zero,
      Finset.sum_const_zero]
    positivity
  have hval : diagExplosionKernel m 2 0 = ((m : ℝ) + 1) ^ 4 := by
    rw [diagExplosionKernel_two]
    exact Set.indicator_of_mem hmem (fun _ : SpacetimeN 2 ↦ ((m : ℝ) + 1) ^ 4)
  rw [hval, abs_of_pos (by positivity)] at h0
  have hm1 : max 0 C + 1 ≤ (m : ℝ) := by
    dsimp only [m]
    push_cast
    linarith [Nat.le_ceil (max 0 C)]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [le_max_left (0 : ℝ) C]
  have hp4 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 4 := le_self_pow₀ hm_ge (by decide)
  linarith [le_max_right (0 : ℝ) C]

/-- **POSITIVE CONTROL (`diagonal_explosion_admitted_offDiag`):**
    Despite blowing up like `(m + 1) ^ 4` on the diagonal `x 0 = x 1`, `diagExplosionKernel`
    satisfies all hypotheses of `exists_subseq_offDiag_kernel_pairing` (with `M n δ = 0`) and
    converges along a strictly increasing subsequence on `OffDiagSchwartzSubmodule n` for every `n`. -/
theorem diagonal_explosion_admitted_offDiag :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n,
            F.1 x * ((diagExplosionKernel (ν k) n x : ℝ) : ℂ)) atTop (𝓝 (S n F))) ∧
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n), S n F = 0) := by
  have hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, |diagExplosionKernel m n x| ≤ 0 := by
    intro n δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / δ), fun m hm x hx ↦ ?_⟩
    by_cases hn : n = 2
    · subst hn
      have h1 : 1 / δ < (m : ℝ) + 1 := by
        have hc : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
        have hm' : (Nat.ceil (1 / δ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hpos : 0 < (m : ℝ) + 1 := by positivity
      have hsep_lt : 1 / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hpos]
        have hmul : (1 / δ) * δ < ((m : ℝ) + 1) * δ := mul_lt_mul_of_pos_right h1 hδ
        rw [one_div_mul_cancel hδ.ne'] at hmul
        linarith
      have hsq_lt : (1 / ((m : ℝ) + 1)) ^ 2 < δ ^ 2 :=
        pow_lt_pow_left₀ hsep_lt (by positivity) (by decide)
      have hnot : x ∉ {y : SpacetimeN 2 |
          euclidNormSq4 (y 0 - y 1) < (1 / ((m : ℝ) + 1)) ^ 2} := by
        simp only [Set.mem_ofPred_eq, not_lt]
        exact hsq_lt.le.trans (hx 0 1 (by decide))
      have hval0 : diagExplosionKernel m 2 x = 0 := by
        rw [diagExplosionKernel_two]
        exact Set.indicator_of_notMem hnot (fun _ : SpacetimeN 2 ↦ ((m : ℝ) + 1) ^ 4)
      rw [hval0, abs_zero]
    · rw [diagExplosionKernel_ne_two m hn, abs_zero]
  obtain ⟨ν, hν, S, hconv, hbound⟩ :=
    exists_subseq_offDiag_kernel_pairing diagExplosionKernel measurable_diagExplosionKernel
      (fun _ _ ↦ 0) hoff
  refine ⟨ν, hν, S, hconv, fun n F ↦ ?_⟩
  obtain ⟨δ, R, hsep⟩ := F.2
  have hb := hbound n hsep.1 F (fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx)
  rw [max_self, zero_mul, norm_le_zero_iff] at hb
  exact hb

end

end Aperanton.OffDiagSchwingerCompactness4D
