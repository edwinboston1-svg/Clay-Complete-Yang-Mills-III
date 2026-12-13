/-
  Aperanton/BalabanMultiscaleDescent4D.lean — Blueprint Module 3 (2026-11-18 Blueprint Step I.1):
  CONCRETE FINITE-BOX DIRICHLET VS PERIODIC LAPLACIANS, FINITE-MATRIX COMBES–THOMAS EXPONENTIAL
  RESOLVENT DECAY, 1-LOOP & 2-LOOP DYADIC (L = 2) ASYMPTOTIC-FREEDOM RECURSION, AND GEOMETRIC
  REMAINDER SUMMABILITY FOR EXISTING KERNEL RG CONTRACTS.

  Serves: `DOCS/III-BALABAN-MULTISCALE-FIBRE-SLOPE-4D-PREREGISTRATION.md`
  (committed FIRST at `4165f92eec`, Section 6 peer audit `9cd78f3329`, Section 7 addendum `49a96e947c`).
  Seat `ym-rg-fibre`, 2026-11-18.

  LABEL DISAMBIGUATION (Section 6 item 6 / Section 7 item 6):
  All labels (`Step I.1`, `BM1–BM5`) in this module refer to the 2026-11-18 blueprint plan, NOT to
  `ClaySpec` section labels (`CP-10` of §§76/78/83, `K57` of `ClaySpecMeanCluster4D`, `E1–E7` of §56,
  or `UR1–UR6` of `RungOrbitUnboundedCold4D`).

  WHAT THIS MODULE PROVES UNCONDITIONALLY FROM `[propext, Classical.choice, Quot.sound]`:
  - **Section 1 (Concrete Finite-Box Dirichlet vs Periodic Laplacians on `Fin L` & 4D Open Cylinder):**
    Defines concrete matrices `dirichletLap1D L` (`Bᵀ B` via open-boundary incidence) and
    `periodicLap1D L` (`Pᵀ P` via cyclic-boundary incidence) on `Matrix (Fin L) (Fin L) ℝ`.
    Proves Hermitian symmetry, exact discrete gradient energy identities, concrete discrete Poincaré
    coercivity `(2 / (L * (L + 1))) * ∑ (v k)² ≤ vᵀ (dirichletLap1D L) v` and eigenvalue lower bound
    `2 / (L * (L + 1)) ≤ λ_i(dirichletLap1D L)` for every `L ≥ 1`, invertibility
    `IsUnit (dirichletLap1D L + m² • 1).det` for ALL `m : ℝ` (including `m = 0`), and concrete
    4D open-cylinder Kronecker-sum coercivity (`openCylinderLap4D_coercive`).
    Contrasts two-sidedly with `periodicLap1D L`, which annihilates the nonzero constant mode
    (`periodicLap1D L *ᵥ const1 = 0`, `det (periodicLap1D L) = 0`), whereas `const1ᵀ (dirichletLap1D L) const1 = 2 > 0`.
  - **Section 2 (Concrete Finite-Matrix Combes–Thomas Exponential Resolvent Decay):**
    Proves `combesThomas_matrix_resolvent_exp_decay` for ANY coercive nearest-neighbor matrix
    `A : Matrix (Fin L) (Fin L) ℝ` (`δ > 0`, off-diagonal bound `J ≥ 0`, boost `2 (e^γ - 1) J ≤ δ / 2`):
    `IsUnit A.det` and `∀ x y : Fin L, |(A⁻¹) x y| ≤ (2 / δ) * exp(-γ * |(x : ℝ) - (y : ℝ)|)`.
    Instantiates directly on `dirichletLap1D L + m² • 1` both uniformly in `L` for `m ≠ 0`
    (`dirichletResolvent_exp_decay_massive`) and at `m = 0` (`dirichletResolvent_exp_decay_massless`),
    contrasted with `periodic_torus_has_strictly_positive_image_tail` (`BalabanSeamCancellation4D.oddImageTail_zero`).
  - **Section 3 (Exact 1-Loop & 2-Loop Dyadic `L = 2` Asymptotic-Freedom Coupling Recursion):**
    Proves universal `2 ≤ R.dualCoxeter` across every valid `CompactSimpleRootType`, strict 2-loop
    acceleration `dyadicOneLoopStep < dyadicTwoLoopStep`, universal 2-loop dyadic ratio
    `51 / (121 * Real.log 2)`, exact finite step-count bounds from `β₀` to `β_cross < β₀`, verified
    `SU(2)` (`2236 < k < 2237`) & `SU(3)` (`1491 < k < 1492`) pins at `β₀ = 144` (composing
    `ConditionedFibreCAP4D.dyadic_steps_at_144`), 2-loop reaching `β_cross` within the 1-loop budget,
    and the two-sided abelian `U(1)` (`h^∨ = 0`) no-descent refusal.
  - **Section 4 (Fixed-Time `chainDefect` Contrast & Geometric Remainder Helpers for Kernel Contracts):**
    Records the fixed-temporal-extent `chainDefect` per-site scaling contrast (explicitly NOT
    `swapDefect4D_density`: kernel `swapDefect4D` scales time with space and is never divided by `(2N)³`),
    and provides pure non-bundled geometric-sum and linear-drift lemmas directly feeding
    `MassGapChain.InterfaceIRung3.hε_sum` (`≤ 3 / 1600`) and `BalabanDefectDescent4D.SingleStep13AryRGContract`
    (`3 / 1600 < 27 / 2800`), without introducing any bundled bridge structure and without duplicating
    `RungOrbitUnboundedCold4D`.

  WHAT THIS MODULE IS NOT (LAW 51):
  This module proves finite-matrix spectral/Combes–Thomas bounds, perturbative 1-loop/2-loop dyadic
  coupling arithmetic, and geometric-sum lemmas. It does NOT construct a non-perturbative 4D
  block-averaging RG step on `wilsonPartition4D`, does NOT inhabit `InterfaceIRung3` with an
  unbounded orbit or `SingleStep13AryRGContract`, and does NOT prove `(UNB)` or the 4D continuum
  Yang–Mills mass gap.
-/
import Aperanton.BalabanDefectDescent4D
import Aperanton.BalabanSeamCancellation4D
import Aperanton.ConditionedFibreCAP4D
import Aperanton.TraceTwoPointAmplitude4D
import Aperanton.MassGapChain
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.TempleKatoFeynmanHellmann4D
import Aperanton.RungOrbitUnboundedCold4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

namespace Aperanton.BalabanMultiscaleDescent4D

open Finset Real Filter Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BalabanUVMultiscale Aperanton.BalabanDefectDescent4D
open Aperanton.BalabanSeamCancellation4D Aperanton.ConditionedFibreCAP4D
open Aperanton.TraceAmplitude Aperanton.AllCompactSimpleLieGroups
open Aperanton.PerturbativeUVDriftCone4D Aperanton.RungOrbitUnboundedCold4D
open Aperanton.UnboundedCold Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.VerticalCurvatureConstruct

noncomputable section

/-! ## Section 1: Concrete Finite-Box Dirichlet vs Periodic Laplacians (`Fin L` & 4D Cylinder) -/

/-- Real quadratic form `vᵀ A v = ∑ i, ∑ j, v i * A i j * v j` of a finite matrix `A`. -/
def quadFormMat {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, v i * A i j * v j

/-- Open-boundary discrete gradient incidence entry `(B_Dir)_{e, i}` on `L` interior sites and
    `L + 1` edges (zero Dirichlet boundary values at sites `-1` and `L`). -/
def dirEdge (L : ℕ) (e : Fin (L + 1)) (i : Fin L) : ℝ :=
  (if e.val = i.val then 1 else 0) - (if e.val = i.val + 1 then 1 else 0)

/-- Concrete `L × L` 1D discrete Dirichlet negative Laplacian `(-Δ_Dir) = B_Dirᵀ * B_Dir`. -/
def dirichletLap1D (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ ∑ e : Fin (L + 1), dirEdge L e i * dirEdge L e j

/-- Periodic-boundary discrete gradient incidence entry `(B_Per)_{e, i}` on the discrete circle `Fin L`. -/
def perEdge (L : ℕ) (e i : Fin L) : ℝ :=
  (if i = e then 1 else 0) - (if i.val = (e.val + 1) % L then 1 else 0)

/-- Concrete `L × L` 1D discrete periodic negative Laplacian `(-Δ_Per) = B_Perᵀ * B_Per`. -/
def periodicLap1D (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦ ∑ e : Fin L, perEdge L e i * perEdge L e j

/-- Exact tridiagonal entries of `dirichletLap1D L`: `2` on the diagonal, `-1` on nearest
    neighbors `|i - j| = 1`, and `0` elsewhere. -/
theorem dirichletLap1D_apply (L : ℕ) (i j : Fin L) :
    dirichletLap1D L i j =
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0 := by
  unfold dirichletLap1D dirEdge
  simp only [Matrix.of_apply]
  have h1 : ∀ e : Fin (L + 1),
      ((if e.val = i.val then (1 : ℝ) else 0) - (if e.val = i.val + 1 then 1 else 0)) *
        ((if e.val = j.val then 1 else 0) - (if e.val = j.val + 1 then 1 else 0)) =
      (if e.val = i.val ∧ e.val = j.val then (1 : ℝ) else 0) -
      (if e.val = i.val ∧ e.val = j.val + 1 then 1 else 0) -
      (if e.val = i.val + 1 ∧ e.val = j.val then 1 else 0) +
      (if e.val = i.val + 1 ∧ e.val = j.val + 1 then 1 else 0) := by
    intro e
    by_cases h1 : e.val = i.val <;> by_cases h2 : e.val = i.val + 1 <;>
      by_cases h3 : e.val = j.val <;> by_cases h4 : e.val = j.val + 1 <;>
      simp [h1, h2, h3, h4] <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_eq : ∀ (a b : ℕ) (ha : a < L + 1),
      (∑ e : Fin (L + 1), if e.val = a ∧ e.val = b then (1 : ℝ) else 0) =
        if a = b then 1 else 0 := by
    intro a b ha
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro e _ hne
        have : e.val ≠ a := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have : ¬ (e.val = a ∧ e.val = b) := fun h ↦ hab (h.1.symm.trans h.2)
      simp [this]
  rw [hsum_eq i.val j.val (by omega), hsum_eq i.val (j.val + 1) (by omega),
    hsum_eq (i.val + 1) j.val (by omega), hsum_eq (i.val + 1) (j.val + 1) (by omega)]
  by_cases hij : i = j
  · subst hij
    simp
    norm_num
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hup : i.val + 1 = j.val
    · have hdn : i.val ≠ j.val + 1 := by omega
      simp [hij, hne, hup, hdn]
    · by_cases hdn : j.val + 1 = i.val
      · simp [hij, hne, hup, hdn]
      · have hdn' : i.val ≠ j.val + 1 := fun h ↦ hdn h.symm
        simp [hij, hne, hup, hdn, hdn']

/-- `dirichletLap1D L` is real symmetric (`IsHermitian`). -/
theorem dirichletLap1D_isHermitian (L : ℕ) : (dirichletLap1D L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, dirichletLap1D, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- `periodicLap1D L` is real symmetric (`IsHermitian`). -/
theorem periodicLap1D_isHermitian (L : ℕ) : (periodicLap1D L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, periodicLap1D, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- Exact discrete Dirichlet gradient energy identity:
    `vᵀ (dirichletLap1D L) v = ∑ e : Fin (L + 1), (∑ i : Fin L, dirEdge L e i * v i)²`. -/
theorem dirichletLap1D_quadForm_eq_energy (L : ℕ) (v : Fin L → ℝ) :
    quadFormMat (dirichletLap1D L) v =
      ∑ e : Fin (L + 1), (∑ i : Fin L, dirEdge L e i * v i) ^ 2 := by
  unfold quadFormMat dirichletLap1D
  simp only [Matrix.of_apply]
  have h1 : ∀ e : Fin (L + 1),
      (∑ i : Fin L, dirEdge L e i * v i) ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L, v i * (dirEdge L e i * dirEdge L e j) * v j := by
    intro e
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1]
  calc (∑ i : Fin L, ∑ j : Fin L, v i * (∑ e : Fin (L + 1), dirEdge L e i * dirEdge L e j) * v j)
      = ∑ i : Fin L, ∑ j : Fin L, ∑ e : Fin (L + 1), v i * (dirEdge L e i * dirEdge L e j) * v j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin L, ∑ e : Fin (L + 1), ∑ j : Fin L, v i * (dirEdge L e i * dirEdge L e j) * v j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ e : Fin (L + 1), ∑ i : Fin L, ∑ j : Fin L, v i * (dirEdge L e i * dirEdge L e j) * v j :=
        Finset.sum_comm

/-- Exact discrete periodic gradient energy identity:
    `vᵀ (periodicLap1D L) v = ∑ e : Fin L, (v e - v ((e + 1) mod L))²`. -/
theorem periodicLap1D_quadForm_eq_energy (L : ℕ) (v : Fin L → ℝ) :
    quadFormMat (periodicLap1D L) v =
      ∑ e : Fin L, (v e - v ⟨(e.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h0; subst h0; exact Fin.elim0 e))⟩) ^ 2 := by
  unfold quadFormMat periodicLap1D
  simp only [Matrix.of_apply]
  have hedge : ∀ e : Fin L,
      (∑ i : Fin L, perEdge L e i * v i) =
        v e - v ⟨(e.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h0; subst h0; exact Fin.elim0 e))⟩ := by
    intro e
    unfold perEdge
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin L, (if i = e then (1 : ℝ) else 0) * v i) = v e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro i _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ e) hmem
    have hnext_lt : (e.val + 1) % L < L := Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h0; subst h0; exact Fin.elim0 e))
    have h2 : (∑ i : Fin L, (if i.val = (e.val + 1) % L then (1 : ℝ) else 0) * v i) =
        v ⟨(e.val + 1) % L, hnext_lt⟩ := by
      rw [Finset.sum_eq_single ⟨(e.val + 1) % L, hnext_lt⟩]
      · simp
      · intro i _ hne
        have : i.val ≠ (e.val + 1) % L := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h1, h2]
  have hsq : ∀ e : Fin L,
      (∑ i : Fin L, perEdge L e i * v i) ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L, v i * (perEdge L e i * perEdge L e j) * v j := by
    intro e
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∑ i : Fin L, ∑ j : Fin L, v i * (∑ e : Fin L, perEdge L e i * perEdge L e j) * v j)
      = ∑ i : Fin L, ∑ j : Fin L, ∑ e : Fin L, v i * (perEdge L e i * perEdge L e j) * v j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin L, ∑ e : Fin L, ∑ j : Fin L, v i * (perEdge L e i * perEdge L e j) * v j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ e : Fin L, ∑ i : Fin L, ∑ j : Fin L, v i * (perEdge L e i * perEdge L e j) * v j :=
        Finset.sum_comm
    _ = ∑ e : Fin L, (∑ i : Fin L, perEdge L e i * v i) ^ 2 := by
        refine Finset.sum_congr rfl fun e _ ↦ (hsq e).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ ↦ by rw [hedge e]

/-- Discrete fundamental theorem of calculus on `Fin L`:
    every site value `v k` equals the telescoping sum of open-boundary differences over `e ≤ k`. -/
lemma dirichlet_telescope (L : ℕ) (v : Fin L → ℝ) (k : Fin L) :
    v k = ∑ e ∈ Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val),
      (∑ i : Fin L, dirEdge L e i * v i) := by
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin L,
      (∑ e ∈ Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val), dirEdge L e i * v i) =
        if i = k then v k else 0 := by
    intro i
    unfold dirEdge
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hA : (∑ e ∈ Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val),
        (if e.val = i.val then (1 : ℝ) else 0) * v i) =
        if i.val ≤ k.val then v i else 0 := by
      by_cases hik : i.val ≤ k.val
      · simp only [hik, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp
        · intro e _ hne
          have : e.val ≠ i.val := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro hmem
          have hgoal : (⟨i.val, by omega⟩ : Fin (L + 1)) ∈
              Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
          exact absurd hgoal hmem
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hek : e.val ≤ k.val := (Finset.mem_filter.mp he).2
        have : e.val ≠ i.val := by omega
        simp [this]
    have hB : (∑ e ∈ Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val),
        (if e.val = i.val + 1 then (1 : ℝ) else 0) * v i) =
        if i.val + 1 ≤ k.val then v i else 0 := by
      by_cases hik : i.val + 1 ≤ k.val
      · simp only [hik, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp
        · intro e _ hne
          have : e.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro hmem
          have hgoal : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) ∈
              Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
          exact absurd hgoal hmem
      · simp only [hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hek : e.val ≤ k.val := (Finset.mem_filter.mp he).2
        have : e.val ≠ i.val + 1 := by omega
        simp [this]
    rw [hA, hB]
    by_cases hik : i = k
    · subst hik
      have h2 : ¬ (i.val + 1 ≤ i.val) := by omega
      simp [h2]
    · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
      by_cases hle : i.val ≤ k.val
      · have hle1 : i.val + 1 ≤ k.val := by omega
        simp [hik, hle, hle1]
      · have hle1 : ¬ (i.val + 1 ≤ k.val) := by omega
        simp [hik, hle, hle1]
  simp_rw [hinner]
  simp

/-- Cardinality of `{e : Fin (L + 1) | e.val ≤ k.val}` equals `k.val + 1`. -/
lemma card_filter_le_fin (L : ℕ) (k : Fin L) :
    (Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val)).card = k.val + 1 := by
  have hbij : (Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val)).card =
      (Finset.range (k.val + 1)).card := by
    refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
    · intro e he
      have hle : e.val ≤ k.val := (Finset.mem_filter.mp he).2
      exact Finset.mem_range.mpr (by omega)
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro n hn
      have hlt : n < k.val + 1 := Finset.mem_range.mp hn
      refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp
      omega
  rw [hbij, Finset.card_range]

/-- Triangular number identity over `Fin L`: `∑ k : Fin L, (k.val + 1 : ℝ) = L * (L + 1) / 2`. -/
lemma sum_fin_succ_cast (L : ℕ) :
    (∑ k : Fin L, ((k.val + 1 : ℕ) : ℝ)) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- **Concrete Discrete Poincaré Spectral Gap (`dirichletLap1D_coercive`):**
    For EVERY finite box side `L ≥ 1` and EVERY vector `v : Fin L → ℝ`,
    `(2 / (L * (L + 1))) * ∑ k, (v k)² ≤ vᵀ (dirichletLap1D L) v`. -/
theorem dirichletLap1D_coercive {L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) :
    (2 / ((L : ℝ) * ((L : ℝ) + 1))) * (∑ k : Fin L, (v k) ^ 2) ≤
      quadFormMat (dirichletLap1D L) v := by
  rw [dirichletLap1D_quadForm_eq_energy]
  set E : ℝ := ∑ e : Fin (L + 1), (∑ i : Fin L, dirEdge L e i * v i) ^ 2
  have hpt : ∀ k : Fin L, (v k) ^ 2 ≤ ((k.val + 1 : ℕ) : ℝ) * E := by
    intro k
    let S : Finset (Fin (L + 1)) := Finset.univ.filter (fun e : Fin (L + 1) ↦ e.val ≤ k.val)
    have htel := dirichlet_telescope L v k
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun e ↦ ∑ i : Fin L, dirEdge L e i * v i)
    rw [← htel, card_filter_le_fin L k] at hcs
    have hsub : (∑ e ∈ S, (∑ i : Fin L, dirEdge L e i * v i) ^ 2) ≤ E :=
      Finset.sum_le_univ_sum_of_nonneg fun e ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
  have hsum : (∑ k : Fin L, (v k) ^ 2) ≤ ((L : ℝ) * ((L : ℝ) + 1) / 2) * E := by
    calc (∑ k : Fin L, (v k) ^ 2)
        ≤ ∑ k : Fin L, ((k.val + 1 : ℕ) : ℝ) * E := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (∑ k : Fin L, ((k.val + 1 : ℕ) : ℝ)) * E := by rw [← Finset.sum_mul]
      _ = ((L : ℝ) * ((L : ℝ) + 1) / 2) * E := by rw [sum_fin_succ_cast]
  have hden : (0 : ℝ) < (L : ℝ) * ((L : ℝ) + 1) := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    positivity
  have h1 : (2 / ((L : ℝ) * ((L : ℝ) + 1))) * (∑ k : Fin L, (v k) ^ 2) ≤
      (2 / ((L : ℝ) * ((L : ℝ) + 1))) * (((L : ℝ) * ((L : ℝ) + 1) / 2) * E) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have h2 : (2 / ((L : ℝ) * ((L : ℝ) + 1))) * (((L : ℝ) * ((L : ℝ) + 1) / 2) * E) = E := by
    field_simp [hden.ne']
  linarith

/-- Every eigenvalue of `dirichletLap1D L` (`L ≥ 1`) satisfies `2 / (L * (L + 1)) ≤ λ_i`. -/
theorem dirichletLap1D_eigenvalue_ge {L : ℕ} (hL : 0 < L) (i : Fin L) :
    2 / ((L : ℝ) * ((L : ℝ) + 1)) ≤ (dirichletLap1D_isHermitian L).eigenvalues i := by
  set hH := dirichletLap1D_isHermitian L
  let v : Fin L → ℝ := fun k ↦ (hH.eigenvectorBasis i) k
  have hnorm : (∑ k : Fin L, (v k) ^ 2) = 1 := by
    have hu := hH.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, Real.norm_eq_abs, sq_abs] using hsq
  have heig : dirichletLap1D L *ᵥ v = hH.eigenvalues i • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis i
  have hquad : quadFormMat (dirichletLap1D L) v = hH.eigenvalues i := by
    unfold quadFormMat
    have hmul : ∀ k : Fin L, (∑ j : Fin L, v k * dirichletLap1D L k j * v j) =
        v k * (dirichletLap1D L *ᵥ v) k := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hmul, heig, Pi.smul_apply, smul_eq_mul]
    calc (∑ k : Fin L, v k * (hH.eigenvalues i * v k))
        = hH.eigenvalues i * ∑ k : Fin L, (v k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = hH.eigenvalues i := by rw [hnorm, mul_one]
  have hcoerc := dirichletLap1D_coercive hL v
  rw [hnorm, mul_one, hquad] at hcoerc
  exact hcoerc

/-- **Two-Sided Contrast (`periodicLap1D_zero_mode_vs_dirichlet`):**
    On the nonzero constant vector `const1 = fun _ ↦ 1` (`L ≥ 1`):
    1. `periodicLap1D L *ᵥ const1 = 0`, `quadFormMat (periodicLap1D L) const1 = 0`, and
       `Matrix.det (periodicLap1D L) = 0` (`λ₀(-Δ_Periodic) = 0`, singular!);
    2. On the exact same vector, `quadFormMat (dirichletLap1D L) const1 = 2 > 0`. -/
theorem periodicLap1D_zero_mode_vs_dirichlet {L : ℕ} (hL : 0 < L) :
    let const1 : Fin L → ℝ := fun _ ↦ 1
    periodicLap1D L *ᵥ const1 = 0 ∧
    quadFormMat (periodicLap1D L) const1 = 0 ∧
    (periodicLap1D L).det = 0 ∧
    quadFormMat (dirichletLap1D L) const1 = 2 := by
  intro const1
  have hper_q : quadFormMat (periodicLap1D L) const1 = 0 := by
    rw [periodicLap1D_quadForm_eq_energy]
    simp [const1]
  have hper_mv : periodicLap1D L *ᵥ const1 = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, periodicLap1D, Matrix.of_apply, const1, mul_one,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsum0 : (∑ j : Fin L, perEdge L e j) = 0 := by
      unfold perEdge
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin L, if j = e then (1 : ℝ) else 0) = 1 := by simp
      have hnext_lt : (e.val + 1) % L < L := Nat.mod_lt _ hL
      have h2 : (∑ j : Fin L, if j.val = (e.val + 1) % L then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨(e.val + 1) % L, hnext_lt⟩]
        · simp
        · intro j _ hne
          have : j.val ≠ (e.val + 1) % L := fun h ↦ hne (Fin.ext h)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2, sub_self]
    rw [hsum0, mul_zero]
  have hdet0 : (periodicLap1D L).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨const1, ?_, hper_mv⟩
    intro h0
    have h1 : const1 ⟨0, hL⟩ = 0 := congrFun h0 ⟨0, hL⟩
    simp [const1] at h1
  have hdir_q : quadFormMat (dirichletLap1D L) const1 = 2 := by
    rw [dirichletLap1D_quadForm_eq_energy]
    have hterm : ∀ e : Fin (L + 1),
        (∑ i : Fin L, dirEdge L e i * const1 i) ^ 2 =
          if e.val = 0 ∨ e.val = L then 1 else 0 := by
      intro e
      simp only [const1, mul_one]
      unfold dirEdge
      rw [Finset.sum_sub_distrib]
      have hA : (∑ i : Fin L, if e.val = i.val then (1 : ℝ) else 0) =
          if e.val < L then 1 else 0 := by
        by_cases he : e.val < L
        · simp only [he, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨e.val, he⟩]
          · simp
          · intro i _ hne
            have : e.val ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [he, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have : e.val ≠ i.val := by omega
          simp [this]
      have hB : (∑ i : Fin L, if e.val = i.val + 1 then (1 : ℝ) else 0) =
          if 0 < e.val then 1 else 0 := by
        by_cases he : 0 < e.val
        · simp only [he, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨e.val - 1, by omega⟩]
          · split_ifs
            · rfl
            · dsimp at *; omega
          · intro i _ hne
            have hne' : i.val ≠ e.val - 1 := fun h ↦ hne (Fin.ext h)
            split_ifs
            · omega
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [he, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs
          · omega
          · rfl
      rw [hA, hB]
      have heLt : e.val < L + 1 := e.isLt
      split_ifs <;> first | omega | norm_num
    simp_rw [hterm]
    have hsplit : ∀ e : Fin (L + 1),
        (if e.val = 0 ∨ e.val = L then (1 : ℝ) else 0) =
          (if e.val = 0 then 1 else 0) + (if e.val = L then 1 else 0) := by
      intro e
      split_ifs <;> first | omega | norm_num
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs0 : (∑ e : Fin (L + 1), if e.val = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos L⟩]
      · simp
      · intro e _ hne
        have : e.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsL : (∑ e : Fin (L + 1), if e.val = L then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨L, Nat.lt_succ_self L⟩]
      · simp
      · intro e _ hne
        have : e.val ≠ L := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hs0, hsL]
    norm_num
  exact ⟨hper_mv, hper_q, hdet0, hdir_q⟩

/-- **Concrete 4D Open-Cylinder Kronecker-Sum Laplacian Coercivity (`openCylinderLap4D_coercive`):**
    On any finite 4D open cylinder `Fin T × Fin N × Fin N × Fin N` (`0 < T`), taking Dirichlet
    boundary conditions along the open coordinate `Fin T` and periodic boundary conditions along
    the three transverse spatial coordinates `Fin N × Fin N × Fin N` yields an unconditionally
    coercive 4D Laplacian with positive spectral gap `≥ 2 / (T * (T + 1)) > 0`! -/
theorem openCylinderLap4D_coercive {T N : ℕ} (hT : 0 < T)
    (v : Fin T → Fin N → Fin N → Fin N → ℝ) :
    (2 / ((T : ℝ) * ((T : ℝ) + 1))) *
        (∑ t : Fin T, ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, (v t x y z) ^ 2) ≤
      (∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        quadFormMat (dirichletLap1D T) (fun t ↦ v t x y z)) +
      (∑ t : Fin T, ∑ y : Fin N, ∑ z : Fin N,
        quadFormMat (periodicLap1D N) (fun x ↦ v t x y z)) +
      (∑ t : Fin T, ∑ x : Fin N, ∑ z : Fin N,
        quadFormMat (periodicLap1D N) (fun y ↦ v t x y z)) +
      (∑ t : Fin T, ∑ x : Fin N, ∑ y : Fin N,
        quadFormMat (periodicLap1D N) (fun z ↦ v t x y z)) := by
  have hper_nn : ∀ (w : Fin N → ℝ), 0 ≤ quadFormMat (periodicLap1D N) w := fun w ↦ by
    rw [periodicLap1D_quadForm_eq_energy]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx_nn : 0 ≤ ∑ t : Fin T, ∑ y : Fin N, ∑ z : Fin N,
      quadFormMat (periodicLap1D N) (fun x ↦ v t x y z) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hper_nn _
  have hy_nn : 0 ≤ ∑ t : Fin T, ∑ x : Fin N, ∑ z : Fin N,
      quadFormMat (periodicLap1D N) (fun y ↦ v t x y z) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hper_nn _
  have hz_nn : 0 ≤ ∑ t : Fin T, ∑ x : Fin N, ∑ y : Fin N,
      quadFormMat (periodicLap1D N) (fun z ↦ v t x y z) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hper_nn _
  have hdir_sum :
      (2 / ((T : ℝ) * ((T : ℝ) + 1))) *
          (∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, ∑ t : Fin T, (v t x y z) ^ 2) ≤
        ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
          quadFormMat (dirichletLap1D T) (fun t ↦ v t x y z) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
    rw [← Finset.mul_sum]
    exact dirichletLap1D_coercive hT (fun t ↦ v t x y z)
  have hcomm :
      (∑ t : Fin T, ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, (v t x y z) ^ 2) =
        ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N, ∑ t : Fin T, (v t x y z) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  rw [hcomm]
  linarith

/-! ## Section 2: Concrete Finite-Matrix Combes–Thomas Exponential Resolvent Decay -/

/-- Exponential similarity boost `W_s * A * W_{-s}` for `W_s = diag(e^{s i})` on `Fin L`. -/
def expBoostMat {L : ℕ} (s : ℝ) (A : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) * A *
    Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ)))

lemma expBoostMat_apply {L : ℕ} (s : ℝ) (A : Matrix (Fin L) (Fin L) ℝ) (i j : Fin L) :
    expBoostMat s A i j = Real.exp (s * ((i.val : ℝ) - (j.val : ℝ))) * A i j := by
  unfold expBoostMat
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rw [show Real.exp (s * (i.val : ℝ)) * A i j * Real.exp (-s * (j.val : ℝ)) =
          (Real.exp (s * (i.val : ℝ)) * Real.exp (-s * (j.val : ℝ))) * A i j by ring,
        ← Real.exp_add]
      congr 2; ring
    · intro k _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro k _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

lemma expBoostMat_mul {L : ℕ} (s : ℝ) (A B : Matrix (Fin L) (Fin L) ℝ) :
    expBoostMat s A * expBoostMat s B = expBoostMat s (A * B) := by
  unfold expBoostMat
  have hcancel :
      Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ))) *
        Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ)) * Real.exp (s * (i.val : ℝ))) =
        fun _ ↦ (1 : ℝ) := by
      funext i
      rw [← Real.exp_add]
      have : -s * (i.val : ℝ) + s * (i.val : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [h1, Matrix.diagonal_one]
  calc (Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) * A *
          Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ)))) *
        (Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) * B *
          Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ))))
      = Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) * A *
          (Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ))) *
            Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ)))) *
          B * Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ))) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i : Fin L ↦ Real.exp (s * (i.val : ℝ))) * (A * B) *
          Matrix.diagonal (fun i : Fin L ↦ Real.exp (-s * (i.val : ℝ))) := by
        rw [hcancel, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

lemma expBoostMat_one {L : ℕ} (s : ℝ) : expBoostMat s (1 : Matrix (Fin L) (Fin L) ℝ) = 1 := by
  ext i j
  rw [expBoostMat_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Any coercive real matrix `A` (`δ * ∑ (v i)² ≤ vᵀ A v`, `δ > 0`) is unconditionally invertible. -/
theorem isUnit_det_of_coercive {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : ∀ v : Fin L → ℝ, δ * (∑ i : Fin L, (v i) ^ 2) ≤ quadFormMat A v) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hq0 : quadFormMat A v = 0 := by
    unfold quadFormMat
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul : (∑ j : Fin L, v i * A i j * v j) = v i * (A *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hv_zero, Pi.zero_apply, mul_zero]
  have hsum_le : δ * (∑ i : Fin L, (v i) ^ 2) ≤ 0 := by
    have h := hcoerc v; linarith
  have hsum_nn : 0 ≤ ∑ i : Fin L, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum_eq : ∑ i : Fin L, (v i) ^ 2 = 0 := by nlinarith
  have hv0 : v = 0 := by
    funext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (v k))).mp hsum_eq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hv_ne hv0

lemma abs_exp_sub_one_le_of_abs_eq {t γ : ℝ} (hγ : 0 ≤ γ) (ht : |t| = γ) :
    |Real.exp t - 1| ≤ Real.exp γ - 1 := by
  rcases eq_or_eq_neg_of_abs_eq ht with h | h
  · rw [h]
    have hge : 0 ≤ Real.exp γ - 1 := sub_nonneg.mpr (Real.one_le_exp hγ)
    rw [abs_of_nonneg hge]
  · rw [h]
    have hle : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hfac : 1 - Real.exp (-γ) = Real.exp (-γ) * (Real.exp γ - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [neg_sub, hfac]
    have hge : 0 ≤ Real.exp γ - 1 := sub_nonneg.mpr (Real.one_le_exp hγ)
    nlinarith [Real.exp_pos (-γ)]

/-- Boosted coercivity lemma: under nearest-neighbor support and `2 (e^γ - 1) J ≤ δ / 2`,
    `expBoostMat s A` (`|s| = γ`) stays coercive with gap `≥ δ / 2`. -/
lemma expBoostMat_coercive_half {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) {δ J γ s : ℝ}
    (hJ : 0 ≤ J) (hγ : 0 ≤ γ) (hs : |s| = γ)
    (hcoerc : ∀ v : Fin L → ℝ, δ * (∑ i : Fin L, (v i) ^ 2) ≤ quadFormMat A v)
    (hnn : ∀ i j : Fin L, ¬ (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) → A i j = 0)
    (hoff : ∀ i j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → |A i j| ≤ J)
    (hγ_small : 2 * (Real.exp γ - 1) * J ≤ δ / 2)
    (v : Fin L → ℝ) :
    (δ / 2) * (∑ i : Fin L, (v i) ^ 2) ≤ quadFormMat (expBoostMat s A) v := by
  have hdiff :
      quadFormMat A v - quadFormMat (expBoostMat s A) v =
        ∑ i : Fin L, ∑ j : Fin L,
          v i * ((1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j) * v j := by
    unfold quadFormMat
    simp_rw [expBoostMat_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  set C : ℝ := (Real.exp γ - 1) * J
  have hC_nn : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hγ)) hJ
  have hterm : ∀ i j : Fin L,
      v i * ((1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j) * v j ≤
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then
          C * (((v i) ^ 2 + (v j) ^ 2) / 2)
        else 0 := by
    intro i j
    by_cases hnbr : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp only [hnbr, ↓reduceIte]
      have habs_diff : |(i.val : ℝ) - (j.val : ℝ)| = 1 := by
        rcases hnbr with h1 | h2
        · have hcast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [hcast]; norm_num
        · have hcast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h2.symm
          rw [hcast]; norm_num
      have ht : |s * ((i.val : ℝ) - (j.val : ℝ))| = γ := by
        rw [abs_mul, hs, habs_diff, mul_one]
      have hexp := abs_exp_sub_one_le_of_abs_eq hγ ht
      have hexp' : |1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))| ≤ Real.exp γ - 1 := by
        rwa [abs_sub_comm]
      have hA := hoff i j hnbr
      have hcoef : |(1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j| ≤ C := by
        rw [abs_mul]
        exact mul_le_mul hexp' hA (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hγ))
      have hamgm : |v i * v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      calc v i * ((1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j) * v j
          ≤ |v i * ((1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j) * v j| := le_abs_self _
        _ = |(1 - Real.exp (s * ((i.val : ℝ) - (j.val : ℝ)))) * A i j| * |v i * v j| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ C * (((v i) ^ 2 + (v j) ^ 2) / 2) :=
            mul_le_mul hcoef hamgm (abs_nonneg _) hC_nn
    · simp only [hnbr, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hA0 : A i j = 0 := hnn i j (by tauto)
        simp [hA0]
  have hsum_nbr :
      (∑ i : Fin L, ∑ j : Fin L,
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then C * (((v i) ^ 2 + (v j) ^ 2) / 2) else 0) ≤
      2 * C * (∑ i : Fin L, (v i) ^ 2) := by
    have hsplit : ∀ i j : Fin L,
        (if i.val + 1 = j.val ∨ j.val + 1 = i.val then C * (((v i) ^ 2 + (v j) ^ 2) / 2) else 0) =
        (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) +
        (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v j) ^ 2 else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsym :
        (∑ i : Fin L, ∑ j : Fin L,
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v j) ^ 2 else 0) =
        ∑ i : Fin L, ∑ j : Fin L,
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [or_comm]
    rw [hsym]
    have hrow : ∀ i : Fin L,
        (∑ j : Fin L, if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) ≤
          C * (v i) ^ 2 := by
      intro i
      have hsub_le : ∀ j : Fin L,
          (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) ≤
          (if i.val + 1 = j.val then (C / 2) * (v i) ^ 2 else 0) +
          (if j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) := by
        intro j
        have hnn' : 0 ≤ (C / 2) * (v i) ^ 2 := by positivity
        split_ifs <;> first | linarith | omega
      have hsum1 : (∑ j : Fin L, if i.val + 1 = j.val then (C / 2) * (v i) ^ 2 else 0) ≤
          (C / 2) * (v i) ^ 2 := by
        by_cases hi : i.val + 1 < L
        · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · simp
          · intro j _ hne
            have : i.val + 1 ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hz : (∑ j : Fin L, if i.val + 1 = j.val then (C / 2) * (v i) ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have : i.val + 1 ≠ j.val := by omega
              simp [this]
          rw [hz]; positivity
      have hsum2 : (∑ j : Fin L, if j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) ≤
          (C / 2) * (v i) ^ 2 := by
        by_cases hi : 0 < i.val
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have : i.val - 1 + 1 = i.val := by omega
            simp [this]
          · intro j _ hne
            have hne' : j.val ≠ i.val - 1 := fun h ↦ hne (Fin.ext h)
            have : j.val + 1 ≠ i.val := by omega
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hz : (∑ j : Fin L, if j.val + 1 = i.val then (C / 2) * (v i) ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              have : j.val + 1 ≠ i.val := by omega
              simp [this]
          rw [hz]; positivity
      have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsub_le j
      rw [Finset.sum_add_distrib] at htot
      linarith
    have hsum_rows := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    rw [← Finset.mul_sum] at hsum_rows
    linarith
  have hdiff_le : quadFormMat A v - quadFormMat (expBoostMat s A) v ≤
      2 * C * (∑ i : Fin L, (v i) ^ 2) := by
    rw [hdiff]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans hsum_nbr
  have hsum_nn : 0 ≤ ∑ i : Fin L, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hbase := hcoerc v
  have hC_bound : 2 * C * (∑ i : Fin L, (v i) ^ 2) ≤ (δ / 2) * (∑ i : Fin L, (v i) ^ 2) :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hsum_nn
  linarith

/-- **Concrete Finite-Matrix Combes–Thomas Exponential Resolvent Decay Theorem:**
    For ANY finite nearest-neighbor matrix `A : Matrix (Fin L) (Fin L) ℝ` with coercivity gap
    `δ > 0` and nearest-neighbor hopping bound `|A i j| ≤ J`:
    1. `A` is unconditionally invertible (`IsUnit A.det`);
    2. For every `γ ≥ 0` satisfying `2 * (Real.exp γ - 1) * J ≤ δ / 2` and every `x, y : Fin L`,
       `|(A⁻¹) x y| ≤ (2 / δ) * Real.exp (-γ * |(x.val : ℝ) - (y.val : ℝ)|)`. -/
theorem combesThomas_matrix_resolvent_exp_decay {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    {δ J γ : ℝ} (hδ : 0 < δ) (hJ : 0 ≤ J) (hγ : 0 ≤ γ)
    (hcoerc : ∀ v : Fin L → ℝ, δ * (∑ i : Fin L, (v i) ^ 2) ≤ quadFormMat A v)
    (hnn : ∀ i j : Fin L, ¬ (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) → A i j = 0)
    (hoff : ∀ i j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → |A i j| ≤ J)
    (hγ_small : 2 * (Real.exp γ - 1) * J ≤ δ / 2) :
    IsUnit A.det ∧
    ∀ x y : Fin L,
      |A⁻¹ x y| ≤ (2 / δ) * Real.exp (-γ * |(x.val : ℝ) - (y.val : ℝ)|) := by
  have hunit : IsUnit A.det := isUnit_det_of_coercive A hδ hcoerc
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  refine ⟨hunit, fun x y ↦ ?_⟩
  have hboost_bound : ∀ s : ℝ, |s| = γ →
      Real.exp (s * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| ≤ 2 / δ := by
    intro s hs
    have hmul_s : expBoostMat s A * expBoostMat s A⁻¹ = 1 := by
      rw [expBoostMat_mul, hmul, expBoostMat_one]
    let v : Fin L → ℝ := fun i ↦ expBoostMat s A⁻¹ i y
    have hmv : expBoostMat s A *ᵥ v = fun i ↦ if i = y then 1 else 0 := by
      ext i
      have hcol : (expBoostMat s A * expBoostMat s A⁻¹) i y = (1 : Matrix (Fin L) (Fin L) ℝ) i y :=
        congrFun (congrFun hmul_s i) y
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v, Matrix.one_apply] using hcol
    have hq_eq : quadFormMat (expBoostMat s A) v = v y := by
      unfold quadFormMat
      have hrow : ∀ i : Fin L, (∑ j : Fin L, v i * expBoostMat s A i j * v j) =
          v i * (expBoostMat s A *ᵥ v) i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hrow, hmv]
      rw [Finset.sum_eq_single y]
      · simp
      · intro i _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ y) hmem
    have hco := expBoostMat_coercive_half A hJ hγ hs hcoerc hnn hoff hγ_small v
    rw [hq_eq] at hco
    have hvy_sq : (v y) ^ 2 ≤ ∑ i : Fin L, (v i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ y)
    have hvy_bound : v y ≤ 2 / δ := by
      by_contra hgt
      have h2 : (2 / δ) < v y := lt_of_not_ge hgt
      have h1 : (δ / 2) * (v y) ^ 2 ≤ v y :=
        le_trans (mul_le_mul_of_nonneg_left hvy_sq (by linarith)) hco
      have h3 : (0 : ℝ) < v y := lt_trans (div_pos two_pos hδ) h2
      have h4 : 1 < (δ / 2) * v y := by
        have hmul_pos := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < δ / 2 by linarith)
        have hcancel : (δ / 2) * (2 / δ) = 1 := by field_simp [hδ.ne']
        linarith
      nlinarith
    have hvx_sq : (v x) ^ 2 ≤ (2 / δ) ^ 2 := by
      have h1 : (v x) ^ 2 ≤ ∑ i : Fin L, (v i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ x)
      have h2 : (δ / 2) * (v x) ^ 2 ≤ 2 / δ :=
        le_trans (mul_le_mul_of_nonneg_left h1 (by linarith)) (hco.trans hvy_bound)
      have h3 : (v x) ^ 2 ≤ (2 / δ) * (2 / δ) := by
        have hm := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / δ by positivity)
        have hcancel : (2 / δ) * ((δ / 2) * (v x) ^ 2) = (v x) ^ 2 := by
          field_simp [hδ.ne']
        linarith
      simpa [sq] using h3
    have hvx_abs : |v x| ≤ 2 / δ := by
      have hsq : |v x| ^ 2 ≤ (2 / δ) ^ 2 := by simpa [sq_abs] using hvx_sq
      nlinarith [abs_nonneg (v x), div_pos two_pos hδ]
    have hvx_eq : |v x| = Real.exp (s * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| := by
      dsimp [v]
      rw [expBoostMat_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    rwa [hvx_eq] at hvx_abs
  rcases le_total (y.val : ℝ) (x.val : ℝ) with hle | hle
  · have hb := hboost_bound γ (abs_of_nonneg hγ)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmul_e := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-γ * ((x.val : ℝ) - (y.val : ℝ)))).le
    have hcancel : Real.exp (γ * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| *
        Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ))) = |A⁻¹ x y| := by
      rw [show Real.exp (γ * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| *
          Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ))) =
          (Real.exp (γ * ((x.val : ℝ) - (y.val : ℝ))) *
            Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ)))) * |A⁻¹ x y| by ring, ← Real.exp_add]
      have : γ * ((x.val : ℝ) - (y.val : ℝ)) + -γ * ((x.val : ℝ) - (y.val : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  · have hb := hboost_bound (-γ) (by rw [abs_neg, abs_of_nonneg hγ])
    have habs : |(x.val : ℝ) - (y.val : ℝ)| = -((x.val : ℝ) - (y.val : ℝ)) :=
      abs_of_nonpos (sub_nonpos.mpr hle)
    rw [habs]
    have hmul_e := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-γ * -((x.val : ℝ) - (y.val : ℝ)))).le
    have hcancel : Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| *
        Real.exp (-γ * -((x.val : ℝ) - (y.val : ℝ))) = |A⁻¹ x y| := by
      rw [show Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ))) * |A⁻¹ x y| *
          Real.exp (-γ * -((x.val : ℝ) - (y.val : ℝ))) =
          (Real.exp (-γ * ((x.val : ℝ) - (y.val : ℝ))) *
            Real.exp (-γ * -((x.val : ℝ) - (y.val : ℝ)))) * |A⁻¹ x y| by ring, ← Real.exp_add]
      have : -γ * ((x.val : ℝ) - (y.val : ℝ)) + -γ * -((x.val : ℝ) - (y.val : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith

/-- Helper: `dirichletLap1D L + m² • 1` is nearest-neighbor with hopping bound `1` and coercivity
    gap `m² + 2 / (L * (L + 1))`. -/
lemma dirichletLap1D_add_mass_coercive {L : ℕ} (hL : 0 < L) (m : ℝ) (v : Fin L → ℝ) :
    (m ^ 2 + 2 / ((L : ℝ) * ((L : ℝ) + 1))) * (∑ i : Fin L, (v i) ^ 2) ≤
      quadFormMat (dirichletLap1D L + (m ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) v := by
  have hsplit :
      quadFormMat (dirichletLap1D L + (m ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ)) v =
        quadFormMat (dirichletLap1D L) v + m ^ 2 * (∑ i : Fin L, (v i) ^ 2) := by
    unfold quadFormMat
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, mul_one]; ring
    · intro j _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsplit]
  have hbase := dirichletLap1D_coercive hL v
  linarith

/-- **Concrete Dirichlet Resolvent Exponential Decay (`dirichletResolvent_exp_decay_massive`):**
    For EVERY `L ≥ 1` and ANY nonzero mass `m ≠ 0`, `dirichletLap1D L + m² • 1` is invertible and
    its exact matrix inverse decays exponentially with `L`-UNIFORM rate `γ = Real.log (1 + m² / 4)`:
      `|((dirichletLap1D L + m² • 1)⁻¹) x y| ≤ (2 / m²) * exp(-Real.log (1 + m² / 4) * |x - y|)`. -/
theorem dirichletResolvent_exp_decay_massive {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : m ≠ 0) :
    let A : Matrix (Fin L) (Fin L) ℝ := dirichletLap1D L + (m ^ 2) • 1
    IsUnit A.det ∧
    ∀ x y : Fin L,
      |A⁻¹ x y| ≤ (2 / m ^ 2) * Real.exp (-Real.log (1 + m ^ 2 / 4) * |(x.val : ℝ) - (y.val : ℝ)|) := by
  intro A
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  have hγ_nn : 0 ≤ Real.log (1 + m ^ 2 / 4) := Real.log_nonneg (by linarith)
  have hcoerc : ∀ v : Fin L → ℝ, m ^ 2 * (∑ i : Fin L, (v i) ^ 2) ≤ quadFormMat A v := fun v ↦ by
    have h1 := dirichletLap1D_add_mass_coercive hL m v
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hgap_nn : 0 ≤ 2 / ((L : ℝ) * ((L : ℝ) + 1)) := by positivity
    have hsum_nn : 0 ≤ ∑ i : Fin L, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hnn : ∀ i j : Fin L, ¬ (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) → A i j = 0 := by
    intro i j h
    have hij : i ≠ j := fun heq ↦ h (Or.inl heq)
    have hnbr : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun hn ↦ h (Or.inr hn)
    simp [A, dirichletLap1D_apply, hij, hnbr]
  have hoff : ∀ i j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → |A i j| ≤ 1 := by
    intro i j hnbr
    have hij : i ≠ j := by
      intro heq; subst heq; omega
    simp [A, dirichletLap1D_apply, hij, hnbr]
  have hγ_small : 2 * (Real.exp (Real.log (1 + m ^ 2 / 4)) - 1) * 1 ≤ m ^ 2 / 2 := by
    rw [Real.exp_log (by linarith)]
    linarith
  exact combesThomas_matrix_resolvent_exp_decay A hm2 zero_le_one hγ_nn hcoerc hnn hoff hγ_small

/-- **Concrete Massless Dirichlet Resolvent Exponential Decay (`dirichletResolvent_exp_decay_massless`):**
    EVEN AT `m = 0` (where `periodicLap1D L` is singular with `det = 0`), `dirichletLap1D L` is
    invertible for every `L ≥ 1` and its Green's function obeys the concrete Combes–Thomas bound
    with `δ = 2 / (L * (L + 1))` and `γ = Real.log (1 + 1 / (2 * L * (L + 1)))`. -/
theorem dirichletResolvent_exp_decay_massless {L : ℕ} (hL : 0 < L) :
    let δ : ℝ := 2 / ((L : ℝ) * ((L : ℝ) + 1))
    IsUnit (dirichletLap1D L).det ∧
    ∀ x y : Fin L,
      |(dirichletLap1D L)⁻¹ x y| ≤
        ((L : ℝ) * ((L : ℝ) + 1)) *
          Real.exp (-Real.log (1 + δ / 4) * |(x.val : ℝ) - (y.val : ℝ)|) := by
  intro δ
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hγ_nn : 0 ≤ Real.log (1 + δ / 4) := Real.log_nonneg (by linarith)
  have hnn : ∀ i j : Fin L, ¬ (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      dirichletLap1D L i j = 0 := by
    intro i j h
    have hij : i ≠ j := fun heq ↦ h (Or.inl heq)
    have hnbr : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun hn ↦ h (Or.inr hn)
    simp [dirichletLap1D_apply, hij, hnbr]
  have hoff : ∀ i j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      |dirichletLap1D L i j| ≤ 1 := by
    intro i j hnbr
    have hij : i ≠ j := by intro heq; subst heq; omega
    simp [dirichletLap1D_apply, hij, hnbr]
  have hγ_small : 2 * (Real.exp (Real.log (1 + δ / 4)) - 1) * 1 ≤ δ / 2 := by
    rw [Real.exp_log (by linarith)]
    linarith
  have hct := combesThomas_matrix_resolvent_exp_decay (dirichletLap1D L) hδ zero_le_one hγ_nn
    (dirichletLap1D_coercive hL) hnn hoff hγ_small
  have h2δ : 2 / δ = (L : ℝ) * ((L : ℝ) + 1) := by
    dsimp [δ]
    field_simp
  rwa [h2δ] at hct

/-- **Two-Sided Periodic Wrapping Contrast (`periodic_torus_has_strictly_positive_image_tail`):**
    On a periodic circle of length `L > 0` at mass `m > 0`, `BalabanSeamCancellation4D.oddImageTail m L 0`
    equals `2 e^{-mL} / (1 - e^{-2mL}) > 0`, strictly nonzero. -/
theorem periodic_torus_has_strictly_positive_image_tail {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    0 < oddImageTail m L 0 ∧ oddImageTail m L 0 ≠ 0 := by
  rw [oddImageTail_zero hm hL]
  have hnum : 0 < 2 * Real.exp (-m * L) := mul_pos two_pos (Real.exp_pos _)
  have hexp_lt : Real.exp (-(2 * m * L)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hden : 0 < 1 - Real.exp (-(2 * m * L)) := sub_pos.mpr hexp_lt
  have hpos : 0 < 2 * Real.exp (-m * L) / (1 - Real.exp (-(2 * m * L))) := div_pos hnum hden
  exact ⟨hpos, hpos.ne'⟩

/-! ## Section 3: Exact 1-Loop & 2-Loop Dyadic (`L = 2`) Asymptotic-Freedom Coupling Recursion -/

/-- Every valid compact simple root type satisfies `2 ≤ R.dualCoxeter` (minimum at `A₁ = SU(2)`). -/
theorem dualCoxeter_ge_two (R : CompactSimpleRootType) (hR : R.isValid) :
    2 ≤ R.dualCoxeter := by
  cases R with
  | typeA r =>
    simp [CompactSimpleRootType.isValid, CompactSimpleRootType.dualCoxeter] at hR ⊢
    omega
  | typeB r =>
    simp [CompactSimpleRootType.isValid, CompactSimpleRootType.dualCoxeter] at hR ⊢
    omega
  | typeC r =>
    simp [CompactSimpleRootType.isValid, CompactSimpleRootType.dualCoxeter] at hR ⊢
    omega
  | typeD r =>
    simp [CompactSimpleRootType.isValid, CompactSimpleRootType.dualCoxeter] at hR ⊢
    omega
  | typeG2 => decide
  | typeF4 => decide
  | typeE6 => decide
  | typeE7 => decide
  | typeE8 => decide

/-- Exact 1-loop dyadic (`L = 2`) inverse-coupling decrement `Δ₁(h^∨) = 2 b₀(h^∨) ln 2 = 11 h^∨ ln 2 / (24 π²)`. -/
def dyadicOneLoopStep (hDual : ℕ) : ℝ :=
  2 * beta0Coeff hDual * Real.log 2

/-- Exact 2-loop dyadic (`L = 2`) inverse-coupling decrement
    `Δ₂(h^∨, β) = 2 b₀(h^∨) ln 2 + 2 b₁(h^∨) ln 2 / β`. -/
def dyadicTwoLoopStep (hDual : ℕ) (β : ℝ) : ℝ :=
  2 * beta0Coeff hDual * Real.log 2 + 2 * beta1Coeff hDual * Real.log 2 / β

/-- Closed-form 1-loop dyadic coupling trajectory `β_k = β₀ - k · Δ₁(h^∨)`. -/
def dyadicOneLoopBeta (hDual : ℕ) (β₀ : ℝ) (k : ℕ) : ℝ :=
  β₀ - (k : ℝ) * dyadicOneLoopStep hDual

theorem dyadicOneLoopBeta_succ (hDual : ℕ) (β₀ : ℝ) (k : ℕ) :
    dyadicOneLoopBeta hDual β₀ (k + 1) = dyadicOneLoopBeta hDual β₀ k - dyadicOneLoopStep hDual := by
  unfold dyadicOneLoopBeta
  push_cast
  ring

theorem dyadicOneLoopStep_eq_and_pos {hDual : ℕ} (hh : 0 < hDual) :
    dyadicOneLoopStep hDual = (11 * (hDual : ℝ) * Real.log 2) / (24 * Real.pi ^ 2) ∧
    0 < dyadicOneLoopStep hDual := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hhR : (0 : ℝ) < (hDual : ℝ) := by exact_mod_cast hh
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : dyadicOneLoopStep hDual = (11 * (hDual : ℝ) * Real.log 2) / (24 * Real.pi ^ 2) := by
    unfold dyadicOneLoopStep beta0Coeff
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

theorem ratio_div_dyadicOneLoopStep_eq_corrExp {N : ℕ} (hN : 0 < N) (β : ℝ) :
    β / dyadicOneLoopStep N = oneLoopCorrelationExponent N β / Real.log 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [(dyadicOneLoopStep_eq_and_pos hN).1]
  unfold oneLoopCorrelationExponent
  field_simp

/-- Strict 2-loop acceleration: `dyadicOneLoopStep hDual < dyadicTwoLoopStep hDual β` for `hDual > 0, β > 0`. -/
theorem dyadic_twoLoop_strictly_faster_than_oneLoop
    {hDual : ℕ} (hh : 0 < hDual) {β : ℝ} (hβ : 0 < β) :
    dyadicOneLoopStep hDual < dyadicTwoLoopStep hDual β := by
  unfold dyadicOneLoopStep dyadicTwoLoopStep beta1Coeff
  have hhR : (0 : ℝ) < (hDual : ℝ) := by exact_mod_cast hh
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : 0 < 2 * (102 * (hDual : ℝ) ^ 2 / (48 * Real.pi ^ 2) ^ 2) * Real.log 2 / β := by
    positivity
  linarith

/-- Universal 2-loop dyadic ratio equals `51 / (121 * Real.log 2)` on every valid `CompactSimpleRootType`. -/
theorem dyadic_twoLoop_ratio_universal (R : CompactSimpleRootType) (hR : R.isValid)
    {β : ℝ} (hβ : 0 < β) :
    (dyadicTwoLoopStep R.dualCoxeter β - dyadicOneLoopStep R.dualCoxeter) * β /
        (dyadicOneLoopStep R.dualCoxeter) ^ 2 =
      51 / (121 * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hh : 0 < R.dualCoxeter := dualCoxeter_pos R hR
  have hb0_pos : 0 < beta0Coeff R.dualCoxeter := by
    unfold beta0Coeff
    have hhR : (0 : ℝ) < (R.dualCoxeter : ℝ) := by exact_mod_cast hh
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hexp := twoLoop_exponent R hR
  unfold betaZero at hexp
  have hdiff : dyadicTwoLoopStep R.dualCoxeter β - dyadicOneLoopStep R.dualCoxeter =
      2 * beta1Coeff R.dualCoxeter * Real.log 2 / β := by
    unfold dyadicTwoLoopStep dyadicOneLoopStep
    ring
  rw [hdiff]
  unfold dyadicOneLoopStep
  have hb0_ne : beta0Coeff R.dualCoxeter ≠ 0 := hb0_pos.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  calc (2 * beta1Coeff R.dualCoxeter * Real.log 2 / β) * β /
          (2 * beta0Coeff R.dualCoxeter * Real.log 2) ^ 2
      = (beta1Coeff R.dualCoxeter / (2 * (beta0Coeff R.dualCoxeter) ^ 2)) / Real.log 2 := by
        field_simp
    _ = (51 / 121) / Real.log 2 := by rw [hexp]
    _ = 51 / (121 * Real.log 2) := by rw [div_div]

/-- Exact finite dyadic step-count bounds from `β₀` down to any `β_cross < β₀` across all valid
    compact simple root types. -/
theorem dyadic_step_count_bounds_general (R : CompactSimpleRootType) (hR : R.isValid)
    {β₀ β_cross : ℝ} (hlt : β_cross < β₀) :
    ∃ K : ℕ, 0 < K ∧
      ((K - 1 : ℕ) : ℝ) < (β₀ - β_cross) / dyadicOneLoopStep R.dualCoxeter ∧
      (β₀ - β_cross) / dyadicOneLoopStep R.dualCoxeter ≤ (K : ℝ) ∧
      dyadicOneLoopBeta R.dualCoxeter β₀ K ≤ β_cross := by
  have hh : 0 < R.dualCoxeter := dualCoxeter_pos R hR
  have hΔ : 0 < dyadicOneLoopStep R.dualCoxeter := (dyadicOneLoopStep_eq_and_pos hh).2
  set q : ℝ := (β₀ - β_cross) / dyadicOneLoopStep R.dualCoxeter
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hlt) hΔ
  let K : ℕ := Nat.ceil q
  have hK_pos : 0 < K := Nat.ceil_pos.mpr hq_pos
  have hq_le_K : q ≤ (K : ℝ) := Nat.le_ceil q
  have hKm1_lt_q : ((K - 1 : ℕ) : ℝ) < q := by
    have hlt_K : K - 1 < K := Nat.sub_lt hK_pos Nat.one_pos
    exact (Nat.lt_ceil).mp hlt_K
  have hreach : dyadicOneLoopBeta R.dualCoxeter β₀ K ≤ β_cross := by
    unfold dyadicOneLoopBeta
    have hmul : β₀ - β_cross ≤ (K : ℝ) * dyadicOneLoopStep R.dualCoxeter :=
      (div_le_iff₀ hΔ).mp hq_le_K
    linarith
  exact ⟨K, hK_pos, hKm1_lt_q, hq_le_K, hreach⟩

/-- Verified 1-loop dyadic step-count pin at `β₀ = 144` for `SU(2)` (`2236 < k < 2237`) and
    `SU(3)` (`1491 < k < 1492`), composing `ConditionedFibreCAP4D.dyadic_steps_at_144`. -/
theorem dyadic_step_count_su2_su3_from_144 :
    (2236 : ℝ) < 144 / dyadicOneLoopStep 2 ∧
    144 / dyadicOneLoopStep 2 < 2237 ∧
    (1491 : ℝ) < 144 / dyadicOneLoopStep 3 ∧
    144 / dyadicOneLoopStep 3 < 1492 ∧
    0 < dyadicOneLoopBeta 2 144 2236 ∧
    dyadicOneLoopBeta 2 144 2237 < 0 ∧
    0 < dyadicOneLoopBeta 3 144 1491 ∧
    dyadicOneLoopBeta 3 144 1492 < 0 := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := dyadic_steps_at_144
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ2 : 0 < dyadicOneLoopStep 2 := (dyadicOneLoopStep_eq_and_pos (by decide)).2
  have hΔ3 : 0 < dyadicOneLoopStep 3 := (dyadicOneLoopStep_eq_and_pos (by decide)).2
  have h2_eq := ratio_div_dyadicOneLoopStep_eq_corrExp (by decide : 0 < 2) 144
  have h3_eq := ratio_div_dyadicOneLoopStep_eq_corrExp (by decide : 0 < 3) 144
  have hr2lo : (2236 : ℝ) < 144 / dyadicOneLoopStep 2 := by
    rw [h2_eq, lt_div_iff₀ hlog2]; exact h2lo
  have hr2hi : 144 / dyadicOneLoopStep 2 < 2237 := by
    rw [h2_eq, div_lt_iff₀ hlog2]; exact h2hi
  have hr3lo : (1491 : ℝ) < 144 / dyadicOneLoopStep 3 := by
    rw [h3_eq, lt_div_iff₀ hlog2]; exact h3lo
  have hr3hi : 144 / dyadicOneLoopStep 3 < 1492 := by
    rw [h3_eq, div_lt_iff₀ hlog2]; exact h3hi
  refine ⟨hr2lo, hr2hi, hr3lo, hr3hi, ?_, ?_, ?_, ?_⟩
  · unfold dyadicOneLoopBeta; have h := (lt_div_iff₀ hΔ2).mp hr2lo; push_cast; linarith
  · unfold dyadicOneLoopBeta; have h := (div_lt_iff₀ hΔ2).mp hr2hi; push_cast; linarith
  · unfold dyadicOneLoopBeta; have h := (lt_div_iff₀ hΔ3).mp hr3lo; push_cast; linarith
  · unfold dyadicOneLoopBeta; have h := (div_lt_iff₀ hΔ3).mp hr3hi; push_cast; linarith

/-- **A comparison of real sequences.**  A sequence `B` that is positive up to the step `k` and
    falls at each step by at least `dyadicTwoLoopStep hDual (B j)` satisfies
    `B k ≤ dyadicOneLoopBeta hDual (B 0) k`.
    WHAT IT IS NOT.  `B` is any real sequence with that property: no coupling of a lattice theory,
    no block-spin map and no crossover value are objects of the statement.  Named
    `dyadic_2loop_reaches_crossover_within_1loop_steps` until 2026-11-20. -/
theorem seq_le_dyadicOneLoopBeta_of_twoLoop_decrements
    {hDual : ℕ} (hh : 0 < hDual) (B : ℕ → ℝ) (k : ℕ)
    (hstep : ∀ j < k, B (j + 1) ≤ B j - dyadicTwoLoopStep hDual (B j))
    (hpos : ∀ j < k, 0 < B j) :
    B k ≤ dyadicOneLoopBeta hDual (B 0) k := by
  induction k with
  | zero => simp [dyadicOneLoopBeta]
  | succ m ih =>
    have hih := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj))
    have hlast := hstep m (Nat.lt_succ_self m)
    have hfaster := dyadic_twoLoop_strictly_faster_than_oneLoop hh (hpos m (Nat.lt_succ_self m))
    rw [dyadicOneLoopBeta_succ]
    linarith

/-- **The three formulas at `hDual = 0`.**  `dyadicOneLoopStep 0 = 0`, `dyadicTwoLoopStep 0 β = 0`
    at every `β`, and `dyadicOneLoopBeta 0 β₀ k = β₀` at every `k`, so it is never at or under a
    value below `β₀`.
    WHAT IT IS NOT.  Arithmetic of three formulas at one value of a natural number.  `0` is the
    value the formulas take for a commutative Lie algebra; no group and no measure are objects of
    the statement, and it says nothing of the lattice theory of the circle.  Named
    `abelian_u1_no_asymptotic_freedom_descent` until 2026-11-20. -/
theorem dyadicSteps_eq_zero_at_hDual_zero (β₀ : ℝ) :
    dyadicOneLoopStep 0 = 0 ∧
    (∀ β : ℝ, dyadicTwoLoopStep 0 β = 0) ∧
    (∀ k : ℕ, dyadicOneLoopBeta 0 β₀ k = β₀) ∧
    (∀ β_cross : ℝ, β_cross < β₀ → ∀ k : ℕ, ¬ dyadicOneLoopBeta 0 β₀ k ≤ β_cross) := by
  have h1 : dyadicOneLoopStep 0 = 0 := by simp [dyadicOneLoopStep, beta0Coeff]
  have h2 : ∀ β : ℝ, dyadicTwoLoopStep 0 β = 0 := fun β ↦ by
    simp [dyadicTwoLoopStep, beta0Coeff, beta1Coeff]
  have h3 : ∀ k : ℕ, dyadicOneLoopBeta 0 β₀ k = β₀ := fun k ↦ by
    simp [dyadicOneLoopBeta, h1]
  refine ⟨h1, h2, h3, fun β_cross hlt k hk ↦ ?_⟩
  rw [h3 k] at hk
  linarith

/-! ## Section 4: Fixed-Time `chainDefect` Contrast & Non-Bundled Helpers for Kernel RG Contracts -/

/-- **Fixed-Temporal-Extent `chainDefect` Per-Site Bound vs Unnormalized Volume Divergence:**
    Applies specifically to `BalabanSeamCancellation4D.chainDefect q ((2 * N)^3) L'` at FIXED
    temporal length `L'`. (Note: kernel `swapDefect4D` already scales temporal extent `N` with
    spatial extent `2N`, so every kernel consumer reads `swapDefect4D` directly, never a density.) -/
theorem chainDefect_per_site_vs_unnormalized
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L' : ℕ) :
    (∀ N : ℕ, 0 < N →
      q ^ L' / 2 ≤ chainDefect q ((2 * N) ^ 3) L' / ((2 * (N : ℝ)) ^ 3) ∧
      chainDefect q ((2 * N) ^ 3) L' / ((2 * (N : ℝ)) ^ 3) ≤ 2 * q ^ L') ∧
    (¬ ∃ M : ℝ, ∀ N : ℕ, 0 < N → chainDefect q ((2 * N) ^ 3) L' ≤ M) := by
  refine ⟨fun N hN ↦ ?_, ?_⟩
  · have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hVpos : (0 : ℝ) < (2 * (N : ℝ)) ^ 3 := by positivity
    have hcast : (((2 * N) ^ 3 : ℕ) : ℝ) = (2 * (N : ℝ)) ^ 3 := by push_cast; ring
    obtain ⟨hlo, hhi⟩ := chainDefect_bounds hq0 hq1 ((2 * N) ^ 3) L'
    rw [hcast] at hlo hhi
    exact ⟨(le_div_iff₀ hVpos).mpr (by linarith), (div_le_iff₀ hVpos).mpr (by linarith)⟩
  · rintro ⟨M, hM⟩
    have hx : 0 < q ^ L' / 2 := div_pos (pow_pos hq0 L') two_pos
    obtain ⟨K, hK⟩ := exists_nat_gt (max M 0 / (q ^ L' / 2))
    let N : ℕ := K + 1
    have hN : 0 < N := Nat.succ_pos K
    have hK_le_V : (K : ℝ) < (2 * (N : ℝ)) ^ 3 := by
      have h1 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
      have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsq : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have hcube : (2 * (N : ℝ)) ^ 3 = (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ 2 := by ring
      nlinarith
    have hM_le : max M 0 < (2 * (N : ℝ)) ^ 3 * (q ^ L' / 2) :=
      lt_trans ((div_lt_iff₀ hx).mp hK) (mul_lt_mul_of_pos_right hK_le_V hx)
    have hlo := (chainDefect_bounds hq0 hq1 ((2 * N) ^ 3) L').1
    have hcast : (((2 * N) ^ 3 : ℕ) : ℝ) = (2 * (N : ℝ)) ^ 3 := by push_cast; ring
    rw [hcast] at hlo
    have hupper := hM N hN
    have hmax : M ≤ max M 0 := le_max_left M 0
    linarith

/-- Pure linear-growth iterate lower bound feeding `MassGapChain.InterfaceIRung3` directly
    (no bundled bridge structure, no duplication of `RungOrbitUnboundedCold4D`). -/
theorem iter_ge_of_linear_step_growth {step : ℝ → ℝ} {β_UV δ_step : ℝ}
    (hδ : 0 < δ_step)
    (hgrow : ∀ b : ℝ, β_UV ≤ b → b + δ_step ≤ step b) (j : ℕ) :
    β_UV + (j : ℝ) * δ_step ≤ step^[j] β_UV := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hge : β_UV ≤ step^[k] β_UV := by
      have hk : (0 : ℝ) ≤ (k : ℝ) * δ_step := mul_nonneg (Nat.cast_nonneg k) hδ.le
      linarith
    have hstep := hgrow (step^[k] β_UV) hge
    push_cast
    linarith

/-- Any step map growing by at least `δ_step > 0` on `[β_UV, ∞)` has an unbounded orbit
    (directly supplies the orbit-unboundedness premise of `RungOrbitUnboundedCold4D`). -/
theorem orbit_unbounded_of_linear_step_growth {step : ℝ → ℝ} {β_UV δ_step : ℝ}
    (hδ : 0 < δ_step)
    (hgrow : ∀ b : ℝ, β_UV ≤ b → b + δ_step ≤ step b) :
    ∀ M : ℝ, ∃ m : ℕ, M ≤ step^[m] β_UV := by
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - β_UV) / δ_step)
  refine ⟨m, ?_⟩
  have h1 : M - β_UV < (m : ℝ) * δ_step := (div_lt_iff₀ hδ).mp hm
  have h2 := iter_ge_of_linear_step_growth hδ hgrow m
  linarith

/-- Pure geometric-sum bound directly inhabiting `MassGapChain.InterfaceIRung3.hε_sum`
    (`∑_{j < m} C_step * exp(-κ * step^[j] β_UV) ≤ 3 / 1600`) whenever
    `C_step * exp(-κ * β_UV) / (1 - exp(-κ * δ_step)) ≤ 3 / 1600`. -/
theorem exp_remainder_sum_le_3_1600_of_linear_growth
    {step : ℝ → ℝ} {β_UV δ_step κ C_step : ℝ}
    (hδ : 0 < δ_step) (hκ : 0 < κ) (hC : 0 ≤ C_step)
    (hgrow : ∀ b : ℝ, β_UV ≤ b → b + δ_step ≤ step b)
    (hbudget : C_step * Real.exp (-κ * β_UV) / (1 - Real.exp (-κ * δ_step)) ≤ 3 / 1600)
    (m : ℕ) :
    (∑ j ∈ Finset.range m, C_step * Real.exp (-κ * step^[j] β_UV)) ≤ 3 / 1600 := by
  set q : ℝ := Real.exp (-κ * δ_step)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hterm : ∀ j ∈ Finset.range m,
      C_step * Real.exp (-κ * step^[j] β_UV) ≤ (C_step * Real.exp (-κ * β_UV)) * q ^ j := by
    intro j _
    have hj := iter_ge_of_linear_step_growth hδ hgrow j
    have hexp_le : Real.exp (-κ * step^[j] β_UV) ≤
        Real.exp (-κ * (β_UV + (j : ℝ) * δ_step)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_eq : Real.exp (-κ * (β_UV + (j : ℝ) * δ_step)) =
        Real.exp (-κ * β_UV) * q ^ j := by
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hexp_eq] at hexp_le
    calc C_step * Real.exp (-κ * step^[j] β_UV)
        ≤ C_step * (Real.exp (-κ * β_UV) * q ^ j) := mul_le_mul_of_nonneg_left hexp_le hC
      _ = (C_step * Real.exp (-κ * β_UV)) * q ^ j := by ring
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) ≤ 1 / (1 - q) := by
    have hq_ne1 : q ≠ 1 := hq_lt1.ne
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
    rw [geom_sum_eq hq_ne1]
    have hrew : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [div_eq_div_iff hne h1mq_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos hq_pos m]) h1mq_pos.le
  calc (∑ j ∈ Finset.range m, C_step * Real.exp (-κ * step^[j] β_UV))
      ≤ ∑ j ∈ Finset.range m, (C_step * Real.exp (-κ * β_UV)) * q ^ j := Finset.sum_le_sum hterm
    _ = (C_step * Real.exp (-κ * β_UV)) * ∑ j ∈ Finset.range m, q ^ j := by rw [← Finset.mul_sum]
    _ ≤ (C_step * Real.exp (-κ * β_UV)) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC (Real.exp_pos _).le)
    _ = C_step * Real.exp (-κ * β_UV) / (1 - q) := by ring
    _ ≤ 3 / 1600 := hbudget

/-- **Universal `betaStarUV G L` Coupling Scale Integration (`dyadic_step_count_from_betaStarUV`):**
    Integrates `PerturbativeUVDriftCone4D.betaStarUV G L` (`100 ≤ betaStarUV G L`, universal
    `(d, killingRatio L)` normalization) alongside the bare `β₀ = 144` benchmark:
    for ANY compact connected simple Lie group `(G, L)`, any valid `CompactSimpleRootType R`, and
    any bare coupling `β₀ > betaStarUV G L` (in particular `β₀ > max 144 (betaStarUV G L)`),
    1. `betaStarUV G L ≥ 100` and two-loop erosion stays `≥ (1/2) * afOneLoopStep13 G L` on `[betaStarUV G L, ∞)`;
    2. There exists a finite dyadic step count `K > 0` descending from `β₀` to `≤ betaStarUV G L`. -/
theorem dyadic_step_count_from_betaStarUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (R : CompactSimpleRootType) (hR : R.isValid)
    {β₀ : ℝ} (hβ₀ : betaStarUV G L < β₀) :
    100 ≤ betaStarUV G L ∧
    (β₀ - afOneLoopStep13 G L + cTwoLoop (lieDimOf G L) / β₀ ≤
      β₀ - (1 / 2 : ℝ) * afOneLoopStep13 G L) ∧
    ∃ K : ℕ, 0 < K ∧ dyadicOneLoopBeta R.dualCoxeter β₀ K ≤ betaStarUV G L := by
  have h100 := (betaStarUV_ge_hundred G L).1
  have hero := (twoLoop_sub_oneLoop_erosion G L hβ₀.le).2.1
  obtain ⟨K, hK_pos, _, _, hreach⟩ := dyadic_step_count_bounds_general R hR hβ₀
  exact ⟨h100, hero, K, hK_pos, hreach⟩

/-- **Composition on `RungOrbitUnboundedCold4D.carrier_unboundedCold_of_rung3_from_zero` (UR4):**
    Zero duplication of `RungOrbitUnboundedCold4D` — directly composes our linear-growth orbit
    lemma (`orbit_unbounded_of_linear_step_growth`) with `UR4` (`carrier_unboundedCold_of_rung3_from_zero`):
    any `InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0` whose step grows by at least `δ_step > 0`
    on `[0, ∞)` unconditionally yields `UnboundedCold (swapDefect4D G C.wilsonPlaq)`. -/
theorem carrier_unboundedCold_of_rung3_from_zero_of_linear_growth
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (R3 : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0)
    {δ_step : ℝ} (hδ : 0 < δ_step)
    (hgrow : ∀ b : ℝ, 0 ≤ b → b + δ_step ≤ R3.step b) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  carrier_unboundedCold_of_rung3_from_zero G C R3
    (orbit_unbounded_of_linear_step_growth hδ hgrow)

/-- The `3 / 1600` `InterfaceIRung3` budget sits strictly inside `SingleStep13AryRGContract`'s `27 / 2800` budget. -/
theorem budget_3_1600_lt_27_2800 : (3 / 1600 : ℝ) < 27 / 2800 := by
  norm_num

end

end Aperanton.BalabanMultiscaleDescent4D

#print axioms Aperanton.BalabanMultiscaleDescent4D.quadFormMat
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirEdge
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D
#print axioms Aperanton.BalabanMultiscaleDescent4D.perEdge
#print axioms Aperanton.BalabanMultiscaleDescent4D.periodicLap1D
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D_apply
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D_isHermitian
#print axioms Aperanton.BalabanMultiscaleDescent4D.periodicLap1D_isHermitian
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D_quadForm_eq_energy
#print axioms Aperanton.BalabanMultiscaleDescent4D.periodicLap1D_quadForm_eq_energy
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D_coercive
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletLap1D_eigenvalue_ge
#print axioms Aperanton.BalabanMultiscaleDescent4D.periodicLap1D_zero_mode_vs_dirichlet
#print axioms Aperanton.BalabanMultiscaleDescent4D.openCylinderLap4D_coercive
#print axioms Aperanton.BalabanMultiscaleDescent4D.expBoostMat
#print axioms Aperanton.BalabanMultiscaleDescent4D.isUnit_det_of_coercive
#print axioms Aperanton.BalabanMultiscaleDescent4D.combesThomas_matrix_resolvent_exp_decay
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletResolvent_exp_decay_massive
#print axioms Aperanton.BalabanMultiscaleDescent4D.dirichletResolvent_exp_decay_massless
#print axioms Aperanton.BalabanMultiscaleDescent4D.periodic_torus_has_strictly_positive_image_tail
#print axioms Aperanton.BalabanMultiscaleDescent4D.dualCoxeter_ge_two
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopStep
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicTwoLoopStep
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopBeta
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopBeta_succ
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicOneLoopStep_eq_and_pos
#print axioms Aperanton.BalabanMultiscaleDescent4D.ratio_div_dyadicOneLoopStep_eq_corrExp
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadic_twoLoop_strictly_faster_than_oneLoop
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadic_twoLoop_ratio_universal
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadic_step_count_bounds_general
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadic_step_count_su2_su3_from_144
#print axioms Aperanton.BalabanMultiscaleDescent4D.seq_le_dyadicOneLoopBeta_of_twoLoop_decrements
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadicSteps_eq_zero_at_hDual_zero
#print axioms Aperanton.BalabanMultiscaleDescent4D.chainDefect_per_site_vs_unnormalized
#print axioms Aperanton.BalabanMultiscaleDescent4D.iter_ge_of_linear_step_growth
#print axioms Aperanton.BalabanMultiscaleDescent4D.orbit_unbounded_of_linear_step_growth
#print axioms Aperanton.BalabanMultiscaleDescent4D.exp_remainder_sum_le_3_1600_of_linear_growth
#print axioms Aperanton.BalabanMultiscaleDescent4D.dyadic_step_count_from_betaStarUV
#print axioms Aperanton.BalabanMultiscaleDescent4D.carrier_unboundedCold_of_rung3_from_zero_of_linear_growth
#print axioms Aperanton.BalabanMultiscaleDescent4D.budget_3_1600_lt_27_2800
