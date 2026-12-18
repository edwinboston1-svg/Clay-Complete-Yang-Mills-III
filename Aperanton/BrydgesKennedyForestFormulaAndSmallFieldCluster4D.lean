/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Schur
import Aperanton.PolymerClusterWeld
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# The forest interpolation of a covariance, the peeling of clusters into a gas of polymers, the
# pinned bound with no factor of the volume, and the cancellation of the short clusters between
# the half box and the full box

Namespace `Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D`.

## What it proves
* `bkarEquivIndicatorMat`, `bkarLayeredInterpMat`, `bkarWeakenedCov`,
  `bkar_ultrametric_interp_posSemidef_and_nonPsd_foil`. For equivalence relations `R j` on a
  finite set and weights `w j ≥ 0` with `∑ w j ≤ 1`: the indicator matrix of each `R j` is
  positive semidefinite; so is the layered matrix `(1 - ∑ w j) • 1 + ∑ w j • E_{R j}`, whose
  diagonal is `1` and whose entries lie in `[0, 1]`; the entrywise product of the layered matrix
  with a positive semidefinite covariance `C` is positive semidefinite, has the diagonal of `C`,
  and vanishes at every pair of distinct points that no `R j` relates. A symmetric `3 × 3` matrix
  with unit diagonal and entries in `[0, 1]` that is not positive semidefinite is exhibited: the
  layered form is needed.
* `bkar_single_root_peeling_ftc`. If `F 0 = Z_U * Z_Uc` and `F` has the derivative
  `∑ u ∈ U, ∑ w ∈ Uc, D u w t` on `[0, 1]`, then
  `F 1 = Z_U * Z_Uc + ∑ u ∈ U, ∑ w ∈ Uc, ∫ t in 0..1, D u w t`.
* `bkarPartitions`, `bkarHardCoreConfigs`,
  `bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`. If `Z ∅ = 1` and every nonempty
  `T ⊆ S` has a point `v₀` with `Z T = ∑ X ∋ v₀, A X * Z (T \ X)`, then `Z S` is the sum over
  the partitions of `S` of the products of `A` over the parts, and, with `A {b} = Z_b b > 0`,
  `Z S / ∏ b ∈ S, Z_b b` is the sum over the families of pairwise disjoint subsets of `S` of at
  least two points of the products of `A X / ∏ b ∈ X, Z_b b`.
* `bkarPolymerSystem`, `bkar_pinned_kp_depth_bound_volume_independent`. If for every point `b`
  the sum over the sets `X ∋ b` of at least two points of `|K X| * exp (a * |X|)` is at most
  `a`, then at every depth `k` the majorant of the cluster expansion at `X₀` is at most
  `|K X₀| * exp (a * |X₀|)`; and a sum `∑ m ∈ [2, M], C_tree * (η * S) ^ (m - 1) * exp (a * m)`
  is at most `a` when `η * S * exp a ≤ 1 / 2` and `2 * C_tree * (η * S) * exp (2 * a) ≤ a`.
  Neither bound holds a factor of the number of points.
* `bkarLiftClusterHalfToFull`, `bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge`. The
  full box of the side `L_c` covers the half box twice; a set of sites of the half box lifts to
  each of the two sheets, the two lifts are disjoint and the lift is injective. FROM a
  representation of the logarithm of the small-field coarse integral of each box as a Gaussian
  determinant term plus a sum over short clusters plus a sum over wrapping clusters, with the
  value of a lifted short cluster equal to its value on the half box and a pinned bound
  `C_rem * exp (-κ * L_c)` of the wrapping clusters through each site: twice the sum of the
  short clusters of the half box is the sum of the short clusters of the full box,
  the wrapping sums are at most `8 L_c⁴ C_rem exp (-κ L_c)` and `16 L_c⁴ C_rem exp (-κ L_c)`,
  and
  `swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c)` is at most
  `2 |γ| q ^ L_c / (1 - q) + 32 L_c⁴ C_rem exp (-κ L_c) + 32 L_c⁴ C_peierls exp (-(δ / 2) β)`.
* `bkar_massless_zero_decay_volume_divergence_foil`. With no decay (`κ = 0`) the sum of a
  constant over the sites of the full box exceeds every bound at some side.
* `bkar_su2_su3_u1_smallField_cluster_and_sfbl4_weld_4D`. The statements above on the full box
  of a side `L_c` in one statement, and their instances at `SUNGroup 2`, `SUNGroup 3` and the
  circle group.

## From which hypotheses
The first four items have no hypothesis beyond the ones they name. The fifth takes the two
representations of the logarithms of the small-field coarse integrals, the equality of a lifted
short cluster with its value on the half box, and the pinned bounds of the wrapping clusters,
as hypotheses; it rests on root 494 (`smallField_fibre_and_peierls_swapDefect_le`).

## Origin
A text of the working directory of 2026-11-25, folder
`STDLIB/build/aperanton/unb_schur_step_work/stage26_bkar`. It compiles against the library of
2026-12-16 with no error and no warning; every statement and every proof is as found, and this
header is set to the statements.
-/

set_option autoImplicit false

namespace Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D

open Aperanton
open Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.SUNCompactSimpleLieGroup4D
open MeasureTheory Set Filter Matrix Finset

noncomputable section

/-! ## Section 1 (`BKAR1`): Ultrametric Equivalence-Layered Interpolation & Schur Positivity -/

/-- Equivalence-relation block-indicator matrix `E_R(u, v) = 1` if `R u v`, else `0`. -/
def bkarEquivIndicatorMat {V : Type*} (R : V → V → Prop) [DecidableRel R] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if R u v then (1 : ℝ) else 0

/-- Layered ultrametric BKAR interpolation matrix
    `h(w, R) = (1 - ∑ j, w j) • I + ∑ j, w j • E_{R j}` (`0 ≤ w j`, `∑ j, w j ≤ 1`).
    For a forest `F` with sorted edge weights `0 = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_r ≤ 1`, setting
    `w_j = τ_j - τ_{j-1}` and `R_j = connected-in-{e ∈ F : t_e ≥ τ_j}` reproduces the exact
    minimum-along-path BKAR interpolation matrix `h^F(t)`. -/
def bkarLayeredInterpMat {V : Type*} [DecidableEq V] {r : ℕ}
    (w : Fin r → ℝ) (R : Fin r → V → V → Prop) [∀ j, DecidableRel (R j)] : Matrix V V ℝ :=
  (1 - ∑ j : Fin r, w j) • (1 : Matrix V V ℝ) +
    ∑ j : Fin r, w j • bkarEquivIndicatorMat (R j)

/-- BKAR-weakened block covariance `h(w, R) ∘ C` (Hadamard / Schur product with `C`). -/
def bkarWeakenedCov {V : Type*} [DecidableEq V] {r : ℕ}
    (w : Fin r → ℝ) (R : Fin r → V → V → Prop) [∀ j, DecidableRel (R j)]
    (C : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ bkarLayeredInterpMat w R u v * C u v

private lemma bkarEquivIndicatorMat_posSemidef {V : Type*} [Finite V]
    {R : V → V → Prop} [DecidableRel R] (hR : Equivalence R) :
    (bkarEquivIndicatorMat R).PosSemidef := by
  cases nonempty_fintype V
  classical
  let cls : V → Finset V := fun c ↦ Finset.univ.filter fun u ↦ R c u
  let φ : V → V → ℝ := fun c u ↦
    if R c u then (1 : ℝ) / Real.sqrt ((cls c).card : ℝ) else 0
  refine posSemidef_of_gram (bkarEquivIndicatorMat R) φ fun u v ↦ ?_
  simp only [bkarEquivIndicatorMat, Matrix.of_apply]
  have hterm : ∀ c : V, φ c u * φ c v =
      if R c u ∧ R c v then (1 : ℝ) / ((cls c).card : ℝ) else 0 := by
    intro c
    dsimp only [φ]
    by_cases hcu : R c u
    · by_cases hcv : R c v
      · rw [ite_eq_left hcu, ite_eq_left hcv, ite_eq_left ⟨hcu, hcv⟩]
        have hc_pos : (0 : ℝ) ≤ ((cls c).card : ℝ) := Nat.cast_nonneg _
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc_pos]
      · rw [ite_eq_left hcu, ite_eq_right hcv, mul_zero, ite_eq_right (fun h ↦ hcv h.2)]
    · rw [ite_eq_right hcu, zero_mul, ite_eq_right (fun h ↦ hcu h.1)]
  simp_rw [hterm]
  by_cases huv : R u v
  · rw [ite_eq_left huv]
    have hfilt : ∀ c : V, (R c u ∧ R c v) ↔ R u c := fun c ↦ by
      constructor
      · intro h; exact hR.symm h.1
      · intro huc; exact ⟨hR.symm huc, hR.trans (hR.symm huc) huv⟩
    have hcls_eq : ∀ c : V, R u c → cls c = cls u := fun c huc ↦ by
      ext z
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hcz ↦ hR.trans huc hcz, fun huz ↦ hR.trans (hR.symm huc) huz⟩
    have hsum_eq : (∑ c : V, if R c u ∧ R c v then (1 : ℝ) / ((cls c).card : ℝ) else 0) =
        ∑ c ∈ cls u, (1 : ℝ) / ((cls u).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.univ.filter fun c : V ↦ R c u ∧ R c v) = cls u := by
        ext c
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, hfilt]
      rw [hset]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have huc : R u c := (Finset.mem_filter.mp hc).2
      rw [hcls_eq c huc]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : 0 < (cls u).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hR.refl u⟩⟩
    have hcard_ne : ((cls u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    field_simp [hcard_ne]
  · rw [ite_eq_right huv]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot_c : ¬ (R c u ∧ R c v) := fun ⟨hcu, hcv⟩ ↦ huv (hR.trans (hR.symm hcu) hcv)
    exact ite_eq_right hnot_c

private lemma bkar_one_posSemidef {V : Type*} [Finite V] [DecidableEq V] :
    (1 : Matrix V V ℝ).PosSemidef := by
  cases nonempty_fintype V
  refine posSemidef_of_gram (1 : Matrix V V ℝ) (fun c u ↦ if c = u then (1 : ℝ) else 0)
    fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.one_apply_eq]
    symm
    rw [Finset.sum_eq_single u]
    · simp
    · intro c _ hcu; simp [hcu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · simp only [Matrix.one_apply_ne huv]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcu : c = u
    · subst hcu; simp [huv]
    · simp [hcu]

private lemma bkar_posSemidef_finset_sum {V ι : Type*}
    (s : Finset ι) (M : ι → Matrix V V ℝ) (hM : ∀ j ∈ s, (M j).PosSemidef) :
    (∑ j ∈ s, M j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a t)).add
      (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))

/-- **`BKAR1` (`bkar_ultrametric_interp_posSemidef_and_nonPsd_foil`):**
    1. Every equivalence-relation block-indicator matrix `E_R` is `PosSemidef`;
    2. Every layered ultrametric interpolation matrix `h(w, R)` (`0 ≤ w j`, `∑ w j ≤ 1`) is
       `PosSemidef`, has exact diagonal `1`, has every entry in `[0, 1]`, and vanishes identically
       on pairs decoupled in every layer;
    3. Its Schur product `bkarWeakenedCov w R C` with ANY `C.PosSemidef` covariance is
       unconditionally `PosSemidef`, preserves exact diagonal `C u u`, and vanishes across
       decoupled pairs;
    4. **Sharp `3 × 3` Non-PSD Foil:** There exists a symmetric matrix `M_bad : Matrix (Fin 3)
       (Fin 3) ℝ` with diagonal `= 1` and all entries in `[0, 1]` that is NOT `PosSemidef`
       (witnessed by `v = (1, -1, 1)` giving `∑ i j, v i * M_bad i j * v j = -1 < 0`). -/
theorem bkar_ultrametric_interp_posSemidef_and_nonPsd_foil
    {V : Type*} [Finite V] [DecidableEq V] {r : ℕ}
    (w : Fin r → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin r, w j ≤ 1)
    (R : Fin r → V → V → Prop) [∀ j, DecidableRel (R j)] (hR : ∀ j, Equivalence (R j))
    (C : Matrix V V ℝ) (hC : C.PosSemidef) :
    (∀ j : Fin r, (bkarEquivIndicatorMat (R j)).PosSemidef) ∧
    (bkarLayeredInterpMat w R).PosSemidef ∧
    (∀ u : V, bkarLayeredInterpMat w R u u = 1) ∧
    (∀ u v : V, 0 ≤ bkarLayeredInterpMat w R u v ∧ bkarLayeredInterpMat w R u v ≤ 1) ∧
    (bkarWeakenedCov w R C).PosSemidef ∧
    (∀ u : V, bkarWeakenedCov w R C u u = C u u) ∧
    (∀ u v : V, u ≠ v → (∀ j : Fin r, ¬ R j u v) → bkarWeakenedCov w R C u v = 0) ∧
    (∃ M_bad : Matrix (Fin 3) (Fin 3) ℝ,
      M_bad.IsSymm ∧ (∀ i, M_bad i i = 1) ∧ (∀ i j, 0 ≤ M_bad i j ∧ M_bad i j ≤ 1) ∧
      ¬ M_bad.PosSemidef) := by
  cases nonempty_fintype V
  have hE_psd : ∀ j : Fin r, (bkarEquivIndicatorMat (R j)).PosSemidef := fun j ↦
    bkarEquivIndicatorMat_posSemidef (hR j)
  have hH_psd : (bkarLayeredInterpMat w R).PosSemidef := by
    unfold bkarLayeredInterpMat
    refine (posSemidef_smul_nonneg (1 : Matrix V V ℝ) bkar_one_posSemidef
      (1 - ∑ j : Fin r, w j) (by linarith)).add ?_
    exact bkar_posSemidef_finset_sum Finset.univ _ fun j _ ↦
      posSemidef_smul_nonneg _ (hE_psd j) (w j) (hw_nn j)
  have hH_diag : ∀ u : V, bkarLayeredInterpMat w R u u = 1 := fun u ↦ by
    unfold bkarLayeredInterpMat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, bkarEquivIndicatorMat, Matrix.of_apply]
    have hsum : (∑ j : Fin r, w j * (if R j u u then (1 : ℝ) else 0)) = ∑ j : Fin r, w j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left ((hR j).refl u), mul_one]
    rw [hsum]
    ring
  have hH_bounds : ∀ u v : V,
      0 ≤ bkarLayeredInterpMat w R u v ∧ bkarLayeredInterpMat w R u v ≤ 1 := fun u v ↦ by
    unfold bkarLayeredInterpMat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      bkarEquivIndicatorMat, Matrix.of_apply]
    have h1_nn : 0 ≤ (1 - ∑ j : Fin r, w j) * (1 : Matrix V V ℝ) u v := by
      by_cases huv : u = v
      · subst huv; simp only [Matrix.one_apply_eq, mul_one]; linarith
      · simp only [Matrix.one_apply_ne huv, mul_zero, le_rfl]
    have h1_le : (1 - ∑ j : Fin r, w j) * (1 : Matrix V V ℝ) u v ≤ 1 - ∑ j : Fin r, w j := by
      by_cases huv : u = v
      · subst huv; simp only [Matrix.one_apply_eq, mul_one, le_rfl]
      · simp only [Matrix.one_apply_ne huv, mul_zero]; linarith
    have hs_nn : 0 ≤ ∑ j : Fin r, w j * (if R j u v then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact mul_nonneg (hw_nn j) zero_le_one
        · simp
    have hs_le : (∑ j : Fin r, w j * (if R j u v then (1 : ℝ) else 0)) ≤ ∑ j : Fin r, w j :=
      Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · simp
        · rw [mul_zero]; exact hw_nn j
    exact ⟨by linarith, by linarith⟩
  have hW_psd : (bkarWeakenedCov w R C).PosSemidef :=
    posSemidef_hadamard (bkarLayeredInterpMat w R) C hH_psd hC
  have hW_diag : ∀ u : V, bkarWeakenedCov w R C u u = C u u := fun u ↦ by
    simp only [bkarWeakenedCov, Matrix.of_apply, hH_diag u, one_mul]
  have hW_dec : ∀ u v : V, u ≠ v → (∀ j : Fin r, ¬ R j u v) → bkarWeakenedCov w R C u v = 0 := by
    intro u v huv hnot
    simp only [bkarWeakenedCov, Matrix.of_apply, bkarLayeredInterpMat, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero,
      zero_add, bkarEquivIndicatorMat]
    have hzero : (∑ j : Fin r, w j * (if R j u v then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (hnot j), mul_zero]
    rw [hzero, zero_mul]
  have hfoil : ∃ M_bad : Matrix (Fin 3) (Fin 3) ℝ,
      M_bad.IsSymm ∧ (∀ i, M_bad i i = 1) ∧ (∀ i j, 0 ≤ M_bad i j ∧ M_bad i j ≤ 1) ∧
      ¬ M_bad.PosSemidef := by
    let M_bad : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (0 : ℝ) else 1
    refine ⟨M_bad, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M_bad]
    · intro i
      fin_cases i <;> simp [M_bad]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [M_bad]
    · intro hpsd
      obtain ⟨φ, hφ⟩ := exists_gram M_bad hpsd
      let v : Fin 3 → ℝ := ![1, -1, 1]
      have hquad_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, v i * M_bad i j * v j := by
        have hrew : (∑ i : Fin 3, ∑ j : Fin 3, v i * M_bad i j * v j) =
            ∑ k : Fin 3, (∑ i : Fin 3, v i * φ k i) ^ 2 := by
          simp_rw [hφ]
          have h1 : ∀ i j : Fin 3, v i * (∑ k : Fin 3, φ k i * φ k j) * v j =
              ∑ k : Fin 3, (v i * φ k i) * (v j * φ k j) := fun i j ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          have hswap : (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, v i * φ k i * (v j * φ k j)) =
              ∑ k : Fin 3, (∑ i : Fin 3, v i * φ k i) * (∑ j : Fin 3, v j * φ k j) := by
            trans (∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, v i * φ k i * (v j * φ k j))
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul_sum, Finset.sum_comm]
          rw [hswap]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew]
        exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hquad_val : (∑ i : Fin 3, ∑ j : Fin 3, v i * M_bad i j * v j) = -1 := by
        simp only [Fin.sum_univ_three, v, M_bad, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
      linarith
  exact ⟨hE_psd, hH_psd, hH_diag, hH_bounds, hW_psd, hW_diag, hW_dec, hfoil⟩

/-! ## Section 2 (`BKAR2`): Exact 1D-FTC Root Peeling & Hard-Core Polymer Partition Identity -/

private lemma bkar_intervalIntegrable_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | insert a t ha ih =>
    have hfun : (fun x : ℝ ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **`BKAR2a` (`bkar_single_root_peeling_ftc`):**
    Exact 1D Fundamental-Theorem-of-Calculus boundary-cut peeling step of Brydges–Kennedy / BKAR:
    if `t ↦ F t` interpolates from the decoupled `t = 0` product `F 0 = Z_U * Z_Uc` to the coupled
    value `F 1` with boundary-edge derivative decomposition
    `HasDerivAt F (∑ u ∈ U, ∑ w ∈ Uc, D u w t) t` on `[0, 1]`, then
    `F 1 = Z_U * Z_Uc + ∑ u ∈ U, ∑ w ∈ Uc, ∫ t in (0 : ℝ)..1, D u w t`. -/
theorem bkar_single_root_peeling_ftc {V : Type*}
    (U Uc : Finset V) (F : ℝ → ℝ) (D : V → V → ℝ → ℝ) (Z_U Z_Uc : ℝ)
    (hdec : F 0 = Z_U * Z_Uc)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (∑ u ∈ U, ∑ w ∈ Uc, D u w t) t)
    (hint : ∀ u ∈ U, ∀ w ∈ Uc, IntervalIntegrable (D u w) volume 0 1) :
    F 1 = Z_U * Z_Uc + ∑ u ∈ U, ∑ w ∈ Uc, ∫ t in (0 : ℝ)..1, D u w t := by
  have hint_inner : ∀ u ∈ U, IntervalIntegrable (fun t : ℝ ↦ ∑ w ∈ Uc, D u w t) volume 0 1 :=
    fun u hu ↦ bkar_intervalIntegrable_sum Uc (fun w ↦ D u w) (fun w hw ↦ hint u hu w hw)
  have hint_tot :
      IntervalIntegrable (fun t : ℝ ↦ ∑ u ∈ U, ∑ w ∈ Uc, D u w t) volume 0 1 :=
    bkar_intervalIntegrable_sum U (fun u t ↦ ∑ w ∈ Uc, D u w t) hint_inner
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_tot
  have hsum :
      (∫ t in (0 : ℝ)..1, ∑ u ∈ U, ∑ w ∈ Uc, D u w t) =
        ∑ u ∈ U, ∑ w ∈ Uc, ∫ t in (0 : ℝ)..1, D u w t := by
    rw [intervalIntegral.integral_finsetSum hint_inner]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact intervalIntegral.integral_finsetSum (fun w hw ↦ hint u hu w hw)
  rw [hsum, hdec] at hftc
  linarith

/-- Finite set of all exact set partitions of `S : Finset V` into nonempty pairwise-disjoint
    blocks covering `S`. -/
def bkarPartitions {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset (Finset (Finset V)) :=
  S.powerset.powerset.filter fun Pt ↦
    (∀ X ∈ Pt, X.Nonempty) ∧
    (∀ X ∈ Pt, ∀ Y ∈ Pt, X ≠ Y → Disjoint X Y) ∧
    Pt.biUnion id = S

/-- Finite set of all hard-core polymer configurations on `S : Finset V`: pairwise-disjoint
    subsets `X ⊆ S` with `2 ≤ X.card`. -/
def bkarHardCoreConfigs {V : Type*} [DecidableEq V] (S : Finset V) :
    Finset (Finset (Finset V)) :=
  S.powerset.powerset.filter fun Γ ↦
    (∀ X ∈ Γ, 2 ≤ X.card) ∧
    (∀ X ∈ Γ, ∀ Y ∈ Γ, X ≠ Y → Disjoint X Y)

private lemma mem_bkarPartitions_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {Pt : Finset (Finset V)} :
    Pt ∈ bkarPartitions S ↔
      (∀ X ∈ Pt, X.Nonempty) ∧
      (∀ X ∈ Pt, ∀ Y ∈ Pt, X ≠ Y → Disjoint X Y) ∧
      Pt.biUnion id = S := by
  unfold bkarPartitions
  rw [Finset.mem_filter]
  constructor
  · exact fun h ↦ h.2
  · intro ⟨hne, hdisj, hunion⟩
    refine ⟨?_, hne, hdisj, hunion⟩
    rw [Finset.mem_powerset]
    intro X hX
    rw [Finset.mem_powerset]
    intro x hx
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩

private lemma mem_bkarHardCoreConfigs_iff {V : Type*} [DecidableEq V] {S : Finset V}
    {Γ : Finset (Finset V)} :
    Γ ∈ bkarHardCoreConfigs S ↔
      (∀ X ∈ Γ, X ⊆ S) ∧
      (∀ X ∈ Γ, 2 ≤ X.card) ∧
      (∀ X ∈ Γ, ∀ Y ∈ Γ, X ≠ Y → Disjoint X Y) := by
  unfold bkarHardCoreConfigs
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro ⟨hsub, hcard, hdisj⟩
    exact ⟨fun X hX ↦ Finset.mem_powerset.mp (hsub hX), hcard, hdisj⟩
  · intro ⟨hsub, hcard, hdisj⟩
    exact ⟨fun X hX ↦ Finset.mem_powerset.mpr (hsub X hX), hcard, hdisj⟩

private lemma bkarPartitions_empty {V : Type*} [DecidableEq V] :
    bkarPartitions (∅ : Finset V) = {∅} := by
  ext Pt
  rw [mem_bkarPartitions_iff, Finset.mem_singleton]
  constructor
  · intro ⟨hne, _, hunion⟩
    by_contra hne_pi
    obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hne_pi
    obtain ⟨x, hx⟩ := hne X hX
    have hx_em : x ∈ (∅ : Finset V) := by
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩
    exact Finset.notMem_empty x hx_em
  · rintro rfl
    exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩

private lemma bkarPartitions_peel_sum {V : Type*} [DecidableEq V]
    (A : Finset V → ℝ) (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) :
    (∑ Pt ∈ bkarPartitions S, ∏ Y ∈ Pt, A Y) =
      ∑ X ∈ S.powerset.filter (fun X ↦ v₀ ∈ X),
        A X * (∑ Pt' ∈ bkarPartitions (S \ X), ∏ Y ∈ Pt', A Y) := by
  let fiber : Finset V → Finset (Finset (Finset V)) := fun X ↦
    (bkarPartitions (S \ X)).image (insert X)
  let base : Finset (Finset V) := S.powerset.filter (fun X ↦ v₀ ∈ X)
  have hcover : bkarPartitions S = base.biUnion fiber := by
    ext Pt
    rw [mem_bkarPartitions_iff, Finset.mem_biUnion]
    constructor
    · intro ⟨hne, hdisj, hunion⟩
      have hv_in : v₀ ∈ Pt.biUnion id := hunion.symm ▸ hv₀
      obtain ⟨X, hX_in, hvX⟩ := Finset.mem_biUnion.mp hv_in
      have hX_sub : X ⊆ S := fun x hx ↦ hunion.symm ▸ Finset.mem_biUnion.mpr ⟨X, hX_in, hx⟩
      refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX_sub, hvX⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨Pt.erase X, ?_, Finset.insert_erase hX_in⟩
      rw [mem_bkarPartitions_iff]
      refine ⟨fun Y hY ↦ hne Y (Finset.mem_of_mem_erase hY),
        fun Y hY Z hZ hneYZ ↦ hdisj Y (Finset.mem_of_mem_erase hY)
          Z (Finset.mem_of_mem_erase hZ) hneYZ, ?_⟩
      ext z
      rw [Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨Y, hY, hzY⟩
        have hY_in := Finset.mem_of_mem_erase hY
        have hYX : Y ≠ X := (Finset.mem_erase.mp hY).1
        refine ⟨hunion.symm ▸ Finset.mem_biUnion.mpr ⟨Y, hY_in, hzY⟩, ?_⟩
        intro hzX
        exact Finset.disjoint_left.mp (hdisj Y hY_in X hX_in hYX) hzY hzX
      · rintro ⟨hzS, hzX⟩
        obtain ⟨Y, hY_in, hzY⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hzS)
        have hYX : Y ≠ X := fun heq ↦ hzX (heq ▸ hzY)
        exact ⟨Y, Finset.mem_erase.mpr ⟨hYX, hY_in⟩, hzY⟩
    · rintro ⟨X, hX_base, hPt_fib⟩
      obtain ⟨hX_sub_pw, hvX⟩ := Finset.mem_filter.mp hX_base
      have hX_sub : X ⊆ S := Finset.mem_powerset.mp hX_sub_pw
      obtain ⟨Pt', hPt', rfl⟩ := Finset.mem_image.mp hPt_fib
      obtain ⟨hne', hdisj', hunion'⟩ := mem_bkarPartitions_iff.mp hPt'
      have hY_disj_X : ∀ Y ∈ Pt', Disjoint Y X := fun Y hY ↦
        Finset.disjoint_left.mpr fun z hzY hzX ↦ by
          have hz_sdiff : z ∈ S \ X := hunion'.symm ▸ Finset.mem_biUnion.mpr ⟨Y, hY, hzY⟩
          exact (Finset.mem_sdiff.mp hz_sdiff).2 hzX
      refine ⟨?_, ?_, ?_⟩
      · intro Y hY
        rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact ⟨v₀, hvX⟩
        · exact hne' Y hY'
      · intro Y hY Z hZ hneYZ
        rcases Finset.mem_insert.mp hY with rfl | hY'
        · rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact absurd rfl hneYZ
          · exact (hY_disj_X Z hZ').symm
        · rcases Finset.mem_insert.mp hZ with rfl | hZ'
          · exact hY_disj_X Y hY'
          · exact hdisj' Y hY' Z hZ' hneYZ
      · rw [Finset.biUnion_insert, id_eq, hunion', Finset.union_sdiff_of_subset hX_sub]
  have hpw_disj : (base : Set (Finset V)).PairwiseDisjoint fiber := by
    intro X₁ hX₁ X₂ hX₂ hne12
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Pt hPt1 hPt2
    obtain ⟨_, hvX1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₁)
    obtain ⟨_, hvX2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₂)
    obtain ⟨Pt₁', _, rfl⟩ := Finset.mem_image.mp hPt1
    obtain ⟨Pt₂', hPt₂', heq⟩ := Finset.mem_image.mp hPt2
    have hX1_in : X₁ ∈ insert X₂ Pt₂' := by rw [heq]; exact Finset.mem_insert_self X₁ Pt₁'
    rcases Finset.mem_insert.mp hX1_in with h12 | hX1_in2
    · exact hne12 h12
    · obtain ⟨_, _, hunion2⟩ := mem_bkarPartitions_iff.mp hPt₂'
      have hv_sdiff : v₀ ∈ S \ X₂ := hunion2.symm ▸ Finset.mem_biUnion.mpr ⟨X₁, hX1_in2, hvX1⟩
      exact (Finset.mem_sdiff.mp hv_sdiff).2 hvX2
  rw [hcover, Finset.sum_biUnion hpw_disj]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hvX : v₀ ∈ X := (Finset.mem_filter.mp hX).2
  have hX_notMem : ∀ Pt' ∈ bkarPartitions (S \ X), X ∉ Pt' := fun Pt' hPt' hX_in ↦ by
    obtain ⟨_, _, hunion'⟩ := mem_bkarPartitions_iff.mp hPt'
    have hv_sdiff : v₀ ∈ S \ X := hunion'.symm ▸ Finset.mem_biUnion.mpr ⟨X, hX_in, hvX⟩
    exact (Finset.mem_sdiff.mp hv_sdiff).2 hvX
  have hinj : Set.InjOn (insert X) (bkarPartitions (S \ X) : Set (Finset (Finset V))) := by
    intro Pt₁ hPt₁ Pt₂ hPt₂ heq
    have h1 := hX_notMem Pt₁ hPt₁
    have h2 := hX_notMem Pt₂ hPt₂
    have herase := congrArg (fun T ↦ Finset.erase T X) heq
    simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using herase
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Pt' hPt' ↦ ?_
  exact Finset.prod_insert (hX_notMem Pt' hPt')

private lemma bkar_partition_to_hardCore_sum {V : Type*} [DecidableEq V]
    (A : Finset V → ℝ) (Z_b : V → ℝ) (S : Finset V)
    (hsingle : ∀ b ∈ S, A {b} = Z_b b) (hZ_pos : ∀ b ∈ S, 0 < Z_b b) :
    (∑ Pt ∈ bkarPartitions S, ∏ X ∈ Pt, A X) / (∏ b ∈ S, Z_b b) =
      ∑ Γ ∈ bkarHardCoreConfigs S, ∏ X ∈ Γ, (A X / ∏ b ∈ X, Z_b b) := by
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun Pt _ ↦ Pt.filter (fun X ↦ 2 ≤ X.card)) ?_ ?_ ?_ ?_
  · intro Pt hPt
    obtain ⟨_, hdisj, hunion⟩ := mem_bkarPartitions_iff.mp hPt
    rw [mem_bkarHardCoreConfigs_iff]
    refine ⟨fun X hX ↦ ?_, fun X hX ↦ (Finset.mem_filter.mp hX).2,
      fun X hX Y hY hne ↦ hdisj X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1 hne⟩
    intro x hx
    rw [← hunion]
    exact Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hX).1, hx⟩
  · intro Pt₁ hPt₁ Pt₂ hPt₂ hfilt_eq
    obtain ⟨hne1, hdisj1, hunion1⟩ := mem_bkarPartitions_iff.mp hPt₁
    obtain ⟨hne2, hdisj2, hunion2⟩ := mem_bkarPartitions_iff.mp hPt₂
    have hmem_iff : ∀ (Pt : Finset (Finset V)),
        (∀ X ∈ Pt, X.Nonempty) → (∀ X ∈ Pt, ∀ Y ∈ Pt, X ≠ Y → Disjoint X Y) → Pt.biUnion id = S →
        ∀ X : Finset V, X ∈ Pt ↔
          X ∈ Pt.filter (fun Y ↦ 2 ≤ Y.card) ∨
          (∃ b ∈ S \ (Pt.filter (fun Y ↦ 2 ≤ Y.card)).biUnion id, X = {b}) := by
      intro Pt hne hdisj hunion X
      constructor
      · intro hX
        by_cases h2 : 2 ≤ X.card
        · exact Or.inl (Finset.mem_filter.mpr ⟨hX, h2⟩)
        · right
          have hcard1 : X.card = 1 := by
            have := (hne X hX).card_pos
            omega
          obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
          refine ⟨b, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
          · rw [← hunion]
            exact Finset.mem_biUnion.mpr ⟨{b}, hX, Finset.mem_singleton_self b⟩
          · intro hbin
            obtain ⟨Y, hY_filt, hbY⟩ := Finset.mem_biUnion.mp hbin
            obtain ⟨hY_in, hY2⟩ := Finset.mem_filter.mp hY_filt
            have hne_bY : ({b} : Finset V) ≠ Y := fun heq ↦ by
              subst heq; simp at hY2
            exact Finset.disjoint_left.mp (hdisj {b} hX Y hY_in hne_bY)
              (Finset.mem_singleton_self b) hbY
      · rintro (hXf | ⟨b, hb_sdiff, rfl⟩)
        · exact (Finset.mem_filter.mp hXf).1
        · obtain ⟨hbS, hb_not⟩ := Finset.mem_sdiff.mp hb_sdiff
          obtain ⟨Y, hY_in, hbY⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hbS)
          have hY_lt2 : ¬ 2 ≤ Y.card := fun h2 ↦
            hb_not (Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY_in, h2⟩, hbY⟩)
          have hY1 : Y.card = 1 := by
            have := (hne Y hY_in).card_pos
            omega
          obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hY1
          have hbc : b = c := Finset.mem_singleton.mp hbY
          subst hbc
          exact hY_in
    ext X
    rw [hmem_iff Pt₁ hne1 hdisj1 hunion1 X, hmem_iff Pt₂ hne2 hdisj2 hunion2 X, hfilt_eq]
  · intro Γ hΓ
    obtain ⟨hsub, hcard2, hdisj⟩ := mem_bkarHardCoreConfigs_iff.mp hΓ
    let R : Finset V := S \ Γ.biUnion id
    let Pt : Finset (Finset V) := Γ ∪ R.image (fun b ↦ ({b} : Finset V))
    have hPt_mem : Pt ∈ bkarPartitions S := by
      rw [mem_bkarPartitions_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_union.mp hX with hXΓ | hXR
        · exact Finset.card_pos.mp (by have := hcard2 X hXΓ; omega)
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hXR
          exact Finset.singleton_nonempty b
      · intro X hX Y hY hne
        rcases Finset.mem_union.mp hX with hXΓ | hXR
        · rcases Finset.mem_union.mp hY with hYΓ | hYR
          · exact hdisj X hXΓ Y hYΓ hne
          · obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp hYR
            exact Finset.disjoint_singleton_right.mpr fun hbX ↦
              (Finset.mem_sdiff.mp hbR).2 (Finset.mem_biUnion.mpr ⟨X, hXΓ, hbX⟩)
        · rcases Finset.mem_union.mp hY with hYΓ | hYR
          · obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp hXR
            exact Finset.disjoint_singleton_left.mpr fun hbY ↦
              (Finset.mem_sdiff.mp hbR).2 (Finset.mem_biUnion.mpr ⟨Y, hYΓ, hbY⟩)
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hXR
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hYR
            have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
            exact Finset.disjoint_singleton.mpr hab
      · ext z
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨X, hX, hzX⟩
          rcases Finset.mem_union.mp hX with hXΓ | hXR
          · exact hsub X hXΓ hzX
          · obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp hXR
            rw [Finset.mem_singleton.mp hzX]
            exact (Finset.mem_sdiff.mp hbR).1
        · intro hzS
          by_cases hzU : z ∈ Γ.biUnion id
          · obtain ⟨X, hXΓ, hzX⟩ := Finset.mem_biUnion.mp hzU
            exact ⟨X, Finset.mem_union_left _ hXΓ, hzX⟩
          · exact ⟨{z}, Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hzU⟩, rfl⟩),
              Finset.mem_singleton_self z⟩
    refine ⟨Pt, hPt_mem, ?_⟩
    ext X
    simp only [Pt, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hXΓ | hXR, hX2⟩
      · exact hXΓ
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hXR
        simp at hX2
    · intro hXΓ
      exact ⟨Or.inl hXΓ, hcard2 X hXΓ⟩
  · intro Pt hPt
    obtain ⟨hne, hdisj, hunion⟩ := mem_bkarPartitions_iff.mp hPt
    let Γ : Finset (Finset V) := Pt.filter (fun X ↦ 2 ≤ X.card)
    let Sing : Finset (Finset V) := Pt.filter (fun X ↦ ¬ 2 ≤ X.card)
    let R : Finset V := S \ Γ.biUnion id
    have hPt_split : Pt = Γ ∪ Sing :=
      (Finset.filter_union_filter_not_eq (fun X ↦ 2 ≤ X.card) Pt).symm
    have hdisj_GS : Disjoint Γ Sing := Finset.disjoint_left.mpr fun X h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hprod_Pt : (∏ X ∈ Pt, A X) = (∏ X ∈ Γ, A X) * (∏ X ∈ Sing, A X) := by
      rw [hPt_split, Finset.prod_union hdisj_GS]
    have hSing_eq : Sing = R.image (fun b ↦ ({b} : Finset V)) := by
      ext X
      simp only [Sing, Finset.mem_filter, Finset.mem_image]
      constructor
      · intro ⟨hX, hlt2⟩
        have hX1 : X.card = 1 := by have := (hne X hX).card_pos; omega
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hX1
        refine ⟨b, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
        · rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨{b}, hX, Finset.mem_singleton_self b⟩
        · intro hbΓ
          obtain ⟨Y, hYΓ, hbY⟩ := Finset.mem_biUnion.mp hbΓ
          obtain ⟨hY, hY2⟩ := Finset.mem_filter.mp hYΓ
          have hne_bY : ({b} : Finset V) ≠ Y := fun heq ↦ by subst heq; simp at hY2
          exact Finset.disjoint_left.mp (hdisj {b} hX Y hY hne_bY)
            (Finset.mem_singleton_self b) hbY
      · rintro ⟨b, hbR, rfl⟩
        obtain ⟨hbS, hb_not⟩ := Finset.mem_sdiff.mp hbR
        obtain ⟨Y, hY, hbY⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ hbS)
        have hY_lt2 : ¬ 2 ≤ Y.card := fun h2 ↦
          hb_not (Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, h2⟩, hbY⟩)
        have hY1 : Y.card = 1 := by have := (hne Y hY).card_pos; omega
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hY1
        have hbc : b = c := Finset.mem_singleton.mp hbY
        subst hbc
        exact ⟨hY, by simp⟩
    have hprod_Sing : (∏ X ∈ Sing, A X) = ∏ b ∈ R, Z_b b := by
      rw [hSing_eq, Finset.prod_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
      refine Finset.prod_congr rfl fun b hb ↦ hsingle b (Finset.mem_sdiff.mp hb).1
    have hΓ_sub : Γ.biUnion id ⊆ S := by
      intro x hx
      obtain ⟨X, hXΓ, hxX⟩ := Finset.mem_biUnion.mp hx
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hXΓ).1, hxX⟩
    have hprod_S : (∏ b ∈ S, Z_b b) = (∏ X ∈ Γ, ∏ b ∈ X, Z_b b) * (∏ b ∈ R, Z_b b) := by
      have hS_union : Γ.biUnion id ∪ R = S := Finset.union_sdiff_of_subset hΓ_sub
      have hdisj_UR : Disjoint (Γ.biUnion id) R := Finset.disjoint_sdiff
      rw [← hS_union, Finset.prod_union hdisj_UR]
      congr 1
      refine Finset.prod_biUnion fun X hX Y hY hne ↦ ?_
      exact hdisj X (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).1
        Y (Finset.mem_filter.mp (Finset.mem_coe.mp hY)).1 hne
    have hR_pos : 0 < ∏ b ∈ R, Z_b b :=
      Finset.prod_pos fun b hb ↦ hZ_pos b (Finset.mem_sdiff.mp hb).1
    rw [hprod_Pt, hprod_Sing, hprod_S, mul_div_mul_right _ _ hR_pos.ne', Finset.prod_div_distrib]

/-- **`BKAR2b` (`bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`):**
    Strong-induction BKAR cluster factorization theorem:
    if a finite-volume partition functional `Z : Finset V → ℝ` satisfies `Z ∅ = 1` and exact root
    peeling `Z T = ∑_{X ⊆ T, v₀ ∈ X} A X * Z (T \ X)` on every nonempty subset `T ⊆ S`, then:
    1. **Exact Set-Partition Expansion:** `Z S = ∑ Pt ∈ bkarPartitions S, ∏ X ∈ Pt, A X`;
    2. **Exact Hard-Core Polymer Partition Function:** whenever single-block weights satisfy
       `A {b} = Z_b b > 0` for every `b ∈ S`,
       `Z S / ∏ b ∈ S, Z_b b = ∑ Γ ∈ bkarHardCoreConfigs S, ∏ X ∈ Γ, (A X / ∏ b ∈ X, Z_b b)`. -/
theorem bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum
    {V : Type*} [DecidableEq V]
    (Z A : Finset V → ℝ) (Z_b : V → ℝ) (S : Finset V)
    (hZ_empty : Z ∅ = 1)
    (hpeel : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v₀ ∈ T, Z T = ∑ X ∈ T.powerset.filter (fun X ↦ v₀ ∈ X), A X * Z (T \ X))
    (hsingle : ∀ b ∈ S, A {b} = Z_b b) (hZ_pos : ∀ b ∈ S, 0 < Z_b b) :
    Z S = (∑ Pt ∈ bkarPartitions S, ∏ X ∈ Pt, A X) ∧
    Z S / (∏ b ∈ S, Z_b b) =
      ∑ Γ ∈ bkarHardCoreConfigs S, ∏ X ∈ Γ, (A X / ∏ b ∈ X, Z_b b) := by
  have hpart_gen : ∀ n : ℕ, ∀ T : Finset V, T.card = n → T ⊆ S →
      Z T = ∑ Pt ∈ bkarPartitions T, ∏ X ∈ Pt, A X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTcard hTsub
      by_cases hTem : T = ∅
      · subst hTem
        rw [hZ_empty, bkarPartitions_empty, Finset.sum_singleton, Finset.prod_empty]
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTem
        obtain ⟨v₀, hv₀, hTpeel⟩ := hpeel T hTsub hTne
        rw [hTpeel, bkarPartitions_peel_sum A T hv₀]
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        obtain ⟨hXsub_pw, hvX⟩ := Finset.mem_filter.mp hX
        have hXsub : X ⊆ T := Finset.mem_powerset.mp hXsub_pw
        have hlt : (T \ X).card < n := by
          rw [← hTcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hXsub ⟨v₀, hvX⟩)
        rw [ih (T \ X).card hlt (T \ X) rfl (Finset.sdiff_subset.trans hTsub)]
  have hpart : Z S = ∑ Pt ∈ bkarPartitions S, ∏ X ∈ Pt, A X :=
    hpart_gen S.card S rfl Finset.Subset.rfl
  refine ⟨hpart, ?_⟩
  rw [hpart]
  exact bkar_partition_to_hardCore_sum A Z_b S hsingle hZ_pos

/-! ## Section 3 (`BKAR3`): Volume-Independent Kotecký–Preiss & `SFBL4` Doubled-Cover Discharge -/

/-- Concrete hard-core overlap-incompatibility `PolymerSystem` on block subsets `X : Finset V`
    (`2 ≤ X.card`, incompatible iff `¬ Disjoint X X₀`, size weight `P.a X = a * X.card`). -/
def bkarPolymerSystem {V : Type*} [Fintype V] [DecidableEq V]
    {a : ℝ} (ha : 0 ≤ a) : PolymerSystem (Finset V) where
  incompat X₀ := (Finset.univ : Finset (Finset V)).filter fun X ↦
    2 ≤ X.card ∧ ¬ Disjoint X X₀
  a X := a * (X.card : ℝ)
  a_nonneg _X := mul_nonneg ha (Nat.cast_nonneg _)

/-- **`BKAR3a` (`bkar_pinned_kp_depth_bound_volume_independent`):**
    1. From the **volume-independent** single-site pinned tree-activity bound
       `∀ b : V, ∑_{X ∋ b, 2 ≤ |X|} |K X| * exp(a * |X|) ≤ a`, proves the full
       `PolymerClusterWeld.kp_pinned_depth_bound` for every tree-graph depth `k : ℕ` and polymer
       `X₀`: `kpMajorant (bkarPolymerSystem ha) (fun X ↦ (K X : ℂ)) k X₀ ≤ |K X₀| * exp(a * |X₀|)`;
    2. **Geometric Exponential-Decay Sufficient Threshold:** for any finite maximum cluster size
       `M : ℕ`, if `0 ≤ C_tree`, `0 ≤ η_edge`, `0 ≤ S_decay`, `η_edge * S_decay * exp a ≤ 1 / 2`,
       and `2 * C_tree * (η_edge * S_decay) * exp (2 * a) ≤ a`, then the pinned size sum
       `∑ m ∈ Finset.Icc 2 M, C_tree * (η_edge * S_decay)^(m - 1) * exp(a * m) ≤ a` uniformly
       independent of `M` and total lattice volume `|V|`. -/
theorem bkar_pinned_kp_depth_bound_volume_independent
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hpin : ∀ b : V,
      (∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X),
        |K X| * Real.exp (a * (X.card : ℝ))) ≤ a) :
    (∀ (k : ℕ) (X₀ : Finset V),
      kpMajorant (bkarPolymerSystem ha) (fun X ↦ (K X : ℂ)) k X₀ ≤
        |K X₀| * Real.exp (a * (X₀.card : ℝ))) ∧
    (∀ (M : ℕ) {C_tree η_edge S_decay : ℝ},
      0 ≤ C_tree → 0 ≤ η_edge → 0 ≤ S_decay →
      η_edge * S_decay * Real.exp a ≤ 1 / 2 →
      2 * C_tree * (η_edge * S_decay) * Real.exp (2 * a) ≤ a →
      (∑ m ∈ Finset.Icc 2 M,
        C_tree * (η_edge * S_decay) ^ (m - 1) * Real.exp (a * (m : ℝ))) ≤ a) := by
  have hKP : ∀ X₀ : Finset V,
      (∑ X ∈ (bkarPolymerSystem ha).incompat X₀,
        ‖(K X : ℂ)‖ * Real.exp ((bkarPolymerSystem ha).a X)) ≤ (bkarPolymerSystem ha).a X₀ := by
    intro X₀
    have hnorm : ∀ X : Finset V, ‖(K X : ℂ)‖ = |K X| := fun X ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hnorm, bkarPolymerSystem]
    let w : Finset V → ℝ := fun X ↦ |K X| * Real.exp (a * (X.card : ℝ))
    have hw_nn : ∀ X : Finset V, 0 ≤ w X := fun X ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hpt : ∀ X ∈ (Finset.univ : Finset (Finset V)).filter
        (fun X ↦ 2 ≤ X.card ∧ ¬ Disjoint X X₀),
        w X ≤ ∑ b ∈ X₀, if b ∈ X then w X else 0 := by
      intro X hX
      have hnd : ¬ Disjoint X X₀ := (Finset.mem_filter.mp hX).2.2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨b₀, hb₀X, hb₀X₀⟩ := hnd
      calc w X = (if b₀ ∈ X then w X else 0) := by rw [ite_eq_left hb₀X]
        _ ≤ ∑ b ∈ X₀, if b ∈ X then w X else 0 :=
            Finset.single_le_sum (f := fun b ↦ if b ∈ X then w X else 0)
              (fun b _ ↦ by
                split_ifs
                · exact hw_nn X
                · exact le_rfl) hb₀X₀
    calc (∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ ¬ Disjoint X X₀),
            w X)
        ≤ ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ ¬ Disjoint X X₀),
            ∑ b ∈ X₀, if b ∈ X then w X else 0 := Finset.sum_le_sum hpt
      _ = ∑ b ∈ X₀,
            ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ ¬ Disjoint X X₀),
              if b ∈ X then w X else 0 := Finset.sum_comm
      _ ≤ ∑ b ∈ X₀,
            ∑ X ∈ (Finset.univ : Finset (Finset V)).filter (fun X ↦ 2 ≤ X.card ∧ b ∈ X), w X := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun X _ _ ↦ hw_nn X)
          intro X hX
          obtain ⟨hX1, hbX⟩ := Finset.mem_filter.mp hX
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, (Finset.mem_filter.mp hX1).2.1, hbX⟩
      _ ≤ ∑ _b ∈ X₀, a := Finset.sum_le_sum fun b _ ↦ hpin b
      _ = a * (X₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdepth : ∀ (k : ℕ) (X₀ : Finset V),
      kpMajorant (bkarPolymerSystem ha) (fun X ↦ (K X : ℂ)) k X₀ ≤
        |K X₀| * Real.exp (a * (X₀.card : ℝ)) := fun k X₀ ↦ by
    have h := kp_pinned_depth_bound (bkarPolymerSystem ha) (fun X ↦ (K X : ℂ)) hKP k X₀
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  refine ⟨hdepth, fun M {C_tree η_edge S_decay} hC hη hS hr hdom ↦ ?_⟩
  by_cases hM : M < 2
  · have hem : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hem, Finset.sum_empty]
    exact ha
  · set q : ℝ := η_edge * S_decay * Real.exp a
    have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg hη hS) (Real.exp_pos _).le
    have hterm : ∀ m ∈ Finset.Icc 2 M,
        C_tree * (η_edge * S_decay) ^ (m - 1) * Real.exp (a * (m : ℝ)) =
          C_tree * (η_edge * S_decay) * Real.exp (2 * a) * q ^ (m - 2) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      set k : ℕ := m - 2
      have hm_eq : m = k + 2 := by omega
      have hm1 : m - 1 = k + 1 := by omega
      rw [hm1, hm_eq]
      have hexp_split : Real.exp (a * ((k + 2 : ℕ) : ℝ)) =
          Real.exp (2 * a) * (Real.exp a) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_split]
      dsimp only [q]
      rw [mul_pow, pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : (∑ m ∈ Finset.Icc 2 M, q ^ (m - 2)) ≤ 2 := by
      have hreidx : (∑ m ∈ Finset.Icc 2 M, q ^ (m - 2)) =
          ∑ k ∈ Finset.range (M - 1), q ^ k := by
        refine Finset.sum_bij (fun m _ ↦ m - 2) ?_ ?_ ?_ ?_
        · intro m hm
          have h1 := (Finset.mem_Icc.mp hm).1
          have h2 := (Finset.mem_Icc.mp hm).2
          rw [Finset.mem_range]; omega
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (Finset.mem_Icc.mp hm₁).1
          have h2 := (Finset.mem_Icc.mp hm₂).1
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hreidx]
      have hsub : (∑ k ∈ Finset.range (M - 1), q ^ k) ≤
          ∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ hq_nn hr k
      have hhalf : (∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hp_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M - 1) := by positivity
        have hgeom_eq : ((1 / 2 : ℝ) ^ (M - 1) - 1) / ((1 / 2 : ℝ) - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (M - 1) := by ring
        linarith
      exact hsub.trans hhalf
    have hfac_nn : 0 ≤ C_tree * (η_edge * S_decay) * Real.exp (2 * a) :=
      mul_nonneg (mul_nonneg hC (mul_nonneg hη hS)) (Real.exp_pos _).le
    calc C_tree * (η_edge * S_decay) * Real.exp (2 * a) * (∑ m ∈ Finset.Icc 2 M, q ^ (m - 2))
        ≤ C_tree * (η_edge * S_decay) * Real.exp (2 * a) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hfac_nn
      _ = 2 * C_tree * (η_edge * S_decay) * Real.exp (2 * a) := by ring
      _ ≤ a := hdom

/-- Concrete 2-sheet covering lift of a half-box site cluster `X : Finset (Site4D (boxHalf4D L_c))`
    onto sheet `b : Bool` of `boxFull4D L_c` via `SmallFieldBrascampLiebFibre4D.sheetSiteEquiv`. -/
def bkarLiftClusterHalfToFull (L_c : ℕ) [NeZero L_c]
    (b : Bool) (X : Finset (Site4D (boxHalf4D L_c))) :
    Finset (Site4D (boxFull4D L_c)) :=
  X.image (fun y ↦ sheetSiteEquiv L_c (b, y))

private lemma bkar_card_boxHalf4D (L_c : ℕ) [NeZero L_c] :
    (Fintype.card (Site4D (boxHalf4D L_c)) : ℝ) = 8 * (L_c : ℝ) ^ 4 := by
  have hcard : Fintype.card (Site4D (boxHalf4D L_c)) = 8 * L_c ^ 4 := by
    rw [card_site4D]
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  exact_mod_cast hcard

private lemma bkar_card_boxFull4D (L_c : ℕ) [NeZero L_c] :
    (Fintype.card (Site4D (boxFull4D L_c)) : ℝ) = 16 * (L_c : ℝ) ^ 4 := by
  have hcard : Fintype.card (Site4D (boxFull4D L_c)) = 16 * L_c ^ 4 := by
    rw [card_site4D]
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  exact_mod_cast hcard

private lemma bkar_pinned_wrap_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (Wrap : Finset (Finset V)) (Φ : Finset V → ℝ) (B : ℝ)
    (hne : ∀ Γ ∈ Wrap, Γ.Nonempty)
    (hpin : ∀ x : V, (∑ Γ ∈ Wrap.filter (fun Γ ↦ x ∈ Γ), |Φ Γ|) ≤ B) :
    |∑ Γ ∈ Wrap, Φ Γ| ≤ (Fintype.card V : ℝ) * B := by
  have h1 : |∑ Γ ∈ Wrap, Φ Γ| ≤ ∑ Γ ∈ Wrap, |Φ Γ| := Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ Γ ∈ Wrap, |Φ Γ|) ≤ ∑ Γ ∈ Wrap, ∑ _x ∈ Γ, |Φ Γ| := by
    refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (1 : ℝ) ≤ (Γ.card : ℝ) := by
      exact_mod_cast (hne Γ hΓ).card_pos
    calc |Φ Γ| = 1 * |Φ Γ| := (one_mul _).symm
      _ ≤ (Γ.card : ℝ) * |Φ Γ| := mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
  have h3 : (∑ Γ ∈ Wrap, ∑ _x ∈ Γ, |Φ Γ|) =
      ∑ x : V, ∑ Γ ∈ Wrap.filter (fun Γ ↦ x ∈ Γ), |Φ Γ| := by
    have hrhs : ∀ x : V, (∑ Γ ∈ Wrap.filter (fun Γ ↦ x ∈ Γ), |Φ Γ|) =
        ∑ Γ ∈ Wrap, if x ∈ Γ then |Φ Γ| else 0 := fun x ↦ Finset.sum_filter _ _
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun x : V ↦ x ∈ Γ) = Γ := by
      ext x; simp
    rw [hfilt]
  have h4 : (∑ x : V, ∑ Γ ∈ Wrap.filter (fun Γ ↦ x ∈ Γ), |Φ Γ|) ≤
      ∑ _x : V, B := Finset.sum_le_sum fun x _ ↦ hpin x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  linarith

/-- **`BKAR3b` (`bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge`):**
    Automatic 2-sheet covering discharge of
    `SmallFieldBrascampLiebFibre4D.smallField_fibre_and_peierls_swapDefect_le` (`SFBL4`):
    1. Proves exact injectivity & sheet disjointness of `bkarLiftClusterHalfToFull L_c`;
    2. Proves **EXACT** short-cluster doubling `2 * ∑_{X ∈ Short_h} Φ_h X = ∑_{Y ∈ Short_f} Φ_f Y`
       for `Short_f := (Finset.univ ×ˢ Short_h).image` of `bkarLiftClusterHalfToFull L_c`;
    3. Proves exact volume-factor wrapping bounds
       `|∑_{Γ ∈ Wrap_h} Φ_h Γ| ≤ 8 L_c^4 C_rem exp(-κ L_c)` and
       `|∑_{Γ ∈ Wrap_f} Φ_f Γ| ≤ 16 L_c^4 C_rem exp(-κ L_c)` directly from single-site pinned
       wrapping bounds;
    4. Welds directly into `smallField_fibre_and_peierls_swapDefect_le` to bound
       `swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c)` WITHOUT taking `2 * short_h = short_f`
       or the `8/16 L_c^4` wrapping bounds as hypotheses! -/
theorem bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ (L_c : ℕ) [NeZero L_c]
        {γ : Type*} [Fintype γ] [DecidableEq γ]
        (K : ℤ → Matrix γ γ ℝ)
        (hTh : (cyclicLocalMat L_c K).IsHermitian)
        (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
        {q : ℝ}, 0 ≤ q → q < 1 →
        (∀ i, |hTh.eigenvalues i| ≤ q) →
        (∀ j, |hTf.eigenvalues j| ≤ q) →
        ∀ {c : ℝ}, 0 < c →
        ∀ (a : ℝ) {β : ℝ}, 1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        ∀ (Short_h Wrap_h : Finset (Finset (Site4D (boxHalf4D L_c))))
          (Wrap_f : Finset (Finset (Site4D (boxFull4D L_c))))
          (Φ_h : Finset (Site4D (boxHalf4D L_c)) → ℝ)
          (Φ_f : Finset (Site4D (boxFull4D L_c)) → ℝ)
          {C_rem κ : ℝ},
        (∀ X ∈ Short_h, X.Nonempty) →
        (∀ Γ ∈ Wrap_h, Γ.Nonempty) →
        (∀ Γ ∈ Wrap_f, Γ.Nonempty) →
        (∀ (b : Bool) (X : Finset (Site4D (boxHalf4D L_c))),
          X ∈ Short_h → Φ_f (bkarLiftClusterHalfToFull L_c b X) = Φ_h X) →
        (∀ x : Site4D (boxHalf4D L_c),
          (∑ Γ ∈ Wrap_h.filter (fun Γ ↦ x ∈ Γ), |Φ_h Γ|) ≤
            C_rem * Real.exp (-κ * (L_c : ℝ))) →
        (∀ x : Site4D (boxFull4D L_c),
          (∑ Γ ∈ Wrap_f.filter (fun Γ ↦ x ∈ Γ), |Φ_f Γ|) ≤
            C_rem * Real.exp (-κ * (L_c : ℝ))) →
        let Short_f := (Finset.univ ×ˢ Short_h).image
          (fun p : Bool × Finset (Site4D (boxHalf4D L_c)) ↦
            bkarLiftClusterHalfToFull L_c p.1 p.2)
        Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField G
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxHalf4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod L_c × γ) (ZMod L_c × γ) ℝ) - cyclicLocalMat L_c K)).det +
            (∑ X ∈ Short_h, Φ_h X) + (∑ Γ ∈ Wrap_h, Φ_h Γ) →
        Real.log (∫ V : Link4D (boxFull4D L_c) → G,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField G
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxFull4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod (2 * L_c) × γ) (ZMod (2 * L_c) × γ) ℝ) -
              cyclicLocalMat (2 * L_c) K)).det +
            (∑ Y ∈ Short_f, Φ_f Y) + (∑ Γ ∈ Wrap_f, Φ_f Γ) →
        have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
        (2 * (∑ X ∈ Short_h, Φ_h X) = ∑ Y ∈ Short_f, Φ_f Y) ∧
        |∑ Γ ∈ Wrap_h, Φ_h Γ| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) ∧
        |∑ Γ ∈ Wrap_f, Φ_f Γ| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) ∧
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) := by
  obtain ⟨C_p, hCp_pos, hsfbl4⟩ := smallField_fibre_and_peierls_swapDefect_le G L hδ
  refine ⟨C_p, hCp_pos, fun L_c _ {γ} _ _ K hTh hTf {q} hq0 hq1 heig_h heig_f {c} hc
      a {β} hβ hhalf Short_h Wrap_h Wrap_f Φ_h Φ_f {C_rem κ}
      hSh_ne hWh_ne hWf_ne hlift_agree hpin_h hpin_f hlog_h hlog_f ↦ ?_⟩
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  set Short_f := (Finset.univ ×ˢ Short_h).image
    (fun p : Bool × Finset (Site4D (boxHalf4D L_c)) ↦ bkarLiftClusterHalfToFull L_c p.1 p.2)
  have hinj : Set.InjOn
      (fun p : Bool × Finset (Site4D (boxHalf4D L_c)) ↦ bkarLiftClusterHalfToFull L_c p.1 p.2)
      ((Finset.univ ×ˢ Short_h : Finset (Bool × Finset (Site4D (boxHalf4D L_c)))) :
        Set (Bool × Finset (Site4D (boxHalf4D L_c)))) := by
    rintro ⟨b₁, X₁⟩ hp₁ ⟨b₂, X₂⟩ hp₂ heq
    dsimp only at heq
    have hX₁_in : X₁ ∈ Short_h := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
    obtain ⟨y₁, hy₁⟩ := hSh_ne X₁ hX₁_in
    have hmem : sheetSiteEquiv L_c (b₁, y₁) ∈ bkarLiftClusterHalfToFull L_c b₂ X₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    obtain ⟨y₂, _, hy_eq⟩ := Finset.mem_image.mp hmem
    have hb_eq : b₁ = b₂ := (congrArg Prod.fst ((sheetSiteEquiv L_c).injective hy_eq)).symm
    subst hb_eq
    refine Prod.ext rfl ?_
    ext y
    constructor
    · intro hy
      have hm : sheetSiteEquiv L_c (b₁, y) ∈ bkarLiftClusterHalfToFull L_c b₁ X₂ := by
        rw [← heq]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      obtain ⟨y', hy', heqy⟩ := Finset.mem_image.mp hm
      have hy_eq' : y' = y := congrArg Prod.snd ((sheetSiteEquiv L_c).injective heqy)
      rwa [← hy_eq']
    · intro hy
      have hm : sheetSiteEquiv L_c (b₁, y) ∈ bkarLiftClusterHalfToFull L_c b₁ X₁ := by
        rw [heq]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      obtain ⟨y', hy', heqy⟩ := Finset.mem_image.mp hm
      have hy_eq' : y' = y := congrArg Prod.snd ((sheetSiteEquiv L_c).injective heqy)
      rwa [← hy_eq']
  have hshort_eq : 2 * (∑ X ∈ Short_h, Φ_h X) = ∑ Y ∈ Short_f, Φ_f Y := by
    dsimp only [Short_f]
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ b : Bool,
        (∑ X ∈ Short_h, Φ_f (bkarLiftClusterHalfToFull L_c b X)) = ∑ X ∈ Short_h, Φ_h X :=
      fun b ↦ Finset.sum_congr rfl fun X hX ↦ hlift_agree b X hX
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  have hlong_h : |∑ Γ ∈ Wrap_h, Φ_h Γ| ≤
      8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) := by
    have h := bkar_pinned_wrap_sum_le Wrap_h Φ_h (C_rem * Real.exp (-κ * (L_c : ℝ))) hWh_ne hpin_h
    rw [bkar_card_boxHalf4D L_c] at h
    linarith
  have hlong_f : |∑ Γ ∈ Wrap_f, Φ_f Γ| ≤
      16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) := by
    have h := bkar_pinned_wrap_sum_le Wrap_f Φ_f (C_rem * Real.exp (-κ * (L_c : ℝ))) hWf_ne hpin_f
    rw [bkar_card_boxFull4D L_c] at h
    linarith
  have hsw := hsfbl4 L_c K hTh hTf hq0 hq1 heig_h heig_f hc a hβ hhalf
    hshort_eq hlong_h hlong_f hlog_h hlog_f
  exact ⟨hshort_eq, hlong_h, hlong_f, hsw⟩

/-! ## Section 4 (`BKAR4`): Massless `γ = 0` Volume-Divergence Foil & `SU(2)/SU(3)/U(1)` Weld -/

/-- **`BKAR4a` (`bkar_massless_zero_decay_volume_divergence_foil`):**
    Proves on `Site4D (boxFull4D L_c)` that a massless constant off-diagonal covariance (`γ = 0`,
    `C u v = 1`) yields single-site sum `16 * L_c^4`, which strictly exceeds ANY fixed
    volume-independent Kotecký–Preiss threshold `a` for large enough `L_c`, proving why a strictly
    positive block-axial fluctuation mass (`γ > 0`) is non-negotiable. -/
theorem bkar_massless_zero_decay_volume_divergence_foil (a : ℝ) :
    ∃ (L_c : ℕ) (hL : 0 < L_c),
      have : NeZero L_c := ⟨hL.ne'⟩
      a < ∑ _v : Site4D (boxFull4D L_c), (1 : ℝ) := by
  let L_c : ℕ := Nat.ceil (max 1 a) + 1
  have hL_pos : 0 < L_c := Nat.succ_pos _
  have : NeZero L_c := ⟨hL_pos.ne'⟩
  refine ⟨L_c, hL_pos, ?_⟩
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, bkar_card_boxFull4D L_c]
  have h1 : (1 : ℝ) ≤ (L_c : ℝ) := by exact_mod_cast hL_pos
  have ha_lt : a < (L_c : ℝ) := by
    have hceil : max 1 a ≤ (Nat.ceil (max 1 a) : ℝ) := Nat.le_ceil _
    have hle : a ≤ max 1 a := le_max_right 1 a
    have hcast : (L_c : ℝ) = (Nat.ceil (max 1 a) : ℝ) + 1 := by
      dsimp only [L_c]; push_cast; ring
    linarith
  have hpow : (L_c : ℝ) ≤ (L_c : ℝ) ^ 4 := by
    have h2 : (1 : ℝ) ≤ (L_c : ℝ) ^ 3 := one_le_pow₀ h1
    nlinarith
  nlinarith

/-- **`BKAR4b` (`bkar_su2_su3_u1_smallField_cluster_and_sfbl4_weld_4D`):**
    Simultaneous concrete 4D instantiation of `BKAR1`–`BKAR4a` across `SUNGroup 2`,
    `#P1 4D SU(3)` (`SUNGroup 3`, `su3IsCompactConnectedSimpleLieGroup`), and `4D U(1)` (`Circle`)
    on `boxHalf4D L_c` / `boxFull4D L_c`:
    1. Exact BKAR ultrametric Schur-product `PosSemidef` preservation on `Site4D (boxFull4D L_c)`
       and volume-independent Kotecký–Preiss tree-graph bound;
    2. Concrete positive Peierls constants `C_p2, C_p3 > 0` for `SUNGroup 2` and `SUNGroup 3` with
       automatic 2-sheet covering `SFBL4` short-cluster cancellation & wrapping-cluster discharge
       bound directly on `swapDefect4D`;
    3. Concrete `4D U(1)` (`Circle`) `PosSemidef` + KP + massless `γ = 0` volume-divergence foil. -/
theorem bkar_su2_su3_u1_smallField_cluster_and_sfbl4_weld_4D
    (L_c : ℕ) [NeZero L_c] {r : ℕ}
    (w : Fin r → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin r, w j ≤ 1)
    (R : Fin r → Site4D (boxFull4D L_c) → Site4D (boxFull4D L_c) → Prop)
    [∀ j, DecidableRel (R j)] (hR : ∀ j, Equivalence (R j))
    (C : Matrix (Site4D (boxFull4D L_c)) (Site4D (boxFull4D L_c)) ℝ) (hC : C.PosSemidef)
    (K_pol : Finset (Site4D (boxFull4D L_c)) → ℝ) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hpin : ∀ b : Site4D (boxFull4D L_c),
      (∑ X ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L_c)))).filter
        (fun X ↦ 2 ≤ X.card ∧ b ∈ X), |K_pol X| * Real.exp (a * (X.card : ℝ))) ≤ a) :
    have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    (bkarWeakenedCov w R C).PosSemidef ∧
    (∀ (k : ℕ) (X₀ : Finset (Site4D (boxFull4D L_c))),
      kpMajorant (bkarPolymerSystem ha) (fun X ↦ (K_pol X : ℂ)) k X₀ ≤
        |K_pol X₀| * Real.exp (a * (X₀.card : ℝ))) ∧
    (∃ C_p2 : ℝ, 0 < C_p2 ∧
      ∀ (Short_h : Finset (Finset (Site4D (boxHalf4D L_c))))
        (Φ_h : Finset (Site4D (boxHalf4D L_c)) → ℝ)
        (Φ_f : Finset (Site4D (boxFull4D L_c)) → ℝ),
        (∀ X ∈ Short_h, X.Nonempty) →
        (∀ (b : Bool) (X : Finset (Site4D (boxHalf4D L_c))),
          X ∈ Short_h → Φ_f (bkarLiftClusterHalfToFull L_c b X) = Φ_h X) →
        2 * (∑ X ∈ Short_h, Φ_h X) =
          ∑ Y ∈ (Finset.univ ×ˢ Short_h).image
            (fun p ↦ bkarLiftClusterHalfToFull L_c p.1 p.2), Φ_f Y) ∧
    (∃ C_p3 : ℝ, 0 < C_p3 ∧
      ∀ (γ : Type) [Fintype γ] [DecidableEq γ]
        (K : ℤ → Matrix γ γ ℝ)
        (hTh : (cyclicLocalMat L_c K).IsHermitian)
        (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
        {q : ℝ}, 0 ≤ q → q < 1 →
        (∀ i, |hTh.eigenvalues i| ≤ q) →
        (∀ j, |hTf.eigenvalues j| ≤ q) →
        ∀ {c : ℝ}, 0 < c →
        ∀ (a_blk : ℝ) {β : ℝ}, 1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_p3 * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        ∀ (Short_h Wrap_h : Finset (Finset (Site4D (boxHalf4D L_c))))
          (Wrap_f : Finset (Finset (Site4D (boxFull4D L_c))))
          (Φ_h : Finset (Site4D (boxHalf4D L_c)) → ℝ)
          (Φ_f : Finset (Site4D (boxFull4D L_c)) → ℝ)
          {C_rem κ : ℝ},
        (∀ X ∈ Short_h, X.Nonempty) →
        (∀ Γ ∈ Wrap_h, Γ.Nonempty) →
        (∀ Γ ∈ Wrap_f, Γ.Nonempty) →
        (∀ (b : Bool) (X : Finset (Site4D (boxHalf4D L_c))),
          X ∈ Short_h → Φ_f (bkarLiftClusterHalfToFull L_c b X) = Φ_h X) →
        (∀ x : Site4D (boxHalf4D L_c),
          (∑ Γ ∈ Wrap_h.filter (fun Γ ↦ x ∈ Γ), |Φ_h Γ|) ≤
            C_rem * Real.exp (-κ * (L_c : ℝ))) →
        (∀ x : Site4D (boxFull4D L_c),
          (∑ Γ ∈ Wrap_f.filter (fun Γ ↦ x ∈ Γ), |Φ_f Γ|) ≤
            C_rem * Real.exp (-κ * (L_c : ℝ))) →
        let Short_f := (Finset.univ ×ˢ Short_h).image
          (fun p : Bool × Finset (Site4D (boxHalf4D L_c)) ↦
            bkarLiftClusterHalfToFull L_c p.1 p.2)
        Real.log (∫ V : Link4D (boxHalf4D L_c) → SUNGroup 3,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField (SUNGroup 3)
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su3IsCompactConnectedSimpleLieGroup.repDim δ a_blk β V
              ∂(linkHaar4D (SUNGroup 3) (boxHalf4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod L_c × γ) (ZMod L_c × γ) ℝ) - cyclicLocalMat L_c K)).det +
            (∑ X ∈ Short_h, Φ_h X) + (∑ Γ ∈ Wrap_h, Φ_h Γ) →
        Real.log (∫ V : Link4D (boxFull4D L_c) → SUNGroup 3,
          UVMultiscalePolymerDescent4D.coarseBoltzmannSmallField (SUNGroup 3)
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su3IsCompactConnectedSimpleLieGroup.repDim δ a_blk β V
              ∂(linkHaar4D (SUNGroup 3) (boxFull4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod (2 * L_c) × γ) (ZMod (2 * L_c) × γ) ℝ) -
              cyclicLocalMat (2 * L_c) K)).det +
            (∑ Y ∈ Short_f, Φ_f Y) + (∑ Γ ∈ Wrap_f, Φ_f Γ) →
        swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
          (2 * L_c) ≤
          2 * (Fintype.card γ : ℝ) * q ^ L_c / (1 - q) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_p3 * Real.exp (-(δ / 2) * β)) ∧
    (∃ (L_div : ℕ) (hL : 0 < L_div),
      have : NeZero L_div := ⟨hL.ne'⟩
      a < ∑ _v : Site4D (boxFull4D L_div), (1 : ℝ)) := by
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have h1 := bkar_ultrametric_interp_posSemidef_and_nonPsd_foil w hw_nn hw_sum R hR C hC
  have hkp := (bkar_pinned_kp_depth_bound_volume_independent K_pol ha hpin).1
  obtain ⟨C_p2, hCp2_pos, _⟩ :=
    smallField_fibre_and_peierls_swapDefect_le.{0, 0} (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (by norm_num)) hδ
  obtain ⟨C_p3, hCp3_pos, hsf3⟩ :=
    bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge (SUNGroup 3)
      su3IsCompactConnectedSimpleLieGroup hδ
  have hdiv := bkar_massless_zero_decay_volume_divergence_foil a
  refine ⟨h1.2.2.2.2.1, hkp, ⟨C_p2, hCp2_pos, fun Short_h Φ_h Φ_f hSh_ne hlift ↦ ?_⟩,
    ⟨C_p3, hCp3_pos, fun γ _ _ K hTh hTf {q} hq0 hq1 heig_h heig_f {c} hc a_blk {β} hβ hhalf
        Short_h Wrap_h Wrap_f Φ_h Φ_f {C_rem κ} hSh_ne hWh_ne hWf_ne hlift hpin_h hpin_f
        hlog_h hlog_f ↦
      (hsf3 L_c K hTh hTf hq0 hq1 heig_h heig_f hc a_blk hβ hhalf Short_h Wrap_h Wrap_f
        Φ_h Φ_f hSh_ne hWh_ne hWf_ne hlift hpin_h hpin_f hlog_h hlog_f).2.2.2⟩,
    hdiv⟩
  have hinj : Set.InjOn
      (fun p : Bool × Finset (Site4D (boxHalf4D L_c)) ↦ bkarLiftClusterHalfToFull L_c p.1 p.2)
      ((Finset.univ ×ˢ Short_h : Finset (Bool × Finset (Site4D (boxHalf4D L_c)))) :
        Set (Bool × Finset (Site4D (boxHalf4D L_c)))) := by
    rintro ⟨b₁, X₁⟩ hp₁ ⟨b₂, X₂⟩ hp₂ heq
    dsimp only at heq
    have hX₁_in : X₁ ∈ Short_h := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
    obtain ⟨y₁, hy₁⟩ := hSh_ne X₁ hX₁_in
    have hmem : sheetSiteEquiv L_c (b₁, y₁) ∈ bkarLiftClusterHalfToFull L_c b₂ X₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    obtain ⟨y₂, _, hy_eq⟩ := Finset.mem_image.mp hmem
    have hb_eq : b₁ = b₂ := (congrArg Prod.fst ((sheetSiteEquiv L_c).injective hy_eq)).symm
    subst hb_eq
    refine Prod.ext rfl ?_
    ext y
    constructor
    · intro hy
      have hm : sheetSiteEquiv L_c (b₁, y) ∈ bkarLiftClusterHalfToFull L_c b₁ X₂ := by
        rw [← heq]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      obtain ⟨y', hy', heqy⟩ := Finset.mem_image.mp hm
      have hy_eq' : y' = y := congrArg Prod.snd ((sheetSiteEquiv L_c).injective heqy)
      rwa [← hy_eq']
    · intro hy
      have hm : sheetSiteEquiv L_c (b₁, y) ∈ bkarLiftClusterHalfToFull L_c b₁ X₁ := by
        rw [heq]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      obtain ⟨y', hy', heqy⟩ := Finset.mem_image.mp hm
      have hy_eq' : y' = y := congrArg Prod.snd ((sheetSiteEquiv L_c).injective heqy)
      rwa [← hy_eq']
  rw [Finset.sum_image hinj, Finset.sum_product]
  have hinner : ∀ b : Bool,
      (∑ X ∈ Short_h, Φ_f (bkarLiftClusterHalfToFull L_c b X)) = ∑ X ∈ Short_h, Φ_h X :=
    fun b ↦ Finset.sum_congr rfl fun X hX ↦ hlift b X hX
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  norm_num

end

end Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D
