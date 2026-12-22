/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ProductFormOfTheSliceWeightOnMutuallyFreeLinksAndTheMeanOverOneLink4D

/-!
# The mean of a word of mutually free links under the law of the slice, one link at a time

## What it binds
`spatW` of `Aperanton.BondMoveDecimation4D` and `sliceHaar3D` of
`Aperanton.LatticeGaugeModel4D` (the weight and the reference measure of the law of the slice);
`MutuallyFree` of root 1972; `condLink`, `integral_condLink`, `condLink_update_of_ne` of root
1978.

## The statement it supplies
Lemma F (b) of the first rung (`hand_20261210b/d2_1221/PROOF.md`, section 2) in the form that
its proof uses: for links `e₁, …, e_r` of a mutually free set, the integral against the weight
of the slice of the trace of `A ρ₁(V e₁) W₁ ⋯ ρ_r(V e_r) W_r` times `Φ` is the integral of the
trace of the same word with every `ρ_i(V e_i)` replaced by its mean over the link `e_i`, when
`A`, the `W_i` and `Φ` do not depend on the links of the set. If every one of these means is a
scalar of size at most `u` times a unitary matrix and `A` and the `W_i` are unitary, the
integral is at most `d u ^ r` times the integral of `‖Φ‖` against the weight. The line works
toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `MatCont`, `MatFree`, `matCont_mul`, `matCont_trace`, `matCont_link`, `trace_sandwich`: matrix
  functions of the field.
* `linkMean`, `matCont_linkMean`, `matFree_linkMean`, `condLink_trace_sandwich`: the mean of the
  matrix of a link, and the mean of `tr (A ρ(V e) B)` over the link `e`.
* `Slot`, `wordProd`, `meanProd`, `SlotsOver`, `wordProd_update_of_not_mem`, `matCont_wordProd`,
  `matCont_meanProd`: words of links.
* `integral_wordProd_eq_integral_meanProd`: the mean is taken one link at a time.
* `norm_integral_wordProd_le`: the bound from a bound of the trace of the word of means.
* `ScaledUnitary`, `scaledUnitary_mul`, `norm_trace_le_of_unitary`,
  `norm_trace_mul_le_of_scaledUnitary`, `scaledUnitary_meanProd`,
  `norm_integral_wordProd_le_pow`: the bound `d u ^ r`.

## From which hypotheses
The sides of the slice are even; the weights of the planes are continuous and positive; the
links of the word are different links of one mutually free set; the matrix functions are
continuous. For the bound `d u ^ r`: every one-link mean of the word is a scalar of size at
most `u` times a unitary matrix, and `A` and the matrices between the links are unitary.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology, every slice of even sides,
every dimension `d` of the matrices.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.WordOfMutuallyFreeLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D

noncomputable section

/-! ## Section 1. Matrix functions of the field -/

section Matrices

variable {G : Type*} [TopologicalSpace G] {M : Fin 3 → ℕ} {d : ℕ}

/-- A matrix of continuous functions of the field. -/
def MatCont (B : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, Continuous fun V : Link3D M → G ↦ B V i j

/-- A matrix function of the field that does not see the links of `T`. -/
def MatFree (T : Finset (Link3D M)) (B : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ e ∈ T, ∀ (V : Link3D M → G) (x : G), B (Function.update V e x) = B V

theorem matCont_mul {A B : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont A)
    (hB : MatCont B) : MatCont fun V ↦ A V * B V := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ (hA i k).mul (hB k j)

theorem matCont_trace {B : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hB : MatCont B) :
    Continuous fun V : Link3D M → G ↦ (B V).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum _ fun i _ ↦ hB i i

theorem matCont_link {ρ : G → Matrix (Fin d) (Fin d) ℂ}
    (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j) (e : Link3D M) :
    MatCont fun V : Link3D M → G ↦ ρ (V e) := fun i j ↦ (hρ i j).comp (continuous_apply e)

theorem matCont_one :
    MatCont fun _ : Link3D M → G ↦ (1 : Matrix (Fin d) (Fin d) ℂ) := fun _ _ ↦
  continuous_const

end Matrices

section Algebra

variable {d : ℕ}

/-- The trace of a product of three matrices, with the middle one last. -/
theorem trace_sandwich (A R B : Matrix (Fin d) (Fin d) ℂ) :
    (A * R * B).trace = ∑ i, ∑ k, ∑ j, A i j * B k i * R j k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- A scalar of size at most `u` times a unitary matrix. -/
def ScaledUnitary (u : ℝ) (N : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (c : ℂ) (U : Matrix (Fin d) (Fin d) ℂ), U * Uᴴ = 1 ∧ ‖c‖ ≤ u ∧ N = c • U

theorem unitary_mul {A U : Matrix (Fin d) (Fin d) ℂ} (hA : A * Aᴴ = 1) (hU : U * Uᴴ = 1) :
    (A * U) * (A * U)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul, hA]

theorem scaledUnitary_of_unitary {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1) :
    ScaledUnitary 1 U :=
  ⟨1, U, hU, by simp, by simp⟩

theorem scaledUnitary_mul {u v : ℝ} {N P : Matrix (Fin d) (Fin d) ℂ} (hN : ScaledUnitary u N)
    (hP : ScaledUnitary v P) : ScaledUnitary (u * v) (N * P) := by
  obtain ⟨c, U, hU, hc, rfl⟩ := hN
  obtain ⟨c', U', hU', hc', rfl⟩ := hP
  refine ⟨c * c', U * U', unitary_mul hU hU', ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul hc hc' (norm_nonneg _) (le_trans (norm_nonneg _) hc)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- An entry of a unitary matrix is at most one in size. -/
theorem norm_entry_le_one_of_unitary {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1)
    (i j : Fin d) : ‖U i j‖ ≤ 1 := by
  have h := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h3 : (∑ k, ((‖U i k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h2 : ∑ k, ‖U i k‖ ^ 2 = 1 := by exact_mod_cast h3
  have h4 : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun k ↦ ‖U i k‖ ^ 2) (fun k _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

/-- The trace of a unitary matrix is at most the dimension in size. -/
theorem norm_trace_le_of_unitary {U : Matrix (Fin d) (Fin d) ℂ} (hU : U * Uᴴ = 1) :
    ‖U.trace‖ ≤ d := by
  calc ‖U.trace‖ = ‖∑ i, U i i‖ := rfl
    _ ≤ ∑ i, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ norm_entry_le_one_of_unitary hU i i
    _ = d := by simp

/-- The trace of a unitary matrix times a scalar of size at most `v` times a unitary matrix. -/
theorem norm_trace_mul_le_of_scaledUnitary {v : ℝ} {A N : Matrix (Fin d) (Fin d) ℂ}
    (hA : A * Aᴴ = 1) (hN : ScaledUnitary v N) : ‖(A * N).trace‖ ≤ v * d := by
  obtain ⟨c, U, hU, hc, rfl⟩ := hN
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul hc (norm_trace_le_of_unitary (unitary_mul hA hU)) (norm_nonneg _)
    (le_trans (norm_nonneg _) hc)

end Algebra

/-! ## Section 2. The mean of the matrix of a link -/

section Chain

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}

/-- The mean of the matrix `ρ` of the link `e`, the other links given. -/
def linkMean (w : Plane4 → G → ℝ) (ρ : G → Matrix (Fin d) (Fin d) ℂ) (e : Link3D M)
    (V : Link3D M → G) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ condLink G w e (fun V ↦ ρ (V e) i j) V

theorem matCont_linkMean {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) {ρ : G → Matrix (Fin d) (Fin d) ℂ}
    (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j) (e : Link3D M) :
    MatCont (linkMean G w ρ e) := fun i j ↦
  continuous_condLink G hw hpos e ((hρ i j).comp (continuous_apply e))

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of the matrix of a link of a mutually free set does not see the links of the
set. -/
theorem matFree_linkMean (w : Plane4 → G → ℝ) {T : Finset (Link3D M)} (hT : MutuallyFree T)
    {e : Link3D M} (he : e ∈ T) (ρ : G → Matrix (Fin d) (Fin d) ℂ) :
    MatFree T (linkMean G w ρ e) := by
  intro e' he' V x
  ext i j
  by_cases h : e' = e
  · subst h
    exact condLink_update_self G w e' _ V x
  · exact condLink_update_of_ne G w hT he he' h
      (fun V y ↦ by simp only [Function.update_of_ne (Ne.symm h)]) V x

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean over a link of the trace of `A ρ(V e) B`** is the trace of `A` times the mean
of the matrix of the link times `B`, when `A` and `B` do not see the link. -/
theorem condLink_trace_sandwich {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (e : Link3D M) {A B : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont A)
    (hB : MatCont B) (hAe : ∀ V x, A (Function.update V e x) = A V)
    (hBe : ∀ V x, B (Function.update V e x) = B V) {ρ : G → Matrix (Fin d) (Fin d) ℂ}
    (hρ : ∀ i j, Continuous fun g : G ↦ ρ g i j) (V : Link3D M → G) :
    condLink G w e (fun V ↦ (A V * ρ (V e) * B V).trace) V =
      (A V * linkMean G w ρ e V * B V).trace := by
  have hterm : ∀ i k j, Continuous fun V : Link3D M → G ↦ A V i j * B V k i * ρ (V e) j k :=
    fun i k j ↦ ((hA i j).mul (hB k i)).mul ((hρ j k).comp (continuous_apply e))
  calc condLink G w e (fun V ↦ (A V * ρ (V e) * B V).trace) V
      = condLink G w e (fun V ↦ ∑ i, ∑ k, ∑ j, A V i j * B V k i * ρ (V e) j k) V := by
        simp only [trace_sandwich]
    _ = ∑ i, condLink G w e (fun V ↦ ∑ k, ∑ j, A V i j * B V k i * ρ (V e) j k) V :=
        condLink_sum G hw e Finset.univ (fun i ↦ continuous_finsetSum _ fun k _ ↦
          continuous_finsetSum _ fun j _ ↦ hterm i k j) V
    _ = ∑ i, ∑ k, condLink G w e (fun V ↦ ∑ j, A V i j * B V k i * ρ (V e) j k) V :=
        Finset.sum_congr rfl fun i _ ↦ condLink_sum G hw e Finset.univ
          (fun k ↦ continuous_finsetSum _ fun j _ ↦ hterm i k j) V
    _ = ∑ i, ∑ k, ∑ j, condLink G w e (fun V ↦ A V i j * B V k i * ρ (V e) j k) V :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          condLink_sum G hw e Finset.univ (fun j ↦ hterm i k j) V
    _ = ∑ i, ∑ k, ∑ j, A V i j * B V k i * linkMean G w ρ e V j k :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun j _ ↦
            condLink_indep_mul G w e (c := fun V ↦ A V i j * B V k i)
              (fun V x ↦ by simp only [hAe, hBe]) (fun V ↦ ρ (V e) j k) V
    _ = (A V * linkMean G w ρ e V * B V).trace := (trace_sandwich _ _ _).symm

/-! ## Section 3. Words of links -/

/-- A slot of a word: a link, the matrix function of the link, and the matrix that follows. -/
abbrev Slot (G : Type*) (M : Fin 3 → ℕ) (d : ℕ) : Type _ :=
  Link3D M × (G → Matrix (Fin d) (Fin d) ℂ) × ((Link3D M → G) → Matrix (Fin d) (Fin d) ℂ)

/-- The product along a list of slots: `ρ₁(V e₁) W₁(V) ρ₂(V e₂) W₂(V) ⋯`. -/
def wordProd : List (Slot G M d) → (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ
  | [], _ => 1
  | s :: l, V => s.2.1 (V s.1) * s.2.2 V * wordProd l V

/-- The same product with the matrix of every link replaced by its mean over the link. -/
def meanProd (w : Plane4 → G → ℝ) :
    List (Slot G M d) → (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ
  | [], _ => 1
  | s :: l, V => linkMean G w s.2.1 s.1 V * s.2.2 V * meanProd w l V

/-- The slots lie over `T`: every link is in `T`, the matrix function of every link is
continuous, and every matrix that follows is continuous and does not see the links of `T`. -/
def SlotsOver (T : Finset (Link3D M)) (l : List (Slot G M d)) : Prop :=
  ∀ s ∈ l, s.1 ∈ T ∧ (∀ i j, Continuous fun g : G ↦ s.2.1 g i j) ∧ MatCont s.2.2 ∧
    MatFree T s.2.2

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (M a)] in
theorem wordProd_update_of_not_mem {T : Finset (Link3D M)} {l : List (Slot G M d)}
    (hl : SlotsOver G T l) {e : Link3D M} (he : e ∈ T) (hnot : e ∉ l.map Prod.fst)
    (V : Link3D M → G) (x : G) :
    wordProd G l (Function.update V e x) = wordProd G l V := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      have hne : s.1 ≠ e := fun h ↦ hnot (by
        rw [List.map_cons]
        exact List.mem_cons.mpr (Or.inl h.symm))
      have hnot' : e ∉ l.map Prod.fst := fun h ↦ hnot (by
        rw [List.map_cons]
        exact List.mem_cons.mpr (Or.inr h))
      change s.2.1 (Function.update V e x s.1) * s.2.2 (Function.update V e x) *
          wordProd G l (Function.update V e x) = s.2.1 (V s.1) * s.2.2 V * wordProd G l V
      rw [Function.update_of_ne hne, hs.2.2.2 e he V x,
        ih (fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) hnot']

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (M a)] in
theorem matCont_wordProd {T : Finset (Link3D M)} {l : List (Slot G M d)}
    (hl : SlotsOver G T l) : MatCont (wordProd G l) := by
  induction l with
  | nil => exact matCont_one
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      intro i j
      exact matCont_mul (matCont_mul (matCont_link hs.2.1 s.1) hs.2.2.1)
        (ih fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) i j

theorem matCont_meanProd {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) {T : Finset (Link3D M)} {l : List (Slot G M d)}
    (hl : SlotsOver G T l) : MatCont (meanProd G w l) := by
  induction l with
  | nil => exact matCont_one
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      intro i j
      exact matCont_mul (matCont_mul (matCont_linkMean G hw hpos hs.2.1 s.1) hs.2.2.1)
        (ih fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))) i j

/-! ## Section 4. The mean of a word, one link at a time -/

/-- **Lemma F (b), the equality.** For different links of a mutually free set `T`, and `A`,
the matrices between the links and `Φ` free of the links of `T`: the integral against the
weight of the slice of `tr (A word) Φ` is the integral of `tr (A word of means) Φ`. -/
theorem integral_wordProd_eq_integral_meanProd (hM : ∀ a, 2 ∣ M a) {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) (hpos : ∀ p g, 0 < w p g) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {Φ : (Link3D M → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot G M d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver G T l)
    {A : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont A) (hAf : MatFree T A) :
    ∫ V, (A V * wordProd G l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) =
      ∫ V, (A V * meanProd G w l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
        ∂(sliceHaar3D G M) := by
  induction l generalizing A with
  | nil => rfl
  | cons s l ih =>
      have hs := hl s (List.mem_cons.mpr (Or.inl rfl))
      have hl' : SlotsOver G T l := fun t ht ↦ hl t (List.mem_cons.mpr (Or.inr ht))
      rw [List.map_cons, List.nodup_cons] at hnd
      have he : s.1 ∈ T := hs.1
      have hBc : MatCont fun V : Link3D M → G ↦ s.2.2 V * wordProd G l V :=
        matCont_mul hs.2.2.1 (matCont_wordProd G hl')
      have hBe : ∀ (V : Link3D M → G) (x : G),
          s.2.2 (Function.update V s.1 x) * wordProd G l (Function.update V s.1 x) =
            s.2.2 V * wordProd G l V := fun V x ↦ by
        rw [hs.2.2.2 s.1 he V x, wordProd_update_of_not_mem G hl' he hnd.1 V x]
      have hXc : Continuous fun V : Link3D M → G ↦
          (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace :=
        matCont_trace (matCont_mul (matCont_mul hA (matCont_link hs.2.1 s.1)) hBc)
      have h1 := integral_condLink G hM hw hpos s.1 hXc hΦc (hΦ s.1 he)
      have h2 : ∀ V : Link3D M → G,
          condLink G w s.1
              (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace) V =
            (A V * linkMean G w s.2.1 s.1 V * s.2.2 V * wordProd G l V).trace := fun V ↦ by
        rw [condLink_trace_sandwich G hw s.1 hA hBc (hAf s.1 he) hBe hs.2.1 V,
          ← Matrix.mul_assoc]
      have hA' : MatCont fun V : Link3D M → G ↦ A V * linkMean G w s.2.1 s.1 V * s.2.2 V :=
        matCont_mul (matCont_mul hA (matCont_linkMean G hw hpos hs.2.1 s.1)) hs.2.2.1
      have hAf' : MatFree T fun V : Link3D M → G ↦
          A V * linkMean G w s.2.1 s.1 V * s.2.2 V := fun e' he' V x ↦ by
        change A (Function.update V e' x) * linkMean G w s.2.1 s.1 (Function.update V e' x) *
            s.2.2 (Function.update V e' x) = A V * linkMean G w s.2.1 s.1 V * s.2.2 V
        rw [hAf e' he' V x, matFree_linkMean G w hT he s.2.1 e' he' V x, hs.2.2.2 e' he' V x]
      have h3 := ih hnd.2 hl' hA' hAf'
      calc ∫ V, (A V * wordProd G (s :: l) V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
            ∂(sliceHaar3D G M)
          = ∫ V, (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace * Φ V *
              ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change (A V * (s.2.1 (V s.1) * s.2.2 V * wordProd G l V)).trace * Φ V *
                ((spatW G w V : ℝ) : ℂ) =
              (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace * Φ V *
                ((spatW G w V : ℝ) : ℂ)
            simp only [Matrix.mul_assoc]
        _ = ∫ V, condLink G w s.1
              (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace) V * Φ V *
              ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) := h1
        _ = ∫ V, (A V * linkMean G w s.2.1 s.1 V * s.2.2 V * wordProd G l V).trace * Φ V *
              ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change condLink G w s.1
                (fun V ↦ (A V * s.2.1 (V s.1) * (s.2.2 V * wordProd G l V)).trace) V * Φ V *
                ((spatW G w V : ℝ) : ℂ) =
              (A V * linkMean G w s.2.1 s.1 V * s.2.2 V * wordProd G l V).trace * Φ V *
                ((spatW G w V : ℝ) : ℂ)
            rw [h2 V]
        _ = ∫ V, (A V * linkMean G w s.2.1 s.1 V * s.2.2 V * meanProd G w l V).trace * Φ V *
              ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) := h3
        _ = ∫ V, (A V * meanProd G w (s :: l) V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
              ∂(sliceHaar3D G M) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
            change (A V * linkMean G w s.2.1 s.1 V * s.2.2 V * meanProd G w l V).trace * Φ V *
                ((spatW G w V : ℝ) : ℂ) =
              (A V * (linkMean G w s.2.1 s.1 V * s.2.2 V * meanProd G w l V)).trace * Φ V *
                ((spatW G w V : ℝ) : ℂ)
            simp only [Matrix.mul_assoc]

/-- **The bound from the word of means.** If the trace of `A` times the word of means is at
most `C` in size at every field, the integral of `tr (A word) Φ` against the weight of the
slice is at most `C` times the integral of `‖Φ‖` against the weight. -/
theorem norm_integral_wordProd_le (hM : ∀ a, 2 ∣ M a) {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) (hpos : ∀ p g, 0 < w p g) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {Φ : (Link3D M → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot G M d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver G T l)
    {A : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont A) (hAf : MatFree T A)
    {C : ℝ} (hC : ∀ V : Link3D M → G, ‖(A V * meanProd G w l V).trace‖ ≤ C) :
    ‖∫ V, (A V * wordProd G l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
        ∂(sliceHaar3D G M)‖ ≤
      C * ∫ V, ‖Φ V‖ * spatW G w V ∂(sliceHaar3D G M) := by
  rw [integral_wordProd_eq_integral_meanProd G hM hw hpos hT hΦc hΦ l hnd hl hA hAf]
  have hs0 : ∀ V : Link3D M → G, 0 ≤ spatW G w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun p _ ↦ (hpos _ _).le
  have hcR : Continuous fun V : Link3D M → G ↦ ‖Φ V‖ * spatW G w V :=
    hΦc.norm.mul (continuous_spatW G hw)
  calc ‖∫ V, (A V * meanProd G w l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
        ∂(sliceHaar3D G M)‖
      ≤ ∫ V, ‖(A V * meanProd G w l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)‖
          ∂(sliceHaar3D G M) := norm_integral_le_integral_norm _
    _ ≤ ∫ V, C * (‖Φ V‖ * spatW G w V) ∂(sliceHaar3D G M) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _)
          ((continuous_const.mul hcR).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun V ↦ ?_)
        change ‖(A V * meanProd G w l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)‖ ≤
          C * (‖Φ V‖ * spatW G w V)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 V), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC V) (mul_nonneg (norm_nonneg _) (hs0 V))
    _ = C * ∫ V, ‖Φ V‖ * spatW G w V ∂(sliceHaar3D G M) := integral_const_mul _ _

omit [T2Space G] [SecondCountableTopology G] in
/-- The word of means is a scalar of size at most `u ^ r` times a unitary matrix, when every
one-link mean is a scalar of size at most `u` times a unitary matrix and the matrices between
the links are unitary. -/
theorem scaledUnitary_meanProd (w : Plane4 → G → ℝ) {u : ℝ} (l : List (Slot G M d))
    (V : Link3D M → G)
    (hmean : ∀ s ∈ l, ScaledUnitary u (linkMean G w s.2.1 s.1 V))
    (hW : ∀ s ∈ l, s.2.2 V * (s.2.2 V)ᴴ = 1) :
    ScaledUnitary (u ^ l.length) (meanProd G w l V) := by
  induction l with
  | nil =>
      have h := scaledUnitary_of_unitary (d := d)
        (U := (1 : Matrix (Fin d) (Fin d) ℂ)) (by simp)
      simpa [meanProd] using h
  | cons s l ih =>
      have h1 := hmean s (List.mem_cons.mpr (Or.inl rfl))
      have h2 := scaledUnitary_of_unitary (hW s (List.mem_cons.mpr (Or.inl rfl)))
      have h3 := ih (fun t ht ↦ hmean t (List.mem_cons.mpr (Or.inr ht)))
        (fun t ht ↦ hW t (List.mem_cons.mpr (Or.inr ht)))
      have h4 := scaledUnitary_mul (scaledUnitary_mul h1 h2) h3
      have he : u * 1 * u ^ l.length = u ^ (s :: l).length := by
        rw [List.length_cons, pow_succ]
        ring
      rw [he] at h4
      exact h4

/-- **Lemma F (b), the bound.** If every one-link mean of the word is a scalar of size at most
`u` times a unitary matrix, and `A` and the matrices between the links are unitary, the
integral of `tr (A word) Φ` against the weight of the slice is at most `u ^ r d` times the
integral of `‖Φ‖` against the weight, `r` the number of links of the word. -/
theorem norm_integral_wordProd_le_pow (hM : ∀ a, 2 ∣ M a) {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) (hpos : ∀ p g, 0 < w p g) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {Φ : (Link3D M → G) → ℂ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V)
    (l : List (Slot G M d)) (hnd : (l.map Prod.fst).Nodup) (hl : SlotsOver G T l)
    {A : (Link3D M → G) → Matrix (Fin d) (Fin d) ℂ} (hA : MatCont A) (hAf : MatFree T A)
    (hAu : ∀ V : Link3D M → G, A V * (A V)ᴴ = 1) {u : ℝ}
    (hmean : ∀ s ∈ l, ∀ V : Link3D M → G, ScaledUnitary u (linkMean G w s.2.1 s.1 V))
    (hW : ∀ s ∈ l, ∀ V : Link3D M → G, s.2.2 V * (s.2.2 V)ᴴ = 1) :
    ‖∫ V, (A V * wordProd G l V).trace * Φ V * ((spatW G w V : ℝ) : ℂ)
        ∂(sliceHaar3D G M)‖ ≤
      u ^ l.length * d * ∫ V, ‖Φ V‖ * spatW G w V ∂(sliceHaar3D G M) :=
  norm_integral_wordProd_le G hM hw hpos hT hΦc hΦ l hnd hl hA hAf fun V ↦
    norm_trace_mul_le_of_scaledUnitary (hAu V)
      (scaledUnitary_meanProd G w l V (fun s hs ↦ hmean s hs V) (fun s hs ↦ hW s hs V))

end Chain

end

end Aperanton.WordOfMutuallyFreeLinks4D
