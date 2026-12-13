/-
  Aperanton/WordVarianceCluster4D.lean -- THE CLUSTER BOUND IN ITS VARIANCE FORM, FOR SUMS OF SLABS
  WITH PLAQUETTES OF BOTH KINDS, AT THE WILSON MEASURE.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 52 (staked before this module, commit d0e3a9f03c); the lattice half of (T), third module.
  Seat iii-6f, 2026-11-18.

  A slab is the exponents `o` of its first slice and a list `l` of pairs (the exponents of a
  layer on its plaquettes with a time side, the exponents of the next slice).
    WV1 `slabWord_prod`: the product of the step matrices of the slab's word is
        `insGram (stepSlice o) * tailMat l`.
    WV2 `slabWord_prod_reflSlab`: the word of the slab read downwards has the TRANSPOSE as its
        product.
    WV3 `slab_GBound`: a relative bound against the Gram matrix with the constant
        `slabC l o * lam ^ l.length`; `slabC` does not depend on the truncation.
    WV4 `GBound_sum`: a finite combination of relatively bounded matrices.
    WV5 `wilson_slab_variance_cluster`: at the Wilson measure, for a finite combination of slabs
        of one width, the connected reflected correlation at the gap `g + h` is at most
        `η ^ (h / N)` times the one at the gap `g`, plus `12 (Σ |a_i| slabC_i)² η ^ ⌊(g'+1)/N⌋`.

  WHAT THIS IS NOT.  The expansion of the forms of the self-normalised cube field into such
  sums of slabs; `cube4` against `cons4`; the passage to `MeshContraction`.  (V) and (UNB) are
  open.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PlaquetteWordTrace4D
import Aperanton.WilsonSlabCluster4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.WordVarianceCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D

noncomputable section

/-! ## Part 1. Relative bounds of sums -/

section Bounds

variable {I : Type*} [Fintype I]

/-- Two squares bounded by the same quantity, with constants that add. -/
lemma sq_add_le_of_sq_le {x₁ x₂ c₁ c₂ P : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : x₁ ^ 2 ≤ c₁ ^ 2 * P) (h₂ : x₂ ^ 2 ≤ c₂ ^ 2 * P) :
    (x₁ + x₂) ^ 2 ≤ (c₁ + c₂) ^ 2 * P := by
  by_cases hP : 0 ≤ P
  · have hs := Real.sqrt_nonneg P
    have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
    have a₁ := abs_le_of_sq_le_sq' (a := x₁) (b := c₁ * Real.sqrt P)
      (by rw [mul_pow, hsq]; exact h₁) (mul_nonneg hc₁ hs)
    have a₂ := abs_le_of_sq_le_sq' (a := x₂) (b := c₂ * Real.sqrt P)
      (by rw [mul_pow, hsq]; exact h₂) (mul_nonneg hc₂ hs)
    have e : (c₁ + c₂) * Real.sqrt P = c₁ * Real.sqrt P + c₂ * Real.sqrt P := by ring
    have h3 : (x₁ + x₂) ^ 2 ≤ ((c₁ + c₂) * Real.sqrt P) ^ 2 :=
      sq_le_sq' (by rw [e]; linarith [a₁.1, a₂.1]) (by rw [e]; linarith [a₁.2, a₂.2])
    rw [mul_pow, hsq] at h3
    exact h3
  · rw [not_le] at hP
    have hz : ∀ {x c : ℝ}, 0 ≤ c → x ^ 2 ≤ c ^ 2 * P → x = 0 ∧ c = 0 := by
      intro x c hc h
      have hc0 : c = 0 := by
        by_contra hne
        have hpos : 0 < c ^ 2 := pow_pos (lt_of_le_of_ne hc (Ne.symm hne)) 2
        have hneg := mul_neg_of_pos_of_neg hpos hP
        linarith [sq_nonneg x]
      rw [hc0] at h
      have hx2 : x ^ 2 = 0 := le_antisymm (by simpa using h) (sq_nonneg x)
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx2, hc0⟩
    obtain ⟨z₁, k₁⟩ := hz hc₁ h₁
    obtain ⟨z₂, k₂⟩ := hz hc₂ h₂
    rw [z₁, z₂, k₁, k₂]
    simp

lemma GBound_zero (G : Matrix I I ℝ) : GBound G (0 : Matrix I I ℝ) 0 :=
  ⟨le_rfl, fun u v ↦ by simp⟩

lemma GBound_add {G Q₁ Q₂ : Matrix I I ℝ} {c₁ c₂ : ℝ} (h₁ : GBound G Q₁ c₁)
    (h₂ : GBound G Q₂ c₂) : GBound G (Q₁ + Q₂) (c₁ + c₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun u v ↦ ?_⟩
  have e : u ⬝ᵥ (Q₁ + Q₂) *ᵥ v = u ⬝ᵥ Q₁ *ᵥ v + u ⬝ᵥ Q₂ *ᵥ v := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have k₁ : (u ⬝ᵥ Q₁ *ᵥ v) ^ 2 ≤ c₁ ^ 2 * ((u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v)) := by
    have := h₁.2 u v
    rwa [mul_assoc] at this
  have k₂ : (u ⬝ᵥ Q₂ *ᵥ v) ^ 2 ≤ c₂ ^ 2 * ((u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v)) := by
    have := h₂.2 u v
    rwa [mul_assoc] at this
  rw [e, mul_assoc]
  exact sq_add_le_of_sq_le h₁.1 h₂.1 k₁ k₂

lemma GBound_smul {G Q : Matrix I I ℝ} {c : ℝ} (a : ℝ) (h : GBound G Q c) :
    GBound G (a • Q) (|a| * c) := by
  refine ⟨mul_nonneg (abs_nonneg a) h.1, fun u v ↦ ?_⟩
  have e : u ⬝ᵥ (a • Q) *ᵥ v = a * (u ⬝ᵥ Q *ᵥ v) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e, mul_pow, mul_pow, sq_abs]
  calc a ^ 2 * (u ⬝ᵥ Q *ᵥ v) ^ 2
      ≤ a ^ 2 * (c ^ 2 * (u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v)) :=
        mul_le_mul_of_nonneg_left (h.2 u v) (sq_nonneg a)
    _ = a ^ 2 * c ^ 2 * (u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v) := by ring

/-- **WV4.** A finite combination of matrices with relative bounds has the relative bound with
the combination of the constants. -/
theorem GBound_sum {ι : Type*} (s : Finset ι) {G : Matrix I I ℝ} (a : ι → ℝ)
    (Q : ι → Matrix I I ℝ) (c : ι → ℝ) (h : ∀ i ∈ s, GBound G (Q i) (c i)) :
    GBound G (∑ i ∈ s, a i • Q i) (∑ i ∈ s, |a i| * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact GBound_zero G
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact GBound_add (GBound_smul (a i) (h i (Finset.mem_insert_self i s)))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The trace of a product of two combinations around two fixed matrices. -/
lemma trace_comb_mul_comb {ι : Type*} [Fintype ι] (a : ι → ℝ) (A B : ι → Matrix I I ℝ)
    (X Y : Matrix I I ℝ) :
    ((∑ i, a i • A i) * X * (∑ j, a j • B j) * Y).trace =
      ∑ i, ∑ j, a i * a j * (A i * X * B j * Y).trace := by
  have e : (∑ i, a i • A i) * X * (∑ j, a j • B j) * Y =
      ∑ i, ∑ j, (a i * a j) • (A i * X * B j * Y) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (a j) (a i)]
  rw [e, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]

/-- The trace of a combination times a fixed matrix. -/
lemma trace_comb_mul {ι : Type*} [Fintype ι] (a : ι → ℝ) (A : ι → Matrix I I ℝ)
    (Y : Matrix I I ℝ) :
    ((∑ i, a i • A i) * Y).trace = ∑ i, a i * (A i * Y).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Bounds

/-! ## Part 2. Slabs, their words and their mirrors -/

/-- The data of a slab after its first slice: for every layer its exponents on the plaquettes
with a time side and the exponents of the next slice. -/
abbrev SlabTail (Ms : Fin 3 → ℕ) : Type := List ((Link3D Ms → ℕ) × (Plaquette3D Ms → ℕ))

/-- The word of a slab; its last step has no exponent on a time side. -/
def slabWord {Ms : Fin 3 → ℕ} : SlabTail Ms → (Plaquette3D Ms → ℕ) → List (Step Ms)
  | [], o => [(o, 0)]
  | p :: l, o => (o, p.1) :: slabWord l p.2

lemma slabWord_length {Ms : Fin 3 → ℕ} (l : SlabTail Ms) (o : Plaquette3D Ms → ℕ) :
    (slabWord l o).length = l.length + 1 := by
  induction l generalizing o with
  | nil => rfl
  | cons p l ih =>
    show (slabWord l p.2).length + 1 = (p :: l).length + 1
    rw [ih, List.length_cons]

/-- The slab read downwards, with an accumulator. -/
def revAux {Ms : Fin 3 → ℕ} :
    SlabTail Ms → (Plaquette3D Ms → ℕ) → SlabTail Ms → (Plaquette3D Ms → ℕ) × SlabTail Ms
  | [], o, acc => (o, acc)
  | p :: l, o, acc => revAux l p.2 ((p.1, o) :: acc)

/-- **THE MIRROR OF A SLAB**: its last slice first. -/
def reflSlab {Ms : Fin 3 → ℕ} (l : SlabTail Ms) (o : Plaquette3D Ms → ℕ) :
    (Plaquette3D Ms → ℕ) × SlabTail Ms :=
  revAux l o []

lemma revAux_length {Ms : Fin 3 → ℕ} (l : SlabTail Ms) (o : Plaquette3D Ms → ℕ)
    (acc : SlabTail Ms) : (revAux l o acc).2.length = l.length + acc.length := by
  induction l generalizing o acc with
  | nil =>
    show acc.length = 0 + acc.length
    rw [Nat.zero_add]
  | cons p l ih =>
    show (revAux l p.2 ((p.1, o) :: acc)).2.length = (p :: l).length + acc.length
    rw [ih, List.length_cons, List.length_cons]
    omega

lemma reflSlab_length {Ms : Fin 3 → ℕ} (l : SlabTail Ms) (o : Plaquette3D Ms → ℕ) :
    (reflSlab l o).2.length = l.length := by
  unfold reflSlab
  rw [revAux_length]
  rfl

/-- The constant of a slice. -/
def sliceB {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (β : ℝ) (d : ℕ) (sp : Plaquette3D Ms → ℕ) : ℝ :=
  ∏ q : Plaquette3D Ms, (β * (2 * (d : ℝ) + 1)) ^ sp q

/-- The constant of a layer. -/
def layerB {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (β : ℝ) (d : ℕ) (tl : Link3D Ms → ℕ) : ℝ :=
  ∏ e : Link3D Ms, (β * (2 * (d : ℝ) + 1)) ^ tl e

/-- **THE CONSTANT OF A SLAB**: `β (2d + 1)` to all its exponents. -/
def slabC {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (β : ℝ) (d : ℕ) :
    SlabTail Ms → (Plaquette3D Ms → ℕ) → ℝ
  | [], o => sliceB β d o
  | p :: l, o => sliceB β d o * layerB β d p.1 * slabC β d l p.2

lemma sliceB_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (sp : Plaquette3D Ms → ℕ) : 0 ≤ sliceB β d sp :=
  Finset.prod_nonneg fun _ _ ↦ pow_nonneg (mul_nonneg hβ (by positivity)) _

lemma layerB_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (tl : Link3D Ms → ℕ) : 0 ≤ layerB β d tl :=
  Finset.prod_nonneg fun _ _ ↦ pow_nonneg (mul_nonneg hβ (by positivity)) _

/-! ## Part 3. The matrices of a slab -/

section Matrices

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The Gram matrix with a slice function is symmetric. -/
lemma insGram_transpose (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (o : (Link3D Ms → G) → ℝ) :
    (insGram G Ms R β (K := K) o)ᵀ = insGram G Ms R β (K := K) o := by
  ext Γ Δ
  show insGram G Ms R β o Δ Γ = insGram G Ms R β o Γ Δ
  unfold insGram
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  show avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V * o V =
    avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V * o V
  ring

/-- The weight of a layer with no exponent is `1`. -/
lemma layerW_descFactorial_zero (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} :
    (layerW (fun (e : Link3D Ms) (n : ℕ) ↦ (n.descFactorial ((0 : Link3D Ms → ℕ) e) : ℝ)) :
      SliceMode Ms d K → ℝ) = fun _ ↦ 1 := by
  funext Γ
  unfold layerW
  exact Finset.prod_eq_one fun e _ ↦ by
    show ((Nat.descFactorial _ 0 : ℕ) : ℝ) = 1
    rw [Nat.descFactorial_zero, Nat.cast_one]

/-- The matrix of the tail of a slab: for every layer its diagonal weight, then the Gram matrix
with the function of the next slice. -/
def tailMat (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) [DecidableEq (SliceMode Ms d K)] :
    SlabTail Ms → Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ
  | [] => 1
  | p :: l => Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
      insGram G Ms R β (K := K) (stepSlice G R β p.2) * tailMat Ms R β K l

omit [T2Space G] [SecondCountableTopology G] in
/-- **WV1.** The product of the step matrices of the word of a slab. -/
theorem slabWord_prod (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) :
    ((slabWord l o).map (stepMat G Ms R β K)).prod =
      insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K l := by
  induction l generalizing o with
  | nil =>
    show (([(o, (0 : Link3D Ms → ℕ))] : List (Step Ms)).map (stepMat G Ms R β K)).prod =
      insGram G Ms R β (K := K) (stepSlice G R β o) * 1
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      Matrix.mul_one]
    unfold stepMat
    show insGram G Ms R β (K := K) (stepSlice G R β o) *
        Matrix.diagonal (layerW (fun (e : Link3D Ms) (n : ℕ) ↦
          (n.descFactorial ((0 : Link3D Ms → ℕ) e) : ℝ))) = _
    rw [layerW_descFactorial_zero, Matrix.diagonal_one, Matrix.mul_one]
  | cons p l ih =>
    show (((o, p.1) :: slabWord l p.2).map (stepMat G Ms R β K)).prod =
      insGram G Ms R β (K := K) (stepSlice G R β o) *
        (Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
          insGram G Ms R β (K := K) (stepSlice G R β p.2) * tailMat G Ms R β K l)
    rw [List.map_cons, List.prod_cons, ih]
    unfold stepMat
    simp only [Matrix.mul_assoc]

omit [T2Space G] [SecondCountableTopology G] in
/-- The matrix of the slab read downwards with an accumulator. -/
theorem slabMat_revAux (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) (acc : SlabTail Ms) :
    insGram G Ms R β (K := K) (stepSlice G R β (revAux l o acc).1) *
        tailMat G Ms R β K (revAux l o acc).2 =
      (insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K l)ᵀ *
        tailMat G Ms R β K acc := by
  induction l generalizing o acc with
  | nil =>
    show insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K acc =
      (insGram G Ms R β (K := K) (stepSlice G R β o) * 1)ᵀ * tailMat G Ms R β K acc
    rw [Matrix.mul_one, insGram_transpose]
  | cons p l ih =>
    show insGram G Ms R β (K := K) (stepSlice G R β (revAux l p.2 ((p.1, o) :: acc)).1) *
        tailMat G Ms R β K (revAux l p.2 ((p.1, o) :: acc)).2 =
      (insGram G Ms R β (K := K) (stepSlice G R β o) *
        (Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
          insGram G Ms R β (K := K) (stepSlice G R β p.2) * tailMat G Ms R β K l))ᵀ *
        tailMat G Ms R β K acc
    rw [ih]
    show (insGram G Ms R β (K := K) (stepSlice G R β p.2) * tailMat G Ms R β K l)ᵀ *
        (Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
          insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K acc) = _
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, insGram_transpose,
      Matrix.mul_assoc]

omit [T2Space G] [SecondCountableTopology G] in
/-- **WV2.** The word of the slab read downwards has the transpose as its product. -/
theorem slabWord_prod_reflSlab (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) :
    ((slabWord (reflSlab l o).2 (reflSlab l o).1).map (stepMat G Ms R β K)).prod =
      (((slabWord l o).map (stepMat G Ms R β K)).prod)ᵀ := by
  rw [slabWord_prod, slabWord_prod]
  have h := slabMat_revAux G Ms R β K l o []
  show insGram G Ms R β (K := K) (stepSlice G R β (revAux l o []).1) *
      tailMat G Ms R β K (revAux l o []).2 = _
  rw [h]
  show (insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K l)ᵀ * 1 = _
  rw [Matrix.mul_one]

/-- The slice functions and the layer weights of the tail of a slab, as the data of a block. -/
def slabData (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) (l : SlabTail Ms) : List ((SliceMode Ms d K → ℝ) × ((Link3D Ms → G) → ℝ)) :=
  l.map fun p ↦ (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ)), stepSlice G R β p.2)

omit [T2Space G] [SecondCountableTopology G] in
/-- The block of `WeightedGramBlocks` on the data of a slab is the matrix of WV1. -/
theorem block_slabData (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) :
    block (sliceHaar3D G Ms) (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ)
        (slabData G Ms R β K l) (stepSlice G R β o) =
      insGram G Ms R β (K := K) (stepSlice G R β o) * tailMat G Ms R β K l := by
  induction l generalizing o with
  | nil =>
    show insGram G Ms R β (K := K) (stepSlice G R β o) =
      insGram G Ms R β (K := K) (stepSlice G R β o) * 1
    rw [Matrix.mul_one]
  | cons p l ih =>
    show insGram G Ms R β (K := K) (stepSlice G R β o) *
        Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
        block (sliceHaar3D G Ms) (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ)
          (slabData G Ms R β K l) (stepSlice G R β p.2) =
      insGram G Ms R β (K := K) (stepSlice G R β o) *
        (Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))) *
          insGram G Ms R β (K := K) (stepSlice G R β p.2) * tailMat G Ms R β K l)
    rw [ih]
    simp only [Matrix.mul_assoc]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The function of a slice is bounded by its constant. -/
lemma abs_stepSlice_le {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (sp : Plaquette3D Ms → ℕ) (V : Link3D Ms → G) :
    |stepSlice G R β sp V| ≤ sliceB β d sp := by
  unfold stepSlice sliceB
  rw [Finset.abs_prod]
  refine prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun q _ ↦ ?_
  obtain ⟨hlow, hhigh⟩ := shiftedChar_bounds G R (plaquetteHolonomy3D V q)
  have h0 : 0 ≤ β * shiftedChar G R (plaquetteHolonomy3D V q) := mul_nonneg hβ (by linarith)
  rw [abs_pow, abs_of_nonneg h0]
  exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left hhigh hβ) _

omit [T2Space G] in
/-- The data of a slab meet `SlabBound` with the constant of the slab. -/
theorem slabBound_slabData (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) :
    SlabBound (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (slabData G Ms R β K l)
      (stepSlice G R β o) (slabC β d l o) := by
  induction l generalizing o with
  | nil =>
    exact SlabBound.nil (continuous_stepSlice G R β o) (sliceB_nonneg hβ d o)
      (abs_stepSlice_le G R hβ o)
  | cons p l ih =>
    exact SlabBound.cons (continuous_stepSlice G R β o) (sliceB_nonneg hβ d o)
      (abs_stepSlice_le G R hβ o) (layerB_nonneg hβ d p.1)
      (fun S S' ↦ kerD_avg_dom G R hβ (fun e n ↦ (n.descFactorial (p.1 e) : ℝ))
        (fun e ↦ (β * (2 * (d : ℝ) + 1)) ^ p.1 e)
        (fun e g ↦ abs_wPolyW_descFactorial_le G R hβ K (p.1 e) g) S S')
      (ih p.2)

omit [T2Space G] in
/-- **WV3.** The matrix of a slab has a bound relative to the Gram matrix, with a constant that
does not depend on the truncation. -/
theorem slab_GBound (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ p : SliceMode Ms d K → ℝ,
      p ⬝ᵥ gramSlice G Ms R β (K := K) *ᵥ p ≤ lam * (p ⬝ᵥ p)) :
    GBound (gramSlice G Ms R β (K := K)) (((slabWord l o).map (stepMat G Ms R β K)).prod)
      (slabC β d l o * lam ^ l.length) := by
  rw [slabWord_prod, ← block_slabData]
  have h := block_GBound (sliceHaar3D G Ms) (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ)
    (fun Γ ↦ continuous_avgSliceFeat G R β Γ) hlam0 hlam (slabBound_slabData G Ms R hβ K l o)
  have hlen : (slabData G Ms R β K l).length = l.length := by
    unfold slabData
    exact List.length_map _
  rw [hlen] at h
  exact h

end Matrices

/-! ## Part 4. The words of a reflected pair, the truncated inequality and its limit -/

section Cluster

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The word of a reflected pair: the mirror of the slab `i`, `x` empty steps, the slab `j`,
`y` empty steps. -/
def pairWord {Ms : Fin 3 → ℕ} {ι : Type*} (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (i j : ι) (x y : ℕ) : List (Step Ms) :=
  slabWord (reflSlab (sl i).1 (sl i).2).2 (reflSlab (sl i).1 (sl i).2).1 ++
    List.replicate x 0 ++ slabWord (sl j).1 (sl j).2 ++ List.replicate y 0

/-- The word of one slab followed by empty steps. -/
def meanWord {Ms : Fin 3 → ℕ} {ι : Type*} (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (i : ι) (s : ℕ) : List (Step Ms) :=
  slabWord (sl i).1 (sl i).2 ++ List.replicate s 0

lemma pairWord_length {Ms : Fin 3 → ℕ} {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) {w : ℕ} (hw : ∀ i, (sl i).1.length = w)
    (i j : ι) (x y : ℕ) : (pairWord sl i j x y).length = (w + 1) + x + (w + 1) + y := by
  unfold pairWord
  rw [List.length_append, List.length_append, List.length_append, List.length_replicate,
    List.length_replicate, slabWord_length, slabWord_length, reflSlab_length, hw i, hw j]

lemma meanWord_length {Ms : Fin 3 → ℕ} {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) {w : ℕ} (hw : ∀ i, (sl i).1.length = w)
    (i : ι) (s : ℕ) : (meanWord sl i s).length = (w + 1) + s := by
  unfold meanWord
  rw [List.length_append, List.length_replicate, slabWord_length, hw i]

/-- The reflected pair of a combination of slabs, at the Wilson measure. -/
def pairE {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (a : ι → ℝ) (x y : ℕ) : ℝ :=
  ∑ i, ∑ j, a i * a j * ymExpect4D G (charPlaq G R) β (cons4 L Ms)
    (plaqMono G R β (wordIdx (L := L) (pairWord sl i j x y)))

/-- The mean of a combination of slabs, at the Wilson measure. -/
def meanE {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (a : ι → ℝ) (s : ℕ) : ℝ :=
  ∑ i, a i * ymExpect4D G (charPlaq G R) β (cons4 L Ms)
    (plaqMono G R β (wordIdx (L := L) (meanWord sl i s)))

/-- The reflected pair at a truncation: the normalised traces. -/
def pairK {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (a : ι → ℝ) (x y : ℕ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] : ℝ :=
  ∑ i, ∑ j, a i * a j * ((((pairWord sl i j x y).map (stepMat G Ms R β K)).prod).trace /
    ((gramSlice G Ms R β (K := K)) ^ L).trace)

/-- The mean at a truncation. -/
def meanK {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ))
    (a : ι → ℝ) (s : ℕ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] : ℝ :=
  ∑ i, a i * ((((meanWord sl i s).map (stepMat G Ms R β K)).prod).trace /
    ((gramSlice G Ms R β (K := K)) ^ L).trace)

/-- **THE INEQUALITY AT A TRUNCATION** at which the swap defect is at most `log 2`. -/
lemma poly_slab_variance_cluster {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hη1 : Real.exp (polyAxis0Defect G R β K N Ms) - 1 ≤ 1)
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w : ℕ)
    (hw : ∀ i, (sl i).1.length = w) (g h g' : ℕ)
    (hL : 2 * (w + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |pairK G R β L Ms sl a (g + h) g' K - meanK G R β L Ms sl a (w + 1 + g + h + g') K ^ 2| ≤
      (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (pairK G R β L Ms sl a g (g' + h) K -
            meanK G R β L Ms sl a (w + 1 + g + h + g') K ^ 2) +
        12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 *
          (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((g' + 1) / N) := by
  have hN2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  set Gm : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := gramSlice G Ms R β (K := K)
    with hGm
  -- the partition functions as traces
  have hZN : polyPartition4D G R β K (cons4 N Ms) = (Gm ^ N).trace :=
    Aperanton.WilsonSlabCluster4D.polyPartition4D_eq_trace_pow' G R hβ N Ms
  have hZ2N : polyPartition4D G R β K (cons4 (2 * N) Ms) = (Gm ^ (2 * N)).trace :=
    Aperanton.WilsonSlabCluster4D.polyPartition4D_eq_trace_pow' G R hβ (2 * N) Ms
  have ha : 0 < (Gm ^ N).trace := by
    rw [← hZN]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 N Ms))
  have hb2 : 0 < (Gm ^ (2 * N)).trace := by
    rw [← hZ2N]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 (2 * N) Ms))
  have htr : 0 < Gm.trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 Ms)
    rw [Aperanton.WilsonSlabCluster4D.polyPartition4D_eq_trace_pow' G R hβ 1 Ms, pow_one] at h1
    linarith
  have hdefect : polyAxis0Defect G R β K N Ms =
      2 * Real.log (Gm ^ N).trace - Real.log (Gm ^ (2 * N)).trace := by
    unfold polyAxis0Defect
    rw [hZN, hZ2N]
  have hexp : Real.exp (polyAxis0Defect G R β K N Ms) =
      (Gm ^ N).trace ^ 2 / (Gm ^ (2 * N)).trace := by
    rw [hdefect, Real.exp_sub, Real.exp_log hb2, two_mul, Real.exp_add, Real.exp_log ha, sq]
  have hdef : (Gm ^ N).trace ^ 2 ≤
      (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) * (Gm ^ (2 * N)).trace := by
    have e1 : (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) =
        Real.exp (polyAxis0Defect G R β K N Ms) := by ring
    rw [e1, hexp, div_mul_cancel₀ _ hb2.ne']
  have hη0 : 0 ≤ Real.exp (polyAxis0Defect G R β K N Ms) - 1 := by
    have h0 := (polyAxis0Defect_bounds G R hβ K N (NeZero.pos N) Ms).1
    have h2 := Real.add_one_le_exp (polyAxis0Defect G R β K N Ms)
    linarith
  -- the combination of the slabs as one matrix
  set Bm : ι → Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
    fun i ↦ ((slabWord (sl i).1 (sl i).2).map (stepMat G Ms R β K)).prod with hBm
  set Rm : ι → Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
    fun i ↦ ((slabWord (reflSlab (sl i).1 (sl i).2).2 (reflSlab (sl i).1 (sl i).2).1).map
      (stepMat G Ms R β K)).prod with hRm
  have hRB : ∀ i, Rm i = (Bm i)ᵀ := fun i ↦
    slabWord_prod_reflSlab G Ms R β K (sl i).1 (sl i).2
  set B : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ := ∑ i, a i • Bm i with hBdef
  have hBT : Bᵀ = ∑ i, a i • Rm i := by
    rw [hBdef, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, hRB i]
  have hB : ∀ lam : ℝ, 0 ≤ lam →
      (∀ p : SliceMode Ms d K → ℝ, p ⬝ᵥ Gm *ᵥ p ≤ lam * (p ⬝ᵥ p)) →
      GBound Gm B ((∑ i, |a i| * slabC β d (sl i).1 (sl i).2) * lam ^ w) := by
    intro lam hlam0 hlam
    have hs := GBound_sum (Finset.univ : Finset ι) (G := Gm) a Bm
      (fun i ↦ slabC β d (sl i).1 (sl i).2 * lam ^ w) (fun i _ ↦ by
        have hi := slab_GBound G Ms R hβ K (sl i).1 (sl i).2 hlam0 hlam
        rwa [hw i] at hi)
    have e : (∑ i, |a i| * (slabC β d (sl i).1 (sl i).2 * lam ^ w)) =
        (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) * lam ^ w := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e] at hs
    exact hs
  have hmain := variance_cluster_block Gm (gramSlice_isHermitian G Ms R β)
    (fun i ↦ gramSlice_eigenvalues_nonneg G Ms R β i) htr (NeZero.pos N) hη0 hη1 hdef B w hB
    g h g' hg'
  rw [hL] at hmain
  -- the traces as sums over the words
  have hT : ∀ x y : ℕ, (Bᵀ * Gm ^ x * B * Gm ^ y).trace =
      ∑ i, ∑ j, a i * a j * (((pairWord sl i j x y).map (stepMat G Ms R β K)).prod).trace := by
    intro x y
    rw [hBT, hBdef, trace_comb_mul_comb a Rm Bm (Gm ^ x) (Gm ^ y)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    unfold pairWord
    rw [word_prod_split G Ms R β K]
  have hM : ∀ s : ℕ, (B * Gm ^ s).trace =
      ∑ i, a i * (((meanWord sl i s).map (stepMat G Ms R β K)).prod).trace := by
    intro s
    rw [hBdef, trace_comb_mul a Bm (Gm ^ s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold meanWord
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, stepMat_zero]
  have hPdiv : ∀ x y : ℕ, pairK G R β L Ms sl a x y K =
      (Bᵀ * Gm ^ x * B * Gm ^ y).trace / (Gm ^ L).trace := by
    intro x y
    rw [hT x y, Finset.sum_div]
    unfold pairK
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
  have hMdiv : ∀ s : ℕ, meanK G R β L Ms sl a s K = (B * Gm ^ s).trace / (Gm ^ L).trace := by
    intro s
    rw [hM s, Finset.sum_div]
    unfold meanK
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  rw [hPdiv, hPdiv, hMdiv]
  exact hmain

/-- **WV5. THE CLUSTER BOUND IN ITS VARIANCE FORM AT THE WILSON MEASURE**, for a finite
combination of slabs of one width with plaquettes of both kinds. -/
theorem wilson_slab_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w : ℕ)
    (hw : ∀ i, (sl i).1.length = w) (g h g' : ℕ)
    (hL : 2 * (w + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |pairE G R β L Ms sl a (g + h) g' - meanE G R β L Ms sl a (w + 1 + g + h + g') ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (pairE G R β L Ms sl a g (g' + h) - meanE G R β L Ms sl a (w + 1 + g + h + g') ^ 2) +
        12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 *
          (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) := by
  classical
  have tPair : ∀ x y : ℕ, (w + 1) + x + (w + 1) + y = L →
      Tendsto (fun K : ℕ ↦ pairK G R β L Ms sl a x y K) atTop
        (𝓝 (pairE G R β L Ms sl a x y)) := by
    intro x y hxy
    unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms
      (word := pairWord sl i j x y) ((pairWord_length sl hw i j x y).trans hxy)).const_mul
        (a i * a j)
  have tMean : Tendsto (fun K : ℕ ↦ meanK G R β L Ms sl a (w + 1 + g + h + g') K) atTop
      (𝓝 (meanE G R β L Ms sl a (w + 1 + g + h + g'))) := by
    unfold meanK meanE
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms (word := meanWord sl i (w + 1 + g + h + g'))
      ((meanWord_length sl hw i _).trans (by omega))).const_mul (a i)
  have t1 := tPair (g + h) g' (by omega)
  have t2 := tPair g (g' + h) (by omega)
  have tL := (t1.sub (tMean.pow 2)).abs
  have tη : Tendsto (fun K : ℕ ↦ Real.exp (polyAxis0Defect G R β K N Ms) - 1) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β N Ms) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp (tendsto_polyAxis0Defect G R hβ N Ms)).sub_const 1
  have hη_lt : Real.exp (exactAxis0Defect G R β N Ms) - 1 < 1 := by
    have hlt := Real.exp_lt_exp.mpr hA
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hlt
    linarith
  have hev : ∀ᶠ K : ℕ in atTop, Real.exp (polyAxis0Defect G R β K N Ms) - 1 ≤ 1 :=
    ((tendsto_order.1 tη).2 1 hη_lt).mono fun K hK ↦ hK.le
  have tr1 : Tendsto (fun K : ℕ ↦
      (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((h : ℝ) / (N : ℝ))) atTop
      (𝓝 ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)))) :=
    ((Real.continuous_rpow_const
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).tendsto _).comp tη
  have tr2 : Tendsto (fun K : ℕ ↦
      (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((g' + 1) / N)) atTop
      (𝓝 ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N))) :=
    ((continuous_pow _).tendsto _).comp tη
  have tR := (tr1.mul (t2.sub (tMean.pow 2))).add
    (tr2.const_mul (12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2))
  refine le_of_tendsto_of_tendsto tL tR (hev.mono fun K hK ↦ ?_)
  exact poly_slab_variance_cluster G R hβ Ms N L hK sl a w hw g h g' hL hg'

end Cluster

end

end Aperanton.WordVarianceCluster4D
