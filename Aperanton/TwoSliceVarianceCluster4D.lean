import Aperanton.WordVarianceCluster4D
import Aperanton.TwoSliceKernelGramBound

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The cluster inequality of the Wilson measure for a sum of products of slice functions on two
  slices, with the bound of the SUM as its constant (`Aperanton.TwoSliceVarianceCluster4D`,
  `TV1`, `TV2`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 4 of six. 2026-11-29.

A function of two slices of the form `Φ(Va, Vb) = Σ_i fa_i(Va) · fb_i(Vb)`, with `fa_i`, `fb_i`
continuous gauge-invariant slice functions (`SliceObs`), read on two slices that are `n + 1`
steps of time apart.

## What this file proves

- `TV1` (`poly_twoSlice_variance_cluster`): at a truncation of the Wilson weight at which the
  swap defect of the period `N` is at most `log 2`, with `η = exp(defect) − 1`,
  `2 (n + 2) + g + h + g' = L`, `N ≤ g' + 1`, and `C` ANY bound of `|Φ|`:
  `|E[Φ(S_{n+1}, S_0) · Φ(S_{n+2+g+h}, S_{2n+3+g+h})] − E[Φ(S_0, S_{n+1})]²|
     ≤ η^(h/N) · (E[Φ(S_{n+1}, S_0) · Φ(S_{n+2+g}, S_{2n+3+g})] − E[Φ(S_0, S_{n+1})]²)
       + 12 C² η^⌊(g'+1)/N⌋`.
- `TV2` (`wilson_twoSlice_variance_cluster`): the same at the Wilson measure, under
  `exactAxis0Defect < log 2`.

The constant is the bound of the sum `Φ`, not the sum of the bounds of its terms. This is the
estimate `twoSlice_GBound` of `Aperanton.TwoSliceKernelGramBound`; its hypothesis, that the
kernel of a layer is nowhere negative, is `kerD_avg_one_nonneg` below, read off the library's
`kerD_avg_dom` at the weight one.

## What this file does not prove

It proves no bound on a swap defect: `exactAxis0Defect < log 2` is a hypothesis. It says
nothing of a function of two slices that is not a finite sum of products; that is the next
module's.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.TwoSliceVarianceCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceKernelGramBound

noncomputable section

/-! ## Section 1. Functions of two slices, and the lists of slice functions behind a sum of
products -/

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ}

/-- The sum of the products of two families of slice functions, as a function of two slices. -/
def tensorSum {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (Va Vb : Link3D Ms → G) : ℝ :=
  ∑ i, (fa i).toFun Va * (fb i).toFun Vb

lemma continuous_tensorSum {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) :
    Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ tensorSum fa fb p.1 p.2) := by
  unfold tensorSum
  exact continuous_finsetSum _ fun i _ ↦
    ((fa i).cont.comp continuous_fst).mul ((fb i).cont.comp continuous_snd)

/-- The reflected pair of a function of two slices: the function read backwards on the slices
`n + 1` and `0`, times the function on the slices `n + 2 + x` and `2 n + 3 + x`. -/
def pairFn {L : ℕ} (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (n x : ℕ)
    (U : Link4D (cons4 L Ms) → G) : ℝ :=
  Φ (sliceAt ((n + 1 : ℕ) : ZMod L) U) (sliceAt (0 : ZMod L) U) *
    Φ (sliceAt ((n + 2 + x : ℕ) : ZMod L) U) (sliceAt ((2 * n + 3 + x : ℕ) : ZMod L) U)

/-- A function of two slices on the slices `0` and `n + 1`. -/
def meanFn {L : ℕ} (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ) (n : ℕ)
    (U : Link4D (cons4 L Ms) → G) : ℝ :=
  Φ (sliceAt (0 : ZMod L) U) (sliceAt ((n + 1 : ℕ) : ZMod L) U)

lemma continuous_pairFn {L : ℕ} {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ}
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2)) (n x : ℕ) :
    Continuous (pairFn (L := L) Φ n x) :=
  (hΦ.comp ((continuous_sliceAt ((n + 1 : ℕ) : ZMod L)).prodMk
      (continuous_sliceAt (0 : ZMod L)))).mul
    (hΦ.comp ((continuous_sliceAt ((n + 2 + x : ℕ) : ZMod L)).prodMk
      (continuous_sliceAt ((2 * n + 3 + x : ℕ) : ZMod L))))

lemma continuous_meanFn {L : ℕ} {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ}
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2)) (n : ℕ) :
    Continuous (meanFn (L := L) Φ n) :=
  hΦ.comp ((continuous_sliceAt (0 : ZMod L)).prodMk
    (continuous_sliceAt ((n + 1 : ℕ) : ZMod L)))

lemma abs_pairFn_le {L : ℕ} {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {C : ℝ}
    (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n x : ℕ)
    (U : Link4D (cons4 L Ms) → G) : |pairFn Φ n x U| ≤ C * C := by
  unfold pairFn
  rw [abs_mul]
  exact mul_le_mul (hC _ _) (hC _ _) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hC (sliceAt (0 : ZMod L) U) (sliceAt (0 : ZMod L) U)))

lemma abs_meanFn_le {L : ℕ} {Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {C : ℝ}
    (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n : ℕ)
    (U : Link4D (cons4 L Ms) → G) : |meanFn Φ n U| ≤ C :=
  hC _ _

/-- A slice function, `n` empty slices, a slice function. -/
def twoList (o o' : SliceObs G Ms) (n : ℕ) : List (SliceObs G Ms) :=
  o :: (List.replicate n 1 ++ [o'])

lemma twoList_length (o o' : SliceObs G Ms) (n : ℕ) : (twoList o o' n).length = n + 2 := by
  unfold twoList
  simp

lemma slabFn_twoList {L : ℕ} (o o' : SliceObs G Ms) (n : ℕ) (p : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    slabFn p (twoList o o' n) U =
      o.toFun (sliceAt p U) * o'.toFun (sliceAt (p + ((n + 1 : ℕ) : ZMod L)) U) := by
  have e : p + 1 + ((List.replicate n (1 : SliceObs G Ms)).length : ZMod L) =
      p + ((n + 1 : ℕ) : ZMod L) := by
    rw [List.length_replicate]
    push_cast
    ring
  unfold twoList
  rw [slabFn_cons, slabFn_append, slabFn_replicate_one, one_mul, e, slabFn_cons, slabFn_nil,
    mul_one]

/-- The list of slice functions of the reflected pair of the terms `i` and `j`. -/
def pairList {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i j : ι) (x y : ℕ) :
    List (SliceObs G Ms) :=
  twoList (fb i) (fa i) n ++ List.replicate x 1 ++ twoList (fa j) (fb j) n ++ List.replicate y 1

/-- The list of slice functions of the term `i`, followed by empty slices. -/
def meanList {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i : ι) (s : ℕ) :
    List (SliceObs G Ms) :=
  twoList (fa i) (fb i) n ++ List.replicate s 1

lemma pairList_length {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i j : ι) (x y : ℕ) :
    (pairList fa fb n i j x y).length = n + 2 + x + (n + 2) + y := by
  unfold pairList
  rw [List.length_append, List.length_append, List.length_append, List.length_replicate,
    List.length_replicate, twoList_length, twoList_length]

lemma meanList_length {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i : ι) (s : ℕ) :
    (meanList fa fb n i s).length = n + 2 + s := by
  unfold meanList
  rw [List.length_append, List.length_replicate, twoList_length]

lemma slabFn_pairList {L : ℕ} {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i j : ι)
    (x y : ℕ) (U : Link4D (cons4 L Ms) → G) :
    slabFn (0 : ZMod L) (pairList fa fb n i j x y) U =
      (fa i).toFun (sliceAt ((n + 1 : ℕ) : ZMod L) U) * (fb i).toFun (sliceAt (0 : ZMod L) U) *
        ((fa j).toFun (sliceAt ((n + 2 + x : ℕ) : ZMod L) U) *
          (fb j).toFun (sliceAt ((2 * n + 3 + x : ℕ) : ZMod L) U)) := by
  have hlen : (twoList (fb i) (fa i) n ++ List.replicate x (1 : SliceObs G Ms)).length =
      n + 2 + x := by
    rw [List.length_append, twoList_length, List.length_replicate]
  have e1 : (0 : ZMod L) + ((n + 1 : ℕ) : ZMod L) = ((n + 1 : ℕ) : ZMod L) := zero_add _
  have e2 : (0 : ZMod L) + ((n + 2 + x : ℕ) : ZMod L) = ((n + 2 + x : ℕ) : ZMod L) :=
    zero_add _
  have e3 : ((n + 2 + x : ℕ) : ZMod L) + ((n + 1 : ℕ) : ZMod L) =
      ((2 * n + 3 + x : ℕ) : ZMod L) := by
    push_cast
    ring
  unfold pairList
  rw [slabFn_append, slabFn_append, slabFn_append, slabFn_replicate_one U x,
    slabFn_replicate_one U y, mul_one, mul_one, hlen, slabFn_twoList, slabFn_twoList, e1, e2,
    e3]
  ring

lemma slabFn_meanList {L : ℕ} {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i : ι)
    (s : ℕ) (U : Link4D (cons4 L Ms) → G) :
    slabFn (0 : ZMod L) (meanList fa fb n i s) U =
      (fa i).toFun (sliceAt (0 : ZMod L) U) *
        (fb i).toFun (sliceAt ((n + 1 : ℕ) : ZMod L) U) := by
  unfold meanList
  rw [slabFn_append, slabFn_replicate_one U s, mul_one, slabFn_twoList, zero_add]

/-- The reflected pair of a sum of products is the double sum of the slab functions of its
pairs of terms. -/
lemma pairFn_tensorSum {L : ℕ} {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n x y : ℕ) (U : Link4D (cons4 L Ms) → G) :
    pairFn (tensorSum fa fb) n x U =
      ∑ i, ∑ j, slabFn (0 : ZMod L) (pairList fa fb n i j x y) U := by
  unfold pairFn tensorSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [slabFn_pairList]

lemma meanFn_tensorSum {L : ℕ} {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n s : ℕ) (U : Link4D (cons4 L Ms) → G) :
    meanFn (tensorSum fa fb) n U = ∑ i, slabFn (0 : ZMod L) (meanList fa fb n i s) U := by
  unfold meanFn tensorSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [slabFn_meanList]

end Defs

/-! ## Section 2. Traces of sums, integrals of sums -/

section Sums

variable {I : Type*} [Fintype I]

lemma trace_sum_mul_sum {ι : Type*} [Fintype ι] (A B : ι → Matrix I I ℝ)
    (X Y : Matrix I I ℝ) :
    ((∑ i, A i) * X * (∑ j, B j) * Y).trace = ∑ i, ∑ j, (A i * X * B j * Y).trace := by
  have e : (∑ i, A i) * X * (∑ j, B j) * Y = ∑ i, ∑ j, A i * X * B j * Y := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_sum]

lemma trace_sum_mul {ι : Type*} [Fintype ι] (A : ι → Matrix I I ℝ) (Y : Matrix I I ℝ) :
    ((∑ i, A i) * Y).trace = ∑ i, (A i * Y).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]

lemma integral_sum_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) :
    ∫ x, ∑ i, F i x ∂μ = ∑ i, ∫ x, F i x ∂μ := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x ↦ F i x) μ := fun i _ ↦
    integrable_of_continuous μ (hF i)
  exact integral_finsetSum Finset.univ h

lemma integral_sum_sum_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → X → ℝ)
    (hF : ∀ i j, Continuous (F i j)) :
    ∫ x, ∑ i, ∑ j, F i j x ∂μ = ∑ i, ∑ j, ∫ x, F i j x ∂μ :=
  (integral_sum_of_continuous μ (fun i x ↦ ∑ j, F i j x)
      (fun i ↦ continuous_finsetSum _ fun j _ ↦ hF i j)).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_sum_of_continuous μ (F i) (hF i))

end Sums

/-! ## Section 3. The block of a sum of products, and its traces -/

section Blocks

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma insOf_transpose (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (o : SliceObs G Ms) :
    (insOf G Ms R β (K := K) o)ᵀ = insOf G Ms R β o :=
  Aperanton.WordVarianceCluster4D.insGram_transpose G Ms R β o.toFun

lemma gramSlice_transpose_eq (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice G Ms R β (K := K))ᵀ = gramSlice G Ms R β := by
  rw [← insOf_one G Ms R β]
  exact insOf_transpose G Ms R β 1

/-- The matrix of a slice function, `n` empty slices, a slice function. -/
def blockOf (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    (o o' : SliceObs G Ms) (n : ℕ) : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  insOf G Ms R β o * gramSlice G Ms R β ^ n * insOf G Ms R β o'

/-- The block of a sum of products. -/
def twoBlock (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) (n : ℕ) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  ∑ i, blockOf G Ms R β (fa i) (fb i) n

lemma blockOf_transpose (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    (o o' : SliceObs G Ms) (n : ℕ) :
    (blockOf G Ms R β (K := K) o o' n)ᵀ = blockOf G Ms R β o' o n := by
  unfold blockOf
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow,
    insOf_transpose G Ms R β o, insOf_transpose G Ms R β o', gramSlice_transpose_eq,
    Matrix.mul_assoc]

lemma twoBlock_transpose (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) (n : ℕ) :
    (twoBlock G Ms R β (K := K) fa fb n)ᵀ = twoBlock G Ms R β fb fa n := by
  unfold twoBlock
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ blockOf_transpose G Ms R β (fa i) (fb i) n

lemma twoList_prod (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    (o o' : SliceObs G Ms) (n : ℕ) :
    ((twoList o o' n).map (insOf G Ms R β (K := K))).prod = blockOf G Ms R β o o' n := by
  unfold twoList blockOf
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, insOf_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one, Matrix.mul_assoc]

lemma pairList_prod (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i j : ι) (x y : ℕ) :
    ((pairList fa fb n i j x y).map (insOf G Ms R β (K := K))).prod =
      blockOf G Ms R β (fb i) (fa i) n * gramSlice G Ms R β ^ x *
        blockOf G Ms R β (fa j) (fb j) n * gramSlice G Ms R β ^ y := by
  unfold pairList
  rw [List.map_append, List.prod_append, List.map_append, List.prod_append, List.map_append,
    List.prod_append, List.map_replicate, List.prod_replicate, List.map_replicate,
    List.prod_replicate, insOf_one, twoList_prod, twoList_prod]

lemma meanList_prod (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    [DecidableEq (SliceMode Ms d K)] (R : ContUnitaryRep G d) (β : ℝ)
    {ι : Type*} (fa fb : ι → SliceObs G Ms) (n : ℕ) (i : ι) (s : ℕ) :
    ((meanList fa fb n i s).map (insOf G Ms R β (K := K))).prod =
      blockOf G Ms R β (fa i) (fb i) n * gramSlice G Ms R β ^ s := by
  unfold meanList
  rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, insOf_one,
    twoList_prod]

/-- The kernel of a layer at the weight one is nowhere negative. -/
lemma kerD_avg_one_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (S S' : Link3D Ms → G) :
    0 ≤ kerD (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ) (fun _ ↦ 1) S S' := by
  have h := kerD_avg_dom G R (K := K) hβ (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun e g ↦ by
      change |wPolyW G R β K (fun _ ↦ 1) g| ≤ 1 * wPoly G R β K g
      rw [wPolyW_one_apply, one_mul,
        abs_of_nonneg (le_trans zero_le_one (wPoly_bounds G R hβ K g).1)]) S S'
  rw [Finset.prod_const_one, one_mul] at h
  exact le_trans (abs_nonneg _) h

/-- The positivity facts of the Gram matrix of a truncation, and its swap defect. -/
lemma gram_defect_facts {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (N : ℕ) [NeZero N] :
    0 < (gramSlice G Ms R β (K := K)).trace ∧
      0 ≤ Real.exp (polyAxis0Defect G R β K N Ms) - 1 ∧
      (gramSlice G Ms R β (K := K) ^ N).trace ^ 2 ≤
        (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) *
          (gramSlice G Ms R β (K := K) ^ (2 * N)).trace := by
  have hN2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hZN : polyPartition4D G R β K (cons4 N Ms) =
      (gramSlice G Ms R β (K := K) ^ N).trace := polyPartition4D_eq_trace_pow' G R hβ N Ms
  have hZ2N : polyPartition4D G R β K (cons4 (2 * N) Ms) =
      (gramSlice G Ms R β (K := K) ^ (2 * N)).trace :=
    polyPartition4D_eq_trace_pow' G R hβ (2 * N) Ms
  have ha : 0 < (gramSlice G Ms R β (K := K) ^ N).trace := by
    rw [← hZN]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 N Ms))
  have hb2 : 0 < (gramSlice G Ms R β (K := K) ^ (2 * N)).trace := by
    rw [← hZ2N]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 (2 * N) Ms))
  have htr : 0 < (gramSlice G Ms R β (K := K)).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 Ms)
    rw [polyPartition4D_eq_trace_pow' G R hβ 1 Ms, pow_one] at h1
    linarith
  have hdefect : polyAxis0Defect G R β K N Ms =
      2 * Real.log (gramSlice G Ms R β (K := K) ^ N).trace -
        Real.log (gramSlice G Ms R β (K := K) ^ (2 * N)).trace := by
    unfold polyAxis0Defect
    rw [hZN, hZ2N]
  have hexp : Real.exp (polyAxis0Defect G R β K N Ms) =
      (gramSlice G Ms R β (K := K) ^ N).trace ^ 2 /
        (gramSlice G Ms R β (K := K) ^ (2 * N)).trace := by
    rw [hdefect, Real.exp_sub, Real.exp_log hb2, two_mul, Real.exp_add, Real.exp_log ha, sq]
  have hη0 : 0 ≤ Real.exp (polyAxis0Defect G R β K N Ms) - 1 := by
    have h0 := (polyAxis0Defect_bounds G R hβ K N (NeZero.pos N) Ms).1
    have h2 := Real.add_one_le_exp (polyAxis0Defect G R β K N Ms)
    linarith
  refine ⟨htr, hη0, ?_⟩
  have e1 : (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) =
      Real.exp (polyAxis0Defect G R β K N Ms) := by ring
  rw [e1, hexp, div_mul_cancel₀ _ hb2.ne']

/-- The truncated integral of the reflected pair of a sum of products is a trace. -/
lemma integral_poly_pairFn {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n x y : ℕ) (hxy : n + 2 + x + (n + 2) + y = L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * pairFn (tensorSum fa fb) n x U
          ∂(linkHaar4D G (cons4 L Ms))) =
      (twoBlock G Ms R β (K := K) fb fa n * gramSlice G Ms R β ^ x *
        twoBlock G Ms R β fa fb n * gramSlice G Ms R β ^ y).trace := by
  have hpt : (fun U : Link4D (cons4 L Ms) → G ↦
      polyBoltzmann4D G R β K U * pairFn (tensorSum fa fb) n x U) =
      fun U ↦ ∑ i, ∑ j, polyBoltzmann4D G R β K U *
        slabFn (0 : ZMod L) (pairList fa fb n i j x y) U := by
    funext U
    rw [pairFn_tensorSum fa fb n x y U, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  unfold twoBlock
  rw [trace_sum_mul_sum, hpt]
  refine (integral_sum_sum_of_continuous (linkHaar4D G (cons4 L Ms))
    (fun i j (U : Link4D (cons4 L Ms) → G) ↦ polyBoltzmann4D G R β K U *
      slabFn (0 : ZMod L) (pairList fa fb n i j x y) U)
    (fun i j ↦ (continuous_polyBoltzmann4D G R β K).mul (continuous_slabFn _ 0))).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poly_slab_trace G R hβ L Ms 0 _ ((pairList_length fa fb n i j x y).trans hxy),
    pairList_prod]

/-- The truncated integral of a sum of products on two slices is a trace. -/
lemma integral_poly_meanFn {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n s : ℕ) (hs : n + 2 + s = L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmann4D G R β K U * meanFn (tensorSum fa fb) n U
          ∂(linkHaar4D G (cons4 L Ms))) =
      (twoBlock G Ms R β (K := K) fa fb n * gramSlice G Ms R β ^ s).trace := by
  have hpt : (fun U : Link4D (cons4 L Ms) → G ↦
      polyBoltzmann4D G R β K U * meanFn (tensorSum fa fb) n U) =
      fun U ↦ ∑ i, polyBoltzmann4D G R β K U *
        slabFn (0 : ZMod L) (meanList fa fb n i s) U := by
    funext U
    rw [meanFn_tensorSum fa fb n s U, Finset.mul_sum]
  unfold twoBlock
  rw [trace_sum_mul, hpt]
  refine (integral_sum_of_continuous (linkHaar4D G (cons4 L Ms))
    (fun i (U : Link4D (cons4 L Ms) → G) ↦ polyBoltzmann4D G R β K U *
      slabFn (0 : ZMod L) (meanList fa fb n i s) U)
    (fun i ↦ (continuous_polyBoltzmann4D G R β K).mul (continuous_slabFn _ 0))).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poly_slab_trace G R hβ L Ms 0 _ ((meanList_length fa fb n i s).trans hs), meanList_prod]

lemma polyExpect_pairFn {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n x y : ℕ) (hxy : n + 2 + x + (n + 2) + y = L) :
    polyExpect G R β K (cons4 L Ms) (pairFn (tensorSum fa fb) n x) =
      ((twoBlock G Ms R β (K := K) fa fb n)ᵀ * gramSlice G Ms R β ^ x *
        twoBlock G Ms R β fa fb n * gramSlice G Ms R β ^ y).trace /
          (gramSlice G Ms R β (K := K) ^ L).trace := by
  unfold polyExpect
  rw [integral_poly_pairFn G R hβ L Ms fa fb n x y hxy,
    polyPartition4D_eq_trace_pow' G R hβ L Ms, twoBlock_transpose]

lemma polyExpect_meanFn {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms)
    (n s : ℕ) (hs : n + 2 + s = L) :
    polyExpect G R β K (cons4 L Ms) (meanFn (tensorSum fa fb) n) =
      (twoBlock G Ms R β (K := K) fa fb n * gramSlice G Ms R β ^ s).trace /
        (gramSlice G Ms R β (K := K) ^ L).trace := by
  unfold polyExpect
  rw [integral_poly_meanFn G R hβ L Ms fa fb n s hs,
    polyPartition4D_eq_trace_pow' G R hβ L Ms]

end Blocks

/-! ## Section 4 (`TV1`, `TV2`). The inequality at a truncation and at the Wilson measure -/

section Cluster

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`TV1`. THE INEQUALITY AT A TRUNCATION** at which the swap defect is at most `log 2`, for
a sum of products of slice functions on two slices, with any bound `C` of the sum. -/
theorem poly_twoSlice_variance_cluster {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hη1 : Real.exp (polyAxis0Defect G R β K N Ms) - 1 ≤ 1)
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Va Vb : Link3D Ms → G, |tensorSum fa fb Va Vb| ≤ C) (n g h g' : ℕ)
    (hL : 2 * (n + 1 + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |polyExpect G R β K (cons4 L Ms) (pairFn (tensorSum fa fb) n (g + h)) -
        polyExpect G R β K (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2| ≤
      (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (polyExpect G R β K (cons4 L Ms) (pairFn (tensorSum fa fb) n g) -
            polyExpect G R β K (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2) +
        12 * C ^ 2 * (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((g' + 1) / N) := by
  classical
  obtain ⟨htr, hη0, hdef⟩ := gram_defect_facts G R (K := K) hβ Ms N
  have hB : ∀ lam : ℝ, 0 ≤ lam →
      (∀ p : SliceMode Ms d K → ℝ,
        p ⬝ᵥ gramSlice G Ms R β (K := K) *ᵥ p ≤ lam * (p ⬝ᵥ p)) →
      GBound (gramSlice G Ms R β (K := K)) (twoBlock G Ms R β fa fb n)
        (C * lam ^ (n + 1)) := by
    intro lam hlam0 hlam
    unfold twoBlock blockOf insOf
    exact twoSlice_GBound (sliceHaar3D G Ms)
      (fun Γ : SliceMode Ms d K ↦ avgSliceFeat G R β Γ)
      (fun Γ ↦ continuous_avgSliceFeat G R β Γ) (kerD_avg_one_nonneg G R hβ)
      (fun i ↦ (fa i).toFun) (fun i ↦ (fb i).toFun) (fun i ↦ (fa i).cont)
      (fun i ↦ (fb i).cont) hC0 hC n hlam0 hlam
  have hmain := variance_cluster_block (gramSlice G Ms R β (K := K))
    (gramSlice_isHermitian G Ms R β) (fun i ↦ gramSlice_eigenvalues_nonneg G Ms R β i) htr
    (NeZero.pos N) hη0 hη1 hdef (twoBlock G Ms R β fa fb n) (n + 1) hB g h g' hg'
  rw [hL] at hmain
  rw [polyExpect_pairFn G R hβ L Ms fa fb n (g + h) g' (by omega),
    polyExpect_pairFn G R hβ L Ms fa fb n g (g' + h) (by omega),
    polyExpect_meanFn G R hβ L Ms fa fb n (n + 1 + 1 + g + h + g') (by omega)]
  exact hmain

/-- **`TV2`. THE INEQUALITY AT THE WILSON MEASURE**, for a sum of products of slice functions
on two slices, with any bound `C` of the sum. -/
theorem wilson_twoSlice_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    {ι : Type*} [Fintype ι] (fa fb : ι → SliceObs G Ms) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Va Vb : Link3D Ms → G, |tensorSum fa fb Va Vb| ≤ C) (n g h g' : ℕ)
    (hL : 2 * (n + 1 + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn (tensorSum fa fb) n (g + h)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn (tensorSum fa fb) n g) -
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn (tensorSum fa fb) n) ^ 2) +
        12 * C ^ 2 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) := by
  have hΦ := continuous_tensorSum fa fb
  have tPair : ∀ x : ℕ, Tendsto
      (fun K : ℕ ↦ polyExpect G R β K (cons4 L Ms) (pairFn (tensorSum fa fb) n x)) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn (tensorSum fa fb) n x))) :=
    fun x ↦ tendsto_polyExpect G R hβ (cons4 L Ms) (continuous_pairFn hΦ n x)
      (fun U ↦ abs_pairFn_le hC n x U)
  have tMean : Tendsto
      (fun K : ℕ ↦ polyExpect G R β K (cons4 L Ms) (meanFn (tensorSum fa fb) n)) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn (tensorSum fa fb) n))) :=
    tendsto_polyExpect G R hβ (cons4 L Ms) (continuous_meanFn hΦ n)
      (fun U ↦ abs_meanFn_le hC n U)
  have t1 := tPair (g + h)
  have t2 := tPair g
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
  have tR := (tr1.mul (t2.sub (tMean.pow 2))).add (tr2.const_mul (12 * C ^ 2))
  refine le_of_tendsto_of_tendsto tL tR (hev.mono fun K hK ↦ ?_)
  exact poly_twoSlice_variance_cluster G R hβ Ms N L hK fa fb hC0 hC n g h g' hL hg'

end Cluster

end

#print axioms kerD_avg_one_nonneg
#print axioms integral_poly_pairFn
#print axioms integral_poly_meanFn
#print axioms poly_twoSlice_variance_cluster
#print axioms wilson_twoSlice_variance_cluster

end Aperanton.TwoSliceVarianceCluster4D
