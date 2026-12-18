/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
import Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D

/-!
# The expansion in the couplings of a Gaussian weight to every depth: the activities of the
# clusters as iterated integrals, and the partition function as a sum over the partitions

Namespace `Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D`.

Root 1401 proves one step of the expansion in the couplings of the form of a Gaussian weight,
for an integrand of polynomial growth. Root 1396 (`BKAR2b`,
`bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`) takes the identity
`Z T = ∑ X ∋ v₀, A X * Z (T \ X)` as a hypothesis and concludes the sum over the partitions and
the sum over the families of disjoint clusters. This module applies the step of root 1401 to its
own term of the coupled pairs, to every depth, and proves that hypothesis for the Gaussian
weight of a finite family of blocks, with the activities `A X` given as iterated integrals.

## The setting
The coordinates `I` are divided into blocks by `blk : I → V`. Each block `b` carries a
measurable factor `g b` of polynomial growth that is a function of the coordinates of `b`
(`BlockFactors`). `H` is a symmetric matrix whose form is at least `c ‖v‖²`, `0 < c ≤ 1`, with
entries of absolute value at most `Λ`, `Λ ≥ 1` (`Adm`). The partition function of a set `T` of
blocks is
`partFn T = ∫ (∏ b ∈ T, g b v) exp (-(1/2) vᵀ H_T v) dv / ∫ exp (-(1/2) ‖v‖²) dv`,
`H_T = pinchId (coords blk T) H` the matrix that is `H` on the coordinates of `T` and the
identity on the others; `partFn ∅ = 1`.

## What it proves
* `scaleCross`, `quadFormMat_scaleCross`, `coercive_scaleCross`, `adm_scaleCross`: the matrix
  with its entries between `U` and the complement of `U` multiplied by `t` has the form
  `(1 - t) q₀ + t q`, `q₀` the form without those entries; `q₀` is the form of `K` at the two
  halves of the vector, so a lower bound `c ‖v‖²` of the form of `K` is a lower bound of every
  form along the way, for `0 ≤ t ≤ 1`.
* `pinchId`, `quadFormMat_pinchId`, `adm_pinchId`: the same for the matrix that is `K` on `U`
  and the identity outside, for `c ≤ 1`.
* `integral_gaussWeight_fullSpace_split`: for a matrix with no entry between `U` and the
  complement, a function `F` of the coordinates of `U` and a function `G` of the others,
  `∫ F G e^{-q_K/2} · ∫ e^{-‖v‖²/2} = ∫ F e^{-q_{K on U}/2} · ∫ G e^{-q_{K off U}/2}`, all four
  integrals over the whole space.
* `act`: the activity by recursion on the number of blocks still to be joined. `act n X F K ∅`
  is the integral of `F` against the weight of `K` on the blocks of `X`, divided by the
  normalisation; and for `Y ≠ ∅`,
  `act (n+1) X F K Y = ∑ b ∈ Y, ∑ u in X, ∑ w in b, -K u w * ∫ t in 0..1,
     act n (X ∪ {b}) (F · v u · v w · g b) (K with its entries between X and the rest times t)
       (Y \ {b})`.
* `act_bound_and_continuous`: for every depth `n`, every cluster and every measurable `F` of
  polynomial growth, the activity is bounded on the matrices of `Adm c Λ` and continuous along
  every continuous family of such matrices. The integrals over `t` in the definition of `act`
  are integrals of continuous functions.
* `act_congr_matrix`: `act n X F K Y` is a function of the entries of `K` between the
  coordinates of `X ∪ Y`.
* `peeling_identity`: **for every `n`, every cluster `X`, every set `R` of at most `n` further
  blocks, every measurable `F` of polynomial growth that is a function of the coordinates of
  `X`, and every matrix `K` of `Adm c Λ` that is `H_R` off the coordinates of `X` and has no
  entry from `X` to the blocks outside `X ∪ R`**:
  `∫ F (∏ b ∈ R, g b) e^{-q_K/2} / N = ∑ Y ⊆ R, act n X F K Y * partFn (R \ Y)`.
* `polymerAct`, `partFn_peel_at`: with `V` linearly ordered and `polymerAct X` the activity of
  `X` from its least block, `partFn T = ∑ X ⊆ T, v₀ ∈ X, polymerAct X * partFn (T \ X)` for the
  least block `v₀` of `T`: the hypothesis of `BKAR2b`.
* `partFn_cluster_expansion`: if the partition function of every single block of `S` is
  positive, `partFn S = ∑ over the partitions of S, ∏ over the parts, polymerAct`, and
  `partFn S / ∏ b ∈ S, partFn {b}` is the sum over the families of disjoint clusters of at least
  two blocks of the products of `polymerAct X / ∏ b ∈ X, partFn {b}`.

## What it stands on
Root 1401 (`integral_gaussWeight_line_ftc_cross_poly`, `integral_gaussWeight_of_block`,
`continuous_integral_gaussWeight_path`, `abs_integral_gaussWeight_le_of_polyBound`), root 1396
(`bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`) and root 542
(`gaussian_multidim_integral_eq_det`).
-/

set_option autoImplicit false

namespace Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D

open MeasureTheory Filter Topology
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D (quadFormMat)
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.BrydgesKennedyForestFormulaAndSmallFieldCluster4D (bkarPartitions
  bkarHardCoreConfigs bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum)

noncomputable section

/-! ## Section 1. Functions of some of the coordinates, and the parameter in `[0, 1]` -/

section Dependence

variable {I : Type*} {V : Type*}

/-- A function of the coordinates of `U` alone. -/
def DepOn (F : (I → ℝ) → ℝ) (U : Finset I) : Prop :=
  ∀ v v' : I → ℝ, (∀ i ∈ U, v i = v' i) → F v = F v'

/-- A function of the coordinates of `U` is a function of the coordinates of a larger set. -/
theorem DepOn.mono {F : (I → ℝ) → ℝ} {U U' : Finset I} (h : DepOn F U) (hU : U ⊆ U') :
    DepOn F U' :=
  fun v v' hv ↦ h v v' fun i hi ↦ hv i (hU hi)

/-- A coordinate of `U` is a function of the coordinates of `U`. -/
theorem depOn_coord {u : I} {U : Finset I} (hu : u ∈ U) : DepOn (fun v : I → ℝ ↦ v u) U :=
  fun _ _ hv ↦ hv u hu

/-- A finite product of functions of the coordinates of `U`. -/
theorem DepOn.finset_prod {ι : Type*} (s : Finset ι) (g : ι → (I → ℝ) → ℝ) {U : Finset I}
    (hg : ∀ b ∈ s, DepOn (g b) U) : DepOn (fun v ↦ ∏ b ∈ s, g b v) U :=
  fun v v' hv ↦ Finset.prod_congr rfl fun b hb ↦ hg b hb v v' hv

/-- The factor that a link from the coordinate `u` to the coordinate `w` of the block `b` puts
    in front of `F`: `F v * (v u * v w) * g b v`. -/
def pairFactor (F : (I → ℝ) → ℝ) (g : V → (I → ℝ) → ℝ) (b : V) (u w : I) : (I → ℝ) → ℝ :=
  fun v ↦ F v * (v u * v w) * g b v

/-- The factor of a link is a function of the coordinates of a set that holds `u`, `w` and the
    coordinates of `F` and of `g b`. -/
theorem depOn_pairFactor {F : (I → ℝ) → ℝ} {g : V → (I → ℝ) → ℝ} {b : V} {u w : I}
    {U : Finset I} (hF : DepOn F U) (hu : u ∈ U) (hw : w ∈ U) (hg : DepOn (g b) U) :
    DepOn (pairFactor F g b u w) U := by
  intro v v' hv
  unfold pairFactor
  rw [hF v v' hv, hv u hu, hv w hw, hg v v' hv]

/-- The number `t` moved into the interval `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The moved number is at least `0`. -/
theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

/-- The moved number is at most `1`. -/
theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- A number of `[0, 1]` is not moved. -/
theorem clamp01_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

/-- The move into `[0, 1]` is continuous. -/
theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id')

end Dependence

/-! ## Section 2. Three sums -/

section Sums

/-- A triple sum against a common factor, with the innermost sum moved out. -/
theorem triple_sum_reorder {α β γ : Type*} (s : Finset α) (t : Finset β) (P : Finset γ)
    (k : α → β → ℝ) (J : α → β → γ → ℝ) (p : γ → ℝ) :
    ∑ u ∈ s, ∑ w ∈ t, k u w * ∑ Y ∈ P, J u w Y * p Y =
      ∑ Y ∈ P, (∑ u ∈ s, ∑ w ∈ t, k u w * J u w Y) * p Y := by
  calc ∑ u ∈ s, ∑ w ∈ t, k u w * ∑ Y ∈ P, J u w Y * p Y
      = ∑ u ∈ s, ∑ w ∈ t, ∑ Y ∈ P, k u w * J u w Y * p Y := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ u ∈ s, ∑ Y ∈ P, ∑ w ∈ t, k u w * J u w Y * p Y :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ Y ∈ P, ∑ u ∈ s, ∑ w ∈ t, k u w * J u w Y * p Y := Finset.sum_comm
    _ = ∑ Y ∈ P, (∑ u ∈ s, ∑ w ∈ t, k u w * J u w Y) * p Y := by
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm

/-- The integral over `[0, 1]` of a triple sum of continuous functions against constants. -/
theorem intervalIntegral_triple_sum {α β γ δ : Type*} (R : Finset α) (U : Finset β)
    (W : α → Finset γ) (P : α → Finset δ) (k : β → γ → ℝ) (a : α → β → γ → δ → ℝ → ℝ)
    (p : α → δ → ℝ) (ha : ∀ b u w Y, Continuous (a b u w Y)) :
    (∫ t in (0 : ℝ)..1,
        ∑ b ∈ R, ∑ u ∈ U, ∑ w ∈ W b, k u w * ∑ Y ∈ P b, a b u w Y t * p b Y) =
      ∑ b ∈ R, ∑ u ∈ U, ∑ w ∈ W b,
        k u w * ∑ Y ∈ P b, (∫ t in (0 : ℝ)..1, a b u w Y t) * p b Y := by
  have h4 : ∀ b u w, Continuous fun t : ℝ ↦ ∑ Y ∈ P b, a b u w Y t * p b Y := fun b u w ↦
    continuous_finsetSum _ fun Y _ ↦ (ha b u w Y).mul continuous_const
  have h3 : ∀ b u w, Continuous fun t : ℝ ↦ k u w * ∑ Y ∈ P b, a b u w Y t * p b Y :=
    fun b u w ↦ continuous_const.mul (h4 b u w)
  have h2 : ∀ b u, Continuous fun t : ℝ ↦
      ∑ w ∈ W b, k u w * ∑ Y ∈ P b, a b u w Y t * p b Y :=
    fun b u ↦ continuous_finsetSum _ fun w _ ↦ h3 b u w
  have h1 : ∀ b, Continuous fun t : ℝ ↦
      ∑ u ∈ U, ∑ w ∈ W b, k u w * ∑ Y ∈ P b, a b u w Y t * p b Y :=
    fun b ↦ continuous_finsetSum _ fun u _ ↦ h2 b u
  have h5 : ∀ b u w Y, Continuous fun t : ℝ ↦ a b u w Y t * p b Y := fun b u w Y ↦
    (ha b u w Y).mul continuous_const
  rw [intervalIntegral.integral_finsetSum fun b _ ↦
    Continuous.intervalIntegrable (μ := volume) (h1 b) 0 1]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun u _ ↦
    Continuous.intervalIntegrable (μ := volume) (h2 b u) 0 1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun w _ ↦
    Continuous.intervalIntegrable (μ := volume) (h3 b u w) 0 1]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun Y _ ↦
    Continuous.intervalIntegrable (μ := volume) (h5 b u w Y) 0 1]
  congr 1
  exact Finset.sum_congr rfl fun Y _ ↦ intervalIntegral.integral_mul_const _ _

variable {V : Type*} [DecidableEq V]

/-- The subsets of `R` without `b` and the subsets of `R` with `b`. -/
theorem sum_powerset_erase_eq (R : Finset V) {b : V} (hb : b ∈ R) (ψ : Finset V → ℝ) :
    ∑ Y' ∈ (R.erase b).powerset, ψ Y' =
      ∑ Y ∈ R.powerset.filter (fun Y ↦ b ∈ Y), ψ (Y.erase b) := by
  refine Finset.sum_bij' (fun Y' _ ↦ insert b Y') (fun Y _ ↦ Y.erase b) ?_ ?_ ?_ ?_ ?_
  · intro Y' hY'
    have h1 : Y' ⊆ R.erase b := Finset.mem_powerset.mp hY'
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hb (h1.trans (Finset.erase_subset b R)),
      Finset.mem_insert_self b Y'⟩
  · intro Y hY
    rw [Finset.mem_filter, Finset.mem_powerset] at hY
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase b hY.1)
  · intro Y' hY'
    have h1 : Y' ⊆ R.erase b := Finset.mem_powerset.mp hY'
    have hb' : b ∉ Y' := fun h ↦ Finset.notMem_erase b R (h1 h)
    exact Finset.erase_insert hb'
  · intro Y hY
    rw [Finset.mem_filter] at hY
    exact Finset.insert_erase hY.2
  · intro Y' hY'
    have h1 : Y' ⊆ R.erase b := Finset.mem_powerset.mp hY'
    have hb' : b ∉ Y' := fun h ↦ Finset.notMem_erase b R (h1 h)
    change ψ Y' = ψ ((insert b Y').erase b)
    rw [Finset.erase_insert hb']

/-- A sum over a block of `R` and a set of other blocks, as a sum over a subset of `R` and one of
    its blocks. -/
theorem sum_erase_powerset_eq (R : Finset V) (ψ : V → Finset V → ℝ) :
    ∑ b ∈ R, ∑ Y' ∈ (R.erase b).powerset, ψ b Y' =
      ∑ Y ∈ R.powerset, ∑ b ∈ Y, ψ b (Y.erase b) := by
  calc ∑ b ∈ R, ∑ Y' ∈ (R.erase b).powerset, ψ b Y'
      = ∑ b ∈ R, ∑ Y ∈ R.powerset.filter (fun Y ↦ b ∈ Y), ψ b (Y.erase b) :=
        Finset.sum_congr rfl fun b hb ↦ sum_powerset_erase_eq R hb (ψ b)
    _ = ∑ Y ∈ R.powerset, ∑ b ∈ Y, ψ b (Y.erase b) := by
        refine Finset.sum_comm' fun b Y ↦ ?_
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨h.2 h.1, h.2, h.1⟩⟩

/-- Taking `b` out of both sets does not change the difference, for `b` in the second set. -/
theorem erase_sdiff_erase_of_mem (R : Finset V) {Y : Finset V} {b : V} (hb : b ∈ Y) :
    (R.erase b) \ (Y.erase b) = R \ Y := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hxb, hxR⟩, hnot⟩
    exact ⟨hxR, fun hxY ↦ hnot ⟨hxb, hxY⟩⟩
  · rintro ⟨hxR, hxY⟩
    exact ⟨⟨fun h ↦ hxY (h ▸ hb), hxR⟩, fun h ↦ hxY h.2⟩

end Sums

/-! ## Section 3. The entries of the matrices of the expansion -/

section Entries

variable {I : Type*} [DecidableEq I]

/-- A vector with its coordinates outside `U` set to zero. -/
def maskTo (U : Finset I) (v : I → ℝ) : I → ℝ := fun i ↦ if i ∈ U then v i else 0

/-- The masked vector on `U`. -/
theorem maskTo_in (U : Finset I) (v : I → ℝ) {i : I} (hi : i ∈ U) : maskTo U v i = v i := by
  unfold maskTo
  exact ite_eq_left hi

/-- The masked vector outside `U`. -/
theorem maskTo_out (U : Finset I) (v : I → ℝ) {i : I} (hi : i ∉ U) : maskTo U v i = 0 := by
  unfold maskTo
  exact ite_eq_right hi

/-- The matrix `K` with its entries between `U` and the complement of `U` multiplied by `t`. -/
def scaleCross (U : Finset I) (t : ℝ) (K : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j ↦ if (i ∈ U ↔ j ∈ U) then K i j else t * K i j

/-- An entry on one side of `U` is kept. -/
theorem scaleCross_same (U : Finset I) (t : ℝ) (K : Matrix I I ℝ) {i j : I}
    (h : i ∈ U ↔ j ∈ U) : scaleCross U t K i j = K i j := by
  unfold scaleCross
  exact ite_eq_left h

/-- An entry between `U` and the complement is multiplied by `t`. -/
theorem scaleCross_cross (U : Finset I) (t : ℝ) (K : Matrix I I ℝ) {i j : I}
    (h : ¬(i ∈ U ↔ j ∈ U)) : scaleCross U t K i j = t * K i j := by
  unfold scaleCross
  exact ite_eq_right h

/-- The matrix that is `K` on the coordinates of `U` and the identity on the others. -/
def pinchId (U : Finset I) (K : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j ↦ if i ∈ U ∧ j ∈ U then K i j else (1 : Matrix I I ℝ) i j

/-- An entry between two coordinates of `U`. -/
theorem pinchId_in (U : Finset I) (K : Matrix I I ℝ) {i j : I} (hi : i ∈ U) (hj : j ∈ U) :
    pinchId U K i j = K i j := by
  unfold pinchId
  exact ite_eq_left ⟨hi, hj⟩

/-- An entry not between two coordinates of `U`. -/
theorem pinchId_out (U : Finset I) (K : Matrix I I ℝ) {i j : I} (h : ¬(i ∈ U ∧ j ∈ U)) :
    pinchId U K i j = (1 : Matrix I I ℝ) i j := by
  unfold pinchId
  exact ite_eq_right h

/-- Two matrices with the same entries on `U` have the same matrix on `U`. -/
theorem pinchId_congr (U : Finset I) {K K' : Matrix I I ℝ}
    (h : ∀ i j, i ∈ U → j ∈ U → K i j = K' i j) : pinchId U K = pinchId U K' := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i ∈ U ∧ j ∈ U
  · rw [pinchId_in U K hij.1 hij.2, pinchId_in U K' hij.1 hij.2, h i j hij.1 hij.2]
  · rw [pinchId_out U K hij, pinchId_out U K' hij]

/-- On the empty set of coordinates the matrix is the identity. -/
theorem pinchId_empty (K : Matrix I I ℝ) : pinchId (∅ : Finset I) K = 1 :=
  Matrix.ext fun i _ ↦ pinchId_out ∅ K fun h ↦ Finset.notMem_empty i h.1

/-- The identity matrix is symmetric. -/
theorem one_apply_comm (i j : I) : (1 : Matrix I I ℝ) i j = (1 : Matrix I I ℝ) j i := by
  by_cases h : i = j
  · rw [h]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- The entries of the identity matrix are at most `1`. -/
theorem abs_one_apply_le (i j : I) : |(1 : Matrix I I ℝ) i j| ≤ 1 := by
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, abs_one]
  · rw [Matrix.one_apply_ne h, abs_zero]
    exact zero_le_one

/-- The matrix with scaled entries is continuous in the matrix and in the scale. -/
theorem continuous_scaleCross_path (U : Finset I) {X : Type*} [TopologicalSpace X]
    {γ : X → Matrix I I ℝ} (hγ : Continuous γ) {τ : X → ℝ} (hτ : Continuous τ) :
    Continuous fun x : X ↦ scaleCross U (τ x) (γ x) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : (i ∈ U ↔ j ∈ U)
  · simp only [scaleCross_same U _ _ h]
    exact hγ.matrix_elem i j
  · simp only [scaleCross_cross U _ _ h]
    exact hτ.mul (hγ.matrix_elem i j)

/-- The matrix on `U` is continuous in the matrix. -/
theorem continuous_pinchId_path (U : Finset I) {X : Type*} [TopologicalSpace X]
    {γ : X → Matrix I I ℝ} (hγ : Continuous γ) : Continuous fun x : X ↦ pinchId U (γ x) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : i ∈ U ∧ j ∈ U
  · simp only [pinchId_in U _ h.1 h.2]
    exact hγ.matrix_elem i j
  · simp only [pinchId_out U _ h]
    exact continuous_const

/-- A vector on the coordinates of `U`, extended by zero. -/
def extIn (U : Finset I) (x : {i // i ∈ U} → ℝ) : I → ℝ :=
  fun i ↦ if h : i ∈ U then x ⟨i, h⟩ else 0

/-- A vector on the coordinates outside `U`, extended by zero. -/
def extOut (U : Finset I) (y : {i // i ∉ U} → ℝ) : I → ℝ :=
  fun i ↦ if h : i ∈ U then 0 else y ⟨i, h⟩

/-- A function of the coordinates of `U` is a function of the restriction to `U`. -/
theorem depOn_extIn {F : (I → ℝ) → ℝ} {U : Finset I} (hF : DepOn F U) (v : I → ℝ) :
    F (extIn U (restrictIn U v)) = F v := by
  refine hF _ _ fun i hi ↦ ?_
  unfold extIn
  rw [dite_eq_left hi]
  rfl

/-- A function of the coordinates of a set `Uc` that does not meet `U` is a function of the
    restriction to the coordinates outside `U`. -/
theorem depOn_extOut {G : (I → ℝ) → ℝ} {U Uc : Finset I} (hG : DepOn G Uc)
    (hUc : ∀ i ∈ Uc, i ∉ U) (v : I → ℝ) : G (extOut U (restrictOut U v)) = G v := by
  refine hG _ _ fun i hi ↦ ?_
  have hi' : i ∉ U := hUc i hi
  unfold extOut
  rw [dite_eq_right hi']
  rfl

end Entries

/-! ## Section 4. Measurable functions of polynomial growth, and the matrices that are admitted -/

section Growth

variable {I : Type*} [Fintype I] {V : Type*}

/-- A measurable function of polynomial growth: `|F v| ≤ B (1 + ‖v‖²)ᵏ` for some `B`, `k`. -/
structure PolyGrowth (F : (I → ℝ) → ℝ) : Prop where
  /-- The function is measurable. -/
  meas : AEStronglyMeasurable F (volume : Measure (I → ℝ))
  /-- The function is at most a constant times a power of `1 + ‖v‖²`. -/
  bound : ∃ B : ℝ, ∃ k : ℕ, ∀ v : I → ℝ, |F v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k

/-- A coordinate is of polynomial growth. -/
theorem polyGrowth_coord (u : I) : PolyGrowth (fun v : I → ℝ ↦ v u) := by
  refine ⟨(continuous_apply u).aestronglyMeasurable, 1, 1, fun v ↦ ?_⟩
  have hS : (v u) ^ 2 ≤ ∑ i, (v i) ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ (v i) ^ 2) (fun i _ ↦ sq_nonneg (v i))
      (Finset.mem_univ u)
  have h1 : |v u| ≤ 1 + (v u) ^ 2 := by
    nlinarith [sq_abs (v u), sq_nonneg (|v u| - 1), abs_nonneg (v u)]
  rw [one_mul, pow_one]
  linarith

/-- The product of two functions of polynomial growth. -/
theorem PolyGrowth.mul {F G : (I → ℝ) → ℝ} (hF : PolyGrowth F) (hG : PolyGrowth G) :
    PolyGrowth (fun v ↦ F v * G v) := by
  obtain ⟨hFm, B₁, k₁, hB₁⟩ := hF
  obtain ⟨hGm, B₂, k₂, hB₂⟩ := hG
  refine ⟨hFm.mul hGm, B₁ * B₂, k₁ + k₂, fun v ↦ ?_⟩
  have h1 : 0 ≤ B₁ := nonneg_of_polyBound hB₁
  have hS : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [abs_mul]
  calc |F v| * |G v|
      ≤ B₁ * (1 + ∑ i, (v i) ^ 2) ^ k₁ * (B₂ * (1 + ∑ i, (v i) ^ 2) ^ k₂) :=
        mul_le_mul (hB₁ v) (hB₂ v) (abs_nonneg _)
          (mul_nonneg h1 (pow_nonneg (by linarith) k₁))
    _ = B₁ * B₂ * (1 + ∑ i, (v i) ^ 2) ^ (k₁ + k₂) := by ring

/-- A finite product of functions of polynomial growth. -/
theorem PolyGrowth.finset_prod {ι : Type*} (s : Finset ι) (g : ι → (I → ℝ) → ℝ)
    (hg : ∀ b ∈ s, PolyGrowth (g b)) : PolyGrowth (fun v ↦ ∏ b ∈ s, g b v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun v : I → ℝ ↦ ∏ b ∈ (∅ : Finset ι), g b v) = fun _ ↦ 1 :=
      funext fun v ↦ Finset.prod_empty
    rw [e]
    exact ⟨aestronglyMeasurable_const, 1, 0, fun v ↦ by simp⟩
  | insert b s hb ih =>
    have h1 : PolyGrowth (g b) := hg b (Finset.mem_insert_self b s)
    have h2 : PolyGrowth (fun v ↦ ∏ x ∈ s, g x v) :=
      ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    have e : (fun v : I → ℝ ↦ ∏ x ∈ insert b s, g x v) = fun v ↦ g b v * ∏ x ∈ s, g x v :=
      funext fun v ↦ Finset.prod_insert hb
    rw [e]
    exact h1.mul h2

/-- The factor of a link is of polynomial growth. -/
theorem polyGrowth_pairFactor {F : (I → ℝ) → ℝ} {g : V → (I → ℝ) → ℝ} {b : V}
    (hF : PolyGrowth F) (hg : PolyGrowth (g b)) (u w : I) :
    PolyGrowth (pairFactor F g b u w) :=
  (hF.mul ((polyGrowth_coord u).mul (polyGrowth_coord w))).mul hg

/-- The matrices of the expansion: symmetric, with a form at least `c ‖v‖²` and entries of
    absolute value at most `Λ`. -/
structure Adm (c Λ : ℝ) (K : Matrix I I ℝ) : Prop where
  /-- The matrix is symmetric. -/
  symm : ∀ i j, K i j = K j i
  /-- The form of the matrix is at least `c ‖v‖²`. -/
  coer : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v
  /-- The entries of the matrix are at most `Λ` in absolute value. -/
  bdd : ∀ i j, |K i j| ≤ Λ

end Growth

/-! ## Section 5. The forms of the matrices of the expansion -/

section Forms

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The masked vector of the complement, on `U`. -/
theorem maskTo_compl_in (U : Finset I) (v : I → ℝ) {i : I} (hi : i ∈ U) :
    maskTo Uᶜ v i = 0 :=
  maskTo_out Uᶜ v fun h ↦ Finset.mem_compl.mp h hi

/-- The masked vector of the complement, outside `U`. -/
theorem maskTo_compl_out (U : Finset I) (v : I → ℝ) {i : I} (hi : i ∉ U) :
    maskTo Uᶜ v i = v i :=
  maskTo_in Uᶜ v (Finset.mem_compl.mpr hi)

/-- The squares of the two masked vectors add up to the squares of the vector. -/
theorem sum_sq_maskTo_add (U : Finset I) (v : I → ℝ) :
    ∑ i, (maskTo U v i) ^ 2 + ∑ i, (maskTo Uᶜ v i) ^ 2 = ∑ i, (v i) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ U
  · rw [maskTo_in U v hi, maskTo_compl_in U v hi]
    ring
  · rw [maskTo_out U v hi, maskTo_compl_out U v hi]
    ring

/-- The form of the identity matrix is `‖v‖²`. -/
theorem quadFormMat_one (v : I → ℝ) : quadFormMat (1 : Matrix I I ℝ) v = ∑ i, (v i) ^ 2 := by
  have e : (1 : Matrix I I ℝ) = Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) :=
    Matrix.diagonal_one.symm
  rw [e, quadFormMat_diagonal_const, one_mul]

/-- The form of the matrix without its entries between `U` and the complement is the form of the
    matrix at the two masked vectors. -/
theorem quadFormMat_scaleCross_zero (U : Finset I) (K : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat (scaleCross U 0 K) v =
      quadFormMat K (maskTo U v) + quadFormMat K (maskTo Uᶜ v) := by
  unfold quadFormMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · rw [scaleCross_same U 0 K ⟨fun _ ↦ hj, fun _ ↦ hi⟩, maskTo_in U v hi, maskTo_in U v hj,
        maskTo_compl_in U v hi]
      ring
    · rw [scaleCross_cross U 0 K (fun h ↦ hj (h.mp hi)), maskTo_out U v hj,
        maskTo_compl_in U v hi]
      ring
  · by_cases hj : j ∈ U
    · rw [scaleCross_cross U 0 K (fun h ↦ hi (h.mpr hj)), maskTo_out U v hi,
        maskTo_compl_in U v hj]
      ring
    · rw [scaleCross_same U 0 K ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩,
        maskTo_out U v hi, maskTo_out U v hj, maskTo_compl_out U v hi, maskTo_compl_out U v hj]
      ring

/-- The form of the matrix with its entries between `U` and the complement multiplied by `t` is
    `(1 - t)` times the form without them plus `t` times the form of the matrix. -/
theorem quadFormMat_scaleCross (U : Finset I) (t : ℝ) (K : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat (scaleCross U t K) v =
      (1 - t) * quadFormMat (scaleCross U 0 K) v + t * quadFormMat K v := by
  unfold quadFormMat
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i ∈ U ↔ j ∈ U)
  · rw [scaleCross_same U t K h, scaleCross_same U 0 K h]
    ring
  · rw [scaleCross_cross U t K h, scaleCross_cross U 0 K h]
    ring

/-- **A lower bound of the form is kept when the entries between `U` and the complement are
    taken away.** -/
theorem coercive_scaleCross_zero (U : Finset I) (K : Matrix I I ℝ) {c : ℝ}
    (hK : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v) (v : I → ℝ) :
    c * (∑ i, (v i) ^ 2) ≤ quadFormMat (scaleCross U 0 K) v := by
  rw [quadFormMat_scaleCross_zero, ← sum_sq_maskTo_add U v, mul_add]
  exact add_le_add (hK _) (hK _)

/-- **A lower bound of the form is kept when the entries between `U` and the complement are
    multiplied by a number of `[0, 1]`.** -/
theorem coercive_scaleCross (U : Finset I) (K : Matrix I I ℝ) {c t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hK : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v) (v : I → ℝ) :
    c * (∑ i, (v i) ^ 2) ≤ quadFormMat (scaleCross U t K) v := by
  rw [quadFormMat_scaleCross]
  have h0 := mul_le_mul_of_nonneg_left (coercive_scaleCross_zero U K hK v)
    (sub_nonneg.mpr ht1)
  have h1 := mul_le_mul_of_nonneg_left (hK v) ht0
  linarith

/-- The form of the matrix that is `K` on `U` and the identity outside. -/
theorem quadFormMat_pinchId (U : Finset I) (K : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat (pinchId U K) v =
      quadFormMat K (maskTo U v) + quadFormMat (1 : Matrix I I ℝ) (maskTo Uᶜ v) := by
  unfold quadFormMat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · rw [pinchId_in U K hi hj, maskTo_in U v hi, maskTo_in U v hj, maskTo_compl_in U v hi]
      ring
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [pinchId_out U K (fun h ↦ hj h.2), Matrix.one_apply_ne hij, maskTo_out U v hj,
        maskTo_compl_in U v hi]
      ring
  · by_cases hj : j ∈ U
    · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      rw [pinchId_out U K (fun h ↦ hi h.1), Matrix.one_apply_ne hij, maskTo_out U v hi,
        maskTo_compl_in U v hj]
      ring
    · rw [pinchId_out U K (fun h ↦ hi h.1), maskTo_out U v hi, maskTo_out U v hj,
        maskTo_compl_out U v hi, maskTo_compl_out U v hj]
      ring

/-- **A lower bound `c ‖v‖²` of the form, `c ≤ 1`, is kept by the matrix that is `K` on `U` and
    the identity outside.** -/
theorem coercive_pinchId (U : Finset I) (K : Matrix I I ℝ) {c : ℝ} (hc1 : c ≤ 1)
    (hK : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat K v) (v : I → ℝ) :
    c * (∑ i, (v i) ^ 2) ≤ quadFormMat (pinchId U K) v := by
  rw [quadFormMat_pinchId, quadFormMat_one, ← sum_sq_maskTo_add U v, mul_add]
  have h1 := hK (maskTo U v)
  have h2 : 0 ≤ ∑ i, (maskTo Uᶜ v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hc1 h2
  linarith

/-- The matrix with scaled entries between `U` and the complement is admitted. -/
theorem adm_scaleCross {c Λ : ℝ} {K : Matrix I I ℝ} (hK : Adm c Λ K) (U : Finset I) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Adm c Λ (scaleCross U t K) where
  symm := fun i j ↦ by
    by_cases h : (i ∈ U ↔ j ∈ U)
    · rw [scaleCross_same U t K h, scaleCross_same U t K h.symm, hK.symm i j]
    · rw [scaleCross_cross U t K h, scaleCross_cross U t K (fun h' ↦ h h'.symm), hK.symm i j]
  coer := coercive_scaleCross U K ht0 ht1 hK.coer
  bdd := fun i j ↦ by
    by_cases h : (i ∈ U ↔ j ∈ U)
    · rw [scaleCross_same U t K h]
      exact hK.bdd i j
    · rw [scaleCross_cross U t K h, abs_mul, abs_of_nonneg ht0]
      calc t * |K i j| ≤ 1 * |K i j| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
        _ = |K i j| := one_mul _
        _ ≤ Λ := hK.bdd i j

/-- The matrix that is `K` on `U` and the identity outside is admitted, for `c ≤ 1 ≤ Λ`. -/
theorem adm_pinchId {c Λ : ℝ} {K : Matrix I I ℝ} (hK : Adm c Λ K) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    (U : Finset I) : Adm c Λ (pinchId U K) where
  symm := fun i j ↦ by
    by_cases h : i ∈ U ∧ j ∈ U
    · rw [pinchId_in U K h.1 h.2, pinchId_in U K h.2 h.1, hK.symm i j]
    · rw [pinchId_out U K h, pinchId_out U K (fun h' ↦ h ⟨h'.2, h'.1⟩)]
      exact one_apply_comm i j
  coer := coercive_pinchId U K hc1 hK.coer
  bdd := fun i j ↦ by
    by_cases h : i ∈ U ∧ j ∈ U
    · rw [pinchId_in U K h.1 h.2]
      exact hK.bdd i j
    · rw [pinchId_out U K h]
      exact (abs_one_apply_le i j).trans hΛ

/-- The integral of `exp (-(1/2) ‖v‖²)` over `I → ℝ`. -/
def gaussNorm (I : Type*) [Fintype I] [DecidableEq I] : ℝ :=
  ∫ v : I → ℝ, Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) v)

/-- The normalisation is positive. -/
theorem gaussNorm_pos : 0 < gaussNorm I := by
  have hH : (1 : Matrix I I ℝ).IsHermitian := Matrix.isHermitian_one
  have hco : ∀ v : I → ℝ, (1 : ℝ) * (∑ i, (v i) ^ 2) ≤ quadFormMat (1 : Matrix I I ℝ) v :=
    fun v ↦ by rw [quadFormMat_one, one_mul]
  obtain ⟨hdet, _, hval⟩ :=
    Aperanton.DressedBlockedTheory4D.gaussian_multidim_integral_eq_det (1 : Matrix I I ℝ) hH
      one_pos hco
  have h : gaussNorm I =
      Aperanton.DressedBlockedTheory4D.multidimGaussZ (1 : Matrix I I ℝ) := rfl
  rw [h, hval]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet)

/-- **THE INTEGRAL WITHOUT THE COUPLINGS IS A PRODUCT, ON THE WHOLE SPACE.** For a matrix `K`
    with no entry between `U` and the complement, a function `F` of the coordinates of `U` and a
    function `G` of the other coordinates: the integral of `F G` against the weight of `K`, times
    the integral of `exp (-(1/2) ‖v‖²)`, is the integral of `F` against the weight of the matrix
    that is `K` on `U` and the identity outside, times the integral of `G` against the weight of
    the matrix that is `K` outside `U` and the identity on `U`. -/
theorem integral_gaussWeight_fullSpace_split (K : Matrix I I ℝ) (U : Finset I)
    (hblock : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → K i j = 0)
    (F G : (I → ℝ) → ℝ) (hF : DepOn F U) (hG : DepOn G Uᶜ) :
    (∫ v : I → ℝ, F v * G v * Real.exp (-(1 / 2) * quadFormMat K v)) * gaussNorm I =
      (∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat (pinchId U K) v)) *
        (∫ v : I → ℝ, G v * Real.exp (-(1 / 2) * quadFormMat (pinchId Uᶜ K) v)) := by
  have e1 : ∀ v : I → ℝ, (fun x : {i // i ∈ U} → ℝ ↦ F (extIn U x)) (restrictIn U v) = F v :=
    fun v ↦ depOn_extIn hF v
  have e2 : ∀ v : I → ℝ, (fun y : {i // i ∉ U} → ℝ ↦ G (extOut U y)) (restrictOut U v) = G v :=
    fun v ↦ depOn_extOut hG (fun _ hi ↦ Finset.mem_compl.mp hi) v
  have hne : ∀ i j : I, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → i ≠ j := by
    intro i j h hij
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hj (hij ▸ hi)
    · exact hi (hij.symm ▸ hj)
  have hblockP : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → pinchId U K i j = 0 := by
    intro i j h
    have hnot : ¬(i ∈ U ∧ j ∈ U) := by
      rcases h with ⟨_, hj⟩ | ⟨hi, _⟩
      · exact fun h' ↦ hj h'.2
      · exact fun h' ↦ hi h'.1
    rw [pinchId_out U K hnot, Matrix.one_apply_ne (hne i j h)]
  have hblockQ : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → pinchId Uᶜ K i j = 0 := by
    intro i j h
    have hnot : ¬(i ∈ Uᶜ ∧ j ∈ Uᶜ) := by
      rcases h with ⟨hi, _⟩ | ⟨_, hj⟩
      · exact fun h' ↦ Finset.mem_compl.mp h'.1 hi
      · exact fun h' ↦ Finset.mem_compl.mp h'.2 hj
    rw [pinchId_out Uᶜ K hnot, Matrix.one_apply_ne (hne i j h)]
  have hblock1 : ∀ i j, (i ∈ U ∧ j ∉ U) ∨ (i ∉ U ∧ j ∈ U) → (1 : Matrix I I ℝ) i j = 0 :=
    fun i j h ↦ Matrix.one_apply_ne (hne i j h)
  have hPin : (pinchId U K).submatrix (fun i : {i // i ∈ U} ↦ i.1)
      (fun i : {i // i ∈ U} ↦ i.1) =
      K.submatrix (fun i : {i // i ∈ U} ↦ i.1)
      (fun i : {i // i ∈ U} ↦ i.1) :=
    Matrix.ext fun (i j : {i // i ∈ U}) ↦ pinchId_in U K i.2 j.2
  have hPout : (pinchId U K).submatrix (fun i : {i // i ∉ U} ↦ i.1)
      (fun i : {i // i ∉ U} ↦ i.1) =
      (1 : Matrix I I ℝ).submatrix (fun i : {i // i ∉ U} ↦ i.1)
      (fun i : {i // i ∉ U} ↦ i.1) :=
    Matrix.ext fun (i _ : {i // i ∉ U}) ↦ pinchId_out U K fun h ↦ i.2 h.1
  have hQin : (pinchId Uᶜ K).submatrix (fun i : {i // i ∈ U} ↦ i.1)
      (fun i : {i // i ∈ U} ↦ i.1) =
      (1 : Matrix I I ℝ).submatrix (fun i : {i // i ∈ U} ↦ i.1)
      (fun i : {i // i ∈ U} ↦ i.1) :=
    Matrix.ext fun (i _ : {i // i ∈ U}) ↦
      pinchId_out Uᶜ K fun h ↦ Finset.mem_compl.mp h.1 i.2
  have hQout : (pinchId Uᶜ K).submatrix (fun i : {i // i ∉ U} ↦ i.1)
      (fun i : {i // i ∉ U} ↦ i.1) =
      K.submatrix (fun i : {i // i ∉ U} ↦ i.1)
      (fun i : {i // i ∉ U} ↦ i.1) :=
    Matrix.ext fun (i j : {i // i ∉ U}) ↦
      pinchId_in Uᶜ K (Finset.mem_compl.mpr i.2) (Finset.mem_compl.mpr j.2)
  have ha := integral_gaussWeight_of_block K U hblock
    (fun x : {i // i ∈ U} → ℝ ↦ F (extIn U x)) (fun y : {i // i ∉ U} → ℝ ↦ G (extOut U y))
  have hb := integral_gaussWeight_of_block (pinchId U K) U hblockP
    (fun x : {i // i ∈ U} → ℝ ↦ F (extIn U x)) (fun _ : {i // i ∉ U} → ℝ ↦ (1 : ℝ))
  have hc := integral_gaussWeight_of_block (pinchId Uᶜ K) U hblockQ
    (fun _ : {i // i ∈ U} → ℝ ↦ (1 : ℝ)) (fun y : {i // i ∉ U} → ℝ ↦ G (extOut U y))
  have hd := integral_gaussWeight_of_block (1 : Matrix I I ℝ) U hblock1
    (fun _ : {i // i ∈ U} → ℝ ↦ (1 : ℝ)) (fun _ : {i // i ∉ U} → ℝ ↦ (1 : ℝ))
  simp only [e1, e2] at ha
  simp only [e1, mul_one, one_mul, hPin, hPout] at hb
  simp only [e2, one_mul, hQin, hQout] at hc
  simp only [mul_one, one_mul] at hd
  unfold gaussNorm
  rw [ha, hb, hc, hd]
  ring

end Forms

/-! ## Section 6. The coordinates of the blocks -/

section Blocks

variable {I : Type*} [Fintype I] {V : Type*} [DecidableEq V]

/-- The coordinates of the blocks of `X`. -/
def coords (blk : I → V) (X : Finset V) : Finset I := Finset.univ.filter fun i ↦ blk i ∈ X

/-- A coordinate belongs to the blocks of `X` when its block is in `X`. -/
theorem mem_coords {blk : I → V} {X : Finset V} {i : I} : i ∈ coords blk X ↔ blk i ∈ X := by
  unfold coords
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- More blocks have more coordinates. -/
theorem coords_mono (blk : I → V) {X X' : Finset V} (h : X ⊆ X') :
    coords blk X ⊆ coords blk X' :=
  fun _ hi ↦ mem_coords.mpr (h (mem_coords.mp hi))

/-- No block has no coordinate. -/
theorem coords_empty (blk : I → V) : coords blk (∅ : Finset V) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi ↦ Finset.notMem_empty (blk i) (mem_coords.mp hi)

/-- The factors of the blocks: measurable, of polynomial growth, each a function of the
    coordinates of its block. -/
structure BlockFactors (blk : I → V) (g : V → (I → ℝ) → ℝ) : Prop where
  /-- Each factor is measurable and of polynomial growth. -/
  poly : ∀ b, PolyGrowth (g b)
  /-- Each factor is a function of the coordinates of its block. -/
  dep : ∀ b, DepOn (g b) (coords blk {b})

end Blocks

/-! ## Section 7. The activities -/

section Activities

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

/-- A sum over the coordinates outside the blocks of `X`, of a function that vanishes outside the
    blocks of `X` and `R`, is the sum over the blocks of `R` of the sums over their
    coordinates. -/
theorem sum_compl_eq_sum_blocks (blk : I → V) {X R : Finset V} (hXR : Disjoint X R)
    (f : I → ℝ) (hf : ∀ w, blk w ∉ X → blk w ∉ R → f w = 0) :
    ∑ w ∈ (coords blk X)ᶜ, f w = ∑ b ∈ R, ∑ w ∈ coords blk {b}, f w := by
  have hsub : coords blk R ⊆ (coords blk X)ᶜ := fun w hw ↦
    Finset.mem_compl.mpr fun hwX ↦
      Finset.disjoint_left.mp hXR (mem_coords.mp hwX) (mem_coords.mp hw)
  have hzero : ∀ w ∈ (coords blk X)ᶜ, w ∉ coords blk R → f w = 0 := fun w hw hwR ↦
    hf w (fun h ↦ Finset.mem_compl.mp hw (mem_coords.mpr h)) fun h ↦ hwR (mem_coords.mpr h)
  rw [← Finset.sum_subset hsub hzero,
    ← Finset.sum_fiberwise_of_maps_to (g := blk) (t := R) (fun w hw ↦ mem_coords.mp hw) f]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  rw [Finset.mem_filter, mem_coords, mem_coords, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hb, h⟩⟩

/-- The matrix on the blocks of `R` and on the blocks of `R` without `b`, at two coordinates
    outside the block `b`. -/
theorem pinchId_coords_erase (blk : I → V) (H : Matrix I I ℝ) {R : Finset V} {b : V} {i j : I}
    (hi : blk i ≠ b) (hj : blk j ≠ b) :
    pinchId (coords blk R) H i j = pinchId (coords blk (R.erase b)) H i j := by
  by_cases h : i ∈ coords blk R ∧ j ∈ coords blk R
  · rw [pinchId_in _ H h.1 h.2, pinchId_in _ H
      (mem_coords.mpr (Finset.mem_erase.mpr ⟨hi, mem_coords.mp h.1⟩))
      (mem_coords.mpr (Finset.mem_erase.mpr ⟨hj, mem_coords.mp h.2⟩))]
  · rw [pinchId_out _ H h, pinchId_out _ H fun h' ↦ h
      ⟨mem_coords.mpr (Finset.mem_of_mem_erase (mem_coords.mp h'.1)),
        mem_coords.mpr (Finset.mem_of_mem_erase (mem_coords.mp h'.2))⟩]

/-- The value at which the expansion stops at the cluster `X`: the integral of `F` against the
    weight of the matrix on the blocks of `X`, divided by the normalisation. -/
def stopVal (blk : I → V) (X : Finset V) (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) : ℝ :=
  (∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk X) K) v)) /
    gaussNorm I

/-- The partition function of the blocks of `T`. -/
def partFn (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (T : Finset V) : ℝ :=
  (∫ v : I → ℝ, (∏ b ∈ T, g b v) *
    Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v)) / gaussNorm I

/-- **THE ACTIVITY, BY RECURSION ON THE NUMBER OF BLOCKS STILL TO BE JOINED.** `act n X F K Y`:
    the cluster `X` with the factor `F` and the matrix `K` is joined to the blocks of `Y`, one
    block at a time; each link from a coordinate `u` of the cluster to a coordinate `w` of the
    new block `b` gives the factor `-K u w`, the factor `v u * v w * g b v` under the integral
    and an integral over the scale `t ∈ [0, 1]` of the entries between the cluster and the
    rest. -/
def act (blk : I → V) (g : V → (I → ℝ) → ℝ) :
    ℕ → Finset V → ((I → ℝ) → ℝ) → Matrix I I ℝ → Finset V → ℝ
  | 0, X, F, K, _ => stopVal blk X F K
  | n + 1, X, F, K, Y =>
      if Y = ∅ then stopVal blk X F K
      else ∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * ∫ t in (0 : ℝ)..1,
          act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b)

/-- The activity at the depth `0`. -/
theorem act_zero (blk : I → V) (g : V → (I → ℝ) → ℝ) (X : Finset V) (F : (I → ℝ) → ℝ)
    (K : Matrix I I ℝ) (Y : Finset V) : act blk g 0 X F K Y = stopVal blk X F K := rfl

/-- The activity at the depth `n + 1`. -/
theorem act_succ (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) (Y : Finset V) :
    act blk g (n + 1) X F K Y =
      if Y = ∅ then stopVal blk X F K
      else ∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * ∫ t in (0 : ℝ)..1,
          act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b) := rfl

/-- The activity with no block to join. -/
theorem act_succ_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V)
    (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) :
    act blk g (n + 1) X F K ∅ = stopVal blk X F K := by
  rw [act_succ]
  exact ite_eq_left rfl

/-- The activity with a block to join. -/
theorem act_succ_of_ne {blk : I → V} {g : V → (I → ℝ) → ℝ} {n : ℕ} {X : Finset V}
    {F : (I → ℝ) → ℝ} {K : Matrix I I ℝ} {Y : Finset V} (hY : Y ≠ ∅) :
    act blk g (n + 1) X F K Y =
      ∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * ∫ t in (0 : ℝ)..1,
          act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b) := by
  rw [act_succ]
  exact ite_eq_right hY

/-- The term of the links from the cluster `X` to the block `b`, followed by the blocks `Y'`. -/
def linkSum (blk : I → V) (g : V → (I → ℝ) → ℝ) (n : ℕ) (X : Finset V) (F : (I → ℝ) → ℝ)
    (K : Matrix I I ℝ) (b : V) (Y' : Finset V) : ℝ :=
  ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
    -(K u w) * ∫ t in (0 : ℝ)..1,
      act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y'

/-- The activity with a block to join, as a sum of the terms of the links. -/
theorem act_succ_of_ne_linkSum {blk : I → V} {g : V → (I → ℝ) → ℝ} {n : ℕ} {X : Finset V}
    {F : (I → ℝ) → ℝ} {K : Matrix I I ℝ} {Y : Finset V} (hY : Y ≠ ∅) :
    act blk g (n + 1) X F K Y = ∑ b ∈ Y, linkSum blk g n X F K b (Y.erase b) :=
  act_succ_of_ne hY

/-- The partition function of no block is `1`. -/
theorem partFn_empty (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) :
    partFn blk g H ∅ = 1 := by
  unfold partFn
  rw [coords_empty, pinchId_empty]
  simp only [Finset.prod_empty, one_mul]
  change gaussNorm I / gaussNorm I = 1
  exact div_self gaussNorm_pos.ne'

/-- Two matrices with the same entries on the blocks of `X` stop at the same value. -/
theorem stopVal_congr (blk : I → V) (X : Finset V) (F : (I → ℝ) → ℝ) {K K' : Matrix I I ℝ}
    (h : ∀ i j, blk i ∈ X → blk j ∈ X → K i j = K' i j) :
    stopVal blk X F K = stopVal blk X F K' := by
  unfold stopVal
  rw [pinchId_congr (coords blk X) fun i j hi hj ↦ h i j (mem_coords.mp hi) (mem_coords.mp hj)]

/-- **The size of the value at which the expansion stops**, for `F` of polynomial growth and an
    admitted matrix: a bound with no entry of the matrix in it. -/
theorem abs_stopVal_le (blk : I → V) (X : Finset V) {F : (I → ℝ) → ℝ} {B c Λ : ℝ} {k : ℕ}
    (hF : ∀ v, |F v| ≤ B * (1 + ∑ i, (v i) ^ 2) ^ k) (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    {K : Matrix I I ℝ} (hK : Adm c Λ K) :
    |stopVal blk X F K| ≤
      B * polyGaussConst c k * (∫ v : I → ℝ, Real.exp (-(c / 4) * ∑ i, (v i) ^ 2)) /
        gaussNorm I := by
  have hN : 0 < gaussNorm I := gaussNorm_pos
  unfold stopVal
  rw [abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).mpr
    (abs_integral_gaussWeight_le_of_polyBound _ F hF hc (adm_pinchId hK hc1 hΛ _).coer)

/-- The value at which the expansion stops is continuous along a continuous family of admitted
    matrices. -/
theorem continuous_stopVal_path (blk : I → V) (X : Finset V) {F : (I → ℝ) → ℝ}
    (hF : PolyGrowth F) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ)
    {γ : ℝ → Matrix I I ℝ} (hγ : Continuous γ) (hadm : ∀ t, Adm c Λ (γ t)) :
    Continuous fun t : ℝ ↦ stopVal blk X F (γ t) := by
  obtain ⟨hFm, B, k, hB⟩ := hF
  unfold stopVal
  exact (continuous_integral_gaussWeight_path (fun t : ℝ ↦ pinchId (coords blk X) (γ t))
    (continuous_pinchId_path _ hγ) F hFm hB hc
    fun t v ↦ (adm_pinchId (hadm t) hc1 hΛ _).coer v).div_const _

/-- **THE ACTIVITIES ARE BOUNDED AND CONTINUOUS.** For every depth `n`, every cluster `X`, every
    measurable `F` of polynomial growth and every set `Y` of blocks: `act n X F K Y` is bounded
    on the admitted matrices `K`, and continuous along every continuous family of admitted
    matrices. The integrals over the scale in the definition of the activity are integrals of
    continuous functions. -/
theorem act_bound_and_continuous (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) :
    ∀ (n : ℕ) (X : Finset V) (F : (I → ℝ) → ℝ) (Y : Finset V), PolyGrowth F →
      (∃ C : ℝ, ∀ K : Matrix I I ℝ, Adm c Λ K → |act blk g n X F K Y| ≤ C) ∧
      (∀ γ : ℝ → Matrix I I ℝ, Continuous γ → (∀ t, Adm c Λ (γ t)) →
        Continuous fun t : ℝ ↦ act blk g n X F (γ t) Y) := by
  intro n
  induction n with
  | zero =>
    intro X F Y hF
    obtain ⟨hFm, B, k, hB⟩ := hF
    refine ⟨⟨B * polyGaussConst c k * (∫ v : I → ℝ, Real.exp (-(c / 4) * ∑ i, (v i) ^ 2)) /
      gaussNorm I, fun K hK ↦ ?_⟩, fun γ hγ hadm ↦ ?_⟩
    · rw [act_zero]
      exact abs_stopVal_le blk X hB hc hc1 hΛ hK
    · simp only [act_zero]
      exact continuous_stopVal_path blk X ⟨hFm, B, k, hB⟩ hc hc1 hΛ hγ hadm
  | succ n ih =>
    intro X F Y hF
    by_cases hY : Y = ∅
    · subst hY
      obtain ⟨hFm, B, k, hB⟩ := hF
      refine ⟨⟨B * polyGaussConst c k *
        (∫ v : I → ℝ, Real.exp (-(c / 4) * ∑ i, (v i) ^ 2)) / gaussNorm I,
        fun K hK ↦ ?_⟩, fun γ hγ hadm ↦ ?_⟩
      · rw [act_succ_empty]
        exact abs_stopVal_le blk X hB hc hc1 hΛ hK
      · simp only [act_succ_empty]
        exact continuous_stopVal_path blk X ⟨hFm, B, k, hB⟩ hc hc1 hΛ hγ hadm
    · have IH := fun (b : V) (u w : I) ↦ ih (insert b X) (pairFactor F g b u w) (Y.erase b)
        (polyGrowth_pairFactor hF (hg.poly b) u w)
      choose Cf hCf using fun b u w ↦ (IH b u w).1
      have hcont := fun b u w ↦ (IH b u w).2
      refine ⟨⟨∑ b ∈ Y, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, Λ * Cf b u w,
        fun K hK ↦ ?_⟩, fun γ hγ hadm ↦ ?_⟩
      · rw [act_succ_of_ne hY]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
        rw [abs_mul, abs_neg]
        have h1 : |∫ t in (0 : ℝ)..1, act blk g n (insert b X) (pairFactor F g b u w)
            (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b)| ≤ Cf b u w := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := 1) (C := Cf b u w)
            (f := fun t ↦ act blk g n (insert b X) (pairFactor F g b u w)
              (scaleCross (coords blk X) (clamp01 t) K) (Y.erase b))
            (fun t _ ↦ by
              rw [Real.norm_eq_abs]
              exact hCf b u w _
                (adm_scaleCross hK _ (clamp01_nonneg t) (clamp01_le_one t)))
          have e : Cf b u w * |(1 : ℝ) - 0| = Cf b u w := by
            rw [sub_zero, abs_one, mul_one]
          rw [e, Real.norm_eq_abs] at h
          exact h
        exact mul_le_mul (hK.bdd u w) h1 (abs_nonneg _) (le_trans zero_le_one hΛ)
      · simp only [act_succ_of_ne hY]
        refine continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun u _ ↦
          continuous_finsetSum _ fun w _ ↦ ?_
        refine ((hγ.matrix_elem u w).neg).mul ?_
        refine intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ Cf b u w) ?_ ?_ ?_ ?_
        · intro t'
          exact (hcont b u w (fun s ↦ scaleCross (coords blk X) (clamp01 s) (γ t'))
            (continuous_scaleCross_path _ continuous_const continuous_clamp01)
            (fun s ↦ adm_scaleCross (hadm t') _ (clamp01_nonneg s)
              (clamp01_le_one s))).aestronglyMeasurable
        · intro t'
          refine Filter.Eventually.of_forall fun s _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact hCf b u w _
            (adm_scaleCross (hadm t') _ (clamp01_nonneg s) (clamp01_le_one s))
        · exact intervalIntegrable_const
        · refine Filter.Eventually.of_forall fun s _ ↦ ?_
          exact hcont b u w (fun t' ↦ scaleCross (coords blk X) (clamp01 s) (γ t'))
            (continuous_scaleCross_path _ hγ continuous_const)
            (fun t' ↦ adm_scaleCross (hadm t') _ (clamp01_nonneg s) (clamp01_le_one s))

/-- **The activity is a function of the entries of the matrix between the coordinates of the
    cluster and of the blocks to be joined.** -/
theorem act_congr_matrix (blk : I → V) (g : V → (I → ℝ) → ℝ) :
    ∀ (n : ℕ) (X : Finset V) (F : (I → ℝ) → ℝ) (K K' : Matrix I I ℝ) (Y : Finset V),
      (∀ i j, blk i ∈ X ∪ Y → blk j ∈ X ∪ Y → K i j = K' i j) →
      act blk g n X F K Y = act blk g n X F K' Y := by
  intro n
  induction n with
  | zero =>
    intro X F K K' Y h
    rw [act_zero, act_zero]
    exact stopVal_congr blk X F fun i j hi hj ↦
      h i j (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj)
  | succ n ih =>
    intro X F K K' Y h
    by_cases hY : Y = ∅
    · subst hY
      rw [act_succ_empty, act_succ_empty]
      exact stopVal_congr blk X F fun i j hi hj ↦
        h i j (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj)
    · rw [act_succ_of_ne hY, act_succ_of_ne hY]
      refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun w hw ↦ ?_
      have huX : blk u ∈ X := mem_coords.mp hu
      have hwb : blk w = b := Finset.mem_singleton.mp (mem_coords.mp hw)
      have hwY : blk w ∈ Y := by
        rw [hwb]
        exact hb
      have hsub : insert b X ∪ Y.erase b ⊆ X ∪ Y := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h1
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · rw [h2]
            exact Finset.mem_union_right _ hb
          · exact Finset.mem_union_left _ h2
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h1)
      rw [h u w (Finset.mem_union_left _ huX) (Finset.mem_union_right _ hwY)]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      refine ih _ _ _ _ _ fun i j hi hj ↦ ?_
      have hK := h i j (hsub hi) (hsub hj)
      by_cases hs : (i ∈ coords blk X ↔ j ∈ coords blk X)
      · rw [scaleCross_same _ _ _ hs, scaleCross_same _ _ _ hs, hK]
      · rw [scaleCross_cross _ _ _ hs, scaleCross_cross _ _ _ hs, hK]

end Activities

/-! ## Section 8. The expansion to every depth -/

section Peeling

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [DecidableEq V]

/-- With no further block, a matrix that is the identity off the cluster and has no entry from
    the cluster to the outside is the matrix on the blocks of the cluster. -/
theorem eq_pinchId_of_no_rest (blk : I → V) (H : Matrix I I ℝ) {X : Finset V}
    {K : Matrix I I ℝ} (hsym : ∀ i j, K i j = K j i)
    (hS1 : ∀ i j, blk i ∉ X → blk j ∉ X →
      K i j = pinchId (coords blk (∅ : Finset V)) H i j)
    (hS2 : ∀ i j, blk i ∈ X → blk j ∉ X → K i j = 0) :
    pinchId (coords blk X) K = K := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hi : blk i ∈ X
  · by_cases hj : blk j ∈ X
    · exact pinchId_in _ K (mem_coords.mpr hi) (mem_coords.mpr hj)
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [pinchId_out _ K (fun h ↦ hj (mem_coords.mp h.2)), Matrix.one_apply_ne hne,
        hS2 i j hi hj]
  · by_cases hj : blk j ∈ X
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      rw [pinchId_out _ K (fun h ↦ hi (mem_coords.mp h.1)), Matrix.one_apply_ne hne,
        hsym i j, hS2 j i hj hi]
    · rw [pinchId_out _ K (fun h ↦ hi (mem_coords.mp h.1)), hS1 i j hi hj]
      exact (pinchId_out _ H fun h ↦ Finset.notMem_empty _ (mem_coords.mp h.1)).symm

/-- **THE TERM WITHOUT THE COUPLINGS.** The integral against the weight of the matrix without
    its entries between the cluster and the rest, divided by the normalisation, is the value at
    which the expansion stops times the partition function of the other blocks. -/
theorem first_term_eq (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {X R : Finset V} (hXR : Disjoint X R) {F : (I → ℝ) → ℝ}
    (hFdep : DepOn F (coords blk X)) {K : Matrix I I ℝ}
    (hS1 : ∀ i j, blk i ∉ X → blk j ∉ X → K i j = pinchId (coords blk R) H i j) :
    (∫ v : I → ℝ, F v * (∏ b ∈ R, g b v) *
        Real.exp (-(1 / 2) * quadFormMat (scaleCross (coords blk X) 0 K) v)) / gaussNorm I =
      stopVal blk X F K * partFn blk g H R := by
  have hN : gaussNorm I ≠ 0 := gaussNorm_pos.ne'
  have hblock : ∀ i j, (i ∈ coords blk X ∧ j ∉ coords blk X) ∨
      (i ∉ coords blk X ∧ j ∈ coords blk X) → scaleCross (coords blk X) 0 K i j = 0 := by
    intro i j h
    have hne : ¬(i ∈ coords blk X ↔ j ∈ coords blk X) := by
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact fun h' ↦ hj (h'.mp hi)
      · exact fun h' ↦ hi (h'.mpr hj)
    rw [scaleCross_cross _ 0 K hne, zero_mul]
  have hGdep : DepOn (fun v : I → ℝ ↦ ∏ b ∈ R, g b v) (coords blk X)ᶜ :=
    DepOn.finset_prod R g fun b hb ↦ (hg.dep b).mono (by
      intro i hi
      have hib : blk i = b := Finset.mem_singleton.mp (mem_coords.mp hi)
      refine Finset.mem_compl.mpr fun hiX ↦ ?_
      refine Finset.disjoint_left.mp hXR (mem_coords.mp hiX) ?_
      rw [hib]
      exact hb)
  have hFS := integral_gaussWeight_fullSpace_split (scaleCross (coords blk X) 0 K)
    (coords blk X) hblock F (fun v ↦ ∏ b ∈ R, g b v) hFdep hGdep
  have hP1 : pinchId (coords blk X) (scaleCross (coords blk X) 0 K) =
      pinchId (coords blk X) K :=
    pinchId_congr _ fun i j hi hj ↦ scaleCross_same _ 0 K ⟨fun _ ↦ hj, fun _ ↦ hi⟩
  have hP2 : pinchId (coords blk X)ᶜ (scaleCross (coords blk X) 0 K) =
      pinchId (coords blk R) H := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i ∈ (coords blk X)ᶜ ∧ j ∈ (coords blk X)ᶜ
    · have hi : i ∉ coords blk X := Finset.mem_compl.mp hij.1
      have hj : j ∉ coords blk X := Finset.mem_compl.mp hij.2
      rw [pinchId_in _ _ hij.1 hij.2,
        scaleCross_same _ 0 K ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩]
      exact hS1 i j (fun h ↦ hi (mem_coords.mpr h)) (fun h ↦ hj (mem_coords.mpr h))
    · rw [pinchId_out _ _ hij]
      refine (pinchId_out _ H fun h ↦ hij ⟨?_, ?_⟩).symm
      · exact Finset.mem_compl.mpr fun hiX ↦
          Finset.disjoint_left.mp hXR (mem_coords.mp hiX) (mem_coords.mp h.1)
      · exact Finset.mem_compl.mpr fun hjX ↦
          Finset.disjoint_left.mp hXR (mem_coords.mp hjX) (mem_coords.mp h.2)
  rw [hP1, hP2] at hFS
  unfold stopVal partFn
  rw [div_mul_div_comm, div_eq_div_iff hN (mul_ne_zero hN hN)]
  linear_combination (gaussNorm I) * hFS

/-- The term of the coupled pairs at the form `M`, divided by the normalisation. -/
def pairInt (blk : I → V) (g : V → (I → ℝ) → ℝ) (X R : Finset V) (F : (I → ℝ) → ℝ)
    (K M : Matrix I I ℝ) : ℝ :=
  (∫ v : I → ℝ, F v * (∏ b ∈ R, g b v) *
    (-(∑ u ∈ coords blk X, ∑ w ∈ (coords blk X)ᶜ,
      v u * (K - scaleCross (coords blk X) 0 K) u w * v w)) *
    Real.exp (-(1 / 2) * quadFormMat M v)) / gaussNorm I

/-- **THE TERM OF THE COUPLED PAIRS, LINK BY LINK.** The term of the coupled pairs is the sum,
    over the blocks `b` of the rest and the links from a coordinate `u` of the cluster to a
    coordinate `w` of `b`, of `-K u w` times the integral with the factor of the link, in which
    `b` has joined the cluster. -/
theorem pair_term_expand (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    {X R : Finset V} (hXR : Disjoint X R) {F : (I → ℝ) → ℝ} (hF : PolyGrowth F)
    {K : Matrix I I ℝ}
    (hS2 : ∀ i j, blk i ∈ X → blk j ∉ X → blk j ∉ R → K i j = 0)
    {M : Matrix I I ℝ} {c : ℝ} (hc : 0 < c)
    (hM : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ quadFormMat M v) :
    pairInt blk g X R F K M =
      ∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * ((∫ v : I → ℝ, pairFactor F g b u w v * (∏ b' ∈ R.erase b, g b' v) *
          Real.exp (-(1 / 2) * quadFormMat M v)) / gaussNorm I) := by
  have hpt : ∀ v : I → ℝ,
      F v * (∏ b ∈ R, g b v) *
        (-(∑ u ∈ coords blk X, ∑ w ∈ (coords blk X)ᶜ,
          v u * (K - scaleCross (coords blk X) 0 K) u w * v w)) *
        Real.exp (-(1 / 2) * quadFormMat M v) =
      ∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * (pairFactor F g b u w v * (∏ b' ∈ R.erase b, g b' v) *
          Real.exp (-(1 / 2) * quadFormMat M v)) := by
    intro v
    have hinner : ∀ u ∈ coords blk X,
        ∑ w ∈ (coords blk X)ᶜ, v u * (K - scaleCross (coords blk X) 0 K) u w * v w =
          ∑ b ∈ R, ∑ w ∈ coords blk {b}, v u * K u w * v w := by
      intro u hu
      have e1 : ∑ w ∈ (coords blk X)ᶜ, v u * (K - scaleCross (coords blk X) 0 K) u w * v w =
          ∑ w ∈ (coords blk X)ᶜ, v u * K u w * v w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw' : w ∉ coords blk X := Finset.mem_compl.mp hw
        rw [Matrix.sub_apply, scaleCross_cross _ 0 K (fun h ↦ hw' (h.mp hu)), zero_mul,
          sub_zero]
      rw [e1]
      refine sum_compl_eq_sum_blocks blk hXR (fun w ↦ v u * K u w * v w) fun w hwX hwR ↦ ?_
      rw [hS2 u w (mem_coords.mp hu) hwX hwR, mul_zero, zero_mul]
    have hcross : ∑ u ∈ coords blk X, ∑ w ∈ (coords blk X)ᶜ,
        v u * (K - scaleCross (coords blk X) 0 K) u w * v w =
          ∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, v u * K u w * v w :=
      (Finset.sum_congr rfl hinner).trans Finset.sum_comm
    have hb : ∀ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
        -(K u w) * (pairFactor F g b u w v * (∏ b' ∈ R.erase b, g b' v) *
          Real.exp (-(1 / 2) * quadFormMat M v)) =
        F v * (∏ b' ∈ R, g b' v) * Real.exp (-(1 / 2) * quadFormMat M v) *
          (-(∑ u ∈ coords blk X, ∑ w ∈ coords blk {b}, v u * K u w * v w)) := by
      intro b hb
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_prod_erase R (fun b' ↦ g b' v) hb]
      unfold pairFactor
      ring
    rw [hcross, Finset.sum_congr rfl hb, ← Finset.mul_sum, Finset.sum_neg_distrib]
    ring
  have hterm : ∀ (b : V) (u w : I), Integrable (fun v : I → ℝ ↦
      -(K u w) * (pairFactor F g b u w v * (∏ b' ∈ R.erase b, g b' v) *
        Real.exp (-(1 / 2) * quadFormMat M v))) := by
    intro b u w
    obtain ⟨hm, B, k, hB⟩ := (polyGrowth_pairFactor hF (hg.poly b) u w).mul
      (PolyGrowth.finset_prod (R.erase b) g fun b' _ ↦ hg.poly b')
    exact (integrable_gaussWeight_of_polyBound M _ hm hB hc hM).const_mul _
  unfold pairInt
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun w _ ↦ hterm b u w, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun w _ ↦ hterm b u w,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ fun w _ ↦ hterm b u w, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_const_mul, mul_div_assoc]

/-- The sum of the terms of the links at the scale `t`. -/
def linkSumAt (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (n : ℕ)
    (X R : Finset V) (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ) (t : ℝ) : ℝ :=
  ∑ b ∈ R, ∑ u ∈ coords blk X, ∑ w ∈ coords blk {b},
    -(K u w) * ∑ Y' ∈ (R.erase b).powerset,
      act blk g n (insert b X) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) Y' *
      partFn blk g H ((R.erase b) \ Y')

/-- **THE EXPANSION IN THE COUPLINGS TO EVERY DEPTH.** For every `n`, every cluster `X`, every
    set `R` of at most `n` further blocks disjoint from `X`, every measurable `F` of polynomial
    growth that is a function of the coordinates of `X`, and every admitted matrix `K` that is
    the matrix of `H` on the blocks of `R` off the coordinates of `X` and has no entry from `X`
    to the blocks outside `X` and `R`: the integral of `F ∏ b ∈ R, g b` against the weight of
    `K`, divided by the normalisation, is the sum over the subsets `Y` of `R` of the activity of
    the cluster joined to the blocks of `Y`, times the partition function of the blocks of `R`
    outside `Y`. -/
theorem peeling_identity (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) :
    ∀ (n : ℕ) (X R : Finset V) (F : (I → ℝ) → ℝ) (K : Matrix I I ℝ),
      R.card ≤ n → Disjoint X R → PolyGrowth F → DepOn F (coords blk X) → Adm c Λ K →
      (∀ i j, blk i ∉ X → blk j ∉ X → K i j = pinchId (coords blk R) H i j) →
      (∀ i j, blk i ∈ X → blk j ∉ X → blk j ∉ R → K i j = 0) →
      (∫ v : I → ℝ, F v * (∏ b ∈ R, g b v) * Real.exp (-(1 / 2) * quadFormMat K v)) /
          gaussNorm I =
        ∑ Y ∈ R.powerset, act blk g n X F K Y * partFn blk g H (R \ Y) := by
  intro n
  induction n with
  | zero =>
    intro X R F K hRn _ _ _ hK hS1 hS2
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hRn)
    subst hR
    have hKeq := eq_pinchId_of_no_rest blk H hK.symm hS1
      fun i j hi hj ↦ hS2 i j hi hj (Finset.notMem_empty _)
    rw [Finset.powerset_empty, Finset.sum_singleton, act_zero, Finset.sdiff_empty,
      partFn_empty, mul_one]
    unfold stopVal
    rw [hKeq]
    simp only [Finset.prod_empty, mul_one]
  | succ n ih =>
    intro X R F K hRn hXR hF hFdep hK hS1 hS2
    obtain ⟨hGm, B, k, hB⟩ := hF.mul (PolyGrowth.finset_prod R g fun b _ ↦ hg.poly b)
    have hΔsame : ∀ i j, (i ∈ coords blk X ↔ j ∈ coords blk X) →
        (K - scaleCross (coords blk X) 0 K) i j = 0 := fun i j h ↦ by
      rw [Matrix.sub_apply, scaleCross_same _ 0 K h, sub_self]
    have hΔcross : ∀ i j, ¬(i ∈ coords blk X ↔ j ∈ coords blk X) →
        (K - scaleCross (coords blk X) 0 K) i j = K i j := fun i j h ↦ by
      rw [Matrix.sub_apply, scaleCross_cross _ 0 K h, zero_mul, sub_zero]
    have hK0 := adm_scaleCross hK (coords blk X) (le_refl (0 : ℝ)) zero_le_one
    have hΔsymm : ∀ i j, (K - scaleCross (coords blk X) 0 K) i j =
        (K - scaleCross (coords blk X) 0 K) j i := fun i j ↦ by
      rw [Matrix.sub_apply, Matrix.sub_apply, hK.symm i j, hK0.symm i j]
    have hΔsupp : ∀ i j, (K - scaleCross (coords blk X) 0 K) i j ≠ 0 →
        (i ∈ coords blk X ∧ j ∈ (coords blk X)ᶜ) ∨
          (i ∈ (coords blk X)ᶜ ∧ j ∈ coords blk X) := by
      intro i j hne
      by_cases hi : i ∈ coords blk X
      · by_cases hj : j ∈ coords blk X
        · exact absurd (hΔsame i j ⟨fun _ ↦ hj, fun _ ↦ hi⟩) hne
        · exact Or.inl ⟨hi, Finset.mem_compl.mpr hj⟩
      · by_cases hj : j ∈ coords blk X
        · exact Or.inr ⟨Finset.mem_compl.mpr hi, hj⟩
        · exact absurd (hΔsame i j ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩) hne
    have hsum : scaleCross (coords blk X) 0 K + (K - scaleCross (coords blk X) 0 K) = K :=
      add_sub_cancel _ _
    have hline : ∀ t : ℝ,
        scaleCross (coords blk X) 0 K + t • (K - scaleCross (coords blk X) 0 K) =
          scaleCross (coords blk X) t K := by
      intro t
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : (i ∈ coords blk X ↔ j ∈ coords blk X)
      · rw [hΔsame i j h, scaleCross_same _ 0 K h, scaleCross_same _ t K h, mul_zero,
          add_zero]
      · rw [hΔcross i j h, scaleCross_cross _ 0 K h, scaleCross_cross _ t K h, zero_mul,
          zero_add]
    have hftc := integral_gaussWeight_line_ftc_cross_poly (scaleCross (coords blk X) 0 K)
      (K - scaleCross (coords blk X) 0 K) (coords blk X) (coords blk X)ᶜ
      disjoint_compl_right hΔsymm hΔsupp (fun v : I → ℝ ↦ F v * ∏ b ∈ R, g b v) hGm hB hc
      hK0.coer (by
        rw [hsum]
        exact hK.coer)
    rw [hsum] at hftc
    simp only [hline] at hftc
    have hftc' : (∫ v : I → ℝ, F v * (∏ b ∈ R, g b v) *
        Real.exp (-(1 / 2) * quadFormMat K v)) / gaussNorm I =
        (∫ v : I → ℝ, F v * (∏ b ∈ R, g b v) *
          Real.exp (-(1 / 2) * quadFormMat (scaleCross (coords blk X) 0 K) v)) /
            gaussNorm I +
          ∫ t in (0 : ℝ)..1, pairInt blk g X R F K (scaleCross (coords blk X) t K) := by
      rw [hftc, add_div, ← intervalIntegral.integral_div]
      rfl
    have ha : ∀ (b : V) (u w : I) (Y' : Finset V), Continuous fun t : ℝ ↦
        act blk g n (insert b X) (pairFactor F g b u w)
          (scaleCross (coords blk X) (clamp01 t) K) Y' := fun b u w Y' ↦
      (act_bound_and_continuous blk g hg hc hc1 hΛ n (insert b X) (pairFactor F g b u w) Y'
        (polyGrowth_pairFactor hF (hg.poly b) u w)).2
        (fun t ↦ scaleCross (coords blk X) (clamp01 t) K)
        (continuous_scaleCross_path _ continuous_const continuous_clamp01)
        (fun t ↦ adm_scaleCross hK _ (clamp01_nonneg t) (clamp01_le_one t))
    have hinner : ∀ t : ℝ,
        pairInt blk g X R F K (scaleCross (coords blk X) (clamp01 t) K) =
          linkSumAt blk g H n X R F K t := by
      intro t
      have hKt := adm_scaleCross hK (coords blk X) (clamp01_nonneg t) (clamp01_le_one t)
      rw [pair_term_expand blk g hg hXR hF hS2 hc hKt.coer]
      unfold linkSumAt
      refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun u hu ↦
        Finset.sum_congr rfl fun w hw ↦ ?_
      have huX : blk u ∈ X := mem_coords.mp hu
      have hwb : blk w = b := Finset.mem_singleton.mp (mem_coords.mp hw)
      have hbX : b ∉ X := fun h ↦ Finset.disjoint_left.mp hXR h hb
      congr 1
      refine ih (insert b X) (R.erase b) (pairFactor F g b u w)
        (scaleCross (coords blk X) (clamp01 t) K) ?_ ?_
        (polyGrowth_pairFactor hF (hg.poly b) u w) ?_ hKt ?_ ?_
      · rw [Finset.card_erase_of_mem hb]
        omega
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rcases Finset.mem_insert.mp hx with hxb | hxX
        · rw [hxb] at hx'
          exact Finset.notMem_erase b R hx'
        · exact Finset.disjoint_left.mp hXR hxX (Finset.mem_of_mem_erase hx')
      · refine depOn_pairFactor (hFdep.mono (coords_mono blk (Finset.subset_insert b X)))
          (mem_coords.mpr (Finset.mem_insert_of_mem huX)) (mem_coords.mpr ?_)
          ((hg.dep b).mono (coords_mono blk
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b X))))
        rw [hwb]
        exact Finset.mem_insert_self b X
      · intro i j hi hj
        have hiX : blk i ∉ X := fun h ↦ hi (Finset.mem_insert_of_mem h)
        have hjX : blk j ∉ X := fun h ↦ hj (Finset.mem_insert_of_mem h)
        have hib : blk i ≠ b := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl h))
        have hjb : blk j ≠ b := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
        rw [scaleCross_same _ _ K ⟨fun h ↦ absurd (mem_coords.mp h) hiX,
          fun h ↦ absurd (mem_coords.mp h) hjX⟩, hS1 i j hiX hjX]
        exact pinchId_coords_erase blk H hib hjb
      · intro i j hi hj hjR
        have hjX : blk j ∉ X := fun h ↦ hj (Finset.mem_insert_of_mem h)
        have hjb : blk j ≠ b := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
        have hjR' : blk j ∉ R := fun h ↦ hjR (Finset.mem_erase.mpr ⟨hjb, h⟩)
        rcases Finset.mem_insert.mp hi with hib | hiX
        · have hiX : blk i ∉ X := by
            rw [hib]
            exact hbX
          have hij : i ≠ j := fun h ↦ hjb (h ▸ hib)
          rw [scaleCross_same _ _ K ⟨fun h ↦ absurd (mem_coords.mp h) hiX,
            fun h ↦ absurd (mem_coords.mp h) hjX⟩, hS1 i j hiX hjX,
            pinchId_out _ H (fun h ↦ hjR' (mem_coords.mp h.2)), Matrix.one_apply_ne hij]
        · rw [scaleCross_cross _ _ K
            (fun h ↦ hjX (mem_coords.mp (h.mp (mem_coords.mpr hiX)))),
            hS2 i j hiX hjX hjR', mul_zero]
    have h2 : (∫ t in (0 : ℝ)..1, pairInt blk g X R F K (scaleCross (coords blk X) t K)) =
        ∫ t in (0 : ℝ)..1, linkSumAt blk g H n X R F K t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [← hinner t, clamp01_of_mem ht.1 ht.2]
    have h3 : (∫ t in (0 : ℝ)..1, linkSumAt blk g H n X R F K t) =
        ∑ b ∈ R, ∑ Y' ∈ (R.erase b).powerset,
          linkSum blk g n X F K b Y' * partFn blk g H ((R.erase b) \ Y') := by
      have e := intervalIntegral_triple_sum R (coords blk X) (fun b ↦ coords blk {b})
        (fun b ↦ (R.erase b).powerset) (fun u w ↦ -(K u w))
        (fun b u w Y' t ↦ act blk g n (insert b X) (pairFactor F g b u w)
          (scaleCross (coords blk X) (clamp01 t) K) Y')
        (fun b Y' ↦ partFn blk g H ((R.erase b) \ Y')) ha
      refine e.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
      exact triple_sum_reorder (coords blk X) (coords blk {b}) ((R.erase b).powerset)
        (fun u w ↦ -(K u w))
        (fun u w Y' ↦ ∫ t in (0 : ℝ)..1, act blk g n (insert b X) (pairFactor F g b u w)
          (scaleCross (coords blk X) (clamp01 t) K) Y')
        (fun Y' ↦ partFn blk g H ((R.erase b) \ Y'))
    have hRHS : ∑ Y ∈ R.powerset, act blk g (n + 1) X F K Y * partFn blk g H (R \ Y) =
        stopVal blk X F K * partFn blk g H R +
          ∑ Y ∈ R.powerset, ∑ b ∈ Y,
            linkSum blk g n X F K b (Y.erase b) * partFn blk g H (R \ Y) := by
      have hY : ∀ Y ∈ R.powerset, act blk g (n + 1) X F K Y * partFn blk g H (R \ Y) =
          (if Y = ∅ then stopVal blk X F K * partFn blk g H R else 0) +
            ∑ b ∈ Y, linkSum blk g n X F K b (Y.erase b) * partFn blk g H (R \ Y) := by
        intro Y _
        by_cases hY : Y = ∅
        · subst hY
          rw [act_succ_empty, Finset.sdiff_empty, ite_eq_left (rfl : (∅ : Finset V) = ∅),
            Finset.sum_empty, add_zero]
        · rw [act_succ_of_ne_linkSum hY, ite_eq_right hY, zero_add, Finset.sum_mul]
      rw [Finset.sum_congr rfl hY, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.empty_mem_powerset R)]
    rw [hftc', first_term_eq blk g hg H hXR hFdep hS1, h2, h3, hRHS,
      sum_erase_powerset_eq R fun b Y' ↦
        linkSum blk g n X F K b Y' * partFn blk g H ((R.erase b) \ Y')]
    congr 1
    refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [erase_sdiff_erase_of_mem R hb]

end Peeling

/-! ## Section 9. The partition function as a sum over the partitions -/

section Partitions

variable {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [LinearOrder V] [Fintype V]

/-- **THE ACTIVITY OF A CLUSTER**: the least block of the cluster with its own factor, joined to
    the other blocks of the cluster, with the matrix of `H` on the blocks of the cluster. -/
def polymerAct (blk : I → V) (g : V → (I → ℝ) → ℝ) (H : Matrix I I ℝ) (X : Finset V) : ℝ :=
  if hX : X.Nonempty then
    act blk g (Fintype.card V) {X.min' hX} (g (X.min' hX)) (pinchId (coords blk X) H)
      (X.erase (X.min' hX))
  else 0

/-- **THE PARTITION FUNCTION FROM ITS LEAST BLOCK.** For a set `T` of blocks and its least block
    `v₀`: the partition function of `T` is the sum, over the clusters `X ⊆ T` that hold `v₀`, of
    the activity of `X` times the partition function of the blocks of `T` outside `X`. -/
theorem partFn_peel_at (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hH : Adm c Λ H)
    {T : Finset V} {v₀ : V} (hv₀T : v₀ ∈ T) (hmin : ∀ x ∈ T, v₀ ≤ x) :
    partFn blk g H T =
      ∑ X ∈ T.powerset.filter (fun X ↦ v₀ ∈ X),
        polymerAct blk g H X * partFn blk g H (T \ X) := by
  have hdisj : Disjoint ({v₀} : Finset V) (T.erase v₀) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v₀ T)
  have hs1 : ∀ i j, blk i ∉ ({v₀} : Finset V) → blk j ∉ ({v₀} : Finset V) →
      pinchId (coords blk T) H i j = pinchId (coords blk (T.erase v₀)) H i j :=
    fun i j hi hj ↦ pinchId_coords_erase blk H (fun h ↦ hi (Finset.mem_singleton.mpr h))
      (fun h ↦ hj (Finset.mem_singleton.mpr h))
  have hs2 : ∀ i j, blk i ∈ ({v₀} : Finset V) → blk j ∉ ({v₀} : Finset V) →
      blk j ∉ T.erase v₀ → pinchId (coords blk T) H i j = 0 := by
    intro i j hi hj hjR
    have hiv : blk i = v₀ := Finset.mem_singleton.mp hi
    have hjv : blk j ≠ v₀ := fun h ↦ hj (Finset.mem_singleton.mpr h)
    have hjT : blk j ∉ T := fun h ↦ hjR (Finset.mem_erase.mpr ⟨hjv, h⟩)
    have hij : i ≠ j := fun h ↦ hjv (h ▸ hiv)
    rw [pinchId_out _ H (fun h ↦ hjT (mem_coords.mp h.2)), Matrix.one_apply_ne hij]
  have hPI := peeling_identity blk g hg H hc hc1 hΛ (Fintype.card V) {v₀} (T.erase v₀)
    (g v₀) (pinchId (coords blk T) H) (Finset.card_le_univ _) hdisj (hg.poly v₀)
    (hg.dep v₀) (adm_pinchId hH hc1 hΛ _) hs1 hs2
  have hL : partFn blk g H T =
      (∫ v : I → ℝ, g v₀ v * (∏ b ∈ T.erase v₀, g b v) *
        Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v)) / gaussNorm I := by
    unfold partFn
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change (∏ b ∈ T, g b v) * Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v) =
      g v₀ v * (∏ b ∈ T.erase v₀, g b v) *
        Real.exp (-(1 / 2) * quadFormMat (pinchId (coords blk T) H) v)
    rw [Finset.mul_prod_erase T (fun b ↦ g b v) hv₀T]
  rw [hL, hPI, sum_powerset_erase_eq T hv₀T fun Y ↦
    act blk g (Fintype.card V) {v₀} (g v₀) (pinchId (coords blk T) H) Y *
      partFn blk g H ((T.erase v₀) \ Y)]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXT : X ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  have hv₀X : v₀ ∈ X := (Finset.mem_filter.mp hX).2
  have hXne : X.Nonempty := ⟨v₀, hv₀X⟩
  have hmin' : X.min' hXne = v₀ :=
    le_antisymm (Finset.min'_le X v₀ hv₀X) (hmin _ (hXT (Finset.min'_mem X hXne)))
  have hsub : ∀ x, x ∈ ({v₀} : Finset V) ∪ X.erase v₀ → x ∈ X := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rw [Finset.mem_singleton.mp h]
      exact hv₀X
    · exact Finset.mem_of_mem_erase h
  have hact : polymerAct blk g H X =
      act blk g (Fintype.card V) {v₀} (g v₀) (pinchId (coords blk T) H) (X.erase v₀) := by
    unfold polymerAct
    rw [dite_eq_left hXne, hmin']
    refine act_congr_matrix blk g _ _ _ _ _ _ fun i j hi hj ↦ ?_
    rw [pinchId_in _ H (mem_coords.mpr (hsub _ hi)) (mem_coords.mpr (hsub _ hj)),
      pinchId_in _ H (mem_coords.mpr (hXT (hsub _ hi))) (mem_coords.mpr (hXT (hsub _ hj)))]
  rw [hact, erase_sdiff_erase_of_mem T hv₀X]

/-- The activity of a single block is its partition function. -/
theorem polymerAct_singleton (blk : I → V) (g : V → (I → ℝ) → ℝ) (hg : BlockFactors blk g)
    (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΛ : 1 ≤ Λ) (hH : Adm c Λ H)
    (b : V) : polymerAct blk g H {b} = partFn blk g H {b} := by
  have h := partFn_peel_at blk g hg H hc hc1 hΛ hH (Finset.mem_singleton_self b)
    (fun x hx ↦ (Finset.mem_singleton.mp hx).ge)
  have hset : ({b} : Finset V).powerset.filter (fun X ↦ b ∈ X) = {{b}} := by
    ext X
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hb⟩
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hb)
    · rintro rfl
      exact ⟨Finset.Subset.refl _, Finset.mem_singleton_self b⟩
  rw [hset, Finset.sum_singleton, Finset.sdiff_self, partFn_empty, mul_one] at h
  exact h.symm

/-- **THE PARTITION FUNCTION AS A SUM OVER THE PARTITIONS, AND AS A SUM OVER THE FAMILIES OF
    DISJOINT CLUSTERS.** Let `g` be the factors of the blocks and `H` an admitted matrix,
    `0 < c ≤ 1 ≤ Λ`, and let the partition function of every single block of `S` be positive.
    Then the partition function of `S` is the sum, over the partitions of `S`, of the products
    of the activities of the parts; and the partition function of `S` divided by the product of
    the partition functions of its blocks is the sum, over the families of disjoint clusters of
    at least two blocks, of the products of the activities divided by the partition functions of
    the blocks of the clusters. The activities are the iterated integrals of `act`. -/
theorem partFn_cluster_expansion (blk : I → V) (g : V → (I → ℝ) → ℝ)
    (hg : BlockFactors blk g) (H : Matrix I I ℝ) {c Λ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hΛ : 1 ≤ Λ) (hH : Adm c Λ H) (S : Finset V)
    (hpos : ∀ b ∈ S, 0 < partFn blk g H {b}) :
    partFn blk g H S = (∑ Pt ∈ bkarPartitions S, ∏ X ∈ Pt, polymerAct blk g H X) ∧
    partFn blk g H S / (∏ b ∈ S, partFn blk g H {b}) =
      ∑ Γ ∈ bkarHardCoreConfigs S,
        ∏ X ∈ Γ, (polymerAct blk g H X / ∏ b ∈ X, partFn blk g H {b}) :=
  bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum (partFn blk g H)
    (polymerAct blk g H) (fun b ↦ partFn blk g H {b}) S (partFn_empty blk g H)
    (fun T _ hT ↦ ⟨T.min' hT, Finset.min'_mem T hT,
      partFn_peel_at blk g hg H hc hc1 hΛ hH (Finset.min'_mem T hT)
        fun x hx ↦ Finset.min'_le T x hx⟩)
    (fun b _ ↦ polymerAct_singleton blk g hg H hc hc1 hΛ hH b) hpos

end Partitions

end

end Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
