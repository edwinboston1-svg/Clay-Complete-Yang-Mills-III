/-
  Aperanton.SeparatedTensorsOfTheOutsideStatementAreFlatAtCollisions4D
  The tensor of a separated family of tests is flat at collisions in the sense of the outside
  statement, so every Euclidean clause of the outside statement speaks about it.
-/
import Aperanton.OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Separated tensors of the outside statement are flat at collisions

## What it binds
The definitions of the outside statement of root 1269: `Separated`, `WilsonOS.tensor`,
`WilsonOS.partialDeriv`, `WilsonOS.seminorm`, `WilsonOS.FlatOutside`, `WilsonOS.Flat`,
`WilsonOS.PositiveTime`, `WilsonOS.EuclideanAxioms`.

## What it proves
* `SF1` (`good_partialDeriv`): a smooth test with support in a closed set keeps both properties
  under every partial derivative of the outside statement (a fold of line derivatives).
* `SF2` (`flatOutside_tensor`): for a separated family `f` and a set `U` of configurations that
  contains the product of the supports of the `f i`: the tensor of `f` is smooth, every Schwartz
  seminorm of the outside statement is finite on it, and every partial derivative of it vanishes
  outside `U`.
* `SF3` (`flat_tensor_of_separated`): the tensor of a separated family is `Flat`.
  `SF4` (`positiveTime_tensor`): if moreover every `f i` is carried by `0 < x 3`, the tensor is
  `PositiveTime`.
* `SF5` (`growth_on_separated`, `permutation_on_separated`, `euclidean_on_separated`): the
  clauses `growth`, `permutation` and `euclidean` of `EuclideanAxioms` read on separated
  tensors.

## Its use
The outside statement gives the limit as lattice limits on separated tensors only, and gives its
linearity, its bound by a Schwartz seminorm, its invariance and its reflection positivity on
tests flat at collisions.  `SF3` puts the first class inside the second.

## From which hypotheses
None beyond the ones each statement names.
-/

namespace Aperanton.OutsideFlat

open Filter Topology Set
open scoped ContDiff ENNReal
open YangMills

noncomputable section

variable {n : ℕ}

/-- A line derivative keeps smoothness and a closed set that carries the support. -/
theorem good_lineDeriv {K : Set (WilsonOS.Config n)} (hK : IsClosed K) {u : WilsonOS.Test n}
    (v : WilsonOS.Config n) (hu : ContDiff ℝ ∞ u ∧ tsupport u ⊆ K) :
    ContDiff ℝ ∞ (fun x => lineDeriv ℝ u x v) ∧ tsupport (fun x => lineDeriv ℝ u x v) ⊆ K := by
  have hdiff : Differentiable ℝ u := hu.1.differentiable (by simp)
  have heq : (fun x => lineDeriv ℝ u x v) = fun x => fderiv ℝ u x v := by
    funext x
    exact (hdiff x).lineDeriv_eq_fderiv
  rw [heq]
  constructor
  · exact (hu.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · refine closure_minimal (fun x hx => ?_) hK
    apply hu.2
    apply tsupport_fderiv_subset ℝ
    apply subset_tsupport
    intro h0
    apply hx
    change fderiv ℝ u x v = 0
    rw [h0]
    rfl

/-- **`SF1`.** Every partial derivative of the outside statement keeps smoothness and a closed
set that carries the support. -/
theorem good_partialDeriv {K : Set (WilsonOS.Config n)} (hK : IsClosed K) (α : WilsonOS.Index n)
    {f : WilsonOS.Test n} (hf : ContDiff ℝ ∞ f ∧ tsupport f ⊆ K) :
    ContDiff ℝ ∞ (WilsonOS.partialDeriv α f) ∧ tsupport (WilsonOS.partialDeriv α f) ⊆ K := by
  have hiter : ∀ (v : WilsonOS.Config n) (k : ℕ) (g : WilsonOS.Test n),
      (ContDiff ℝ ∞ g ∧ tsupport g ⊆ K) →
      (ContDiff ℝ ∞ ((fun (u : WilsonOS.Test n) x => lineDeriv ℝ u x v)^[k] g) ∧
        tsupport ((fun (u : WilsonOS.Test n) x => lineDeriv ℝ u x v)^[k] g) ⊆ K) := by
    intro v k
    induction k with
    | zero =>
      intro g hg
      exact hg
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact good_lineDeriv hK v (ih g hg)
  have hfold : ∀ {β : Type} (l : List β) (op : β → WilsonOS.Test n → WilsonOS.Test n),
      (∀ b g, (ContDiff ℝ ∞ g ∧ tsupport g ⊆ K) → (ContDiff ℝ ∞ (op b g) ∧ tsupport (op b g) ⊆ K)) →
      ∀ g, (ContDiff ℝ ∞ g ∧ tsupport g ⊆ K) →
        (ContDiff ℝ ∞ (l.foldr op g) ∧ tsupport (l.foldr op g) ⊆ K) := by
    intro β l op hop g hg
    induction l with
    | nil => exact hg
    | cons b l ih => exact hop b _ ih
  unfold WilsonOS.partialDeriv
  exact hfold _ _ (fun i h hh => hfold _ _ (fun μ g hg => hiter _ _ g hg) h hh) f hf

/-- The product of the supports of a family. -/
def supportBox (f : Fin n → Wilson.Point → ℝ) : Set (WilsonOS.Config n) :=
  Set.pi Set.univ fun i => tsupport (f i)

theorem isCompact_supportBox {f : Fin n → Wilson.Point → ℝ} (hf : Wilson.Separated f) :
    IsCompact (supportBox f) :=
  isCompact_univ_pi fun i => (hf.1 i).2

theorem contDiff_tensor {f : Fin n → Wilson.Point → ℝ} (hf : Wilson.Separated f) :
    ContDiff ℝ ∞ (WilsonOS.tensor f) := by
  unfold WilsonOS.tensor
  refine contDiff_prod fun i _ => ?_
  exact Complex.ofRealCLM.contDiff.comp
    ((hf.1 i).1.comp (contDiff_apply ℝ (fun _ : Fin n => WilsonOS.Point) i))

theorem tsupport_tensor_subset (f : Fin n → Wilson.Point → ℝ)
    (hclosed : IsClosed (supportBox f)) : tsupport (WilsonOS.tensor f) ⊆ supportBox f := by
  refine closure_minimal (fun x hx => ?_) hclosed
  intro i _
  apply subset_tsupport
  intro h0
  apply hx
  unfold WilsonOS.tensor
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; rfl)

/-- The multi-indices of total order at most `k` are finitely many. -/
theorem finite_index_le (n k : ℕ) :
    {α : WilsonOS.Index n | (∑ i, ∑ μ, α i μ) ≤ k}.Finite := by
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin 4 =>
      Finset.range (k + 1)).finite_toSet fun α hα => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  intro i μ
  have h1 : α i μ ≤ ∑ ν, α i ν := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ μ)
  have h2 : (∑ ν, α i ν) ≤ ∑ j, ∑ ν, α j ν :=
    Finset.single_le_sum (f := fun j => ∑ ν, α j ν) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h3 : (∑ j, ∑ ν, α j ν) ≤ k := hα
  omega

/-- **`SF2`.** The tensor of a separated family is flat outside every set that contains the
product of the supports. -/
theorem flatOutside_tensor {f : Fin n → Wilson.Point → ℝ} (hf : Wilson.Separated f)
    (U : Set (WilsonOS.Config n)) (hU : supportBox f ⊆ U) :
    WilsonOS.FlatOutside U (WilsonOS.tensor f) := by
  have hKc := isCompact_supportBox hf
  have hKcl : IsClosed (supportBox f) := hKc.isClosed
  have hgood : ContDiff ℝ ∞ (WilsonOS.tensor f) ∧ tsupport (WilsonOS.tensor f) ⊆ supportBox f :=
    ⟨contDiff_tensor hf, tsupport_tensor_subset f hKcl⟩
  have hder := fun α : WilsonOS.Index n => good_partialDeriv hKcl α hgood
  refine ⟨hgood.1, fun k _ => ?_, fun x hx α => ?_⟩
  · -- every seminorm is finite
    have hweight : Continuous fun x : WilsonOS.Config n =>
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by
      refine Continuous.rpow_const ?_ fun x => Or.inr (by positivity)
      exact continuous_const.add (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_apply i)).pow 2)
    have hbd : ∀ α : WilsonOS.Index n, ∃ C : ℝ, ∀ x : WilsonOS.Config n,
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
            ‖WilsonOS.partialDeriv α (WilsonOS.tensor f) x‖ ≤ C := by
      intro α
      have hcont : Continuous fun x : WilsonOS.Config n =>
          (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
            ‖WilsonOS.partialDeriv α (WilsonOS.tensor f) x‖ :=
        hweight.mul (hder α).1.continuous.norm
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun x => ?_⟩
      by_cases hxK : x ∈ supportBox f
      · have h := hC x hxK
        rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans (h.trans (le_max_left _ _))
      · have hz : WilsonOS.partialDeriv α (WilsonOS.tensor f) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem => hxK ((hder α).2 hmem)
        rw [hz, norm_zero, mul_zero]
        exact le_max_right _ _
    choose C hC using hbd
    have hfin := finite_index_le n k
    have hle : WilsonOS.seminorm k (WilsonOS.tensor f) ≤
        ENNReal.ofReal (∑ α ∈ hfin.toFinset, max (C α) 0) := by
      unfold WilsonOS.seminorm
      refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
      refine ENNReal.ofReal_le_ofReal ((hC α x).trans ((le_max_left (C α) 0).trans ?_))
      exact Finset.single_le_sum (f := fun β => max (C β) 0) (fun _ _ => le_max_right _ _)
        (hfin.mem_toFinset.mpr hα)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · -- every partial derivative vanishes outside `U`
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hU ((hder α).2 hmem))

/-- **`SF3`.** THE TENSOR OF A SEPARATED FAMILY IS FLAT AT COLLISIONS. -/
theorem flat_tensor_of_separated {f : Fin n → Wilson.Point → ℝ} (hf : Wilson.Separated f) :
    WilsonOS.Flat (WilsonOS.tensor f) := by
  refine flatOutside_tensor hf _ fun x hx => ?_
  intro i j hij
  by_contra hne
  have hi : x i ∈ tsupport (f i) := hx i (Set.mem_univ i)
  have hj : x j ∈ tsupport (f j) := hx j (Set.mem_univ j)
  rw [← hij] at hj
  exact (Set.disjoint_left.mp (hf.2 hne)) hi hj

/-- **`SF4`.** The tensor of a separated family carried by positive times is a test of positive
time. -/
theorem positiveTime_tensor {f : Fin n → Wilson.Point → ℝ} (hf : Wilson.Separated f)
    (hpos : ∀ i, tsupport (f i) ⊆ {y : Wilson.Point | 0 < y 3}) :
    WilsonOS.PositiveTime (WilsonOS.tensor f) := by
  refine flatOutside_tensor hf _ fun x hx => ⟨?_, fun i => hpos i (hx i (Set.mem_univ i))⟩
  intro i j hij
  by_contra hne
  have hi : x i ∈ tsupport (f i) := hx i (Set.mem_univ i)
  have hj : x j ∈ tsupport (f j) := hx j (Set.mem_univ j)
  rw [← hij] at hj
  exact (Set.disjoint_left.mp (hf.2 hne)) hi hj

/-- **`SF5`, the bound.** The clause `growth` of the outside statement on separated tensors: the
Schwinger functions are bounded by one Schwartz seminorm of the tensor. -/
theorem growth_on_separated {S : WilsonOS.Family} (hS : WilsonOS.EuclideanAxioms S) :
    ∃ (k : ℕ) (c C s : ℝ), 0 < k ∧ 0 < c ∧ 0 < C ∧ 0 < s ∧
      ∀ (m : ℕ) (f : Fin (m + 1) → Wilson.Point → ℝ), Wilson.Separated f →
        ‖S (m + 1) (WilsonOS.tensor f)‖ ≤
          c * C ^ (m + 1) * ((m + 1).factorial : ℝ) ^ s *
            (WilsonOS.seminorm (k * (m + 1)) (WilsonOS.tensor f)).toReal := by
  obtain ⟨k, c, C, s, hk, hc, hC, hs, h⟩ := hS.growth
  exact ⟨k, c, C, s, hk, hc, hC, hs, fun m f hf => h m _ (flat_tensor_of_separated hf)⟩

/-- **`SF5`, the symmetry.** The clause `permutation` on separated tensors. -/
theorem permutation_on_separated {S : WilsonOS.Family} (hS : WilsonOS.EuclideanAxioms S)
    (m : ℕ) (f : Fin (m + 1) → Wilson.Point → ℝ) (hf : Wilson.Separated f)
    (π : Equiv.Perm (Fin (m + 1))) :
    S (m + 1) (fun x => WilsonOS.tensor f fun i => x (π i)) = S (m + 1) (WilsonOS.tensor f) :=
  hS.permutation m _ (flat_tensor_of_separated hf) π

/-- **`SF5`, the invariance.** The clause `euclidean` on separated tensors: the Schwinger
functions are invariant under every rotation and every translation of four-space, at every real
translation. -/
theorem euclidean_on_separated {S : WilsonOS.Family} (hS : WilsonOS.EuclideanAxioms S)
    (m : ℕ) (f : Fin (m + 1) → Wilson.Point → ℝ) (hf : Wilson.Separated f)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (v : Wilson.Point) :
    S (m + 1) (fun x => WilsonOS.tensor f fun i => R⁻¹.mulVec (x i - v)) =
      S (m + 1) (WilsonOS.tensor f) :=
  hS.euclidean m _ (flat_tensor_of_separated hf) R hR v

end

end Aperanton.OutsideFlat
