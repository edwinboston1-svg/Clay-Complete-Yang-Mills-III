/-
  Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
  The one-rung conditional weight, at fixed outside data with a flat 2-ring, that each of `k`
  pairwise disjoint groups of cells of a region holds a bad cell is at most
  `(group size × the Peierls constant of the region × e^(-m))^k`.
-/
import Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

/-!
# The joint conditional weight of bad cells in disjoint groups, at a flat ring

WHAT IT BINDS. The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed
coarse field, through the one-rung conditional mean `stepSetCondExpect` over the non-tree fine
links of a region of blocks (roots 894, 898), with its rules on bounded measurable functions
(root 914: the sum, the constant, the order) and root 924's Peierls bound at a flat collar;
root 852's bad cell event `cellBadStepEvent`; the canonical fine field of a coarse field
(root 924) and the tree-gauge values `treeGaugeFixedNonTree`.

WHAT THE MODULE PROVES.

* (`JBC0`) `stepSetCondExpect_finset_sum`: the one-rung conditional mean of a finite sum of
  bounded measurable functions is the sum of the means.
  `stepSetCondExpect_indicator_le_sum`, THE UNION BOUND: for a measurable event every point of
  which lies in one of finitely many measurable events, the conditional weight of the event is
  at most the sum of the conditional weights.
* (`JBC1`) `flatCollarPeierlsBound`: the bound of root 924 for `k` bad cells, as a function of
  the numbers of the region. `flatCollarPeierlsBound_eq_mul_exp`: it is the bound for no cell
  times `e^(-k m)`. `one_le_flatCollarPeierlsBound_zero`: the bound for no cell is at least 1.
  `simple_badCellSet_stepSetCondExpect_le_flatCollarPeierlsBound`: root 924 in this notation.
* (`JBC2`) `simple_jointBadCells_stepSetCondExpect_le`, THE JOINT WEIGHT: for a region `Θ`,
  pairwise disjoint sets of cells `Γ i ⊆ Θ` indexed by a finite type, a coarse field whose
  plaquettes at the blocks of the 1-collar of `Θ` have a deficit at most `T`, and a fine
  configuration that is `ε'`-flat on the 2-collar outside `Θ`: the one-rung conditional weight
  that EVERY `Γ i` holds a cell that is bad at `(δ_f, δ_w)` is at most
  `(∏ i, |Γ i|) · flatCollarPeierlsBound(k = the number of the sets)`.
* (`JBC3`) `simple_jointRough_stepSetCondExpect_prod_le`: the same bound for the one-rung
  conditional mean of a product of measurable functions with values in `[0, 1]`, the `i`-th
  of which vanishes wherever no cell of `Γ i` is bad.
  `prod_card_mul_flatCollarPeierlsBound_le_pow`: for at least one set, sets of at most `g`
  cells: `(∏ i, |Γ i|) · flatCollarPeierlsBound(k) ≤ (g · flatCollarPeierlsBound(0) · e^(-m))^k`.
  `simple_jointRough_stepSetCondExpect_prod_le_pow`: the mean of the product is at most
  `p^k`, `p = g · flatCollarPeierlsBound(0) · e^(-m)`.
* (`JBC4`) `treeGaugeFixedNonTree_canonicalFineField`,
  `pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField`: the tree-gauge values of the
  canonical fine field of a coarse field are its canonical background, so the canonical fine
  field is 0-flat on every collar: it is a reference configuration at which (`JBC2`) and
  (`JBC3`) hold with `ε' = 0`.

THE DOMAIN OF THE THEOREMS. (`JBC0`): every compact group with its Haar measure, every
continuous plaquette function, real `a`, `β`, every decidable set of fine links, every pair of
lattices. (`JBC1`): real numbers; the lower bound for `d ≥ 1`, `M ≥ 1` and nonnegative
`a`, `β`, `θ`, `τ`, `ε`, `ε'`, `T`. (`JBC2`), (`JBC3`): every compact connected simple Lie
group with its matrix carrier, every doubled 4D torus `Nf = 2 Nc`, every region, every finite
family of pairwise disjoint sets of its cells, `a ≥ 0`, `β ≥ 0`, `θ > 0`, `θ τ = 1`,
`0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `ε' ≥ 0`, `T ≥ 0`, `M ≥ 1`, `4 d² < ε M²`. (`JBC4`): every
topological group, every continuous unitary representation.
-/

set_option autoImplicit false

namespace Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D

noncomputable section

/-! ## Section 0 (`JBC0`). Finite sums and the union bound of the one-rung conditional mean -/

/-- The indicator of a set with the value 1 has its values in `[0, 1]`. -/
theorem indicator_one_mem_Icc {α : Type*} (A : Set α) (x : α) :
    0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) x ∧ A.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  classical
  rw [Set.indicator_apply]
  split_ifs <;> constructor <;> norm_num

/-- The indicator with the value 1 at a point of the set. -/
theorem indicator_one_of_mem {α : Type*} {A : Set α} {x : α} (h : x ∈ A) :
    A.indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
  classical
  rw [Set.indicator_apply]
  simp [h]

/-- The indicator with the value 1 at a point outside the set. -/
theorem indicator_one_of_notMem {α : Type*} {A : Set α} {x : α} (h : x ∉ A) :
    A.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
  classical
  rw [Set.indicator_apply]
  simp [h]

/-- **`JBC0` (`stepSetCondExpect_finset_sum`).** The one-rung conditional mean of a finite sum
    of bounded measurable functions is the sum of the means. -/
theorem stepSetCondExpect_finset_sum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {ι : Type*} (t : Finset ι) (h : ι → (Link4D Nf → G) → ℝ)
    (hh : ∀ i, Measurable (h i)) (B : ι → ℝ) (hb : ∀ i U, |h i U| ≤ B i)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ ∑ i ∈ t, h i U') Vc U =
      ∑ i ∈ t, stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (h i) Vc U := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp only [Finset.sum_empty]
    exact stepSetCondExpect_const G hs a β S 0 Vc U
  · intro i t hi ih
    have hsum_m : Measurable fun U' : Link4D Nf → G ↦ ∑ j ∈ t, h j U' :=
      Finset.measurable_sum t fun j _ ↦ hh j
    have hsum_b : ∀ U' : Link4D Nf → G, |∑ j ∈ t, h j U'| ≤ ∑ j ∈ t, B j := fun U' ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hb j U')
    have hadd := stepSetCondExpect_add G hs a β S (hh i) hsum_m (hb i) hsum_b Vc U
    simp only [Finset.sum_insert hi]
    rw [hadd, ih]

/-- **`JBC0` (`stepSetCondExpect_indicator_le_sum`).** THE UNION BOUND: for a measurable event
    every point of which lies in one of finitely many measurable events, the conditional weight
    of the event is at most the sum of the conditional weights. -/
theorem stepSetCondExpect_indicator_le_sum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {ι : Type*} (t : Finset ι) (A : ι → Set (Link4D Nf → G)) (hA : ∀ i, MeasurableSet (A i))
    {E : Set (Link4D Nf → G)} (hE : MeasurableSet E)
    (hsub : ∀ U' ∈ E, ∃ i ∈ t, U' ∈ A i)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (E.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      ∑ i ∈ t, stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        ((A i).indicator fun _ ↦ (1 : ℝ)) Vc U := by
  have hind_m : ∀ i, Measurable ((A i).indicator fun _ : Link4D Nf → G ↦ (1 : ℝ)) :=
    fun i ↦ measurable_const.indicator (hA i)
  have hind_b : ∀ i (U' : Link4D Nf → G), |(A i).indicator (fun _ ↦ (1 : ℝ)) U'| ≤ 1 :=
    fun i U' ↦ abs_le.mpr
      ⟨by linarith [(indicator_one_mem_Icc (A i) U').1], (indicator_one_mem_Icc (A i) U').2⟩
  have hsum := stepSetCondExpect_finset_sum G hs a β S t
    (fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ)) hind_m (fun _ ↦ 1) hind_b Vc U
  rw [← hsum]
  refine stepSetCondExpect_mono G hs a β S (measurable_const.indicator hE)
    (Finset.measurable_sum t fun i _ ↦ hind_m i) (B₁ := 1) (B₂ := (t.card : ℝ))
    ?_ ?_ ?_ Vc U
  · intro U'
    exact abs_le.mpr
      ⟨by linarith [(indicator_one_mem_Icc E U').1], (indicator_one_mem_Icc E U').2⟩
  · intro U'
    have h1 : |∑ i ∈ t, (A i).indicator (fun _ ↦ (1 : ℝ)) U'| ≤
        ∑ i ∈ t, |(A i).indicator (fun _ ↦ (1 : ℝ)) U'| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ t, |(A i).indicator (fun _ ↦ (1 : ℝ)) U'| ≤ ∑ _i ∈ t, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hind_b i U'
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    exact h1.trans h2
  · intro U'
    by_cases hU' : U' ∈ E
    · obtain ⟨i, hi, hiA⟩ := hsub U' hU'
      have h2 : (1 : ℝ) ≤ (A i).indicator (fun _ ↦ (1 : ℝ)) U' :=
        (indicator_one_of_mem hiA).symm.le
      have h3 : (A i).indicator (fun _ ↦ (1 : ℝ)) U' ≤
          ∑ j ∈ t, (A j).indicator (fun _ ↦ (1 : ℝ)) U' :=
        Finset.single_le_sum (f := fun j ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) U')
          (fun j _ ↦ (indicator_one_mem_Icc (A j) U').1) hi
      rw [indicator_one_of_mem hU']
      exact h2.trans h3
    · rw [indicator_one_of_notMem hU']
      exact Finset.sum_nonneg fun j _ ↦ (indicator_one_mem_Icc (A j) U').1

/-! ## Section 1 (`JBC1`). The bound of the Peierls step at a flat collar, as a function -/

/-- The bound of root 924 for `k` bad cells of a region with `nA` active coarse links, `nP`
    plaquettes in its 1-collar and `nL` non-tree links: the polynomial constants times the
    exponential of the cost of the reference patch minus `k` times the gain `m` of one cell. -/
def flatCollarPeierlsBound (d : ℕ) (a β θ τ ε ε' T m : ℝ) (M nA nP nL k : ℕ) : ℝ :=
  (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ nA *
    Real.exp ((1 + θ) *
          ((1 + θ) * (β * (nP : ℝ) * T) +
            (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε')) +
        (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε) -
      (k : ℝ) * m) *
    ((M : ℝ) ^ (d * (d * 2))) ^ nL

/-- **`JBC1` (`flatCollarPeierlsBound_eq_mul_exp`).** The bound for `k` cells is the bound for no
    cell times `e^(-k m)`. -/
theorem flatCollarPeierlsBound_eq_mul_exp (d : ℕ) (a β θ τ ε ε' T m : ℝ)
    (M nA nP nL k : ℕ) :
    flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL k =
      flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 *
        Real.exp (-((k : ℝ) * m)) := by
  unfold flatCollarPeierlsBound
  have hX : ∀ X : ℝ, Real.exp (X - (k : ℝ) * m) =
      Real.exp (X - ((0 : ℕ) : ℝ) * m) * Real.exp (-((k : ℝ) * m)) := fun X ↦ by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hX]
  ring

/-- **`JBC1` (`one_le_flatCollarPeierlsBound_zero`).** The bound for no cell is at least 1. -/
theorem one_le_flatCollarPeierlsBound_zero {d : ℕ} (hd : 1 ≤ d) {a β θ τ ε ε' T : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hT : 0 ≤ T) (m : ℝ) {M : ℕ} (hM : 1 ≤ M) (nA nP nL : ℕ) :
    1 ≤ flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have h4 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 := by linarith
  have h1a : (1 : ℝ) ≤ 1 + a := by linarith
  have hbase : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 3 * (1 + a) := one_le_mul_of_one_le_of_one_le h4 h1a
  have hCK : (1 : ℝ) ≤ Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hbase)
  have hA : (1 : ℝ) ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^ nA := one_le_pow₀ hCK
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hK : (1 : ℝ) ≤ ((M : ℝ) ^ (d * (d * 2))) ^ nL := one_le_pow₀ (one_le_pow₀ hM1)
  have hnP : (0 : ℝ) ≤ (nP : ℝ) := Nat.cast_nonneg nP
  have hnA : (0 : ℝ) ≤ (nA : ℝ) := Nat.cast_nonneg nA
  have h1θ : (0 : ℝ) ≤ 1 + θ := by linarith
  have h1τ : (0 : ℝ) ≤ 1 + τ := by linarith
  have hKK : (0 : ℝ) ≤ 16 * β * (nP : ℝ) + 112 * a * (nA : ℝ) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) hnP)
      (mul_nonneg (mul_nonneg (by norm_num) ha) hnA)
  have hX : (0 : ℝ) ≤ (1 + θ) *
        ((1 + θ) * (β * (nP : ℝ) * T) +
          (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε')) +
      (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε) -
      ((0 : ℕ) : ℝ) * m := by
    have e1 : (0 : ℝ) ≤ (1 + θ) * (β * (nP : ℝ) * T) :=
      mul_nonneg h1θ (mul_nonneg (mul_nonneg hβ hnP) hT)
    have e2 : (0 : ℝ) ≤ (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε') :=
      mul_nonneg h1τ (mul_nonneg hKK hε')
    have e3 : (0 : ℝ) ≤ (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε) :=
      mul_nonneg h1τ (mul_nonneg hKK hε)
    have e4 : (0 : ℝ) ≤ (1 + θ) *
        ((1 + θ) * (β * (nP : ℝ) * T) +
          (1 + τ) * ((16 * β * (nP : ℝ) + 112 * a * (nA : ℝ)) * ε')) :=
      mul_nonneg h1θ (add_nonneg e1 e2)
    have e5 : ((0 : ℕ) : ℝ) * m = 0 := by
      rw [Nat.cast_zero, zero_mul]
    rw [e5, sub_zero]
    exact add_nonneg e4 e3
  unfold flatCollarPeierlsBound
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp hX)) hK

/-- **`JBC1` (`simple_badCellSet_stepSetCondExpect_le_flatCollarPeierlsBound`).** Root 924's
    Peierls bound at a flat collar, written with `flatCollarPeierlsBound`. -/
theorem simple_badCellSet_stepSetCondExpect_le_flatCollarPeierlsBound {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Λ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Λ →
      fineBlock4D hNf w.1.1 ∉ Λ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Λ)
        ((⋂ z ∈ B, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      flatCollarPeierlsBound L.repDim a β θ τ ε ε' T
        (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
        (regActiveCoarseLinks Nc Λ).card (regCollarPlaquettes hNf Λ).card
        (Fintype.card (Subtype (regNonTreeLinkSet hNf Λ))) B.card := by
  unfold flatCollarPeierlsBound
  exact simple_badCellSet_stepSetCondExpect_le_of_flatCollar L hNf ha hβ Λ B hB hδf hgap hM
    hMε hθ hθτ hε' hT Vc U hV hflat

/-! ## Section 2 (`JBC2`). The joint weight of bad cells in pairwise disjoint groups -/

/-- **`JBC2` (`simple_jointBadCells_stepSetCondExpect_le`).** THE JOINT WEIGHT: for pairwise
    disjoint sets of cells `Γ i` of a region whose 2-collar outside is `ε'`-flat, the one-rung
    conditional weight that every `Γ i` holds a bad cell is at most `(∏ i, |Γ i|)` times the
    Peierls bound for as many cells as there are sets. -/
theorem simple_jointBadCells_stepSetCondExpect_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {ι : Type*} [Fintype ι]
    (Γ : ι → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε') :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ)
        ((⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (∏ i : ι, ((Γ i).card : ℝ)) *
        flatCollarPeierlsBound L.repDim a β θ τ ε ε' T
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) (Fintype.card ι) := by
  classical
  have hbad_m : ∀ z : Site4D Nc, MeasurableSet
      {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z} := fun z ↦
    measurableSet_preimage (measurable_const.prodMk measurable_id)
      (measurableSet_cellBadStepEvent L hNf δ_f δ_w z)
  have hA_m : ∀ f : ι → Site4D Nc, MeasurableSet
      (⋂ z ∈ Finset.univ.image f, {U' : Link4D Nf → G |
        (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) := fun f ↦
    Finset.measurableSet_biInter _ fun z _ ↦ hbad_m z
  have hE_m : MeasurableSet (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) :=
    MeasurableSet.iInter fun i ↦ Finset.measurableSet_biUnion _ fun z _ ↦ hbad_m z
  have hsub : ∀ U' ∈ (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}),
      ∃ f ∈ Fintype.piFinset Γ, U' ∈ (⋂ z ∈ Finset.univ.image f, {U' : Link4D Nf → G |
        (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) := by
    intro U' hU'
    have h : ∀ i, ∃ z, z ∈ Γ i ∧ (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z := fun i ↦ by
      obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hU' i)
      exact ⟨z, hz, hzb⟩
    choose f hfΓ hfbad using h
    refine ⟨f, Fintype.mem_piFinset.mpr hfΓ, ?_⟩
    refine Set.mem_iInter₂.mpr fun z hz ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hfbad i
  have hunion := stepSetCondExpect_indicator_le_sum G L.carrier.continuous_wilsonPlaq a β
    (regNonTreeLinkSet hNf Θ) (Fintype.piFinset Γ)
    (fun f : ι → Site4D Nc ↦ ⋂ z ∈ Finset.univ.image f, {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) hA_m hE_m hsub Vc U
  have hterm : ∀ f ∈ Fintype.piFinset Γ,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf Θ)
          ((⋂ z ∈ Finset.univ.image f, {U' : Link4D Nf → G |
            (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator fun _ ↦ (1 : ℝ)) Vc U ≤
        flatCollarPeierlsBound L.repDim a β θ τ ε ε' T
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) (Fintype.card ι) := by
    intro f hf
    have hfΓ : ∀ i, f i ∈ Γ i := Fintype.mem_piFinset.mp hf
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hj : f i ∈ Γ j := by
        rw [hij]
        exact hfΓ j
      exact Finset.disjoint_left.mp (hdisj i j hne) (hfΓ i) hj
    have hcard : (Finset.univ.image f).card = Fintype.card ι := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hsubΘ : Finset.univ.image f ⊆ Θ := fun z hz ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact hΓ i (hfΓ i)
    have h924 := simple_badCellSet_stepSetCondExpect_le_flatCollarPeierlsBound L hNf ha hβ Θ
      (Finset.univ.image f) hsubΘ hδf hgap hM hMε hθ hθτ hε' hT Vc U hV hflat
    rw [hcard] at h924
    exact h924
  refine hunion.trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]

/-! ## Section 3 (`JBC3`). Products of rough functions, and the form `p^k` -/

/-- **`JBC3` (`simple_jointRough_stepSetCondExpect_prod_le`).** The bound of the joint weight
    for the one-rung conditional mean of a product of measurable functions with values in
    `[0, 1]`, the `i`-th of which vanishes wherever no cell of `Γ i` is bad. -/
theorem simple_jointRough_stepSetCondExpect_prod_le {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {ι : Type*} [Fintype ι]
    (Γ : ι → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε')
    (ρ : ι → (Link4D Nf → G) → ℝ) (hρ_m : ∀ i, Measurable (ρ i))
    (hρ0 : ∀ i U', 0 ≤ ρ i U') (hρ1 : ∀ i U', ρ i U' ≤ 1)
    (hρ_bad : ∀ i (U' : Link4D Nf → G),
      (∀ z ∈ Γ i, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → ρ i U' = 0) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (fun U' ↦ ∏ i : ι, ρ i U') Vc U ≤
      (∏ i : ι, ((Γ i).card : ℝ)) *
        flatCollarPeierlsBound L.repDim a β θ τ ε ε' T
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) (Fintype.card ι) := by
  have hbad_m : ∀ z : Site4D Nc, MeasurableSet
      {U' : Link4D Nf → G | (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z} := fun z ↦
    measurableSet_preimage (measurable_const.prodMk measurable_id)
      (measurableSet_cellBadStepEvent L hNf δ_f δ_w z)
  have hE_m : MeasurableSet (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
      (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) :=
    MeasurableSet.iInter fun i ↦ Finset.measurableSet_biUnion _ fun z _ ↦ hbad_m z
  have hprod_m : Measurable fun U' : Link4D Nf → G ↦ ∏ i : ι, ρ i U' :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hρ_m i
  have hprod0 : ∀ U' : Link4D Nf → G, 0 ≤ ∏ i : ι, ρ i U' := fun U' ↦
    Finset.prod_nonneg fun i _ ↦ hρ0 i U'
  have hprod1 : ∀ U' : Link4D Nf → G, ∏ i : ι, ρ i U' ≤ 1 := fun U' ↦
    Finset.prod_le_one₀ (fun i _ ↦ hρ0 i U') (fun i _ ↦ hρ1 i U')
  have hle : ∀ U' : Link4D Nf → G, ∏ i : ι, ρ i U' ≤
      (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
        (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}).indicator (fun _ ↦ (1 : ℝ)) U' := by
    intro U'
    by_cases hU' : U' ∈ (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
        (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z})
    · rw [indicator_one_of_mem hU']
      exact hprod1 U'
    · rw [indicator_one_of_notMem hU']
      obtain ⟨i, hi⟩ := not_forall.mp (fun hall ↦ hU' (Set.mem_iInter.mpr hall))
      have hzero : ρ i U' = 0 := hρ_bad i U' fun z hz hzb ↦
        hi (Set.mem_iUnion₂.mpr ⟨z, hz, hzb⟩)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hzero).le
  have hmono := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq a β
    (regNonTreeLinkSet hNf Θ) hprod_m (measurable_const.indicator hE_m)
    (B₁ := 1) (B₂ := 1)
    (fun U' ↦ abs_le.mpr ⟨by linarith [hprod0 U'], hprod1 U'⟩)
    (fun U' ↦ abs_le.mpr
      ⟨by linarith [(indicator_one_mem_Icc (⋂ i : ι, ⋃ z ∈ Γ i, {U' : Link4D Nf → G |
        (Vc, U') ∈ cellBadStepEvent L hNf δ_f δ_w z}) U').1],
       (indicator_one_mem_Icc _ U').2⟩)
    hle Vc U
  exact hmono.trans (simple_jointBadCells_stepSetCondExpect_le L hNf ha hβ Θ Γ hΓ hdisj hδf
    hgap hM hMε hθ hθτ hε' hT Vc U hV hflat)

/-- **`JBC3` (`prod_card_mul_flatCollarPeierlsBound_le_pow`).** For at least one set and sets of
    at most `g` cells, the bound of the joint weight is at most
    `(g · flatCollarPeierlsBound(0) · e^(-m))^k`, `k` the number of the sets. -/
theorem prod_card_mul_flatCollarPeierlsBound_le_pow {ι : Type*} [Fintype ι]
    (c : ι → ℕ) {g : ℝ} (hc : ∀ i, (c i : ℝ) ≤ g) (hcard : 1 ≤ Fintype.card ι)
    {d : ℕ} (hd : 1 ≤ d) {a β θ τ ε ε' T : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hT : 0 ≤ T) (m : ℝ) {M : ℕ} (hM : 1 ≤ M) (nA nP nL : ℕ) :
    (∏ i : ι, (c i : ℝ)) *
        flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL (Fintype.card ι) ≤
      (g * flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 * Real.exp (-m)) ^
        Fintype.card ι := by
  have hB0 := one_le_flatCollarPeierlsBound_zero hd ha hβ hθ hτ hε hε' hT m hM nA nP nL
  have hB0_nn : (0 : ℝ) ≤ flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 := by
    linarith
  have hprod : (∏ i : ι, (c i : ℝ)) ≤ g ^ Fintype.card ι := by
    have h1 : (∏ i : ι, (c i : ℝ)) ≤ ∏ _i : ι, g :=
      Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg (c i)) (fun i _ ↦ hc i)
    rwa [Finset.prod_const, Finset.card_univ] at h1
  have hprod_nn : (0 : ℝ) ≤ ∏ i : ι, (c i : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (c i)
  have hpow : flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ≤
      flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ^ Fintype.card ι := by
    calc flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0
        = flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ^ 1 := (pow_one _).symm
      _ ≤ flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ^ Fintype.card ι :=
          pow_le_pow_right₀ hB0 hcard
  have hexp : Real.exp (-((Fintype.card ι : ℝ) * m)) = Real.exp (-m) ^ Fintype.card ι := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_nn : (0 : ℝ) ≤ Real.exp (-m) ^ Fintype.card ι := by positivity
  rw [flatCollarPeierlsBound_eq_mul_exp d a β θ τ ε ε' T m M nA nP nL (Fintype.card ι), hexp,
    mul_pow, mul_pow]
  calc (∏ i : ι, (c i : ℝ)) *
        (flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 *
          Real.exp (-m) ^ Fintype.card ι)
      ≤ g ^ Fintype.card ι *
        (flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ^ Fintype.card ι *
          Real.exp (-m) ^ Fintype.card ι) :=
        mul_le_mul hprod (mul_le_mul_of_nonneg_right hpow hexp_nn)
          (mul_nonneg hB0_nn hexp_nn) (le_trans hprod_nn hprod)
    _ = g ^ Fintype.card ι *
          flatCollarPeierlsBound d a β θ τ ε ε' T m M nA nP nL 0 ^ Fintype.card ι *
        Real.exp (-m) ^ Fintype.card ι := by ring

/-- **`JBC3` (`simple_jointRough_stepSetCondExpect_prod_le_pow`).** The one-rung conditional mean
    of the product of the rough functions of at least one group, each group of at most `g`
    cells, is at most `p^k`, `p = g · flatCollarPeierlsBound(0) · e^(-m)`. -/
theorem simple_jointRough_stepSetCondExpect_prod_le_pow {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {ι : Type*} [Fintype ι]
    (Γ : ι → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {g : ℝ} (hg : ∀ i, ((Γ i).card : ℝ) ≤ g) (hcard : 1 ≤ Fintype.card ι)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε' T : ℝ} (hε' : 0 ≤ ε') (hT : 0 ≤ T)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hV : ∀ p ∈ regCollarPlaquettes hNf Θ,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep
        (plaquetteHolonomy4D Vc (fineBlock4D hNf p.1, p.2)) ≤ T)
    (hflat : ∀ w : NonTreeLink4D Nc Nf, fineBlock4D hNf w.1.1 ∈ regCollarBlocks Nc 2 Θ →
      fineBlock4D hNf w.1.1 ∉ Θ →
      pairDeficit L.carrier.rep (canonicalCoarseBg hNf Vc w)
        (treeGaugeFixedNonTree hNf U w) ≤ ε')
    (ρ : ι → (Link4D Nf → G) → ℝ) (hρ_m : ∀ i, Measurable (ρ i))
    (hρ0 : ∀ i U', 0 ≤ ρ i U') (hρ1 : ∀ i U', ρ i U' ≤ 1)
    (hρ_bad : ∀ i (U' : Link4D Nf → G),
      (∀ z ∈ Γ i, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → ρ i U' = 0) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (fun U' ↦ ∏ i : ι, ρ i U') Vc U ≤
      (g * flatCollarPeierlsBound L.repDim a β θ τ ε ε' T
          (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) 0 *
        Real.exp (-(min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))))) ^ Fintype.card ι := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (L.repDim : ℝ) ^ 2 := by positivity
    linarith
  have hτ : 0 ≤ τ := (tau_pos_of_mul_eq_one hθ hθτ).le
  have hd : 1 ≤ L.repDim := le_trans (by norm_num) L.hrepDim
  exact (simple_jointRough_stepSetCondExpect_prod_le L hNf ha hβ Θ Γ hΓ hdisj hδf hgap hM
    hMε hθ hθτ hε' hT Vc U hV hflat ρ hρ_m hρ0 hρ1 hρ_bad).trans
    (prod_card_mul_flatCollarPeierlsBound_le_pow (fun i ↦ (Γ i).card) hg hcard hd ha hβ
      hθ.le hτ hε hε' hT _ hM _ _ _)

/-! ## Section 4 (`JBC4`). The canonical fine field is a flat reference configuration -/

/-- **`JBC4` (`treeGaugeFixedNonTree_canonicalFineField`).** The tree-gauge values of the
    canonical fine field of a coarse field are its canonical background. -/
theorem treeGaugeFixedNonTree_canonicalFineField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    treeGaugeFixedNonTree hNf (canonicalFineField hNf V) = canonicalCoarseBg hNf V :=
  (treeGaugeFixedNonTree_props G hNf).2.2.1 (canonicalCoarseBg hNf V)

/-- **`JBC4` (`pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField`).** The canonical
    fine field of a coarse field is 0-flat at every non-tree link. -/
theorem pairDeficit_canonicalCoarseBg_treeGauge_canonicalFineField {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) (w : NonTreeLink4D Nc Nf) :
    pairDeficit R (canonicalCoarseBg hNf V w)
      (treeGaugeFixedNonTree hNf (canonicalFineField hNf V) w) = 0 := by
  rw [treeGaugeFixedNonTree_canonicalFineField G hNf V, pairDeficit_self]

end

end Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
