import Aperanton.TwoSliceVarianceCluster4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# Every continuous function of two slices that is gauge invariant in each is a uniform limit of
  sums of products of gauge-invariant slice functions, and the cluster inequality passes to it
  (`Aperanton.TwoSliceUniformDensity4D`, `TD1`, `TD2`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9T
(commit `471a0b6e74`), module 5 of six. 2026-11-29.

## What this file proves

- `exists_isTensorSum_near` (two compact Hausdorff spaces, no lattice): a continuous function
  on the product is, within any `ε > 0` at every point, a finite sum of products of a
  continuous function of the first variable and one of the second. The Stone–Weierstrass
  theorem of the library of mathematics, applied to the subalgebra of such sums; points are
  separated by Urysohn's lemma.
- `TD1` (`exists_tensorSum_near`): if the function is gauge invariant in each slice, the
  factors can be taken gauge invariant (the gauge average of each factor; the average of a
  function that is within `ε` of an invariant one is within `ε` of it).
- `TD2` (`wilson_twoSliceFn_variance_cluster`): the inequality `TV2` of
  `Aperanton.TwoSliceVarianceCluster4D` for every continuous function `Φ` of two slices that is
  gauge invariant in each, with any bound `C` of `|Φ|` as its constant.

## What this file does not prove

It proves no bound on a swap defect: `exactAxis0Defect < log 2` is a hypothesis of `TD2`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.TwoSliceUniformDensity4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WeightedGramBlocks Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceVarianceCluster4D

noncomputable section

/-! ## Section 1. Sums of products are uniformly dense on a product of compact spaces -/

section Abstract

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite sum of products of a continuous function of the first variable and a continuous
function of the second. -/
def IsTensorSum (h : C(X × Y, ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → C(X, ℝ)) (v : ι → C(Y, ℝ)),
    ∀ p : X × Y, h p = ∑ k, u k p.1 * v k p.2

variable (X Y)

/-- The finite sums of products form a subalgebra of the continuous functions on the
product. -/
def tensorSubalgebra : Subalgebra ℝ C(X × Y, ℝ) where
  carrier := {h | IsTensorSum h}
  mul_mem' := by
    rintro a b ⟨ι, hι, u, v, huv⟩ ⟨κ, hκ, u', v', huv'⟩
    refine ⟨ι × κ, inferInstance, fun k ↦ u k.1 * u' k.2, fun k ↦ v k.1 * v' k.2,
      fun p ↦ ?_⟩
    rw [ContinuousMap.mul_apply, huv p, huv' p, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousMap.mul_apply]
    ring
  add_mem' := by
    rintro a b ⟨ι, hι, u, v, huv⟩ ⟨κ, hκ, u', v', huv'⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim u u', Sum.elim v v', fun p ↦ ?_⟩
    simp only [ContinuousMap.add_apply, huv p, huv' p, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
  algebraMap_mem' := fun r ↦
    ⟨Unit, inferInstance, fun _ ↦ ContinuousMap.const X r, fun _ ↦ 1, fun p ↦ by simp⟩

lemma tensorSubalgebra_separatesPoints [CompactSpace X] [T2Space X] [CompactSpace Y]
    [T2Space Y] : (tensorSubalgebra X Y).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.2)) (isClosed_singleton (x := q.2))
      (Set.disjoint_singleton.mpr h2)
    refine ⟨_, ⟨f.comp ContinuousMap.snd, ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ f,
      fun r ↦ by simp⟩, rfl⟩, ?_⟩
    have e0 : f p.2 = 0 := hf0 (Set.mem_singleton _)
    have e1 : f q.2 = 1 := hf1 (Set.mem_singleton _)
    change f p.2 ≠ f q.2
    rw [e0, e1]
    exact zero_ne_one
  · obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p.1)) (isClosed_singleton (x := q.1))
      (Set.disjoint_singleton.mpr h1)
    refine ⟨_, ⟨f.comp ContinuousMap.fst, ⟨Unit, inferInstance, fun _ ↦ f, fun _ ↦ 1,
      fun r ↦ by simp⟩, rfl⟩, ?_⟩
    have e0 : f p.1 = 0 := hf0 (Set.mem_singleton _)
    have e1 : f q.1 = 1 := hf1 (Set.mem_singleton _)
    change f p.1 ≠ f q.1
    rw [e0, e1]
    exact zero_ne_one

variable {X Y}

/-- A continuous function on a product of two compact Hausdorff spaces is, within `ε` at every
point, a finite sum of products. -/
theorem exists_isTensorSum_near [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (Φ : X × Y → ℝ) (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → C(X, ℝ)) (v : ι → C(Y, ℝ)),
      ∀ p : X × Y, |Φ p - ∑ k, u k p.1 * v k p.2| ≤ ε := by
  obtain ⟨T, hT⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (tensorSubalgebra X Y) (tensorSubalgebra_separatesPoints X Y) Φ hΦ ε hε
  have hmem : IsTensorSum (T : C(X × Y, ℝ)) := T.2
  obtain ⟨ι, hι, u, v, huv⟩ := hmem
  refine ⟨ι, hι, u, v, fun p ↦ ?_⟩
  have h := hT p
  rw [Real.norm_eq_abs] at h
  rw [← huv p, abs_sub_comm]
  exact h.le

end Abstract

/-! ## Section 2. Two bounds of real numbers, and the distance of two reflected pairs -/

section Reals

lemma abs_mul_sub_mul_le {p q r s C δ : ℝ} (hr : |r| ≤ C) (hs : |s| ≤ C)
    (h1 : |p - r| ≤ δ) (h2 : |q - s| ≤ δ) : |p * q - r * s| ≤ δ * (C + δ) + C * δ := by
  have h4 := abs_le.mp h2
  have h6 := abs_le.mp hs
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h1
  have hC : 0 ≤ C := le_trans (abs_nonneg _) hr
  have hq : |q| ≤ C + δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : p * q - r * s = (p - r) * q + r * (q - s) := by ring
  have t1 : |(p - r) * q| ≤ δ * (C + δ) := by
    rw [abs_mul]
    exact mul_le_mul h1 hq (abs_nonneg _) hδ
  have t2 : |r * (q - s)| ≤ C * δ := by
    rw [abs_mul]
    exact mul_le_mul hr h2 (abs_nonneg _) hC
  have t3 := abs_le.mp t1
  have t4 := abs_le.mp t2
  rw [e]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_integral_le_of_abs_le {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {F : Z → ℝ} {ε : ℝ} (h : ∀ z, |F z| ≤ ε) :
    |∫ z, F z ∂μ| ≤ ε := by
  have h1 : ‖∫ z, F z ∂μ‖ ≤ ε * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact h z)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  exact h1

variable {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ}

lemma abs_pairFn_sub_le {L : ℕ} {Φ Ψ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {C δ : ℝ}
    (hΦ : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C)
    (hΨ : ∀ Va Vb : Link3D Ms → G, |Ψ Va Vb - Φ Va Vb| ≤ δ) (n x : ℕ)
    (U : Link4D (cons4 L Ms) → G) :
    |pairFn Ψ n x U - pairFn Φ n x U| ≤ δ * (C + δ) + C * δ := by
  unfold pairFn
  exact abs_mul_sub_mul_le (hΦ _ _) (hΦ _ _) (hΨ _ _) (hΨ _ _)

lemma abs_meanFn_sub_le {L : ℕ} {Φ Ψ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ} {δ : ℝ}
    (hΨ : ∀ Va Vb : Link3D Ms → G, |Ψ Va Vb - Φ Va Vb| ≤ δ) (n : ℕ)
    (U : Link4D (cons4 L Ms) → G) : |meanFn Ψ n U - meanFn Φ n U| ≤ δ :=
  hΨ _ _

end Reals

/-! ## Section 3 (`TD1`). The gauge average, and gauge-invariant factors -/

section Average

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The gauge average of a function of a slice. -/
def gaugeAvg (F : (Link3D Ms → G) → ℝ) (V : Link3D Ms → G) : ℝ :=
  ∫ g : Site3D Ms → G, F (gauge3D g V) ∂(siteHaar3D G Ms)

lemma continuous_gaugeAvg {F : (Link3D Ms → G) → ℝ} (hF : Continuous F) :
    Continuous (gaugeAvg G F) :=
  continuous_integral_compact (siteHaar3D G Ms) (fun V g ↦ F (gauge3D g V))
    (hF.comp ((continuous_gauge3D_pair G).comp (continuous_snd.prodMk continuous_fst)))

lemma gaugeAvg_gauge3D (F : (Link3D Ms → G) → ℝ) (h : Site3D Ms → G)
    (V : Link3D Ms → G) : gaugeAvg G F (gauge3D h V) = gaugeAvg G F V := by
  unfold gaugeAvg
  simp_rw [← gauge3D_mul]
  let me : (Site3D Ms → G) ≃ᵐ (Site3D Ms → G) := (Homeomorph.mulRight h).toMeasurableEquiv
  have hmp : MeasurePreserving me (siteHaar3D G Ms) (siteHaar3D G Ms) :=
    measurePreserving_siteHaar3D_mul_right G h
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

lemma abs_gaugeAvg_le {F : (Link3D Ms → G) → ℝ} {ε : ℝ} (h : ∀ V, |F V| ≤ ε)
    (V : Link3D Ms → G) : |gaugeAvg G F V| ≤ ε :=
  abs_integral_le_of_abs_le (siteHaar3D G Ms) fun g ↦ h (gauge3D g V)

/-- The gauge average of functions near an invariant function is as near to it. -/
lemma abs_sub_sum_gaugeAvg_le {κ : Type*} [Fintype κ] {Ψ : (Link3D Ms → G) → ℝ}
    (hΨc : Continuous Ψ)
    (hΨ : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), Ψ (gauge3D g V) = Ψ V)
    {u : κ → (Link3D Ms → G) → ℝ} (hu : ∀ k, Continuous (u k)) (c : κ → ℝ) {ε : ℝ}
    (h : ∀ V, |Ψ V - ∑ k, c k * u k V| ≤ ε) (V : Link3D Ms → G) :
    |Ψ V - ∑ k, c k * gaugeAvg G (u k) V| ≤ ε := by
  have hg : Continuous (fun g : Site3D Ms → G ↦ gauge3D g V) :=
    (continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const)
  have key : gaugeAvg G (fun W ↦ Ψ W - ∑ k, c k * u k W) V =
      Ψ V - ∑ k, c k * gaugeAvg G (u k) V := by
    have h1 : Integrable (fun g : Site3D Ms → G ↦ Ψ (gauge3D g V)) (siteHaar3D G Ms) :=
      integrable_of_continuous _ (hΨc.comp hg)
    have h2 : Integrable (fun g : Site3D Ms → G ↦ ∑ k, c k * u k (gauge3D g V))
        (siteHaar3D G Ms) :=
      integrable_of_continuous _ (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((hu k).comp hg))
    have h3 : ∀ k ∈ (Finset.univ : Finset κ),
        Integrable (fun g : Site3D Ms → G ↦ c k * u k (gauge3D g V)) (siteHaar3D G Ms) :=
      fun k _ ↦ integrable_of_continuous _ (continuous_const.mul ((hu k).comp hg))
    unfold gaugeAvg
    rw [integral_sub h1 h2, integral_finsetSum _ h3]
    simp_rw [integral_const_mul, hΨ]
    rw [integral_const, probReal_univ, one_smul]
  rw [← key]
  exact abs_gaugeAvg_le G h V

/-- The gauge average of a continuous function of a slice, as a slice function. -/
def avgObs (u : C(Link3D Ms → G, ℝ)) : SliceObs G Ms where
  toFun := gaugeAvg G u
  cont := continuous_gaugeAvg G u.continuous
  gauge := fun g V ↦ gaugeAvg_gauge3D G u g V
  B := ‖u‖
  bound := fun V ↦ abs_gaugeAvg_le G (fun W ↦ by
    rw [← Real.norm_eq_abs]
    exact u.norm_coe_le_norm W) V

/-- **`TD1`.** A continuous function of two slices that is gauge invariant in each is, within
`ε` at every pair of slices, a finite sum of products of gauge-invariant slice functions. -/
theorem exists_tensorSum_near (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ Va (gauge3D g Vb) = Φ Va Vb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (fa fb : ι → SliceObs G Ms),
      ∀ Va Vb : Link3D Ms → G, |Φ Va Vb - tensorSum fa fb Va Vb| ≤ ε := by
  obtain ⟨ι, hι, u, v, huv⟩ := exists_isTensorSum_near
    (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2) hΦ hε
  refine ⟨ι, hι, fun k ↦ avgObs G (u k), fun k ↦ avgObs G (v k), fun Va Vb ↦ ?_⟩
  have h1 : ∀ Wa Wb : Link3D Ms → G,
      |Φ Wa Wb - ∑ k, v k Wb * gaugeAvg G (u k) Wa| ≤ ε := by
    intro Wa Wb
    refine abs_sub_sum_gaugeAvg_le G (Ψ := fun W ↦ Φ W Wb)
      (hΦ.comp (continuous_id.prodMk continuous_const)) (fun g W ↦ hΦl g W Wb)
      (fun k ↦ (u k).continuous) (fun k ↦ v k Wb) (fun W ↦ ?_) Wa
    have e : (∑ k, v k Wb * u k W) = ∑ k, u k W * v k Wb :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [e]
    exact huv (W, Wb)
  have h2 : |Φ Va Vb - ∑ k, gaugeAvg G (u k) Va * gaugeAvg G (v k) Vb| ≤ ε := by
    refine abs_sub_sum_gaugeAvg_le G (Ψ := fun W ↦ Φ Va W)
      (hΦ.comp (continuous_const.prodMk continuous_id)) (fun g W ↦ hΦr g Va W)
      (fun k ↦ (v k).continuous) (fun k ↦ gaugeAvg G (u k) Va) (fun W ↦ ?_) Vb
    have e : (∑ k, gaugeAvg G (u k) Va * v k W) = ∑ k, v k W * gaugeAvg G (u k) Va :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [e]
    exact h1 Va W
  exact h2

end Average

/-! ## Section 4 (`TD2`). The inequality for every continuous function of two slices that is
gauge invariant in each -/

section Cluster

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`TD2`. THE INEQUALITY AT THE WILSON MEASURE** for a continuous function of two slices
that is gauge invariant in each, with any bound `C` of the function. -/
theorem wilson_twoSliceFn_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    (Φ : (Link3D Ms → G) → (Link3D Ms → G) → ℝ)
    (hΦ : Continuous (fun p : (Link3D Ms → G) × (Link3D Ms → G) ↦ Φ p.1 p.2))
    (hΦl : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ (gauge3D g Va) Vb = Φ Va Vb)
    (hΦr : ∀ (g : Site3D Ms → G) (Va Vb : Link3D Ms → G), Φ Va (gauge3D g Vb) = Φ Va Vb)
    {C : ℝ} (hC : ∀ Va Vb : Link3D Ms → G, |Φ Va Vb| ≤ C) (n g h g' : ℕ)
    (hL : 2 * (n + 1 + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn Φ n (g + h)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn Φ n) ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn Φ n g) -
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn Φ n) ^ 2) +
        12 * C ^ 2 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) := by
  obtain ⟨δ, hδpos, tδ⟩ : ∃ δ : ℕ → ℝ, (∀ m, 0 < δ m) ∧ Tendsto δ atTop (𝓝 0) :=
    ⟨fun m ↦ 1 / ((m : ℝ) + 1), fun m ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (fun _ ↦ 1) (fun _ ↦ 1))
  have hex : ∀ m : ℕ, ∃ (ι : Type) (_ : Fintype ι) (fa fb : ι → SliceObs G Ms),
      ∀ Va Vb : Link3D Ms → G, |Φ Va Vb - tensorSum fa fb Va Vb| ≤ δ m := fun m ↦
    exists_tensorSum_near G Φ hΦ hΦl hΦr (hδpos m)
  choose ι hι fa fb hnear using hex
  have hnear' : ∀ (m : ℕ) (Va Vb : Link3D Ms → G),
      |tensorSum (fa m) (fb m) Va Vb - Φ Va Vb| ≤ δ m := fun m Va Vb ↦ by
    rw [abs_sub_comm]
    exact hnear m Va Vb
  have hCm : ∀ (m : ℕ) (Va Vb : Link3D Ms → G),
      |tensorSum (fa m) (fb m) Va Vb| ≤ C + δ m := fun m Va Vb ↦ by
    have h3 := abs_le.mp (hnear m Va Vb)
    have h4 := abs_le.mp (hC Va Vb)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hm : ∀ m : ℕ,
      |ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (pairFn (tensorSum (fa m) (fb m)) n (g + h)) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (meanFn (tensorSum (fa m) (fb m)) n) ^ 2| ≤
        (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
            (ymExpect4D G (charPlaq G R) β (cons4 L Ms)
                (pairFn (tensorSum (fa m) (fb m)) n g) -
              ymExpect4D G (charPlaq G R) β (cons4 L Ms)
                (meanFn (tensorSum (fa m) (fb m)) n) ^ 2) +
          12 * (C + δ m) ^ 2 *
            (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) := fun m ↦
    wilson_twoSlice_variance_cluster G R hβ Ms N L hA (fa m) (fb m)
      (add_nonneg hC0 (hδpos m).le) (hCm m) n g h g' hL hg'
  have tb : Tendsto (fun m : ℕ ↦ δ m * (C + δ m) + C * δ m) atTop (𝓝 0) := by
    have h0 := (tδ.mul (tδ.const_add C)).add (tδ.const_mul C)
    have e : (0 : ℝ) * (C + 0) + C * 0 = 0 := by ring
    rw [e] at h0
    exact h0
  have tPair : ∀ x : ℕ, Tendsto (fun m : ℕ ↦ ymExpect4D G (charPlaq G R) β (cons4 L Ms)
      (pairFn (tensorSum (fa m) (fb m)) n x)) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (pairFn Φ n x))) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m ↦ dist_nonneg) (fun m ↦ ?_) tb
    rw [Real.dist_eq]
    exact abs_ymExpect4D_sub_le G hs β (cons4 L Ms)
      (continuous_pairFn (continuous_tensorSum (fa m) (fb m)) n x) (continuous_pairFn hΦ n x)
      (fun U ↦ abs_pairFn_sub_le hC (hnear' m) n x U)
  have tMean : Tendsto (fun m : ℕ ↦ ymExpect4D G (charPlaq G R) β (cons4 L Ms)
      (meanFn (tensorSum (fa m) (fb m)) n)) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (meanFn Φ n))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m ↦ dist_nonneg) (fun m ↦ ?_) tδ
    rw [Real.dist_eq]
    exact abs_ymExpect4D_sub_le G hs β (cons4 L Ms)
      (continuous_meanFn (continuous_tensorSum (fa m) (fb m)) n) (continuous_meanFn hΦ n)
      (fun U ↦ abs_meanFn_sub_le (hnear' m) n U)
  have tC : Tendsto (fun m : ℕ ↦ C + δ m) atTop (𝓝 C) := by
    have h0 := tδ.const_add C
    rw [add_zero] at h0
    exact h0
  have tL := ((tPair (g + h)).sub (tMean.pow 2)).abs
  have tR := (((tPair g).sub (tMean.pow 2)).const_mul
      ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)))).add
    (((tC.pow 2).const_mul 12).mul_const
      ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N)))
  exact le_of_tendsto_of_tendsto tL tR (Filter.Eventually.of_forall hm)

end Cluster

end

#print axioms tensorSubalgebra_separatesPoints
#print axioms exists_isTensorSum_near
#print axioms exists_tensorSum_near
#print axioms wilson_twoSliceFn_variance_cluster

end Aperanton.TwoSliceUniformDensity4D
