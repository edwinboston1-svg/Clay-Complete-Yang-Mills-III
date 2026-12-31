/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Adaptive reveals and separate chain lengths for the starting marks

Root 2950 chooses one legal cell and one chain length. Here the choice among the least
unseen shell cells may depend on the entire finite record. Both branches increase the
seen set. At a live stop, either every local test has equal conditional means or there
is one separated certificate of failed cells, independent of the test. The length used
for a starting mark may depend on its own distance to the changed factors.

The plan and the stopping dichotomy are separate so that another estimate on the same
certificates can use them. The sum uses roots 2947 and 2948 with weight four times θ.
The last section converts the discrete comparison of root 3002 to distance. The two
one-ball estimates remain inputs. No claim about a continuum limit is made.
-/

set_option autoImplicit false

namespace Aperanton.AdaptiveRevealsAndSeparateChainLengths4D

open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells

noncomputable section

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ]
  {C : Cells δ} {T : ℕ} {k : Known δ} {c : δ} {pick : Known δ → Option δ}

/-- The record determines the tie-break. The rule stops only when no legal choice remains. -/
structure Legal (C : Cells δ) (pick : Known δ → Option δ) : Prop where
  choose : ∀ k c, pick k = some c → IsNext C k c
  stop : ∀ k, pick k = none → ∀ c, ¬ IsNext C k c

theorem legal_next (C : Cells δ) : Legal C (next C) :=
  ⟨fun _ _ h ↦ isNext_of_eq h, fun _ h ↦ not_isNext h⟩

theorem Legal.progress (h : Legal C pick) (hC : C.Sits) (hc : pick k = some c) :
    k.seen.card < (k.same (C.ball c) c).seen.card ∧
    k.seen.card < (k.fail (C.ball c) c).seen.card := by
  have hf := (h.choose k c hc).fresh
  exact ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_insert _ _)).2
    ⟨c, Finset.mem_insert_self _ _, hf⟩),
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.subset_union_left).2
      ⟨c, Finset.mem_union_right _ (self_mem_ball hC c), hf⟩)⟩

theorem Legal.stopped (h : Legal C pick) (hk : pick k = none) : next C k = none := by
  cases hn : next C k with
  | none => rfl
  | some a => exact (h.stop k hk a (isNext_of_eq hn)).elim

/-- The possible first marks of a chain. -/
def starts (C : Cells δ) : Finset δ :=
  Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close

open scoped Classical in
/-- Only separated sets can be charged by the one-ball roughness bounds. -/
def certificates (C : Cells δ) (T : ℕ) (d : δ → ℕ) : Finset (Finset δ) :=
  ((starts C).biUnion fun m ↦ C.chains T (d m) m).filter fun U ↦ C.Apart U

variable {d : δ → ℕ}

theorem apart_of_certificate {U : Finset δ} (h : U ∈ certificates C T d) : C.Apart U := by
  classical
  exact (Finset.mem_filter.1 h).2

/-- Geometry alone gives one witness for all tests, before using either probability law. -/
theorem failed_chain (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hk : C.Drawn k.failed)
    (hd : ∀ m ∈ starts C, (d m + 1) * C.reach 0 < C.far m)
    (hm : ∃ m ∈ C.marks k.failed, C.lev m = 0 ∧ C.tow m ≤ C.close) :
    ∃ U ∈ certificates C T d, ∀ a ∈ U, a ∈ k.failed := by
  classical
  obtain ⟨m, hm, hm0, hmt⟩ := hm
  have hs : m ∈ starts C := Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0, hmt⟩
  obtain ⟨hS, hLM⟩ := hk.sound hC hT
  obtain ⟨U, hU, hUL⟩ := (hS.chain m hm hm0 (d m)).resolve_left (not_le.2 (hd m hs))
  refine ⟨U, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨m, hs, hU⟩, ?_⟩,
    fun a ha ↦ (hUL a ha).1⟩
  refine ⟨fun a ha ↦ ?_, fun a ha b hb hne hl ↦ hS.apart a (hLM a (hUL a ha).1) b
    (hLM b (hUL b hb).1) hne hl⟩
  obtain ⟨h4, h5⟩ := hk.off hC a (hUL a ha).1
  obtain ⟨b1, b2, -⟩ := hC.facts 0
  exact ⟨by linarith, h5⟩

variable {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {cl : δ → Set (∀ i, X i)} {w w' : (∀ i, X i) → ℝ≥0∞} {p : ℝ≥0∞}

/-- Extension of the plan of root 2950 to an arbitrary legal tie-break. -/
theorem Legal.plan (h : Legal C pick) (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T)
    (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x) (h2 : Forgets C μ cl w w' p)
    (h2' : Forgets C μ cl w' w p) :
    Plan μ cl w w' C.ball pick (Inv C cl) p := by
  refine ⟨fun k x x' c hI hk ↦ ?_, fun k x x' c hI hk u hL ↦ ?_,
    fun k x x' c hI hk y y' hy hy' _ ↦ ?_, fun k x x' hI a ha ↦ ?_, fun k x x' c hI hk hL ↦
      near_next hC hT hcl hread hw hw' hAB h2 h2' hI (h.choose k c hk) hL⟩
  · have hN := h.choose k c hk
    refine ⟨self_mem_ball hC c, hN.fresh, fun y z hyz hy j hj ↦
      hread j y z (fun i hi ↦ hyz i ?_) (hy j hj)⟩
    rcases reads_ball hC hj hi with h1 | h1
    · rw [h1]
      exact Finset.mem_union_right _ hj
    · exact Finset.mem_union_left _ (hN.low_seen hC hT hI h1).1
  · have hN := h.choose k c hk
    have hr : ReadOff (insert c k.seen) (cl c) := by
      intro y z hyz hy
      refine hread c y z (fun i hi ↦ hyz i ?_) hy
      rcases reads_ball hC (self_mem_ball hC c) hi with h1 | h1
      · rw [h1]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hN.low_seen hC hT hI h1).1
    have hcY : c ∈ k.noted ∪ C.ball c := Finset.mem_union_right _ (self_mem_ball hC c)
    exact hI.same hC hT hread hN (mem_of_mass_ne_zero μ hcY hr hL.1)
      (mem_of_mass_ne_zero μ hcY hr hL.2)
  · have hN := h.choose k c hk
    exact hI.fail hC hT hread hN (hN.free hC hAB).2
      (fun i hi ↦ hy i fun h ↦ (Finset.mem_sdiff.1 h).2 hi)
      (fun i hi ↦ hy' i fun h ↦ (Finset.mem_sdiff.1 h).2 hi)
  · exact (plan_next hC hT hcl hread hw hw' hAB h2 h2').old k x x' hI a ha

variable {A : Type*} [Fintype A] {φ φ' : A → (∀ i, X i) → ℝ≥0∞} {rd : A → Finset δ}

/-- The equality alternative is simultaneous for every local observable. -/
theorem Legal.stop_certificate (h : Legal C pick) (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T)
    (hP : Pair C cl φ φ' rd) (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x)
    (hd : ∀ m ∈ starts C, (d m + 1) * C.reach 0 < C.far m)
    {x x' : ∀ i, X i} (hI : Inv C cl k x x')
    (hL : Live μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) k x x') (hk : pick k = none) :
    (∀ f : (∀ i, X i) → ℝ≥0∞, Measurable f → ∀ rf : Finset δ,
      (∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z) →
      (∀ i ∈ rf, C.tow i ≤ C.wide 0) →
      given μ cl (fun y ↦ f y * ∏ a, φ a y) (fun y ↦ ∏ a, φ a y) k x =
        given μ cl (fun y ↦ f y * ∏ a, φ' a y) (fun y ↦ ∏ a, φ' a y) k x') ∨
    ∃ U ∈ certificates C T d, ∀ a ∈ U, a ∈ k.failed := by
  rcases stop_cases (h.stopped hk) with hm | ⟨hsafe, hall⟩
  · exact Or.inr (failed_chain hC hT hI.drawn hd hm)
  · exact Or.inl fun _ hf _ hfr hrf ↦ hP.stop_eq hC hT hI hL hsafe hall hAB hf hfr hrf

/-- Sum each chain at its own length. A repeated witness is charged at most once on the left. -/
theorem sum_certificates_le {K N : ℕ} (hK : ∀ m, (C.kids m).card ≤ K)
    (hN : ∀ x, (C.mates x).card ≤ N) {θ : ℝ≥0∞} (hKN : 16 * K * N * θ ≤ 1)
    (T : ℕ) (d : δ → ℕ) :
    ∑ U ∈ certificates C T d, (4 * θ) ^ U.card ≤
      ∑ m ∈ starts C, 8 * θ * (8 * N * θ) ^ d m := by
  classical
  have ht : 4 * K * N * (4 * θ) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hKN
    ring
  calc
    _ ≤ ∑ U ∈ (starts C).biUnion (fun m ↦ C.chains T (d m) m), (4 * θ) ^ U.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by simp
    _ ≤ ∑ m ∈ starts C, ∑ U ∈ C.chains T (d m) m, (4 * θ) ^ U.card := sum_biUnion_le _ _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun m _ ↦ (sum_chains_le hK hN ht T (d m) m).trans_eq ?_
      rw [show 2 * (4 * θ) = 8 * θ by ring,
        show (N : ℝ≥0∞) * (8 * θ) = 8 * N * θ by ring]

/-- Adaptive comparison. One stride of clearance everywhere suffices for the plan.
Each extra stride is tested separately at the starting mark that uses it. -/
theorem Legal.adaptive_le (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x)
    (hd : ∀ m ∈ starts C, (d m + 1) * C.reach 0 < C.far m)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        ∑ m ∈ starts C, 8 * θ * (8 * N * θ) ^ d m := by
  classical
  obtain ⟨x₀⟩ : Nonempty (∀ i, X i) :=
    ⟨fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some⟩
  have hI0 : Inv C cl ⟨∅, ∅, []⟩ x₀ x₀ := by
    refine ⟨Drawn.nil, fun j hj ↦ ?_, fun j hj ↦ ?_, fun a ha ↦ ?_, fun y hy ↦ ?_⟩
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd hj (Finset.notMem_empty j)
    · exact absurd ha List.not_mem_nil
    · rcases hy with h3 | h3
      · exact absurd h3 (Finset.notMem_empty y)
      · exact absurd h3 (Finset.notMem_empty y)
  have hlow : ∀ (k : Known δ) (x x' : ∀ i, X i), Inv C cl k x x' → ∀ a ∈ k.failed,
      x ∈ allClean cl (C.low a) ∧ x' ∈ allClean cl (C.low a) ∧
        ReadOff k.seen (allClean cl (C.low a)) := by
    intro k x x' hI a ha
    obtain ⟨-, h3, h4, h5⟩ := hI.low a ha
    exact ⟨h4, h5, fun y z hyz hy j hj ↦ hP.clean_read j y z
      (fun i hi ↦ hyz i (hI.reads j (h3 hj) hi)) (hy j hj)⟩
  refine le_trans ?_ (add_le_add le_rfl (sum_certificates_le hK hN hKN T d))
  refine mean_le_of_plan hP.clean_meas hP.weight hP.weight'
    (h.plan hC hT hP.clean_meas hP.clean_read hP.weight hP.weight' hAB h2 h2') hlow hf hf1
    ?_ hθ hp hq
    (fun _ hS _ hF ↦ rough_family hC hP.clean_meas hP.clean_read hP.weight h1
      (apart_of_certificate hS) hF)
    (fun _ hS _ hF ↦ rough_family hC hP.clean_meas hP.clean_read hP.weight' h1'
      (apart_of_certificate hS) hF) hI0 h0 h0'
  intro k x x' hI hL hk
  exact (h.stop_certificate hC hT hP hAB hd hI hL hk).imp_left fun he ↦
    (he f hf rf hfr hrf).le

/-- Taking a common length recovers the constant of root 2950 for every legal schedule. -/
theorem Legal.uniform_le (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N J n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    (hAB : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    (∫⁻ y, f y * ∏ a, φ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, φ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ) +
        J * (8 * θ * (8 * N * θ) ^ n) := by
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have hAB' : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x := fun x hx ↦ by
    have h3 := hAB x hx
    have h4 : 0 ≤ (n : ℝ) * C.reach 0 := mul_nonneg (Nat.cast_nonneg n) hr.le
    linarith
  have hd : ∀ m ∈ starts C, (n + 1) * C.reach 0 < C.far m :=
    fun m hm ↦ hAB m (Finset.mem_filter.1 hm).2.2
  refine (h.adaptive_le (d := fun _ ↦ n) hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN
    hAB' hd hf hf1 hfr hrf h0 h0').trans (add_le_add le_rfl ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' (Nat.cast_le.2 hJ) le_rfl

/-- Normalize each weight by its own mass, as in the conditional tower comparison. -/
def mean (μ : ∀ i, Measure (X i)) (w f : (∀ i, X i) → ℝ≥0∞) : ℝ :=
  ((∫⁻ y, f y * w y ∂Measure.pi μ) / (∫⁻ y, w y ∂Measure.pi μ)).toReal

omit [DecidableEq δ] [PseudoMetricSpace δ] [∀ i, IsProbabilityMeasure (μ i)] in
/-- A bounded test ensures that the quotient is finite. -/
theorem ratio_finite (μ : ∀ i, Measure (X i)) (w : (∀ i, X i) → ℝ≥0∞)
    {f : (∀ i, X i) → ℝ≥0∞} (hf1 : ∀ y, f y ≤ 1) :
    (∫⁻ y, f y * w y ∂Measure.pi μ) / (∫⁻ y, w y ∂Measure.pi μ) ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  exact lintegral_mono fun y ↦ (mul_le_mul' (hf1 y) le_rfl).trans_eq (one_mul _)

/-- Interchange the two laws, keeping the same geometric sum. -/
theorem Legal.adaptive_abs (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x)
    (hd : ∀ m ∈ starts C, (d m + 1) * C.reach 0 < C.far m)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    |mean μ (fun y ↦ ∏ a, φ a y) f - mean μ (fun y ↦ ∏ a, φ' a y) f| ≤
      ∑ m ∈ starts C, 8 * θ.toReal * (8 * N * θ.toReal) ^ d m := by
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top hθ
  have hfin : ∀ m ∈ starts C, 8 * θ * (8 * N * θ) ^ d m ≠ ∞ := by
    intro m _
    finiteness
  have hs := ENNReal.sum_ne_top.2 hfin
  have hleft := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ratio_finite μ (fun y ↦ ∏ a, φ' a y) hf1, hs⟩)
    (h.adaptive_le hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN hAB hd hf hf1 hfr hrf h0 h0')
  have hright := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ratio_finite μ (fun y ↦ ∏ a, φ a y) hf1, hs⟩)
    (h.adaptive_le hC hT hP.symm h1' h1 h2' h2 hp hq hθ hK hN hKN hAB hd hf hf1 hfr hrf h0' h0)
  rw [ENNReal.toReal_add (ratio_finite μ _ hf1) hs, ENNReal.toReal_sum hfin] at hleft hright
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] at hleft hright
  unfold mean
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.2 hleft, sub_le_iff_le_add'.2 hright⟩

/-- The largest usable index for a strict separation. At integral distance in strides,
one has to subtract two from that integer. -/
def depth (x : ℝ) : ℕ := ⌈x⌉₊ - 2

theorem depth_spec {x : ℝ} (hx : 1 < x) :
    (depth x : ℝ) + 1 < x ∧ x ≤ (depth x : ℝ) + 2 := by
  have hc : 1 < ⌈x⌉₊ := by
    exact_mod_cast (hx.trans_le (Nat.le_ceil x))
  unfold depth
  rw [Nat.cast_sub (show 2 ≤ ⌈x⌉₊ from hc), Nat.cast_ofNat]
  constructor
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  · linarith [Nat.le_ceil x]

theorem half_of_small {K N : ℕ} {θ : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ θ)
    (hsmall : 16 * K * N * θ ≤ 1) : 8 * N * θ ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * (N : ℝ) * θ by positivity)
  linarith

/-- This also covers zero error, without taking a logarithm of zero. -/
theorem pow_depth_le {x b : ℝ} (hx : 1 < x) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    b ^ depth x ≤ Real.exp ((2 - x) * Real.log 2) := by
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  refine (pow_le_pow_left₀ hb hb' (depth x)).trans ?_
  rw [← he, ← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right (depth_spec hx).2
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith


/-- The two distances in the tower are distances to A and B. The triangle inequality
supplies hgap. The case of an empty change set is immediate from equal laws. -/
theorem Legal.layer (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N J n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    {D : ℝ} (hgap : ∀ x, D ≤ C.tow x + C.far x)
    (hD : (n + 1) * C.reach 0 + C.close < D)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    |mean μ (fun y ↦ ∏ a, φ a y) f - mean μ (fun y ↦ ∏ a, φ' a y) f| ≤
      J * (8 * θ.toReal * (8 * N * θ.toReal) ^ n) := by
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have hab : ∀ x, C.tow x ≤ C.close → (n + 1) * C.reach 0 < C.far x := by
    intro x hx
    linarith [hgap x]
  have ha : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x := by
    intro x hx
    linarith [hab x hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
  refine (h.adaptive_abs (d := fun _ ↦ n) hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN ha
    (fun m hm ↦ hab m (Finset.mem_filter.1 hm).2.2) hf hf1 hfr hrf h0 h0').trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hJ) (by positivity)

/-- Constant side and radius, with the counting and spacing interfaces of roots 3001
and 3002 expanded. Here a is the cardinality of the support on the coarsest lattice.
For Wilson weights use tower_pair, prod_ofReal_factor and ofReal_towerMean. -/
theorem Legal.tower_layer (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {L R S a n : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ 85 * (2 * (R * (484 + L)) + 1) ^ 4)
    (hN : ∀ m, (C.mates m).card ≤ 85 * (2 * ((18 * (S + 1) + 3) * 484 * R) + 1) ^ 4)
    (hJ : (starts C).card ≤ a * (85 * (2 * ((19 * (S + 1) + 2) * 484 * R) + 1) ^ 4))
    (hKN : 16 * ((85 * (2 * (R * (484 + L)) + 1) ^ 4 : ℕ) : ℝ≥0∞) *
      ((85 * (2 * ((18 * (S + 1) + 3) * 484 * R) + 1) ^ 4 : ℕ) : ℝ≥0∞) * θ ≤ 1)
    (hr : C.reach 0 = (18 * (S + 1) + 3) * (484 * R / (L : ℝ)))
    (hm : C.close = (19 * (S + 1) + 2) * (484 * R / (L : ℝ)))
    {D : ℝ} (hgap : ∀ x, D ≤ C.tow x + C.far x)
    (hD : (n + 1) * ((18 * (S + 1) + 3) * (484 * R / (L : ℝ))) +
      (19 * (S + 1) + 2) * (484 * R / (L : ℝ)) < D)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    |mean μ (fun y ↦ ∏ i, φ i y) f - mean μ (fun y ↦ ∏ i, φ' i y) f| ≤
      ((a * (85 * (2 * ((19 * (S + 1) + 2) * 484 * R) + 1) ^ 4) : ℕ) : ℝ) *
        (8 * θ.toReal *
          (8 * ((85 * (2 * ((18 * (S + 1) + 3) * 484 * R) + 1) ^ 4 : ℕ) : ℝ) * θ.toReal) ^ n) :=
  h.layer hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN hJ hgap
    (n := n) (by rw [hr, hm]; exact hD) hf hf1 hfr hrf h0 h0'

/-- A separate exponential for every possible starting mark. The sum remembers that
some marks near the observable may be much farther from the changed factors than others. -/
theorem Legal.distance (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (h1 : RoughRare C μ cl (fun y ↦ ∏ a, φ a y) q)
    (h1' : RoughRare C μ cl (fun y ↦ ∏ a, φ' a y) q)
    (h2 : Forgets C μ cl (fun y ↦ ∏ a, φ a y) (fun y ↦ ∏ a, φ' a y) p)
    (h2' : Forgets C μ cl (fun y ↦ ∏ a, φ' a y) (fun y ↦ ∏ a, φ a y) p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N : ℕ}
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hAB : ∀ x, C.tow x ≤ C.close → C.reach 0 < C.far x)
    (hpos : 1 ≤ K)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, ∏ a, φ a y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, ∏ a, φ' a y ∂Measure.pi μ ≠ 0) :
    |mean μ (fun y ↦ ∏ a, φ a y) f - mean μ (fun y ↦ ∏ a, φ' a y) f| ≤
      ∑ m ∈ starts C, 8 * θ.toReal * Real.exp ((2 - C.far m / C.reach 0) * Real.log 2) := by
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have hx : ∀ m ∈ starts C, 1 < C.far m / C.reach 0 := by
    intro m hm
    rw [lt_div_iff₀ hr, one_mul]
    exact hAB m (Finset.mem_filter.1 hm).2.2
  have hd : ∀ m ∈ starts C, ((depth (C.far m / C.reach 0) : ℝ) + 1) * C.reach 0 < C.far m :=
    fun m hm ↦ (lt_div_iff₀ hr).1 (depth_spec (hx m hm)).1
  have ht := ENNReal.toReal_mono ENNReal.one_ne_top hKN
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one] at ht
  have hb := half_of_small hpos ENNReal.toReal_nonneg ht
  refine (h.adaptive_abs (d := fun m ↦ depth (C.far m / C.reach 0)) hC hT hP h1 h1' h2 h2'
    hp hq hθ hK hN hKN hAB hd hf hf1 hfr hrf h0 h0').trans ?_
  exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
    (pow_depth_le (hx m hm) (by positivity) hb) (by positivity)

/-- Numerical consequence of the two-level condition of root 2982 for a constant profile.
The parent count and the next mate count can have different indices. -/
theorem constant_profile {K N : ℕ → ℕ} {θ : ℝ} (ht : 0 ≤ θ)
    (hs : ∀ i, 16 * (K i : ℝ) * N (i + 1) * θ ≤ 1) (i : ℕ) :
    16 * (K i : ℝ) * N (i + 1) * θ ^ 2 ≤ θ := by
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hs i) ht).trans_eq (one_mul _)

/-- From the discrete estimate of root 3002 to physical distance. Take u and v to be
the tower means, J the number of starts allowed, N the first mate count, r the stride,
M the margin and D a lower bound on every distance between the two sets. The hypothesis
on the first mate count is explicit even when finer levels have different parameters. -/
theorem distance_of_tower_bound {u v J θ r M D : ℝ} {N : ℕ}
    (hJ : 0 ≤ J) (ht : 0 ≤ θ) (hr : 0 < r) (hD : M + r < D)
    (hb : 8 * N * θ ≤ 1 / 2)
    (hstep : ∀ n : ℕ, (n + 1) * r + M < D → |u - v| ≤ J * (8 * θ * (8 * N * θ) ^ n)) :
    |u - v| ≤ J * (8 * θ * Real.exp ((2 - (D - M) / r) * Real.log 2)) := by
  have hx : 1 < (D - M) / r := (lt_div_iff₀ hr).2 (by linarith)
  have hn := (lt_div_iff₀ hr).1 (depth_spec hx).1
  refine (hstep (depth ((D - M) / r)) (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_depth_le hx (by positivity) hb) (by positivity)) hJ

/-- The interface for two real tower means. The product identities and quotient identities
are separate inputs so the normalizers of the two fields need never agree. Root 3002
supplies these identities for its Wilson density. -/
theorem Legal.normalized_distance (h : Legal C pick)
    (hC : C.Sits) (hT : ∀ x, C.lev x ≤ T) (hP : Pair C cl φ φ' rd) {p q θ : ℝ≥0∞}
    (hw : (fun y ↦ ∏ a, φ a y) = w) (hw' : (fun y ↦ ∏ a, φ' a y) = w')
    (h1 : RoughRare C μ cl w q)
    (h1' : RoughRare C μ cl w' q)
    (h2 : Forgets C μ cl w w' p)
    (h2' : Forgets C μ cl w' w p)
    (hp : p ≤ θ ^ 3) (hq : q ≤ θ ^ 3) (hθ : θ ≤ 1) {K N J : ℕ} (hk : 1 ≤ K)
    (hK : ∀ m, (C.kids m).card ≤ K) (hN : ∀ x, (C.mates x).card ≤ N)
    (hKN : 16 * K * N * θ ≤ 1)
    (hJ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J)
    {D : ℝ} (hgap : ∀ x, D ≤ C.tow x + C.far x)
    (hD : C.close + C.reach 0 < D)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0)
    (h0 : ∫⁻ y, w y ∂Measure.pi μ ≠ 0) (h0' : ∫⁻ y, w' y ∂Measure.pi μ ≠ 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : (∫⁻ y, f y * w y ∂Measure.pi μ) / (∫⁻ y, w y ∂Measure.pi μ) = ENNReal.ofReal u)
    (hv' : (∫⁻ y, f y * w' y ∂Measure.pi μ) / (∫⁻ y, w' y ∂Measure.pi μ) = ENNReal.ofReal v) :
    |u - v| ≤ J * (8 * θ.toReal *
      Real.exp ((2 - (D - C.close) / C.reach 0) * Real.log 2)) := by
  have hr : 0 < C.reach 0 := by
    obtain ⟨b1, b2, -⟩ := hC.facts 0
    unfold reach
    linarith
  have ht := ENNReal.toReal_mono ENNReal.one_ne_top hKN
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one] at ht
  refine distance_of_tower_bound (Nat.cast_nonneg J) ENNReal.toReal_nonneg hr hD
    (half_of_small hk ENNReal.toReal_nonneg ht) ?_
  intro n hn
  subst w w'
  have hbound := h.layer hC hT hP h1 h1' h2 h2' hp hq hθ hK hN hKN hJ hgap hn
    hf hf1 hfr hrf h0 h0'
  unfold mean at hbound
  rwa [hu', hv', ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv] at hbound

end

end Aperanton.AdaptiveRevealsAndSeparateChainLengths4D
