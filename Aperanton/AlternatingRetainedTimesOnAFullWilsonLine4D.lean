import Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D

/-!
# Alternating retained times on a full Wilson line

Integrate the interiors of all complete gaps. Put the final incomplete
part in the same group as its left endpoint. Its density then cancels
in the comparison. This works for every strip length, including one
shorter than the chosen spacing.
-/

noncomputable section

open MeasureTheory Finset
open Filter (atTop eventually_ge_atTop)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route CutBound bill mark patch patch_empty used sum_mark norm_pos allowance comparison_budget)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D
  (ShortRuns retained_sets)
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D
open Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D
open Aperanton.LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D
  (K Positive Cross Piece line step_positive positive_product spacing spacing_pos spaced)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (lowTrace)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D

set_option synthInstance.maxSize 512

def kept (d N p : ℕ) := (Ioo 0 N).filter fun i ↦ (d ∣ i ∨ N / d * d ≤ i) ∧ i / d % 2 = p

def hidden (d k : ℕ) := (Ioo 0 (k * d)).filter fun i ↦ ¬d ∣ i

variable {N d k : ℕ}

theorem kept_sub (d N p : ℕ) : kept d N p ⊆ Ioo 0 N := filter_subset _ _

theorem separate (d N : ℕ) : Disjoint (kept d N 1) (kept d N 0) := by
  refine disjoint_left.mpr fun i hi hj ↦ ?_
  exact one_ne_zero ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)

theorem hidden_sub (d k : ℕ) : hidden d k ⊆ Ioo 0 (k * d) := filter_subset _ _

theorem hidden_kept (d N : ℕ) : Ioo 0 N \ (kept d N 1 ∪ kept d N 0) = hidden d (N / d) := by
  ext i
  constructor
  · intro h
    obtain ⟨hi,hn⟩ := mem_sdiff.mp h
    have hh : ¬ (d ∣ i ∨ N / d * d ≤ i) := by
      intro hu
      apply hn
      by_cases h₀ : i / d % 2 = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hu,h₀⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,hu,by omega⟩)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp hi).1,
      lt_of_not_ge (fun h ↦ hh (.inr h))⟩, fun h ↦ hh (.inl h)⟩
  · intro h
    obtain ⟨hi,hn⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    have hh (p : ℕ) (hx : i ∈ kept d N p) : False :=
      (mem_filter.mp hx).2.1.elim hn hu.not_ge
    exact mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨hl,hu.trans_le (Nat.div_mul_le_self _ _)⟩,
      fun hx ↦ (mem_union.mp hx).elim (hh _) (hh _)⟩

theorem gap_free (hd : 0 < d) {i : ℕ} (h : i ∈ Ioo (k * d) (k * d + d)) :
    ¬d ∣ i := by
  have hi := mem_Ioo.mp h
  rintro ⟨m,rfl⟩
  have hn : k < m := by
    rw [mul_comm d m] at hi
    exact lt_of_mul_lt_mul_right hi.1 hd.le
  have hh := Nat.mul_le_mul_right d hn
  rw [Nat.succ_mul, mul_comm m d] at hh
  exact hi.2.not_ge hh

theorem hidden_add (hd : 0 < d) (k : ℕ) :
    hidden d (k + 1) = hidden d k ∪ Ioo (k * d) (k * d + d) := by
  ext i
  have hh : k * d < i → i < k * d + d → ¬d ∣ i :=
    fun a b ↦ gap_free hd (mem_Ioo.mpr ⟨a,b⟩)
  have hl : i = k * d → d ∣ i := fun h ↦ h.symm ▸ dvd_mul_left _ _
  simp only [hidden, mem_filter, mem_union, mem_Ioo, Nat.succ_mul]
  omega

theorem two_marks (hd : 0 < d) (i : ℕ) {p : ℕ} (hp : p ≤ 1) :
    ∃ r, i ≤ r * d ∧ r * d ≤ i + 2 * d ∧ r % 2 = p := by
  have ha := Nat.div_mul_le_self i d
  have hb : i < (i / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at hb
  by_cases h : (i / d + 1) % 2 = p
  · exact ⟨i / d + 1, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega, h⟩
  · exact ⟨i / d + 2, by rw [add_mul]; omega, by rw [add_mul]; omega, by omega⟩

theorem short_runs (hd : 0 < d) (N : ℕ) {p : ℕ} (hp : p ≤ 1) :
    ShortRuns (Ioo 0 N \ kept d N p) ((2 * d : ℕ) : ℝ) := by
  intro i j hij
  suffices (Icc i j).card ≤ 2 * d by exact_mod_cast this
  rw [Nat.card_Icc]
  by_contra! he
  obtain ⟨r,hl,hu,hr⟩ := two_marks hd i hp
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (hij (mem_Icc.mpr (show i ≤ r * d ∧ r * d ≤ j by omega)))
  exact hn (mem_filter.mpr ⟨hm, Or.inl (dvd_mul_left _ _),
    by rw [Nat.mul_div_cancel _ hd]; exact hr⟩)

local notation "pieces" => Aperanton.IntegrationOfTheStapledWilsonLineBetweenRetainedTimes4D.chain
local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "Z" => Link3D S
local notation "Ω" => History S N
local notation "X" => Config S
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

theorem product_bound {a b c d u v : ℝ} (ha : a ≤ u * b) (hc : c ≤ v * d)
    (hc' : 0 ≤ c) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    a * c ≤ u * v * (b * d) :=
  (mul_le_mul ha hc hc' (mul_nonneg hu hb)).trans_eq (mul_mul_mul_comm u b v d)

omit [∀ i, NeZero (S i)] in
theorem multiply_cut {r : Route S} {s u : Finset ℕ} {f g : Ω → ℝ} {a b : ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (ha : 0 ≤ a)
    (h : CutBound r s f u a) (h' : CutBound r s g u b) :
    CutBound r s (fun x ↦ f x * g x) u (a * b) := by
  intro x y
  rw [mul_mul_mul_comm, mul_mul_mul_comm (f x)]
  exact product_bound (h x y) (h' x y) (mul_pos (hg _) (hg _)).le ha
    (mul_pos (hf _) (hf _)).le

variable (e : Link3D S)

omit [∀ i, NeZero (S i)] in
theorem split_spin {s v : Finset ℕ} (hv : v ⊆ s) (a b : Ω) {i : ℕ} (hi : i ≤ N) :
    let S' := spin e (patch (straight e) s a b) i
    spin e (patch (straight e) v a b) i = (if i ∈ v then S' else spin e a i) ∧
    spin e (patch (straight e) (s \ v) a b) i = (if i ∈ v then spin e a i else S') := by
  simp only [spin_patch e _ _ _ hi, mem_sdiff]
  by_cases h : i ∈ v
  · simp [h, hv h]
  · simp [h]

omit [∀ i, NeZero (S i)] in
theorem kernel_cut {s v : Finset ℕ} (hv : v ⊆ s) {P : K} (hP : Positive P)
    {a : ℝ} (ha : 1 ≤ a) (h : Cross a P) {l m : ℕ} (hl : l ≤ N) (hm : m ≤ N) :
    CutBound (straight e) s (fun b : Ω ↦ P (spin e b l) (spin e b m)) v a := by
  intro b c
  obtain ⟨h₁,h₂⟩ := split_spin e hv b c hl
  obtain ⟨h₃,h₄⟩ := split_spin e hv b c hm
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  let z := patch (straight e) s b c
  have hn := le_mul_of_one_le_left
    (mul_pos (hP.2 (spin e b l) (spin e b m)) (hP.2 (spin e z l) (spin e z m))).le ha
  by_cases hu : l ∈ v <;> by_cases hw : m ∈ v <;> simp only [hu,hw,ite_true,ite_false]
  · rw [mul_comm]
    exact hn
  · rw [mul_comm]
    exact h _ _ _ _
  · exact h _ _ _ _
  · exact hn

variable (t : ℝ) (H : Environment)

def prefixLaw (d k : ℕ) (a : Ω) :=
  marginal (straight e) (hidden d k) (density t H e 0 (k * d)) a

theorem prefix_pos (d k : ℕ) (a : Ω) : 0 < prefixLaw e t H d k a :=
  norm_pos _ _ (density_cont _ _ _ _ _) (fun _ ↦ stretch_pos _ _ _ _ _) _

theorem prefix_zero (d : ℕ) (a : Ω) : prefixLaw e t H d 0 a = 1 := by
  simp [prefixLaw, marginal, density, stretch, probReal_univ]

theorem prefix_next (hd : 0 < d) (hk : k * d + d ≤ N) (a : Ω) :
    prefixLaw e t H d (k + 1) a =
      prefixLaw e t H d k a * gap t H e (k * d) d a := by
  have hh := gap_cut t H e (l := 0) (n := k * d) (m := d) (by omega : 0 + k * d + d ≤ N)
    (show hidden d k ⊆ Ioo 0 (0 + k * d) by rw [zero_add]; exact hidden_sub _ _)
    Subset.rfl a
  simpa only [prefixLaw, gap, hidden_add hd, zero_add, Nat.succ_mul] using hh

def Uniform (t a : ℝ) (n : ℕ) := ∀ p : ℕ → Piece, Cross a (line t p n)

theorem gap_bound {s v : Finset ℕ} (hv : v ⊆ s) {n l : ℕ} {a : ℝ}
    (ha : 1 ≤ a) (h : Uniform t a n) (hl : l + 4 * (n + 1) ≤ N) :
    CutBound (straight e) s (gap (N := N) t H e l (4 * (n + 1))) v a := by
  have hp : Positive (line t (pieces t H l) n) :=
    positive_product (fun i ↦ step_positive t (pieces t H l i)) n
  have hg := gap_line t H e l n hl
  intro b c
  simp only [hg _]
  exact kernel_cut e hv hp ha (h _) (show l ≤ N by omega) hl b c

theorem prefix_cut {s v : Finset ℕ} (hv : v ⊆ s) {a : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (h : Uniform t a n) (hd : d = 4 * (n + 1)) (hk : k * d ≤ N) :
    CutBound (straight e) s (prefixLaw (N := N) e t H d k) v (a ^ k) := by
  induction k with
  | zero =>
    intro b c
    simp only [prefix_zero, pow_zero, mul_one, le_refl]
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    have hd' : 0 < d := by omega
    have hp := ih (show k * d ≤ N by omega)
    have hg : CutBound (straight e) s (gap (N := N) t H e (k * d) d) v a := by
      subst d
      exact gap_bound e t H hv ha h hk
    have hm := multiply_cut (prefix_pos e t H d k)
      (show ∀ x : Ω, 0 < gap t H e (k * d) d x from
        fun x ↦ norm_pos _ _ (density_cont t H e (k * d) d)
          (fun _ ↦ stretch_pos _ _ _ _ _) x)
      (pow_nonneg (zero_le_one.trans ha) k) hp hg
    intro b c
    simp only [prefix_next e t H hd' hk, pow_succ]
    exact hm b c

def tailLaw (d : ℕ) (a : Ω) :=
  density t H e (N / d * d) (N - N / d * d) a

omit [∀ i, NeZero (S i)] in
theorem tail_pos (d : ℕ) (a : Ω) : 0 < tailLaw e t H d a := stretch_pos _ _ _ _ _

omit [∀ i, NeZero (S i)] in
theorem tail_eq (d : ℕ) (a b : Ω) {u v : Finset ℕ}
    (h : ∀ i, N / d * d ≤ i → i ≤ N → (i ∈ u ↔ i ∈ v)) :
    tailLaw e t H d (patch (straight e) u a b) =
      tailLaw e t H d (patch (straight e) v a b) := by
  have hi := Nat.div_mul_le_self N d
  exact density_patch t H e (by omega) (fun i hl hu ↦ h i hl (by omega)) a b

omit [∀ i, NeZero (S i)] in
theorem tail_cut (d : ℕ) :
    CutBound (straight e) (Ioo 0 N) (tailLaw (N := N) e t H d) (kept d N 0) 1 := by
  intro a b
  have hs (i : ℕ) (hl : N / d * d ≤ i) (hu : i ≤ N) :
      i ∈ kept d N 0 ↔ i ∈ Ioo 0 N ∧ N / d % 2 = 0 := by
    have hi : N / d ≤ i / d := by
      by_cases hd : d = 0
      · simp [hd]
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr hl
    have he := hi.antisymm (Nat.div_le_div_right hu)
    simp only [kept, mem_filter, hl, or_true, true_and]
    rw [he]
  by_cases hp : N / d % 2 = 0
  · have h₁ := tail_eq e t H d a b (u := kept d N 0) (v := Ioo 0 N)
      (fun i hi hj ↦ by rw [hs i hi hj]; simp [hp])
    have h₂ := tail_eq e t H d a b (u := Ioo 0 N \ kept d N 0) (v := ∅)
      (fun i hi hj ↦ by simp only [mem_sdiff,hs i hi hj]; simp [hp])
    rw [h₁,h₂,patch_empty,one_mul,mul_comm]
  · have h₁ := tail_eq e t H d a b (u := kept d N 0) (v := ∅)
      (fun i hi hj ↦ by rw [hs i hi hj]; simp [hp])
    have h₂ := tail_eq e t H d a b (u := Ioo 0 N \ kept d N 0) (v := Ioo 0 N)
      (fun i hi hj ↦ by simp only [mem_sdiff,hs i hi hj]; simp [hp])
    rw [h₁,h₂,patch_empty,one_mul]

theorem density_law (d : ℕ) (a : Ω) :
    marginal (straight e) (hidden d (N / d)) (density t H e 0 N) a =
    prefixLaw e t H d (N / d) a * tailLaw e t H d a := by
  have hi := Nat.div_mul_le_self N d
  have he := gap_cut t H e (l := 0) (n := N / d * d) (m := N - N / d * d)
    (by omega : 0 + N / d * d + (N - N / d * d) ≤ N)
    (show hidden d (N / d) ⊆ Ioo 0 (0 + N / d * d) by
      rw [zero_add]; exact hidden_sub _ _) (empty_subset _) a
  have hz : marginal (straight e) ∅ (density t H e (N / d * d) (N - N / d * d)) a =
      tailLaw e t H d a := by
    simp [marginal,patch_empty,tailLaw,probReal_univ]
  simpa only [union_empty, zero_add, Nat.add_sub_of_le hi, hz, prefixLaw] using he

theorem density_cut {a : ℝ} {n : ℕ} (ha : 1 ≤ a) (h : Uniform t a n)
    (hd : d = 4 * (n + 1)) (hk : a ^ (N / d) ≤ 2) :
    CutBound (straight e) (Ioo 0 N)
      (marginal (straight e) (hidden d (N / d)) (density (N := N) t H e 0 N))
      (kept d N 0) 2 := by
  have hh := prefix_cut e t H (kept_sub d N 0) ha h hd (Nat.div_mul_le_self N d)
  have hp := multiply_cut (prefix_pos e t H d (N / d)) (tail_pos e t H d)
      (pow_nonneg (zero_le_one.trans ha) _) hh (tail_cut e t H d)
  intro b c
  simp only [density_law]
  exact (hp b c).trans (mul_le_mul_of_nonneg_right ((mul_one _).le.trans hk)
    (mul_pos (mul_pos (prefix_pos _ _ _ _ _ _) (tail_pos _ _ _ _ _))
      (mul_pos (prefix_pos _ _ _ _ _ _) (tail_pos _ _ _ _ _))).le)

variable {j : ℕ} {m : ℕ} {c : Modes S m} {β : ℝ} (ht : 0 ≤ β)
    (hc : gramEig G S R β m c = gramTopEig G S R β m) (x : Config S)

local notation "Q" => cylinder ht hc x N

theorem hidden_interior (d N : ℕ) : hidden d (N / d) ⊆ Ioo 0 N := by
  intro i hi
  have hh := mem_Ioo.mp (hidden_sub _ _ hi)
  exact mem_Ioo.mpr ⟨hh.1, hh.2.trans_le (Nat.div_mul_le_self _ _)⟩

private theorem fixed_density {u v w z C a : ℝ} (h : u * v ≤ a * (w * z)) :
    C * u * (C * v) ≤ a * (C * w * (C * z)) := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm C w, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)

theorem actual_cut (hS : ∀ i, 2 ≤ S i) {a : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (h : Uniform β a n) (hd : d = 4 * (n + 1)) (hk : a ^ (N / d) ≤ 2) :
    CutBound (straight e) (Ioo 0 N) (marginal (straight e) (hidden d (N / d)) Q)
      (kept d N 0) 2 := by
  intro b z
  obtain ⟨A,C,_,he⟩ := cylinder_representation hS e ht hc x b
  let f := density (N := N) β A e 0 N
  have hh (y : Ω) (hy : Same e b y) :
      marginal (straight e) (hidden d (N / d)) Q y =
        C * marginal (straight e) (hidden d (N / d)) f y := by
    unfold marginal
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p ↦ he _ (hy.patch_right (hidden_interior d N) p))
  have hb := Same.refl e b
  rw [hh _ (hb.patch_right (kept_sub d N 0) z), hh _ (hb.patch_right sdiff_subset z),
    hh _ hb, hh _ (hb.patch_right Subset.rfl z)]
  exact fixed_density (density_cut e β A ha h hd hk b z)

theorem actual_bill (hS : ∀ i, 2 ≤ S i) {a b : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (h : Uniform β a n) (hd : d = 4 * (n + 1)) (hk : a ^ (N / d) ≤ 2)
    (hb : ((2 * d : ℕ) : ℝ) ≤ b)
    (f : C(Ω, ℝ)) (F : Bond S N → C(Ω, ℝ)) (hF : ∀ i, Hidden N i (F i)) :
    bill (straight e) (Ioo 0 N) Q f ≤ 16 * (b *
      (4 * Real.exp (8 * β) *
        ∑ i ∈ Ioo 0 N, cost πN Q f (F (mark N (straight e) i)))) := by
  have hp : 0 < d := by omega
  refine retained_sets (straight e) ht hc x Subset.rfl (kept_sub d N 0) (separate d N)
    ((Nat.cast_nonneg _).trans hb)
    (fun i l hi ↦ (short_runs hp N (le_refl 1) i l hi).trans hb)
    (fun i l hi ↦ (short_runs hp N (Nat.zero_le 1) i l hi).trans hb) ?_ f F hF
  rw [hidden_kept]
  exact actual_cut e ht hc x hS ha h hd hk

theorem disjoint_lines (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (N : ℕ) :
    ((univ : Finset (Link3D S)) : Set (Link3D S)).PairwiseDisjoint
      (fun e ↦ used N (straight e) (Ioo 0 N)) := by
  intro e _ e' _ he
  refine disjoint_left.mpr fun i hi hi' ↦ ?_
  obtain ⟨j,_,h⟩ := mem_image.mp hi
  obtain ⟨l,_,h'⟩ := mem_image.mp hi'
  exact he (congrArg (fun z : Bond S N ↦ z.2.2) (h.trans h'.symm))

theorem all_lines (hS : ∀ i, 2 ≤ S i) {a b : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (h : Uniform β a n) (hd : d = 4 * (n + 1)) (hk : a ^ (N / d) ≤ 2)
    (hb : ((2 * d : ℕ) : ℝ) ≤ b)
    (f : C(Ω, ℝ)) (F : Bond S N → C(Ω, ℝ)) (hF : ∀ i, Hidden N i (F i)) :
    (∑ i : Z, bill (straight i) (Ioo 0 N) Q f) ≤
      16 * (b * (4 * Real.exp (8 * β) * ∑ i, cost πN Q f (F i))) := by
  let g (i : Bond S N) := cost πN Q f (F i)
  let A := univ.biUnion (fun i : Z ↦ used N (straight i) (Ioo 0 N))
  have hu : ∑ i ∈ A, g i ≤ ∑ i, g i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _))
  have hb' := (Nat.cast_nonneg _).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) hb') (by norm_num))
  unfold A
  rw [sum_biUnion (disjoint_lines S N), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_mark (straight i) (Ioo 0 N) Subset.rfl g]
  exact actual_bill i ht hc x hS ha h hd hk hb f F hF

def LineStable (j : ℕ) (w : History S N → ℝ) : Prop :=
  ∃ f : C(History S N, ℝ), Interior N f ∧ (∀ a, |f a| ≤ 1) ∧ 0 < weight πN w ∧
    (∀ u, weight πN w / 600000 ≤ cost πN w f (fun _ ↦ u)) ∧
    ∑ i : Z, bill (straight i) (Ioo 0 N) w f ≤ 16 * allowance j * weight πN w

theorem stable (hS : ∀ i, 2 ≤ S i) (M : ℕ) [NeZero M] (hj : 2000000 ≤ j)
    (hn : N ≤ 2 ^ j * M) (hβ : β ∈ band j)
    (hb : ((2 * spacing j : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)))
    {a : ℝ} (ha : 1 ≤ a) (hk : a ^ (2 ^ j * M) ≤ 2)
    (h : Uniform β a ⌈Real.exp ((j : ℝ) / 3)⌉₊) (hw : Slow (2 ^ j * M) N Q) :
    LineStable j Q := by
  obtain ⟨f,v,hi,hf,hp,hs,hd,hu⟩ := hw
  refine ⟨f,hi,hf,hp,hs,?_⟩
  have hk' : a ^ (N / spacing j) ≤ 2 :=
    (pow_le_pow_right₀ ha ((Nat.div_le_self _ _).trans hn)).trans hk
  rw [mul_assoc]
  refine (all_lines ht hc x hS ha h rfl hk' hb f v hd).trans
    (mul_le_mul_of_nonneg_left (comparison_budget M hj hβ ?_ hu) (by norm_num))
  exact sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _)

def survives (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let n := l / 2 - 1
  ∃ (ht' : 0 ≤ t) (b : label l j)
    (he : gramEig G (space l) R t (4 * j) b = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), LineStable j (cylinder ht' he u n)

/-- The total cost of resampling complete spatial lines is summably
small on the same nonconstant signal in a hot box. -/
theorem hot_lines (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → survives M j t := by
  filter_upwards [hot_interval M, eventually_ge_atTop (2000000 : ℕ), spaced M]
    with j hh hj hd t hβ h
  obtain ⟨ht',b,he,u,ho⟩ := hh t hβ h
  obtain ⟨hb,a,ha,hk,hq⟩ := hd
  refine ⟨ht',b,he,u,stable ht' he u ?_ M hj (by omega) hβ hb ha hk (hq t hβ) ho⟩
  intro i
  have hp : 0 < 2 ^ j * M := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (NeZero.ne M))
  change 2 ≤ 2 * (2 ^ j * M)
  omega

end Aperanton.AlternatingRetainedTimesOnAFullWilsonLine4D
