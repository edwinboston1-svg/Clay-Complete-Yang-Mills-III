import Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D

/-!
# Resampling across two sets of retained times

Integrating out the unmarked times leaves the exact conditional law
of the retained bonds. A comparison of the resulting density across
a cut controls the error of resampling the whole sequence by the
errors after keeping each side of the cut in turn.

For a cut with no interaction, the conditional projection factors.
Its cost is subadditive with constant one. This keeps the estimates
independent of how many short intervals have been separated.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (History cost)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route patch patch_cont patches patch_over patch_self exchange exchange_cont integral_exchange
    norm_pos norm_cont norm_fix pairWeight pair_cont pair_pos pair_first bill bill_nonneg
    CutBound cut_test)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D renaming norm → marginal
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (Ignores renew renewed pairing renew_test advance cross_pair pair_second half_bill)

namespace Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "π₂" => Measure.prod πN πN

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (r : Route S) {s u v : Finset ℕ} {w : History S N → ℝ}
    (hw : Continuous w) (hp : ∀ a, 0 < w a)

omit [∀ i, NeZero (S i)] in
theorem nest (hu : u ⊆ s) (a b c : Ω) :
    patch r u (patch r s a b) c = patch r s a (patch r u b c) := by
  funext i
  by_cases h : i.val ∈ u
  · have h' := hu h
    cases hd : (r i.val).1 <;> simp [patch, h, h', hd, replaceField]
  · simp [patch, h]

omit [∀ i, NeZero (S i)] in
theorem patch_disjoint (hd : Disjoint u v) (a b c : Ω) :
    patch r v a (patch r u b c) = patch r v a b := by
  funext i
  by_cases h : i.val ∈ v
  · have h' := Finset.disjoint_right.mp hd h
    simp [patch, h, h']
  · simp [patch, h]

omit [∀ i, NeZero (S i)] in
theorem patch_take (a b c : Ω) :
    patch r u a (patch r u b c) = patch r u a c := by
  funext i
  by_cases h : i.val ∈ u
  · cases hd : (r i.val).1 <;> simp [patch, h, hd, replaceField]
  · simp [patch, h]

omit [∀ i, NeZero (S i)] in
theorem ignore_less {f : Ω → ℝ} (hf : Ignores r s f) (hu : u ⊆ s) : Ignores r u f := by
  intro a b
  rw [← hf (patch r u a b) a, patch_over r hu, patch_self]

omit [∀ i, NeZero (S i)] in
theorem ignore_part {f : Ω → ℝ} (hf : Ignores r u f) (hu : u ⊆ s) (a b : Ω) :
    f (patch r s a b) = f (patch r (s \ u) a b) := by
  have he : patch r u (patch r s a b) a = patch r (s \ u) a b := by
    rw [nest r hu, ← patch_over r hu a b (patch r u b a), patches r hu]
  rw [← he, hf _ _]

omit [∀ i, NeZero (S i)] in
theorem patch_at (a : Ω) (s : Finset ℕ) : Continuous (patch r s a) :=
  (patch_cont r s).comp (f := fun b : Ω ↦ (a,b)) (continuous_const.prodMk continuous_id)

theorem integrate_norm (s : Finset ℕ) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ a, marginal r s f a ∂πN) = ∫ a, f a ∂πN := by
  have h : Continuous (fun z : Ω × Ω ↦ f z.1) := hf.comp continuous_fst
  have he := integral_exchange r s h
  have h' : Continuous (fun z : Ω × Ω ↦ f (patch r s z.1 z.2)) := hf.comp (patch_cont r s)
  change (∫ z, f (patch r s z.1 z.2) ∂π₂) = (∫ z, f z.1 ∂π₂) at he
  rw [integral_prod _ (cInt h'), integral_prod _ (cInt h)] at he
  simpa only [marginal, integral_const, probReal_univ, one_smul] using he

include hw in
theorem norm_twice (hu : u ⊆ s) (a : Ω) : marginal r s (marginal r u w) a = marginal r s w a := by
  have hh : Continuous (fun b ↦ w (patch r s a b)) := hw.comp (patch_at r a s)
  simpa only [marginal, nest r hu] using integrate_norm r u hh

theorem norm_pull (s : Finset ℕ) (f : Ω → ℝ) (hf : Ignores r s f) (a : Ω) :
    marginal r s (fun b ↦ w b * f b) a = marginal r s w a * f a := by
  simp_rw [marginal, hf _ _, integral_mul_const]

include hw in
theorem pair_integrated (s : Finset ℕ) (f : Y) (hf : Ignores r s f) :
    (∫ a, marginal r s w a * f a ∂πN) = ∫ a, w a * f a ∂πN := by
  have hc : Continuous (fun a ↦ w a * f a) := hw.mul f.continuous
  simpa only [norm_pull r s _ hf] using integrate_norm r s hc

theorem without_middle (hu : u ⊆ s) (f : Y) (hf : Ignores r u f) :
    renew (norm_cont r u hw) (norm_pos r u hw hp) r s f = renew hw hp r s f := by
  ext a
  have h : (fun b ↦ marginal r u w b * f b) = marginal r u (fun b ↦ w b * f b) :=
    funext fun b ↦ (norm_pull r u _ hf b).symm
  change marginal r s (fun b ↦ marginal r u w b * f b) a / marginal r s (marginal r u w) a = _
  rw [h, norm_twice r (show Continuous (fun b ↦ w b * f b) from hw.mul f.continuous) hu,
    norm_twice r hw hu]
  rfl

theorem tower (hu : u ⊆ s) (f : Y) :
    renew hw hp r s (renew hw hp r u f) = renew hw hp r s f := by
  ext a
  let g := renew hw hp r u f
  have h : marginal r u (fun b ↦ w b * g b) = marginal r u (fun b ↦ w b * f b) := by
    funext b
    rw [norm_pull r u _ (renewed hw hp r u f)]
    change marginal r u w b * (marginal r u (fun c ↦ w c * f c) b / marginal r u w b) = _
    exact mul_div_cancel₀ _ (norm_pos r u hw hp b).ne'
  change marginal r s (fun b ↦ w b * g b) a / marginal r s w a =
    marginal r s (fun b ↦ w b * f b) a / marginal r s w a
  have hg : Continuous (fun b ↦ w b * g b) := hw.mul g.continuous
  have hf : Continuous (fun b ↦ w b * f b) := hw.mul f.continuous
  rw [← norm_twice r hg hu, h, norm_twice r hf hu]

theorem factor_product (hd : Disjoint u v) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (a : Ω) :
    (∫ b, f (patch r u a b) * g (patch r v a b) ∂πN) =
      marginal r u f a * marginal r v g a := by
  let F (z : Ω × Ω) := f (patch r u a z.1) * g (patch r v a z.1)
  have hf' : Continuous (fun b ↦ f (patch r u a b)) := hf.comp (patch_at r _ _)
  have hg' : Continuous (fun b ↦ g (patch r v a b)) := hg.comp (patch_at r _ _)
  have hc : Continuous F := (hf'.mul hg').comp continuous_fst
  have he := integral_exchange r u hc
  have hc' : Continuous (fun z : Ω × Ω ↦ f (patch r u a z.2) * g (patch r v a z.1)) :=
    (hf'.comp continuous_snd).mul (hg'.comp continuous_fst)
  have hh : (fun z ↦ F (exchange r u z)) =
      (fun z : Ω × Ω ↦ f (patch r u a z.2) * g (patch r v a z.1)) := by
    funext z
    simp only [F, exchange, patch_take, patch_disjoint r hd]
  rw [hh, integral_prod _ (cInt hc'), integral_prod _ (cInt hc)] at he
  simpa only [F, integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul, marginal] using he.symm

def Split (s u : Finset ℕ) (w : Ω → ℝ) : Prop :=
  ∀ a b, w (patch r u a b) * w (patch r (s \ u) a b) = w a * w (patch r s a b)

include hw in
theorem factor_norm (h : Split r s u w) (a : Ω) :
    marginal r u w a * marginal r (s \ u) w a = w a * marginal r s w a := by
  rw [← factor_product r (disjoint_sdiff_self_right) hw hw a]
  simp_rw [h _ _, integral_const_mul]
  rfl

theorem complementary (hu : u ⊆ s) (h : Split r s u w) (g : Y) (hg : Ignores r u g) :
    renew hw hp r s g = renew hw hp r (s \ u) g := by
  ext a
  let f (b : Ω) := w b * g b
  have hf : Continuous f := hw.mul g.continuous
  have hk : marginal r u w a * marginal r (s \ u) f a = w a * marginal r s f a := by
    rw [← factor_product r disjoint_sdiff_self_right hw hf a]
    unfold marginal
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    dsimp [f]
    rw [← mul_assoc, h, ignore_part r hg hu, mul_assoc]
  have hn := factor_norm r hw h a
  change marginal r s f a / marginal r s w a = marginal r (s \ u) f a / marginal r (s \ u) w a
  apply (div_eq_div_iff (norm_pos r s hw hp a).ne' (norm_pos r _ hw hp a).ne').mpr
  apply mul_left_cancel₀ (hp a).ne'
  rw [← mul_assoc, ← hk, mul_left_comm (w a), ← hn]
  ring

include hw hp in
/-- Integrating in two independent sets is the composition of the two
conditional projections. Their charges add without a length factor. -/
theorem bill_split (hu : u ⊆ s) (h : Split r s u w) (f : Y) :
    bill r s w f ≤ bill r u w f + bill r (s \ u) w f := by
  have hc := advance hw hp r (s \ u) f (renew hw hp r u f) _
    (renewed hw hp r (s \ u) f)
  rw [← complementary r hw hp hu h _ (renewed hw hp r u f), tower r hw hp hu,
    half_bill hw hp, half_bill hw hp, half_bill hw hp] at hc
  linarith only [hc]

def joint (s : Finset ℕ) (w : Ω → ℝ) (f g : Y) :=
  ∫ z, pairWeight r s w z * (f z.1 - g (patch r s z.1 z.2)) ^ 2 ∂π₂

include hw hp in
theorem joint_cont (s : Finset ℕ) (f g : Y) : Continuous (fun z : Ω × Ω ↦
    pairWeight r s w z * (f z.1 - g (patch r s z.1 z.2)) ^ 2) :=
  (pair_cont r s hw hp).mul
    (((f.continuous.comp continuous_fst).sub (g.continuous.comp (patch_cont r s))).pow 2)

private lemma iAdd {D : Type*} [MeasurableSpace D] {μ : Measure D} {f g : D → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a ↦ f a + g a) μ := hf.add hg

theorem joint_eq (s : Finset ℕ) (f g : Y) :
    joint r s w f g = pairing w f f + pairing w g g - 2 * pairing w f (renew hw hp r s g) := by
  have h₁ : (∫ z, pairWeight r s w z * (f z.1 * f z.1) ∂π₂) = pairing w f f :=
    pair_first r s hw hp (f.continuous.mul f.continuous)
  have h₂ : (∫ z, pairWeight r s w z *
      (g (patch r s z.1 z.2) * g (patch r s z.1 z.2)) ∂π₂) = pairing w g g :=
    pair_second hw hp r s (g * g)
  have hh := pair_cont r s hw hp
  have hu := g.continuous.comp (patch_cont r s)
  have hv : Continuous (fun z : Ω × Ω ↦ f z.1) := f.continuous.comp continuous_fst
  have ha : Integrable (fun z ↦ pairWeight r s w z * (f z.1 * f z.1)) π₂ :=
    cInt (hh.mul (hv.mul hv))
  have hb : Integrable (fun z ↦ pairWeight r s w z * (g (patch r s z.1 z.2) *
    g (patch r s z.1 z.2))) π₂ := cInt (hh.mul (hu.mul hu))
  have hc : Integrable (fun z ↦ pairWeight r s w z * (f z.1 * g (patch r s z.1 z.2))) π₂ :=
    cInt (hh.mul (hv.mul hu))
  rw [← h₁, ← h₂, ← cross_pair hw hp, ← integral_const_mul, ← integral_add ha hb,
    ← integral_sub (iAdd ha hb) (hc.const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

include hw in
theorem pairing_unchanged (f g : Y) (hf : Ignores r u f) (hg : Ignores r u g) :
    pairing (marginal r u w) f g = pairing w f g := by
  have h : Ignores r u (f * g) := by
    intro a b
    change f (patch r u a b) * g (patch r u a b) = f a * g a
    rw [hf _ _, hg _ _]
  exact pair_integrated r hw u (f * g) h

include hw hp in
theorem integrate_unmarked (hu : u ⊆ s) (f g : Y)
    (hf : Ignores r u f) (hg : Ignores r u g) :
    joint r s (marginal r u w) f g = joint r s w f g := by
  rw [joint_eq r (norm_cont r u hw) (norm_pos r u hw hp), joint_eq r hw hp,
    without_middle r hw hp hu g hg, pairing_unchanged r hw f f hf hf,
    pairing_unchanged r hw g g hg hg,
    pairing_unchanged r hw f _ hf (ignore_less r (renewed hw hp r s g) hu)]

include hw hp in
theorem cost_unchanged (f g : Y) (hf : Ignores r u f) (hg : Ignores r u g) :
    cost πN (marginal r u w) f g = cost πN w f g := by
  have hj := integrate_unmarked r hw hp (show u ⊆ u from Subset.rfl) f g hf hg
  have he (w : Ω → ℝ) (hw' : Continuous w) (hp' : ∀ a, 0 < w a) :
      joint r u w f g = cost πN w f g := by
    unfold joint
    simp_rw [hg _ _]
    exact pair_first r u hw' hp' ((f.continuous.sub g.continuous).pow 2)
  rw [he _ (norm_cont r u hw) (norm_pos r u hw hp), he _ hw hp] at hj
  exact hj

include hw hp in
theorem joint_cut {c : ℝ} (hu : u ⊆ s) (hv : v ⊆ s)
    (h : CutBound r s (marginal r u w) v c)
    (f g : Y) (hf : Ignores r u f) (hg : Ignores r u g)
    (hf' : Ignores r v f) (hg' : Ignores r (s \ v) g) :
    joint r s w f g ≤ c * cost πN w f g := by
  rw [← integrate_unmarked r hw hp hu f g hf hg, ← cost_unchanged r hw hp f g hf hg]
  have hc : Continuous (fun a ↦ (f a - g a) ^ 2) :=
    (f.continuous.sub g.continuous).pow 2
  have he := cut_test r s (norm_cont r u hw) (norm_pos r u hw hp) hv h hc
    (fun _ ↦ sq_nonneg _)
  have hh (a b : Ω) : g (patch r s a b) = g (patch r v a b) := by
    rw [ignore_part r hg' sdiff_subset, Finset.sdiff_sdiff_eq_self hv]
  simp only [hf' _ _, ← hh] at he
  exact he

include hw hp in
theorem joint_triangle (s : Finset ℕ) (f a b : Y) :
    bill r s w f ≤ 3 * (cost πN w f a + cost πN w f b + joint r s w a b) := by
  have ha : Continuous (fun y ↦ (f y - a y) ^ 2) :=
    (f.continuous.sub a.continuous).pow 2
  have hb : Continuous (fun y ↦ (f y - b y) ^ 2) :=
    (f.continuous.sub b.continuous).pow 2
  have ht := pair_cont r s hw hp
  have hi : Integrable (fun z ↦ pairWeight r s w z * (f z.1 - a z.1) ^ 2) π₂ :=
    cInt (ht.mul (ha.comp continuous_fst))
  have hj : Integrable (fun z ↦ pairWeight r s w z *
      (f (patch r s z.1 z.2) - b (patch r s z.1 z.2)) ^ 2) π₂ :=
    cInt (ht.mul (hb.comp (patch_cont r s)))
  have he : (∫ z, pairWeight r s w z *
      (f (patch r s z.1 z.2) - b (patch r s z.1 z.2)) ^ 2 ∂π₂) = cost πN w f b :=
    pair_second hw hp r s ⟨_,hb⟩
  have he' : (∫ z, pairWeight r s w z * (f z.1 - a z.1) ^ 2 ∂π₂) = cost πN w f a :=
    pair_first r s hw hp ha
  have hh := cInt (μ := π₂) (joint_cont r hw hp s a b)
  rw [← he', ← he, joint, ← integral_add hi hj, ← integral_add (iAdd hi hj) hh,
    ← integral_const_mul]
  refine integral_mono (cInt (joint_cont r hw hp s f f)) ((iAdd (iAdd hi hj) hh).const_mul 3) ?_
  intro z
  dsimp only
  have H (x y u v : ℝ) :
      (x - y) ^ 2 ≤ 3 * ((x - u) ^ 2 + (y - v) ^ 2 + (u - v) ^ 2) := by
    linarith only [sq_nonneg ((x - u) + (y - v)), sq_nonneg ((x - u) - (u - v)),
      sq_nonneg ((y - v) + (u - v))]
  rw [← mul_add, ← mul_add, mul_left_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (H _ _ _ _) (pair_pos r s hw hp _).le

include hw hp in
theorem between (f a b : Y) :
    cost πN w a b ≤ 2 * (cost πN w f a + cost πN w f b) := by
  have he (g h : Y) : Integrable (fun y ↦ w y * (g y - h y) ^ 2) πN :=
    cInt (hw.mul ((g.continuous.sub h.continuous).pow 2))
  unfold cost
  rw [← integral_add (he _ _) (he _ _), ← integral_const_mul]
  refine integral_mono (he a b) ((iAdd (he f a) (he f b)).const_mul 2) fun y ↦ ?_
  dsimp only
  linarith only [mul_nonneg (hp y).le (sq_nonneg (a y + b y - 2 * f y))]

include hw hp in
/-- Delete all but the retained sets u and v. If swapping v in that
marginal costs at most two, only the complementary update errors enter. -/
theorem two_sets (hv : v ⊆ s) (hd : Disjoint u v)
    (h : CutBound r s (marginal r (s \ (u ∪ v)) w) v 2) (f : Y) :
    bill r s w f ≤ 8 * (bill r (s \ u) w f + bill r (s \ v) w f) := by
  let a := renew hw hp r (s \ u) f
  let b := renew hw hp r (s \ v) f
  have ha : Ignores r (s \ u) a := renewed hw hp r _ _
  have hb : Ignores r (s \ v) b := renewed hw hp r _ _
  have h₁ : s \ (u ∪ v) ⊆ s \ u := by intro i; simp; tauto
  have h₂ : s \ (u ∪ v) ⊆ s \ v := by intro i; simp; tauto
  have h₃ : v ⊆ s \ u :=
    fun i hi ↦ mem_sdiff.mpr ⟨hv hi, Finset.disjoint_right.mp hd hi⟩
  have h₄ := joint_cut r hw hp sdiff_subset hv h a b
    (ignore_less r ha h₁) (ignore_less r hb h₂) (ignore_less r ha h₃) hb
  have h₅ : cost πN w f a = bill r (s \ u) w f / 2 := half_bill hw hp _ _ _
  have h₆ : cost πN w f b = bill r (s \ v) w f / 2 := half_bill hw hp _ _ _
  linarith only [h₄, h₅, h₆, between hw hp f a b, joint_triangle r hw hp s f a b,
    bill_nonneg r (s \ u) hw hp f, bill_nonneg r (s \ v) hw hp f]

section Intervals

open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (at_left at_right no_change front front_sub mark sequence_cost)
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
  (edge body cylinder cylinder_cont cylinder_pos ends wilson)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.TraceRung

def ShortRuns (s : Finset ℕ) (b : ℝ) : Prop :=
  ∀ i j, Icc i j ⊆ s → ((Icc i j).card : ℝ) ≤ b

theorem split_or_short {b : ℝ} (hb : 0 ≤ b) (hs : ShortRuns s b) :
    (s.card : ℝ) ≤ b ∨ ∃ i, i ∉ s ∧ front s i ⊂ s ∧ s \ front s i ⊂ s := by
  by_cases h : s.Nonempty
  · let k := s.min' h
    let l := s.max' h
    have hk : k ∈ s := min'_mem _ h
    have hl : l ∈ s := max'_mem _ h
    have ha : s ⊆ Icc k l := fun i hi ↦ mem_Icc.mpr ⟨min'_le _ i hi, le_max' _ i hi⟩
    by_cases hu : Icc k l ⊆ s
    · exact Or.inl ((Nat.cast_le.mpr (card_le_card ha)).trans (hs k l hu))
    · obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hu
      obtain ⟨hki,hil⟩ := Finset.mem_Icc.mp hi
      have hk' : k ∈ front s i := mem_inter.mpr
        ⟨hk, mem_range.mpr (lt_of_le_of_ne hki (by rintro rfl; contradiction))⟩
      have hl' : l ∉ front s i := fun hz ↦ (mem_range.mp (mem_inter.mp hz).2).not_ge hil
      exact Or.inr ⟨i,hi',⟨front_sub _ _,fun hz ↦ hl' (hz hl)⟩,
        ⟨sdiff_subset,fun hz ↦ (mem_sdiff.mp (hz hk)).2 hk'⟩⟩
  · left
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hb

variable {t : ℝ} {k : ℕ} {c : Modes S k} (ht : 0 ≤ t)
    (hc : gramEig G S su2FundRep t k c = gramTopEig G S su2FundRep t k) (x : Config S)

local notation "Q" => cylinder ht hc x N

theorem edge_gap {i : ℕ} (hi : i ∉ s) {j : ℕ} (hj : j < N) (a b : Ω) :
    let e (y : Ω) := edge (wilson t) (coord j y) (coord (j + 1) y)
    e (patch r (front s i) a b) * e (patch r (s \ front s i) a b) = e a * e (patch r s a b) := by
  dsimp only
  rw [at_left r s hj.le, at_left r s hj, at_right r s hj.le, at_right r s hj]
  by_cases he : j + 1 = i
  · subst i
    simp only [ite_eq_left (Nat.lt_succ_self j), ite_eq_right (lt_irrefl (j + 1)),
      no_change r s hj hi]
    exact mul_comm _ _
  by_cases h : j < i
  · simp only [ite_eq_left h, ite_eq_left (show j + 1 < i by omega)]
    exact mul_comm _ _
  · simp only [ite_eq_right h, ite_eq_right (show ¬ j + 1 < i by omega)]

theorem body_gap {i : ℕ} (hi : i ∉ s) (t : ℝ) (a b : Ω) :
    let W := body (wilson t) N
    W (patch r (front s i) a b) * W (patch r (s \ front s i) a b) =
      W a * W (patch r s a b) := by
  let h (z : Ω) (j : ℕ) := edge (wilson t) (coord j z) (coord (j + 1) z)
  have hx : ∏ j ∈ range N,
      (h (patch r (front s i) a b) j * h (patch r (s \ front s i) a b) j) =
      ∏ j ∈ range N, h a j * h (patch r s a b) j :=
    prod_congr rfl fun j hj ↦ edge_gap r hi (mem_range.mp hj) a b
  simp only [prod_mul_distrib] at hx
  exact hx

private theorem fixed_mul {p q u v : ℝ} (K : ℝ) (h : p * q = u * v) :
    K * p * (K * q) = K * u * (K * v) := by
  rw [mul_mul_mul_comm, h, mul_mul_mul_comm K K]

theorem real_split (hs : s ⊆ Ioo 0 N) {i} (hi : i ∉ s) :
    Split r s (front s i) Q := by
  intro a b
  let K := ends ht hc x N (coord 0 a).1 (coord N a).1
  have he {u : Finset ℕ} (hu : u ⊆ s) :
      Q (patch r u a b) = K * body (wilson t) N (patch r u a b) := by
    unfold Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D.cylinder
    rw [no_change r u (Nat.zero_le _) (fun h ↦ (mem_Ioo.mp (hs (hu h))).1.false),
      no_change r u le_rfl (fun h ↦ (mem_Ioo.mp (hs (hu h))).2.false)]
  exact (congrArg₂ (· * ·) (he (front_sub s i)) (he sdiff_subset)).trans
    ((fixed_mul K (body_gap r hi t a b)).trans
      (congrArg (Q a * ·) (he Subset.rfl).symm))

theorem fragmented (hs : s ⊆ Ioo 0 N) {b : ℝ} (hb : 0 ≤ b) (hr : ShortRuns s b)
    (f : Y) (v : Bond S N → Y) (hv : ∀ d, Hidden N d (v d)) :
    bill r s Q f ≤ b *
      (4 * Real.exp (8 * t) * ∑ i ∈ s, cost πN Q f (v (mark N r i))) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases split_or_short hb hr with he|⟨i,hi,hu,hw'⟩
    · refine (sequence_cost r s ht hc x hs f.continuous hv).trans
        (mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) ?_))
      exact sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _)
    · have hh {u} (hu : u ⊆ s) : ShortRuns u b :=
        fun k l hh' ↦ hr k l (hh'.trans hu)
      refine (bill_split r (cylinder_cont ht hc x N) (cylinder_pos ht hc x N) hu.1
        (real_split r ht hc x hs hi) f).trans ?_
      have H := add_le_add (ih _ hu (hu.1.trans hs) (hh hu.1))
        (ih _ hw' (hw'.1.trans hs) (hh hw'.1))
      rw [← mul_add, ← mul_add,
        add_comm (∑ i ∈ front s i, cost πN Q f (v (mark N r i))),
        Finset.sum_sdiff hu.1] at H
      exact H

theorem retained_sets (hs : s ⊆ Ioo 0 N) (hv : v ⊆ s) (hd : Disjoint u v)
    {b : ℝ} (hb : 0 ≤ b) (hu' : ShortRuns (s \ u) b) (hv' : ShortRuns (s \ v) b)
    (h : CutBound r s (marginal r (s \ (u ∪ v)) Q) v 2)
    (f : Y) (F : Bond S N → Y) (hF : ∀ d, Hidden N d (F d)) :
    bill r s Q f ≤ 16 * (b *
      (4 * Real.exp (8 * t) * ∑ i ∈ s, cost πN Q f (F (mark N r i)))) := by
  have H {a : Finset ℕ} (ha : a ⊆ s) (hr : ShortRuns a b) :
      bill r a Q f ≤ b *
        (4 * Real.exp (8 * t) * ∑ i ∈ s, cost πN Q f (F (mark N r i))) := by
    refine (fragmented r ht hc x (ha.trans hs) hb hr f F hF).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg ha ?_) (by positivity)) hb)
    exact fun _ _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _)
  refine (two_sets r (cylinder_cont ht hc x N) (cylinder_pos ht hc x N) hv hd h f).trans ?_
  linarith only [H sdiff_subset hu', H sdiff_subset hv']

end Intervals

end Aperanton.ConditionalWilsonResamplingAcrossTwoSeparatedSetsOfTimes4D
