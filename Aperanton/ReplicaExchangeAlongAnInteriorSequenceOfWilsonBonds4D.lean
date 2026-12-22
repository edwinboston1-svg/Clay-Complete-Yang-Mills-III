import Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D

/-!
# Conditional resampling along a sequence of interior Wilson bonds

At each time choose either one spatial link or one temporal site bond.
The choices may change arbitrarily with time. Condition on all other
variables, sample two copies, and exchange the choices in chronological
order. At a cut all factors in the product of weights cancel except
possibly one temporal plaquette in each copy. The price for any cut
is exp(8t), independent of the length.

The resulting estimate compares true conditional resampling of the
whole sequence with the sum of the individual prediction errors.
For the two-loop intervals the summed cost for disjoint sequences
of length at most exp(7j/20) is summable in j for the interior signal
forced by a violation. This length eventually exceeds the square root
of the side for every fixed multiplier.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
  (History cylinder cylinder_cont cylinder_pos wilson half body factor edge cost weight Interior
    Slow obstruction hot_interval)

namespace Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Haar

variable {Y : Type} [Group Y] [TopologicalSpace Y] [CompactSpace Y]
    [IsTopologicalGroup Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

theorem haar_auto (μ : Measure Y) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    {T : Y → Y} (hc : Continuous T) (ht : Function.Involutive T)
    (hm : ∀ a b, T (a * b) = T a * T b) {f : Y → ℝ} (hf : Continuous f) :
    ∫ a, f (T a) ∂μ = ∫ a, f a ∂μ := by
  have he (b : Y) : ∫ a, f (T a * b) ∂μ = ∫ a, f (T a) ∂μ := by
    have h (a) : T a * b = T (a * T b) := by rw [hm, ht]
    simp_rw [h]
    exact integral_mul_right_eq_self (fun a ↦ f (T a)) (T b)
  have h' : Continuous (fun r : Y × Y ↦ f (T r.1 * r.2)) :=
    hf.comp ((hc.comp continuous_fst).mul continuous_snd)
  have hs : ∫ a, ∫ b, f (T a * b) ∂μ ∂μ = ∫ b, ∫ a, f (T a * b) ∂μ ∂μ :=
    integral_integral_swap (cInt h')
  simp only [he, integral_mul_left_eq_self f, integral_const, probReal_univ, one_smul] at hs
  exact hs.symm

end Haar

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "D" => Field S
local notation "Ω" => History S N
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N

abbrev Route (S : Fin 3 → ℕ) := ℕ → Bool × Link3D S

def patch (r : Route S) (s : Finset ℕ) (a b : Ω) : Ω :=
  fun k ↦ if k.val ∈ s then replaceField (r k.val).1 (r k.val).2 (a k) (b k) else a k

def exchange (r : Route S) (s : Finset ℕ) (z : Ω × Ω) :=
  (patch r s z.1 z.2, patch r s z.2 z.1)

omit [∀ i, NeZero (S i)] in
theorem replace_cont (d : Bool) (e : Z) :
    Continuous (fun z : D × D ↦ replaceField d e z.1 z.2) := by
  cases d
  · refine Continuous.prodMk (continuous_pi fun j ↦ ?_) (continuous_snd.comp continuous_fst)
    by_cases he : j = e
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne he]
      fun_prop
  · refine Continuous.prodMk (continuous_fst.comp continuous_fst) (continuous_pi fun j ↦ ?_)
    by_cases he : j = e.1
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne he]
      fun_prop

omit [∀ i, NeZero (S i)] in
theorem patch_cont (r : Route S) (s : Finset ℕ) :
    Continuous (Function.uncurry (patch (N := N) r s)) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k.val ∈ s
  · simp only [Function.uncurry, patch, hk, ite_true]
    have h : Continuous (fun z : Ω × Ω ↦ (z.1 k, z.2 k)) :=
      ((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd)
    have h' := (replace_cont (r k.val).1 (r k.val).2).comp h
    exact h'
  · simp only [Function.uncurry, patch, hk, ite_false]
    exact (continuous_apply _).comp continuous_fst

omit [∀ i, NeZero (S i)] in
theorem exchange_cont (r : Route S) (s : Finset ℕ) :
    Continuous (exchange (N := N) r s) :=
  (patch_cont r s).prodMk ((patch_cont r s).comp continuous_swap)

omit [∀ i, NeZero (S i)] in
theorem replace_mul (d : Bool) (e : Z) (x y u v : D) :
    replaceField d e (x * u) (y * v) = replaceField d e x y * replaceField d e u v := by
  cases d <;> ext j <;> simp [replaceField, Function.update_apply] <;> split <;> rfl

omit [∀ i, NeZero (S i)] in
theorem patch_mul (r : Route S) (s : Finset ℕ) (a b u v : Ω) :
    patch r s (a * u) (b * v) = patch r s a b * patch r s u v := by
  funext k
  by_cases h : k.val ∈ s <;> simp [patch, h, replace_mul]

omit [∀ i, NeZero (S i)] in
theorem patch_self (r : Route S) (s : Finset ℕ) (a : Ω) : patch r s a a = a := by
  funext k
  simp [patch, replaceField]

omit [∀ i, NeZero (S i)] in
theorem patches (r : Route S) {s t : Finset ℕ} (hst : s ⊆ t) (a b : Ω) :
    patch r t (patch r s a b) (patch r s b a) = patch r (t \ s) a b := by
  funext k
  by_cases hs : k.val ∈ s
  · have ht := hst hs
    cases hd : (r k.val).1 <;> simp [patch, hs, ht, replaceField, hd]
  · simp [patch, hs]

omit [∀ i, NeZero (S i)] in
theorem patch_over (r : Route S) {s t : Finset ℕ} (hst : s ⊆ t) (a b c : Ω) :
    patch r t (patch r s a b) c = patch r t a c := by
  funext k
  by_cases hs : k.val ∈ s
  · have ht := hst hs
    cases hd : (r k.val).1 <;> simp [patch, hs, ht, replaceField, hd]
  · simp [patch, hs]

omit [∀ i, NeZero (S i)] in
theorem patch_empty (r : Route S) (a b : Ω) : patch r ∅ a b = a := by
  funext k
  simp [patch]

omit [∀ i, NeZero (S i)] in
theorem exchange_twice (r : Route S) (s : Finset ℕ) :
    Function.Involutive (exchange (N := N) r s) := by
  rintro ⟨a,b⟩
  have h (a b : Ω) : patch r s (patch r s a b) (patch r s b a) = a := by
    rw [patches r (show s ⊆ s from Subset.rfl), Finset.sdiff_self]
    exact patch_empty r a b
  simp only [exchange, h]

set_option synthInstance.maxSize 512

theorem integral_exchange (r : Route S) (s : Finset ℕ) {f : Ω × Ω → ℝ} (hf : Continuous f) :
    ∫ z, f (exchange r s z) ∂(πN).prod πN = ∫ z, f z ∂(πN).prod πN := by
  let _ : Measure.IsMulLeftInvariant (sliceHaar3D G S) := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant (sliceHaar3D G S) := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulLeftInvariant (siteHaar3D G S) := by unfold siteHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant (siteHaar3D G S) := by unfold siteHaar3D; infer_instance
  let _ : MeasurableMul X := inferInstance
  let _ : MeasurableMul (Site3D S → G) := inferInstance
  let _ : MeasurableMul D := inferInstance
  let _ : MeasurableMul Ω := inferInstance
  let _ : Measure.IsMulLeftInvariant ((sliceHaar3D G S).prod (siteHaar3D G S)) := inferInstance
  let _ : Measure.IsMulRightInvariant ((sliceHaar3D G S).prod (siteHaar3D G S)) := inferInstance
  let _ : (πN).IsMulLeftInvariant := by unfold product; infer_instance
  let _ : (πN).IsMulRightInvariant := by unfold product; infer_instance
  exact haar_auto ((πN).prod πN) (exchange_cont r s) (exchange_twice r s) (fun a b ↦
    Prod.ext (patch_mul r s a.1 a.2 b.1 b.2) (patch_mul r s a.2 a.1 b.2 b.1)) hf

variable (r : Route S) (s : Finset ℕ)

local notation "Ω₂" => Ω × Ω
local notation "π₂" => Measure.prod πN πN

def norm (w : Ω → ℝ) (a : Ω) := ∫ b, w (patch r s a b) ∂πN

def pairWeight (w : Ω → ℝ) (z : Ω₂) :=
  w z.1 * w (patch r s z.1 z.2) / norm r s w z.1

variable {w : History S N → ℝ}

theorem norm_cont (hw : Continuous w) : Continuous (norm r s w) :=
  continuous_integral_compact πN (fun a b ↦ w (patch r s a b)) (hw.comp (patch_cont r s))

theorem norm_pos (hw : Continuous w) (hp : ∀ a, 0 < w a) (a) : 0 < norm r s w a := by
  let _ : (πN).IsOpenPosMeasure := by
    unfold product sliceHaar3D siteHaar3D
    infer_instance
  have hc : Continuous (fun b ↦ w (patch r s a b)) :=
    (hw.comp (patch_cont r s)).comp (f := fun b : Ω ↦ (a,b))
      (continuous_const.prodMk continuous_id)
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc) (fun b ↦ (hp _).le)
    (hp (patch r s a a)).ne'

theorem norm_fix {u : Finset ℕ} (hu : u ⊆ s) (a b) :
    norm r s w (patch r u a b) = norm r s w a := by
  simp_rw [norm, patch_over r hu]

theorem pair_cont (hw : Continuous w) (hp : ∀ a, 0 < w a) :
    Continuous (pairWeight r s w) :=
  ((hw.comp continuous_fst).mul (hw.comp (patch_cont r s))).div
    ((norm_cont r s hw).comp continuous_fst) fun _ ↦ (norm_pos r s hw hp _).ne'

theorem pair_pos (hw : Continuous w) (hp : ∀ a, 0 < w a) (z : Ω₂) :
    0 < pairWeight r s w z := div_pos (mul_pos (hp _) (hp _)) (norm_pos r s hw hp _)

theorem pair_first (hw : Continuous w) (hp : ∀ a, 0 < w a) {f : Ω → ℝ} (hf : Continuous f) :
    ∫ z, pairWeight r s w z * f z.1 ∂π₂ = ∫ a, w a * f a ∂πN := by
  have hc : Continuous (fun z ↦ pairWeight r s w z * f z.1) :=
    (pair_cont r s hw hp).mul (hf.comp continuous_fst)
  rw [integral_prod _ (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change (∫ b, w a * w (patch r s a b) / norm r s w a * f a ∂πN) = _
  rw [integral_mul_const, integral_div, integral_const_mul]
  change w a * norm r s w a / norm r s w a * f a = w a * f a
  rw [mul_div_cancel_right₀ _ (norm_pos r s hw hp _).ne']

def CutBound (w : Ω → ℝ) (u : Finset ℕ) (C : ℝ) :=
  ∀ a b, w (patch r u a b) * w (patch r (s \ u) a b) ≤ C * (w a * w (patch r s a b))

theorem cut_test (hw : Continuous w) (hp : ∀ a, 0 < w a) {u : Finset ℕ} (hu : u ⊆ s)
    {C : ℝ} (hh : CutBound r s w u C) {g : Ω → ℝ} (hg : Continuous g) (hn : ∀ a, 0 ≤ g a) :
    ∫ z, pairWeight r s w z * g (patch r u z.1 z.2) ∂π₂ ≤ C * ∫ a, w a * g a ∂πN := by
  let f (z : Ω₂) := pairWeight r s w z * g (patch r u z.1 z.2)
  have hf : Continuous f := (pair_cont r s hw hp).mul (hg.comp (patch_cont r u))
  change (∫ z, f z ∂π₂) ≤ _
  rw [← integral_exchange r u hf, ← pair_first r s hw hp hg, ← integral_const_mul]
  refine integral_mono (cInt (hf.comp (exchange_cont r u))) (cInt (continuous_const.mul
    ((pair_cont r s hw hp).mul (hg.comp continuous_fst)))) ?_
  rintro ⟨a,b⟩
  have he : patch r u (patch r u a b) (patch r u b a) = a := by
    rw [patches r Subset.rfl, Finset.sdiff_self]
    exact patch_empty r a b
  change w (patch r u a b) * w (patch r s (patch r u a b) (patch r u b a)) /
    norm r s w (patch r u a b) * g (patch r u (patch r u a b) (patch r u b a)) ≤
      C * (w a * w (patch r s a b) / norm r s w a * g a)
  rw [he, norm_fix r s hu, patches r hu, ← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hh _ _) (norm_pos r s hw hp _).le) (hn _)

def bill (w f : Ω → ℝ) :=
  ∫ z, pairWeight r s w z * (f z.1 - f (patch r s z.1 z.2)) ^ 2 ∂π₂

theorem bill_nonneg (hw : Continuous w) (hp : ∀ a, 0 < w a) (f : Ω → ℝ) :
    0 ≤ bill r s w f := integral_nonneg fun _ ↦ mul_nonneg
      (pair_pos r s hw hp _).le (sq_nonneg _)

def front (s : Finset ℕ) (i : ℕ) := s ∩ range i

theorem front_sub (s : Finset ℕ) (i) : front s i ⊆ s := Finset.inter_subset_left

theorem advance_front (s : Finset ℕ) {i : ℕ} (hi : i ∉ s) :
    front s (i + 1) = front s i := by
  ext j
  by_cases hj : j = i
  · subst j; simp [front, hi]
  · simp [front, Finset.range_add_one, hj]

def mark (N : ℕ) (r : Route S) (i : ℕ) : Bond S N := (tick N i, r i)

omit [∀ i, NeZero (S i)] in
theorem next_patch {i : ℕ} (hi : i ∈ s) (hN : i ≤ N) (a b : Ω) :
    patch r (front s (i + 1)) a b =
      alter N (mark N r i) (patch r (front s i) a b) (b (tick N i)) := by
  have ht : (tick N i).val = i := min_eq_left hN
  funext k
  by_cases hk : k = tick N i
  · subst k
    simp [mark, alter, patch, front, ht, hi]
  · have hn : k.val ≠ i := by
      intro h
      exact hk (Fin.ext (h.trans ht.symm))
    simp [mark, alter, patch, front, Finset.range_add_one, hk, hn]

theorem sum_steps (hs : s ⊆ range (N + 1)) (f : ℕ → ℝ)
    (he : ∀ i ∉ s, f i = f (i + 1)) :
    (f 0 - f (N + 1)) ^ 2 ≤ s.card * ∑ i ∈ s, (f i - f (i + 1)) ^ 2 := by
  have h : ∑ i ∈ s, (f i - f (i + 1)) = f 0 - f (N + 1) := by
    rw [sum_subset hs (fun i _ hi ↦ sub_eq_zero.mpr (he i hi)), sum_range_sub']
  rw [← h]
  exact sq_sum_le_card_mul_sum_sq

def step (f : Ω → ℝ) (i : ℕ) (z : Ω₂) :=
  (f (patch r (front s i) z.1 z.2) - f (patch r (front s (i + 1)) z.1 z.2)) ^ 2

omit [∀ i, NeZero (S i)] in
theorem step_cont {f : Ω → ℝ} (hf : Continuous f) (i : ℕ) : Continuous (step r s f i) :=
  ((hf.comp (patch_cont r (front s i))).sub
    (hf.comp (patch_cont r (front s (i + 1))))).pow 2

theorem bill_le_steps (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (hs : s ⊆ range (N + 1)) {f : Ω → ℝ} (hf : Continuous f) :
    bill r s w f ≤ s.card *
      ∑ i ∈ s, (∫ z, pairWeight r s w z * step r s f i z ∂π₂) := by
  have he (z : Ω₂) : (f z.1 - f (patch r s z.1 z.2)) ^ 2 ≤
      s.card * ∑ i ∈ s, step r s f i z := by
    have hx := sum_steps s hs (fun i ↦ f (patch r (front s i) z.1 z.2))
      (fun i hi ↦ by rw [advance_front s hi])
    have hf₀ : front s 0 = ∅ := by simp [front]
    have hf₁ : front s (N + 1) = s := Finset.inter_eq_left.mpr hs
    simp only [hf₀, hf₁, patch_empty] at hx
    exact hx
  have hc := pair_cont r s hw hp
  have hi (i) : Continuous (fun z ↦ pairWeight r s w z * step r s f i z) :=
    hc.mul (step_cont r s hf i)
  rw [← integral_finsetSum s (fun i _ ↦ cInt (hi i)), ← integral_const_mul]
  have h₀ := hc.mul (((hf.comp continuous_fst).sub (hf.comp (patch_cont r s))).pow 2)
  refine integral_mono (cInt h₀) (cInt (continuous_const.mul (continuous_finsetSum _
    fun i _ ↦ hi i))) fun z ↦ ?_
  dsimp only
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he z) (pair_pos r s hw hp z).le

theorem step_price (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (hs : s ⊆ range (N + 1)) {C : ℝ}
    (hh : ∀ i, CutBound r s w (front s i) C)
    {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {i : ℕ} (hi : i ∈ s) (hi' : Hidden N (mark N r i) g) :
    ∫ z, pairWeight r s w z * step r s f i z ∂π₂ ≤ 4 * C * cost πN w f g := by
  let h (a : Ω) := (f a - g a) ^ 2
  have hc : Continuous h := (hf.sub hg).pow 2
  let u (j : ℕ) (z : Ω₂) := pairWeight r s w z * h (patch r (front s j) z.1 z.2)
  have hu (j) : Continuous (u j) := (pair_cont r s hw hp).mul (hc.comp (patch_cont _ _))
  have hv (j) : ∫ z, u j z ∂π₂ ≤ C * cost πN w f g :=
    cut_test r s hw hp (front_sub s j) (hh j) hc (fun _ ↦ sq_nonneg _)
  have he (z : Ω₂) : pairWeight r s w z * step r s f i z ≤ 2 * (u i z + u (i + 1) z) := by
    have he' : g (patch r (front s (i + 1)) z.1 z.2) = g (patch r (front s i) z.1 z.2) := by
      rw [next_patch r s hi (Nat.le_of_lt_succ (mem_range.mp (hs hi))), hi']
    unfold u step h
    rw [he', ← mul_add, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pair_pos r s hw hp z).le
    linarith only [sq_nonneg (f (patch r (front s i) z.1 z.2) +
      f (patch r (front s (i + 1)) z.1 z.2) - 2 * g (patch r (front s i) z.1 z.2))]
  have hc' := (pair_cont r s hw hp).mul (step_cont r s hf i)
  have hu' : Continuous (fun z ↦ 2 * (u i z + u (i + 1) z)) :=
    continuous_const.mul ((hu i).add (hu (i + 1)))
  refine (integral_mono (cInt hc') (cInt hu') he).trans ?_
  rw [integral_const_mul, integral_add (cInt (hu i)) (cInt (hu (i + 1)))]
  linarith only [hv i, hv (i + 1)]

theorem bill_le (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (hs : s ⊆ range (N + 1)) {C : ℝ}
    (hh : ∀ i, CutBound r s w (front s i) C)
    {f : Ω → ℝ} (hf : Continuous f) {v : Bond S N → C(Ω, ℝ)}
    (hv : ∀ d, Hidden N d (v d)) :
    bill r s w f ≤ s.card * (4 * C * ∑ i ∈ s, cost πN w f (v (mark N r i))) := by
  refine (bill_le_steps r s hw hp hs hf).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi ↦ step_price r s hw hp hs hh hf (v _).continuous hi (hv _)

section Wilson

open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (ends ends_pos factor_pos)
variable {t : ℝ}

theorem weight_step (ht : 0 ≤ t) (g h : G) :
    wilson t g ≤ Real.exp (4 * t) * wilson t h := by
  unfold wilson
  rw [← Real.exp_add, Real.exp_le_exp]
  obtain ⟨_,hu⟩ := shiftedChar_bounds G R g
  obtain ⟨hl,_⟩ := shiftedChar_bounds G R h
  norm_num at hu
  linarith only [mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_left hl ht]

omit [∀ i, NeZero (S i)] in
theorem swap_site (ht : 0 ≤ t) {y z : X} {e : Z} (he : ∀ j, j ≠ e → y j = z j)
    (x u : X) (j : Z) :
    wilson t (u j * (y j)⁻¹) * wilson t (x j * (z j)⁻¹) ≤
      (if j = e then Real.exp (8 * t) else 1) *
      (wilson t (x j * (y j)⁻¹) * wilson t (u j * (z j)⁻¹)) := by
  by_cases hj : j = e
  · rw [ite_eq_left hj, show 8 * t = 4 * t + 4 * t by ring, Real.exp_add,
      mul_mul_mul_comm]
    exact mul_le_mul (weight_step ht _ _) (weight_step ht _ _)
      (Real.exp_pos _).le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  · rw [ite_eq_right hj, one_mul, he j hj, mul_comm]

theorem cross (ht : 0 ≤ t) (p p' q q' : D) (e : Z)
    (he : ∀ j, j ≠ e → q.1 j = q'.1 j) :
    edge (wilson t) p' q * edge (wilson t) p q' ≤
      Real.exp (8 * t) * (edge (wilson t) p q * edge (wilson t) p' q') := by
  let x := gauge3D p.2 p.1
  let u := gauge3D p'.2 p'.1
  let f (v z : X) := ∏ j, wilson t (v j * (z j)⁻¹)
  have h : f u q.1 * f x q'.1 ≤ Real.exp (8 * t) * (f x q.1 * f u q'.1) := by
    have hx := prod_le_prod_real univ _ _ (fun j _ ↦
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) (fun j _ ↦ swap_site ht he x u j)
    simpa only [f, wilson, prod_mul_distrib, prod_ite_eq' _ e, mem_univ, ite_true] using hx
  have hp (y : X) : 0 < half (wilson t) y :=
    Real.sqrt_pos.2 (prod_pos fun _ _ ↦ Real.exp_pos _)
  have hnn := mul_pos (mul_pos (hp x) (hp q.1)) (mul_pos (hp u) (hp q'.1))
  have hu := mul_le_mul_of_nonneg_left h hnn.le
  unfold edge factor
  dsimp [f, x, u] at hu
  linarith only [hu]

omit [∀ i, NeZero (S i)] in
theorem at_left {j : ℕ} (hj : j ≤ N) (i : ℕ) (a b : Ω) :
    coord j (patch r (front s i) a b) = if j < i then coord j (patch r s a b) else coord j a := by
  have hh : (tick N j).val = j := min_eq_left hj
  by_cases he : j < i <;> simp [coord, patch, front, hh, he]

omit [∀ i, NeZero (S i)] in
theorem at_right {j : ℕ} (hj : j ≤ N) (i : ℕ) (a b : Ω) :
    coord j (patch r (s \ front s i) a b) =
      if j < i then coord j a else coord j (patch r s a b) := by
  have hh : (tick N j).val = j := min_eq_left hj
  by_cases he : j < i
  · by_cases hs : j ∈ s <;> simp [coord, patch, front, hh, he, hs]
  · simp [coord, patch, front, hh, he]

omit [∀ i, NeZero (S i)] in
theorem one_link {j : ℕ} (hj : j ≤ N) (a b : Ω) (e : Z) (he : e ≠ (r j).2) :
    (coord j a).1 e = (coord j (patch r s a b)).1 e := by
  have hh : (tick N j).val = j := min_eq_left hj
  by_cases hs : j ∈ s
  · cases hd : (r j).1 <;> simp [coord, patch, replaceField, hh, hs, hd, he]
  · simp [coord, patch, hh, hs]

theorem edge_price (ht : 0 ≤ t) {j : ℕ} (hj : j < N) (i : ℕ) (a b : Ω) :
    let k (u : Ω) := edge (wilson t) (coord j u) (coord (j + 1) u)
    k (patch r (front s i) a b) * k (patch r (s \ front s i) a b) ≤
      (if j + 1 = i then Real.exp (8 * t) else 1) * (k a * k (patch r s a b)) := by
  dsimp only
  rw [at_left r s hj.le, at_left r s hj, at_right r s hj.le, at_right r s hj]
  by_cases he : j + 1 = i
  · simp only [ite_eq_left he, ite_eq_left (show j < i by omega),
      ite_eq_right (show ¬ j + 1 < i by omega)]
    exact cross ht (coord j a) (coord j (patch r s a b)) (coord (j + 1) a)
      (coord (j + 1) (patch r s a b)) (r (j + 1)).2 (one_link r s hj a b)
  · rw [ite_eq_right he, one_mul]
    by_cases hu : j < i
    · simp only [ite_eq_left hu, ite_eq_left (show j + 1 < i by omega)]
      exact (mul_comm _ _).le
    · simp only [ite_eq_right hu, ite_eq_right (show ¬ j + 1 < i by omega)]
      exact le_rfl

theorem body_price (ht : 0 ≤ t) (i : ℕ) (a b : Ω) :
    body (wilson t) N (patch r (front s i) a b) *
      body (wilson t) N (patch r (s \ front s i) a b) ≤
      Real.exp (8 * t) * (body (wilson t) N a * body (wilson t) N (patch r s a b)) := by
  let v (j : ℕ) := if j + 1 = i then Real.exp (8 * t) else 1
  have hv : ∏ j ∈ range N, v j ≤ Real.exp (8 * t) := by
    cases i with
    | zero =>
      simp [v, ht]
    | succ i =>
      simp only [v, Nat.succ_inj, prod_ite_eq']
      split
      · exact le_rfl
      · exact Real.one_le_exp (by positivity)
  let h (z : Ω) (j : ℕ) := edge (wilson t) (coord j z) (coord (j + 1) z)
  have hp (z : Ω) (j : ℕ) : 0 < h z j := factor_pos (fun _ ↦ Real.exp_pos _) _ _
  have hx : ∏ j ∈ range N,
      (h (patch r (front s i) a b) j * h (patch r (s \ front s i) a b) j) ≤
      ∏ j ∈ range N, v j * (h a j * h (patch r s a b) j) :=
    prod_le_prod_real _ _ _ (fun j _ ↦ (mul_pos (hp _ j) (hp _ j)).le)
      (fun j hj ↦ edge_price r s ht (mem_range.mp hj) i a b)
  simp only [prod_mul_distrib] at hx
  refine hx.trans ?_
  exact mul_le_mul_of_nonneg_right hv (mul_nonneg
    (prod_pos (fun j _ ↦ hp _ j)).le (prod_pos (fun j _ ↦ hp _ j)).le)

omit [∀ i, NeZero (S i)] in
theorem no_change {j : ℕ} (hj : j ≤ N) (hj' : j ∉ s) (a b : Ω) :
    coord j (patch r s a b) = coord j a := by
  have he : (tick N j).val = j := min_eq_left hj
  simp [coord, patch, he, hj']

variable {k : ℕ} {c : Modes S k} (ht : 0 ≤ t)
    (hc : gramEig G S R t k c = gramTopEig G S R t k) (x : Config S)

local notation "Q" => cylinder ht hc x N

theorem cylinder_cut (hs : s ⊆ Ioo 0 N) (i : ℕ) :
    CutBound r s Q (front s i) (Real.exp (8 * t)) := by
  intro a b
  let K := ends ht hc x N (coord 0 a).1 (coord N a).1
  have he {u : Finset ℕ} (hu : u ⊆ s) :
      Q (patch r u a b) = K * body (wilson t) N (patch r u a b) := by
    unfold Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D.cylinder
    rw [no_change r u (Nat.zero_le _) (fun h ↦ (mem_Ioo.mp (hs (hu h))).1.false),
      no_change r u le_rfl (fun h ↦ (mem_Ioo.mp (hs (hu h))).2.false)]
  rw [he (front_sub s i), he sdiff_subset, he Subset.rfl]
  change K * _ * (K * _) ≤ Real.exp (8 * t) * (K * body (wilson t) N a * (K * _))
  rw [mul_mul_mul_comm, mul_mul_mul_comm K (body (wilson t) N a), mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (body_price r s ht i a b) (mul_self_nonneg K)

theorem sequence_cost (hs : s ⊆ Ioo 0 N)
    {f : Ω → ℝ} (hf : Continuous f) {v : Bond S N → C(Ω, ℝ)}
    (hv : ∀ d, Hidden N d (v d)) :
    bill r s Q f ≤ s.card *
      (4 * Real.exp (8 * t) * ∑ i ∈ s, cost πN Q f (v (mark N r i))) := by
  refine bill_le r s (cylinder_cont ht hc x N) (cylinder_pos ht hc x N) ?_
    (cylinder_cut r s ht hc x hs) hf hv
  exact fun i hi ↦ mem_range.mpr ((mem_Ioo.mp (hs hi)).2.trans (Nat.lt_succ_self _))

def used (N : ℕ) (r : Route S) (s : Finset ℕ) := s.image (mark N r)

omit [∀ i, NeZero (S i)] in
theorem sum_mark (hs : s ⊆ Ioo 0 N) (g : Bond S N → ℝ) :
    ∑ i ∈ s, g (mark N r i) = ∑ d ∈ used N r s, g d := by
  refine (sum_image ?_).symm
  intro i hi j hj he
  have h : min i N = min j N := congrArg (fun z : Bond S N ↦ z.1.val) he
  rwa [min_eq_left (mem_Ioo.mp (hs hi)).2.le, min_eq_left (mem_Ioo.mp (hs hj)).2.le] at h

/-- A finite family of routes can use the entire budget just once,
provided that their marked coordinates do not overlap. -/
theorem family_cost {ι : Type} (a : Finset ι) (ρ : ι → Route S) (σ : ι → Finset ℕ)
    (hs : ∀ i ∈ a, σ i ⊆ Ioo 0 N)
    (hd : (a : Set ι).PairwiseDisjoint fun i ↦ used N (ρ i) (σ i))
    {b : ℝ} (hb : 0 ≤ b) (hσ : ∀ i ∈ a, ((σ i).card : ℝ) ≤ b)
    {f : Ω → ℝ} (hf : Continuous f) {v : Bond S N → C(Ω, ℝ)}
    (hv : ∀ d, Hidden N d (v d)) :
    ∑ i ∈ a, bill (ρ i) (σ i) Q f ≤
      b * (4 * Real.exp (8 * t) * ∑ d, cost πN Q f (v d)) := by
  let g (d : Bond S N) := cost πN Q f (v d)
  have hg (d) : 0 ≤ g d := integral_nonneg fun _ ↦
    mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _)
  let A := a.biUnion (fun i ↦ used N (ρ i) (σ i))
  have he : ∑ d ∈ A, g d ≤ ∑ d, g d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun d _ _ ↦ hg d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4 * Real.exp (8 * t) by positivity)) hb)
  unfold A
  rw [sum_biUnion hd, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i hi ↦ (sequence_cost (ρ i) (σ i) ht hc x (hs i hi) hf hv).trans ?_
  rw [← sum_mark (ρ i) (σ i) (hs i hi) g]
  exact mul_le_mul_of_nonneg_right (hσ i hi)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ hg _))

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)

theorem coefficient_ceiling : faithfulOneLoopSlope su2F ≤ 1858 / 10000 := by
  have hπ : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
  have hden : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
  have hcR : su2F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup := rfl
  unfold faithfulOneLoopSlope
  rw [hcR, killingRatio_su2_eq_kappaFund.1, div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith only [hπ]

theorem short_increment {i : ℕ} (hi : 1000 ≤ i) :
    target (reference i) ≤ reference i + 1289 / 10000 := by
  have hc := faithfulOneLoopSlope_pos su2F
  have ha : 0 < speed := mul_pos hc (Real.log_pos (by norm_num))
  have hu : speed ≤ 1288 / 10000 := by
    unfold speed
    linarith only [coefficient_ceiling, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc]
  have hr : logWeight ≤ 8 / 100 := by unfold logWeight; linarith only [coefficient_ceiling]
  have he : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have h : speed * logWeight / reference i ≤ 1 / 10000 := by
    rw [div_le_iff₀ (reference_pos i)]
    linarith only [mul_le_mul_of_nonneg_left hr ha.le, ha,
      mul_le_mul_of_nonneg_right he ha.le, reference_linear i]
  rw [target_eq]
  linarith only [hu, h]

theorem refined_band {j : ℕ} (hj : 2000000 ≤ j) (hβ : t ∈ band j) :
    t ≤ 129 / 1000 * j := by
  have hb (i : ℕ) (hi : 1000 ≤ i) : reference i ≤ 150 + 1289 / 10000 * i := by
    induction i, hi using Nat.le_induction with
    | base =>
      have h : reference 1000 ∈ band 999 := ⟨le_rfl, (interval_strict 999).le⟩
      have h' := (band_bound (by decide) h).2
      exact (h'.trans (by norm_num : 3 / 20 * (↑(999 : ℕ) : ℝ) ≤ 150)).trans
        (le_add_of_nonneg_right (by positivity))
    | succ n hn ih =>
      rw [Nat.cast_succ]
      linarith only [ih, short_increment hn, interval_strict n]
  have hj' : (2000000 : ℝ) ≤ j := by exact_mod_cast hj
  have hn : 1000 ≤ j := by omega
  exact hβ.2.trans (by linarith only [hj', hb j hn, short_increment hn])

/-- These sequences can be longer than the square root of the physical side. -/
theorem exceeds_sqrt (M : ℕ) [NeZero M] :
    ∀ᶠ j : ℕ in atTop, (↑(2 ^ j * M : ℕ) : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20)) ^ 2 := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (200 * Real.log M))] with j hj
  push_cast
  rw [← Real.exp_log hp, show (2 : ℝ) ^ j = Real.exp (j * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], sq, ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
  linarith only [hj, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]

def allowance (j : ℕ) : ℝ := 65028096 * Real.exp ((j : ℝ) * (-1 / 250))

theorem allowance_summable : Summable allowance :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 / 250 : ℝ) < 0)).mul_left _

theorem compensation (M : ℕ) [NeZero M] {j : ℕ} (hj : 2000000 ≤ j) (hβ : t ∈ band j) :
    Real.exp ((j : ℝ) * (7 / 20)) * Real.exp (8 * t) ≤
      Real.exp ((j : ℝ) * (-1 / 250)) * ((↑(2 ^ j * M : ℕ) : ℝ) ^ 2) := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hh : Real.exp ((j : ℝ) * (7 / 20)) * Real.exp (8 * t) ≤
      Real.exp ((j : ℝ) * (-1 / 250)) * ((2 : ℝ) ^ j) ^ 2 := by
    have h : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [refined_band hj hβ, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg j), Nat.cast_nonneg (α := ℝ) j]
  refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
    (Real.exp_pos _).le)
  push_cast
  exact le_mul_of_one_le_right (by positivity) hM

theorem comparison_budget (M : ℕ) [NeZero M] {j : ℕ} (hj : 2000000 ≤ j) (hβ : t ∈ band j)
    {a z : ℝ} (ha : 0 ≤ a) (h : (↑(2 ^ j * M : ℕ) : ℝ) ^ 2 * a ≤ 16257024 * z) :
    Real.exp ((j : ℝ) * (7 / 20)) * (4 * Real.exp (8 * t) * a) ≤ allowance j * z := by
  have he := mul_le_mul_of_nonneg_right (compensation M hj hβ) ha
  have hv := mul_le_mul_of_nonneg_left h (Real.exp_pos (↑j * (-1 / 250))).le
  unfold allowance
  linarith only [he, hv]

/-- A single nonconstant observable survives every such family,
including families chosen after seeing the observable. -/
def Stable (j N : ℕ) (w : History S N → ℝ) : Prop :=
  let μ := product ((sliceHaar3D G S).prod (siteHaar3D G S)) N
  ∃ f : C(History S N, ℝ), Interior N f ∧ (∀ a, |f a| ≤ 1) ∧ 0 < weight μ w ∧
    (∀ u, weight μ w / 600000 ≤ cost μ w f (fun _ ↦ u)) ∧
    ∀ (ι : Type) (a : Finset ι) (ρ : ι → Route S) (σ : ι → Finset ℕ),
      (∀ i ∈ a, σ i ⊆ Ioo 0 N) →
      (a : Set ι).PairwiseDisjoint (fun i ↦ used N (ρ i) (σ i)) →
      (∀ i ∈ a, ((σ i).card : ℝ) ≤ Real.exp ((j : ℝ) * (7 / 20))) →
      ∑ i ∈ a, bill (ρ i) (σ i) w f ≤ allowance j * weight μ w

theorem stable_of_slow (M : ℕ) [NeZero M] {j : ℕ} (hj : 2000000 ≤ j) (hβ : t ∈ band j)
    (h : Slow (2 ^ j * M) N Q) : Stable j N Q := by
  obtain ⟨f,v,hi,hf,hp,hs,hd,hu⟩ := h
  refine ⟨f,hi,hf,hp,hs,?_⟩
  intro ι a ρ σ ha hρ hσ
  refine (family_cost ht hc x a ρ σ ha hρ (Real.exp_pos _).le hσ f.continuous hd).trans
    (comparison_budget M hj hβ ?_ hu)
  exact sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (cylinder_pos ht hc x N _).le (sq_nonneg _)

def resistant (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let n := l / 2 - 1
  ∃ (ht' : 0 ≤ t) (b : label l j)
    (he : gramEig G (space l) R t (4 * j) b = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), Stable j n (cylinder ht' he u n)

theorem hot_stable (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → resistant M j t := by
  filter_upwards [hot_interval M, eventually_ge_atTop (2000000 : ℕ)] with j hh hj t hβ h
  obtain ⟨ht',b,he,u,ho⟩ := hh t hβ h
  exact ⟨ht',b,he,u,stable_of_slow ht' he u M hj hβ ho⟩

end Wilson

end Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
