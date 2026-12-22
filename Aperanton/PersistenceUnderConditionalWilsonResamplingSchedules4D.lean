import Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D

/-!
# Persistence under conditional Wilson resampling

Each update is a genuine conditional average over the indicated bonds
of the continuous strip. Its orthogonality gives an estimate for an
arbitrary ordered product. Only the individual errors of the original
test enter, even though the projections need not commute.

The strip keeps both end weights. A one-bond schedule may include
both boundaries. Sequences of interior bonds can also be updated
jointly, using the two-copy exchange estimate.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
  (History cylinder cylinder_cont cylinder_pos cost weight Interior Slow hot_interval)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D
  (Route patch patch_cont patches exchange exchange_cont integral_exchange norm norm_cont
    norm_pos norm_fix pairWeight pair_cont pair_first bill used mark next_patch front)

namespace Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D

set_option synthInstance.maxSize 512

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group
local notation "R" => su2FundRep
variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {N : ℕ}

local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "π₂" => Measure.prod πN πN

variable {w : History S N → ℝ} (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (r : Route S) (s : Finset ℕ)

def renew (hw : Continuous w) (hp : ∀ a, 0 < w a) (r : Route S) (s : Finset ℕ)
    (f : Y) : Y where
  toFun a := norm r s (fun b ↦ w b * f b) a / norm r s w a
  continuous_toFun := (norm_cont r s (hw.mul f.continuous)).div (norm_cont r s hw)
    (fun a ↦ (norm_pos r s hw hp a).ne')

def Ignores (r : Route S) (s : Finset ℕ) (f : Ω → ℝ) :=
  ∀ a b, f (patch r s a b) = f a

theorem renewed (f : Y) : Ignores r s (renew hw hp r s f) := by
  intro a b
  simp only [renew, ContinuousMap.coe_mk, norm_fix r s (show s ⊆ s from Subset.rfl)]

def pairing (w : Ω → ℝ) (f g : Y) := ∫ a, w a * (f a * g a) ∂πN

theorem pairing_comm (w : Ω → ℝ) (f g : Y) : pairing w f g = pairing w g f := by
  simp only [pairing, mul_comm (f _) (g _)]

theorem cross_pair (f g : Y) :
    (∫ z, pairWeight r s w z * (f z.1 * g (patch r s z.1 z.2)) ∂π₂) =
      pairing w f (renew hw hp r s g) := by
  have hc : Continuous (fun z ↦ pairWeight r s w z * (f z.1 * g (patch r s z.1 z.2))) :=
    (pair_cont r s hw hp).mul ((f.continuous.comp continuous_fst).mul
      (g.continuous.comp (patch_cont r s)))
  rw [integral_prod _ (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change (∫ b, w a * w (patch r s a b) / norm r s w a *
    (f a * g (patch r s a b)) ∂πN) =
      w a * (f a * ((∫ b, w (patch r s a b) * g (patch r s a b) ∂πN) / norm r s w a))
  rw [← integral_div, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun b ↦ by ring)

omit [∀ i, NeZero (S i)] in
theorem exchange_pair (a b : Ω) :
    patch r s (patch r s a b) (patch r s b a) = a := by
  rw [patches r (show s ⊆ s from Subset.rfl), Finset.sdiff_self]
  exact Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D.patch_empty r a b

theorem detailed (z : Ω × Ω) : pairWeight r s w (exchange r s z) = pairWeight r s w z := by
  rcases z with ⟨a,b⟩
  change w (patch r s a b) * w (patch r s (patch r s a b) (patch r s b a)) /
    norm r s w (patch r s a b) = w a * w (patch r s a b) / norm r s w a
  rw [exchange_pair, norm_fix r s (show s ⊆ s from Subset.rfl), mul_comm]

theorem renew_test (f g : Y) (hg : Ignores r s g) :
    pairing w g (renew hw hp r s f) = pairing w g f := by
  have hh : Continuous (fun a ↦ g a * f a) := g.continuous.mul f.continuous
  rw [← cross_pair hw hp, pairing, ← pair_first r s hw hp hh]
  have hc : Continuous (fun z ↦ pairWeight r s w z * (g z.1 * f (patch r s z.1 z.2))) :=
    (pair_cont r s hw hp).mul ((g.continuous.comp continuous_fst).mul
      (f.continuous.comp (patch_cont r s)))
  rw [← integral_exchange r s hc]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [detailed]
  change pairWeight _ _ _ _ * (g (patch r s z.1 z.2) *
    f (patch r s (patch r s z.1 z.2) (patch r s z.2 z.1))) = _
  rw [hg _ _, exchange_pair]

include hw hp in
theorem pair_second (f : Y) :
    (∫ z, pairWeight r s w z * f (patch r s z.1 z.2) ∂π₂) = ∫ a, w a * f a ∂πN := by
  rw [← pair_first r s hw hp f.continuous]
  have hc : Continuous (fun z : Ω × Ω ↦ pairWeight r s w z * f z.1) :=
    (pair_cont r s hw hp).mul (f.continuous.comp continuous_fst)
  rw [← integral_exchange r s hc]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [detailed]; rfl)

private lemma iAdd {D : Type*} [MeasurableSpace D] {μ : Measure D} {f g : D → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a ↦ f a + g a) μ := hf.add hg

include hw in
theorem square_cost (f g : Y) :
    cost πN w f g = pairing w f f + pairing w g g - 2 * pairing w f g := by
  have h (u v : Y) : Integrable (fun a ↦ w a * (u a * v a)) πN :=
    cInt (hw.mul (u.continuous.mul v.continuous))
  unfold cost pairing
  rw [← integral_const_mul, ← integral_add (h f f) (h g g),
    ← integral_sub (iAdd (h f f) (h g g)) ((h f g).const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun a ↦ by ring)

theorem bill_pairing (f : Y) :
    bill r s w f = 2 * pairing w f f - 2 * pairing w f (renew hw hp r s f) := by
  have h₁ : (∫ z, pairWeight r s w z * (f z.1 * f z.1) ∂π₂) = pairing w f f :=
    pair_first r s hw hp (f.continuous.mul f.continuous)
  have h₂ : (∫ z, pairWeight r s w z *
      (f (patch r s z.1 z.2) * f (patch r s z.1 z.2)) ∂π₂) = pairing w f f :=
    pair_second hw hp r s (f * f)
  have hp' := pair_cont r s hw hp
  have hu := f.continuous.comp (patch_cont r s)
  have hv : Continuous (fun z : Ω × Ω ↦ f z.1) := f.continuous.comp continuous_fst
  have ha : Integrable (fun z ↦ pairWeight r s w z * (f z.1 * f z.1)) π₂ :=
    cInt (hp'.mul (hv.mul hv))
  have hb : Integrable (fun z ↦ pairWeight r s w z * (f (patch r s z.1 z.2) *
    f (patch r s z.1 z.2))) π₂ := cInt (hp'.mul (hu.mul hu))
  have hc : Integrable (fun z ↦ pairWeight r s w z * (f z.1 * f (patch r s z.1 z.2))) π₂ :=
    cInt (hp'.mul (hv.mul hu))
  rw [two_mul, ← cross_pair hw hp]
  conv_rhs =>
    lhs
    lhs
    rw [← h₁]
  conv_rhs =>
    lhs
    rhs
    rw [← h₂]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_sub (iAdd ha hb) (hc.const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

theorem half_bill (f : Y) :
    cost πN w f (renew hw hp r s f) = bill r s w f / 2 := by
  rw [square_cost hw, bill_pairing hw hp, renew_test hw hp r s f _ (renewed hw hp r s f),
    pairing_comm w (renew hw hp r s f) f]
  ring

/-- Project the moving test once. The increment is controlled by
any representative of the original test that ignores this update. -/
theorem advance (f g v : Y) (hv : Ignores r s v) :
    cost πN w f (renew hw hp r s g) ≤ cost πN w f g + cost πN w f v := by
  let u := renew hw hp r s g
  have hu : Ignores r s u := renewed hw hp r s g
  have hvu : Ignores r s (v - u) := by
    intro a b
    change v (patch r s a b) - u (patch r s a b) = v a - u a
    rw [hv a b, hu a b]
  have hi (p : Y) : Integrable (fun a ↦ w a * ((v - u) a * p a)) πN :=
    cInt (hw.mul ((v - u).continuous.mul p.continuous))
  have he : pairing w (v - u) g - pairing w (v - u) u = 0 :=
    sub_eq_zero.mpr (renew_test hw hp r s g _ hvu).symm
  unfold pairing at he
  rw [← integral_sub (hi g) (hi u)] at he
  change cost πN w f u ≤ _
  have hc (p : Y) : Integrable (fun a ↦ w a * (f a - p a) ^ 2) πN :=
    cInt (hw.mul ((f.continuous.sub p.continuous).pow 2))
  have hz := ((hi g).sub' (hi u)).const_mul 2
  unfold cost
  rw [← integral_add (hc g) (hc v)]
  have hh := integral_mono (hc u) (iAdd (iAdd (hc g) (hc v)) hz) (fun a ↦ by
    simp only [ContinuousMap.sub_apply]
    nlinarith only [mul_nonneg (hp a).le (sq_nonneg ((g a - u a) - (f a - v a)))])
  rwa [integral_add (iAdd (hc g) (hc v)) hz, integral_const_mul, he, mul_zero, add_zero] at hh

/-- A single operation either resamples a bond or a whole sequence.
The first case can operate at the ends as well. -/
abbrev Draw (S : Fin 3 → ℕ) (N : ℕ) := Bond S N ⊕ (Route S × Finset ℕ)

def choices (d : Draw S N) : Route S × Finset ℕ :=
  match d with
  | .inl e => (fun _ ↦ e.2, {e.1.val})
  | .inr p => p

def Valid (d : Draw S N) : Prop :=
  match d with
  | .inl _ => True
  | .inr p => p.2 ⊆ Ioo 0 N

def update (hw : Continuous w) (hp : ∀ a, 0 < w a) (d : Draw S N) (f : Y) :=
  renew hw hp (choices d).1 (choices d).2 f

def evolution (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (plan : ℕ → Draw S N) (f : Y) : ℕ → Y
  | 0 => f
  | n + 1 => update hw hp (plan n) (evolution hw hp plan f n)

omit [∀ i, NeZero (S i)] in
theorem bond_patch (e : Bond S N) (a b : Ω) :
    patch (fun _ ↦ e.2) {e.1.val} a b = alter N e a (b e.1) := by
  funext i
  by_cases h : i = e.1
  · subst i
    simp [patch, alter]
  · have hh : i.val ≠ e.1.val := fun he ↦ h (Fin.ext he)
    simp [patch, alter, h, hh]

omit [∀ i, NeZero (S i)] in
theorem ignores_bond (e : Bond S N) {f : Ω → ℝ} (hf : Hidden N e f) :
    Ignores (fun _ ↦ e.2) {e.1.val} f := by
  intro a b
  rw [bond_patch, hf _ _]

theorem single_step (d : Bond S N) (f g v : Y) (hv : Hidden N d v) :
    cost πN w f (update hw hp (.inl d) g) ≤ cost πN w f g + cost πN w f v :=
  advance hw hp _ _ f g v (ignores_bond d hv)

theorem joint_step (f g : Y) :
    cost πN w f (update hw hp (.inr (r, s)) g) ≤
      cost πN w f g + bill r s w f / 2 := by
  rw [← half_bill hw hp]
  exact advance hw hp r s f g _ (renewed hw hp r s f)

def price (t : ℝ) (d : Draw S N) (e : Bond S N) : ℝ :=
  match d with
  | .inl b => if e = b then 1 else 0
  | .inr p => if e ∈ used N p.1 p.2 then 2 * Real.exp (8 * t) * p.2.card else 0

def charge (t : ℝ) (plan : ℕ → Draw S N) (n : ℕ) (e : Bond S N) :=
  ∑ i ∈ range n, price t (plan i) e

theorem price_total (t : ℝ) (hs : s ⊆ Ioo 0 N) (a : Bond S N → ℝ) :
    ∑ d, price t (.inr (r,s)) d * a d =
      2 * Real.exp (8 * t) * s.card * ∑ i ∈ s, a (mark N r i) := by
  rw [ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D.sum_mark r s hs a, Finset.mul_sum]
  simp only [price, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show univ.filter (fun d ↦ d ∈ used N r s) = used N r s from by ext; simp]

section Dynamics

open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (sequence_cost)

variable {t : ℝ} {k : ℕ} {b : Modes S k} (ht : 0 ≤ t)
  (hb : gramEig G S R t k b = gramTopEig G S R t k) (x : Config S)

local notation "Q" => cylinder ht hb x N
local notation "hc" => cylinder_cont ht hb x N
local notation "hz" => cylinder_pos ht hb x N

theorem one_update (d : Draw S N) (hd : Valid d) (f g : Y)
    (v : Bond S N → Y) (hv : ∀ e, Hidden N e (v e)) :
    cost πN Q f (update hc hz d g) ≤ cost πN Q f g +
      ∑ e, price t d e * cost πN Q f (v e) := by
  rcases d with d | ⟨r',s'⟩
  · simpa [price] using single_step hc hz d f g (v d) (hv d)
  · change s' ⊆ Ioo 0 N at hd
    rw [price_total r' s' t hd (fun e ↦ cost πN Q f (v e))]
    refine (joint_step hc hz r' s' f g).trans (add_le_add le_rfl ?_)
    linarith only [sequence_cost r' s' ht hb x hd f.continuous hv]

theorem all_updates (plan : ℕ → Draw S N) (n : ℕ) (ha : ∀ i < n, Valid (plan i))
    (f : Y) (v : Bond S N → Y) (hv : ∀ e, Hidden N e (v e)) :
    cost πN Q f (evolution hc hz plan f n) ≤
      ∑ e, charge t plan n e * cost πN Q f (v e) := by
  induction n with
  | zero => simp [charge, evolution, cost]
  | succ n ih =>
    rw [evolution]
    refine (one_update ht hb x _ (ha n (Nat.lt_succ_self n)) f _ v hv).trans ?_
    simp only [charge, sum_range_succ, add_mul, sum_add_distrib]
    exact add_le_add (ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) le_rfl

theorem paid_updates (plan : ℕ → Draw S N) (n : ℕ) (ha : ∀ i < n, Valid (plan i))
    {a : ℝ} (h : ∀ e, charge t plan n e ≤ a)
    (f : Y) (v : Bond S N → Y) (hv : ∀ e, Hidden N e (v e)) :
    cost πN Q f (evolution hc hz plan f n) ≤ a * ∑ e, cost πN Q f (v e) := by
  refine (all_updates ht hb x plan n ha f v hv).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (h e)
    (integral_nonneg fun _ ↦ mul_nonneg (hz _).le (sq_nonneg _))

include hw hp in
theorem test_triangle (f g : Y) (u : ℝ) :
    cost πN w f (fun _ ↦ u) ≤ 2 * cost πN w f g + 2 * cost πN w g (fun _ ↦ u) := by
  have h (p : Y) (q : Ω → ℝ) (hq : Continuous q) :
      Integrable (fun a ↦ w a * (p a - q a) ^ 2) πN :=
    cInt (hw.mul ((p.continuous.sub hq).pow 2))
  unfold cost
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((h f g g.continuous).const_mul 2)
      ((h g _ continuous_const).const_mul 2)]
  refine integral_mono (h f _ continuous_const)
    (iAdd ((h f g g.continuous).const_mul 2) ((h g _ continuous_const).const_mul 2)) ?_
  intro a
  dsimp only
  nlinarith only [mul_nonneg (hp a).le (sq_nonneg (f a - 2 * g a + u))]

/-- With at most this much expenditure at every bond, a single signal
retains a positive distance from all constants under all schedules. -/
def Persistent (w : History S N → ℝ) (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (t a : ℝ) : Prop :=
  ∃ f : Y, Interior N f ∧ (∀ y, |f y| ≤ 1) ∧ 0 < weight πN w ∧
    ∀ (plan : ℕ → Draw S N) (n : ℕ), (∀ i < n, Valid (plan i)) →
      (∀ e, charge t plan n e ≤ a) →
      ∀ u, weight πN w / 2400000 ≤ cost πN w (evolution hw hp plan f n) (fun _ ↦ u)

theorem persistence {L : ℕ} (h : Slow L N Q) :
    Persistent Q hc hz t ((L : ℝ) ^ 2 / 40000000000000) := by
  obtain ⟨f,v,hi,hf,hp',hs,hd,hu⟩ := h
  refine ⟨f,hi,hf,hp',?_⟩
  intro plan n ha he u
  have hu' := paid_updates ht hb x plan n ha he f v hd
  have hq := (hs u).trans (test_triangle hc hz f (evolution hc hz plan f n) u)
  linarith only [hq, hu', hu, hp']

end Dynamics

section Interval

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.GroundedYangMillsSimplyConnected4D

def enduring (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let n := l / 2 - 1
  ∃ (ht' : 0 ≤ t) (b : label l j)
    (he : gramEig G (space l) R t (4 * j) b = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), Persistent (cylinder ht' he u n)
      (cylinder_cont ht' he u n) (cylinder_pos ht' he u n) t ((l : ℝ) ^ 2 / 40000000000000)

theorem hot_persistence (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → enduring M j t := by
  filter_upwards [hot_interval M] with j hh t hβ h
  obtain ⟨ht',b,he,u,ho⟩ := hh t hβ h
  exact ⟨ht',b,he,u,persistence ht' he u ho⟩

/-- Each bounded interior test may use its own order of updates.
The oscillation threshold is absolute. -/
def relaxes (w : History S N → ℝ) (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (t a : ℝ) : Prop :=
  ∀ f : Y, Interior N f → (∀ y, |f y| ≤ 1) →
    ∃ (plan : ℕ → Draw S N) (n : ℕ), (∀ i < n, Valid (plan i)) ∧
      (∀ e, charge t plan n e ≤ a) ∧
      ∀ y z, |evolution hw hp plan f n y - evolution hw hp plan f n z| ≤ 1 / 1600

theorem relaxation_excludes_persistence {t a : ℝ} (h : relaxes w hw hp t a) :
    ¬ Persistent w hw hp t a := by
  rintro ⟨f,hi,hf,hp',hs⟩
  obtain ⟨p,n,hv,he,hu⟩ := h f hi hf
  let g := evolution hw hp p f n
  have hc : cost πN w g (fun _ ↦ g 1) ≤ weight πN w * (1 / 1600) ^ 2 := by
    unfold weight
    rw [← integral_mul_const]
    refine integral_mono (cInt (hw.mul ((g.continuous.sub continuous_const).pow 2)))
      (cInt (hw.mul continuous_const)) fun y ↦ ?_
    have hq : |g y - g 1| ≤ (1 : ℝ) / 1600 := hu y 1
    refine mul_le_mul_of_nonneg_left ?_ (hp y).le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq 2
  have hl : weight πN w / 2400000 ≤ cost πN w g (fun _ ↦ g 1) := hs p n hv he _
  linarith only [hp', hc, hl]

def rapid (M j : ℕ) [NeZero M] (t C : ℝ) : Prop :=
  let l := 2 ^ j * M
  let n := l / 2 - 1
  ∀ (ht' : 0 ≤ t) (b : label l j)
    (he : gramEig G (space l) R t (4 * j) b = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), relaxes (cylinder ht' he u n)
      (cylinder_cont ht' he u n) (cylinder_pos ht' he u n) t (C * ((2 : ℝ) ^ j) ^ 2)

theorem low_of_rapid (M : ℕ) [NeZero M] {C : ℝ}
    (hM : 40000000000000 * C ≤ (M : ℝ) ^ 2) :
    ∀ᶠ j in atTop, ∀ t ∈ band j, rapid M j t C → lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [hot_persistence M] with j hh t hβ hm
  by_contra! h
  obtain ⟨ht',b,he,u,ho⟩ := hh t hβ h
  refine relaxation_excludes_persistence _ _ (t := t) ?_ ho
  have hq : C * ((2 : ℝ) ^ j) ^ 2 ≤ ((↑(2 ^ j * M : ℕ) : ℝ) ^ 2 / 40000000000000) := by
    push_cast
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg ((2 : ℝ) ^ j))]
  intro f hi hf
  obtain ⟨p,n,ha,hq',hu⟩ := hm ht' b he u f hi hf
  exact ⟨p,n,ha,fun d ↦ (hq' d).trans hq,hu⟩

theorem wall1_of_rapid (M : ℕ) [NeZero M] {C : ℝ}
    (hM : 40000000000000 * C ≤ (M : ℝ) ^ 2)
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, rapid M j t C) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [low_of_rapid M hM, h] with j hj hu
  obtain ⟨t,hβ,hm⟩ := hu
  exact ⟨t,hβ,hj t hβ hm⟩

end Interval

end Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
