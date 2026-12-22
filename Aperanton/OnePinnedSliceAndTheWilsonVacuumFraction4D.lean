import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
import Aperanton.WeightedGramBlocks
import Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D

/-!
# Testing the Wilson comparison with one boundary field

For a symmetric slab B the fraction captured by a trial wave f is
‖Bf‖² / (‖B‖²_HS ‖f‖²). A square of this quantity is bounded by the
normalized mass of the doubled slab. In the other direction, some
single row of B captures at least that normalized mass.

The estimates apply directly to the exponential Wilson weights. No
spectral cutoff occurs in the pinned boundary integrals. A positive
trial from free temporal boundaries is within a prescribed factor of
the score of every pin after an explicit number of steps.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.ClayYangMillsDefs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

namespace Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ}

def energy (f : X → ℝ) := ∫ x, f x ^ 2 ∂μ

def evolve (w : X → X → ℝ) (f : X → ℝ) (x : X) :=
  ∫ y, w x y * f y ∂μ

def capture (w : X → X → ℝ) (f : X → ℝ) :=
  energy μ (evolve μ w f) / (mass μ w * energy μ f)

/-- Pinned partition functions of one and two joined slabs. -/
def pinned (w : X → X → ℝ) (y : X) :=
  energy μ (joinSlabs μ w w y) / (mass μ w * energy μ (w y))

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsProbabilityMeasure μ] in
theorem energy_nonneg (f : X → ℝ) : 0 ≤ energy μ f :=
  integral_nonneg fun _ ↦ sq_nonneg _

omit [SecondCountableTopology X] in
theorem energy_pos {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < energy μ f := by
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (f x))
    (integrable_of_continuous_compact μ (hf.pow 2))).mpr
  have hs : Function.support (fun x ↦ f x ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (pow_pos (hp x) 2).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

theorem evolve_cont (hw : Continuous (Function.uncurry w)) {f : X → ℝ} (hf : Continuous f) :
    Continuous (evolve μ w f) :=
  continuous_integral_compact μ (fun x y ↦ w x y * f y) (hw.mul (hf.comp continuous_snd))

theorem join_cont (hw : Continuous (Function.uncurry w)) :
    Continuous (Function.uncurry (joinSlabs μ w w)) :=
  continuous_integral_compact μ (fun q : X × X ↦ fun z ↦ w q.1 z * w z q.2)
    ((hw.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hw.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

theorem rows_cont (hw : Continuous (Function.uncurry w)) :
    Continuous (fun y ↦ energy μ (w y)) :=
  continuous_integral_compact μ (fun x y ↦ w x y ^ 2) (hw.pow 2)

theorem rows_total (hw : Continuous (Function.uncurry w)) :
    ∫ x, energy μ (w x) ∂μ = mass μ w :=
  (integral_prod _ (integrable_of_continuous_compact (μ.prod μ) (hw.pow 2))).symm

theorem symmetry (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, f x * evolve μ w g x ∂μ = ∫ x, evolve μ w f x * g x ∂μ := by
  have hi : Integrable (Function.uncurry fun x y ↦ f x * (w x y * g y)) (μ.prod μ) :=
    integrable_of_continuous_compact _ ((hf.comp continuous_fst).mul
      (hw.mul (hg.comp continuous_snd)))
  simp only [evolve, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hs x y]; ring))

theorem evolve_twice (hw : Continuous (Function.uncurry w))
    {f : X → ℝ} (hf : Continuous f) (x : X) :
    evolve μ w (evolve μ w f) x = evolve μ (joinSlabs μ w w) f x := by
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (Function.uncurry fun y z ↦ w x y * (w y z * f z)) (μ.prod μ) :=
    integrable_of_continuous_compact _ ((hx.comp continuous_fst).mul
      (hw.mul (hf.comp continuous_snd)))
  simp only [evolve, joinSlabs, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap hi]
  simp_rw [mul_assoc]

theorem energy_pair (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f : X → ℝ} (hf : Continuous f) :
    energy μ (evolve μ w f) =
      ∫ q : X × X, joinSlabs μ w w q.1 q.2 * (f q.1 * f q.2) ∂μ.prod μ := by
  have hi : Integrable (fun q : X × X ↦ joinSlabs μ w w q.1 q.2 * (f q.1 * f q.2))
      (μ.prod μ) :=
    integrable_of_continuous_compact _
      ((join_cont μ hw).mul ((hf.comp continuous_fst).mul (hf.comp continuous_snd)))
  have he := symmetry μ hw hs hf (evolve_cont μ hw hf)
  unfold energy
  simp only [sq]
  rw [← he, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [evolve_twice μ hw hf, evolve, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_left_comm _ _ _)

theorem energy_square (hw : Continuous (Function.uncurry w)) (hs : ∀ x y, w x y = w y x)
    {f : X → ℝ} (hf : Continuous f) :
    energy μ (evolve μ w f) ^ 2 ≤ mass μ (joinSlabs μ w w) * energy μ f ^ 2 := by
  let a := fun q : X × X ↦ f q.1 * f q.2
  have ha : Continuous a := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have hh : (∫ q, a q * a q ∂μ.prod μ) = energy μ f ^ 2 := by
    have hi : Integrable (fun q ↦ a q * a q) (μ.prod μ) :=
      integrable_of_continuous_compact _ (ha.mul ha)
    rw [integral_prod _ hi]
    have he (x y : X) : a (x, y) * a (x, y) = f x ^ 2 * f y ^ 2 := by simp [a, ← sq, mul_pow]
    simp_rw [he]
    rw [show (∫ x, ∫ y, f x ^ 2 * f y ^ 2 ∂μ ∂μ) =
      (∫ x, f x ^ 2 ∂μ) * (∫ y, f y ^ 2 ∂μ) by
        simp_rw [integral_const_mul, integral_mul_const]]
    exact (sq _).symm
  have hc := integral_mul_sq_le (μ.prod μ) (join_cont μ hw) ha
  rw [hh] at hc
  rw [energy_pair μ hw hs hf]
  simpa only [mass, Function.uncurry_apply_pair, Function.uncurry, ← sq] using hc

theorem capture_square (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f : X → ℝ} (hf : Continuous f) :
    capture μ w f ^ 2 ≤ mass μ (joinSlabs μ w w) / mass μ w ^ 2 := by
  have hm := mass_pos μ hw hp
  rcases (energy_nonneg μ f).eq_or_lt with h|h
  · rw [capture, ← h, mul_zero, div_zero, zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  rw [capture, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (energy_square μ hw hs hf) (sq_nonneg (mass μ w))
  linarith only [hh]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsProbabilityMeasure μ] in
theorem pinned_eq (hs : ∀ x y, w x y = w y x) (y : X) :
    pinned μ w y = capture μ w (w y) := by
  have he : evolve μ w (w y) = joinSlabs μ w w y := by
    funext x
    unfold evolve joinSlabs
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only
      rw [hs x z, mul_comm])
  rw [capture, he, pinned]

theorem pinned_witness (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    ∃ y, mass μ (joinSlabs μ w w) / mass μ w ^ 2 ≤ pinned μ w y := by
  let j := joinSlabs μ w w
  let c := mass μ j / mass μ w
  have hi : Integrable (fun y ↦ energy μ (j y)) μ :=
    integrable_of_continuous_compact μ (rows_cont μ (join_cont μ hw))
  have hk : Integrable (fun y ↦ energy μ (w y)) μ :=
    integrable_of_continuous_compact μ (rows_cont μ hw)
  have hd : Integrable (fun y ↦ energy μ (j y) - c * energy μ (w y)) μ :=
    hi.sub (hk.const_mul c)
  obtain ⟨y, hy⟩ := exists_integral_le hd
  have hm := mass_pos μ hw hp
  have he : (∫ y, energy μ (j y) - c * energy μ (w y) ∂μ) = 0 := by
    rw [integral_sub, integral_const_mul, rows_total μ (join_cont μ hw), rows_total μ hw,
      show c * mass μ w = mass μ j from div_mul_cancel₀ _ hm.ne', sub_self]
    · exact hi
    · exact hk.const_mul c
  rw [he] at hy
  have hr := energy_pos μ (f := w y) (hw.comp (continuous_const.prodMk continuous_id)) (hp y)
  refine ⟨y, ?_⟩
  change mass μ j / mass μ w ^ 2 ≤ energy μ (j y) / (mass μ w * energy μ (w y))
  have h := sub_nonneg.mp hy
  unfold c at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hm] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hm.le]

omit [SecondCountableTopology X] in
theorem evolve_pos (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (x : X) :
    0 < evolve μ w f x := by
  have hc : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun y ↦ w x y * f y) μ :=
    integrable_of_continuous_compact μ (hc.mul hf)
  apply (integral_pos_iff_support_of_nonneg (fun y ↦
    (mul_pos (hp x y) (hf₀ y)).le) hi).mpr
  have hs : Function.support (fun y ↦ w x y * f y) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (mul_pos (hp x y) (hf₀ y)).ne'
  rw [hs, measure_univ]
  exact zero_lt_one

/-- Power iteration improves the test wave at fixed physical size. -/
theorem capture_step (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) :
    capture μ w f ≤ capture μ w (evolve μ w f) := by
  have hf' := evolve_cont μ hw hf
  have hm := mass_pos μ hw hp
  have hp₁ := energy_pos μ hf hf₀
  have hp₂ := energy_pos μ hf' (evolve_pos μ hw hp hf hf₀)
  have hc := integral_mul_sq_le μ hf (evolve_cont μ hw hf')
  rw [symmetry μ hw hs hf hf'] at hc
  have hh : energy μ (evolve μ w f) ^ 2 ≤ energy μ f * energy μ (evolve μ w (evolve μ w f)) := by
    simpa only [energy, sq] using hc
  rw [capture, capture, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hm.le]

theorem orbit_pos (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (n : ℕ) :
    Continuous ((evolve μ w)^[n] f) ∧ ∀ x, 0 < (evolve μ w)^[n] f x := by
  induction n with
  | zero => exact ⟨hf, hf₀⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨evolve_cont μ hw ih.1, evolve_pos μ hw hp ih.1 ih.2⟩

theorem capture_mono (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) :
    Monotone (fun n : ℕ ↦ capture μ w ((evolve μ w)^[n] f)) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨hc, h₀⟩ := orbit_pos μ hw hp hf hf₀ n
  simp only [Function.iterate_succ_apply']
  exact capture_step μ hw hp hs hc h₀

private theorem step_energy (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) :
    energy μ (evolve μ w f) = (mass μ w * capture μ w f) * energy μ f := by
  have hm := mass_pos μ hw hp
  have he := energy_pos μ hf hf₀
  rw [capture]
  field_simp

theorem power_bounds (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (n : ℕ) :
    (mass μ w * capture μ w f) ^ n * energy μ f ≤ energy μ ((evolve μ w)^[n] f) ∧
      energy μ ((evolve μ w)^[n] f) ≤
      (mass μ w * capture μ w ((evolve μ w)^[n] f)) ^ n * energy μ f := by
  have hm := mass_pos μ hw hp
  have he (g) : 0 ≤ mass μ w * capture μ w g :=
    mul_nonneg hm.le (div_nonneg (energy_nonneg μ _) (mul_nonneg hm.le (energy_nonneg μ _)))
  have hmono := capture_mono μ hw hp hs hf hf₀
  induction n with
  | zero => simp
  | succ n ih =>
    let u := (evolve μ w)^[n] f
    obtain ⟨hc, h₀⟩ := orbit_pos μ hw hp hf hf₀ n
    have ha : mass μ w * capture μ w f ≤ mass μ w * capture μ w u :=
      mul_le_mul_of_nonneg_left (hmono (Nat.zero_le n)) hm.le
    have hb : mass μ w * capture μ w u ≤ mass μ w * capture μ w ((evolve μ w)^[n + 1] f) :=
      mul_le_mul_of_nonneg_left (hmono (Nat.le_succ n)) hm.le
    have hu : energy μ ((evolve μ w)^[n+1] f) =
        mass μ w * capture μ w u * energy μ u := by
      rw [Function.iterate_succ_apply']
      exact step_energy μ hw hp hc h₀
    rw [hu, pow_succ', pow_succ' _ n, mul_assoc _ (_ ^ n), mul_assoc _ (_ ^ n)]
    constructor
    · exact mul_le_mul ha ih.1 (mul_nonneg (pow_nonneg (he _) _) (energy_nonneg μ _)) (he _)
    · exact mul_le_mul hb (ih.2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (he _) hb n) (energy_nonneg μ _))) (energy_nonneg μ _) (he _)

private theorem order_power (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    {f g : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    {c : ℝ} (hle : ∀ x, f x ≤ c * g x) (n : ℕ) :
    ∀ x, (evolve μ w)^[n] f x ≤ c * (evolve μ w)^[n] g x := by
  induction n with
  | zero => exact hle
  | succ n ih =>
    intro x
    have hc : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    have hf' := (orbit_pos μ hw hp hf hf₀ n).1
    have hg' := (orbit_pos μ hw hp hg hg₀ n).1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evolve, evolve,
      ← integral_const_mul]
    refine integral_mono (integrable_of_continuous_compact _ (hc.mul hf'))
      (integrable_of_continuous_compact _ (continuous_const.mul (hc.mul hg'))) fun z ↦ ?_
    dsimp only
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (ih z) (hp x z).le

/-- An arbitrary strictly positive starting field eventually realizes the
score of every trial with controlled pointwise ratio. The input is the
cost of domination at the initial slice, paid just once. -/
theorem power_comparison (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f g : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x)
    {c : ℝ} (hle : ∀ x, f x ≤ c * g x) {n : ℕ} (hn : 0 < n)
    {q : ℝ} (hq : 0 ≤ q) (hcost : c ^ 2 * energy μ g ≤ q ^ n * energy μ f) :
    capture μ w f ≤ q * capture μ w ((evolve μ w)^[n] g) := by
  let F := (evolve μ w)^[n] f
  let H := (evolve μ w)^[n] g
  obtain ⟨hc, hh⟩ := orbit_pos μ hw hp hf hf₀ n
  have hd := (orbit_pos μ hw hp hg hg₀ n).1
  have he : energy μ F ≤ c ^ 2 * energy μ H := by
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_continuous_compact _ (hc.pow 2))
      (integrable_of_continuous_compact _ (continuous_const.mul (hd.pow 2))) fun x ↦ ?_
    dsimp only
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hh x).le (order_power μ hw hp hf hf₀ hg hg₀ hle n x) _
  have hm := mass_pos μ hw hp
  have hj : 0 ≤ mass μ w * capture μ w H :=
    mul_nonneg hm.le (div_nonneg (energy_nonneg μ _) (mul_nonneg hm.le (energy_nonneg μ _)))
  have hb := (power_bounds μ hw hp hs hf hf₀ n).1.trans
    (he.trans (mul_le_mul_of_nonneg_left (power_bounds μ hw hp hs hg hg₀ n).2 (sq_nonneg _)))
  have hu : (mass μ w * capture μ w f) ^ n * energy μ f ≤
      (q * (mass μ w * capture μ w H)) ^ n * energy μ f := by
    refine hb.trans ?_
    rw [mul_pow q]
    calc
      _ = (mass μ w * capture μ w H) ^ n * (c ^ 2 * energy μ g) := by
        unfold H
        ring
      _ ≤ _ := by
        rw [mul_assoc (q ^ n), mul_left_comm (q ^ n)]
        exact mul_le_mul_of_nonneg_left hcost (pow_nonneg hj _)
  have h := le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg hq hj)
    (le_of_mul_le_mul_right hu (energy_pos μ hf hf₀))
  rw [mul_left_comm q] at h
  exact le_of_mul_le_mul_left h hm

theorem capture_comparison (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) {f g : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x) {K : ℝ}
    (hrel : ∀ x z, f x * g z ≤ K * f z * g x) {n : ℕ} (hn : 0 < n)
    {q : ℝ} (hq : 0 ≤ q) (hcost : K ^ 2 ≤ q ^ n) :
    capture μ w f ≤ q * capture μ w ((evolve μ w)^[n] g) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.div hg fun x ↦ (hg₀ x).ne').continuousOn
  let c := f a / g a
  have hc : 0 ≤ c := (div_pos (hf₀ a) (hg₀ a)).le
  have hle (x) : f x ≤ c * g x := (div_le_iff₀ (hg₀ x)).mp (ha (Set.mem_univ x))
  refine power_comparison μ hw hp hs hf hf₀ hg hg₀ hle hn hq ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (energy_nonneg μ f))
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_compact _ (continuous_const.mul (hg.pow 2)))
    (integrable_of_continuous_compact _ (continuous_const.mul (hf.pow 2))) fun z ↦ ?_
  have hh : c * g z ≤ K * f z := by
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (hg₀ a)]
    exact hrel a z
  dsimp only
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc (hg₀ z).le) hh _

end Kernel

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (t : ℝ) (m : ℕ)

local notation "μW" => sliceHaar3D G (spatial m)
local notation "B" => wilsonSlab C t (spatial m) m
local notation "A" => swapDefect4D G C.wilsonPlaq t (2 * (m + 1))

def wilsonPin (y : WilsonSlice G m) := pinned μW B y

theorem wilson_purity (ht : 0 ≤ t) :
    mass μW (joinSlabs μW B B) / mass μW B ^ 2 = Real.exp (-A) := by
  have hc := wilsonLayer_continuous C t (spatial m)
  have hw := continuous_slab μW hc m
  have hp := slab_pos μW hc (wilsonLayer_pos C t (spatial m)) m
  have hs := slab_symm μW hc (wilsonLayer_symm C t (spatial m)) m
  have h := (normalized_replica_identity C t m ht).trans (replica_identity μW hw hp hs)
  exact (sub_right_inj.mp h).symm

theorem wilson_capture (ht : 0 ≤ t) {f : WilsonSlice G m → ℝ} (hf : Continuous f) :
    capture μW B f ^ 2 ≤ Real.exp (-A) := by
  have hc := wilsonLayer_continuous C t (spatial m)
  rw [← wilson_purity C t m ht]
  exact capture_square μW (continuous_slab μW hc m)
    (slab_pos μW hc (wilsonLayer_pos C t (spatial m)) m)
    (slab_symm μW hc (wilsonLayer_symm C t (spatial m)) m) hf

/-- The square of each individual boundary score is bounded by the
purity. The field may be chosen after the coupling and the side. -/
theorem wilson_pin_square (ht : 0 ≤ t) (y : WilsonSlice G m) :
    wilsonPin C t m y ^ 2 ≤ Real.exp (-A) := by
  have hc := wilsonLayer_continuous C t (spatial m)
  have hs := slab_symm μW hc (wilsonLayer_symm C t (spatial m)) m
  rw [wilsonPin, pinned_eq μW (w := B) hs]
  exact wilson_capture C t m ht
    ((continuous_slab μW hc m).comp (continuous_const.prodMk continuous_id))

theorem wilson_pin_exists (ht : 0 ≤ t) :
    ∃ y, Real.exp (-A) ≤ wilsonPin C t m y := by
  have hc := wilsonLayer_continuous C t (spatial m)
  rw [← wilson_purity C t m ht]
  exact pinned_witness μW (continuous_slab μW hc m)
    (slab_pos μW hc (wilsonLayer_pos C t (spatial m)) m)

/-- A single trial wave with the requisite score certifies the box. -/
theorem defect_of_capture (ht : 0 ≤ t) {f : WilsonSlice G m → ℝ} (hf : Continuous f)
    (h : 94 / 95 ≤ capture μW B f) : A ≤ 1 / 47 := by
  have hh := (pow_le_pow_left₀ (by norm_num) h 2).trans (wilson_capture C t m ht hf)
  have hq : 94 / 95 ≤ Real.exp (-(A / 2)) := by
    apply (sq_le_sq₀ (by norm_num) (Real.exp_pos _).le).mp
    rw [sq (Real.exp _), ← Real.exp_add, show -(A / 2) + -(A / 2) = -A by ring]
    exact hh
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hq
  linarith only [hq, Real.add_one_le_exp (A / 2)]

theorem defect_of_pin (ht : 0 ≤ t) {y : WilsonSlice G m}
    (h : 94 / 95 ≤ wilsonPin C t m y) : A ≤ 1 / 47 := by
  have hc := wilsonLayer_continuous C t (spatial m)
  have hs := slab_symm μW hc (wilsonLayer_symm C t (spatial m)) m
  rw [wilsonPin, pinned_eq μW (w := B) hs] at h
  exact defect_of_capture C t m ht
    ((continuous_slab μW hc m).comp (continuous_const.prodMk continuous_id)) h

end Wilson

open Aperanton.OptimalFourDimSymBoxContraction4D Aperanton.OneColdBoxClusteringRate4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.TraceRung

local notation "G₂" => SU2Group
local notation "R₂" => su2FundRep
local notation "C₂" => su2GaugeCarrier
local notation "a₂" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq

open Aperanton.LayerBlockSplit4D Aperanton.LayerReflectionForm4D

section Boundary

variable (S : Fin 3 → ℕ) [∀ a, NeZero (S a)] (t : ℝ)

local notation "W" => wilsonP su2GaugeCarrier.wilsonPlaq t
local notation "κ" => wilsonLayer C₂ t S
local notation "σ" => sliceHaar3D G₂ S
local notation "η" => siteHaar3D G₂ S

/-- Free temporal boundary. One half of each endpoint's spatial weight
is already in the symmetric layer. -/
def boundary (x : Link3D S → G₂) := Real.sqrt (spatW G₂ W x)

def interfaceCost : ℝ := 4 * t * Fintype.card (Link3D S)

theorem boundary_cont : Continuous (boundary S t) :=
  (continuous_spatW G₂ (Ms := S) (continuous_wilsonP (continuous_charPlaq G₂ R₂) t)).sqrt

theorem boundary_pos (x : Link3D S → G₂) : 0 < boundary S t x :=
  Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

private lemma temporal_ratio (ht : 0 ≤ t) (x y z : Link3D S → G₂) (τ : Site3D S → G₂) :
    tempW G₂ W τ x y ≤ Real.exp (interfaceCost S t) * tempW G₂ W τ z y := by
  have h (p : Plane4) (g h : G₂) : W p g ≤ Real.exp (4 * t) * W p h := by
    have hg := (abs_le.mp (abs_charPlaq_le_dim G₂ R₂ g)).2
    have hh := (abs_le.mp (abs_charPlaq_le_dim G₂ R₂ h)).1
    unfold wilsonP
    rw [← Real.exp_add, Real.exp_le_exp]
    change t * charPlaq G₂ R₂ g ≤ 4 * t + t * charPlaq G₂ R₂ h
    norm_num at hg hh
    linarith only [mul_le_mul_of_nonneg_left hg ht, mul_le_mul_of_nonneg_left hh ht]
  unfold tempW
  rw [interfaceCost, mul_comm (4 * t), Real.exp_nat_mul, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact prod_le_prod_real Finset.univ _ _ (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ ↦ h _ _ _)

theorem layer_ratio (ht : 0 ≤ t) (x z y : Link3D S → G₂) :
    κ x y * boundary S t z ≤ Real.exp (interfaceCost S t) * κ z y * boundary S t x := by
  have hi (u : Link3D S → G₂) : Integrable (fun τ ↦ tempW G₂ W τ u y) η :=
    integrable_of_continuous_compact _ (continuous_tempW_comp G₂
      (continuous_wilsonP (continuous_charPlaq G₂ R₂) t) continuous_id
      continuous_const continuous_const)
  have hh : (∫ τ, tempW G₂ W τ x y ∂η) ≤
      Real.exp (interfaceCost S t) * ∫ τ, tempW G₂ W τ z y ∂η := by
    rw [← integral_const_mul]
    exact integral_mono (hi x) ((hi z).const_mul _) (temporal_ratio S t ht x y z)
  have hn := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (mul_nonneg (boundary_pos S t x).le (boundary_pos S t y).le)
      (boundary_pos S t z).le)
  unfold boundary at hn
  unfold wilsonLayer boundary
  linarith only [hn]

/-- Only the very first temporal sheet is compared. This bound is
independent of the number of steps in the slab. -/
theorem slab_ratio (ht : 0 ≤ t) (m : ℕ) (x z y : Link3D S → G₂) :
    wilsonSlab C₂ t S m x y * boundary S t z ≤
      Real.exp (interfaceCost S t) * wilsonSlab C₂ t S m z y * boundary S t x := by
  cases m with
  | zero => exact layer_ratio S t ht x z y
  | succ m =>
    have hc := wilsonLayer_continuous C₂ t S
    have hd := continuous_slab σ hc m
    have hi (u : Link3D S → G₂) :
        Integrable (fun a ↦ κ u a * slab σ κ m a y) σ :=
      integrable_of_continuous_compact _
        ((hc.comp (continuous_const.prodMk continuous_id)).mul
          (hd.comp (continuous_id.prodMk continuous_const)))
    unfold wilsonSlab
    rw [slab, joinSlabs, joinSlabs, ← integral_mul_const, ← integral_const_mul,
      ← integral_mul_const]
    refine integral_mono ((hi x).mul_const _) (((hi z).const_mul _).mul_const _) fun a ↦ ?_
    dsimp only
    linarith only [mul_le_mul_of_nonneg_right (layer_ratio S t ht x z a)
      (slab_pos σ hc (wilsonLayer_pos C₂ t S) m a y).le]

end Boundary

/-- With free ends, extend the cylinder symmetrically by one slab
at both ends and divide by the periodic partition function. -/
def freeScore (t : ℝ) (m n : ℕ) :=
  let μ := sliceHaar3D G₂ (spatial m)
  let w := wilsonSlab C₂ t (spatial m) m
  capture μ w ((evolve μ w)^[n] (boundary (spatial m) t))

theorem freeScore_mono (t : ℝ) (m : ℕ) : Monotone (freeScore t m) := by
  have hc := wilsonLayer_continuous C₂ t (spatial m)
  let μ := sliceHaar3D G₂ (spatial m)
  exact capture_mono μ (continuous_slab μ hc m)
    (slab_pos μ hc (wilsonLayer_pos C₂ t (spatial m)) m)
    (slab_symm μ hc (wilsonLayer_symm C₂ t (spatial m)) m)
    (boundary_cont (spatial m) t) (boundary_pos (spatial m) t)

theorem pin_to_free {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (y : WilsonSlice G₂ m) {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : 2 * interfaceCost (spatial m) t ≤ n * δ) :
    wilsonPin C₂ t m y ≤ Real.exp δ * freeScore t m n := by
  let μ := sliceHaar3D G₂ (spatial m)
  let w := wilsonSlab C₂ t (spatial m) m
  have hc := wilsonLayer_continuous C₂ t (spatial m)
  have hw : Continuous (Function.uncurry w) := continuous_slab μ hc m
  have hp : ∀ x z, 0 < w x z := slab_pos μ hc (wilsonLayer_pos C₂ t (spatial m)) m
  have hs : ∀ x z, w x z = w z x := slab_symm μ hc (wilsonLayer_symm C₂ t (spatial m)) m
  change pinned μ w y ≤ _
  rw [pinned_eq μ hs]
  refine capture_comparison μ hw hp hs (f := w y) (g := boundary (spatial m) t)
    (hw.comp (continuous_const.prodMk continuous_id)) (hp y)
    (boundary_cont _ _) (boundary_pos _ _) (K := Real.exp (interfaceCost (spatial m) t))
    (fun x z ↦ ?_) hn (Real.exp_pos δ).le ?_
  · rw [hs y x, hs y z]
    exact slab_ratio (spatial m) t ht m x z y
  · rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← two_mul]
    exact Real.exp_le_exp.mpr hδ

theorem free_bounds {t : ℝ} (ht : 0 ≤ t) (m : ℕ) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 2 * interfaceCost (spatial m) t ≤ n * δ) :
    Real.exp (-(a₂ t (2 * (m + 1)) + δ)) ≤ freeScore t m n ∧
      freeScore t m n ^ 2 ≤ Real.exp (-a₂ t (2 * (m + 1))) := by
  obtain ⟨y, hy⟩ := wilson_pin_exists C₂ t m ht
  have h := hy.trans (pin_to_free ht m y hn hδ)
  constructor
  · apply le_of_mul_le_mul_left _ (Real.exp_pos δ)
    rw [← Real.exp_add, show δ + -(a₂ t (2 * (m + 1)) + δ) = -a₂ t (2 * (m + 1)) by ring]
    exact h
  · let μ := sliceHaar3D G₂ (spatial m)
    have hc := wilsonLayer_continuous C₂ t (spatial m)
    exact wilson_capture C₂ t m ht (orbit_pos μ (continuous_slab μ hc m)
      (slab_pos μ hc (wilsonLayer_pos C₂ t (spatial m)) m)
      (boundary_cont _ _) (boundary_pos _ _) n).1

def freeDepth (j m : ℕ) := 1200 * j * Fintype.card (Link3D (spatial m)) + 1

theorem fixed_depth_bounds {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (m : ℕ) :
    Real.exp (-(a₂ t (2 * (m + 1)) + 1 / 1000)) ≤ freeScore t m (freeDepth j m) ∧
      freeScore t m (freeDepth j m) ^ 2 ≤ Real.exp (-a₂ t (2 * (m + 1))) := by
  obtain ⟨hp, he⟩ := band_bound hj ht
  apply free_bounds hp.le m (Nat.succ_pos _)
  unfold interfaceCost
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Link3D (spatial m))))]

theorem wilson_pin_pos (t : ℝ) (m : ℕ) (y : WilsonSlice G₂ m) :
    0 < wilsonPin C₂ t m y := by
  let μ := sliceHaar3D G₂ (spatial m)
  let w := wilsonSlab C₂ t (spatial m) m
  have hc := wilsonLayer_continuous C₂ t (spatial m)
  have hw := continuous_slab μ hc m
  have hp := slab_pos μ hc (wilsonLayer_pos C₂ t (spatial m)) m
  have hj : ∀ z, 0 < joinSlabs μ w w y z := by
    unfold w wilsonSlab
    rw [join_slab μ hc]
    exact slab_pos μ hc (wilsonLayer_pos C₂ t (spatial m)) _ _
  exact div_pos (energy_pos μ ((join_cont μ hw).comp (continuous_const.prodMk continuous_id)) hj)
    (mul_pos (mass_pos μ hw hp)
      (energy_pos μ (hw.comp (continuous_const.prodMk continuous_id)) (hp y)))

/-- Positivity alone can coexist with failure at every pin. This holds
on the actual continuous SU(2) measure for every fixed half-period. -/
theorem fixed_side (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, 1 / 45 < a₂ t (2 * (m + 1)) ∧
      ∀ y, 0 < wilsonPin C₂ t m y ∧ wilsonPin C₂ t m y < 94 / 95 := by
  let L := 2 * (m + 1)
  obtain ⟨u, hu⟩ :=
    Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D.hot_beyond_of_bounded_sides
      G₂ su2IsCompactConnectedSimpleLieGroup (16 * L)
  filter_upwards [eventually_gt_atTop u, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  have ha : 1 / 45 < a₂ t L := by
    by_contra! hh
    exact (hu t ht (16 * L) (by unfold L; positivity) le_rfl).not_ge
      (swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G₂ R₂ t L hh)
  refine ⟨ha, fun y ↦ ⟨wilson_pin_pos t m y, ?_⟩⟩
  by_contra! he
  exact ha.not_ge ((defect_of_pin C₂ t m ht₀ he).trans (by norm_num))

private theorem two_moments {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ x)
    (hq : y - 1 ≤ (x - 1) ^ 2)
    (hp : (95 / 96 : ℝ) ^ 2 * (1 - 1 / 10000) ≤ y / x ^ 2) :
    x ≤ 1 + 1 / 94 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [le_div_iff₀ (sq_pos_of_pos hx₀)] at hp
  have hm : x ≤ 2 := by
    by_contra! hn
    linarith only [hp, hy, mul_pos (sub_pos.mpr hn) hx₀, hx₀]
  by_contra! hn
  have hc : 0 ≤ (94 * x - 95) * (190 - 2 * x) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [hc, hp, hq, sq_pos_of_pos hx₀]

/-- A margin at the pin pays for the entire Taylor approximation. The
trace is bounded on precisely the original side, with no enlargement. -/
theorem low_of_purity (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    {t : ℝ} (ht : t ∈ band j) (he : matrixError M j ≤ 1 / 10000)
    (hp : (95 / 96 : ℝ) ^ 2 ≤ Real.exp (-a₂ t (2 ^ j * M))) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  let L := 2 ^ j * M
  let S := fun _ : Fin 3 ↦ 2 * L
  let T := normTrace G₂ S R₂ t (4 * j)
  have ht₀ := (band_bound hj ht).1.le
  have he' := (abs_le.mp (wilson_matrix M hj ht)).1
  have hl : 1 - 1 / 10000 ≤ Real.exp (a₂ t L - readout M j t) :=
    le_trans (by unfold L; linarith only [he, he']) (Real.add_one_le_exp _)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := normTrace_facts G₂ R₂ ht₀ S (4 * j) L
  have hT : 0 < T L := by unfold T; linarith only [h₁]
  have hu : 0 < T (2 * L) := by unfold T; linarith only [h₂]
  have hh : Real.exp (-a₂ t L) * Real.exp (a₂ t L - readout M j t) =
      T (2 * L) / T L ^ 2 := by
    rw [← Real.exp_add, show -a₂ t L + (a₂ t L - readout M j t) = -readout M j t by ring]
    have hr : readout M j t = 2 * Real.log (T L) - Real.log (T (2 * L)) :=
      polyAxis0Defect_eq_normTrace G₂ R₂ ht₀ L (NeZero.pos L) S
    rw [hr, neg_sub, Real.exp_sub, two_mul (Real.log _), Real.exp_add, Real.exp_log hT,
      Real.exp_log hu, sq]
  have ht' : T L ≤ 1 + 1 / 94 := by
    refine two_moments (sub_nonneg.mp h₁) (by unfold T; linarith only [h₃]) h₄ ?_
    exact (mul_le_mul hp hl (by norm_num) (Real.exp_pos _).le).trans_eq hh
  refine le_trans ?_ ht'
  unfold T
  rw [normTrace_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ ?_)
  exact pow_nonneg (div_nonneg (gramEig_nonneg G₂ S R₂ t _ i)
    (gramTopEig_pos G₂ R₂ ht₀ S _).le) _

theorem low_of_pin (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    {t : ℝ} (ht : t ∈ band j) (he : matrixError M j ≤ 1 / 10000)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) {y : WilsonSlice G₂ m}
    (hp : 95 / 96 ≤ wilsonPin C₂ t m y) : lowTrace M j t ≤ 1 + 1 / 94 := by
  apply low_of_purity M hj ht he
  rw [← hm]
  exact (pow_le_pow_left₀ (by norm_num) hp 2).trans
    (wilson_pin_square C₂ t m (band_bound hj ht).1.le y)

/-- No shift of the time index, coupling, or base multiplier is needed. -/
theorem eventual_low_of_pins (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * M ∧
      ∃ y, 95 / 96 ≤ wilsonPin C₂ t m y) :
    ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [h, eventually_ge_atTop 120,
    (matrixError_summable M).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with j hj hj₀ he
  obtain ⟨t, ht, m, hm, y, hp⟩ := hj
  exact ⟨t, ht, low_of_pin M hj₀ ht he.le hm hp⟩

theorem fixed_of_pins (M : ℕ) (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
    2 * (m + 1) ≤ 2 ^ j * M ∧ ∃ y, 94 / 95 ≤ wilsonPin C₂ t m y) :
    fixedBoxes := by
  refine ⟨M, ?_⟩
  filter_upwards [h, eventually_ge_atTop 120] with j hj hj₀
  obtain ⟨t, ht, m, hm, y, hp⟩ := hj
  exact ⟨2 * (m + 1), by omega, hm, t, ht,
    (defect_of_pin C₂ t m (band_bound hj₀ ht).1.le hp).trans (by norm_num)⟩

theorem amplified_interval (h : fixedBoxes) :
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
      2 * (m + 1) = 2 ^ j * M ∧ a₂ t (2 * (m + 1)) ≤ 1 / 640 := by
  obtain ⟨D, hd⟩ := h
  let M := 2048 * (D + 1)
  have hM : NeZero M := ⟨by unfold M; positivity⟩
  refine ⟨M, hM, ?_⟩
  filter_upwards [hd] with j hj
  obtain ⟨L, hL, hs, t, ht, ha⟩ := hj
  have h₁ : a₂ t (16 * L) ≤ 1 / 80 :=
    swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G₂ R₂ t L ha
  have hn : 32 * (2 ^ 2 * (16 * L)) ≤ 2 ^ j * M := by
    unfold M
    nlinarith only [hs, Nat.zero_le (2 ^ j)]
  have hd' := forty_mul_swapDefect4D_le_of_far C₂ t (by omega) h₁ 2 hn
  let m := 2 ^ j * (1024 * (D + 1)) - 1
  have hm : 2 * (m + 1) = 2 ^ j * M := by
    unfold m M
    rw [Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  refine ⟨t, ht, m, hm, ?_⟩
  rw [hm]
  linarith only [hd']

/-- In the reverse direction amplify at one fixed multiple of the base.
The field is then obtained by averaging over *one* slice. -/
theorem low_iff_pins :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
      ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) ↔
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
      2 * (m + 1) = 2 ^ j * M ∧ ∃ y, 95 / 96 ≤ wilsonPin C₂ t m y := by
  constructor
  · intro h
    obtain ⟨M, hM, hh⟩ := amplified_interval (fixedBoxes_iff_low.mpr h)
    refine ⟨M, hM, ?_⟩
    filter_upwards [hh, eventually_ge_atTop 120] with j hj hj₀
    obtain ⟨t, ht, m, hm, ha⟩ := hj
    obtain ⟨y, hy⟩ := wilson_pin_exists C₂ t m (band_bound hj₀ ht).1.le
    refine ⟨t, ht, m, hm, y, le_trans ?_ hy⟩
    exact le_trans (by linarith only [ha]) (Real.add_one_le_exp _)
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, eventual_low_of_pins M h⟩

theorem wall1_of_pins (M : ℕ) (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
    2 * (m + 1) ≤ 2 ^ j * M ∧ ∃ y, 94 / 95 ≤ wilsonPin C₂ t m y) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G₂ su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  obtain ⟨_, hd⟩ := fixed_of_pins M h
  exact wall1_of_eventual_interval_tests hd

/-- One predetermined free-boundary evolution for each scale. -/
theorem low_iff_free :
    (∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop,
      ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) ↔
    ∃ M : ℕ, ∃ _hM : NeZero M, ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
      2 * (m + 1) = 2 ^ j * M ∧ 95 / 96 ≤ freeScore t m (freeDepth j m) := by
  constructor
  · intro h
    obtain ⟨M, hM, hh⟩ := amplified_interval (fixedBoxes_iff_low.mpr h)
    refine ⟨M, hM, ?_⟩
    filter_upwards [hh, eventually_ge_atTop 120] with j hj hj₀
    obtain ⟨t, ht, m, hm, ha⟩ := hj
    refine ⟨t, ht, m, hm, le_trans ?_ (fixed_depth_bounds hj₀ ht m).1⟩
    exact le_trans (by linarith only [ha]) (Real.add_one_le_exp _)
  · rintro ⟨M, hM, h⟩
    refine ⟨M, hM, ?_⟩
    filter_upwards [h, eventually_ge_atTop 120,
      (matrixError_summable M).tendsto_atTop_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with j hj hj₀ he
    obtain ⟨t, ht, m, hm, hp⟩ := hj
    refine ⟨t, ht, low_of_purity M hj₀ ht he.le ?_⟩
    rw [← hm]
    exact (pow_le_pow_left₀ (by norm_num) hp 2).trans (fixed_depth_bounds hj₀ ht m).2

theorem wall1_of_free (M : ℕ) [NeZero M] (h : ∀ᶠ j in atTop, ∃ t ∈ band j, ∃ m : ℕ,
    2 * (m + 1) = 2 ^ j * M ∧ 95 / 96 ≤ freeScore t m (freeDepth j m)) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G₂ su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  obtain ⟨D, _, hd⟩ := low_iff_free.mpr ⟨M, inferInstance, h⟩
  exact wall1_of_low D hd

end Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
