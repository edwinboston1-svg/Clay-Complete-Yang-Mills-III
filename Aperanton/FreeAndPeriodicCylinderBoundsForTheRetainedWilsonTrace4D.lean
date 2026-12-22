import Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
import Aperanton.SU2HotWitness

/-!
# Logarithmic comparison of a Wilson cylinder with the retained trace

Cut a long periodic cylinder at one spatial slice. Replacing the
periodic identification by two free ends costs at most the first sheet
of temporal plaquettes, independently of the length of the cylinder.
For a cylinder made of n periods, the two Taylor errors in the pressure
difference also have a single extensive bound. The vacuum contribution
is then isolated by taking arbitrarily many periods.
-/

noncomputable section

open MeasureTheory Filter Topology Finset
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.ClayYangMillsDefs Aperanton.TraceRung
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

namespace Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w k : X → X → ℝ}

private lemma compose (hw : Continuous (Function.uncurry w)) (hk : Continuous (Function.uncurry k))
    {f : X → ℝ} (hf : Continuous f) (x : X) :
    evolve μ w (evolve μ k f) x = evolve μ (joinSlabs μ w k) f x := by
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (Function.uncurry fun y z ↦ w x y * (k y z * f z)) (μ.prod μ) :=
    integrable_of_continuous_compact _ ((hx.comp continuous_fst).mul
      (hk.mul (hf.comp continuous_snd)))
  simp only [evolve, joinSlabs, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap hi]
  simp_rw [mul_assoc]

theorem evolve_iterate (hw : Continuous (Function.uncurry w))
    {f : X → ℝ} (hf : Continuous f) (n : ℕ) :
    (evolve μ w)^[n + 1] f = evolve μ (slab μ w n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, slab]
    exact funext (compose μ hw (continuous_slab μ hw n) hf)

theorem slab_length (hw : Continuous (Function.uncurry w)) (m n : ℕ) :
    slab μ (slab μ w m) n = slab μ w ((n + 1) * (m + 1) - 1) := by
  induction n with
  | zero => simp [slab]
  | succ n ih =>
    rw [slab, ih, join_slab μ hw]
    congr 1
    rw [Nat.succ_mul (n + 1)]
    have h : 0 < (n + 1) * (m + 1) := by positivity
    omega

theorem energy_upper (hw : Continuous (Function.uncurry w)) {f : X → ℝ} (hf : Continuous f) :
    energy μ (evolve μ w f) ≤ mass μ w * energy μ f := by
  rw [← rows_total μ hw, ← integral_mul_const]
  refine integral_mono (integrable_of_continuous_compact μ ((evolve_cont μ hw hf).pow 2))
    (integrable_of_continuous_compact μ ((rows_cont μ hw).mul continuous_const)) fun x ↦ ?_
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  simpa only [energy, evolve, sq] using integral_mul_sq_le μ hx hf

omit [SecondCountableTopology X] in
theorem row_lower {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ a, 0 ≤ f a) (hg₀ : ∀ a, 0 ≤ g a) {K : ℝ}
    (h : ∀ x z, f x * g z ≤ K * f z * g x) :
    energy μ f * energy μ g ≤ K * (∫ a, f a * g a ∂μ) ^ 2 := by
  let b := ∫ a, f a * g a ∂μ
  have hh (x) : f x ^ 2 * energy μ g ≤ K * b * (f x * g x) := by
    unfold b energy
    rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
    have hi : Integrable (fun z ↦ K * (f z * g z) * (f x * g x)) μ :=
      ((integrable_of_continuous_compact μ (hf.mul hg)).const_mul _).mul_const _
    refine integral_mono (integrable_of_continuous_compact μ
      (continuous_const.mul (hg.pow 2))) hi fun z ↦ ?_
    dsimp only
    linarith only [mul_le_mul_of_nonneg_right (h x z) (mul_nonneg (hf₀ x) (hg₀ z))]
  have ha : Integrable (fun x ↦ f x ^ 2 * energy μ g) μ :=
    (integrable_of_continuous_compact μ (hf.pow 2)).mul_const _
  have hb : Integrable (fun x ↦ K * b * (f x * g x)) μ :=
    (integrable_of_continuous_compact μ (hf.mul hg)).const_mul _
  have he := integral_mono ha hb hh
  rw [integral_mul_const, integral_const_mul] at he
  change energy μ f * energy μ g ≤ K * b ^ 2
  rw [sq, ← mul_assoc]
  exact he

theorem energy_lower (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 ≤ w x y)
    {g : X → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) {K : ℝ}
    (h : ∀ y x z, w y x * g z ≤ K * w y z * g x) :
    mass μ w * energy μ g ≤ K * energy μ (evolve μ w g) := by
  rw [← rows_total μ hw, ← integral_mul_const]
  change _ ≤ K * (∫ x, evolve μ w g x ^ 2 ∂μ)
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous_compact μ ((rows_cont μ hw).mul continuous_const))
    (integrable_of_continuous_compact μ
      (continuous_const.mul ((evolve_cont μ hw hg).pow 2))) fun x ↦ ?_
  exact row_lower μ (f := w x) (hw.comp (continuous_const.prodMk continuous_id)) hg
    (hp x) hg₀ (h x)

end Kernel

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "C" => su2GaugeCarrier

def circle (t : ℝ) (S : Fin 3 → ℕ) [∀ a, NeZero (S a)] (L : ℕ) [NeZero L] :=
  wilsonPartition4D G su2GaugeCarrier.wilsonPlaq t (cons4 L S)

theorem circle_pos (t : ℝ) (S : Fin 3 → ℕ) [∀ a, NeZero (S a)] (L : ℕ) [NeZero L] :
    0 < circle t S L :=
  wilsonPartition4D_pos G (continuous_charPlaq G R) t _

section Ends

variable (t : ℝ) (m : ℕ)

local notation "S" => spatial m
local notation "μW" => sliceHaar3D G (spatial m)
local notation "B" => wilsonSlab C t (spatial m) m
local notation "H" => boundary (spatial m) t
local notation "L" => (2 * (m + 1))

def openEnergy (n : ℕ) := energy μW ((evolve μW B)^[n] H)

theorem openEnergy_pos (n : ℕ) : 0 < openEnergy t m n := by
  have hc := wilsonLayer_continuous C t S
  obtain ⟨ha, hb⟩ := orbit_pos μW (continuous_slab μW hc m)
    (slab_pos μW hc (wilsonLayer_pos C t S) m) (boundary_cont S t) (boundary_pos S t) n
  exact energy_pos μW ha hb

theorem freeScore_pos (n : ℕ) : 0 < freeScore t m n := by
  have hc := wilsonLayer_continuous C t S
  have hm := mass_pos μW (continuous_slab μW hc m) (slab_pos μW hc (wilsonLayer_pos C t S) m)
  have hh := openEnergy_pos t m (n + 1)
  rw [openEnergy, Function.iterate_succ_apply'] at hh
  exact div_pos hh (mul_pos hm (openEnergy_pos t m n))

theorem freeScore_ratio (n : ℕ) :
    freeScore t m n = openEnergy t m (n+1) / (circle t S L * openEnergy t m n) := by
  unfold circle openEnergy
  rw [wilson_partition_eq_mass, Function.iterate_succ_apply']
  rfl

private theorem circle_long (n : ℕ) [NeZero n] :
    circle t S (n * L) = mass μW (slab μW B (n - 1)) := by
  have hc := wilsonLayer_continuous C t S
  unfold wilsonSlab
  rw [slab_length μW hc, Nat.sub_add_cancel (NeZero.pos n)]
  have hn : 0 < n * (m + 1) := Nat.mul_pos (NeZero.pos n) (Nat.succ_pos _)
  have hl : n * L = 2 * (n * (m + 1) - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]
    ring
  exact (wilsonPartition4D_congr_sides G (congrArg (fun l ↦ cons4 l S) hl)).trans
    (wilson_partition_eq_mass C t S _)

theorem cylinder_upper (n : ℕ) [NeZero n] {f : WilsonSlice G m → ℝ} (hf : Continuous f) :
    energy μW ((evolve μW B)^[n] f) ≤ circle t S (n * L) * energy μW f := by
  have hw : Continuous (Function.uncurry B) :=
    continuous_slab μW (wilsonLayer_continuous C t S) m
  have he := evolve_iterate μW hw hf (n - 1)
  rw [Nat.sub_add_cancel (NeZero.pos n)] at he
  rw [circle_long t m n, he]
  exact energy_upper μW (continuous_slab μW hw _) hf

/-- The cost of opening any number of periods is at most one sheet. -/
theorem cylinder_lower (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    circle t S (n * L) * energy μW H ≤
      Real.exp (interfaceCost S t) * openEnergy t m n := by
  have hc := wilsonLayer_continuous C t S
  have hw : Continuous (Function.uncurry B) := continuous_slab μW hc m
  have he := evolve_iterate μW hw (boundary_cont S t) (n - 1)
  rw [Nat.sub_add_cancel (NeZero.pos n)] at he
  rw [circle_long t m n, openEnergy, he]
  unfold wilsonSlab
  rw [slab_length μW hc]
  refine energy_lower μW (continuous_slab μW hc _)
    (fun x y ↦ (slab_pos μW hc (wilsonLayer_pos C t S) _ x y).le)
    (boundary_cont S t) (fun x ↦ (boundary_pos S t x).le) (fun y x z ↦ ?_)
  rw [slab_symm μW hc (wilsonLayer_symm C t S) _ y x,
    slab_symm μW hc (wilsonLayer_symm C t S) _ y z]
  exact slab_ratio S t ht _ x z y

theorem closed_power (q : ℕ) [NeZero q] (n : ℕ) :
    (circle t S L * freeScore t m n) ^ q ≤ circle t S (q * L) := by
  have hc := wilsonLayer_continuous C t S
  have hw : Continuous (Function.uncurry B) := continuous_slab μW hc m
  have hp : ∀ x y, 0 < B x y := slab_pos μW hc (wilsonLayer_pos C t S) m
  have hs : ∀ x y, B x y = B y x := slab_symm μW hc (wilsonLayer_symm C t S) m
  obtain ⟨ha, hb⟩ := orbit_pos μW hw hp (boundary_cont S t) (boundary_pos S t) n
  have he := (power_bounds μW hw hp hs ha hb q).1.trans (cylinder_upper t m q ha)
  have hZ : circle t S L = mass μW B := wilson_partition_eq_mass C t S m
  rw [hZ]
  exact le_of_mul_le_mul_right he (energy_pos μW ha hb)

theorem open_power (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    circle t S (n * L) ≤
      Real.exp (interfaceCost S t) * (circle t S L * freeScore t m n) ^ n := by
  have hc := wilsonLayer_continuous C t S
  have hw : Continuous (Function.uncurry B) := continuous_slab μW hc m
  have hp : ∀ x y, 0 < B x y := slab_pos μW hc (wilsonLayer_pos C t S) m
  have hs : ∀ x y, B x y = B y x := slab_symm μW hc (wilsonLayer_symm C t S) m
  have he := (power_bounds μW hw hp hs (boundary_cont S t) (boundary_pos S t) n).2
  have hZ : circle t S L = mass μW B := wilson_partition_eq_mass C t S m
  apply le_of_mul_le_mul_right _ (energy_pos μW (boundary_cont S t) (boundary_pos S t))
  rw [hZ, mul_assoc (Real.exp _)]
  exact (cylinder_lower t m ht n).trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)

end Ends

section Pressure

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ)

local notation "T" => normTrace G S R t k
local notation "Λ" => gramTopEig G S R t k

theorem trace_antitone (ht : 0 ≤ t) : Antitone T := by
  intro a b hab
  rw [normTrace_eq_sum, normTrace_eq_sum]
  refine sum_le_sum fun i _ ↦ pow_le_pow_of_le_one ?_ ?_ hab
  · exact div_nonneg (gramEig_nonneg G S R t k i) (gramTopEig_pos G R ht S k).le
  · exact (div_le_one (gramTopEig_pos G R ht S k)).mpr (gramEig_le_top G S R t k i)

theorem log_trace_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ Real.log (T n) :=
  Real.log_nonneg (sub_nonneg.mp (normTrace_facts G R ht S k n).1)

theorem trace_pos (ht : 0 ≤ t) (n : ℕ) : 0 < T n :=
  zero_lt_one.trans_le (sub_nonneg.mp (normTrace_facts G R ht S k n).1)

theorem log_factor (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    Real.log (polyPartition4D G R t k (cons4 n S)) =
      n * Real.log Λ + Real.log (T n) := by
  rw [polyPartition4D_eq_pow_mul_normTrace G R ht S n (NeZero.pos n),
    Real.log_mul (pow_pos (gramTopEig_pos G R ht S k) n).ne' (trace_pos S t k ht n).ne',
    Real.log_pow]

/-- Exact per-period shift and cutoff cost for every time extent. -/
theorem cylinder_taylor {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (n : ℕ) [NeZero n] :
    let V := (6 : ℝ) * ∏ d, (S d : ℝ)
    let u := n * V * (t * 3) + Real.log (circle t S n) -
      Real.log (polyPartition4D G R t (4 * j) (cons4 n S))
    0 ≤ u ∧ u ≤ n * V * localError j := by
  intro V u
  let N := cons4 n S
  have hh : (Fintype.card (Plaquette4D N) : ℝ) = (n : ℝ) * V := by
    unfold V N
    rw [card_plaquette4D, Fin.prod_univ_succ]
    simp only [cons4_zero, cons4_succ]
    push_cast
    ring
  let d := (Fintype.card (Plaquette4D N) : ℝ) * (t * ((2 : ℕ) + 1 : ℝ))
  have hd : d = n * V * (t * 3) := by unfold d; rw [hh]; norm_num
  have hz := circle_pos t S n
  have hw : Tendsto (fun l ↦ Real.log (polyPartition4D G R t l N)) atTop
      (𝓝 (Real.log (Real.exp d * circle t S n))) :=
    (Real.continuousAt_log (mul_pos (Real.exp_pos d) hz).ne').tendsto.comp
      (tendsto_polyPartition4D G R (band_bound hj ht).1.le N)
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp, hd] at hw
  have hu := hw.sub_const (Real.log (polyPartition4D G R t (4 * j) N))
  exact ⟨ge_of_tendsto hu (by
      filter_upwards [eventually_ge_atTop (4 * j)] with l hl
      exact (log_bounds hj ht hl N).1),
    le_of_tendsto hu (by
      filter_upwards [eventually_ge_atTop (4 * j)] with l hl
      have h := (log_bounds hj ht hl N).2
      rw [hh] at h
      exact h)⟩

def periodCost (j L : ℕ) := L * ((6 : ℝ) * ∏ d, (S d : ℝ)) * localError j

theorem pressure_bounds {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j) (L q : ℕ)
    [NeZero L] [NeZero q] :
    let F := Real.log (normTrace G S R t (4 * j) L)
    let d := q * Real.log (circle t S L) - Real.log (circle t S (q * L))
    q * (F - periodCost S j L) - F ≤ d ∧ d ≤ q * (F + periodCost S j L) := by
  intro F d
  have ht₀ := (band_bound hj ht).1.le
  have hL := cylinder_taylor S t hj ht L
  have hq := cylinder_taylor S t hj ht (q * L)
  have hlog : Real.log (normTrace G S R t (4 * j) (q * L)) ≤ F :=
    Real.log_le_log (trace_pos S t _ ht₀ _)
      (trace_antitone S t _ ht₀ (Nat.le_mul_of_pos_left L (NeZero.pos q)))
  dsimp only at hL hq
  rw [log_factor S t _ ht₀] at hL hq
  push_cast at hq
  have h₁ := mul_le_mul_of_nonneg_left hL.1 (Nat.cast_nonneg (α := ℝ) q)
  have h₂ := mul_le_mul_of_nonneg_left hL.2 (Nat.cast_nonneg (α := ℝ) q)
  unfold d F periodCost
  constructor
  · unfold F at hlog
    linarith only [h₁, hq.2, hlog]
  · linarith only [h₂, hq.1, log_trace_nonneg S t (4 * j) ht₀ (q * L)]

end Pressure

/-- Between these two bounds the only error which depends on the
evolution time is the cost of one temporal sheet divided by that time. -/
theorem log_score_bounds {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (m n : ℕ) [NeZero n] :
    let S := spatial m
    let L := 2 * (m + 1)
    let F := Real.log (normTrace G S R t (4 * j) L)
    let e := periodCost S j L
    (-(e + interfaceCost S t / n) ≤ Real.log (freeScore t m n) + F) ∧
      Real.log (freeScore t m n) + F ≤ e := by
  intro S L F e
  have hp := circle_pos t S L
  have hc := freeScore_pos t m n
  constructor
  · have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    have h := Real.log_le_log (circle_pos t S (n * L))
      (open_power t m (band_bound hj ht).1.le n)
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (mul_pos hp hc) _).ne', Real.log_exp,
      Real.log_pow, Real.log_mul hp.ne' hc.ne'] at h
    have he : n * Real.log (circle t S L) - Real.log (circle t S (n * L)) ≤ n * (F + e) :=
      (pressure_bounds S t hj ht L n).2
    apply le_of_mul_le_mul_left _ hn
    rw [mul_neg, mul_add, mul_div_cancel₀ _ hn.ne']
    linarith only [h, he]
  · by_contra! hx
    have hd : 0 < Real.log (freeScore t m n) + F - e := sub_pos.mpr hx
    obtain ⟨q, hq⟩ := exists_nat_gt (F / (Real.log (freeScore t m n) + F - e))
    have hq₀ : NeZero q := by
      have hf : 0 ≤ F := log_trace_nonneg S t _ (band_bound hj ht).1.le _
      exact ⟨by exact_mod_cast ((div_nonneg hf hd.le).trans_lt hq).ne'⟩
    have h := Real.log_le_log (pow_pos (mul_pos hp hc) q) (closed_power t m q n)
    rw [Real.log_pow, Real.log_mul hp.ne' hc.ne'] at h
    have he : q * (F - e) - F ≤
        q * Real.log (circle t S L) - Real.log (circle t S (q * L)) :=
      (pressure_bounds S t hj ht L q).1
    linarith only [h, he, (div_lt_iff₀ hd).mp hq]

variable (M : ℕ) [NeZero M]

def total (j : ℕ) (t : ℝ) :=
  normTrace G (fun _ ↦ 2 * (2 ^ j * M)) R t (4 * j) (2 ^ j * M)

theorem retained_log {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    1 ≤ lowTrace M j t ∧ 0 ≤ Real.log (total M j t) - Real.log (lowTrace M j t) ∧
      Real.log (total M j t) - Real.log (lowTrace M j t) ≤ Real.exp (j * (-1 : ℝ)) := by
  classical
  let L := 2 ^ j * M
  let S := fun _ : Fin 3 ↦ 2 * L
  let r := fun i ↦ gramEig G S R t (4 * j) i / gramTopEig G S R t (4 * j)
  let P := fun i ↦ r i ≤ Real.exp (-512 * (L : ℝ) ^ 2)
  have hp := (band_bound hj ht).1.le
  have hn (i) : 0 ≤ r i ^ L := pow_nonneg (div_nonneg
    (gramEig_nonneg G S R t _ i) (gramTopEig_pos G R hp S _).le) _
  have hL : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  obtain ⟨b, hb⟩ := exists_gramEig_eq_top G S R t (4 * j)
  have hr : r b = 1 := by
    unfold r
    rw [hb, div_self (gramTopEig_pos G R hp S _).ne']
  have h₀ : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hm : b ∈ univ.filter (fun i ↦ ¬ P i) := by
    rw [mem_filter]
    refine ⟨mem_univ _, not_le.mpr ?_⟩
    rw [hr, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (pow_pos h₀ _)
  have hu : 1 ≤ lowTrace M j t := by
    have h := single_le_sum (f := fun i ↦ r i ^ L) (fun i _ ↦ hn i) hm
    rw [hr, one_pow] at h
    exact h
  have hs : total M j t = (∑ i ∈ univ.filter P, r i ^ L) + lowTrace M j t := by
    rw [total, normTrace_eq_sum]
    exact (sum_filter_add_sum_filter_not univ P (fun i ↦ r i ^ L)).symm
  have hth : (∑ i ∈ univ.filter P, r i ^ L) ≤ Real.exp (j * (-1 : ℝ)) := by
    refine (trace_tail hj hL ht).trans (Real.exp_le_exp.mpr ?_)
    have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have h₂ : (j : ℝ) ≤ L := by exact_mod_cast hL
    have h₃ : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ h₁ (by decide)
    linarith only [h₁, h₂, h₃]
  have hl : lowTrace M j t ≤ total M j t := by
    rw [hs]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ ↦ hn i)
  have hpos := zero_lt_one.trans_le hu
  refine ⟨hu, sub_nonneg.mpr (Real.log_le_log hpos hl), ?_⟩
  rw [← Real.log_div (hpos.trans_le hl).ne' hpos.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hpos.trans_le hl) hpos)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hpos]
  linarith only [hth, hs, mul_le_mul_of_nonneg_left hu (Real.exp_pos (j * (-1 : ℝ))).le]

omit [NeZero M] in
theorem periodCost_box (j : ℕ) :
    2 * periodCost (fun _ ↦ 2 * (2 ^ j * M)) j (2 ^ j * M) = matrixError M j := by
  unfold periodCost matrixError localError
  simp only [prod_const, card_univ, Fintype.card_fin]
  push_cast
  have he : Real.exp (j * (4 * Real.log 2)) = ((2 : ℝ) ^ j) ^ 4 := by
    rw [show (j : ℝ) * (4 * Real.log 2) = 4 * (j * Real.log 2) by ring,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_sub, he]
  field_simp
  ring

def depth (j m : ℕ) := j ^ 3 * Fintype.card (Link3D (spatial m)) + 1

theorem depth_ne_zero (j m : ℕ) : NeZero (depth j m) := ⟨Nat.succ_ne_zero _⟩

theorem sheet_error {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (m : ℕ) :
    interfaceCost (spatial m) t / depth j m ≤ 1 / (j : ℝ) ^ 2 := by
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have : NeZero (depth j m) := depth_ne_zero j m
  have hn : 0 < (depth j m : ℝ) := by exact_mod_cast NeZero.pos (depth j m)
  rw [div_le_div_iff₀ hn (sq_pos_of_pos hj₀)]
  have hb : 4 * t ≤ j := by linarith only [hj₀, (band_bound hj ht).2]
  unfold interfaceCost depth
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤
    (Fintype.card (Link3D (spatial m)) : ℝ) * (j : ℝ) ^ 2 by positivity)]

def tolerance (j : ℕ) := matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) + 1 / (j : ℝ) ^ 2

omit [NeZero M] in
theorem tolerance_summable : Summable (tolerance M) :=
  (((matrixError_summable M).div_const 2).add
    (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0))).add
      (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma side_congr (f : ∀ n : ℕ, [NeZero n] → ℝ) {x y : ℕ}
    [NeZero x] [NeZero y] (h : x = y) : f x = f y := by
  subst y
  rfl

theorem compare_retained {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) (n : ℕ) [NeZero n] :
    -(matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) + interfaceCost (spatial m) t / n) ≤
      Real.log (freeScore t m n) + Real.log (lowTrace M j t) ∧
    Real.log (freeScore t m n) + Real.log (lowTrace M j t) ≤ matrixError M j / 2 := by
  obtain ⟨_, hl, hu⟩ := retained_log M hj ht
  have h := log_score_bounds hj ht m n
  dsimp only at h
  have he : Real.log (normTrace G (spatial m) R t (4 * j) (2 * (m + 1))) =
      Real.log (total M j t) :=
    side_congr (fun d _ ↦ Real.log (normTrace G (fun _ ↦ 2 * d) R t (4 * j) d)) hm
  have hc : periodCost (spatial m) j (2 * (m + 1)) = matrixError M j / 2 := by
    have h := side_congr (fun d _ ↦ periodCost (fun _ ↦ 2 * d) j d) hm
    refine h.trans ?_
    linarith only [periodCost_box M j]
  rw [he, hc] at h
  constructor <;> linarith only [hl, hu, h.1, h.2]

/-- A uniform, summable error on the entire coupling interval, on
the original sides. Every eigenvalue in the retained trace is counted. -/
theorem calibrated_free_score {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) :
    |Real.log (freeScore t m (depth j m)) + Real.log (lowTrace M j t)| ≤ tolerance M j := by
  have : NeZero (depth j m) := depth_ne_zero j m
  obtain ⟨hl, hu⟩ := compare_retained M hj ht hm (depth j m)
  unfold tolerance
  exact abs_le.mpr ⟨by linarith only [hl, sheet_error hj ht m],
    by linarith only [hu, Real.exp_pos (j * (-1 : ℝ)), one_div_nonneg.mpr (sq_nonneg (j : ℝ))]⟩

section Vacuum

variable (t : ℝ) (m : ℕ)

local notation "S" => spatial m
local notation "μW" => sliceHaar3D G (spatial m)
local notation "B" => wilsonSlab C t (spatial m) m
local notation "L" => (2 * (m + 1))
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq t L

/-- Supremum of the normalized squared responses starting at free ends.
The variational principle below identifies the supremum over all trial waves. -/
def vacuumShare := ⨆ n, freeScore t m n

theorem trial_power (q : ℕ) [NeZero q] {f : WilsonSlice G m → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) :
    (circle t S L * capture μW B f) ^ q ≤ circle t S (q * L) := by
  have hc := wilsonLayer_continuous C t S
  have hw : Continuous (Function.uncurry B) := continuous_slab μW hc m
  have hp : ∀ x y, 0 < B x y := slab_pos μW hc (wilsonLayer_pos C t S) m
  have hs : ∀ x y, B x y = B y x := slab_symm μW hc (wilsonLayer_symm C t S) m
  have hZ : circle t S L = mass μW B := wilson_partition_eq_mass C t S m
  rw [hZ]
  exact le_of_mul_le_mul_right
    ((power_bounds μW hw hp hs hf hf₀ q).1.trans (cylinder_upper t m q hf)) (energy_pos μW hf hf₀)

theorem trial_le_free (ht : 0 ≤ t) {f : WilsonSlice G m → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) (q : ℕ) [NeZero q] :
    capture μW B f ≤ Real.exp (interfaceCost S t / q) * freeScore t m q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hc := circle_pos t S L
  have hp := freeScore_pos t m q
  have hh := (trial_power t m q hf hf₀).trans (open_power t m ht q)
  apply le_of_mul_le_mul_left _ hc
  apply le_of_pow_le_pow_left₀ (NeZero.ne q) (by positivity)
  rw [mul_left_comm (circle t S L), mul_pow (Real.exp _), ← Real.exp_nat_mul,
    mul_div_cancel₀ _ hq.ne']
  exact hh

theorem free_bounded (ht : 0 ≤ t) : BddAbove (Set.range (freeScore t m)) := by
  refine ⟨Real.exp (-A / 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hc := wilsonLayer_continuous C t S
  have hf := (orbit_pos μW (continuous_slab μW hc m) (slab_pos μW hc
    (wilsonLayer_pos C t S) m) (boundary_cont S t) (boundary_pos S t) n).1
  apply (sq_le_sq₀ (freeScore_pos t m n).le (Real.exp_pos _).le).mp
  rw [sq (Real.exp _), ← Real.exp_add, show -A / 2 + -A / 2 = -A by ring]
  exact wilson_capture C t m ht hf

theorem free_limit (ht : 0 ≤ t) : Tendsto (freeScore t m) atTop (𝓝 (vacuumShare t m)) :=
  tendsto_atTop_ciSup (freeScore_mono t m) (free_bounded t m ht)

theorem free_le_share (ht : 0 ≤ t) (n : ℕ) : freeScore t m n ≤ vacuumShare t m :=
  le_ciSup (free_bounded t m ht) n

theorem share_pos (ht : 0 ≤ t) : 0 < vacuumShare t m :=
  (freeScore_pos t m 0).trans_le (free_le_share t m ht 0)

theorem trial_le_share (ht : 0 ≤ t) {f : WilsonSlice G m → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) : capture μW B f ≤ vacuumShare t m := by
  have he : Tendsto (fun q : ℕ ↦ Real.exp (interfaceCost S t / q)) atTop (𝓝 1) := by
    have h : Tendsto (fun q : ℕ ↦ interfaceCost S t / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h.rexp
  have h := he.mul (free_limit t m ht)
  rw [one_mul] at h
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have : NeZero q := ⟨by omega⟩
  exact trial_le_free t m ht hf hf₀ q

theorem share_le_free (ht : 0 ≤ t) (q : ℕ) [NeZero q] :
    vacuumShare t m ≤ Real.exp (interfaceCost S t / q) * freeScore t m q := by
  have hc := wilsonLayer_continuous C t S
  apply ciSup_le
  intro n
  have hf := orbit_pos μW (continuous_slab μW hc m) (slab_pos μW hc
    (wilsonLayer_pos C t S) m) (boundary_cont S t) (boundary_pos S t) n
  exact trial_le_free t m ht hf.1 hf.2 q

theorem share_defect (ht : 0 ≤ t) :
    Real.exp (-A) ≤ vacuumShare t m ∧ vacuumShare t m ≤ Real.exp (-A / 2) := by
  have hc := wilsonLayer_continuous C t S
  have hw : Continuous (Function.uncurry B) := continuous_slab μW hc m
  have hp : ∀ x y, 0 < B x y := slab_pos μW hc (wilsonLayer_pos C t S) m
  have hs : ∀ x y, B x y = B y x := slab_symm μW hc (wilsonLayer_symm C t S) m
  obtain ⟨y, hy⟩ := wilson_pin_exists C t m ht
  rw [wilsonPin, pinned_eq μW hs] at hy
  refine ⟨hy.trans (trial_le_share t m ht (f := B y)
    (hw.comp (continuous_const.prodMk continuous_id)) (hp y)), ciSup_le fun n ↦ ?_⟩
  have hf := (orbit_pos μW hw hp (boundary_cont S t) (boundary_pos S t) n).1
  apply (sq_le_sq₀ (freeScore_pos t m n).le (Real.exp_pos _).le).mp
  rw [sq (Real.exp _), ← Real.exp_add, show -A / 2 + -A / 2 = -A by ring]
  exact wilson_capture C t m ht hf

theorem circle_power_bounds (ht : 0 ≤ t) (q : ℕ) [NeZero q] :
    let d := q * Real.log (circle t S L) - Real.log (circle t S (q * L))
    (-(q : ℝ) * Real.log (vacuumShare t m) - interfaceCost S t ≤ d) ∧
      d ≤ -(q : ℝ) * Real.log (vacuumShare t m) := by
  intro d
  have hz := circle_pos t S L
  have hp := share_pos t m ht
  have hl : (circle t S L * vacuumShare t m) ^ q ≤ circle t S (q * L) :=
    le_of_tendsto (((free_limit t m ht).const_mul (circle t S L)).pow q)
      (Eventually.of_forall fun n ↦ closed_power t m q n)
  have hu := (open_power t m ht q).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hz (freeScore_pos t m q)).le
      (mul_le_mul_of_nonneg_left (free_le_share t m ht q) hz.le) q) (Real.exp_pos _).le)
  have h₁ := Real.log_le_log (pow_pos (mul_pos hz hp) q) hl
  have h₂ := Real.log_le_log (circle_pos t S (q * L)) hu
  rw [Real.log_pow, Real.log_mul hz.ne' hp.ne'] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (mul_pos hz hp) q).ne',
    Real.log_exp, Real.log_pow, Real.log_mul hz.ne' hp.ne'] at h₂
  unfold d
  constructor <;> linarith only [h₁, h₂]

private lemma normalized_limit (ht : 0 ≤ t) (q : ℕ) [NeZero q] :
    Tendsto (fun k ↦ (q : ℝ) * Real.log (normTrace G S R t k L) -
      Real.log (normTrace G S R t k (q * L))) atTop
      (𝓝 (q * Real.log (circle t S L) - Real.log (circle t S (q * L)))) := by
  let shift (n : ℕ) [NeZero n] :=
    (Fintype.card (Plaquette4D (cons4 n S)) : ℝ) * (t * ((2 : ℕ) + 1 : ℝ))
  have hc : shift (q * L) = q * shift L := by
    unfold shift
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    push_cast
    ring
  have h (n : ℕ) [NeZero n] : Tendsto
      (fun k ↦ Real.log (polyPartition4D G R t k (cons4 n S))) atTop
      (𝓝 (shift n + Real.log (circle t S n))) := by
    have h₀ := circle_pos t S n
    have h₁ := ((Real.continuousAt_log (mul_pos (Real.exp_pos (shift n)) h₀).ne').tendsto.comp
      (tendsto_polyPartition4D G R ht (cons4 n S)))
    rw [Real.log_mul (Real.exp_pos _).ne' h₀.ne', Real.log_exp] at h₁
    exact h₁
  have hd := ((h L).const_mul (q : ℝ)).sub (h (q * L))
  rw [hc, show (q : ℝ) * (shift L + Real.log (circle t S L)) -
      (q * shift L + Real.log (circle t S (q * L))) =
      q * Real.log (circle t S L) - Real.log (circle t S (q * L)) by ring] at hd
  refine hd.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [log_factor S t k ht, log_factor S t k ht]
  push_cast
  ring

/-- The normalized finite Gram spectra converge to the vacuum fraction
of the continuous exponential slab, at each fixed physical box. -/
theorem log_trace_limit (ht : 0 ≤ t) :
    Tendsto (fun k ↦ Real.log (normTrace G S R t k L)) atTop
      (𝓝 (-Real.log (vacuumShare t m))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let D := interfaceCost S t
  let p := Real.log (vacuumShare t m)
  obtain ⟨q, hq⟩ := exists_nat_gt (max ((D + 1) / ε) ((1 - p + ε) / ε))
  have hq₁ := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_left _ _) hq)
  have hq₂ := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hq)
  have hd : 0 ≤ D := by unfold D interfaceCost; positivity
  have hpos : 0 < (q : ℝ) := pos_of_mul_pos_left (by linarith only [hd, hq₁] :
    0 < (q : ℝ) * ε) hε.le
  have : NeZero q := ⟨by exact_mod_cast hpos.ne'⟩
  obtain ⟨h₁, h₂⟩ := circle_power_bounds t m ht q
  filter_upwards [Metric.tendsto_nhds.mp (normalized_limit t m ht q) 1 one_pos]
    with k hk
  rw [Real.dist_eq, abs_lt] at hk ⊢
  have hl := log_trace_nonneg S t k ht (q * L)
  have hu := Real.log_le_log (trace_pos S t k ht _)
    (trace_antitone S t k ht (Nat.le_mul_of_pos_left L (NeZero.pos q)))
  have hp : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  unfold D at hq₁
  unfold p at hq₂
  constructor
  · apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [h₁, hk.1, hq₁, hl]
  · by_contra! he
    linarith only [h₂, hk.2, hq₂,
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp), hu]

theorem share_limit (ht : 0 ≤ t) :
    Tendsto (fun k ↦ 1 / normTrace G S R t k L) atTop (𝓝 (vacuumShare t m)) := by
  have he := (log_trace_limit t m ht).neg.rexp
  rw [neg_neg, Real.exp_log (share_pos t m ht)] at he
  refine he.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Real.exp_neg, Real.exp_log (trace_pos S t k ht L), one_div]

theorem share_is_lub (ht : 0 ≤ t) :
    IsLUB {z : ℝ | ∃ f : WilsonSlice G m → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      z = capture μW B f} (vacuumShare t m) := by
  constructor
  · rintro _ ⟨f, hf, hp, rfl⟩
    exact trial_le_share t m ht hf hp
  · intro u hu
    apply ciSup_le
    intro n
    have hc := wilsonLayer_continuous C t S
    obtain ⟨hf, hp⟩ := orbit_pos μW (continuous_slab μW hc m) (slab_pos μW hc
      (wilsonLayer_pos C t S) m) (boundary_cont S t) (boundary_pos S t) n
    exact hu ⟨_, hf, hp, rfl⟩

/-- The best attainable weight is positive and goes to zero on each
fixed box as the coupling increases. -/
theorem fixed_side_share_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      0 < vacuumShare β m ∧ vacuumShare β m ^ 2 * (c * Real.sqrt β) ≤ 1 := by
  obtain ⟨c, hc, hh⟩ := Aperanton.SU2HotWitness.exp_swapDefect_ge (show 0 < L by omega)
  refine ⟨c, hc, fun β hβ ↦ ?_⟩
  have hp := share_pos β m (zero_le_one.trans hβ)
  have hu := (share_defect β m (zero_le_one.trans hβ)).2
  let a := swapDefect4D G su2GaugeCarrier.wilsonPlaq β L
  refine ⟨hp, (mul_le_mul (pow_le_pow_left₀ hp.le hu 2) (hh β hβ)
    (by positivity) (sq_nonneg _)).trans_eq ?_⟩
  change Real.exp (-a / 2) ^ 2 * Real.exp a = 1
  rw [sq, ← Real.exp_add, ← Real.exp_add, show -a / 2 + -a / 2 + a = 0 by ring, Real.exp_zero]

theorem fixed_side_limit : Tendsto (fun β ↦ vacuumShare β m) atTop (𝓝 0) := by
  obtain ⟨c, hc, hh⟩ := fixed_side_share_bound m
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop ((1 / (ε ^ 2 * c)) ^ 2)]
    with β hβ hεβ
  obtain ⟨hp, hu⟩ := hh β hβ
  rw [Real.dist_eq, sub_zero, abs_of_pos hp]
  have hl : 1 < ε ^ 2 * c * Real.sqrt β := by
    rw [mul_comm, ← div_lt_iff₀ (by positivity : 0 < ε ^ 2 * c)]
    exact Real.lt_sqrt_of_sq_lt hεβ
  by_contra! he
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le he 2)
    (show 0 ≤ c * Real.sqrt β by positivity)
  linarith only [hm, hu, hl]

end Vacuum

/-- Uniform quantitative comparison for the continuous exponential
measure. The finite spectral truncation and the discarded tail are
the only terms on the right hand side. -/
theorem share_retained {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M) :
    |Real.log (vacuumShare t m) + Real.log (lowTrace M j t)| ≤
      matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) := by
  have ht₀ := (band_bound hj ht).1.le
  have h := ((Real.continuousAt_log (share_pos t m ht₀).ne').tendsto.comp
    (free_limit t m ht₀)).add_const (Real.log (lowTrace M j t))
  have h₀ : Tendsto (fun q : ℕ ↦ interfaceCost (spatial m) t / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (h₀.const_add (matrixError M j / 2 + Real.exp (j * (-1 : ℝ)))).neg
  rw [add_zero] at hl
  rw [abs_le]
  constructor
  · refine le_of_tendsto_of_tendsto hl h ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero n := ⟨by omega⟩
    exact (compare_retained M hj ht hm n).1
  · refine le_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero n := ⟨by omega⟩
    exact (compare_retained M hj ht hm n).2.trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem share_threshold {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {m : ℕ} (hm : 2 * (m + 1) = 2 ^ j * M)
    (he : matrixError M j / 2 + Real.exp (j * (-1 : ℝ)) ≤ 1 / 10000)
    (hp : 95 / 96 ≤ vacuumShare t m) : lowTrace M j t ≤ 1 + 1 / 94 := by
  have h := (abs_le.mp (share_retained M hj ht hm)).2.trans he
  have hv := share_pos t m (band_bound hj ht).1.le
  have hw := (retained_log M hj ht).1
  have hu := Real.exp_le_exp.mpr h
  rw [Real.exp_add, Real.exp_log hv, Real.exp_log (zero_lt_one.trans_le hw)] at hu
  have hh := Real.add_one_le_exp (-(1 / 10000 : ℝ))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hu, hh, mul_le_mul_of_nonneg_right hp (zero_le_one.trans hw)]


/-- One fixed base has sufficient vacuum occupation at a coupling
in every late interval precisely when the fixed-box trace test holds.
The reverse direction allows one fixed enlargement of the base. -/
theorem low_iff_share :
    (∃ B : ℕ, ∃ _hB : NeZero B, ∀ᶠ j in atTop,
      ∃ t ∈ band j, lowTrace B j t ≤ 1 + 1 / 94) ↔
    ∃ B : ℕ, ∃ _hB : NeZero B, ∀ᶠ j in atTop,
      ∃ t ∈ band j, ∃ m : ℕ, 2 * (m + 1) = 2 ^ j * B ∧ 95 / 96 ≤ vacuumShare t m := by
  constructor
  · intro h
    obtain ⟨B, hB, he⟩ := low_iff_free.mp h
    refine ⟨B, hB, ?_⟩
    filter_upwards [he, eventually_ge_atTop 120] with j hj hj₀
    obtain ⟨t, ht, m, hm, hu⟩ := hj
    exact ⟨t, ht, m, hm, hu.trans (free_le_share t m (band_bound hj₀ ht).1.le _)⟩
  · rintro ⟨B, hB, he⟩
    have hs := ((matrixError_summable B).div_const 2).add
      (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0))
    refine ⟨B, hB, ?_⟩
    filter_upwards [he, eventually_ge_atTop 120,
      hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))]
      with j hj hj₀ hδ
    obtain ⟨t, ht, m, hm, hp⟩ := hj
    exact ⟨t, ht, share_threshold B hj₀ ht hm hδ.le hp⟩

end Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
