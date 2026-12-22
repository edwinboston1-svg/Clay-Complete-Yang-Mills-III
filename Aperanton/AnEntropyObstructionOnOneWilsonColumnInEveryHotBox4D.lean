import Aperanton.GeometricLinkRotationsAndTheWilsonTransferEnergy4D
import Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D

/-!
# A slow positive Wilson column forced by excess retained trace

For a positive density of mean one write q for its second moment.
At either end of a single link insertion its Metropolis energy D is
bounded both by nine times the drop in squared norm and by four times
its own squared norm. These two inequalities control D divided by
q log q by a difference of log log q. No comparison of adjacent second
moments is needed.

A large retained trace selects one positive transition column which
still has q above 95/94 at half time. Follow this column through the
earlier time steps and the geometrically rotated cuts. The initial
log log q costs only a logarithm of the number of spatial links.
The reciprocal cube root of log q gives a bounded second potential.
Use both at the same time. A single late cut has small local energy
relative to entropy on both scales, with no input from a smaller box.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean mean_cont stationary)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
  (weight weight_nn weight_sum weighted_edges delta edgeTotal Invariant energy)
open Aperanton.GeometricLinkRotationsAndTheWilsonTransferEnergy4D
open Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D
  (initial column_trace column_nn next_column)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "μG" => probHaar G

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def level (w x : ℝ) := Real.log (x / w)
def height (w x : ℝ) := Real.log (level w x)

theorem log_step {x y : ℝ} (hy : 0 < y) (hx : 0 < x) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hl := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hl
  linarith only [hl]

theorem floor_log {w x : ℝ} (hw : 0 < w) (h : (1 + 1 / 94) * w ≤ x) :
    1 / 95 ≤ level w x := by
  have he : 1 + 1 / 94 ≤ x / w := (le_div_iff₀ hw).mpr h
  have h₁ := log_step (x := 1 + 1 / 94) (y := 1) zero_lt_one (by norm_num)
  rw [Real.log_one] at h₁
  exact le_trans (by linarith only [h₁] : 1 / 95 ≤ Real.log (1 + 1 / 94))
    (Real.log_le_log (by norm_num) he)

theorem level_mono {w x y : ℝ} (hw : 0 < w) (hy : 0 < y) (he : y ≤ x) :
    level w y ≤ level w x :=
  Real.log_le_log (div_pos hy hw) (div_le_div_of_nonneg_right he hw.le)

theorem height_mono {w x y : ℝ} (hw : 0 < w) (hy : (1 + 1 / 94) * w ≤ y)
    (he : y ≤ x) : height w y ≤ height w x :=
  Real.log_le_log (lt_of_lt_of_le (by norm_num) (floor_log hw hy))
    (level_mono hw (lt_of_lt_of_le (by positivity) hy) he)

theorem normalize_drop {w x y z d : ℝ} (hw : 0 < w) (hy : (1 + 1 / 94) * w ≤ y)
    (hz : y ≤ z) (hx : z ≤ x) (h₁ : d ≤ 9 * (x - y)) (h₂ : d ≤ 4 * z) :
    d / (z * level w z) ≤ 393 * (height w x - height w y) := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have zp := yp.trans_le hz
  have xp := zp.trans_le hx
  have ly : 0 < level w y := lt_of_lt_of_le (by norm_num) (floor_log hw hy)
  have yz := level_mono hw yp hz
  have zx := level_mono hw zp hx
  have lz := ly.trans_le yz
  have lx := lz.trans_le zx
  have hd : d ≤ 13 * z * (level w x - level w y) := by
    have he : x - y ≤ x * (level w x - level w y) := by
      unfold level
      rw [Real.log_div xp.ne' hw.ne', Real.log_div yp.ne' hw.ne']
      linarith only [log_step yp xp]
    apply le_of_mul_le_mul_left _ xp
    linarith only [mul_le_mul_of_nonneg_right h₁ zp.le,
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left (sub_le_sub_left hz x) zp.le,
      mul_le_mul_of_nonneg_left he zp.le]
  have he : d ≤ 380 * z * level w z := by
    linarith only [h₂, mul_le_mul_of_nonneg_left (floor_log hw (hy.trans hz)) zp.le]
  apply (div_le_iff₀ (mul_pos zp lz)).mpr
  apply le_of_mul_le_mul_left _ lx
  have hh : level w x - level w y ≤ level w x * (height w x - height w y) := log_step ly lx
  linarith only [mul_le_mul_of_nonneg_right hd lz.le,
    mul_le_mul_of_nonneg_right he (sub_nonneg.mpr zx),
    mul_le_mul_of_nonneg_left (sub_le_sub_left yz (level w x)) (mul_pos zp lz).le,
    mul_le_mul_of_nonneg_left hh (mul_pos zp lz).le]

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S

theorem price_nn (g : Z → C(G, G)) (e : Z) {h a : X → ℝ}
    (hh : ∀ x, 0 < h x) (ha : ∀ x, 0 < a x) (f : X → ℝ) :
    0 ≤ price g e h a f :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg
    (le_min (mul_pos (hh _) (ha _)).le (mul_pos (hh _) (ha _)).le) (sq_nonneg _)

theorem price_cap (g : Z → C(G, G)) (e : Z) {h a f : X → ℝ}
    (hh : ∀ x, 0 < h x) (ha : ∀ x, 0 < a x) (ch : Continuous h) (ca : Continuous a)
    (cf : Continuous f) : price g e h a f ≤ 4 * quad h a f := by
  let F := fun x ↦ h x * (a x * f x ^ 2)
  have hc : Continuous F := ch.mul (ca.mul (cf.pow 2))
  have hr : Continuous (fun r : X × G ↦ F (turn g e r.1 r.2)) := hc.comp (turn_cont g e)
  have hv : ∫ x, ∫ z, F (turn g e x z) ∂μG ∂μS = quad h a f := by
    let _ : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
    rw [integral_integral_swap]
    · simp_rw [turn, integral_mul_right_eq_self F, integral_const, probReal_univ, one_smul]
      rfl
    · exact cInt hr
  have hm := continuous_integral_compact μG (fun x z ↦ F (turn g e x z)) hr
  have he (x : X) (z : G) : min (h x * a x) (h (turn g e x z) * a (turn g e x z)) *
      (f x - f (turn g e x z)) ^ 2 ≤ 2 * F x + 2 * F (turn g e x z) := by
    let y := turn g e x z
    have hp : 0 ≤ min (h x * a x) (h y * a y) :=
      le_min (mul_pos (hh _) (ha _)).le (mul_pos (hh _) (ha _)).le
    unfold F
    linarith only [mul_nonneg hp (sq_nonneg (f x + f y)),
      mul_le_mul_of_nonneg_right (min_le_left (h x * a x) (h y * a y)) (sq_nonneg (f x)),
      mul_le_mul_of_nonneg_right (min_le_right (h x * a x) (h y * a y)) (sq_nonneg (f y))]
  have hw := price_cont g e ch ca cf
  let D := fun x z ↦ min (h x * a x) (h (turn g e x z) * a (turn g e x z)) *
    (f x - f (turn g e x z)) ^ 2
  have hd := continuous_integral_compact μG D hw
  have hcx (x) : Continuous (D x) := by
    have hc' : Continuous (Function.uncurry D) := hw
    exact hc'.comp (continuous_const.prodMk continuous_id)
  refine le_trans (b := ∫ x, 2 * F x + 2 * (∫ z, F (turn g e x z) ∂μG) ∂μS) ?_ ?_
  · refine integral_mono (cInt hd)
      (cInt ((continuous_const.mul hc).add (continuous_const.mul hm))) fun x ↦ ?_
    have hq : Continuous (fun z ↦ F (turn g e x z)) := hc.comp (turn_right g e x)
    have h₀ : Continuous (fun z ↦ 2 * F x + 2 * F (turn g e x z)) :=
      continuous_const.add (continuous_const.mul hq)
    refine (integral_mono (μ := μG) (cInt (hcx x)) (cInt h₀) (he x)).trans_eq ?_
    rw [integral_add, integral_const, probReal_univ, one_smul, integral_const_mul]
    · exact cInt continuous_const
    · exact cInt (continuous_const.mul hq)
  · rw [integral_add, integral_const_mul, integral_const_mul, hv]
    · change 2 * quad h a f + 2 * quad h a f ≤ 4 * quad h a f
      linarith
    · exact cInt (continuous_const.mul hc)
    · exact cInt (continuous_const.mul hm)

variable {t : ℝ} {k : ℕ} {b : Modes S k} {g : Link3D S → C(G, G)}
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "P" => mean S t k b
local notation "B" => energy t b
local notation "M" => retained g t b

def expense (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) (a : Finset Z) :=
  bill g t b f a / (retained g t b f a * level (gramTopEig G S R t k) (retained g t b f a))

def rate (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) :=
  ∑ a, weight a * expense g t b f a

theorem edge_cost (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (a : Finset Z) (e : Z) :
    let d := price g e (column g t b a) (weightAt g t b a) (signal g t b a f)
    0 ≤ d ∧ d ≤ 4 * M f a ∧ d ≤ 9 * (M f (a.erase e) - M f (insert e a)) := by
  have hp := column_pos ht hb hg a
  have hq := weightAt_pos g ht hb a
  refine ⟨price_nn g e hp hq _, price_cap g e hp hq (column_cont g t b a)
    (weightAt g t b a).continuous (signal_cont g ht hb a f), ?_⟩
  by_cases he : e ∈ a
  · have h := (update ht hb hg (Finset.notMem_erase e a) f).estimate
    rw [Finset.insert_erase he] at h
    rw [Finset.insert_eq_of_mem he]
    exact (le_max_right _ _).trans h
  · rw [Finset.erase_eq_of_notMem he]
    exact (le_max_left _ _).trans (update ht hb hg he f).estimate

theorem less (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k) (f : C(X, ℝ))
    (a : Finset Z) (e : Z) :
    M f (insert e a) ≤ M f a ∧ M f a ≤ M f (a.erase e) := by
  have h := edge_cost ht hb hg f a e
  have hm : M f (insert e a) ≤ M f (a.erase e) := by linarith only [h.1, h.2.2]
  by_cases he : e ∈ a
  · rw [Finset.insert_eq_of_mem he] at hm ⊢
    exact ⟨le_rfl, hm⟩
  · rw [Finset.erase_eq_of_notMem he] at hm ⊢
    exact ⟨hm, le_rfl⟩

theorem less_initial (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k) (f : C(X, ℝ))
    (a : Finset Z) : M f a ≤ B f := by
  induction a using Finset.induction_on with
  | empty => exact (exact_empty g ht hb f).le
  | @insert e a _ ih => exact (less ht hb hg f a e).1.trans ih

theorem one_cut (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (hi : Invariant f) (h : (1 + 1 / 94) * Λ ≤ B (P f)) (a : Finset Z) :
    expense g t b f a ≤ 393 * edgeTotal (fun s ↦ -height Λ (M f s)) a := by
  unfold expense bill edgeTotal
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  simp only [delta, neg_sub_neg]
  have hs := edge_cost ht hb hg f a e
  have hl := less ht hb hg f a e
  exact normalize_drop (gramTopEig_pos G R ht S k)
    (h.trans (retained_lower ht hb hg (insert e a) f hi)) hl.1 hl.2 hs.2.2 hs.2.1

theorem rate_drop (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (hi : Invariant f) (h : (1 + 1 / 94) * Λ ≤ B (P f)) :
    rate g t b f ≤ 393 * (height Λ (B f) - height Λ (B (P f))) := by
  have hu := Finset.sum_le_sum (s := (univ : Finset (Finset Z))) fun a _ ↦
    mul_le_mul_of_nonneg_left (one_cut ht hb hg f hi h a) (weight_nn a)
  simp_rw [mul_left_comm (weight _) (393 : ℝ)] at hu
  rw [← Finset.mul_sum, weighted_edges, neg_sub_neg, exact_empty g ht hb] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (height_mono
    (gramTopEig_pos G R ht S k) h (retained_lower ht hb hg univ f hi)) _) (by norm_num))

theorem choose_one {u : Finset Z → ℝ} {r : ℝ} (h : ∑ a, weight a * u a ≤ r) :
    ∃ a, u a ≤ r := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (univ : Finset (Finset Z)) u Finset.univ_nonempty
  have he := Finset.sum_le_sum (s := univ) fun i hi ↦
    mul_le_mul_of_nonneg_left (ha i hi) (weight_nn i)
  rw [← Finset.sum_mul, weight_sum, one_mul] at he
  exact ⟨a, he.trans h⟩

local notation "H" =>
  Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D.column S t k b
local notation "p" => transition S t k b

def pin (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) : C(X, ℝ) :=
  ⟨H n x,
    Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D.column_cont
      S t k b ht hb n x⟩

theorem pin_invariant (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) :
    Invariant (pin ht hb x n) := by
  change Invariant (H n x)
  intro u y
  simp only [Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D.column,
    Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D.packet, relative, vacuum, wave_gauge]

theorem pin_nn (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) (y : X) :
    0 ≤ pin ht hb x n y := column_nn S t k b ht hb n x y

theorem pin_next (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) :
    P (pin ht hb x n) = pin ht hb x (n + 1) :=
  next_column S t k b ht hb n x

theorem pin_start (ht : 0 ≤ t) (hb : E b = Λ) (x y : X) :
    V y ^ 2 * pin ht hb x 0 y = Λ * p x y := by
  change V y ^ 2 * H 0 x y = _
  rw [initial]
  have hp := (gramTopEig_pos G R ht S k).ne'
  have hy := (vacuum_pos S t k ht hb y).ne'
  unfold transition
  field_simp

theorem pin_mass (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) :
    ∫ y, V y ^ 2 * pin ht hb x n y ∂μS = Λ := by
  induction n with
  | zero =>
    simp_rw [pin_start ht hb x, integral_const_mul, transition_mass S t k ht hb, mul_one]
  | succ n ih =>
    rw [← pin_next ht hb x n, stationary S t k ht hb (pin ht hb x n).continuous, ih]

theorem pin_energy_anti (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (x : X) : Antitone (fun n ↦ B (pin ht hb x n)) := by
  refine antitone_nat_of_succ_le (fun n ↦ ?_)
  rw [← pin_next ht hb x n]
  exact (retained_lower ht hb hg univ _ (pin_invariant ht hb x n)).trans
    (less_initial ht hb hg _ univ)

theorem pin_ratio (ht : 0 ≤ t) (hb : E b = Λ) (x y z : X) :
    pin ht hb x 0 z ≤ Real.exp (8 * t * Fintype.card Z) * pin ht hb y 0 z := by
  let Q := Real.exp (4 * t * Fintype.card Z)
  let s := boundaryScale S t k b
  have hs (w) : 0 < s w := boundaryScale_pos S t k ht hb w
  have hp (u v w) : p u w ≤ Q * s v / s u * p v w := by
    simpa only [card_univ] using transition_ratio S t k ht hb univ (x := u) (y := v)
      (fun e h ↦ (h (mem_univ e)).elim) w
  have h₁ : 1 ≤ Q * s x / s y := by
    have h := integral_mono (μ := μS) (cInt (transition_cont S t k b y))
      (cInt ((continuous_const (y := Q * s x / s y)).mul (transition_cont S t k b x)))
      (hp y x)
    change ∫ w, p y w ∂μS ≤ ∫ w, Q * s x / s y * p x w ∂μS at h
    rwa [integral_const_mul, transition_mass S t k ht hb, transition_mass S t k ht hb, mul_one] at h
  have he : Q * s x / s y * (Q * s y / s x) = Real.exp (8 * t * Fintype.card Z) := by
    have hx := (hs x).ne'
    have hy := (hs y).ne'
    rw [show (8 : ℝ) * t * Fintype.card Z =
        4 * t * Fintype.card Z + 4 * t * Fintype.card Z by ring, Real.exp_add]
    change _ = Q * Q
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos (vacuum_pos S t k ht hb z) 2)
  rw [pin_start, mul_left_comm (V z ^ 2), pin_start, mul_left_comm (Real.exp _), ← he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (gramTopEig_pos G R ht S k).le
  exact (hp x y z).trans (le_mul_of_one_le_left
    ((transition_pos S t k ht hb x z).le.trans (hp x y z)) h₁)

theorem pin_bound (ht : 0 ≤ t) (hb : E b = Λ) (x z : X) :
    pin ht hb x 0 z ≤ Real.exp (8 * t * Fintype.card Z) := by
  let C := Real.exp (8 * t * Fintype.card Z)
  have hs (y) : pin ht hb y 0 z = pin ht hb z 0 y := by
    change H 0 y z = H 0 z y
    rw [initial, initial, layer_symm, mul_comm]
  have h (y) : V y ^ 2 * pin ht hb x 0 z ≤ C * (V y ^ 2 * pin ht hb z 0 y) := by
    rw [mul_left_comm C, ← hs]
    exact mul_le_mul_of_nonneg_left (pin_ratio ht hb _ _ _) (sq_nonneg _)
  have hv := (vacuum_cont S t k b).pow 2
  have hc : Continuous (fun y ↦ V y ^ 2 * pin ht hb x 0 z) := hv.mul continuous_const
  have hd : Continuous (fun y ↦ C * (V y ^ 2 * pin ht hb z 0 y)) :=
    continuous_const.mul (hv.mul (pin ht hb z 0).continuous)
  have hl := integral_mono (μ := μS) (cInt hc) (cInt hd) h
  have hw : ∫ y, V y ^ 2 ∂μS = Λ := by simp_rw [sq]; rw [vacuum_norm, hb]
  rw [integral_mul_const, hw, integral_const_mul, pin_mass, mul_comm C] at hl
  exact le_of_mul_le_mul_left hl (gramTopEig_pos G R ht S k)

theorem initial_cap (ht : 0 ≤ t) (hb : E b = Λ) (x : X) :
    B (pin ht hb x 0) ≤ Real.exp (8 * t * Fintype.card Z) * Λ := by
  rw [← pin_mass ht hb x 0, ← integral_const_mul]
  have hf := (pin ht hb x 0).continuous
  have hv := (vacuum_cont S t k b).pow 2
  refine integral_mono (cInt (hv.mul (hf.pow 2))) (cInt (continuous_const.mul (hv.mul hf)))
    fun y ↦ ?_
  change V y ^ 2 * (pin ht hb x 0 y) ^ 2 ≤ _ * (V y ^ 2 * pin ht hb x 0 y)
  rw [mul_left_comm (Real.exp _), sq (pin ht hb x 0 y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pin_bound ht hb x y) (pin_nn ht hb x 0 y)) (sq_nonneg _)

theorem pin_anti (ht : 0 ≤ t) (hb : E b = Λ) (x : X) :
    Antitone (fun n ↦ B (pin ht hb x n)) := by
  let u : Z → C(G, G) := fun _ ↦ ⟨fun _ ↦ 1, continuous_const⟩
  have hu : LocalStep u t k := by
    intro e z r y
    simp only [u, ContinuousMap.coe_mk, inv_one, mul_one, and_self]
    linarith only [bond_pos ht k r y]
  exact pin_energy_anti ht hb hu x

theorem time_choice (F : ℕ → ℝ) (s r : ℕ) (hr : 0 < r) :
    ∃ n, s ≤ n ∧ n < s + r ∧ r * (F n - F (n + 1)) ≤ F s - F (s + r) := by
  let u := fun i ↦ F (s + i) - F (s + i + 1)
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.range r) u
    (Finset.nonempty_range_iff.mpr hr.ne')
  have h := Finset.sum_le_sum (s := Finset.range r) fun j hj ↦ hm j hj
  have ht : ∑ j ∈ Finset.range r, u j = F s - F (s + r) := by
    simpa only [u, Nat.add_assoc, Nat.add_zero] using
      Finset.sum_range_sub' (fun j ↦ F (s + j)) r
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht] at h
  exact ⟨s + i, Nat.le_add_right _ _, Nat.add_lt_add_left (Finset.mem_range.mp hi) _, h⟩

theorem pin_height (ht : 0 ≤ t) (hb : E b = Λ) {x : X} {s r : ℕ}
    (h : (1 + 1 / 94) * Λ ≤ B (pin ht hb x (s + r))) :
    height Λ (B (pin ht hb x s)) - height Λ (B (pin ht hb x (s + r))) ≤
      Real.log (95 * (8 * t * Fintype.card Z)) := by
  let q := fun n ↦ B (pin ht hb x n)
  have hp := gramTopEig_pos G R ht S k
  have ha : Antitone q := pin_anti ht hb x
  have hl (i) (hi : i ≤ s + r) : (1 + 1 / 94) * Λ ≤ q i := h.trans (ha hi)
  have hs : 0 < level Λ (q s) :=
    lt_of_lt_of_le (by norm_num) (floor_log hp (hl s (by omega)))
  have hu : level Λ (q s) ≤ 8 * t * Fintype.card Z := by
    have he := (ha (Nat.zero_le s)).trans (initial_cap ht hb x)
    have hx : 0 < q s := lt_of_lt_of_le (by positivity) (hl s (by omega))
    exact (Real.log_le_log (div_pos hx hp) ((div_le_iff₀ hp).mpr he)).trans_eq (Real.log_exp _)
  have hh : height Λ (q s) - height Λ (q (s + r)) ≤
      Real.log (95 * (8 * t * Fintype.card Z)) := by
    have h₀ : 0 < level Λ (q (s + r)) :=
      lt_of_lt_of_le (by norm_num) (floor_log hp h)
    unfold height
    rw [← Real.log_div hs.ne' h₀.ne']
    refine Real.log_le_log (div_pos hs h₀) ((div_le_iff₀ h₀).mpr ?_)
    have hv := mul_le_mul_of_nonneg_left (floor_log hp h) (hs.trans_le hu).le
    change _ ≤ 95 * _ * level Λ (q (s + r))
    change _ ≤ _ * level Λ (q (s + r)) at hv
    linarith only [hu, hv]
  exact hh

theorem hot_pin (ht : 0 ≤ t) (hb : E b = Λ) (N : ℕ)
    (h : 1 + 1 / 94 < ∑ i, (E i / Λ) ^ (2 * (N + 1))) :
    ∃ x : X, (1 + 1 / 94) * Λ ≤ B (pin ht hb x N) := by
  by_contra! hall
  have hq : Continuous (fun x ↦ B (pin ht hb x N)) := by
    have he (x) : B (pin ht hb x N) =
        ∑ i, (Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D.power
          S t k N i ^ 2 * E i) * relative S t k b i x ^ 2 :=
      Aperanton.ThermalTraceOfWilsonTransportsWithArbitraryExteriorData4D.norm_column
        S t k b ht hb N x
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((relative_cont S t k ht hb i).pow 2)
  have hv := (vacuum_cont S t k b).pow 2
  have hi : ∫ x, V x ^ 2 * B (pin ht hb x N) ∂μS ≤
      ∫ x, V x ^ 2 * ((1 + 1 / 94) * Λ) ∂μS :=
    integral_mono (cInt (hv.mul hq)) (cInt (hv.mul continuous_const))
      fun x ↦ mul_le_mul_of_nonneg_left (hall x).le (sq_nonneg _)
  have he : ∫ x, V x ^ 2 * B (pin ht hb x N) ∂μS =
      Λ ^ 2 * ∑ i, (E i / Λ) ^ (2 * (N + 1)) := column_trace S t k b ht hb N
  have hw : ∫ y, V y ^ 2 ∂μS = Λ := by simp_rw [sq]; rw [vacuum_norm, hb]
  rw [he, integral_mul_const, hw] at hi
  linarith only [hi, mul_lt_mul_of_pos_left h (pow_pos (gramTopEig_pos G R ht S k) 2)]

/-- Homogeneous entropy for a measure of mass w. -/
def entropy (w : ℝ) (d v : X → ℝ) :=
  let r := (∫ x, d x * v x ^ 2 ∂μS) / w
  ∫ x, d x * (v x ^ 2 * Real.log (v x ^ 2 / r)) ∂μS

theorem entropy_lower {w : ℝ} (hw : 0 < w) {d v : X → ℝ} (hd : Continuous d)
    (hv : Continuous v) (hd' : ∀ x, 0 < d x) (hv' : ∀ x, 0 < v x)
    (hm : ∫ x, d x * v x ∂μS = w) {q : ℝ} (hp : 0 < q)
    (he : ∫ x, d x * v x ^ 2 ∂μS = q) :
    q * level w q ≤ entropy w d v := by
  let r := q / w
  have hr : 0 < r := div_pos hp hw
  have hc : Continuous (fun x ↦ d x * v x ^ 2) := hd.mul (hv.pow 2)
  have hs : Continuous (fun x ↦ d x * v x) := hd.mul hv
  have ht : Continuous (fun x ↦ d x * (v x ^ 2 * Real.log (v x ^ 2 / r))) :=
    hd.mul ((hv.pow 2).mul (((hv.pow 2).div_const r).log
      (fun x ↦ (div_pos (pow_pos (hv' x) 2) hr).ne')))
  have hu : Continuous (fun x ↦ (Real.log r + 2) * (d x * v x ^ 2) - 2 * r * (d x * v x)) :=
    (continuous_const.mul hc).sub (continuous_const.mul hs)
  have h (x) : (Real.log r + 2) * (d x * v x ^ 2) - 2 * r * (d x * v x) ≤
      d x * (v x ^ 2 * Real.log (v x ^ 2 / r)) := by
    rw [Real.log_div (pow_pos (hv' x) 2).ne' hr.ne', Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (log_step hr (hv' x))
      (mul_pos (hd' x) (hv' x)).le]
  have hh := integral_mono (μ := μS) (cInt hu) (cInt ht) h
  rw [integral_sub, integral_const_mul, integral_const_mul, he, hm] at hh
  · unfold entropy
    rw [he]
    have hrw : r * w = q := div_mul_cancel₀ _ hw.ne'
    change q * Real.log r ≤ ∫ x, d x * (v x ^ 2 * Real.log (v x ^ 2 / r)) ∂μS
    linarith only [hh, hrw]
  · exact cInt (continuous_const.mul hc)
  · exact cInt (continuous_const.mul hs)

/-- A bounded increasing potential for the spatial dimension three.
Its derivative introduces the cube root of the logarithmic moment. -/
def depth (w x : ℝ) := 1 / (level w x) ^ (1 / 3 : ℝ)

theorem depth_pos {w x : ℝ} (hw : 0 < w) (hx : (1 + 1 / 94) * w ≤ x) :
    0 < depth w x :=
  one_div_pos.mpr (Real.rpow_pos_of_pos
    (lt_of_lt_of_le (by norm_num) (floor_log hw hx)) _)

theorem depth_le {w x : ℝ} (hw : 0 < w) (hx : (1 + 1 / 94) * w ≤ x) :
    depth w x ≤ 5 := by
  have hl : 0 < level w x := lt_of_lt_of_le (by norm_num) (floor_log hw hx)
  have hp := Real.rpow_pos_of_pos hl (1 / 3 : ℝ)
  have he : (level w x ^ (1 / 3 : ℝ)) ^ 3 = level w x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  apply (div_le_iff₀ hp).mpr
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow, he] at hh
  linarith only [hh, floor_log hw hx]

theorem depth_anti {w x y : ℝ} (hw : 0 < w) (hy : (1 + 1 / 94) * w ≤ y) (he : y ≤ x) :
    depth w x ≤ depth w y := by
  have hp : 0 < level w y := lt_of_lt_of_le (by norm_num) (floor_log hw hy)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp (1 / 3 : ℝ))
    (Real.rpow_le_rpow hp.le (level_mono hw (lt_of_lt_of_le (by positivity) hy) he)
      (by norm_num))

theorem height_cost {w x y : ℝ} (hw : 0 < w) (hy : (1 + 1 / 94) * w ≤ y) (he : y ≤ x) :
    (height w x - height w y) * depth w x ≤ 3 * (depth w y - depth w x) := by
  have ha : 0 < level w y := lt_of_lt_of_le (by norm_num) (floor_log hw hy)
  have hb := ha.trans_le (level_mono hw (lt_of_lt_of_le (by positivity) hy) he)
  have hp := depth_pos hw hy
  have hq := depth_pos hw (hy.trans he)
  have hh (z) (h : 0 < level w z) : Real.log (depth w z) = -height w z / 3 := by
    rw [depth, one_div, Real.log_inv, Real.log_rpow h, height]
    ring
  have hd := log_step hp hq
  rw [hh x hb, hh y ha] at hd
  linarith only [hd]

theorem normalize_cubic {w x y z d : ℝ} (hw : 0 < w) (hy : (1 + 1 / 94) * w ≤ y)
    (hz : y ≤ z) (hx : z ≤ x) (h₀ : 0 ≤ d) (h₁ : d ≤ 9 * (x - y)) (h₂ : d ≤ 4 * z) :
    d / (z * level w z) * depth w z ≤ 1559 * (depth w y - depth w x) := by
  have hp : 0 < z := lt_of_lt_of_le (by positivity) (hy.trans hz)
  have hl := floor_log hw (hy.trans hz)
  have hm := mul_pos hp (lt_of_lt_of_le (by norm_num) hl)
  have hd : d / (z * level w z) ≤ 380 := (div_le_iff₀ hm).mpr (by
    linarith only [h₂, mul_le_mul_of_nonneg_left hl hp.le])
  have hq := mul_le_mul_of_nonneg_right (normalize_drop hw hy hz hx h₁ h₂)
    (depth_pos hw (hy.trans (hz.trans hx))).le
  have hs := mul_le_mul_of_nonneg_right hd
    (sub_nonneg.mpr (depth_anti hw hy (hz.trans hx)))
  have ht := mul_le_mul_of_nonneg_left (depth_anti hw hy hz) (div_nonneg h₀ hm.le)
  linarith only [hq, hs, ht, height_cost hw hy (hz.trans hx)]

theorem cubic_drop (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (hi : Invariant f) (h : (1 + 1 / 94) * Λ ≤ B (P f)) :
    ∑ a, weight a * (expense g t b f a * depth Λ (M f a)) ≤
      1559 * (depth Λ (B (P f)) - depth Λ (B f)) := by
  have hp := gramTopEig_pos G R ht S k
  have he (a : Finset Z) : expense g t b f a * depth Λ (M f a) ≤
      1559 * edgeTotal (fun s ↦ depth Λ (M f s)) a := by
    unfold expense bill edgeTotal
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hs := edge_cost ht hb hg f a e
    have hl := less ht hb hg f a e
    exact normalize_cubic hp (h.trans (retained_lower ht hb hg (insert e a) f hi))
      hl.1 hl.2 hs.1 hs.2.2 hs.2.1
  have hu := Finset.sum_le_sum (s := (univ : Finset (Finset Z))) fun a _ ↦
    mul_le_mul_of_nonneg_left (he a) (weight_nn a)
  simp_rw [mul_left_comm (weight _) (1559 : ℝ)] at hu
  rw [← Finset.mul_sum, weighted_edges, exact_empty g ht hb] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub (depth_anti hp h
    (retained_lower ht hb hg univ f hi)) le_rfl) (by norm_num))

theorem pin_pos (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (n : ℕ) (y : X) :
    0 < pin ht hb x n y := by
  induction n generalizing y with
  | zero =>
    change 0 < H 0 x y
    rw [initial]
    exact div_pos (layer_pos S t k ht _ _) (mul_pos (vacuum_pos S t k ht hb _)
      (vacuum_pos S t k ht hb _))
  | succ n ih =>
    rw [← pin_next ht hb x n]
    have : (sliceHaar3D G S).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
    have hc := (transition_cont S t k b y).mul (pin ht hb x n).continuous
    exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc)
      (fun z ↦ (mul_pos (transition_pos S t k ht hb y z) (ih z)).le)
      (mul_pos (transition_pos S t k ht hb y y) (ih y)).ne'

def density (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (a : Finset Z) (x : X) :=
  column g t b a x * weightAt g t b a x

theorem signal_entropy (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (x : X) (n : ℕ) (a : Finset Z)
    (h : (1 + 1 / 94) * Λ ≤ B (P (pin ht hb x n))) :
    let f := pin ht hb x n
    M f a * level Λ (M f a) ≤ entropy Λ (density g t b a) (signal g t b a f) := by
  intro f
  have hd : Continuous (density g t b a) :=
    (column_cont g t b a).mul (weightAt g t b a).continuous
  have hi : Invariant f := pin_invariant ht hb x n
  have he : (1 + 1 / 94) * Λ ≤ M f a := h.trans (retained_lower ht hb hg a f hi)
  have hp := gramTopEig_pos G R ht S k
  refine entropy_lower hp hd (signal_cont g ht hb a f)
    (fun y ↦ mul_pos (column_pos ht hb hg a y) (weightAt_pos g ht hb a y))
    (fun y ↦ ?_) ?_ (lt_of_lt_of_le (by positivity) he) ?_
  · exact div_pos (sweep_pos g a (profile t b * f) (fun u ↦
      mul_pos (left_pos ht hb u) (pin_pos ht hb x n u)) y) (weightAt_pos g ht hb a y)
  · simp_rw [density, mul_assoc]
    rw [mean_preserved ht hb hg a f hi]
    exact pin_mass ht hb x n
  · simp_rw [density, mul_assoc]
    rfl

def toll (g : Z → C(G, G)) (t : ℝ) (b : Modes S k) (f : C(X, ℝ)) (u : ℝ) (a : Finset Z) :=
  expense g t b f a * (1 + u * depth (gramTopEig G S R t k) (retained g t b f a))

def potential (w u q : ℝ) := 393 * height w q - 1559 * u * depth w q

theorem potential_drop (ht : 0 ≤ t) (hb : E b = Λ) (hg : LocalStep g t k)
    (f : C(X, ℝ)) (hi : Invariant f) (h : (1 + 1 / 94) * Λ ≤ B (P f))
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ a, weight a * toll g t b f u a ≤
      potential Λ u (B f) - potential Λ u (B (P f)) := by
  have he (a) : weight a * toll g t b f u a =
      weight a * expense g t b f a +
        u * (weight a * (expense g t b f a * depth Λ (M f a))) := by
    unfold toll
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs := rate_drop ht hb hg f hi h
  unfold rate at hs
  unfold potential
  linarith only [hs, mul_le_mul_of_nonneg_left (cubic_drop ht hb hg f hi h) hu]

theorem bounded_drop (ht : 0 ≤ t) (hb : E b = Λ)
    {x : X} {s r : ℕ} (hr : 0 < r) (h : (1 + 1 / 94) * Λ ≤ B (pin ht hb x (s + r)))
    {u : ℝ} (hu : 0 ≤ u)
    (hi : Real.log (95 * (8 * t * Fintype.card Z)) ≤ 5 * u) :
    ∃ n, s ≤ n ∧ n < s + r ∧
      (1 + 1 / 94) * Λ ≤ B (P (pin ht hb x n)) ∧
      ∀ g : Z → C(G, G), LocalStep g t k →
        r * (∑ a, weight a * toll g t b (pin ht hb x n) u a) ≤ 9760 * u := by
  let q := fun n ↦ B (pin ht hb x n)
  have hp := gramTopEig_pos G R ht S k
  have ha : Antitone q := pin_anti ht hb x
  have hl (i) (hi : i ≤ s + r) : (1 + 1 / 94) * Λ ≤ q i := h.trans (ha hi)
  have hh : height Λ (q s) - height Λ (q (s + r)) ≤ 5 * u :=
    (pin_height ht hb h).trans hi
  have hm : potential Λ u (q s) - potential Λ u (q (s + r)) ≤ 9760 * u := by
    have he : depth Λ (q (s + r)) ≤ 5 := depth_le hp h
    have hd := depth_pos hp (hl s (by omega))
    unfold potential
    linarith only [hh, mul_le_mul_of_nonneg_left he hu, mul_nonneg hu hd.le]
  obtain ⟨n, hn, hn', h₁⟩ := time_choice (fun i ↦ potential Λ u (q i)) s r hr
  have hd : (1 + 1 / 94) * Λ ≤ B (P (pin ht hb x n)) := by
    rw [pin_next]
    exact hl (n + 1) hn'
  refine ⟨n, hn, hn', hd, fun v hv ↦ ?_⟩
  have he := potential_drop ht hb hv _ (pin_invariant ht hb x n) hd hu
  rw [pin_next] at he
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)).trans (h₁.trans hm)

def entropyRatio (g : Z → C(G, G)) (t : ℝ) (b : Modes S k)
    (f : C(X, ℝ)) (a : Finset Z) :=
  entropy (gramTopEig G S R t k) (density g t b a) (signal g t b a f) / retained g t b f a

/-- A positive pin with a local energy obstruction. The time and starting
field are fixed before the rotation family is chosen. -/
def Obstruction (L : ℕ) (ht : 0 ≤ t) (hb : E b = Λ) : Prop :=
  ∃ (x : X) (n : ℕ), L ≤ 4 * (n + 1) ∧ 2 * (n + 1) < L ∧
    let f := pin ht hb x n
    (1 + 1 / 94) * Λ ≤ B (P f) ∧
    ∀ u : Z → C(G, G), LocalStep u t k →
      ∃ a, (1 + 1 / 94) * Λ ≤ retained u t b f a ∧
        1 / 95 ≤ entropyRatio u t b f a ∧
        L * bill u t b f a * (1 + Real.log L * depth Λ (retained u t b f a)) ≤
          39040 * Real.log L * entropy Λ (density u t b a) (signal u t b a f)

theorem obstruction_of_pin (ht : 0 ≤ t) (hb : E b = Λ) {x : X} {r L : ℕ}
    (hr : 0 < r) (hL : 4 * r = L)
    (h : (1 + 1 / 94) * Λ ≤ B (pin ht hb x (r - 1 + r)))
    (hi : Real.log (95 * (8 * t * Fintype.card Z)) ≤ 5 * Real.log L) :
    Obstruction L ht hb := by
  have hp := gramTopEig_pos G R ht S k
  have hu : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  obtain ⟨n, hn, hn', hd, hm⟩ := bounded_drop ht hb hr h hu hi
  refine ⟨x, n, by omega, by omega, hd, fun v hv ↦ ?_⟩
  let f := pin ht hb x n
  have h₀ : (r : ℝ) > 0 := by exact_mod_cast hr
  obtain ⟨a, ha⟩ := choose_one (u := toll v t b f (Real.log L))
    (r := 9760 * Real.log L / (r : ℝ))
    ((le_div_iff₀ h₀).mpr (by rw [mul_comm]; exact hm v hv))
  have he := signal_entropy ht hb hv x n a hd
  have hl := hd.trans (retained_lower ht hb hv a f (pin_invariant ht hb x n))
  let Q := retained v t b f a
  let Hs := entropy Λ (density v t b a) (signal v t b a f)
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hl
  have hlog : 1 / 95 ≤ level Λ Q := floor_log hp hl
  have hh : Q * level Λ Q ≤ Hs := he
  refine ⟨a, hl, (le_div_iff₀ hq).mpr ?_, ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hlog hq.le).trans hh
  · have hz := mul_pos hq (lt_of_lt_of_le (by norm_num) hlog)
    change bill v t b f a / (Q * level Λ Q) * (1 + Real.log L * depth Λ Q) ≤ _ at ha
    rw [div_mul_eq_mul_div] at ha
    have hw := (div_le_div_iff₀ hz h₀).mp ha
    have hl' : (L : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hL.symm
    change (L : ℝ) * bill v t b f a * (1 + Real.log L * depth Λ Q) ≤ 39040 * Real.log L * Hs
    linarith only [hw, mul_le_mul_of_nonneg_left hh hu,
      congrArg (fun c ↦ c * bill v t b f a * (1 + Real.log L * depth Λ Q)) hl']

section Boxes

variable (D : ℕ) [NeZero D] {j : ℕ}

local notation "L" => (2 ^ j * D)
local notation "T" => (space L)

theorem large_side (hj : 120 ≤ j) : 18240 ≤ L := by
  have he : 2 ^ 15 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  exact (show 18240 ≤ 2 ^ 15 by decide).trans (he.trans (Nat.le_mul_of_pos_right _ (NeZero.pos D)))

theorem height_limit (hj : 120 ≤ j) (ht : t ∈ band j) :
    Real.log (95 * (8 * t * Fintype.card (Link3D T))) ≤ 5 * Real.log (L : ℕ) := by
  have hc : (Fintype.card (Link3D T) : ℝ) = 24 * (L : ℝ) ^ 3 := by
    simp only [Link3D, Site3D, space, Fintype.card_prod, Fintype.card_pi, ZMod.card,
      prod_const, card_univ, Fintype.card_fin]
    push_cast
    ring
  have hl : (18240 : ℝ) ≤ L := by exact_mod_cast large_side D hj
  have hj' : (j : ℝ) ≤ L := by exact_mod_cast
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos D))
  have hp : 0 < (L : ℝ) := by positivity
  have h₀ := (band_bound hj ht).1
  have ht' : t ≤ (L : ℝ) := by linarith only [(band_bound hj ht).2, hj', hp]
  rw [hc]
  have he : 95 * (8 * t * (24 * (L : ℝ) ^ 3)) ≤ (L : ℝ) ^ 5 := by
    linarith only [mul_le_mul_of_nonneg_right ht' (pow_pos hp 3).le,
      mul_le_mul_of_nonneg_right hl (pow_pos hp 4).le]
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  norm_num at hh
  push_cast
  exact hh

theorem hot_obstruction (hj : 120 ≤ j) (ht : t ∈ band j)
    (h : 1 + 1 / 94 < lowTrace D j t) {v : label L j}
    (hv : gramEig G T R t (4 * j) v = gramTopEig G T R t (4 * j)) :
    Obstruction L (band_bound hj ht).1.le hv := by
  let r := L / 4
  have hl : 4 * r = L := Nat.mul_div_cancel'
    (dvd_mul_of_dvd_left (show 4 ∣ 2 ^ j from
      pow_dvd_pow 2 (show 2 ≤ j by omega)) _)
  have hr : 0 < r := by have := large_side D hj; omega
  let u := fun i ↦ gramEig G T R t (4 * j) i / gramTopEig G T R t (4 * j)
  have hp := (band_bound hj ht).1.le
  have hw : 1 + 1 / 94 < ∑ i, u i ^ (2 * (r - 1 + r + 1)) := by
    rw [show 2 * (r - 1 + r + 1) = L by omega]
    refine h.trans_le ?_
    unfold lowTrace
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      pow_nonneg (div_nonneg (gramEig_nonneg G T R t (4 * j) i)
        (gramTopEig_pos G R hp T (4 * j)).le) _
  obtain ⟨x, hx⟩ := hot_pin hp hv (r - 1 + r) hw
  exact obstruction_of_pin hp hv hr hl hx (height_limit D hj ht)

end Boxes

end Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D
