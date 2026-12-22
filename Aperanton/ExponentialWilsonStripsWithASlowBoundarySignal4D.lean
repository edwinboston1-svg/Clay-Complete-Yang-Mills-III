import Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D

/-!
# A bounded slow observable on the exponential Wilson strip

The two endpoint weights are explicit. Every interior spatial
plaquette has its full exponential Wilson weight and every temporal
plaquette appears once. The last temporal field integrates to one.

Replacing the polynomial transfers by exponentials changes the
density by a pointwise factor between one and exp(matrixError). The
lower bound on variance is expressed against every constant, so no
centering hypothesis on the changed law is needed. Keep just the
middle half of the time average, so the observable cannot read either
end. A weak interior variance bound at a single fixed physical size
then suffices on the two-loop intervals.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D (raw raw_positive)
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D (pair)
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D (sum_rawSliceFeat_mul)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound local_bounds localError matrixError matrixError_summable wall1_of_low)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space label)

namespace Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {t : ℝ} {k : ℕ} {b : Modes S k}
local notation "X" => Config S
local notation "D" => Field S
local notation "Z" => Link3D S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b
local notation "μD" => Measure.prod (sliceHaar3D G S) (siteHaar3D G S)

abbrev History (S : Fin 3 → ℕ) (N : ℕ) :=
  Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D.Path (Field S) N

def half (w : G → ℝ) (y : X) :=
  Real.sqrt (∏ p, w (plaquetteHolonomy3D y p))

def factor (w : G → ℝ) (y z : X) :=
  half w y * half w z * ∏ e, w (y e * (z e)⁻¹)

def edge (w : G → ℝ) (p q : D) :=
  factor w (gauge3D p.2 p.1) q.1

def body (w : G → ℝ) (N : ℕ) (a : History S N) :=
  ∏ i ∈ range N, edge w (coord i a) (coord (i + 1) a)

def wilson (t : ℝ) (g : G) := Real.exp (t * shiftedChar G R g)

theorem poly_raw (ht : 0 ≤ t) (k : ℕ) (y z : X) :
    raw t k y z = factor (wPoly G R t k) y z := by
  unfold raw
  rw [sum_rawSliceFeat_mul G R ht]
  rfl

theorem half_cont {w : G → ℝ} (hw : Continuous w) :
    Continuous (half (S := S) w) := by
  refine Continuous.sqrt (continuous_finsetProd _ fun p _ ↦ hw.comp ?_)
  unfold plaquetteHolonomy3D
  fun_prop

theorem factor_cont {w : G → ℝ} (hw : Continuous w) :
    Continuous (Function.uncurry (factor (S := S) w)) := by
  have hc := half_cont (S := S) hw
  refine ((hc.comp continuous_fst).mul (hc.comp continuous_snd)).mul
    (continuous_finsetProd _ fun e _ ↦ ?_)
  exact hw.comp (((continuous_apply e).comp continuous_fst).mul
    (((continuous_apply e).comp continuous_snd).inv))

theorem edge_cont {w : G → ℝ} (hw : Continuous w) :
    Continuous (Function.uncurry (edge (S := S) w)) := by
  have hc : Continuous (fun p : D ↦ gauge3D p.2 p.1) :=
    (continuous_gauge3D_pair G (M := S)).comp (f := Prod.swap) continuous_swap
  have he : Continuous (fun r : D × D ↦ (gauge3D r.1.2 r.1.1, r.2.1)) :=
    (hc.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have h := (factor_cont hw).comp he
  exact h

theorem body_cont {w : G → ℝ} (hw : Continuous w) (N : ℕ) :
    Continuous (body (S := S) w N) := by
  unfold body
  refine continuous_finsetProd (range N) fun i _ ↦ ?_
  have hc : Continuous (fun a : History S N ↦ (coord i a, coord (i + 1) a)) :=
    (coord_cont _).prodMk (coord_cont _)
  have h := (edge_cont hw).comp hc
  exact h

theorem wilson_cont (t : ℝ) : Continuous (wilson t) :=
  (continuous_const.mul (continuous_const.add (continuous_charPlaq G R))).rexp

theorem factor_pos {w : G → ℝ} (hw : ∀ g, 0 < w g) (y z : X) :
    0 < factor w y z :=
  mul_pos (mul_pos (Real.sqrt_pos.2 (prod_pos fun _ _ ↦ hw _))
    (Real.sqrt_pos.2 (prod_pos fun _ _ ↦ hw _))) (prod_pos fun _ _ ↦ hw _)

theorem body_pos {w : G → ℝ} (hw : ∀ g, 0 < w g) (N : ℕ) (a : History S N) :
    0 < body w N a := prod_pos fun _ _ ↦ factor_pos hw _ _

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S) (N : ℕ)
local notation "W" => law ht hb x N
local notation "K" => jump ht hb x N
local notation "D₁" => backward ht hb x N
local notation "F₀" => forward ht hb x N
local notation "P" => pathWeight ht hb x N

def ends (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) (u v : X) :=
  vacuum S t k b u * forward ht hb x N 0 u * vacuum S t k b v * backward ht hb x N N v /
    gramTopEig G S R t k ^ N

local notation "A" => ends ht hb x N

theorem ends_pos (u v) : 0 < A u v :=
  div_pos (mul_pos (mul_pos (mul_pos (vacuum_pos S t k ht hb _)
    (forward_pos ht hb x N _ _)) (vacuum_pos S t k ht hb _))
      (backward_pos ht hb x N _ _)) (pow_pos (gramTopEig_pos G R ht S k) _)

theorem ends_cont : Continuous (Function.uncurry A) := by
  have hv := vacuum_cont S t k b
  exact ((((hv.comp continuous_fst).mul ((forward_cont ht hb x N 0).comp continuous_fst)).mul
    (hv.comp continuous_snd)).mul ((backward_cont ht hb x N N).comp continuous_snd)).div_const _

theorem step_eq (i) (p q : D) :
    K i p q = edge (wPoly G R t k) p q / Λ *
      ((V q.1 * D₁ (i + 1) q.1) / (V p.1 * D₁ i p.1)) := by
  have h₁ := (vacuum_pos S t k ht hb p.1).ne'
  have h₂ := (backward_pos ht hb x N i p.1).ne'
  have h₃ := (forward_pos ht hb x N i p.1).ne'
  have h₄ := (gramTopEig_pos G R ht S k).ne'
  have hg : V (gauge3D p.2 p.1) = V p.1 := by simp only [vacuum, wave_gauge]
  unfold jump transport link pair law edge
  rw [hg, forward_inv ht hb x N i p.2 p.1, poly_raw ht]
  field_simp

theorem path_factor (a : History S N) :
    P a = A (coord 0 a).1 (coord N a).1 * body (wPoly G R t k) N a := by
  let f (i : ℕ) := V (coord i a).1 * D₁ i (coord i a).1
  have hf (i) : f i ≠ 0 :=
    (mul_pos (vacuum_pos S t k ht hb _) (backward_pos ht hb x N _ _)).ne'
  have hp (m) : ∏ i ∈ range m, f (i + 1) / f i = f m / f 0 := by
    induction m with
    | zero => rw [prod_range_zero, div_self (hf 0)]
    | succ m ih =>
      rw [prod_range_succ, ih, mul_comm, div_mul_div_cancel₀ (hf m)]
  have he (i) : K i (coord i a) (coord (i + 1) a) =
      edge (wPoly G R t k) (coord i a) (coord (i + 1) a) / Λ * (f (i + 1) / f i) :=
    step_eq ht hb x N i _ _
  change W 0 (coord 0 a).1 * ∏ i ∈ range N, K i (coord i a) (coord (i + 1) a) = _
  simp_rw [he]
  rw [prod_mul_distrib, hp, prod_div_distrib, prod_const, card_range]
  have h₁ := (vacuum_pos S t k ht hb (coord 0 a).1).ne'
  have h₂ := (backward_pos ht hb x N 0 (coord 0 a).1).ne'
  have h₃ := (gramTopEig_pos G R ht S k).ne'
  unfold ends body law f
  field_simp

section Comparison

structure Tube (δ u v : ℝ) : Prop where
  pos : 0 < u
  le : u ≤ v
  top : v ≤ Real.exp δ * u

theorem Tube.mul {δ ε u v x y : ℝ} (ha : Tube δ u v) (hb : Tube ε x y) :
    Tube (δ + ε) (u * x) (v * y) := by
  refine ⟨mul_pos ha.pos hb.pos,
    mul_le_mul ha.le hb.le hb.pos.le (ha.pos.trans_le ha.le).le, ?_⟩
  rw [Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul ha.top hb.top (hb.pos.trans_le hb.le).le
    (mul_pos (Real.exp_pos _) ha.pos).le

theorem Tube.prod {α : Type} (s : Finset α) {δ : ℝ} {u v : α → ℝ}
    (h : ∀ i, Tube δ (u i) (v i)) :
    Tube (s.card * δ) (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  refine ⟨prod_pos (fun i _ ↦ (h i).pos), prod_le_prod_real s _ _ (fun i _ ↦ (h i).pos.le)
    (fun i _ ↦ (h i).le), ?_⟩
  rw [Real.exp_nat_mul, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod_real s _ _ (fun i _ ↦ ((h i).pos.trans_le (h i).le).le) (fun i _ ↦ (h i).top)

theorem Tube.root {δ u v : ℝ} (h : Tube δ u v) :
    Tube (δ / 2) (Real.sqrt u) (Real.sqrt v) := by
  have hp := h.pos
  refine ⟨Real.sqrt_pos.mpr hp, Real.sqrt_le_sqrt h.le, ?_⟩
  have he : Real.exp δ = Real.exp (δ / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hu := Real.sqrt_le_sqrt h.top
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hu
  exact hu

theorem Tube.enlarge {δ ε u v : ℝ} (h : Tube δ u v) (he : δ ≤ ε) : Tube ε u v :=
  ⟨h.pos, h.le, h.top.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) h.pos.le)⟩

theorem Tube.rescale {δ u v : ℝ} (h : Tube δ u v) {r : ℝ} (hr : 0 < r) :
    Tube δ (r * u) (r * v) := by
  refine ⟨mul_pos hr h.pos, mul_le_mul_of_nonneg_left h.le hr.le, ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.top hr.le

theorem plaquette {j : ℕ} (hj : 120 ≤ j) (hβ : t ∈ band j) (g : G) :
    Tube (localError j) (wPoly G R t (4 * j) g) (wilson t g) := by
  have hc := tendsto_wPoly G R t g
  refine ⟨zero_lt_one.trans_le (wPoly_bounds G R (band_bound hj hβ).1.le _ g).1,
    ge_of_tendsto hc ?_, le_of_tendsto hc ?_⟩
  · exact (eventually_ge_atTop _).mono fun l hl ↦ (local_bounds hj hβ hl g).1
  · exact (eventually_ge_atTop _).mono fun l hl ↦ (local_bounds hj hβ hl g).2

theorem edge_tube {j : ℕ} (hj : 120 ≤ j) (hβ : t ∈ band j) (p q : D) :
    Tube (((Fintype.card (Plaquette3D S) : ℝ) + Fintype.card Z) * localError j)
      (edge (wPoly G R t (4 * j)) p q) (edge (wilson t) p q) := by
  have hs (y : X) :
      Tube (Fintype.card (Plaquette3D S) * localError j / 2)
        (half (wPoly G R t (4 * j)) y) (half (wilson t) y) := by
    unfold half
    rw [← card_univ]
    exact (Tube.prod univ fun u ↦ plaquette hj hβ (plaquetteHolonomy3D y u)).root
  have hz := Tube.prod univ fun e : Z ↦
    plaquette hj hβ (gauge3D p.2 p.1 e * (q.1 e)⁻¹)
  rw [card_univ] at hz
  rw [add_mul, ← add_halves ((Fintype.card (Plaquette3D S) : ℝ) * localError j)]
  exact ((hs _).mul (hs _)).mul hz

theorem body_tube {j : ℕ} (hj : 120 ≤ j) (hβ : t ∈ band j) (N : ℕ) (a : History S N) :
    Tube (N * (((Fintype.card (Plaquette3D S) : ℝ) + Fintype.card Z) * localError j))
      (body (wPoly G R t (4 * j)) N a) (body (wilson t) N a) := by
  have h := Tube.prod (range N) fun i ↦ edge_tube hj hβ (coord i a) (coord (i + 1) a)
  rw [card_range] at h
  exact h

theorem size_space (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette3D (space L)) + Fintype.card (Link3D (space L)) = 48 * L ^ 3 := by
  have hsite : Fintype.card (Site3D (space L)) = 8 * L ^ 3 := by
    change Fintype.card (Fin 3 → ZMod (2 * L)) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  have hpair : Fintype.card {ab : Fin 3 × Fin 3 // ab.1 < ab.2} = 3 := by decide
  rw [Fintype.card_prod, hsite, hpair, Fintype.card_prod, hsite, Fintype.card_fin]
  ring

theorem budget (M j : ℕ) [NeZero M] :
    let L := 2 ^ j * M
    let m := L / 2 - 1
    let S' := space L
    (m : ℝ) * (((Fintype.card (Plaquette3D S') : ℝ) + Fintype.card (Link3D S')) *
      localError j) ≤ matrixError M j := by
  intro L m S'
  have he : ((Fintype.card (Plaquette3D S') : ℝ) + Fintype.card (Link3D S')) =
      48 * (L : ℝ) ^ 3 := by exact_mod_cast size_space L
  rw [he]
  have h₀ : 0 ≤ localError j := by unfold localError; positivity
  refine (mul_le_mul_of_nonneg_right
    (show (m : ℝ) ≤ 2 * (L : ℝ) by exact_mod_cast (show m ≤ 2 * L by omega))
    (by positivity)).trans (le_of_eq ?_)
  unfold matrixError localError L
  push_cast
  have e : Real.exp (j * (4 * Real.log 2)) = ((2 : ℝ) ^ j) ^ 4 := by
    rw [show (j : ℝ) * (4 * Real.log 2) = 4 * (j * Real.log 2) by ring,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_sub, e]
  field_simp

end Comparison

section Stability

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

def weight (μ : Measure Y) (p : Y → ℝ) := ∫ y, p y ∂μ

def cost (μ : Measure Y) (p f g : Y → ℝ) := ∫ y, p y * (f y - g y) ^ 2 ∂μ

theorem weight_tube {p q : Y → ℝ} (hp : Continuous p) (hq : Continuous q)
    {δ : ℝ} (h : ∀ y, Tube δ (p y) (q y)) :
    weight μ p ≤ weight μ q ∧ weight μ q ≤ Real.exp δ * weight μ p := by
  refine ⟨integral_mono (cInt hp) (cInt hq) (fun y ↦ (h y).le), ?_⟩
  unfold weight
  rw [← integral_const_mul]
  exact integral_mono (cInt hq) (cInt (continuous_const.mul hp)) (fun y ↦ (h y).top)

theorem cost_tube {p q : Y → ℝ} (hp : Continuous p) (hq : Continuous q)
    {δ : ℝ} (h : ∀ y, Tube δ (p y) (q y)) {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    cost μ p f g ≤ cost μ q f g ∧ cost μ q f g ≤ Real.exp δ * cost μ p f g := by
  have hs := (hf.sub hg).pow 2
  refine ⟨integral_mono (cInt (hp.mul hs)) (cInt (hq.mul hs))
    (fun y ↦ mul_le_mul_of_nonneg_right (h y).le (sq_nonneg _)), ?_⟩
  unfold cost
  rw [← integral_const_mul]
  refine integral_mono (cInt (hq.mul hs)) (cInt (continuous_const.mul (hp.mul hs))) fun y ↦ ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y).top (sq_nonneg _)

theorem center_min {p f : Y → ℝ} (hp : Continuous p) (hn : ∀ y, 0 < p y)
    (hf : Continuous f) (hz : ∫ y, p y * f y ∂μ = 0) (c : ℝ) :
    ∫ y, p y * f y ^ 2 ∂μ ≤ cost μ p f (fun _ ↦ c) := by
  have he (y) : p y * (f y - c) ^ 2 = p y * f y ^ 2 - 2 * c * (p y * f y) + p y * c ^ 2 :=
    by ring
  have h₀ : 0 ≤ ∫ y, p y * c ^ 2 ∂μ :=
    integral_nonneg fun y ↦ mul_nonneg (hn y).le (sq_nonneg _)
  unfold cost
  simp_rw [he]
  rw [integral_add, integral_sub, integral_const_mul, hz, mul_zero, sub_zero]
  · exact le_add_of_nonneg_right h₀
  · exact cInt (hp.mul (hf.pow 2))
  · exact cInt (continuous_const.mul (hp.mul hf))
  · exact cInt ((hp.mul (hf.pow 2)).sub (continuous_const.mul (hp.mul hf)))
  · exact cInt (hp.mul continuous_const)

end Stability

section Interior

open Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D
  (Obs Slot Free loss density density_pos loss_nn)

local notation "Ω" => History S N
local notation "πN" => product μD N
local notation "m" => (N - 1)
local notation "avg" => evalAt (N := N) μD (startMass ht hb x N) K
local notation "B" => terminalScore ht hb x N

def window (N : ℕ) := Ico ((N - 1) / 4) ((N - 1) / 4 + (N - 1) / 2)

theorem window_mem {i : ℕ} (hi : i ∈ window N) :
    i ∈ range m ∧ m / 4 ≤ i ∧ i + 2 + m / 4 ≤ N := by
  unfold window at hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_range]
  omega

theorem window_size (hn : 2 ∣ m) : 2 * (window N).card = m := by
  unfold window
  rw [Nat.card_Ico]
  omega

/-- Equality on the interior alone determines the test. -/
def Interior (N : ℕ) (f : History S N → ℝ) : Prop :=
  ∀ a a', (∀ i, (N - 1) / 4 ≤ i → i + (N - 1) / 4 ≤ N →
    coord i a = coord i a') → f a = f a'

def trim (N : ℕ) (F : ℕ → Obs S) (i : ℕ) : Obs S :=
  if i ∈ window N then F i + F i else 0

def trimTest (N : ℕ) (H : ℕ → Slot S → Obs S) (i : ℕ) (c : Slot S) :=
  trim N (fun k ↦ H k c) i

omit [∀ i, NeZero (S i)] in
theorem trimmed (F : ℕ → Obs S) (a : Ω) :
    observe N (trim N F) a = ((m : ℕ) : ℝ)⁻¹ * (2 * ∑ i ∈ window N, F i (block N i a)) := by
  unfold observe
  apply congrArg (((m : ℕ) : ℝ)⁻¹ * ·)
  rw [← sum_subset (show window N ⊆ range m from fun _ h ↦ (window_mem N h).1)
    (fun i _ hi ↦ by simp [trim, hi]), Finset.mul_sum]
  exact sum_congr rfl fun i hi ↦ by simp [trim, hi, two_mul]

omit [∀ i, NeZero (S i)] in
theorem trim_interior (F : ℕ → Obs S) : Interior N (observe N (trim N F)) := by
  intro a a' h
  rw [trimmed, trimmed]
  congr 2
  apply sum_congr rfl
  intro i hi
  obtain ⟨_, hl, hu⟩ := window_mem N hi
  simp only [block, h i hl (by omega), h (i + 1) (by omega) (by omega),
    h (i + 2) (by omega) hu]

variable {F : ℕ → Obs S} {H : ℕ → Slot S → Obs S}

theorem trim_free (h : Plan ht hb x N F H) :
    ∀ i ∈ range m, ∀ c, Free c (trimTest N H i c) := by
  intro i hi c r z
  unfold trimTest trim
  by_cases he : i ∈ window N
  · simp only [he, ite_true, ContinuousMap.add_apply, h.free i hi c r z]
  · simp [he]

theorem trim_bound (h : Plan ht hb x N F H) (hn : 2 ∣ m) (hm : 2 ≤ N) (a : Ω) :
    |observe N (trim N F) a| ≤ 1 := by
  have hp : 0 < ((m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  rw [trimmed, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq : |∑ i ∈ window N, F i (block N i a)| ≤ ((window N).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ window N, (1 : ℝ) := sum_le_sum fun i hi ↦ (h.keeps i (window_mem N hi).1).1 _
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)).trans
    (le_of_eq (by exact_mod_cast window_size N hn))

theorem trim_centered (h : Plan ht hb x N F H) :
    avg N (observe N (trim N F)) = 0 := by
  have he : observe N (trim N F) = fun a ↦ ((m : ℕ) : ℝ)⁻¹ *
      (2 * ∑ i ∈ window N, F i (block N i a)) := funext (trimmed N F)
  rw [he, avg_scale, avg_scale, avg_sum ht hb x N (window N)
    (fun i a ↦ F i (block N i a)) (fun i ↦ (F i).continuous.comp (block_cont N i))]
  rw [sum_eq_zero, mul_zero, mul_zero]
  intro i hi
  obtain ⟨hi',_,_⟩ := window_mem N hi
  exact block_centered ht hb x N (by have := mem_range.mp hi'; omega) (h.keeps i hi')

theorem trim_cross (h : Plan ht hb x N F H) (hn : 2 ∣ m) (hm : 2 ≤ N) :
    avg N (fun a ↦ observe N (trim N F) a * B a) = variance ht hb x N N := by
  have hp : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  have he (a) : observe N (trim N F) a * B a =
      ((m : ℕ) : ℝ)⁻¹ * (2 * ∑ i ∈ window N, F i (block N i a) * B a) := by
    rw [trimmed, mul_assoc, mul_assoc, Finset.sum_mul]
  simp_rw [he]
  rw [avg_scale, avg_scale, avg_sum ht hb x N (window N)
    (fun i a ↦ F i (block N i a) * B a)
    (fun i ↦ ((F i).continuous.comp (block_cont N i)).mul (terminal_cont ht hb x N))]
  have hq : (2 : ℝ) * (window N).card = ((m : ℕ) : ℝ) := by exact_mod_cast window_size N hn
  rw [sum_congr (s₂ := window N) (g := fun _ ↦ variance ht hb x N N) rfl
    (fun i hi ↦ block_cross ht hb x N (by
      have := mem_range.mp (window_mem N hi).1
      omega) (h.keeps i (window_mem N hi).1)), sum_const, nsmul_eq_mul, ← mul_assoc 2, hq,
    inv_mul_cancel_left₀ hp]

theorem trim_loss (F : ℕ → Obs S) (H : ℕ → Slot S → Obs S) (i : ℕ) (c : Slot S) :
    loss (density ht hb x N i) (trim N F i) (trimTest N H i c) ≤
      4 * loss (density ht hb x N i) (F i) (H i c) := by
  by_cases hi : i ∈ window N
  · simp only [trimTest, trim, hi, ite_true, loss, ContinuousMap.add_apply]
    rw [← integral_const_mul]
    apply le_of_eq
    exact integral_congr_ae (ae_of_all _ fun r ↦ by dsimp only; ring)
  · simp only [trimTest, trim, hi, ite_false,
      Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D.loss_self]
    exact mul_nonneg (by norm_num) (loss_nn (density_pos ht hb x N i) _ _)

theorem trim_cost (h : Plan ht hb x N F H) (hn : 2 ≤ N) :
    ((m : ℕ) : ℝ) ^ 2 * ∑ d, avg N
      (fun a ↦ (observe N (trim N F) a -
        observe N (tests N (trim N F) (trimTest N H) d) a) ^ 2) ≤ 508032 * Λ := by
  have h₀ : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
  have hs := sum_le_sum (s := univ) fun d _ ↦
    one_bond ht hb x N (trim N F) (trimTest N H) d
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hs
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h₀, one_pow, one_mul]
  have hi := sum_le_sum (s := range m) fun i hi ↦
    one_time ht hb x N (trim N F) (trimTest N H) hi
  rw [← Finset.mul_sum] at hi
  have hl := sum_le_sum (s := range m) fun i _ ↦ sum_le_sum (s := univ) fun c _ ↦
    trim_loss ht hb x N F H i c
  simp only [← Finset.mul_sum] at hl
  linarith only [hi, hl, plan_local ht hb x N h hn]

theorem interior_signal (hm : 2 ∣ m) (hn : 2 ≤ N)
    (h : Λ / 300000 ≤ variance ht hb x N N) :
    ∃ (f : C(Ω, ℝ)) (v : Bond S N → C(Ω, ℝ)),
      Interior N f ∧ (∀ a, |f a| ≤ 1) ∧ (∫ a, P a * f a ∂πN) = 0 ∧
      Λ / 300000 ≤ ∫ a, P a * f a ^ 2 ∂πN ∧ (∀ d, Hidden N d (v d)) ∧
      ((m : ℕ) : ℝ) ^ 2 * ∑ d, cost πN P f (v d) ≤ 508032 * Λ := by
  obtain ⟨F, H, hv⟩ := get_plan ht hb x N
  refine ⟨⟨observe N (trim N F), observe_cont N _⟩, fun d ↦
    ⟨observe N (tests N (trim N F) (trimTest N H) d), observe_cont N _⟩,
    trim_interior N F, trim_bound ht hb x N hv hm hn, trim_centered ht hb x N hv,
    h.trans (avg_floor ht hb x N _ (observe_cont N _) (trim_cross ht hb x N hv hm hn)),
    fun d ↦ observe_hidden N d _ _ (trim_free ht hb x N hv), trim_cost ht hb x N hv hn⟩

end Interior

def cylinder (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N : ℕ) (a : History S N) :=
  ends ht hb x N (coord 0 a).1 (coord N a).1 * body (wilson t) N a

local notation "Q" => cylinder ht hb x N
local notation "πN" => product μD N

theorem cylinder_cont : Continuous Q := by
  have hc : Continuous (fun a : History S N ↦ ((coord 0 a).1, (coord N a).1)) :=
    (continuous_fst.comp (coord_cont 0)).prodMk (continuous_fst.comp (coord_cont N))
  have h := ((ends_cont ht hb x N).comp hc).mul (body_cont (wilson_cont t) N)
  exact h

theorem cylinder_pos (a : History S N) : 0 < Q a :=
  mul_pos (ends_pos ht hb x N _ _) (body_pos (fun _ ↦ Real.exp_pos _) N a)

theorem exponential_signal (hm : 2 ∣ N - 1) (hn : 2 ≤ N)
    (h : Λ / 300000 ≤ variance ht hb x N N)
    (hQ : ∀ a, P a ≤ Q a ∧ Q a ≤ 2 * P a) :
    ∃ (f : C(History S N, ℝ)) (v : Bond S N → C(History S N, ℝ)),
      Interior N f ∧ (∀ a, |f a| ≤ 1) ∧ 0 < weight πN Q ∧
      (∀ s, weight πN Q / 600000 ≤ cost πN Q f (fun _ ↦ s)) ∧
      (∀ d, Hidden N d (v d)) ∧
      ((N - 1 : ℕ) : ℝ) ^ 2 * ∑ d, cost πN Q f (v d) ≤ 1016064 * weight πN Q := by
  have hp := path_cont ht hb x N
  have hq := cylinder_cont ht hb x N
  have hw : ∀ a, Tube (Real.log 2) (P a) (Q a) := fun a ↦
    ⟨path_pos ht hb x N a, (hQ a).1, by rw [Real.exp_log (by norm_num)]; exact (hQ a).2⟩
  have ⟨h₁,h₂⟩ := weight_tube πN hp hq hw
  have he : weight πN P = Λ := path_mass ht hb x N
  rw [he] at h₁
  rw [he, Real.exp_log (by norm_num)] at h₂
  obtain ⟨f,v,hi,hf,hz,hv,hfree,hs⟩ := interior_signal ht hb x N hm hn h
  refine ⟨f,v,hi,hf,(gramTopEig_pos G R ht S k).trans_le h₁, ?_, hfree, ?_⟩
  · intro s
    have hu := center_min πN hp (path_pos ht hb x N) f.continuous hz s
    refine le_trans ?_ ((cost_tube πN hp hq hw f.continuous continuous_const).1)
    linarith only [hu, hv, h₂]
  · have hu := sum_le_sum (s := univ) fun d _ ↦
      (cost_tube πN hp hq hw f.continuous (v d).continuous).2
    rw [← Finset.mul_sum, Real.exp_log (by norm_num)] at hu
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
    linarith only [hs, h₁]

def Slow (L : ℕ) (N : ℕ) (w : History S N → ℝ) : Prop :=
  let μ := product μD N
  ∃ (f : C(History S N, ℝ)) (v : Bond S N → C(History S N, ℝ)),
    Interior N f ∧ (∀ a, |f a| ≤ 1) ∧ 0 < weight μ w ∧
    (∀ s, weight μ w / 600000 ≤ cost μ w f (fun _ ↦ s)) ∧
    (∀ d, Hidden N d (v d)) ∧
    (L : ℝ) ^ 2 * ∑ d, cost μ w f (v d) ≤ 16257024 * weight μ w

theorem slow_of_hot {L : ℕ} (hl : 4 ∣ L) (hL : 8 ≤ L)
    (h : 1 + 1 / 94 < ∑ i, (E i / Λ) ^ L)
    (he : ∀ (u : X) (a : History S (L / 2 - 1)),
      pathWeight ht hb u (L / 2 - 1) a ≤ cylinder ht hb u (L / 2 - 1) a ∧
      cylinder ht hb u (L / 2 - 1) a ≤ 2 * pathWeight ht hb u (L / 2 - 1) a) :
    ∃ u, Slow L (L / 2 - 1) (cylinder ht hb u (L / 2 - 1)) := by
  let n := L / 2 - 1
  obtain ⟨u, _, hv, _⟩ :=
    Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D.strip ht hb hl hL h
  obtain ⟨f,v,hi,hf,hp,hs,hd,hu⟩ := exponential_signal ht hb u n
    (by omega) (by omega) (hv n le_rfl).2.2.2.1 (he u)
  refine ⟨u, f, v, hi, hf, hp, hs, hd, ?_⟩
  have he' : (L : ℝ) ≤ 4 * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show L ≤ 4 * (n - 1) by omega)
  have hc : 0 ≤ ∑ d, cost (product μD n) (cylinder ht hb u n) f (v d) :=
    sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (cylinder_pos ht hb u n _).le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he' 2) hc).trans ?_
  linarith only [hu]

section Intervals

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

variable (M : ℕ) [NeZero M] {j : ℕ}
local notation "L" => (2 ^ j * M)
local notation "T" => space L
local notation "n" => (L / 2 - 1)

theorem physical_tube (hj : 120 ≤ j) (hβ : t ∈ band j)
    {c : label L j} (hc : gramEig G T R t (4 * j) c = gramTopEig G T R t (4 * j))
    (u : Config T) (a : History T n) :
    let h₀ := (band_bound hj hβ).1.le
    Tube (matrixError M j) (pathWeight h₀ hc u n a) (cylinder h₀ hc u n a) := by
  intro h₀
  rw [path_factor]
  exact ((body_tube hj hβ n a).enlarge (budget M j)).rescale (ends_pos h₀ hc u n _ _)

def obstruction (M j : ℕ) [NeZero M] (t : ℝ) : Prop :=
  let l := 2 ^ j * M
  let m' := l / 2 - 1
  ∃ (ht' : 0 ≤ t) (c : label l j)
    (hc : gramEig G (space l) R t (4 * j) c = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), Slow l m' (cylinder ht' hc u m')

theorem hot_interval :
    ∀ᶠ j in atTop, ∀ t ∈ band j, 1 + 1 / 94 < lowTrace M j t → obstruction M j t := by
  have hv := (matrixError_summable M).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop (120 : ℕ),
    hv.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
      with j hj he t hβ h
  have ht' := (band_bound hj hβ).1.le
  have he' : Real.exp (matrixError M j) ≤ 2 :=
    (Real.exp_le_exp.mpr (le_of_lt he)).trans_eq (Real.exp_log (by norm_num))
  obtain ⟨c,hc⟩ := exists_gramEig_eq_top G (space (2 ^ j * M)) R t (4 * j)
  refine ⟨ht',c,hc,?_⟩
  have hl : 4 ∣ 2 ^ j * M := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ j by omega)) _
  have hs : 8 ≤ 2 ^ j * M := (by decide : 8 ≤ 18240).trans
    (Aperanton.AnEntropyObstructionOnOneWilsonColumnInEveryHotBox4D.large_side M hj)
  refine slow_of_hot ht' hc hl hs ?_ ?_
  · refine h.trans_le ?_
    unfold lowTrace
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      pow_nonneg (div_nonneg (gramEig_nonneg G _ R t _ i) (gramTopEig_pos G R ht' _ _).le) _
  · intro u a
    have ha := physical_tube M hj hβ hc u a
    exact ⟨ha.le, ha.top.trans (mul_le_mul_of_nonneg_right he' ha.pos.le)⟩

/-- Only bounded tests supported in the middle require control. A fixed
positive additive error is allowed in the variance. -/
def BulkBound (r : ℝ) (N : ℕ) (w : History S N → ℝ) : Prop :=
  let μ := product μD N
  ∀ (f : C(History S N, ℝ)) (v : Bond S N → C(History S N, ℝ)),
    Interior N f → (∀ a, |f a| ≤ 1) → (∀ d, Hidden N d (v d)) →
    ∃ s, cost μ w f (fun _ ↦ s) ≤ weight μ w / 1200000 + r * ∑ d, cost μ w f (v d)

theorem excludes {l : ℕ} {w : History S N → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hl : 19508428800000 * r < (l : ℝ) ^ 2)
    (h : BulkBound r N w) : ¬Slow l N w := by
  rintro ⟨f,v,hi,hf,hp,hv,hd,hs⟩
  obtain ⟨s,he⟩ := h f v hi hf hd
  have hu := mul_le_mul_of_nonneg_left ((hv s).trans he) (sq_nonneg (l : ℝ))
  have hh := mul_le_mul_of_nonneg_left hs hr
  have hk := mul_lt_mul_of_pos_right hl hp
  linarith only [hu, hh, hk]

def bulkAt (M j : ℕ) [NeZero M] (t C : ℝ) : Prop :=
  let l := 2 ^ j * M
  let m' := l / 2 - 1
  ∀ (ht' : 0 ≤ t) (c : label l j)
    (hc : gramEig G (space l) R t (4 * j) c = gramTopEig G (space l) R t (4 * j))
    (u : Config (space l)), BulkBound (C * ((2 : ℝ) ^ j) ^ 2) m' (cylinder ht' hc u m')

theorem low_of_bulk {C : ℝ} (hc : 0 ≤ C)
    (hM : 19508428800000 * C < (M : ℝ) ^ 2) :
    ∀ᶠ j in atTop, ∀ t ∈ band j, bulkAt M j t C → lowTrace M j t ≤ 1 + 1 / 94 := by
  filter_upwards [hot_interval M] with j hj t hβ hu
  by_contra! h
  obtain ⟨ht',c,he,u,ho⟩ := hj t hβ h
  have hs : 19508428800000 * (C * ((2 : ℝ) ^ j) ^ 2) < ((2 ^ j * M : ℕ) : ℝ) ^ 2 := by
    push_cast
    rw [mul_pow, ← mul_assoc]
    simpa only [mul_comm (((2 : ℝ) ^ j) ^ 2)] using
      mul_lt_mul_of_pos_right hM (show 0 < ((2 : ℝ) ^ j) ^ 2 by positivity)
  exact excludes _ (mul_nonneg hc (sq_nonneg _)) hs (hu ht' c he u) ho

theorem wall1_of_bulk {C : ℝ} (hc : 0 ≤ C)
    (hM : 19508428800000 * C < (M : ℝ) ^ 2)
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, bulkAt M j t C) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D (swapDefect4D G su2F.wilsonPlaq)
      (faithfulOneLoopSlope su2F) := by
  apply wall1_of_low M
  filter_upwards [low_of_bulk M hc hM, h] with j hj hu
  obtain ⟨t,hβ,ht'⟩ := hu
  exact ⟨t,hβ,hj t hβ ht'⟩

end Intervals

end Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
