import Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
import Aperanton.ElectricLatticeChainFormEverySliceRates4D

/-!
# Local variation after Wilson evolution

A single nonnegative function controls squared differences for all changes of
one link, including an adaptively selected link. Its integral against the
squared vacuum has an exact spectral formula. After half of the physical
time extent the resulting bound is summable on the two-loop intervals.
-/

noncomputable section

open MeasureTheory Finset Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D

namespace Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (S : Fin 3 → ℕ) [∀ a, NeZero (S a)] (t : ℝ) (k : ℕ)

local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k

def ratio (i : Modes S k) := E i / Λ

theorem ratio_mem (ht : 0 ≤ t) (i : Modes S k) :
    0 ≤ ratio S t k i ∧ ratio S t k i ≤ 1 :=
  ⟨div_nonneg (gramEig_nonneg G S R t k i) (gramTopEig_pos G R ht S k).le,
    (div_le_one (gramTopEig_pos G R ht S k)).mpr (gramEig_le_top G S R t k i)⟩

def mean (b : Modes S k) (f : Config S → ℝ) (x : Config S) : ℝ :=
  ∫ z, transition S t k b x z * f z ∂μS

def cost (b : Modes S k) (f : Config S → ℝ) (x : Config S) : ℝ :=
  ∫ z, transition S t k b x z * (f x - f z) ^ 2 ∂μS

variable {b : Modes S k}

local notation "p" => transition S t k b
local notation "v" => vacuum S t k b
local notation "P" => mean S t k b
local notation "D" => cost S t k b

theorem transition_joint (ht : 0 ≤ t) (hb : E b = Λ) :
    Continuous (fun q : Config S × Config S ↦ p q.1 q.2) := by
  have hc := vacuum_cont S t k b
  have hl : Continuous (fun q : Config S × Config S ↦ layer S t k q.1 q.2) := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have h := continuous_avgSliceFeat G (M := S) R t (K := k) i
    exact (h.comp continuous_fst).mul (h.comp continuous_snd)
  exact (hl.mul (hc.comp continuous_snd)).div (continuous_const.mul (hc.comp continuous_fst))
    fun q ↦ (mul_pos (gramTopEig_pos G R ht S k) (vacuum_pos S t k ht hb q.1)).ne'

theorem mean_cont (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f) :
    Continuous (P f) :=
  continuous_integral_compact μS (fun x z ↦ p x z * f z)
    ((transition_joint S t k ht hb).mul (hf.comp continuous_snd))

theorem cost_cont (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f) :
    Continuous (D f) :=
  continuous_integral_compact μS (fun x z ↦ p x z * (f x - f z) ^ 2)
    ((transition_joint S t k ht hb).mul
      (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2))

theorem cost_nonneg (ht : 0 ≤ t) (hb : E b = Λ) (f : Config S → ℝ) (x : Config S) :
    0 ≤ D f x :=
  integral_nonneg fun z ↦ mul_nonneg (transition_pos S t k ht hb x z).le (sq_nonneg _)

theorem stationary (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f) :
    ∫ x, v x ^ 2 * P f x ∂μS = ∫ x, v x ^ 2 * f x ∂μS := by
  have hc : Continuous (fun q : Config S × Config S ↦
      v q.1 ^ 2 * (p q.1 q.2 * f q.2)) :=
    (((vacuum_cont S t k b).comp continuous_fst).pow 2).mul
      ((transition_joint S t k ht hb).mul (hf.comp continuous_snd))
  have hi : Integrable (Function.uncurry fun x z ↦ v x ^ 2 * (p x z * f z)) ((μS).prod μS) :=
    cInt hc
  simp only [mean, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp_rw [← mul_assoc, reversible S t k ht hb _ z, mul_assoc]
  rw [integral_const_mul, integral_mul_const, transition_mass S t k ht hb, one_mul]

theorem cost_expand (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ}
    (hf : Continuous f) (x : Config S) :
    D f x = f x ^ 2 + P (fun z ↦ f z ^ 2) x - 2 * f x * P f x := by
  have h (z) : p x z * (f x - f z) ^ 2 =
      f x ^ 2 * p x z + p x z * f z ^ 2 - 2 * f x * (p x z * f z) := by ring
  have hc := transition_cont S t k b x
  have ha := cInt (μ := μS) (continuous_const.mul hc) (f := fun z ↦ f x ^ 2 * p x z)
  have he := cInt (μ := μS) (hc.mul (hf.pow 2))
  have hd : Integrable (fun z ↦ 2 * f x * (p x z * f z)) μS :=
    cInt (continuous_const.mul (hc.mul hf))
  unfold cost mean
  simp_rw [h]
  rw [integral_sub, integral_add, integral_const_mul, integral_const_mul,
    transition_mass S t k ht hb, mul_one]
  all_goals first | exact ha | exact he | exact ha.add he | exact hd

theorem dirichlet (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f) :
    ∫ x, v x ^ 2 * D f x ∂μS =
      2 * ((∫ x, v x ^ 2 * f x ^ 2 ∂μS) - ∫ x, v x ^ 2 * (f x * P f x) ∂μS) := by
  have h (x) : v x ^ 2 * D f x = v x ^ 2 * f x ^ 2 + v x ^ 2 * P (fun z ↦ f z ^ 2) x -
      2 * (v x ^ 2 * (f x * P f x)) := by
    rw [cost_expand S t k ht hb hf]
    ring
  have hc := (vacuum_cont S t k b).pow 2
  have ha := cInt (μ := μS) (hc.mul (hf.pow 2))
  have he := cInt (μ := μS) (hc.mul (mean_cont S t k ht hb (hf.pow 2)))
  have hd : Integrable (fun x ↦ 2 * (v x ^ 2 * (f x * P f x))) μS :=
    cInt (continuous_const.mul (hc.mul (hf.mul (mean_cont S t k ht hb hf))))
  simp_rw [h]
  rw [integral_sub, integral_add, integral_const_mul,
    stationary S t k ht hb (f := fun z ↦ f z ^ 2) (hf.pow 2)]
  · ring
  all_goals first | exact ha | exact he | exact ha.add he | exact hd

/-- A pointwise estimate on every block of links, with no dependence on
the remaining sides or the Taylor degree. -/
theorem patch (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f)
    (A : Finset (Link3D S)) {x y : Config S} (he : ∀ e, e ∉ A → x e = y e) :
    (f x - f y) ^ 2 ≤ 2 * Real.exp (4 * t * A.card) * (D f x + D f y) := by
  let Q := Real.exp (4 * t * A.card)
  let s := boundaryScale S t k b
  have hQ : 1 ≤ Q := Real.one_le_exp_iff.mpr (by positivity)
  have hh (a c : Config S) (hs : s c ≤ s a) (heq : ∀ e, e ∉ A → a e = c e) :
      (f a - f c) ^ 2 ≤ 2 * Q * (D f a + D f c) := by
    have hrow (z) : p a z ≤ Q * p c z := by
      refine (transition_ratio S t k ht hb A heq z).trans ?_
      apply mul_le_mul_of_nonneg_right _ (transition_pos S t k ht hb c z).le
      exact (div_le_iff₀ (boundaryScale_pos S t k ht hb a)).mpr
        (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hQ))
    have hp (z) : (f a - f c) ^ 2 * p a z ≤
        2 * Q * (p a z * (f a - f z) ^ 2 + p c z * (f c - f z) ^ 2) := by
      have ha := (transition_pos S t k ht hb a z).le
      have hl : (f a - f c) ^ 2 ≤ 2 * ((f a - f z) ^ 2 + (f c - f z) ^ 2) := by
        linarith only [sq_nonneg (f a + f c - 2 * f z)]
      linarith only [mul_le_mul_of_nonneg_right hl ha,
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha hQ) (sq_nonneg (f a - f z)),
        mul_le_mul_of_nonneg_right (hrow z) (sq_nonneg (f c - f z))]
    have hi (u) : Integrable (fun z ↦ p u z * (f u - f z) ^ 2) μS :=
      cInt ((transition_cont S t k b u).mul ((continuous_const.sub hf).pow 2))
    have hi' : Integrable (fun z ↦ (f a - f c) ^ 2 * p a z) μS :=
      cInt (continuous_const.mul (transition_cont S t k b a))
    have hi'' := integral_mono hi' (((hi a).add (hi c)).const_mul (2 * Q)) hp
    simp only [Pi.add_apply, integral_const_mul, integral_add (hi a) (hi c),
      transition_mass S t k ht hb, mul_one] at hi''
    exact hi''
  rcases le_total (s y) (s x) with h|h
  · exact hh x y h he
  · rw [sub_sq_comm, add_comm]
    exact hh y x h (fun e h' ↦ (he e h').symm)

def envelope (b : Modes S k) (f : Config S → ℝ) (x : Config S) : ℝ :=
  2 * Real.exp (4 * t) * cost S t k b f x

theorem one_link (ht : 0 ≤ t) (hb : E b = Λ) {f : Config S → ℝ} (hf : Continuous f)
    (e : Link3D S) {x y : Config S} (he : ∀ a, a ≠ e → x a = y a) :
    (f x - f y) ^ 2 ≤ envelope S t k b f x + envelope S t k b f y := by
  simpa only [card_singleton, Nat.cast_one, mul_one, mul_add, envelope] using
    patch S t k ht hb hf {e} (x := x) (y := y) (by simpa using he)

def packet (b : Modes S k) (a : Modes S k → ℝ) (x : Config S) :=
  ∑ i, a i * relative S t k b i x

local notation "F" => packet S t k b
local notation "r" => ratio S t k

theorem packet_cont (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) :
    Continuous (F a) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (relative_cont S t k ht hb i)

theorem mean_packet (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) :
    P (F a) = F (fun i ↦ a i * r i) := by
  funext x
  have hi (i) : Integrable (fun z ↦ p x z * (a i * relative S t k b i z)) μS :=
    cInt ((transition_cont S t k b x).mul
      (continuous_const.mul (relative_cont S t k ht hb i)))
  simp only [mean, packet, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_left_comm (p x _) (a i), integral_const_mul, relative_eigen S t k ht hb]
  rw [ratio, mul_assoc]

private lemma coordinate (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ)
    (i : Modes S k) :
    ∫ x, v x ^ 2 * (relative S t k b i x * F a x) ∂μS = a i * E i := by
  classical
  have he (x) : v x ^ 2 * (relative S t k b i x * F a x) =
      ∑ l, a l * (wave S t k i x * wave S t k l x) := by
    simp only [packet, Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have hx := vacuum_pos S t k ht hb x
    unfold relative
    field_simp
  have hi (l) : Integrable (fun x ↦ a l * (wave S t k i x * wave S t k l x)) μS :=
    cInt (continuous_const.mul ((wave_cont S t k i).mul (wave_cont S t k l)))
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ ↦ hi l)]
  simp [integral_const_mul, wave_inner]

theorem packet_inner (ht : 0 ≤ t) (hb : E b = Λ) (a c : Modes S k → ℝ) :
    ∫ x, v x ^ 2 * (F a x * F c x) ∂μS = ∑ i, a i * c i * E i := by
  have he (x) : v x ^ 2 * (F a x * F c x) =
      ∑ i, a i * (v x ^ 2 * (relative S t k b i x * F c x)) := by
    change v x ^ 2 * ((∑ i, a i * relative S t k b i x) * F c x) = _
    rw [Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hi (i) : Integrable (fun x ↦
      a i * (v x ^ 2 * (relative S t k b i x * F c x))) μS :=
    cInt (continuous_const.mul (((vacuum_cont S t k b).pow 2).mul
      ((relative_cont S t k ht hb i).mul (packet_cont S t k ht hb c))))
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, coordinate S t k ht hb, mul_assoc]

theorem packet_norm (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) :
    ∫ x, v x ^ 2 * F a x ^ 2 ∂μS = ∑ i, a i ^ 2 * E i := by
  simpa only [sq] using packet_inner S t k ht hb a a

theorem packet_cost (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) :
    ∫ x, v x ^ 2 * D (F a) x ∂μS = 2 * ∑ i, a i ^ 2 * E i * (1 - r i) := by
  rw [dirichlet S t k ht hb (packet_cont S t k ht hb a), packet_norm S t k ht hb,
    mean_packet S t k ht hb a, packet_inner S t k ht hb, ← Finset.sum_sub_distrib]
  exact congrArg (2 * ·) (sum_congr rfl fun _ _ ↦ by ring)

def evolve (a : Modes S k → ℝ) (m : ℕ) (i : Modes S k) := a i * r i ^ m

theorem packet_iterate (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) (m : ℕ) :
    P^[m] (F a) = F (evolve S t k a m) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact congrArg (packet S t k b) (funext fun i ↦ by simp [evolve])
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, mean_packet S t k ht hb]
    apply congrArg (packet S t k b)
    funext i
    simp only [evolve, pow_succ, mul_assoc]

open Aperanton.ElectricLatticeChainFormEverySliceRates4D (nat_mul_pow_mul_le)

/-- The expense of changing any single link after m steps is bounded by
the actual loss of squared norm during the first m steps. -/
theorem smoothing (ht : 0 ≤ t) (hb : E b = Λ) (a : Modes S k → ℝ) (m : ℕ) :
    ((2 * m : ℕ) : ℝ) *
      (∫ x, v x ^ 2 * envelope S t k b (P^[m] (F a)) x ∂μS) ≤
        4 * Real.exp (4 * t) * ((∫ x, v x ^ 2 * F a x ^ 2 ∂μS) -
          ∫ x, v x ^ 2 * (P^[m] (F a) x) ^ 2 ∂μS) := by
  let c := evolve S t k a m
  have hi (i : Modes S k) : ((2 * m : ℕ) : ℝ) * (c i ^ 2 * E i * (1 - r i)) ≤
      a i ^ 2 * E i - c i ^ 2 * E i := by
    obtain ⟨hr, hr'⟩ := ratio_mem S t k ht i
    have hp := pow_le_one₀ hr hr' (n := 2 * m)
    have hu := (nat_mul_pow_mul_le hr hr' (2 * m)).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hp) hr')
    have hc : c i ^ 2 = a i ^ 2 * r i ^ (2 * m) := by
      simp only [c, evolve, mul_pow, Nat.mul_comm 2 m, pow_mul]
    rw [hc]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg (a i))
      (gramEig_nonneg G S R t k i))]
  have he (x) : v x ^ 2 * envelope S t k b (F c) x =
      2 * Real.exp (4 * t) * (v x ^ 2 * D (F c) x) := mul_left_comm _ _ _
  rw [packet_iterate S t k ht hb, packet_norm S t k ht hb, packet_norm S t k ht hb]
  change ((2 * m : ℕ) : ℝ) * (∫ x, v x ^ 2 * envelope S t k b (F c) x ∂μS) ≤ _
  simp_rw [he]
  rw [integral_const_mul, packet_cost S t k ht hb, ← Finset.sum_sub_distrib]
  have h := sum_le_sum (s := univ) (fun i _ ↦ hi i)
  rw [← Finset.mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (4 * t)).le]

open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D

def variationRate (j : ℕ) := 4 * Real.exp (j * (-9 / 100 : ℝ))

theorem variationRate_summable : Summable variationRate :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-9 / 100 : ℝ) < 0)).mul_left _

theorem interval_factor {j : ℕ} (hj : 120 ≤ j) {β : ℝ} (hβ : β ∈ band j)
    {n : ℕ} (hn : 2 ^ j ≤ n) : 4 * Real.exp (4 * β) ≤ n * variationRate j := by
  have h₀ : Real.exp (j * Real.log 2) ≤ (n : ℝ) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hn
  have he : 4 * β ≤ j * Real.log 2 + j * (-9 / 100 : ℝ) := by
    linarith only [(band_bound hj hβ).2,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hh
  unfold variationRate
  linarith only [hh, mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (j * (-9 / 100 : ℝ))).le]

theorem evolved_gauge (ht : 0 ≤ t) (hb : E b = Λ)
    (a : Modes S k → ℝ) (m : ℕ) (g : Site3D S → G) (x : Config S) :
    P^[m] (F a) (gauge3D g x) = P^[m] (F a) x := by
  rw [packet_iterate S t k ht hb]
  simp only [packet, relative, vacuum, wave_gauge]

theorem envelope_gauge {f : Config S → ℝ} (g : Site3D S → G)
    (hf : ∀ x, f (gauge3D g x) = f x) (x : Config S) :
    envelope S t k b f (gauge3D g x) = envelope S t k b f x := by
  simp only [envelope, cost, transition, layer, vacuum, avgSliceFeat_gauge3D, wave_gauge, hf]

/-- Every original wave packet has one common
pointwise majorant for its local variation, simultaneously at every link. -/
theorem interval_smoothing {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hb : E b = Λ) (a : Modes S k → ℝ) {m : ℕ} (hm : 2 ^ j ≤ 2 * m) :
    ∃ u : Config S → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      (∀ (g : Site3D S → G) x, u (gauge3D g x) = u x) ∧
      (∀ (e : Link3D S) (x y : Config S), (∀ d, d ≠ e → x d = y d) →
        (P^[m] (F a) x - P^[m] (F a) y) ^ 2 ≤ u x + u y) ∧
      (∫ x, v x ^ 2 * u x ∂μS) ≤ variationRate j * ∫ x, v x ^ 2 * F a x ^ 2 ∂μS := by
  have ht₀ := (band_bound hj ht).1.le
  let f := P^[m] (F a)
  have hf : Continuous f := by
    unfold f
    rw [packet_iterate S t k ht₀ hb]
    exact packet_cont S t k ht₀ hb _
  refine ⟨envelope S t k b f, continuous_const.mul (cost_cont S t k ht₀ hb hf),
    fun x ↦ mul_nonneg (by positivity) (cost_nonneg S t k ht₀ hb f x),
    fun g x ↦ envelope_gauge S t k (b := b) (f := f) g (evolved_gauge S t k ht₀ hb a m g) x,
    fun e _ _ he ↦ one_link S t k ht₀ hb hf e he, ?_⟩
  have hp : 0 < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hm)
  apply le_of_mul_le_mul_left _ hp
  refine (smoothing S t k ht₀ hb a m).trans ?_
  rw [← mul_assoc ((2 * m : ℕ) : ℝ)]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (interval_factor hj ht hm)
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On the actual sides and at the degree used in lowTrace, the link
and the two gauge representatives can depend on the pair of fields. -/
theorem wilson_variation (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    {β : ℝ} (hβ : β ∈ band j) :
    let L := 2 ^ j * M
    let B := fun _ : Fin 3 ↦ 2 * L
    let d := 4 * j
    ∃ b : Modes B d, gramEig G B R β d b = gramTopEig G B R β d ∧
      ∀ a : Modes B d → ℝ,
        let f := (mean B β d b)^[L / 2] (packet B β d b a)
        let w := vacuum B β d b
        ∃ u : Config B → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
          (∀ (e : Link3D B) (g h : Site3D B → G) (x y : Config B),
            (∀ l, l ≠ e → gauge3D g x l = gauge3D h y l) → (f x - f y) ^ 2 ≤ u x + u y) ∧
          (∫ x, w x ^ 2 * u x ∂sliceHaar3D G B) ≤
            variationRate j * ∑ i, a i ^ 2 * gramEig G B R β d i := by
  intro L B d
  have ht₀ := (band_bound hj hβ).1.le
  have he : 2 * (L / 2) = L := by
    apply Nat.mul_div_cancel'
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j ≠ 0)) _
  obtain ⟨c, hc⟩ := exists_gramEig_eq_top G B R β d
  refine ⟨c, hc, fun a ↦ ?_⟩
  intro f w
  have hm : 2 ^ j ≤ 2 * (L / 2) := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos M)
  obtain ⟨u, hu, hp, hgu, hx, hb⟩ := interval_smoothing B β d hj hβ hc a hm
  refine ⟨u, hu, hp, fun e g h x y hg ↦ ?_, ?_⟩
  · have hgx := evolved_gauge B β d ht₀ hc a (L / 2) g x
    have hhy := evolved_gauge B β d ht₀ hc a (L / 2) h y
    have hh := hx e (gauge3D g x) (gauge3D h y) hg
    rw [hgx, hhy, hgu, hgu] at hh
    exact hh
  · rw [packet_norm B β d ht₀ hc a] at hb
    exact hb

end Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
