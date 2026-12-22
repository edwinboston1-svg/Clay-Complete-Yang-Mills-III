import Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
import Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D

/-!
# Prescribing straight holonomies in the SU(2) Wilson comparison

Cut each path at its first link. Haar translation there gives the conditional
partition function at every prescribed value of the long transports. Full support
converts estimates against continuous tests into bounds at every one of these
values, including exact identity constraints.

Use the same construction for all straight windings or for all disjoint
segments of a chosen length in all four directions in the two boxes of
the signed comparison.
-/

noncomputable section

open Filter MeasureTheory Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D (low_of_purity)

namespace Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

private lemma cInt {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma chi_cont : Continuous chi := continuous_charPlaq G su2FundRep

section Fibres

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {P : Type} [Fintype P]
variable (D : Bundle N P)

local notation "X" => (Link4D N → G)
local notation "Y" => (P → G)
local notation "Ω" => linkHaar4D G N
local notation "σ" => Measure.pi (fun _ : P ↦ μ₀)
local notation "W" => (wilsonBoltzmann4D chi : ℝ → X → ℝ)

def first (p : P) : Link4D N := (D.base p, D.dir p)

omit [∀ i, NeZero (N i)] [Fintype P] in
theorem first_inj (hl : ∀ p, 0 < D.len p) : Function.Injective (first D) := by
  intro p q h
  by_contra h'
  exact D.separate p q h' 0 (hl p) 0 (hl q) h

/-- Left multiplication on the first link of each segment. -/
def insertAt (V : Y) (e : Link4D N) :=
  if h : ∃ p, first D p = e then V h.choose else 1

omit [∀ i, NeZero (N i)] in
theorem insertAt_cont : Continuous (insertAt D) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h : ∃ p, first D p = e
  · simp only [insertAt, dite_eq_left h]
    exact continuous_apply _
  · simp only [insertAt, dite_eq_right h]
    exact continuous_const

omit [∀ i, NeZero (N i)] in
theorem insertAt_first (hl : ∀ p, 0 < D.len p) (V : Y) (p : P) :
    insertAt D V (first D p) = V p := by
  have h : ∃ q, first D q = first D p := ⟨p, rfl⟩
  rw [insertAt, dite_eq_left h, first_inj D hl h.choose_spec]

omit [∀ i, NeZero (N i)] in
theorem insertAt_rest (hl : ∀ p, 0 < D.len p) (V : Y) (p : P) {r : ℕ}
    (hr : 0 < r) (hr' : r < D.len p) :
    insertAt D V (wire (D.dir p) (D.base p) r) = 1 := by
  refine dite_eq_right ?_
  rintro ⟨q, hq⟩
  by_cases h : q = p
  · subst q
    exact wire_separate (D.dir p) (D.base p) ((hl p).trans_le (D.short p))
      (hr'.trans_le (D.short p)) hr.ne (congrArg (fun e ↦ e.1 (D.dir p)) hq)
  exact D.separate q p h 0 (hl q) r hr' hq

omit [∀ i, NeZero (N i)] in
theorem read_insertAt (hl : ∀ p, 0 < D.len p) (U : X) (V : Y) :
    read D (insertAt D V * U) = V * read D U := by
  funext p
  suffices ∀ n, 0 < n → n ≤ D.len p →
      axisPathHolonomy (insertAt D V * U) (D.dir p) n (D.base p) =
      V p * axisPathHolonomy U (D.dir p) n (D.base p) from this _ (hl p) le_rfl
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hn
    rw [axisPathHolonomy, axisPathHolonomy, Pi.mul_apply]
    by_cases hz : n = 0
    · subst n
      simp only [axisPathHolonomy, iterShiftSite, one_mul]
      exact congrArg (fun z ↦ z * U (first D p)) (insertAt_first D hl V p)
    have he := insertAt_rest D hl V p (Nat.pos_of_ne_zero hz) hn
    unfold wire at he
    rw [ih (Nat.pos_of_ne_zero hz) (by omega), he, one_mul, mul_assoc]

omit [∀ i, NeZero (N i)] in
theorem insertAt_mul (V R : Y) : insertAt D (V * R) = insertAt D V * insertAt D R := by
  funext e
  by_cases h : ∃ p, first D p = e
  · simp only [insertAt, dite_eq_left h, Pi.mul_apply]
  · simp only [insertAt, dite_eq_right h, Pi.mul_apply, mul_one]

omit [∀ i, NeZero (N i)] in
theorem insertAt_one : insertAt D 1 = 1 := by
  funext e
  by_cases h : ∃ p, first D p = e
  · simp only [insertAt, dite_eq_left h, Pi.one_apply]
  · simp only [insertAt, dite_eq_right h, Pi.one_apply]

def prescribe (U : X) (V : Y) : X := insertAt D (V * (read D U)⁻¹) * U

omit [∀ i, NeZero (N i)] in
theorem prescribe_cont : Continuous (Function.uncurry (prescribe D)) :=
  ((insertAt_cont D).comp
    (continuous_snd.mul ((read_cont D).comp continuous_fst).inv)).mul continuous_fst

omit [∀ i, NeZero (N i)] in
theorem prescribed (hl : ∀ p, 0 < D.len p) (U : X) (V : Y) :
    read D (prescribe D U V) = V := by
  rw [prescribe, read_insertAt D hl, inv_mul_cancel_right]

omit [∀ i, NeZero (N i)] in
theorem prescribe_read (U : X) : prescribe D U (read D U) = U := by
  rw [prescribe, mul_inv_cancel, insertAt_one, one_mul]

omit [∀ i, NeZero (N i)] in
/-- Changing the first link on every path leaves the prescribed field unchanged. -/
theorem prescribe_forgets_first (hl : ∀ p, 0 < D.len p) (U : X) (V R : Y) :
    prescribe D (insertAt D R * U) V = prescribe D U V := by
  rw [prescribe, read_insertAt D hl, ← mul_assoc, ← insertAt_mul, mul_inv_rev, ← mul_assoc,
    inv_mul_cancel_right]
  rfl

omit [∀ i, NeZero (N i)] in
theorem prescribe_twice (hl : ∀ p, 0 < D.len p) (U : X) (V R : Y) :
    prescribe D (prescribe D U R) V = prescribe D U V :=
  prescribe_forgets_first D hl U V _

/-- Two configurations agree off all the paths. -/
def AgreeOff (U U' : X) : Prop :=
  ∀ e, (∀ p, ∀ r < D.len p, wire (D.dir p) (D.base p) r ≠ e) → U e = U' e

def External {Z : Type} (H : X → Z) : Prop :=
  ∀ U U', AgreeOff D U U' → H U = H U'

omit [∀ i, NeZero (N i)] [Fintype P] in
theorem external_update {Z : Type} {H : X → Z} (h : External D H)
    (p : P) {r : ℕ} (hr : r < D.len p) (U : X) (a : G) :
    H (Function.update U (wire (D.dir p) (D.base p) r) a) = H U :=
  h _ _ fun _ he ↦ Function.update_of_ne (he p r hr).symm _ _

omit [∀ i, NeZero (N i)] in
theorem external_insertAt {Z : Type} (hl : ∀ p, 0 < D.len p) {H : X → Z}
    (h : External D H) (U : X) (V : Y) : H (insertAt D V * U) = H U := by
  refine h _ _ fun e he ↦ ?_
  have ho : ¬ ∃ p, first D p = e := fun ⟨p, hp⟩ ↦ he p 0 (hl p) hp
  rw [Pi.mul_apply, insertAt, dite_eq_right ho, one_mul]

variable (t : ℝ) (target : (Link4D N → SU2Group) → P → SU2Group)
  (H : (Link4D N → SU2Group) → ℝ)

/-- The target can depend on all the links outside the chosen segments. -/
def fibre (V : Y) := ∫ U, W t (prescribe D U (V * target U)) * H U ∂Ω

theorem fibre_cont (hv : Continuous target) (hc : Continuous H) :
    Continuous (fibre D t target H) := by
  refine continuous_integral_compact Ω
    (fun V U ↦ W t (prescribe D U (V * target U)) * H U) ?_
  exact ((continuous_wilsonBoltzmann4D G chi_cont t).comp ((prescribe_cont D).comp
    (continuous_snd.prodMk (continuous_fst.mul (hv.comp continuous_snd))))).mul
      (hc.comp continuous_snd)

theorem fibre_disintegration (hl : ∀ p, 0 < D.len p)
    (hv : Continuous target) (hv' : External D target)
    (hc : Continuous H) (hh : External D H) {F : Y → ℝ} (hf : Continuous F) :
    (∫ V, fibre D t target H V * F V ∂σ) =
    ∫ U, W t U * (H U * F (read D U * (target U)⁻¹)) ∂Ω := by
  let Q := fun U : X ↦ W t U * (H U * F (read D U * (target U)⁻¹))
  have hq : Continuous Q := (continuous_wilsonBoltzmann4D G chi_cont t).mul
    (hc.mul (hf.comp ((read_cont D).mul hv.inv)))
  have hi : Integrable (Function.uncurry (fun V U ↦
      W t (prescribe D U (V * target U)) * H U * F V)) ((σ).prod Ω) :=
    cInt ((((continuous_wilsonBoltzmann4D G chi_cont t).comp ((prescribe_cont D).comp
      (continuous_snd.prodMk (continuous_fst.mul (hv.comp continuous_snd))))).mul
        (hc.comp continuous_snd)).mul (hf.comp continuous_fst))
  have hi' : Integrable (Function.uncurry (fun U V ↦ Q (insertAt D V * U))) ((Ω).prod σ) :=
    cInt (hq.comp (((insertAt_cont D).comp continuous_snd).mul continuous_fst))
  unfold fibre
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  calc
    _ = ∫ U, ∫ V, Q (insertAt D V * U) ∂σ ∂Ω := by
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [← integral_mul_right_eq_self (μ := σ) (fun V ↦ Q (insertAt D V * U))
        (target U * (read D U)⁻¹)]
      refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
      dsimp only [Q, prescribe]
      rw [← mul_assoc V, external_insertAt D hl hh, external_insertAt D hl hv',
        read_insertAt D hl, inv_mul_cancel_right, mul_inv_cancel_right, mul_assoc]
    _ = ∫ V, ∫ U, Q (insertAt D V * U) ∂Ω ∂σ := integral_integral_swap hi'
    _ = _ := by
      have he (V : Y) : ∫ U, Q (insertAt D V * U) ∂Ω = ∫ U, Q U ∂Ω := by
        unfold linkHaar4D
        exact integral_mul_left_eq_self Q _
      simp_rw [he]
      rw [integral_const, probReal_univ, one_smul]

private lemma pointwise_of_tests {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] {a b : Z → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ F : Z → ℝ, Continuous F → (∀ z, 0 ≤ F z) →
      (∫ z, a z * F z ∂ν) ≤ ∫ z, b z * F z ∂ν) (z : Z) : a z ≤ b z := by
  let F := fun y ↦ max (a y - b y) 0
  have hf : Continuous F := (ha.sub hb).max continuous_const
  have he := h F hf fun y ↦ le_max_right _ _
  have hc : Continuous (fun y ↦ a y * F y - b y * F y) := (ha.mul hf).sub (hb.mul hf)
  have h₁ : Integrable (fun y ↦ a y * F y) ν := cInt (ha.mul hf)
  have h₂ : Integrable (fun y ↦ b y * F y) ν := cInt (hb.mul hf)
  have h₀ : (∫ y, a y * F y - b y * F y ∂ν) ≤ 0 := by
    rw [integral_sub h₁ h₂]
    exact sub_nonpos.mpr he
  have hn (y : Z) : 0 ≤ a y * F y - b y * F y := by
    rw [← sub_mul]
    unfold F
    rcases le_total (a y - b y) 0 with h' | h'
    · rw [max_eq_right h', mul_zero]
    · exact mul_nonneg h' (le_max_right _ _)
  by_contra! h'
  have hz : a z * F z - b z * F z ≠ 0 := by
    rw [← sub_mul]
    exact (mul_pos (sub_pos.mpr h') ((sub_pos.mpr h').trans_le (le_max_left _ _))).ne'
  exact (not_lt_of_ge h₀) (integral_pos_of_integrable_nonneg_nonzero hc (cInt hc) hn hz)

/-- Bound the entire restricted integral uniformly over exact holonomy values.
The weight H and the target both may depend on all exterior links. -/
theorem fibre_bound (hN : ∀ i, 2 ≤ N i) {j : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hL : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hv : Continuous target) (hv' : External D target)
    (hc : Continuous H) (hh : External D H) (hn : ∀ U, 0 ≤ H U) (V : Y) :
    Real.exp (-(Fintype.card P * loss j)) * (∫ U, W t U * H U ∂Ω) ≤ fibre D t target H V ∧
    fibre D t target H V ≤ Real.exp (Fintype.card P * loss j) * ∫ U, W t U * H U ∂Ω := by
  have hl (p : P) : 0 < D.len p := lt_of_lt_of_le (by positivity) (hL p)
  let c := (Fintype.card P : ℝ) * loss j
  let Z := ∫ U, W t U * H U ∂Ω
  have test (F : Y → ℝ) (hf : Continuous F) (hF : ∀ y, 0 ≤ F y) :
      (∫ y, Real.exp (-c) * Z * F y ∂σ) ≤ (∫ y, fibre D t target H y * F y ∂σ) ∧
      (∫ y, fibre D t target H y * F y ∂σ) ≤ ∫ y, Real.exp c * Z * F y ∂σ := by
    let Q := fun U y ↦ H U * F (y * (target U)⁻¹)
    have hq : Continuous (Function.uncurry Q) :=
      (hc.comp continuous_fst).mul (hf.comp (continuous_snd.mul (hv.comp continuous_fst).inv))
    have he : Exterior D Q := by
      intro p r hr U a
      funext y
      unfold Q
      rw [external_update D hh p hr, external_update D hv' p hr]
    have ha := joint_estimate t D hN hj ht hL hq (fun U y ↦ mul_nonneg (hn U) (hF _)) he
    have hμ (U : X) : ∫ y, Q U y ∂σ = H U * ∫ y, F y ∂σ := by
      unfold Q
      rw [integral_const_mul, integral_mul_right_eq_self]
    have hA : ymExpect4D G chi t N (fun U ↦ ∫ y, Q U y ∂σ) =
        (Z * ∫ y, F y ∂σ) / wilsonPartition4D G chi t N := by
      unfold ymExpect4D
      simp_rw [hμ, ← mul_assoc]
      rw [integral_mul_const]
    rw [hA] at ha
    have hp := wilsonPartition4D_pos G chi_cont t N
    rw [integral_const_mul, integral_const_mul, fibre_disintegration D t target H hl hv hv'
      hc hh hf]
    unfold ymExpect4D at ha
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hp,
      div_le_div_iff_of_pos_right hp] at ha
    rw [mul_assoc (Real.exp (-c)), mul_assoc (Real.exp c)]
    exact ha
  have hb := fibre_cont D t target H hv hc
  exact ⟨pointwise_of_tests (ν := σ) continuous_const hb (fun F hf hF ↦ (test F hf hF).1) V,
    pointwise_of_tests (ν := σ) hb continuous_const (fun F hf hF ↦ (test F hf hF).2) V⟩

/-- Canonical restricted partition function with one link eliminated per segment. -/
def pinnedZ (V : Y) := ∫ U, W t (prescribe D U V) ∂Ω

theorem pinnedZ_pos (V : Y) : 0 < pinnedZ D t V := by
  have hpos : (Ω).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hh : Continuous (fun U : X ↦ V * (read D U)⁻¹) :=
    continuous_const.mul (read_cont D).inv
  have he : Continuous (fun U : X ↦ prescribe D U V) :=
    ((insertAt_cont D).comp hh).mul continuous_id'
  have hc : Continuous (fun U ↦ W t (prescribe D U V)) :=
    (continuous_wilsonBoltzmann4D G chi_cont t).comp he
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc)
    (fun U ↦ (wilsonBoltzmann4D_pos chi t _).le)
    (wilsonBoltzmann4D_pos chi t (prescribe D 1 V)).ne'

theorem pinnedZ_log (hN : ∀ i, 2 ≤ N i) {j : ℕ} (hj : 120 ≤ j)
    (ht : t ∈ band j) (hL : ∀ p, 8192 * j ^ 2 ≤ D.len p) (V : Y) :
    |Real.log (pinnedZ D t V) - Real.log (wilsonPartition4D G chi t N)| ≤
      Fintype.card P * loss j := by
  have he := fibre_bound D t (fun _ ↦ (1 : Y)) (fun _ ↦ 1) hN hj ht hL
    continuous_const (fun _ _ _ ↦ rfl) continuous_const (fun _ _ _ ↦ rfl) (fun _ ↦ one_pos.le) V
  simp only [fibre, mul_one] at he
  have hp := wilsonPartition4D_pos G chi_cont t N
  let c := (Fintype.card P : ℝ) * loss j
  change Real.exp (-c) * wilsonPartition4D G chi t N ≤ pinnedZ D t V ∧
    pinnedZ D t V ≤ Real.exp c * wilsonPartition4D G chi t N at he
  have ha := Real.log_le_log (mul_pos (Real.exp_pos _) hp) he.1
  have hb := Real.log_le_log (pinnedZ_pos D t V) he.2
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at ha hb
  rw [abs_le]
  exact ⟨le_sub_iff_add_le.mpr ha, sub_le_iff_le_add.mpr hb⟩

end Fibres

section Winding

variable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]

/-- One origin for each straight line, in every direction. -/
abbrev Origins := {e : Link4D N // e.1 e.2 = 0}

omit [∀ i, NeZero (N i)] in
private lemma distinct_lines (p q : Origins N) (hne : p ≠ q)
    (r s : ℕ) : wire p.val.2 p.val.1 r ≠ wire q.val.2 q.val.1 s := by
  rintro h
  apply hne
  rcases p with ⟨⟨x, i⟩, hx⟩
  rcases q with ⟨⟨y, a⟩, hy⟩
  change x i = 0 at hx
  change y a = 0 at hy
  change (iterShiftSite i r x, i) = (iterShiftSite a s y, a) at h
  obtain ⟨hs, rfl⟩ := Prod.mk.inj h
  suffices he : x = y by subst y; rfl
  funext b
  by_cases hb : b = i
  · subst b
    exact hx.trans hy.symm
  have he := congrFun hs b
  rwa [iterShiftSite_of_ne hb, iterShiftSite_of_ne hb] at he

def winding : Bundle N (Origins N) where
  dir p := p.val.2
  base p := p.val.1
  len p := N p.val.2
  short _ := le_rfl
  separate p q h r _ s _ := distinct_lines N p q h r s

theorem all_windings (U : Link4D N → G) (V : Origins N → G) (p : Origins N) :
    axisPathHolonomy (prescribe (winding N) U V) p.val.2 (N p.val.2) p.val.1 = V p :=
  congrFun (prescribed (winding N) (fun p ↦ NeZero.pos (N p.val.2)) U V) p

theorem all_windings_log (t : ℝ) {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hn : ∀ i, 8192 * j ^ 2 ≤ N i) (V : Origins N → G) :
    |Real.log (pinnedZ (winding N) t V) - Real.log (wilsonPartition4D G chi t N)| ≤
      Fintype.card (Link4D N) * loss j := by
  have hN : ∀ a, 2 ≤ N a := fun a ↦ le_trans (by nlinarith) (hn a)
  refine (pinnedZ_log (winding N) t hN hj ht (fun p ↦ hn p.val.2) V).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) (loss_pos _).le

/-- Starts of nonoverlapping straight segments of the specified lengths. -/
abbrev Starts (b : Fin 4 → ℕ) :=
  {e : Link4D N // b e.2 ∣ (e.1 e.2).val ∧ (e.1 e.2).val + b e.2 ≤ N e.2}

private lemma disjoint_intervals {a b d r s : ℕ}
    (ha : d ∣ a) (hb : d ∣ b) (hr : r < d) (hs : s < d)
    (he : a + r = b + s) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
    omega
  · exact h
  · have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
    omega

private lemma shifted_value (x : Site4D N) (i : Fin 4) (r : ℕ) (h : (x i).val + r < N i) :
    (iterShiftSite i r x i).val = (x i).val + r := by
  rw [iterShiftSite_self, ← ZMod.val_natCast_of_lt h]
  rw [Nat.cast_add, ZMod.natCast_zmod_val]

private lemma distinct_starts (b : Fin 4 → ℕ) (p q : Starts N b) (hne : p ≠ q)
    {r s : ℕ} (hr : r < b p.val.2) (hs : s < b q.val.2) :
    wire p.val.2 p.val.1 r ≠ wire q.val.2 q.val.1 s := by
  intro h
  apply hne
  rcases p with ⟨⟨x, i⟩, hx, hx'⟩
  rcases q with ⟨⟨y, a⟩, hy, hy'⟩
  change (iterShiftSite i r x, i) = (iterShiftSite a s y, a) at h
  obtain ⟨he, rfl⟩ := Prod.mk.inj h
  change (x i).val + b i ≤ N i at hx'
  change (y i).val + b i ≤ N i at hy'
  change r < b i at hr
  change s < b i at hs
  suffices hxy : x = y by subst y; rfl
  funext c
  by_cases hc : c = i
  · subst c
    have hv := congrArg ZMod.val (congrFun he i)
    rw [shifted_value N x i r (by omega), shifted_value N y i s (by omega)] at hv
    have hm : (x i).val = (y i).val := disjoint_intervals hx hy hr hs hv
    exact ZMod.val_injective (N i) hm
  have hv := congrFun he c
  rwa [iterShiftSite_of_ne hc, iterShiftSite_of_ne hc] at hv

def tiled (b : Fin 4 → ℕ) : Bundle N (Starts N b) where
  dir p := p.val.2
  base p := p.val.1
  len p := b p.val.2
  short p := le_trans (Nat.le_add_left _ _) p.property.2
  separate p q h _ hr _ hs := distinct_starts N b p q h hr hs

/-- The construction prescribes all length-b products, including all transverse
origins. The cost bound uses the number of links before prescribing. -/
theorem tiled_log (t : ℝ) {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (b : Fin 4 → ℕ) (hb : ∀ i, 8192 * j ^ 2 ≤ b i) (hn : ∀ i, b i ≤ N i)
    (V : Starts N b → G) :
    |Real.log (pinnedZ (tiled N b) t V) - Real.log (wilsonPartition4D G chi t N)| ≤
      Fintype.card (Link4D N) * loss j := by
  have hN : ∀ a, 2 ≤ N a := fun a ↦ le_trans (by nlinarith) ((hb a).trans (hn a))
  refine (pinnedZ_log (tiled N b) t hN hj ht (fun p ↦ hb p.val.2) V).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)) (loss_pos _).le

end Winding

section Comparison

variable (M : ℕ) [NeZero M]
local notation:max "L" j:max => (2 ^ (j : ℕ) * M)
local notation:max "H" j:max => (Origins (boxHalf4D (L j)) → G)
local notation:max "F" j:max => (Origins (boxFull4D (L j)) → G)
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

def comparison (t : ℝ) (j : ℕ) (V : H j) (V' : F j) :=
  2 * Real.log (pinnedZ (winding (boxHalf4D (L j))) t V) -
    Real.log (pinnedZ (winding (boxFull4D (L j))) t V')

def price (M j : ℕ) := 256 * (M : ℝ) ^ 4 * Real.exp (j * (-6 : ℝ))

theorem price_summable (M : ℕ) : Summable (price M) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-6 : ℝ) < 0)).mul_left _

private lemma long_side {j : ℕ} (hj : 120 ≤ j) : 8192 * j ^ 2 ≤ L j := by
  refine le_trans ?_ (Nat.le_mul_of_pos_right (2 ^ j) (NeZero.pos M))
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih, hj]

omit [NeZero M] in
private lemma price_bound (j : ℕ) :
    128 * ((L j : ℕ) : ℝ) ^ 4 * loss j ≤ price M j := by
  have he : (2 : ℝ) ^ j ≤ Real.exp j := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) j
  have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) M)
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hu 4) (by norm_num : (0 : ℝ) ≤ 128))
    (loss_pos j).le).trans_eq ?_
  have hh : Real.exp (j * (-6 : ℝ)) = Real.exp j ^ 4 * Real.exp (-10 * j) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [price, hh, loss]
  ring

private lemma signed_of_log {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    {z z' : ℝ}
    (h₁ : |Real.log z - Real.log (wilsonPartition4D G chi t (boxHalf4D (L j)))| ≤
      Fintype.card (Link4D (boxHalf4D (L j))) * loss j)
    (h₂ : |Real.log z' - Real.log (wilsonPartition4D G chi t (boxFull4D (L j)))| ≤
      Fintype.card (Link4D (boxFull4D (L j))) * loss j) :
    |2 * Real.log z - Real.log z' - A t (L j)| ≤ price M j := by
  have hc (l : ℕ) [NeZero l] : Fintype.card (Link4D (boxHalf4D l)) = 32 * l ^ 4 := by
    rw [card_link4D]
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have hd (l : ℕ) [NeZero l] : Fintype.card (Link4D (boxFull4D l)) = 64 * l ^ 4 := by
    rw [card_link4D]
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  rw [hc, Nat.cast_mul, Nat.cast_pow] at h₁
  rw [hd, Nat.cast_mul, Nat.cast_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have hp := NeZero.pos (L j)
  unfold swapDefect4D
  simp only [hp, ↓reduceDIte, max_eq_left (band_bound hj ht).1.le]
  change |2 * _ - _ - (2 * Real.log (wilsonPartition4D G chi t (boxHalf4D (L j))) -
    Real.log (wilsonPartition4D G chi t (boxFull4D (L j))))| ≤ _
  apply le_trans _ (price_bound M j)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The comparison may be evaluated with all straight holonomies prescribed
independently, in all directions, in both boxes. -/
theorem signed_bound {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (V : H j) (V' : F j) : |comparison M t j V V' - A t (L j)| ≤ price M j := by
  have hL := long_side M hj
  have ha : ∀ i, 8192 * j ^ 2 ≤ boxHalf4D (L j) i := by
    intro i
    fin_cases i
    · exact hL
    all_goals exact hL.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have hb : ∀ i, 8192 * j ^ 2 ≤ boxFull4D (L j) i := by
    intro i
    fin_cases i <;> exact hL.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have h₁ := all_windings_log _ t hj ht ha V
  have h₂ := all_windings_log _ t hj ht hb V'
  exact signed_of_log M hj ht h₁ h₂

/-- The same price holds at every straight blocking length from 8192 j² to
the side of the shorter box. These are disjoint segments at all transverse sites. -/
theorem signed_tiles {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (b : Fin 4 → ℕ) (hb : ∀ i, 8192 * j ^ 2 ≤ b i) (hs : ∀ i, b i ≤ L j)
    (V : Starts (boxHalf4D (L j)) b → G) (V' : Starts (boxFull4D (L j)) b → G) :
    |2 * Real.log (pinnedZ (tiled (boxHalf4D (L j)) b) t V) -
      Real.log (pinnedZ (tiled (boxFull4D (L j)) b) t V') - A t (L j)| ≤ price M j := by
  have ha : ∀ i, b i ≤ boxHalf4D (L j) i := by
    intro i
    refine (hs i).trans ?_
    fin_cases i
    · exact le_rfl
    all_goals exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  have hc : ∀ i, b i ≤ boxFull4D (L j) i := by
    intro i
    refine (hs i).trans ?_
    fin_cases i <;> exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  exact signed_of_log M hj ht (tiled_log _ t hj ht b hb ha V) (tiled_log _ t hj ht b hb hc V')

/-- Exact identity pins are included. -/
theorem zero_winding_bound {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    |comparison M t j 1 1 - A t (L j)| ≤ price M j :=
  signed_bound M hj ht 1 1

theorem low_of_fibre {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j)
    (he : matrixError M j ≤ 1 / 10000) (hp : price M j ≤ 1 / 10000)
    {V : H j} {V' : F j} (h : comparison M t j V V' ≤ 1 / 50) :
    lowTrace M j t ≤ 1 + 1 / 94 := by
  apply low_of_purity M hj ht he
  have hw := (abs_le.mp (signed_bound M hj ht V V')).1
  change (95 / 96 : ℝ) ^ 2 ≤ Real.exp (-A t (L j))
  linarith only [Real.add_one_le_exp (-A t (L j)), hw, hp, h]

end Comparison

end Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
