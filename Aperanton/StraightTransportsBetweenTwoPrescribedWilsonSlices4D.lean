import Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
import Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D

/-!
# Straight transports between two prescribed Wilson slices

Use a circle of three time slices. Fix both neighbors of the middle
slice at arbitrary values. The conditional distribution of all disjoint
long straight transports in the middle slice is close to product Haar.

The proof first tests the full Wilson density against continuous functions
of all the links outside that slice. Positivity on open sets gives the
bound at every exterior field, including a prescribed set of temporal
bonds. Pass to the Taylor weights before averaging the endpoint gauges.

An observable with zero Haar mean in its path variables, for each fixed
exterior, has one-step prediction bounded by the hyperbolic tangent of
the total logarithmic error times its predicted absolute value. Apply
this to the relative eigenfunctions and to the full conditional energy.
-/

noncomputable section

open MeasureTheory Finset Filter Topology
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D (Triple)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.SliceInsertionTrace4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (local_bounds localError band_bound)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
  (read read_cont wire Exterior joint_estimate loss loss_pos)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
  (Config layer layer_symm layer_pos layer_cont)

namespace Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Polynomial

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "U4" => (Link4D N → G)
local notation "W" => wilsonBoltzmann4D chi
local notation "Q" => polyBoltzmann4D G R

def factor (t : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  Real.exp (Fintype.card (Plaquette4D N) * (t * 3))

def pad (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  Fintype.card (Plaquette4D N) * localError j

theorem factor_pos (t : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : 0 < factor t N :=
  Real.exp_pos _

theorem pad_nn (j : ℕ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : 0 ≤ pad j N := by
  unfold pad localError
  positivity

theorem pointwise_taylor {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (U : U4) :
    Q t (4 * j) U ≤ factor t N * W t U ∧
    factor t N * W t U ≤ Real.exp (pad j N) * Q t (4 * j) U := by
  let a (g : G) := wPoly G R t (4 * j) g
  let b (g : G) := Real.exp (t * shiftedChar G R g)
  let h (p : Plaquette4D N) := plaquetteHolonomy4D U p
  have he (g) : a g ≤ b g ∧ b g ≤ Real.exp (localError j) * a g := by
    have hl := tendsto_wPoly G R t g
    constructor
    · apply ge_of_tendsto hl
      filter_upwards [eventually_ge_atTop (4 * j)] with l hl' using (local_bounds hj ht hl' g).1
    · apply le_of_tendsto hl
      filter_upwards [eventually_ge_atTop (4 * j)] with l hl' using (local_bounds hj ht hl' g).2
  have hb : factor t N * W t U = ∏ p, b (h p) := by
    unfold factor wilsonBoltzmann4D wilsonAction4D b h shiftedChar
    rw [← Real.exp_add, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, card_univ, nsmul_eq_mul]
    unfold chi
    congr 1
    push_cast
    ring
  rw [hb]
  constructor
  · exact Finset.prod_le_prod₀ (fun p _ ↦ zero_le_one.trans
      (wPoly_bounds G R (band_bound hj ht).1.le _ _).1) fun p _ ↦ (he (h p)).1
  · refine (Finset.prod_le_prod₀ (s := univ) (f := fun p ↦ b (h p))
      (g := fun p ↦ Real.exp (localError j) * a (h p))
      (fun p _ ↦ (Real.exp_pos _).le) (fun p _ ↦ (he (h p)).2)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, ← Real.exp_nat_mul]
    rfl

end Polynomial

section Overwrite

variable {S : Fin 3 → ℕ}
local notation "N" => cons4 3 S
local notation "U4" => (Link4D N → G)
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "Ω" => linkHaar4D G N

def center (e : Link3D S) := linkSplitEquiv 3 S (Sum.inr (0, e))

theorem center_injective : Function.Injective (center (S := S)) := by
  intro i j h
  exact congrArg Prod.snd (Sum.inr.inj ((linkSplitEquiv 3 S).injective h))

open Classical in
def put (U : U4) (x : X) : U4 := fun e ↦
  if h : ∃ i, center i = e then x (Classical.choose h) else U e

theorem put_center (U : U4) (x : X) (i : Link3D S) : put U x (center i) = x i := by
  have h : ∃ k, center k = center i := ⟨i, rfl⟩
  rw [put, dite_eq_left h, center_injective (Classical.choose_spec h)]

theorem put_off (U : U4) (x : X) {e : Link4D N} (he : ∀ i, center i ≠ e) :
    put U x e = U e := by
  rw [put, dite_eq_right (not_exists.mpr he)]

theorem put_cont : Continuous (Function.uncurry (put (S := S))) := by
  refine continuous_pi (fun e ↦ ?_)
  by_cases he : ∃ i, center i = e
  · obtain ⟨i, rfl⟩ := he
    have h (p : U4 × X) : Function.uncurry put p (center i) = p.2 i := put_center _ _ _
    simp_rw [h]
    exact (continuous_apply i).comp continuous_snd
  · have h (p : U4 × X) : Function.uncurry put p e = p.1 e := put_off _ _ (not_exists.mp he)
    simp_rw [h]
    exact (continuous_apply e).comp continuous_fst

theorem put_twice (U : U4) (x y : X) : put (put U x) y = put U y := by
  funext e
  by_cases he : ∃ i, center i = e
  · obtain ⟨i, rfl⟩ := he
    rw [put_center, put_center]
  · simp_rw [put_off _ _ (not_exists.mp he)]

theorem put_ignore (U : U4) (x : X) (i : Link3D S) (g : G) :
    put (Function.update U (center i) g) x = put U x := by
  funext e
  by_cases he : ∃ l, center l = e
  · obtain ⟨l, rfl⟩ := he
    rw [put_center, put_center]
  · have ho := not_exists.mp he
    rw [put_off _ _ ho, put_off _ _ ho, Function.update_of_ne (Ne.symm (ho i))]

theorem put_slice (U : U4) (x : X) : sliceAt (0 : ZMod 3) (put U x) = x :=
  funext fun i ↦ put_center U x i

theorem put_split (T : ZMod 3 → Site3D S → G) (Y : ZMod 3 → X) (x : X) :
    put (sliceSplit G 3 S (T, Y)) x = sliceSplit G 3 S (T, Function.update Y 0 x) := by
  funext e
  obtain ⟨(⟨t, i⟩|⟨t, i⟩), rfl⟩ := (linkSplitEquiv 3 S).surjective e
  · have ho (l) : center l ≠ linkSplitEquiv 3 S (Sum.inl (t, i)) := by
      intro h
      cases (linkSplitEquiv 3 S).injective h
    rw [put_off _ _ ho]
    change sliceSplit G 3 S (T, Y) (consSite4D t i, 0) = _
    rw [sliceSplit_zero]
    exact (sliceSplit_zero G 3 S T _ t i).symm
  · by_cases ht : t = 0
    · subst t
      rw [show linkSplitEquiv 3 S (Sum.inr (0, i)) = center i from rfl, put_center]
      change _ = sliceAt (0 : ZMod 3) (sliceSplit G 3 S (T, Function.update Y 0 x)) i
      simp only [sliceAt_sliceSplit, Function.update_self]
    · have ho (l) : center l ≠ linkSplitEquiv 3 S (Sum.inr (t, i)) := by
        intro h
        exact ht (congrArg Prod.fst (Sum.inr.inj ((linkSplitEquiv 3 S).injective h))).symm
      rw [put_off _ _ ho]
      change sliceAt t (sliceSplit G 3 S (T, Y)) i =
        sliceAt t (sliceSplit G 3 S (T, Function.update Y 0 x)) i
      simp only [sliceAt_sliceSplit, Function.update_of_ne ht]

variable [∀ i, NeZero (S i)]

theorem integral_put {f : U4 → ℝ} (hf : Continuous f) :
    ∫ U, f U ∂Ω = ∫ U, ∫ x, f (put U x) ∂μS ∂Ω := by
  have ha : Continuous (fun U ↦ ∫ x, f (put U x) ∂μS) :=
    continuous_integral_compact μS _ (hf.comp put_cont)
  have hp := measurePreserving_sliceSplit G 3 S
  have hc := continuous_sliceSplit G 3 S
  rw [← hp.integral_comp' f, ← hp.integral_comp' (fun U ↦ ∫ x, f (put U x) ∂μS),
    integral_prod (fun p ↦ f (sliceSplit G 3 S p)) (cInt (hf.comp hc)),
    integral_prod (fun p ↦ ∫ x, f (put (sliceSplit G 3 S p) x) ∂μS) (cInt (ha.comp hc))]
  refine integral_congr_ae (Eventually.of_forall fun T ↦ ?_)
  simp only [put_split]
  have hi : Continuous (fun Y ↦ f (sliceSplit G 3 S (T, Y))) :=
    hf.comp (hc.comp (continuous_const.prodMk continuous_id'))
  exact integral_eq_integral_integral_update μS 0 hi.measurable (cInt hi)

end Overwrite

structure Window (d a b : ℝ) : Prop where
  lo : Real.exp (-d) * b ≤ a
  hi : a ≤ Real.exp d * b

theorem Window.up {d a b e : ℝ} (h : Window d a b) (hab : 0 ≤ b) (he : d ≤ e) :
    Window e a b :=
  ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg he)) hab).trans h.lo,
    h.hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hab)⟩

theorem Window.scale {d a b : ℝ} (h : Window d a b) {c : ℝ} (hc : 0 ≤ c) :
    Window d (c * a) (c * b) := by
  constructor
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.lo hc
  · rw [mul_left_comm (Real.exp d)]; exact mul_le_mul_of_nonneg_left h.hi hc

theorem Window.cancel {d a b c : ℝ} (h : Window d (c * a) (c * b)) (hc : 0 < c) :
    Window d a b := by
  obtain ⟨ha, hb⟩ := h
  rw [mul_left_comm] at ha
  rw [mul_left_comm (Real.exp d)] at hb
  exact ⟨le_of_mul_le_mul_left ha hc, le_of_mul_le_mul_left hb hc⟩

theorem Window.integrate {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {d : ℝ} (h : ∀ z, Window d (f z) (g z)) :
    Window d (∫ z, f z ∂μ) (∫ z, g z ∂μ) := by
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hg.const_mul _) hf (fun z ↦ (h z).lo)
  · rw [← integral_const_mul]
    exact integral_mono hf (hg.const_mul _) (fun z ↦ (h z).hi)

theorem Window.change {d e a b a' b' : ℝ} (h : Window d a b)
    (ha : a' ≤ a) (ha' : a ≤ Real.exp e * a') (hb : b' ≤ b) (hb' : b ≤ Real.exp e * b') :
    Window (d + e) a' b' := by
  constructor
  · apply le_of_mul_le_mul_left _ (Real.exp_pos e)
    rw [← mul_assoc, ← Real.exp_add, show e + -(d + e) = -d by ring]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans (h.lo.trans ha')
  · rw [Real.exp_add, mul_assoc]
    exact ha.trans (h.hi.trans (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le))

section Averages

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "N" => cons4 3 S
local notation "U4" => (Link4D N → G)
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "Ω" => linkHaar4D G N

def outside (H : U4 → ℝ) := ∀ U x, H (put U x) = H U

def average (f : U4 → ℝ) (U : U4) := ∫ x, f (put U x) ∂μS

theorem average_cont {f : U4 → ℝ} (hf : Continuous f) : Continuous (average f) :=
  continuous_integral_compact μS _ (hf.comp put_cont)

theorem average_fixed (f : U4 → ℝ) : outside (average f) := by
  intro U x
  unfold average
  simp_rw [put_twice]

theorem average_test {f H : U4 → ℝ} (hf : Continuous f)
    (hc : Continuous H) (he : outside H) :
    ∫ U, f U * H U ∂Ω = ∫ U, average f U * H U ∂Ω := by
  rw [integral_put (f := fun U ↦ f U * H U) (hf.mul hc)]
  unfold average
  simp_rw [show ∀ U x, H (put U x) = H U from he, integral_mul_const]

theorem compare {f g : U4 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ H : U4 → ℝ, Continuous H → (∀ U, 0 ≤ H U) → outside H →
      ∫ U, f U * H U ∂Ω ≤ ∫ U, g U * H U ∂Ω) (U : U4) :
    average f U ≤ average g U := by
  let H := fun V ↦ max (average f V - average g V) 0
  have ha := average_cont hf
  have hb := average_cont hg
  have hc : Continuous H := (ha.sub hb).max continuous_const
  have he : outside H := fun V x ↦ by unfold H; rw [average_fixed f V x, average_fixed g V x]
  have hs := h H hc (fun _ ↦ le_max_right _ _) he
  rw [average_test hf hc he, average_test hg hc he] at hs
  let W := fun V ↦ average f V * H V - average g V * H V
  have hw : Continuous W := (ha.mul hc).sub (hb.mul hc)
  have hi : ∫ V, W V ∂Ω ≤ 0 := by
    unfold W
    have hi₁ : Integrable (fun V ↦ average f V * H V) Ω := cInt (ha.mul hc)
    have hi₂ : Integrable (fun V ↦ average g V * H V) Ω := cInt (hb.mul hc)
    rw [integral_sub hi₁ hi₂]
    exact sub_nonpos.mpr hs
  have hn (V) : 0 ≤ W V := by
    unfold W H
    rw [← sub_mul]
    rcases le_total (average f V - average g V) 0 with h' | h'
    · rw [max_eq_right h', mul_zero]
    · exact mul_nonneg h' (le_max_right _ _)
  by_contra! h'
  have hz : W U ≠ 0 := by
    unfold W H
    rw [← sub_mul]
    exact (mul_pos (sub_pos.mpr h') ((sub_pos.mpr h').trans_le (le_max_left _ _))).ne'
  have : (Ω).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  exact hi.not_gt (integral_pos_of_integrable_nonneg_nonzero hw (cInt hw) hn hz)

end Averages

section Read

variable {S : Fin 3 → ℕ} {P : Type}
local notation "N" => cons4 3 S
local notation "U4" => (Link4D N → G)
local notation "X" => Config S
local notation "Y" => (P → G)
local notation "μS" => sliceHaar3D G S
local notation "σ" => Measure.pi (fun _ : P ↦ probHaar G)
local notation "Ω" => linkHaar4D G N
local notation "W" => (wilsonBoltzmann4D chi : ℝ → U4 → ℝ)

variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) P)

def Middle : Prop := ∀ p, ∀ r < D.len p, ∃ i, center i = wire (D.dir p) (D.base p) r

def sample (x : X) : Y := read D (put 1 x)

theorem sample_cont : Continuous (sample D) :=
  (read_cont D).comp (put_cont.comp (continuous_const.prodMk continuous_id'))

theorem read_put (hd : Middle D) (U : U4) (x : X) : read D (put U x) = sample D x := by
  funext p
  refine Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.path_congr
    (D.dir p) (D.base p) (D.len p) ?_
  intro r hr
  obtain ⟨i, hi⟩ := hd p r hr
  rw [← hi, put_center, put_center]

def PrivateLinks (F : X → Y → ℝ) : Prop :=
  Exterior D (fun U ↦ F (sliceAt (0 : ZMod 3) U))

def observed (F : X → Y → ℝ) (x : X) := F x (sample D x)

variable [Fintype P]

def washed (F : X → Y → ℝ) (x : X) := ∫ z, F x z ∂σ

omit [Fintype P] in
theorem observed_cont {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (observed D F) := hf.comp (continuous_id'.prodMk (sample_cont D))

variable [∀ i, NeZero (S i)]

theorem washed_cont {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (washed F) := continuous_integral_compact σ F hf

theorem exterior_test {t : ℝ} {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (hn : ∀ x z, 0 ≤ F x z) (he : PrivateLinks D F)
    {H : U4 → ℝ} (hc : Continuous H) (hh : ∀ U, 0 ≤ H U) (ho : outside H) :
    let d := (Fintype.card P : ℝ) * loss j
    let a := ∫ U, (W t U * F (sliceAt (0 : ZMod 3) U) (read D U)) * H U ∂Ω
    let b := ∫ U, (W t U * washed F (sliceAt (0 : ZMod 3) U)) * H U ∂Ω
    Real.exp (-d) * b ≤ a ∧ a ≤ Real.exp d * b := by
  intro d a b
  let B := fun (U : U4) z ↦ F (sliceAt (0 : ZMod 3) U) z * H U
  have hb : Continuous (Function.uncurry B) :=
    (hf.comp (((continuous_sliceAt _).comp continuous_fst).prodMk continuous_snd)).mul
      (hc.comp continuous_fst)
  have hm : Exterior D B := by
    intro p r hr U z
    funext v
    have hh' : H (Function.update U (wire (D.dir p) (D.base p) r) z) = H U := by
      obtain ⟨i, hi⟩ := hd p r hr
      rw [← hi, ← ho (Function.update U (center i) z) 1, put_ignore, ho]
    unfold B
    rw [hh']
    exact congrArg (fun x ↦ x * H U) (congrFun (he p r hr U z) v)
  have hN (i) : 2 ≤ N i := by
    cases i using Fin.cases with
    | zero => exact (by decide : 2 ≤ 3)
    | succ i => exact hS i
  have h := joint_estimate t D hN hj ht hl hb
    (fun U z ↦ mul_nonneg (hn _ _) (hh U)) hm
  have hp := wilsonPartition4D_pos G (continuous_charPlaq G R) t (cons4 3 S)
  change 0 < wilsonPartition4D G chi t (cons4 3 S) at hp
  unfold ymExpect4D at h
  simp only [B, integral_mul_const, ← mul_assoc] at h
  change Real.exp (-d) * (b / _) ≤ a / _ ∧ a / _ ≤ Real.exp d * (b / _) at h
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hp,
    div_le_div_iff_of_pos_right hp] at h
  exact h

end Read

section Conditional

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {P : Type} [Fintype P]

local notation "N" => cons4 3 S
local notation "U4" => (Link4D N → G)
local notation "X" => Config S
local notation "Y" => (P → G)
local notation "μS" => sliceHaar3D G S
local notation "W" => (wilsonBoltzmann4D chi : ℝ → U4 → ℝ)
local notation "Q" => (polyBoltzmann4D G R : ℝ → ℕ → U4 → ℝ)

def cut (w : U4 → ℝ) (U : U4) (f : X → ℝ) := ∫ x, w (put U x) * f x ∂μS

theorem cut_taylor {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) (U : U4)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    cut (Q t (4 * j)) U f ≤ factor t N * cut (W t) U f ∧
      factor t N * cut (W t) U f ≤ Real.exp (pad j N) * cut (Q t (4 * j)) U f := by
  have hu : Continuous (put U) := put_cont.comp (continuous_const.prodMk continuous_id')
  have hi : Integrable (fun x ↦ Q t (4 * j) (put U x) * f x) μS :=
    cInt (((continuous_polyBoltzmann4D G R t (4 * j)).comp hu).mul hf)
  have hi' : Integrable (fun x ↦ W t (put U x) * f x) μS :=
    cInt (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G R) t).comp hu).mul hf)
  unfold cut
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono hi (hi'.const_mul _) fun x ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pointwise_taylor hj ht _).1 (hn x)
  · refine integral_mono (hi'.const_mul _) (hi.const_mul _) fun x ↦ ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pointwise_taylor hj ht _).2 (hn x)

variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) P)

def charge (j : ℕ) (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (P : Type) [Fintype P] :=
  Fintype.card P * loss j + pad j (cons4 3 S)

theorem charge_nn (j : ℕ) : 0 ≤ charge j S P :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (loss_pos j).le) (pad_nn _ _)

theorem fixed_outside {t : ℝ} {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (hn : ∀ x z, 0 ≤ F x z) (he : PrivateLinks D F) (U : U4) :
    Window (Fintype.card P * loss j) (cut (W t) U (observed D F)) (cut (W t) U (washed F)) := by
  let d := (Fintype.card P : ℝ) * loss j
  let a := fun V : U4 ↦ W t V * F (sliceAt (0 : ZMod 3) V) (read D V)
  let b := fun V : U4 ↦ W t V * washed F (sliceAt (0 : ZMod 3) V)
  have hw : Continuous (W t) := continuous_wilsonBoltzmann4D G (continuous_charPlaq G R) t
  have ha : Continuous a := hw.mul (hf.comp ((continuous_sliceAt _).prodMk (read_cont D)))
  have hb : Continuous b := hw.mul ((washed_cont hf).comp (continuous_sliceAt _))
  have low : average (fun V ↦ Real.exp (-d) * b V) U ≤ average a U := by
    apply compare (f := fun V ↦ Real.exp (-d) * b V) (continuous_const.mul hb) ha
    intro H hc hh ho
    simp_rw [mul_assoc (Real.exp (-d)), integral_const_mul]
    exact (exterior_test D hj ht hS hd hl hf hn he hc hh ho).1
  have high : average a U ≤ average (fun V ↦ Real.exp d * b V) U := by
    apply compare (g := fun V ↦ Real.exp d * b V) ha (continuous_const.mul hb)
    intro H hc hh ho
    simp_rw [mul_assoc (Real.exp d), integral_const_mul]
    exact (exterior_test D hj ht hS hd hl hf hn he hc hh ho).2
  simp only [average, a, b, integral_const_mul, read_put D hd, put_slice] at low high
  exact ⟨low, high⟩

theorem poly_fixed_outside {t : ℝ} {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (hn : ∀ x z, 0 ≤ F x z) (he : PrivateLinks D F) (U : U4) :
    Window (charge j S P) (cut (Q t (4 * j)) U (observed D F))
      (cut (Q t (4 * j)) U (washed F)) := by
  have hm := (fixed_outside D hj ht hS hd hl hf hn he U).scale (factor_pos t N).le
  have ha := cut_taylor hj ht U (observed_cont D hf) (fun x ↦ hn _ _)
  have hb := cut_taylor hj ht U (washed_cont hf) (fun x ↦ integral_nonneg (hn x))
  exact hm.change ha.1 ha.2 hb.1 hb.2

end Conditional

section Raw

open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
  (sum_rawSliceFeat_mul sum_avg_mul_raw_eq_integral)
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D (mixed layer_average)
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D (Modes spatial_pos)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ)

local notation "N" => cons4 3 S
local notation "U4" => (Link4D N → G)
local notation "X" => Config S
local notation "Γ" => (Site3D S → G)
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S
local notation "Q" => (polyBoltzmann4D G R : ℝ → ℕ → U4 → ℝ)
local notation "φ" => rawSliceFeat G (M := S) R t (K := k)
local notation "LK" => layer S t k

def raw (x y : X) := ∑ i : Modes S k, φ i x * φ i y

theorem raw_cont : Continuous (Function.uncurry (raw (S := S) t k)) :=
  continuous_finsetSum _ (fun i _ ↦ ((continuous_rawSliceFeat G R t i).comp continuous_fst).mul
    ((continuous_rawSliceFeat G R t i).comp continuous_snd))

theorem raw_symm (x y : X) : raw t k x y = raw t k y x :=
  Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

theorem raw_positive (ht : 0 ≤ t) (x y : X) : 0 < raw t k x y := by
  unfold raw
  rw [sum_rawSliceFeat_mul G R ht]
  exact mul_pos (mul_pos (spatial_pos S t k ht x) (spatial_pos S t k ht y))
    (Finset.prod_pos (fun e _ ↦ zero_lt_one.trans_le (wPoly_bounds G R ht k _).1))

theorem raw_same (ht : 0 ≤ t) (g : Γ) (x y : X) :
    raw t k (gauge3D g x) (gauge3D g y) = raw t k x y := by
  unfold raw
  rw [sum_rawSliceFeat_mul G R ht, sum_rawSliceFeat_mul G R ht, halfSpat3D_gauge3D,
    halfSpat3D_gauge3D]
  apply congrArg (fun a ↦ halfSpat3D G R t k x * halfSpat3D G R t k y * a)
  refine Finset.prod_congr rfl (fun e _ ↦ ?_)
  have he : gauge3D g x e * (gauge3D g y e)⁻¹ = g e.1 * (x e * (y e)⁻¹) * (g e.1)⁻¹ := by
    unfold gauge3D
    group
  rw [he, wPoly_conj]

theorem raw_project (ht : 0 ≤ t) (x y : X) :
    LK x y = ∫ g, raw t k (gauge3D g x) y ∂νS := by
  have ha (z : X) : mixed S k t x z = ∫ g, raw t k (gauge3D g x) z ∂νS :=
    sum_avg_mul_raw_eq_integral G R t x z
  have he (g : Γ) : mixed S k t x (gauge3D g y) = mixed S k t x y := by
    rw [ha, ha, ← integral_mul_left_eq_self (fun h ↦ raw t k (gauge3D h x) (gauge3D g y)) g]
    simp_rw [gauge3D_mul, raw_same t k ht]
  rw [layer_average]
  simp_rw [he, integral_const, probReal_univ, one_smul]
  exact ha y

def ends (x z : X) : U4 :=
  sliceSplit G 3 S (1, fun i ↦ if i = 1 then x else z)

theorem circle (ht : 0 ≤ t) (x y z : X) :
    Q t k (put (ends x z) y) = raw t k z x * (raw t k x y * raw t k z y) := by
  unfold ends
  rw [put_split, polyBoltzmann_sliceSplit G R ht]
  let Y := Function.update (fun i : ZMod 3 ↦ if i = 1 then x else z) 0 y
  have he (i : ZMod 3) : gauge3D ((1 : ZMod 3 → Γ) i)⁻¹ (Y i) = Y i := by simp
  change (∏ i : ZMod 3, raw t k (Y (i + 1)) (gauge3D ((1 : ZMod 3 → Γ) i)⁻¹ (Y i))) = _
  simp_rw [he]
  have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have ha : Y 0 = y := Function.update_self _ _ _
  have hb : Y 1 = x := by simp [Y]
  have hc : Y 2 = z := by
    simp [Y, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  rw [hu, prod_insert (by decide), prod_insert (by decide), prod_singleton,
    zero_add, show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
    ha, hb, hc, raw_symm t k y z]
  ring

def bridge (M : X → X → ℝ) (x z : X) (f : X → ℝ) :=
  ∫ y, (M x y * M z y) * f y ∂μS

theorem raw_cut (ht : 0 ≤ t) (x z : X) (f : X → ℝ) :
    cut (Q t k) (ends x z) f = raw t k z x * bridge (raw t k) x z f := by
  unfold cut bridge
  simp_rw [circle t k ht, mul_assoc (raw t k z x), integral_const_mul]

end Raw

section Mixtures

variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
  [MeasurableSpace Z] [MeasurableSpace X] [BorelSpace Z] [BorelSpace X]
  [CompactSpace Z] [CompactSpace X] [SecondCountableTopology Z] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]

def test (w f : X → ℝ) := ∫ x, w x * f x ∂μ

theorem mix {w : Z → X → ℝ} (hw : Continuous (Function.uncurry w))
    {f : X → ℝ} (hf : Continuous f) :
    (∫ z, test μ (w z) f ∂ν) = test μ (fun x ↦ ∫ z, w z x ∂ν) f := by
  have hi : Integrable (Function.uncurry (fun z x ↦ w z x * f x)) (ν.prod μ) :=
    cInt (hw.mul (hf.comp continuous_snd))
  unfold test
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const]

theorem mix_window {w : Z → X → ℝ} (hw : Continuous (Function.uncurry w))
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) {d : ℝ}
    (h : ∀ z, Window d (test μ (w z) f) (test μ (w z) g)) :
    Window d (test μ (fun x ↦ ∫ z, w z x ∂ν) f) (test μ (fun x ↦ ∫ z, w z x ∂ν) g) := by
  rw [← mix μ ν hw hf, ← mix μ ν hw hg]
  have hi {u : X → ℝ} (hu : Continuous u) : Integrable (fun z ↦ test μ (w z) u) ν :=
    cInt (continuous_integral_compact μ _ (hw.mul (hu.comp continuous_snd)))
  exact Window.integrate (hi hf) (hi hg) h

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem Window.multiply {w : X → ℝ} {f g : X → ℝ} {d : ℝ}
    (h : Window d (test μ w f) (test μ w g)) {c : ℝ} (hc : 0 ≤ c) :
    Window d (test μ (fun x ↦ c * w x) f) (test μ (fun x ↦ c * w x) g) := by
  unfold test
  simp_rw [mul_assoc, integral_const_mul]
  exact h.scale hc

end Mixtures

section Projection

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "Γ" => (Site3D S → G)
local notation "μS" => sliceHaar3D G S
local notation "νS" => siteHaar3D G S

theorem project_one {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {f g z : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hz : Continuous z) {d : ℝ}
    (h : ∀ x, Window d (test μS (fun y ↦ raw t k x y * z y) f)
      (test μS (fun y ↦ raw t k x y * z y) g)) (x : X) :
    Window d (test μS (fun y ↦ layer S t k x y * z y) f)
      (test μS (fun y ↦ layer S t k x y * z y) g) := by
  let W := fun (a : Γ) (y : X) ↦ raw t k (gauge3D a x) y * z y
  have ha : Continuous (fun a : Γ ↦ gauge3D a x) :=
    continuous_pi fun e ↦ ((continuous_apply e.1).mul continuous_const).mul
      ((continuous_apply (shiftSite3D e.1 e.2)).inv)
  have hw : Continuous (Function.uncurry W) :=
    ((raw_cont t k).comp ((ha.comp continuous_fst).prodMk continuous_snd)).mul
      (hz.comp continuous_snd)
  have hm := mix_window μS νS hw hf hg (fun a ↦ h (gauge3D a x))
  simp only [W, integral_mul_const, ← raw_project t k ht] at hm
  exact hm

theorem project_both {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) {d : ℝ}
    (h : ∀ x z, Window d (bridge (raw t k) x z f) (bridge (raw t k) x z g)) (x z : X) :
    Window d (bridge (layer S t k) x z f) (bridge (layer S t k) x z g) := by
  have ha (a b : X) : Window d
      (test μS (fun y ↦ layer S t k a y * raw t k b y) f)
      (test μS (fun y ↦ layer S t k a y * raw t k b y) g) := by
    have hc : Continuous (raw t k b) := continuous_finsetSum _ (fun i _ ↦
      continuous_const.mul (continuous_rawSliceFeat G R t i))
    exact project_one ht k hf hg hc (fun u ↦ h u b) a
  refine project_one ht k hf hg (layer_cont S t k z) ?_ x
  intro b
  simp_rw [mul_comm (raw t k b _) (layer S t k z _)]
  exact ha z b

variable {P : Type} [Fintype P]
local notation "Y" => (P → G)
variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) P)

theorem bridge_window {t : ℝ} {j : ℕ} (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (hn : ∀ x z, 0 ≤ F x z) (he : PrivateLinks D F) (x z : X) :
    Window (charge j S P) (bridge (layer S t (4 * j)) x z (observed D F))
      (bridge (layer S t (4 * j)) x z (washed F)) := by
  have hp := (band_bound hj ht).1.le
  refine project_both hp (4 * j) (observed_cont D hf) (washed_cont hf) ?_ x z
  intro a b
  have hm := poly_fixed_outside D hj ht hS hd hl hf hn he (ends a b)
  rw [raw_cut t _ hp, raw_cut t _ hp] at hm
  exact hm.cancel (raw_positive t _ hp b a)

end Projection

section Prediction

open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
  (Modes vacuum vacuum_cont vacuum_pos vacuum_eigen transfer transition transition_mass
    transition_cont transition_pos relative relative_eigen relative_cont)
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (mean mean_cont stationary)
open Aperanton.TraceRung

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S

variable (t : ℝ) (k : ℕ) {b : Modes S k}
local notation "V" => vacuum S t k b
local notation "Λ" => gramTopEig G S R t k
local notation "E" => gramEig G S R t k
local notation "LK" => layer S t k
theorem layer_joint : Continuous (Function.uncurry LK) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h := continuous_avgSliceFeat G (M := S) R t (K := k) i
  exact (h.comp continuous_fst).mul (h.comp continuous_snd)

local notation "M" => mean S t k b
local notation "Trs" =>
  Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D.transfer S t k

theorem predict {f g : X → ℝ} {d : ℝ} (ht : 0 ≤ t) (hb : E b = Λ) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x z, Window d (bridge LK x z f) (bridge LK x z g)) (x : X) :
    Window d (M f x) (M g x) := by
  let W := fun z y ↦ V z * (LK x y * LK z y)
  have hw : Continuous (Function.uncurry W) :=
    ((vacuum_cont S t k b).comp continuous_fst).mul
      (((layer_cont S t k x).comp continuous_snd).mul (layer_joint S t k))
  have hz (z) : Window d (test μS (W z) f) (test μS (W z) g) :=
    Window.multiply μS (w := fun y ↦ LK x y * LK z y) (h x z) (vacuum_pos S t k ht hb z).le
  have hm := mix_window μS μS hw hf hg hz
  have he (y : X) : ∫ z, W z y ∂μS = (Λ * (Λ * V x)) * transition S t k b x y := by
    have hp := gramTopEig_pos G R ht S k
    have hx := vacuum_pos S t k ht hb x
    have hx' (z : X) : W z y = LK x y * (LK y z * V z) := by
      unfold W
      rw [layer_symm S t k z y]
      ring
    simp_rw [hx', integral_const_mul]
    change LK x y * Trs V y = _
    rw [vacuum_eigen S t k ht hb, transition]
    field_simp
  simp only [test, he, mul_assoc (Λ * (Λ * V x)), integral_const_mul] at hm
  have hp := gramTopEig_pos G R ht S k
  exact hm.cancel (mul_pos hp (mul_pos hp (vacuum_pos S t k ht hb x)))

theorem vacuum_window {f g : X → ℝ} {d : ℝ} (ht : 0 ≤ t) (hb : E b = Λ)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, Window d (M f x) (M g x)) :
    Window d (test μS (fun x ↦ V x ^ 2) f) (test μS (fun x ↦ V x ^ 2) g) := by
  unfold test
  rw [← stationary S t k ht hb hf, ← stationary S t k ht hb hg]
  have hm := ((vacuum_cont S t k b).pow 2)
  exact Window.integrate (cInt (hm.mul (mean_cont S t k ht hb hf)))
    (cInt (hm.mul (mean_cont S t k ht hb hg))) (fun x ↦ (h x).scale (sq_nonneg _))

end Prediction

section Signed

def contraction (d : ℝ) := (Real.exp (2 * d) - 1) / (Real.exp (2 * d) + 1)

theorem contraction_nn {d : ℝ} (hd : 0 ≤ d) : 0 ≤ contraction d :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) (by positivity)

theorem contraction_le {d : ℝ} (hd : 0 ≤ d) : contraction d ≤ 2 * d := by
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * d))) (Real.exp_pos (2 * d)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
  unfold contraction
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp, hd]

theorem window_signed {d a b m : ℝ} (hl : Window d (a + b) m) (hr : Window d (a - b) m) :
    |b| ≤ contraction d * a := by
  have h1 := (mul_le_mul_of_nonneg_left hl.lo (Real.exp_pos (2 * d)).le)
  have h2 := (mul_le_mul_of_nonneg_left hr.lo (Real.exp_pos (2 * d)).le)
  rw [← mul_assoc, ← Real.exp_add, show 2 * d + -d = d by ring] at h1 h2
  rw [contraction, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    linarith only [h2, hl.hi]
  · rw [abs_of_nonpos hb]
    linarith only [h1, hr.hi]

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {P : Type} [Fintype P]
local notation "X" => Config S
local notation "Y" => (P → G)
local notation "μS" => sliceHaar3D G S
local notation "σ" => Measure.pi (fun _ : P ↦ probHaar G)
variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) P)

def Centered (F : X → Y → ℝ) := ∀ x, washed F x = 0

theorem signed_test {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (he : PrivateLinks D F) (hc : Centered F) {d : ℝ} {w : X → ℝ} (hw : Continuous w)
    (h : ∀ T : X → Y → ℝ, Continuous (Function.uncurry T) → (∀ x z, 0 ≤ T x z) →
      PrivateLinks D T → Window d (test μS w (observed D T)) (test μS w (washed T))) :
    |test μS w (observed D F)| ≤ contraction d * test μS w (fun x ↦ |observed D F x|) := by
  let T := fun x z ↦ |F x z| + F x z
  let U := fun x z ↦ |F x z| - F x z
  have ht : Continuous (Function.uncurry T) := hf.abs.add hf
  have hu : Continuous (Function.uncurry U) := hf.abs.sub hf
  have het : PrivateLinks D T := by
    intro p r hr V g
    funext z
    have hx := congrFun (he p r hr V g) z
    unfold T
    exact congrArg (fun a : ℝ ↦ |a| + a) hx
  have heu : PrivateLinks D U := by
    intro p r hr V g
    funext z
    have hx := congrFun (he p r hr V g) z
    unfold U
    exact congrArg (fun a : ℝ ↦ |a| - a) hx
  have ha := h T ht (fun x z ↦ by unfold T; exact neg_le_iff_add_nonneg.mp (neg_le_abs _)) het
  have hb := h U hu (fun x z ↦ sub_nonneg.mpr (le_abs_self _)) heu
  have hm : washed T = washed U := by
    funext x
    have hi : Integrable (F x) σ := cInt (hf.comp (continuous_const.prodMk continuous_id'))
    have h0 : ∫ z, F x z ∂σ = 0 := hc x
    unfold washed T U
    rw [integral_add hi.abs hi, integral_sub hi.abs hi, h0, add_zero, sub_zero]
  have hi : Integrable (fun x ↦ w x * observed D F x) μS := cInt (hw.mul (observed_cont D hf))
  have hj : Integrable (fun x ↦ w x * |observed D F x|) μS :=
    cInt (hw.mul (observed_cont D hf).abs)
  have hl : test μS w (observed D T) = test μS w (fun x ↦ |observed D F x|) +
      test μS w (observed D F) := by
    simp only [test, observed, T, mul_add]
    exact integral_add hj hi
  have hr : test μS w (observed D U) = test μS w (fun x ↦ |observed D F x|) -
      test μS w (observed D F) := by
    simp only [test, observed, U, mul_sub]
    exact integral_sub hj hi
  rw [hl, hm] at ha
  rw [hr] at hb
  exact window_signed ha hb

end Signed

section Spectrum

open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
  (Modes vacuum vacuum_cont vacuum_pos wave wave_inner transition transition_mass
    transition_cont transition_pos relative relative_eigen relative_cont)
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D (mean mean_cont stationary)
open Aperanton.TraceRung

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {P : Type} [Fintype P]
local notation "X" => Config S
local notation "Y" => (P → G)
local notation "μS" => sliceHaar3D G S

variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) P)
variable {j : ℕ} {t : ℝ} {b : Modes S (4 * j)}

local notation "V" => vacuum S t (4 * j) b
local notation "Λ" => gramTopEig G S R t (4 * j)
local notation "E" => gramEig G S R t (4 * j)
local notation "LK" => layer S t (4 * j)
local notation "M" => mean S t (4 * j) b
local notation "T" => transition S t (4 * j) b

theorem transition_window (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hb : E b = Λ) {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (hn : ∀ x z, 0 ≤ F x z) (he : PrivateLinks D F) (x : X) :
    Window (charge j S P) (M (observed D F) x) (M (washed F) x) :=
  predict S t (4 * j) (band_bound hj ht).1.le hb (observed_cont D hf) (washed_cont hf)
    (bridge_window D hj ht hS hd hl hf hn he) x

theorem centered_prediction (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hb : E b = Λ) {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (he : PrivateLinks D F) (hc : Centered F) (x : X) :
    |M (observed D F) x| ≤ contraction (charge j S P) * M (fun y ↦ |observed D F y|) x :=
  signed_test D hf he hc (transition_cont S t (4 * j) b x) (fun _ h h' e ↦
    transition_window D hj ht hS hd hl hb h h' e x)

theorem centered_energy (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hb : E b = Λ) {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (he : PrivateLinks D F) (hc : Centered F) :
    let f := observed D F
    ∫ x, V x ^ 2 * (M f x) ^ 2 ∂μS ≤
      contraction (charge j S P) ^ 2 * ∫ x, V x ^ 2 * f x ^ 2 ∂μS := by
  intro f
  have hp := (band_bound hj ht).1.le
  have ho : Continuous f := observed_cont D hf
  have hu (x : X) : (M f x) ^ 2 ≤ contraction (charge j S P) ^ 2 *
      M (fun y ↦ f y ^ 2) x := by
    have hm := transition_cont S t (4 * j) b x
    have hh (y) := (transition_pos S t (4 * j) hp hb x y).le
    have hh' (y) : Triple (T x y) (T x y * |f y|) (T x y * f y ^ 2) 0 := by
      refine ⟨hh y, mul_nonneg (hh y) (abs_nonneg _), mul_nonneg (hh y) (sq_nonneg _), ?_⟩
      rw [Real.exp_zero, one_mul, mul_pow, sq_abs]
      exact le_of_eq (by ring)
    have hz := (Triple.average (μ := μS) hm (hm.mul ho.abs) (hm.mul (ho.pow 2)) hh').bound
    rw [Real.exp_zero, one_mul, transition_mass S t (4 * j) hp hb, one_mul] at hz
    have he' := pow_le_pow_left₀ (abs_nonneg _)
      (centered_prediction D hj ht hS hd hl hb hf he hc x) 2
    rw [sq_abs, mul_pow] at he'
    exact he'.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  have hi := (vacuum_cont S t (4 * j) b).pow 2
  have hi₁ : Integrable (fun x ↦ V x ^ 2 * (M f x) ^ 2) μS :=
    cInt (hi.mul ((mean_cont S t (4 * j) hp hb ho).pow 2))
  have hi₂ : Integrable (fun x ↦ V x ^ 2 * M (fun y ↦ f y ^ 2) x) μS :=
    cInt (hi.mul (mean_cont S t (4 * j) hp hb (ho.pow 2)))
  have hs := stationary S t (4 * j) hp hb (f := fun y ↦ f y ^ 2) (ho.pow 2)
  rw [← hs, ← integral_const_mul]
  refine integral_mono hi₁ (hi₂.const_mul _) fun x ↦ ?_
  rw [mul_left_comm (contraction _ ^ 2)]
  exact mul_le_mul_of_nonneg_left (hu x) (sq_nonneg _)

theorem centered_eigenvalue (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p)
    (hb : E b = Λ) {F : X → Y → ℝ} (hf : Continuous (Function.uncurry F))
    (he : PrivateLinks D F) (hc : Centered F) (i : Modes S (4 * j))
    (hm : relative S t (4 * j) b i = observed D F) :
    E i / Λ ≤ contraction (charge j S P) := by
  have hp := (band_bound hj ht).1.le
  let f := relative S t (4 * j) b i
  have hv : (∫ x, V x ^ 2 * f x ^ 2 ∂μS) = E i := by
    have ha (x : X) : V x ^ 2 * f x ^ 2 = wave S t (4 * j) i x * wave S t (4 * j) i x := by
      unfold f relative
      rw [← mul_pow, mul_div_cancel₀ _ (vacuum_pos S t (4 * j) hp hb x).ne', sq]
    simp_rw [ha]
    simpa only [ite_true] using wave_inner S t (4 * j) i i
  have hs := centered_energy D hj ht hS hd hl hb hf he hc
  dsimp only at hs
  rw [← hm] at hs
  have heig (x) : V x ^ 2 * (M f x) ^ 2 = (E i / Λ) ^ 2 * (V x ^ 2 * f x ^ 2) := by
    have h : M f x = E i / Λ * f x := relative_eigen S t (4 * j) hp hb i x
    rw [h, mul_pow, mul_left_comm]
  change (∫ x, V x ^ 2 * (M f x) ^ 2 ∂μS) ≤
    contraction (charge j S P) ^ 2 * ∫ x, V x ^ 2 * f x ^ 2 ∂μS at hs
  simp_rw [heig, integral_const_mul, hv] at hs
  have hn := contraction_nn (charge_nn (S := S) (P := P) j)
  by_cases hi : 0 < E i
  · exact le_of_sq_le_sq (le_of_mul_le_mul_right hs hi) hn
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi)
      (gramTopEig_pos G R hp S (4 * j)).le).trans hn

end Spectrum

section Tiles

open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D (iterShiftSite)
open Aperanton.PrescribingStraightHolonomiesInTheWilsonComparison4D
  (Starts tiled first first_inj)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D (space)

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)]
local notation "N" => cons4 3 S

abbrev Slots (d : ℕ) := {p : Starts N (fun _ ↦ d) // p.val.2 ≠ 0 ∧ p.val.1 0 = 0}

def tiles (d : ℕ) :
    Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle N (Slots S d) where
  dir p := p.val.val.2
  base p := p.val.val.1
  len _ := d
  short p := (tiled N (fun _ ↦ d)).short p.val
  separate p q h := (tiled N (fun _ ↦ d)).separate p.val q.val
    (fun he ↦ h (Subtype.ext he))

omit [∀ i, NeZero (S i)] in
theorem in_middle (e : Link4D N) (ht : e.2 ≠ 0) (hz : e.1 0 = 0) :
    ∃ i, center i = e := by
  obtain ⟨(⟨t, x⟩|⟨t, i⟩), rfl⟩ := (linkSplitEquiv 3 S).surjective e
  · exact (ht rfl).elim
  · change consSite4D t i.1 0 = 0 at hz
    rw [consSite4D_zero] at hz
    subst t
    exact ⟨i, rfl⟩

theorem tiles_middle (d : ℕ) : Middle (tiles S d) := by
  intro p r _
  refine in_middle S _ p.property.1 ?_
  change iterShiftSite p.val.val.2 r p.val.val.1 0 = 0
  rw [Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D.iterShiftSite_of_ne
    p.property.1.symm]
  exact p.property.2

variable {P : Type} [Fintype P]

theorem volume_charge (D :
    Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle N P)
    (hl : ∀ p, 0 < D.len p) (j : ℕ) :
    charge j S P ≤ (∏ i, (S i : ℝ)) * (12 * loss j + 18 * localError j) := by
  have hp : (Fintype.card P : ℝ) ≤ Fintype.card (Link4D N) := by
    exact_mod_cast Fintype.card_le_of_injective (first D) (first_inj D hl)
  unfold charge pad
  refine (add_le_add (mul_le_mul_of_nonneg_right hp (loss_pos j).le) le_rfl).trans_eq ?_
  rw [card_link4D, card_plaquette4D, Fin.prod_univ_succ]
  simp only [cons4_zero, cons4_succ]
  push_cast
  ring

def price (B j : ℕ) := 264 * (B : ℝ) ^ 3 * Real.exp (j * (-1 : ℝ))

theorem price_summable (B : ℕ) : Summable (price B) :=
  (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1 : ℝ) < 0)).mul_left _

theorem at_scale (B : ℕ) [NeZero B] (j : ℕ)
    (D : Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
      (cons4 3 (space (2 ^ j * B))) P) (hl : ∀ p, 0 < D.len p) :
    charge j (space (2 ^ j * B)) P ≤ price B j := by
  have he : loss j ≤ 2 * Real.exp (j * (-1 : ℝ) - 3 * j * Real.log 2) := by
    unfold loss
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]
  have hp : localError j ≤ Real.exp (j * (-1 : ℝ) - 3 * j * Real.log 2) / 2 := by
    unfold localError
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]
  apply (volume_charge _ D hl j).trans
  have hr := add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 12))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 18))
  have hf : 0 ≤ ∏ i, (space (2 ^ j * B) i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left hr hf).trans_eq ?_
  simp only [space, prod_const, card_univ, Fintype.card_fin, price]
  have h₃ (x : ℝ) : Real.exp (3 * x) = Real.exp x ^ 3 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul x 3
  rw [Real.exp_sub, mul_assoc (3 : ℝ), h₃, Real.exp_nat_mul (Real.log 2) j,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast
  field_simp
  ring

end Tiles

end Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
