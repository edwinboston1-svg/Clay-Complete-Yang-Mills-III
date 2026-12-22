/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D
import Aperanton.LinkForceSchwingerDyson4D

/-!
# Simultaneous electric current bounds on the periodic Wilson lattice

The two temporal plaquettes adjacent to each spatial bond give a single
signed electric field at that bond. Test these fields at all bonds and
times at once. Their directions may depend on the temporal links and on
the spatial bonds of their own time slice. Opposite rotations on the two
occurrences of the slice add the two electric currents and cancel the
linear spatial action. The remaining cost is quadratic in the test
coefficients, with no diameter or path length in it.
-/

namespace Aperanton.SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D


open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.LayerBlockSplit4D
open Aperanton.LayerReflectionForm4D Aperanton.BondMoveDecimation4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
  (turn plaq_close path_price pathCost distanceSq)
open Aperanton.OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "π₂" => Real.pi / 2
local notation "C₀" => frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)

def spin (h : G) (t : ℝ) := h * su2DiagRot t * h⁻¹

theorem spin_neg (h : G) (t : ℝ) : (spin h t)⁻¹ = spin h (-t) := by
  simp [spin, su2DiagRot_inv, mul_assoc]

theorem spin_conj (g h : G) (t : ℝ) : g * spin h t * g⁻¹ = spin (g * h) t := by
  simp [spin, mul_assoc]

theorem spin_cont (t : ℝ) : Continuous (fun h ↦ spin h t) :=
  (continuous_id.mul continuous_const).mul continuous_id.inv

theorem trace_spin (h P : G) (t : ℝ) :
    chi (spin h t * P) =
      Real.cos t * chi P + Real.sin t * chi (spin h π₂ * P) := by
  simpa only [spin,mul_assoc,mul_inv_cancel_left] using
    su2_charPlaq_rot h (h⁻¹ * P) t

theorem spin_turn (h : G) (t : ℝ) : turn (spin h t) ^ 2 ≤ 2 * t ^ 2 := by
  have ht : chi (spin h t) = 2 * Real.cos t := by
    unfold spin chi
    rw [charPlaq_conj G su2FundRep, ← mul_one (su2DiagRot t), su2_charPlaq_diagRot_mul,
      Aperanton.SU2HotWitness.charPlaq_eq]
    norm_num
    ring
  have ha := re_trace_rho_sub_one su2FundRep (spin h t)
  rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one] at ha
  norm_num only [Fintype.card_fin, Complex.natCast_re, Nat.cast_ofNat] at ha
  change chi (spin h t) - 2 = -(1/2 * turn (spin h t) ^ 2) at ha
  linarith only [ha,ht,Real.one_sub_sq_div_two_le_cos (x := t)]

theorem signed_trace (u : G) : |chi u| ≤ 2 := by
  simpa using abs_charPlaq_le_dim G su2FundRep u

theorem sine_error (t : ℝ) : |Real.sin t - t| ≤ 2 * t ^ 2 := by
  rcases le_total |t| 1 with h|h
  · have h₃ := pow_le_pow_of_le_one (abs_nonneg t) h (show 2 ≤ 3 by decide)
    have h₅ := pow_le_pow_of_le_one (abs_nonneg t) h (show 2 ≤ 5 by decide)
    rw [sq_abs,← abs_pow] at h₃
    rw [sq_abs] at h₅
    apply abs_le.mpr
    constructor <;> linarith only [h₅,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
      (abs_le.mp (Real.sin_bound h)).1,(abs_le.mp (Real.sin_bound h)).2,sq_nonneg t]
  · refine (abs_sub _ _).trans ((add_le_add_left Real.abs_sin_le_abs _).trans ?_)
    nlinarith [sq_abs t]

theorem linear_spin (h P : G) (t : ℝ) :
    chi P + t * chi (spin h π₂ * P) ≤ chi (spin h t * P) + 5 * t ^ 2 := by
  have hc : |Real.cos t - 1| ≤ t ^ 2 / 2 := abs_le.mpr
    ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)],
      by linarith [Real.cos_le_one t,sq_nonneg t]⟩
  have h₁ := mul_le_mul hc (signed_trace P) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (sine_error t) (signed_trace (spin h π₂ * P))
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁ h₂
  rw [trace_spin h P t]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1]

theorem change_spin (h P : G) (t : ℝ) :
    |chi (spin h t * P) - chi P| ≤ 4 * |t| := by
  have hc : |Real.cos t - 1| ≤ |t| := by simpa using Real.abs_cos_sub_cos_le t 0
  have h₁ := mul_le_mul hc (signed_trace P) (abs_nonneg _) (abs_nonneg _)
  have h₂ := mul_le_mul (Real.abs_sin_le_abs (x := t)) (signed_trace (spin h π₂ * P))
    (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul] at h₁ h₂
  rw [trace_spin,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-- Both insertions act on one and the same temporal plaquette. -/
theorem electric (h k P : G) (a b : ℝ) :
    chi P + (a * chi (spin h π₂ * P) + b * chi (spin k π₂ * P)) ≤
      chi (spin k b * P * spin h a) + 7 * (a ^ 2 + b ^ 2) := by
  have hm : |chi (spin h π₂ * (spin k b * P)) - chi (spin h π₂ * P)| ≤
      4 * |b| := by
    rw [show spin h π₂ * (spin k b * P) =
      spin (spin h π₂ * k) b * (spin h π₂ * P) by rw [← spin_conj]; group]
    exact change_spin _ _ _
  have he := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
  rw [← abs_mul] at he
  have hu : |a| * (4 * |b|) ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b]
  rw [show chi (spin k b * P * spin h a) = chi (spin h a * (spin k b * P)) from
    su2_charPlaq_comm _ _]
  linarith only [linear_spin k P b,linear_spin h (spin k b * P) a,(abs_le.mp he).1,hu]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {L n : ℕ} [NeZero L]
local notation "E" => Link3D M
local notation "X" => (Link3D M → G)
local notation "Y" => (Site3D M → G)
local notation "T" => ZMod L
local notation "Nx" => cons4 L M
local notation "Ω" => (Link4D Nx → G)
local notation "μₛ" => sliceHaar3D G M

def square (a : E → ℝ) := ∑ e, a e ^ 2

def rotated (h : X) (a : E → ℝ) (x : X) : X := fun e ↦ spin (h e) (a e) * x e

def potential (x : X) := ∑ p, chi (plaquetteHolonomy3D x p)

def positive (x h : X) (a : E → ℝ) : X := fun e ↦ spin ((x e)⁻¹ * h e) (a e)

omit [∀ a, NeZero (M a)] in
theorem rotated_right (x h : X) (a : E → ℝ) :
    rotated h a x = x * positive x h a ∧ rotated h (-a) x = x * (positive x h a)⁻¹ := by
  constructor
  · funext e
    simp only [rotated,positive,Pi.mul_apply,← spin_conj]
    group
  · funext e
    simp only [rotated,positive,Pi.mul_apply,Pi.inv_apply,Pi.neg_apply,spin,
      ← su2DiagRot_inv]
    group

theorem spatial (x h : X) (a : E → ℝ) :
    2 * potential x ≤ potential (rotated h a x) + potential (rotated h (-a) x) +
      32 * C₀ * square a := by
  let u := positive x h a
  have hu : distanceSq u ≤ 2 * square a := by
    unfold square distanceSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ spin_turn ((x e)⁻¹ * h e) (a e)
  have ha : 2 * potential x ≤ potential (x * u) + potential (x * u⁻¹) +
      C₀ * ∑ p, pathCost u p ^ 2 := by
    unfold potential
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hp := (abs_le.mp (pairClose_charPlaq su2FundRep (plaq_close x u p)).2).1
    unfold chi
    linarith only [hp]
  have he := (path_price u).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  rw [(rotated_right x h a).1,(rotated_right x h a).2]
  change _ ≤ potential (x * u) + potential (x * u⁻¹) + _
  linarith only [ha,mul_le_mul_of_nonneg_left he (frobNorm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ))]

def plaquette (g : Y) (x y : X) (e : E) :=
  g e.1 * y e * (g (shiftSite3D e.1 e.2))⁻¹ * (x e)⁻¹

def kinetic (g : Y) (x y : X) := ∑ e, chi (plaquette g x y e)

def component (h P : G) := chi (spin h π₂ * P)

def insertion (g : Y) (x y h k : X) (a b : E → ℝ) :=
  ∑ e, (a e * component (h e) (plaquette g x y e) +
    b e * component (g e.1 * k e) (plaquette g x y e))

theorem temporal (g : Y) (x y h k : X) (a b : E → ℝ) :
    kinetic g x y + insertion g x y h k a b ≤
      kinetic g (rotated h (-a) x) (rotated k b y) + 7 * (square a + square b) := by
  unfold kinetic insertion square component
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have he : plaquette g (rotated h (-a) x) (rotated k b y) e =
      spin (g e.1 * k e) (b e) * plaquette g x y e * spin (h e) (a e) := by
    simp only [plaquette,rotated,Pi.neg_apply,mul_inv_rev,spin_neg,neg_neg,← spin_conj]
    group
  rw [he]
  exact electric _ _ _ _ _

def power (a : T → E → ℝ) := ∑ t, square (a t)

def current (g : T → Y) (x h : T → X) (a : T → E → ℝ) :=
  ∑ t, insertion (g t) (x t) (x (t+1)) (h t) (h (t+1)) (a t) (a (t+1))

def action (g : T → Y) (x y : T → X) :=
  ∑ t, (kinetic (g t) (x t) (y (t+1)) + (potential (x t) + potential (y t)) / 2)

def product (β : ℝ) (g : T → Y) (x y : T → X) :=
  ∏ t, bond β (g t) (x t) (y (t+1))

theorem rotate_time (f : T → ℝ) : ∑ t, f (t+1) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl

theorem action_eq (g : T → Y) (x y : T → X) :
    action g x y =
      ∑ t, (kinetic (g t) (x t) (y (t+1)) +
        (potential (x t) + potential (y (t+1))) / 2) := by
  unfold action
  simp only [Finset.sum_add_distrib,← Finset.sum_div]
  rw [rotate_time (fun t ↦ potential (y t))]

theorem product_eq (β : ℝ) (g : T → Y) (x y : T → X) :
    product β g x y = Real.exp (β * action g x y) := by
  rw [action_eq,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  unfold bond tempW spatW wilsonP
  simp only [← Real.exp_sum,← Finset.mul_sum,← Real.exp_half,← Real.exp_add]
  unfold kinetic potential plaquette
  congr 1
  ring

def perturbed (x h : T → X) (a : T → E → ℝ) : T → X :=
  fun t ↦ rotated (h t) (a t) (x t)

def cost := 14 + 16 * C₀

theorem cost_pos : 0 < cost := by
  unfold cost
  have hc := frobNorm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)
  linarith

theorem action_shift (g : T → Y) (x h : T → X) (a : T → E → ℝ) :
    action g x x + current g x h a ≤
      action g (perturbed x h (-a)) (perturbed x h a) + cost * power a := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
    temporal (g t) (x t) (x (t+1)) (h t) (h (t+1)) (a t) (a (t+1))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ spatial (x t) (h t) (a t)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he hs
  rw [rotate_time (fun t ↦ square (a t))] at he
  unfold action current cost power perturbed
  simp only [Pi.neg_apply,Finset.sum_add_distrib,← Finset.sum_div]
  linarith only [he,hs]

theorem power_scale (a : T → E → ℝ) (r : ℝ) :
    power (r • a) = r ^ 2 * power a := by
  unfold power square
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem current_scale (g : T → Y) (x h : T → X) (a : T → E → ℝ) (r : ℝ) :
    current g x h (r • a) = r * current g x h a := by
  unfold current insertion
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,mul_add]

theorem tilt {β : ℝ} (hb : 0 < β) (g : T → Y) (x h : T → X)
    (a : T → E → ℝ) (r : ℝ) :
    density β g x * Real.exp (r * current g x h a) ≤
      Real.exp (cost * r ^ 2 * power a / β) *
        product β g (perturbed x h (-((r / β) • a))) (perturbed x h ((r / β) • a)) := by
  have he := action_shift g x h ((r / β) • a)
  rw [power_scale,current_scale] at he
  change product β g x x * _ ≤ _
  rw [product_eq,product_eq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left he hb.le
  have hr : β * (r / β) = r := by field_simp
  rw [mul_add,← mul_assoc β (r / β),hr,mul_add β (action _ _ _)] at ht
  exact ht.trans_eq (by field_simp; ring)

/-! ## Directions read from the field -/

abbrev Frames (L : ℕ) (M : Fin 3 → ℕ) :=
  ZMod L → (ZMod L → Site3D M → G) → (Link3D M → G) → (Link3D M → G)

def evaluate (H : Frames L M) (g : T → Y) (x : T → X) : T → X :=
  fun t ↦ H t g (x t)

def testField (H : Frames L M) (a : T → E → ℝ) (g : T → Y) (x : T → X) :=
  current g x (evaluate H g x) a

def readout (H : Frames L M) (a : T → E → ℝ) (U : Ω) :=
  testField H a (fun t ↦ timeAt t U) (fun t ↦ sliceAt t U)

theorem readout_split (H : Frames L M) (a : T → E → ℝ) (g : T → Y) (x : T → X) :
    readout H a (sliceSplit G L M (g,x)) = testField H a g x := by
  have ht : (fun t : T ↦ timeAt t (sliceSplit G L M (g,x))) = g :=
    funext fun t ↦ funext fun p ↦ sliceSplit_zero G L M g x t p
  unfold readout
  simp only [ht,sliceAt_sliceSplit]

theorem contField {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    (a : T → E → ℝ) : Continuous (Function.uncurry (testField H a)) := by
  let Z := (T → Y) × (T → X)
  have hG (t : T) (p : Site3D M) : Continuous (fun z : Z ↦ z.1 t p) :=
    (continuous_apply p).comp ((continuous_apply t).comp continuous_fst)
  have hX (t : T) (e : E) : Continuous (fun z : Z ↦ z.2 t e) :=
    (continuous_apply e).comp ((continuous_apply t).comp continuous_snd)
  have hh (t : T) (e : E) : Continuous (fun z : Z ↦ H t z.1 (z.2 t) e) :=
    (continuous_apply e).comp ((hc t).comp
      (continuous_fst.prodMk ((continuous_apply t).comp continuous_snd)))
  have hp (t : T) (e : E) : Continuous (fun z : Z ↦ plaquette (z.1 t) (z.2 t)
      (z.2 (t+1)) e) :=
    (((hG _ _).mul (hX _ _)).mul (hG _ _).inv).mul (hX _ _).inv
  have hχ : Continuous chi := continuous_charPlaq G su2FundRep
  refine continuous_finsetSum _ fun t _ ↦ continuous_finsetSum _ fun e _ ↦ ?_
  exact (continuous_const.mul (hχ.comp (((spin_cont π₂).comp (hh t e)).mul (hp t e)))).add
    (continuous_const.mul (hχ.comp (((spin_cont π₂).comp ((hG t e.1).mul (hh (t+1) e))).mul
      (hp t e))))

theorem contReadout {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    (a : T → E → ℝ) : Continuous (readout H a) :=
  by
    have h₁ : Continuous (fun U : Ω ↦ fun t : T ↦ timeAt t U) :=
      continuous_pi fun t ↦ continuous_pi fun p ↦ continuous_apply _
    have h₂ : Continuous (fun U : Ω ↦ fun t : T ↦ sliceAt t U) :=
      continuous_pi fun t ↦ continuous_sliceAt t
    have h := (contField hc a).comp (h₁.prodMk h₂)
    simp only [Function.comp_def,Function.uncurry] at h
    exact h

def motion (H : Frames L M) (g : T → Y) (a : T → E → ℝ) (t : T) (x : X) :=
  rotated (H t g x) (a t) x

def Preserves (H : Frames L M) : Prop :=
  ∀ (g : T → Y) (a : T → E → ℝ) (t : T), MeasurePreserving (motion H g a t) μₛ μₛ

omit [∀ a, NeZero (M a)] [NeZero L] in
theorem contMotion {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    (g : T → Y) (a : T → E → ℝ) (t : T) : Continuous (motion H g a t) :=
  continuous_pi fun e ↦ ((spin_cont _).comp ((continuous_apply e).comp
    ((hc t).comp (continuous_const.prodMk continuous_id)))).mul (continuous_apply e)

private lemma cInt {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z]
    [CompactSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {f : Z → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {β : ℝ} {k b : ℕ}

theorem frozen_laplace (hl : L = 2 * n) (hn : 0 < n) (hN : ∀ i, 2 ≤ Nx i)
    (hb : 0 < β) (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t))) (hp : Preserves H)
    (a : T → E → ℝ) (r : ℝ) (g : T → Y) :
    (∫ x, density β g x * Real.exp (r * testField H a g x) ∂spatialLaw L M) ≤
      Real.exp (cost * r ^ 2 * power a / β) *
        (factor M b * wilsonPartition4D G chi β Nx) := by
  let v := (r / β) • a
  let m := motion H g
  let q (x : T → X) := product β g (fun t ↦ m (-v) t (x t)) (fun t ↦ m v t (x t))
  have hq : Continuous q := continuous_finsetProd _ fun t _ ↦
    bond_cont β continuous_const ((contMotion hc g (-v) t).comp (continuous_apply _))
      ((contMotion hc g v (t+1)).comp (continuous_apply _))
  have he : (∫ x, q x ∂spatialLaw L M) ≤ factor M b * wilsonPartition4D G chi β Nx :=
    motion_bound hl hn hN hb.le hk hd g (contMotion hc g (-v)) (contMotion hc g v)
      (hp g (-v)) (hp g v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← integral_const_mul]
  have hi : Continuous (fun x : T → X ↦ (g,x)) := continuous_const.prodMk continuous_id
  have hc₁ : Continuous (fun x ↦ density β g x * Real.exp (r * testField H a g x)) :=
    by
      have h₁ : Continuous (fun x : T → X ↦ density β g x) :=
        continuous_finsetProd _ fun t _ ↦
          bond_cont β continuous_const (continuous_apply _) (continuous_apply _)
      have h₂ := (contField hc a).comp hi
      simp only [Function.comp_def,Function.uncurry] at h₂
      exact h₁.mul (Real.continuous_exp.comp (continuous_const.mul h₂))
  exact integral_mono (cInt hc₁) ((cInt hq).const_mul _)
    (fun x ↦ tilt hb g x (evaluate H g x) a r)

theorem laplace (hl : L = 2 * n) (hn : 0 < n) (hN : ∀ i, 2 ≤ Nx i)
    (hb : 0 < β) (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t))) (hp : Preserves H)
    (a : T → E → ℝ) (r : ℝ) :
    ymExpect4D G chi β Nx (fun U ↦ Real.exp (r * readout H a U)) ≤
      Real.exp (cost * r ^ 2 * power a / β) * factor M b := by
  have hχ : Continuous chi := continuous_charPlaq G su2FundRep
  unfold ymExpect4D
  rw [div_le_iff₀ (wilsonPartition4D_pos G hχ β Nx),mul_assoc,
    OppositeMotionsOnEverySpatialSliceOfTheWilsonCircle4D.split β
      (fun U ↦ Real.exp (r * readout H a U))
      (Real.continuous_exp.comp (continuous_const.mul (contReadout hc a)))]
  simp only [readout_split]
  have hf : Continuous (fun g ↦ ∫ x, density β g x * Real.exp (r * testField H a g x)
      ∂spatialLaw L M) :=
    continuous_integral_compact (spatialLaw L M)
      (fun g x ↦ density β g x * Real.exp (r * testField H a g x)) ((density_cont β).mul
      (Real.continuous_exp.comp (continuous_const.mul (contField hc a))))
  exact (integral_mono (cInt hf) (integrable_const _)
    (frozen_laplace hl hn hN hb hk hd hc hp a r)).trans_eq (by
      rw [integral_const,probReal_univ,one_smul])

/-! ## Directions depending on earlier bonds in any ordering -/

open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)

section Ordered

variable {I : Type} [Fintype I]

private theorem triangular (u : (I → G) → I → G) (hu : Continuous u)
    (d : I → ℕ) (hd : ∀ x y i, (∀ j, d j < d i → x j = y j) → u x i = u y i) :
    MeasurePreserving (fun x i ↦ u x i * x i) (Measure.pi fun _ : I ↦ probHaar G)
      (Measure.pi fun _ : I ↦ probHaar G) := by
  classical
  let f (s : Finset I) (x : I → G) (i : I) := if i ∈ s then u x i * x i else x i
  have hf (s : Finset I) : Continuous (f s) := by
    refine continuous_pi fun i ↦ ?_
    by_cases he : i ∈ s
    · simp only [f,ite_eq_left he]
      exact ((continuous_apply i).comp hu).mul (continuous_apply i)
    · simp only [f,ite_eq_right he]
      exact continuous_apply i
  let ν := Measure.pi fun _ : I ↦ probHaar G
  suffices ∀ s, MeasurePreserving (f s) ν ν by
    simpa only [f,Finset.mem_univ,ite_true] using this Finset.univ
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · have he : f ∅ = id := by funext x i; simp [f]
      rw [he]
      exact MeasurePreserving.id ν
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s d hs
    have hm := ih (s.erase i) (Finset.erase_ssubset hi)
    refine ⟨(hf s).measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_⟩
    have he : (∫ x, F (f (s.erase i) x) ∂ν) = ∫ x, F x ∂ν := by
      rw [← integral_map hm.measurable.aemeasurable F.continuous.aestronglyMeasurable,hm.map_eq]
    rw [integral_map (hf s).measurable.aemeasurable F.continuous.aestronglyMeasurable,← he]
    have h (S : Finset I) := integral_eq_integral_integral_update (probHaar G) i
      (H := fun x ↦ F (f S x)) (F.continuous.comp (hf S)).measurable
      (cInt (F.continuous.comp (hf S)))
    unfold ν
    rw [h s,h (s.erase i)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hfix (z : G) (j : I) (hj : j ∈ s) :
        u (Function.update x i z) j = u x j := by
      apply hd
      intro k hk
      exact Function.update_of_ne (fun hk' ↦ (hk.trans_le (hmax j hj)).ne (congrArg d hk')) _ _
    have hchange (z : G) : f s (Function.update x i z) =
        f (s.erase i) (Function.update x i (u x i * z)) := by
      funext j
      by_cases e : j = i
      · subst j
        simp [f,hi,hfix z i hi]
      · by_cases hj : j ∈ s
        · simp [f,e,hj,hfix _ j hj]
        · simp [f,hj,Function.update_of_ne e]
    simp_rw [hchange]
    exact integral_mul_left_eq_self (fun z ↦ F (f (s.erase i) (Function.update x i z))) (u x i)

end Ordered

def Earlier (H : Frames L M) (d : T → E → ℕ) : Prop :=
  ∀ t g x y i, (∀ j, d t j < d t i → x j = y j) → H t g x i = H t g y i

omit [NeZero L] in
theorem preserves_of_earlier {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E → ℕ} (hd : Earlier H d) : Preserves H := by
  intro g a t
  let f (x : X) (e : E) := spin (H t g x e) (a t e)
  have hf : Continuous f := continuous_pi fun e ↦ (spin_cont _).comp
    ((continuous_apply e).comp ((hc t).comp (continuous_const.prodMk continuous_id)))
  exact triangular f hf (d t) fun x y i h ↦ congrArg (fun v ↦ spin v (a t i)) (hd t g x y i h)

theorem ordered_laplace (hl : L = 2 * n) (hn : 0 < n) (hN : ∀ i, 2 ≤ Nx i)
    (hb : 0 < β) (hk : 768 * β ≤ (2 : ℝ) ^ k) (hd : 2 ^ (k + b) ≤ L)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E → ℕ} (he : Earlier H d) (a : T → E → ℝ) (r : ℝ) :
    ymExpect4D G chi β Nx (fun U ↦ Real.exp (r * readout H a U)) ≤
      Real.exp (cost * r ^ 2 * power a / β) * factor M b :=
  laplace hl hn hN hb hk hd hc (preserves_of_earlier hc he) a r

/-! ## A single constant for the full periodic box -/

theorem count_budget (j : ℕ) (hj : 30 ≤ j) :
    12288 * (j + 1) ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith only [ih,Nat.mul_le_mul hj hj]

theorem choose_scales (j L : ℕ) (hj : 30 ≤ j) (hl : 2 ^ j ≤ L)
    (ht : β ≤ j + 1) : ∃ k b : ℕ, 768 * β ≤ (2 : ℝ) ^ k ∧
      2 ^ (k + b) ≤ L ∧ 8 * (j + 1) ≤ 2 ^ b := by
  let k := Nat.log 2 (1536 * (j + 1))
  have hk : 2 ^ k ≤ 1536 * (j + 1) := Nat.pow_log_le_self _ (by omega)
  have hk' : 1536 * (j + 1) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hk'
  have ht' : 768 * ((j : ℝ) + 1) ≤ 2 ^ k := by
    exact_mod_cast (show 768 * (j + 1) ≤ 2 ^ k by omega)
  have hp : 2 ^ k * (8 * (j + 1)) ≤ 2 ^ j := by
    calc
      _ ≤ 1536 * (j + 1) * (8 * (j + 1)) := Nat.mul_le_mul_right _ hk
      _ = 12288 * (j + 1) ^ 2 := by ring
      _ ≤ _ := count_budget j hj
  have hkj : k ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 8 * (j + 1))).trans hp)
  obtain ⟨b, he⟩ := Nat.exists_eq_add_of_le hkj
  have hp' : 2 ^ k * (8 * (j + 1)) ≤ 2 ^ k * 2 ^ b := by
    rw [← pow_add,← he]
    exact hp
  have hkb : 2 ^ (k + b) ≤ L :=
    le_trans (le_of_eq (congrArg (fun x : ℕ ↦ 2 ^ x) he.symm)) hl
  exact ⟨k,b,by linarith only [ht,ht'],hkb,
    le_of_mul_le_mul_left hp' (by positivity : 0 < (2 : ℕ) ^ k)⟩

theorem price_bound {j : ℕ} (hj : Fintype.card (Site3D M) ≤ 2 ^ (3 * (j + 1)))
    (hb : 8 * (j + 1) ≤ 2 ^ b) :
    factor M b ≤ Real.exp ((1 / 2 : ℝ) ^ (5 * (j + 1))) := by
  have he : (Fintype.card (Site3D M) : ℝ) ≤ 2 ^ (3 * (j + 1)) := by exact_mod_cast hj
  have hm : 0 ≤ surcharge b := by unfold surcharge; positivity
  have h₁ : 1 + surcharge b ≤ Real.exp (surcharge b) := by
    simpa only [add_comm] using Real.add_one_le_exp (surcharge b)
  refine (pow_le_pow_left₀ (by positivity) h₁ _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_right he hm).trans ?_
  have hs : surcharge b ≤ (1 / 2 : ℝ) ^ (3 * (j + 1) + 5 * (j + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ (3 * (j + 1)))).trans ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

/-- The coefficients have arbitrary space and time support. At fixed j
the same inequality holds on every support, even the full torus. -/
theorem box_laplace {j : ℕ} (hj : 30 ≤ j) (hl : 2 ^ j ≤ L)
    (he : L = 2 * n) (hN : ∀ i, 2 ≤ Nx i)
    (hcard : Fintype.card (Site3D M) ≤ 2 ^ (3 * (j + 1))) (hb : 0 < β) (ht : β ≤ j + 1)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E → ℕ} (ho : Earlier H d) (a : T → E → ℝ) (r : ℝ) :
    ymExpect4D G chi β Nx (fun U ↦ Real.exp (r * readout H a U)) ≤
      Real.exp (cost * r ^ 2 * power a / β + (1 / 2 : ℝ) ^ (5 * (j + 1))) := by
  have hn : 0 < n := by
    have h : 0 < L := NeZero.pos L
    omega
  obtain ⟨k,b,hk,hd,hb'⟩ := choose_scales j L hj hl ht
  rw [Real.exp_add]
  exact (ordered_laplace he hn hN hb hk hd hc ho a r).trans
    (mul_le_mul_of_nonneg_left (price_bound hcard hb') (Real.exp_pos _).le)

end
end Aperanton.SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D
