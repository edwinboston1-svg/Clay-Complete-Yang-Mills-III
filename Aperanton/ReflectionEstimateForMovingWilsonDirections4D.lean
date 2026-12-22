/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerReflectionForm4D
import Aperanton.LayerReflectionConfig4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
import Aperanton.LatticeSchwingerO4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Reflection estimates for moving Wilson directions

Use the two halves with opposite displacements of their feature maps.
Positivity on two signed copies controls the antisymmetric part of the
first variation by its same-sign part and a contact term. Each half
may choose its own displacement as a function of all its variables.

The joint change of variables in `aligned_form` brings both time cuts
back to the original periodic Wilson integral. For a character, take
the direction on a spatial link to be the difference of the features
with a group element and its inverse inserted, divided by two. This
gives a bound on weighted sums of signed plaquette insertions.

Transporting each group element along a spatial word gives a quantitative
error from the mismatch of the two copies. For the fundamental SU(2)
representation, `su2_transport` bounds the second moment times β by

  (2 + 512 exp(-2) ∑ length² / β) ∑ weight².

The weights have arbitrary signs and the words may share links. The
only size condition in `su2_uniform` is on the sum of the squared word
lengths relative to β, apart from the two time halves of length ≥ 2.
-/

namespace Aperanton.ReflectionEstimateForMovingWilsonDirections4D

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D

set_option autoImplicit false
noncomputable section

section TwoCopies

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {J : Type*} [Fintype J] {u : X → ℝ} {b v : J → X → ℝ} {β : ℝ}

def both : Measure Bool := Measure.dirac true + Measure.dirac false

instance : IsFiniteMeasure both := by unfold both; infer_instance

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [TopologicalSpace X] in
theorem both_integral {f : X × Bool → ℝ} (hf : Integrable f (μ.prod both)) :
    ∫ p, f p ∂(μ.prod both) = ∫ x, f (x,true) + f (x,false) ∂μ := by
  rw [integral_prod _ hf]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h (i : Bool) : Integrable (fun b ↦ f (x,b)) (Measure.dirac i) :=
    integrable_dirac (by simp)
  dsimp only
  rw [both,integral_add_measure (h true) (h false),integral_dirac,integral_dirac]

theorem both_square {f : (X × Bool) × (X × Bool) → ℝ} (hf : Continuous f) :
    ∫ p, f p ∂((μ.prod both).prod (μ.prod both)) =
      ∫ p : X × X, (f ((p.1,true), (p.2,true)) + f ((p.1,true), (p.2,false))) +
        (f ((p.1,false), (p.2,true)) + f ((p.1,false), (p.2,false))) ∂(μ.prod μ) := by
  have hi : Integrable f ((μ.prod both).prod (μ.prod both)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g (i : Bool) (p : X × X) := f ((p.1,i),(p.2,true)) + f ((p.1,i),(p.2,false))
  have hg (i : Bool) : Continuous (g i) :=
    (hf.comp ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))).add
    (hf.comp ((continuous_fst.prodMk continuous_const).prodMk
      (continuous_snd.prodMk continuous_const)))
  have h (x : X) (i : Bool) : ∫ y, f ((x,i),y) ∂(μ.prod both) =
      ∫ y, g i (x,y) ∂μ :=
    both_integral μ
      ((hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hg' (x : X) (i : Bool) : Integrable (fun y ↦ g i (x,y)) μ :=
    ((hg i).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun p ↦ g true p + g false p) (μ.prod μ) :=
    ((hg true).add (hg false)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi,both_integral μ hi.integral_prod_left]
  change _ = ∫ p, g true p + g false p ∂(μ.prod μ)
  rw [integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact (congrArg₂ (· + ·) (h x true) (h x false)).trans
    (integral_add (hg' x true) (hg' x false)).symm

end TwoCopies

section Features

variable {X J : Type*} [Fintype J] {u : X → ℝ} {b v : J → X → ℝ}

def sign (i : Bool) : ℝ := if i then 1 else -1

theorem continuous_sign : Continuous sign := continuous_of_discreteTopology

def cross (v b : J → X → ℝ) (x y : X) : ℝ := ∑ i, v i x * b i y

theorem continuous_cross [TopologicalSpace X]
    (hv : ∀ i, Continuous (v i)) (hb : ∀ i, Continuous (b i)) :
    KCont (cross v b) := continuous_finsetSum _ fun i _ ↦
  ((hv i).comp continuous_fst).mul ((hb i).comp continuous_snd)

def shift (b v : J → X → ℝ) (t : ℝ) (i : J) (p : X × Bool) :=
  b i p.1 + sign p.2 * t * v i p.1

omit [Fintype J] in
theorem continuous_shift [TopologicalSpace X]
    (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i))
    (t : ℝ) (i : J) : Continuous (shift b v t i) :=
  ((hb i).comp continuous_fst).add (((continuous_sign.comp continuous_snd).mul
    continuous_const).mul ((hv i).comp continuous_fst))

theorem shift_identity (b v : J → X → ℝ) (t : ℝ) (x y : X) (i j : Bool) :
    featK (shift b v t) (x,i) (y,j) =
      featK b x y + (t ^ 2 * (sign i * sign j) * featK v x y +
        t * (sign i * cross v b x y + sign j * cross v b y x)) := by
  unfold featK cross
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold shift
  dsimp only
  ring

def base (b : J → X → ℝ) (β : ℝ) (u : X → ℝ) (p : X × X) :=
  u p.1 * Real.exp (β * featK b p.1 p.2) * u p.2

def evenPart (b v : J → X → ℝ) (p : X × X) :=
  cross v b p.1 p.2 + cross v b p.2 p.1

def oddPart (b v : J → X → ℝ) (p : X × X) :=
  cross v b p.1 p.2 - cross v b p.2 p.1

def contact (v : J → X → ℝ) (p : X × X) :=
  featK v p.1 p.2

theorem continuous_base [TopologicalSpace X]
    (hb : ∀ i, Continuous (b i)) (β : ℝ) (hu : Continuous u) :
    Continuous (base b β u) :=
  ((hu.comp continuous_fst).mul (kcont_exp (kcont_featK hb) β)).mul (hu.comp continuous_snd)

theorem continuous_even [TopologicalSpace X]
    (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i)) :
    Continuous (evenPart b v) :=
  (continuous_cross hv hb).add ((continuous_cross hv hb).comp continuous_swap)

theorem continuous_odd [TopologicalSpace X]
    (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i)) :
    Continuous (oddPart b v) :=
  (continuous_cross hv hb).sub ((continuous_cross hv hb).comp continuous_swap)

def signed (u : X → ℝ) (p : X × Bool) := sign p.2 * u p.1

theorem entries (b v : J → X → ℝ) (β t : ℝ) (u : X → ℝ) (p : X × X) :
    let W := base (shift b v t) β (signed u)
    (W ((p.1,true),(p.2,true)) + W ((p.1,true),(p.2,false))) +
      (W ((p.1,false),(p.2,true)) + W ((p.1,false),(p.2,false))) =
    2 * (base b β u * fun q ↦
      Real.exp (β * t ^ 2 * contact v q) * Real.cosh (β * t * evenPart b v q) -
      Real.exp (-(β * t ^ 2 * contact v q)) * Real.cosh (β * t * oddPart b v q)) p := by
  intro W
  simp only [W,base,signed,shift_identity,contact,evenPart,oddPart,Pi.mul_apply,
    sign,ite_true,Bool.false_eq_true,ite_false,Real.cosh_eq]
  generalize featK b p.1 p.2 = B
  generalize featK v p.1 p.2 = C
  generalize cross v b p.1 p.2 = D
  generalize cross v b p.2 p.1 = E
  rw [show β * (B + (t ^ 2 * (1 * 1) * C + t * (1 * D + 1 * E))) =
        β * B + β * t ^ 2 * C + β * t * (D + E) by ring,
      show β * (B + (t ^ 2 * (1 * -1) * C + t * (1 * D + -1 * E))) =
        β * B + -(β * t ^ 2 * C) + β * t * (D - E) by ring,
      show β * (B + (t ^ 2 * (-1 * 1) * C + t * (-1 * D + 1 * E))) =
        β * B + -(β * t ^ 2 * C) + -(β * t * (D - E)) by ring,
      show β * (B + (t ^ 2 * (-1 * -1) * C + t * (-1 * D + -1 * E))) =
        β * B + β * t ^ 2 * C + -(β * t * (D + E)) by ring]
  simp only [Real.exp_add]
  ring

end Features

section Quadratic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {J : Type*} [Fintype J] {u : X → ℝ} {b v : J → X → ℝ} {β : ℝ}

/-- Move a copy of each half in its own direction, and put opposite
signs on the two copies in the positive form. -/
theorem moving_form (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i))
    (hu : Continuous u) (hβ : 0 ≤ β) (t : ℝ) :
    0 ≤ ∫ p, base b β u p *
      (Real.exp (β * t ^ 2 * contact v p) * Real.cosh (β * t * evenPart b v p) -
        Real.exp (-(β * t ^ 2 * contact v p)) * Real.cosh (β * t * oddPart b v p))
        ∂(μ.prod μ) := by
  have hs : Continuous (signed u) :=
    (continuous_sign.comp continuous_snd).mul (hu.comp continuous_fst)
  have h := isPosForm_exp_mul (μ.prod both) (continuous_shift hb hv t) hβ
    (continuous_const : KCont (fun _ _ : X × Bool ↦ (1 : ℝ)))
    (isPosForm_one (μ.prod both)) (signed u) hs
  simp only [form,mul_one] at h
  change 0 ≤ ∫ p, base (shift b v t) β (signed u) p ∂((μ.prod both).prod (μ.prod both)) at h
  rw [both_square μ (continuous_base (continuous_shift hb hv t) β hs)] at h
  simp_rw [entries b v β t u] at h
  rw [integral_const_mul] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 2)

/-! ## Second order with its exact coefficient -/

theorem cosh_quadratic (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2)
    (fun n _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  rw [← Real.cosh_eq_tsum] at h
  simpa [Finset.sum_range_succ,Nat.factorial] using h

def remTerm (β c e f : ℝ) : ℝ :=
  (β * c + (β * (e + f)) ^ 2 / 2) ^ 2 + β * c * (β * (e - f)) ^ 2 / 2

theorem small_move {β t c e f : ℝ}
    (ht : |t ^ 2 * (β * c + (β * (e + f)) ^ 2 / 2)| ≤ 1) :
    Real.exp (β * t ^ 2 * c) * Real.cosh (β * t * (e + f)) -
        Real.exp (-(β * t ^ 2 * c)) * Real.cosh (β * t * (e - f)) ≤
      t ^ 2 * (2 * β * (c + β * (e * f)) + t ^ 2 * remTerm β c e f) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (β * t * (e + f)))
    (Real.exp_pos (β * t ^ 2 * c)).le
  rw [← Real.exp_add,show β * t ^ 2 * c + (β * t * (e + f)) ^ 2 / 2 =
    t ^ 2 * (β * c + (β * (e + f)) ^ 2 / 2) by ring] at h₁
  have h₂ := mul_le_mul (Real.add_one_le_exp (-(β * t ^ 2 * c)))
    (cosh_quadratic (β * t * (e - f))) (by positivity) (Real.exp_pos _).le
  unfold remTerm
  linarith only [h₁,h₂,(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]

theorem limit_nonneg {P Q : ℝ} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t ^ 2 * (P + t ^ 2 * Q)) :
    0 ≤ P := by
  have ht : Tendsto (fun t : ℝ ↦ P + t ^ 2 * Q) (𝓝[>] 0) (𝓝 P) := by
    have h₀ : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((h₀.pow 2).mul_const Q).const_add P)
  apply ge_of_tendsto ht
  filter_upwards [h,self_mem_nhdsWithin] with t ht' hp
  exact nonneg_of_mul_nonneg_right ht' (pow_pos (show 0 < t from hp) 2)

/-- The two independently varied halves. This is the mixed second
derivative estimate, including the inner product of the two directions. -/
theorem quadratic_form (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i))
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hβ : 0 < β) :
    0 ≤ ∫ p, base b β u p * (contact v p + β *
      (cross v b p.1 p.2 * cross v b p.2 p.1)) ∂(μ.prod μ) := by
  let W := base b β u
  let c := contact v
  let e (p : X × X) := cross v b p.1 p.2
  let f (p : X × X) := cross v b p.2 p.1
  let S (p : X × X) := β * c p + (β * (e p + f p)) ^ 2 / 2
  let P (p : X × X) := W p * (c p + β * (e p * f p))
  let Q (p : X × X) := W p * remTerm β (c p) (e p) (f p)
  let ν := μ.prod μ
  have hW : Continuous W := continuous_base hb β hu
  have hc : Continuous c := kcont_featK hv
  have he : Continuous e := continuous_cross hv hb
  have hf : Continuous f := he.comp continuous_swap
  have hS : Continuous S := by unfold S; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Continuous Q := by unfold Q remTerm; fun_prop
  have hfi {g : X × X → ℝ} (hg : Continuous g) : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  suffices 0 ≤ (2 * β) * ∫ p, P p ∂ν from
    nonneg_of_mul_nonneg_right this (by positivity : 0 < 2 * β)
  apply limit_nonneg (Q := ∫ p, Q p ∂ν)
  have h₀ : Tendsto (fun t : ℝ ↦ t ^ 2 * B) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.pow 2).mul_const B
  filter_upwards [h₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
  let H (p : X × X) := W p *
    (Real.exp (β * t ^ 2 * c p) * Real.cosh (β * t * (e p + f p)) -
     Real.exp (-(β * t ^ 2 * c p)) * Real.cosh (β * t * (e p - f p)))
  have hH : Continuous H := by unfold H; fun_prop
  have hb' : 0 ≤ ∫ p, H p ∂ν := moving_form μ hb hv hu hβ.le t
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hfi hP).const_mul _) ((hfi hQ).const_mul _),← integral_const_mul]
  refine hb'.trans (integral_mono (hfi hH) ?_ ?_)
  · exact (((hfi hP).const_mul _).add ((hfi hQ).const_mul _)).const_mul _
  intro p
  have hw : 0 ≤ W p :=
    mul_nonneg (mul_nonneg (hn _) (Real.exp_pos _).le) (hn _)
  have h : |t ^ 2 * S p| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hm := hB p (Set.mem_univ _)
    rw [Real.norm_eq_abs] at hm
    exact (mul_le_mul_of_nonneg_left hm (sq_nonneg t)).trans (le_of_lt ht)
  unfold H P Q
  exact (mul_le_mul_of_nonneg_left (small_move (β := β) (t := t)
    (c := c p) (e := e p) (f := f p) h) hw).trans_eq (by ring)

theorem antisymmetric_estimate (hb : ∀ i, Continuous (b i)) (hv : ∀ i, Continuous (v i))
    (hu : Continuous u) (hn : ∀ x, 0 ≤ u x) (hβ : 0 < β) {B : ℝ}
    (hB : ∀ p, contact v p ≤ B) :
    (∫ p, base b β u p * oddPart b v p ^ 2 ∂(μ.prod μ)) ≤
      (∫ p, base b β u p * evenPart b v p ^ 2 ∂(μ.prod μ)) +
      4 * B / β * ∫ p, base b β u p ∂(μ.prod μ) := by
  let W := base b β u
  let L (p : X × X) := W p * oddPart b v p ^ 2
  let R (p : X × X) := W p * evenPart b v p ^ 2
  let P (p : X × X) := W p * (contact v p + β *
    (cross v b p.1 p.2 * cross v b p.2 p.1))
  let ν := μ.prod μ
  have hw : Continuous W := continuous_base hb β hu
  have hl : Continuous L := hw.mul ((continuous_odd hb hv).pow 2)
  have hr : Continuous R := hw.mul ((continuous_even hb hv).pow 2)
  have hc : Continuous (contact v) := kcont_featK hv
  have he := continuous_cross hv hb
  have hp : Continuous P :=
    hw.mul (hc.add (continuous_const.mul (he.mul (he.comp continuous_swap))))
  have hi {g : X × X → ℝ} (hg : Continuous g) : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrl : Integrable (fun p ↦ R p - L p) ν := (hi hr).sub (hi hl)
  have h : ∫ p, P p ∂ν ≤ ∫ p, B * W p + β / 4 * (R p - L p) ∂ν := by
    apply integral_mono (hi hp) (((hi hw).const_mul B).add
      (hrl.const_mul (β / 4)))
    intro p
    have hw' : 0 ≤ W p := mul_nonneg (mul_nonneg (hn _) (Real.exp_pos _).le) (hn _)
    dsimp only [P,R,L,evenPart,oddPart,Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (hB p) hw']
  rw [integral_add ((hi hw).const_mul B) (hrl.const_mul (β / 4)),
    integral_const_mul,integral_const_mul,integral_sub (hi hr) (hi hl)] at h
  have h' : 0 ≤ ∫ p, P p ∂ν := quadratic_form μ hb hv hu hn hβ
  change (∫ p, L p ∂ν) ≤ (∫ p, R p ∂ν) + 4 * B / β * ∫ p, W p ∂ν
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hβ]
  linarith only [h,h']

end Quadratic

/-! ## Transport from the original periodic Wilson measure -/

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ}
  {J : Type*} [Fintype J] {b : J → G → ℝ} {β : ℝ}

local notation "X" => Block G Ms m
local notation "Ω" => (Link4D (cons4 (2 * (m + 1)) Ms) → G)
local notation "E" => (Link3D Ms × J) ⊕ (Link3D Ms × J)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [TopologicalSpace G] [∀ i, NeZero (Ms i)] in
theorem gauge_inv (hm : 0 < m) (g : Site3D Ms → G) (x : X) :
    gaugeBot hm g (gaugeBot hm g⁻¹ x) = x := by
  funext i
  rcases i with ⟨j,e⟩|⟨j,y⟩|y
  · simp only [gaugeBot,gbCoord_slice,Pi.inv_apply]
    split_ifs <;> group
  · simp only [gaugeBot,gbCoord_inner,Pi.inv_apply]
    split_ifs <;> group
  · rfl

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ i, NeZero (Ms i)] in
theorem continuous_gauge (hm : 0 < m) :
    Continuous (fun p : X × X ↦ gaugeBot hm (bC p.2) p.1) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun p : X × X ↦ bC p.2) := continuous_bC.comp continuous_snd
  have hu : Continuous (fun p : X × X ↦ p.1 i) := (continuous_apply _).comp continuous_fst
  rcases i with ⟨j,e⟩|⟨j,y⟩|y
  · simp only [gaugeBot,gbCoord_slice]
    split_ifs
    · exact (((continuous_apply _).comp hc).mul hu).mul
        (((continuous_apply _).comp hc).inv)
    exact hu
  · simp only [gaugeBot,gbCoord_inner]
    split_ifs
    · exact ((continuous_apply _).comp hc).mul hu
    exact hu
  · exact hu

def aligned (hm : 0 < m) (x y : X) : X × X :=
  (gaugeBot hm (bC y) x, revBlock (gaugeBot hm (bC x) y))

def alignedRead (hm : 0 < m) (F : X × X → ℝ) (U : Ω) : ℝ :=
  let p := (blockEquiv G Ms m).symm U
  F (aligned hm p.1 p.2)

/-- Pull back an arbitrary continuous joint test on the aligned pair.
Both of the time cuts on the periodic lattice are included. -/
theorem aligned_form (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hr : ∀ g, s g⁻¹ = s g) (β : ℝ) (hm : 0 < m)
    {F : X × X → ℝ} (hf : Continuous F) :
    (∫ U, wilsonBoltzmann4D s β U * alignedRead hm F U
      ∂linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
    form (blockHaar G Ms m)
      (fun x y ↦ kMir (wilsonP s β) x y * F (x,y))
      (halfW (wilsonP s β)) (halfW (wilsonP s β)) := by
  let w := wilsonP s β
  let ν := blockHaar G Ms m
  let W := halfW (Ms := Ms) (m := m) w
  have hw : ∀ p, Continuous (w p) := continuous_wilsonP hs β
  have hc : ∀ p (a g : G), w p (a * g * a⁻¹) = w p g := wilsonP_conj hj β
  have hi : ∀ p (g : G), w p g⁻¹ = w p g := wilsonP_inv hr β
  have hW : Continuous W := continuous_halfW hw
  let A (x y : X) := kRaw w x y * F (aligned hm x y)
  let B (x y : X) := kHalf w x y * F (gaugeBot hm (bC y) x,revBlock y)
  let C (x y : X) := kLink w x y * F (x,revBlock y)
  let D (x y : X) := kMir w x y * F (x,y)
  have hg : Continuous (fun p : X × X ↦ gaugeBot hm (bC p.2) p.1) := continuous_gauge hm
  have hA : KCont A := kcont_mul (kcont_kRaw hw)
    (hf.comp (hg.prodMk (continuous_revBlock.comp (hg.comp continuous_swap))))
  have hB : KCont B := kcont_mul (kcont_kHalf hw)
    (hf.comp (hg.prodMk (continuous_revBlock.comp continuous_snd)))
  have hC : KCont C := kcont_mul (kcont_kLink hw)
    (hf.comp (continuous_fst.prodMk (continuous_revBlock.comp continuous_snd)))
  have hD : KCont D := kcont_mul (kcont_kMir hw) hf
  rw [integral_wilson_blocks s β Ms m (alignedRead hm F)]
  trans form ν A W W
  · apply integral_congr_ae
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [alignedRead,A,W,w]
    rw [MeasurableEquiv.symm_apply_apply]
    ring
  calc
    _ = form ν B W W := by
      refine form_comp_right ν (fun x ↦ measurePreserving_gaugeBot G Ms hm (bC x)⁻¹)
        hA hB hW hW hW ?_ (fun x y ↦ halfW_gaugeBot hc hm _ y)
      intro x y
      unfold A aligned B
      rw [kRaw_gaugeBot_right,bC_gaugeBot,gauge_inv]
    _ = form ν C W W := by
      refine form_comp_left ν (fun y ↦ measurePreserving_gaugeBot G Ms hm (bC y)⁻¹)
        hB hC hW hW hW ?_ (fun x y ↦ halfW_gaugeBot hc hm _ x)
      intro x y
      unfold B C
      rw [kHalf_gaugeBot_left,gauge_inv]
    _ = form ν D W W := by
      refine form_comp_right ν (fun _ ↦ measurePreserving_revBlock G Ms m)
        hC hD hW hW hW ?_ (fun _ y ↦ halfW_revBlock hc hi y)
      intro x y
      unfold C D
      rw [kLink_revBlock_right,revBlock_revBlock]

theorem aligned_features (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hr : ∀ g, s g⁻¹ = s g) (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (β : ℝ) (hm : 0 < m) {F : X × X → ℝ} (hf : Continuous F) :
    (∫ U, wilsonBoltzmann4D s β U * alignedRead hm F U
      ∂linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
    ∫ p, base (mirFeat b) β (halfW (wilsonP s β)) p * F p
      ∂((blockHaar G Ms m).prod (blockHaar G Ms m)) := by
  rw [aligned_form hs hj hr β hm hf]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [base]
  rw [kMir_wilson_feat hfeat]
  ring

/-- A direction on one copy may depend on that entire copy of the
Wilson half. Its same-sign error and its cross term are both evaluated
under the original law. -/
theorem wilson_quadratic (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hb : ∀ i, Continuous (b i)) (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (hβ : 0 < β) (hm : 0 < m) {v : E → X → ℝ} (hv : ∀ i, Continuous (v i)) :
    0 ≤ ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (alignedRead hm fun p ↦
      contact v p + β * (cross v (mirFeat b) p.1 p.2 * cross v (mirFeat b) p.2 p.1)) := by
  have hw : Continuous (halfW (wilsonP s β) : X → ℝ) :=
    continuous_halfW (continuous_wilsonP hs β)
  have hc : Continuous (contact v) := kcont_featK hv
  have he := continuous_cross hv (continuous_mirFeat hb)
  have hf : Continuous (fun p : X × X ↦ contact v p +
      β * (cross v (mirFeat b) p.1 p.2 * cross v (mirFeat b) p.2 p.1)) :=
    hc.add (continuous_const.mul (he.mul (he.comp continuous_swap)))
  unfold ymExpect4D
  rw [aligned_features hs hj (feat_inv hfeat) hfeat β hm hf]
  exact div_nonneg (quadratic_form (blockHaar G Ms m) (continuous_mirFeat hb) hv hw
    (halfW_nonneg fun _ _ ↦ (Real.exp_pos _).le) hβ) (wilsonPartition4D_pos G hs β _).le

theorem wilson_odd (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hb : ∀ i, Continuous (b i)) (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (hβ : 0 < β) (hm : 0 < m) {v : E → X → ℝ} (hv : ∀ i, Continuous (v i))
    {B : ℝ} (hB : ∀ p, contact v p ≤ B) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms)
        (alignedRead hm fun p ↦ oddPart (mirFeat b) v p ^ 2) ≤
      ymExpect4D G s β (cons4 (2 * (m + 1)) Ms)
        (alignedRead hm fun p ↦ evenPart (mirFeat b) v p ^ 2) + 4 * B / β := by
  have hw : Continuous (halfW (wilsonP s β) : X → ℝ) :=
    continuous_halfW (continuous_wilsonP hs β)
  have ho : Continuous (fun p ↦ oddPart (mirFeat b) v p ^ 2) :=
    (continuous_odd (continuous_mirFeat hb) hv).pow 2
  have he : Continuous (fun p ↦ evenPart (mirFeat b) v p ^ 2) :=
    (continuous_even (continuous_mirFeat hb) hv).pow 2
  have hz := wilsonPartition4D_pos G hs β (cons4 (2 * (m + 1)) Ms)
  have hZ : wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) =
      ∫ p, base (mirFeat b) β (halfW (wilsonP s β)) p
        ∂((blockHaar G Ms m).prod (blockHaar G Ms m)) := by
    rw [wilsonPartition4D_eq_form hs hj (feat_inv hfeat) β hm]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [base]
    rw [kMir_wilson_feat hfeat,mul_one]
  unfold ymExpect4D
  rw [aligned_features hs hj (feat_inv hfeat) hfeat β hm ho,
    aligned_features hs hj (feat_inv hfeat) hfeat β hm he,
    div_le_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne',hZ]
  exact antisymmetric_estimate (blockHaar G Ms m) (continuous_mirFeat hb) hv hw
    (halfW_nonneg fun _ _ ↦ (Real.exp_pos _).le) hβ hB

end Wilson

/-! ## Signed insertions on a single time layer -/

section Positions

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
  {s : G → ℝ} {J : Type*} [Fintype J] {b : J → G → ℝ}

local notation "X" => Block G Ms m
local notation "E" => (Link3D Ms × J) ⊕ (Link3D Ms × J)
local notation "Y" => (Link3D Ms → G)

/-- A link and a mark inserted on its left. The mark is allowed to read
the entire spatial slice. -/
def direction (b : J → G → ℝ) (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) :
    E → X → ℝ :=
  Sum.elim (fun ej x ↦
    let A := bS x (Fin.last m)
    w ej.1 / 2 * (b ej.2 (P ej.1 A * A ej.1) - b ej.2 ((P ej.1 A)⁻¹ * A ej.1)))
    (fun _ _ ↦ 0)

def current (s : G → ℝ) (g H : G) : ℝ := (s (g * H) - s (g⁻¹ * H)) / 2

def layer (s : G → ℝ) (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) (A B : Y) :=
  ∑ e, w e * current s (P e A) (A e * (B e)⁻¹)

def observation (s : G → ℝ) (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G)
    (p : X × X) :=
  layer s w P (bS p.1 (Fin.last m)) (bS p.2 (Fin.last m))

omit [∀ a, NeZero (Ms a)] [Fintype J] in
theorem continuous_direction [TopologicalSpace G] [IsTopologicalGroup G]
    (hb : ∀ i, Continuous (b i)) (w : Link3D Ms → ℝ) {P : Link3D Ms → Y → G}
    (hp : ∀ e, Continuous (P e)) (i : E) : Continuous (direction b w P i : X → ℝ) := by
  rcases i with ⟨e,j⟩|ej
  · have h : Continuous (fun x : X ↦ bS x (Fin.last m)) := continuous_bS _
    have hv := (hp e).comp h
    have hu := (continuous_apply e).comp h
    exact continuous_const.mul (((hb j).comp (hv.mul hu)).sub
      ((hb j).comp (hv.inv.mul hu)))
  · exact continuous_const

theorem cross_eq (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) (x y : X) :
    cross (direction b w P) (mirFeat b) x y = observation s w P (x,y) := by
  unfold cross observation layer
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [direction,mirFeat,sliceFeat,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold current
  rw [← mul_assoc,← mul_assoc,hfeat,hfeat]
  simp only [mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

theorem contact_bound (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) (p : X × X) :
    contact (direction b w P) p ≤ s 1 * ∑ e, w e ^ 2 := by
  have h₁ (a : G) : (∑ i, b i a ^ 2) = s 1 := by
    simpa only [mul_inv_cancel, sq] using (hfeat a a).symm
  have h₂ (a c : G) (z : ℝ) :
      ∑ i, (z / 2 * (b i a - b i c)) ^ 2 ≤ s 1 * z ^ 2 := by
    calc
      _ ≤ ∑ i, z ^ 2 / 2 * (b i a ^ 2 + b i c ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith only [sq_nonneg (z * (b i a + b i c))]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,h₁,h₁]; ring
  let v := direction (m := m) b w P
  have h₃ (x : X) : ∑ i, v i x ^ 2 ≤ s 1 * ∑ e, w e ^ 2 := by
    unfold v
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.mul_sum]
    simp only [direction,Sum.elim_inl,Sum.elim_inr,show (0 : ℝ) ^ 2 = 0 by norm_num,
      Finset.sum_const_zero,add_zero]
    exact Finset.sum_le_sum fun e _ ↦ h₂ _ _ _
  have h₄ : 2 * contact v p ≤ (∑ i, v i p.1 ^ 2) + ∑ i, v i p.2 ^ 2 := by
    rw [contact,featK,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith only [sq_nonneg (v i p.1 - v i p.2)]
  change contact v p ≤ _
  linarith only [h₄,h₃ p.1,h₃ p.2]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {β : ℝ}

theorem single_side (hs : Continuous s) (hj : ∀ a g, s (a * g * a⁻¹) = s g)
    (hb : ∀ i, Continuous (b i)) (hfeat : ∀ g y, s (g * y⁻¹) = ∑ i, b i g * b i y)
    (hβ : 0 < β) (hm : 0 < m) (w : Link3D Ms → ℝ) {P : Link3D Ms → Y → G}
    (hp : ∀ e, Continuous (P e)) :
    let A := observation (m := m) s w P
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (alignedRead hm fun p ↦ A p ^ 2) ≤
      s 1 * (∑ e, w e ^ 2) / β +
      (1 / 2 : ℝ) * ymExpect4D G s β (cons4 (2 * (m + 1)) Ms)
        (alignedRead hm fun p ↦ (A p + A p.swap) ^ 2) := by
  intro A
  let v := direction (m := m) b w P
  let W : X × X → ℝ := base (mirFeat b) β (halfW (wilsonP s β))
  let ν := (blockHaar G Ms m).prod (blockHaar G Ms m)
  let B := s 1 * ∑ e, w e ^ 2
  let E₁ (p : X × X) := W p * A p ^ 2
  let E₂ (p : X × X) := W p * (A p + A p.swap) ^ 2
  have hv : ∀ i, Continuous (v i) := continuous_direction hb w hp
  have hw : Continuous (halfW (wilsonP s β) : X → ℝ) :=
    continuous_halfW (continuous_wilsonP hs β)
  have hW : Continuous W := continuous_base (continuous_mirFeat hb) β hw
  have ha (p : X × X) : cross v (mirFeat b) p.1 p.2 = A p :=
    cross_eq hfeat w P p.1 p.2
  have hA : Continuous A := by
    have hx := continuous_cross hv (continuous_mirFeat hb)
    exact Continuous.congr hx ha
  have hz := wilsonPartition4D_pos G hs β (cons4 (2 * (m + 1)) Ms)
  have hZ : wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) = ∫ p, W p ∂ν := by
    rw [wilsonPartition4D_eq_form hs hj (feat_inv hfeat) β hm]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [W,base]
    rw [kMir_wilson_feat hfeat,mul_one]
  have h₁ : Continuous (fun p ↦ A p ^ 2) := hA.pow 2
  have h₂ : Continuous (fun p ↦ (A p + A p.swap) ^ 2) := (hA.add (hA.comp continuous_swap)).pow 2
  have hE₁ : Continuous E₁ := hW.mul h₁
  have hE₂ : Continuous E₂ := hW.mul h₂
  have hi {g : X × X → ℝ} (h : Continuous g) : Integrable g ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw' (p : X × X) : W p.swap = W p := by
    simp only [W,base,Prod.fst_swap,Prod.snd_swap,featK_symm (mirFeat b) p.2 p.1]
    ring
  have he : (∫ p, E₁ p.swap ∂ν) = ∫ p, E₁ p ∂ν := integral_prod_swap E₁
  have hh : ∫ p, W p * oddPart (mirFeat b) v p ^ 2 ∂ν ≤
      (∫ p, E₂ p ∂ν) + 4 * B / β * ∫ p, W p ∂ν := by
    have h := antisymmetric_estimate (blockHaar G Ms m) (continuous_mirFeat hb) hv hw
      (halfW_nonneg fun _ _ ↦ (Real.exp_pos _).le) hβ (contact_bound hfeat w P)
    have he' : evenPart (mirFeat b) v = fun p ↦ A p + A p.swap :=
      funext fun p ↦ congrArg₂ (· + ·) (ha p) (ha p.swap)
    rw [he'] at h
    exact h
  have hi' : Integrable (fun p ↦ 2 * E₁ p + 2 * E₁ p.swap) ν :=
    ((hi hE₁).const_mul 2).add ((hi (hE₁.comp continuous_swap)).const_mul 2)
  have hf : (∫ p, W p * oddPart (mirFeat b) v p ^ 2 ∂ν) =
      4 * (∫ p, E₁ p ∂ν) - ∫ p, E₂ p ∂ν := by
    trans ∫ p, 2 * E₁ p + 2 * E₁ p.swap - E₂ p ∂ν
    · apply integral_congr_ae
      refine Eventually.of_forall fun p ↦ ?_
      change W p * (cross v (mirFeat b) p.1 p.2 - cross v (mirFeat b) p.2 p.1) ^ 2 = _
      have ha' : cross v (mirFeat b) p.2 p.1 = A p.swap := ha p.swap
      dsimp only [E₁,E₂]
      rw [ha,ha',hw']
      ring
    · have hswap : Integrable (fun p ↦ E₁ p.swap) ν := hi (hE₁.comp continuous_swap)
      rw [integral_sub hi' (hi hE₂),integral_add ((hi hE₁).const_mul 2) (hswap.const_mul 2),
        integral_const_mul,integral_const_mul,he]
      ring
  rw [hf] at hh
  unfold ymExpect4D
  rw [aligned_features hs hj (feat_inv hfeat) hfeat β hm h₁,
    aligned_features hs hj (feat_inv hfeat) hfeat β hm h₂,div_le_iff₀ hz,add_mul,
    mul_assoc (1 / 2 : ℝ),div_mul_cancel₀ _ hz.ne',hZ]
  change (∫ p, E₁ p ∂ν) ≤ B / β * (∫ p, W p ∂ν) + 1 / 2 * ∫ p, E₂ p ∂ν
  rw [show 4 * B / β = 4 * (B / β) by ring] at hh
  linarith only [hh]

end Positions

open Aperanton.LayerReflectionConfig4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D Aperanton.CarrierSmallBallRate4D

section Geometry

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Link3D Ms → G)

/-- The cut after slice m. -/
def face (m : ℕ) (e : Link3D Ms) : Plaquette4D (cons4 (2 * (m + 1)) Ms) :=
  (consSite4D (timeLo m (Fin.last m)) e.1,⟨(0,e.2.succ),e.2.succ_pos⟩)

def lo (U : Ω) := sliceAt (timeLo m (Fin.last m)) U

def hi (U : Ω) := gauge3D (timeAt (timeLo m (Fin.last m)) U) (sliceAt (timeHi m 0) U)

omit [∀ a, NeZero (Ms a)] in
theorem face_eq (U : Ω) (e : Link3D Ms) :
    plaquetteHolonomy4D U (face m e) = hi U e * (lo U e)⁻¹ := by
  dsimp only [face,plaquetteHolonomy4D]
  rw [shiftSite4D_cons_zero,shiftSite4D_cons_succ,timeLo_last_add_one]
  rfl

omit [∀ a, NeZero (Ms a)] in
theorem aligned_endpoints [MeasurableSpace G] (hm : 0 < m) (U : Ω) :
    let p := (blockEquiv G Ms m).symm U
    let q := aligned hm p.1 p.2
    bS q.1 (Fin.last m) = lo U ∧ bS q.2 (Fin.last m) = hi U := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (blockEquiv G Ms m).surjective U
  have h : Fin.last m ≠ 0 := fun he ↦ hm.ne' (by simpa using congrArg Fin.val he)
  dsimp only [aligned,lo,hi]
  rw [MeasurableEquiv.symm_apply_apply,bS_gaugeBot_of_ne hm _ _ h,bS_revBlock,Fin.rev_last,
    bS_gaugeBot_zero,
    sliceAt_blockEquiv_lo,sliceAt_blockEquiv_hi,timeAt_blockEquiv_lo_cut]
  exact ⟨rfl,rfl⟩

def measured (s : G → ℝ) (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) (U : Ω) :=
  ∑ e, w e * current s (P e (lo U)) (plaquetteHolonomy4D U (face m e))⁻¹

def mismatch (s : G → ℝ) (w : Link3D Ms → ℝ) (P : Link3D Ms → Y → G) (U : Ω) :=
  ∑ e, w e * (current s (P e (lo U)) (plaquetteHolonomy4D U (face m e))⁻¹ -
    current s (P e (hi U)) (plaquetteHolonomy4D U (face m e))⁻¹)

variable [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)

theorem cycle (x y : G) : charPlaq G R (x * y) = charPlaq G R (y * x) := by
  rw [← charPlaq_conj G R x (y * x),show x * (y * x) * x⁻¹ = x * y by group]

theorem reverse_current (x y : G) :
    current (charPlaq G R) x y⁻¹ = -current (charPlaq G R) x y := by
  have h (z : G) : charPlaq G R (z * y⁻¹) = charPlaq G R (z⁻¹ * y) := by
    rw [← charPlaq_inv G R (z * y⁻¹),mul_inv_rev,inv_inv,cycle]
  unfold current
  rw [h, h x⁻¹,inv_inv]
  ring

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

theorem character_bound (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (w : Link3D Ms → ℝ) {P : Link3D Ms → Y → G} (hp : ∀ e, Continuous (P e)) :
    let s := charPlaq G R
    ymExpect4D G s β N (fun U ↦ measured s w P U ^ 2) ≤
      d * (∑ e, w e ^ 2) / β +
      (1 / 2 : ℝ) * ymExpect4D G s β N (fun U ↦ mismatch s w P U ^ 2) := by
  intro s
  let A := observation (m := m) s w P
  have ht := single_side (continuous_charPlaq G R) (charPlaq_conj G R)
    (continuous_charFeat R) (charPlaq_feat R) hβ hm w hp
  have h (U : Ω) :
      alignedRead hm (fun p ↦ A p ^ 2) U = measured s w P U ^ 2 ∧
      alignedRead hm (fun p ↦ (A p + A p.swap) ^ 2) U = mismatch s w P U ^ 2 := by
    obtain ⟨h₁,h₂⟩ := aligned_endpoints hm U
    dsimp only [alignedRead,A,observation,Prod.fst_swap,Prod.snd_swap]
    rw [h₁,h₂]
    have h₃ : layer s w P (lo U) (hi U) = measured s w P U := by
      unfold layer measured
      simp only [face_eq,mul_inv_rev,inv_inv]
    rw [h₃]
    refine ⟨rfl,congrArg (· ^ 2) ?_⟩
    unfold measured layer mismatch
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← face_eq]
    unfold s
    rw [reverse_current,reverse_current]
    ring
  rw [← funext (fun U ↦ (h U).1),← funext (fun U ↦ (h U).2),← charPlaq_one_dim R]
  exact ht

end Geometry

/-! ## Deterministic comparison of the two transports -/

section Error

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)

theorem feature_distance (x y : G) :
    ∑ i, (charFeat R i x - charFeat R i y) ^ 2 = 2 * pairDeficit R x y := by
  have h₁ (z : G) : (∑ i, charFeat R i z * charFeat R i z) = d := by
    rw [← charPlaq_feat,mul_inv_cancel,charPlaq_one_dim]
  have h₂ : (∑ i, charFeat R i x * charFeat R i y) =
      charPlaq G R (x⁻¹ * y) := by
    rw [← charPlaq_feat,← charPlaq_inv G R (x * y⁻¹),mul_inv_rev,inv_inv,cycle]
  calc
    _ = ∑ i, (charFeat R i x * charFeat R i x + charFeat R i y * charFeat R i y -
          2 * (charFeat R i x * charFeat R i y)) := by
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,h₁,h₁,h₂,pairDeficit]
      ring

theorem four_characters (x y H : G) :
    (charPlaq G R (x * H) - charPlaq G R (y * H) - (charPlaq G R x - charPlaq G R y)) ^ 2 ≤
      4 * pairDeficit R x y * pairDeficit R 1 H := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ charFeat R i x - charFeat R i y)
    (fun i ↦ charFeat R i H⁻¹ - charFeat R i 1)
  rw [feature_distance,feature_distance,
    show pairDeficit R H⁻¹ 1 = pairDeficit R 1 H by
      rw [pairDeficit,pairDeficit_one_left,inv_inv,mul_one]] at h
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,← charPlaq_feat,inv_inv,inv_one,mul_one] at h
  convert h using 1
  ring

theorem current_difference (x y H : G) :
    (current (charPlaq G R) x H - current (charPlaq G R) y H) ^ 2 ≤
      4 * pairDeficit R x y * pairDeficit R 1 H := by
  have h₁ := four_characters R x y H
  have h₂ := four_characters R x⁻¹ y⁻¹ H
  rw [charPlaq_inv G R x,charPlaq_inv G R y,pairDeficit_inv] at h₂
  have h₃ := sq_nonneg (charPlaq G R (x * H) - charPlaq G R (y * H) +
    (charPlaq G R (x⁻¹ * H) - charPlaq G R (y⁻¹ * H)) -
    2 * (charPlaq G R x - charPlaq G R y))
  unfold current
  linarith only [h₁,h₂,h₃]

theorem conjugate_distance (x y z : G) :
    pairDeficit R (x⁻¹ * z * x) (y⁻¹ * z * y) ≤ 4 * pairDeficit R x y := by
  have h := pairDeficit_triangle R (x⁻¹ * z * x) (y⁻¹ * z * x) (y⁻¹ * z * y)
  rw [pairDeficit_mul_right,pairDeficit_mul_right,pairDeficit_inv,pairDeficit_mul_left] at h
  linarith only [h]

variable {Ms : Fin 3 → ℕ}
local notation "Y" => (Link3D Ms → G)

/-- A spatial word. Each occurrence may run in either direction. -/
abbrev Word (Ms : Fin 3 → ℕ) := List (Link3D Ms × Bool)

def path (A : Y) (l : Word Ms) := (l.map fun i ↦ if i.2 then A i.1 else (A i.1)⁻¹).prod

def pathCost (D : Link3D Ms → ℝ) (l : Word Ms) := (l.map fun i ↦ D i.1).sum

theorem path_nonneg {D : Link3D Ms → ℝ} (h : ∀ i, 0 ≤ D i) (l : Word Ms) :
    0 ≤ pathCost D l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    change 0 ≤ D i.1 + pathCost D l
    exact add_nonneg (h _) ih

theorem path_distance (A B : Y) (l : Word Ms) :
    pairDeficit R (path A l) (path B l) ≤
      l.length * pathCost (fun e ↦ pairDeficit R (A e) (B e)) l := by
  induction l with
  | nil => simp [path,pairDeficit_self]
  | cons i l ih =>
    let a := if i.2 then A i.1 else (A i.1)⁻¹
    let b := if i.2 then B i.1 else (B i.1)⁻¹
    have hd : pairDeficit R a b = pairDeficit R (A i.1) (B i.1) := by
      unfold a b
      split_ifs
      · rfl
      exact pairDeficit_inv R _ _
    let C := pathCost (fun e ↦ pairDeficit R (A e) (B e)) l
    change pairDeficit R (a * path A l) (b * path B l) ≤
      ((↑(l.length + 1) : ℝ)) * (pairDeficit R (A i.1) (B i.1) + C)
    rcases l with _|⟨i',l'⟩
    · simp [C,path,pathCost,hd]
    · let n := ((i' :: l').length : ℝ)
      have hn : 0 < n := Nat.cast_pos.mpr (List.length_pos_of_ne_nil (by simp))
      have h := pairDeficit_triangle_weighted R hn (mul_inv_cancel₀ hn.ne')
        (a * path A (i' :: l')) (b * path A (i' :: l')) (b * path B (i' :: l'))
      rw [pairDeficit_mul_right,pairDeficit_mul_left,hd] at h
      have h' : pairDeficit R (path A (i' :: l')) (path B (i' :: l')) ≤ n * C := ih
      refine h.trans ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 1 + n⁻¹))).trans_eq ?_)
      rw [Nat.cast_add,Nat.cast_one]
      change _ = (n + 1) * _
      field_simp
      ring

theorem path_product {D : Link3D Ms → ℝ} (x : ℝ) (l : Word Ms) :
    2 * pathCost D l * x ≤ pathCost (fun e ↦ D e ^ 2 + x ^ 2) l := by
  induction l with
  | nil => simp [pathCost]
  | cons i l ih =>
    change 2 * (D i.1 + pathCost D l) * x ≤
      (D i.1 ^ 2 + x ^ 2) + pathCost (fun e ↦ D e ^ 2 + x ^ 2) l
    linarith only [ih,sq_nonneg (D i.1 - x)]

def rotate (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) (e : Link3D Ms) (A : Y) :=
  (path A (l e))⁻¹ * a e * path A (l e)

theorem continuous_path [IsTopologicalGroup G] (l : Word Ms) :
    Continuous (fun A : Y ↦ path A l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    change Continuous (fun A : Y ↦ (if i.2 then A i.1 else (A i.1)⁻¹) * path A l)
    split_ifs
    · exact (continuous_apply _).mul ih
    · exact (continuous_apply _).inv.mul ih

theorem continuous_rotate [IsTopologicalGroup G] (l : Link3D Ms → Word Ms)
    (a : Link3D Ms → G) (e : Link3D Ms) : Continuous (rotate l a e) :=
  ((continuous_path (l e)).inv.mul continuous_const).mul (continuous_path _)

variable {m : ℕ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G)

def area (e : Link3D Ms) (U : Ω) :=
  (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U (face m e))

theorem area_deficit (e : Link3D Ms) (U : Ω) :
    area R e U = pairDeficit R (lo U e) (hi U e) := by
  rw [area,face_eq,pairDeficit,cycle]

theorem area_nn (e : Link3D Ms) (U : Ω) : 0 ≤ area R e U :=
  (pairDeficit_nonneg R _ _).trans_eq (area_deficit R e U).symm

def perLink (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) (e : Link3D Ms) (U : Ω) :=
  current (charPlaq G R) (rotate l a e (lo U)) (plaquetteHolonomy4D U (face m e))⁻¹ -
    current (charPlaq G R) (rotate l a e (hi U)) (plaquetteHolonomy4D U (face m e))⁻¹

theorem perLink_bound (l : Link3D Ms → Word Ms) (a : Link3D Ms → G)
    (e : Link3D Ms) (U : Ω) :
    perLink R l a e U ^ 2 ≤
      8 * (l e).length * pathCost (fun i ↦ area R i U ^ 2 + area R e U ^ 2) (l e) := by
  let D (i : Link3D Ms) := area R i U
  have hp := path_distance R (lo U) (hi U) (l e)
  simp_rw [← area_deficit] at hp
  have hg := conjugate_distance R (path (lo U) (l e)) (path (hi U) (l e)) (a e)
  have h := current_difference R (rotate l a e (lo U)) (rotate l a e (hi U))
    (plaquetteHolonomy4D U (face m e))⁻¹
  rw [pairDeficit_one_left,charPlaq_inv] at h
  change _ ≤ 4 * pairDeficit R (rotate l a e (lo U)) (rotate l a e (hi U)) * D e at h
  have h' : pairDeficit R (rotate l a e (lo U)) (rotate l a e (hi U)) ≤
      4 * ((l e).length * pathCost D (l e)) := hg.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  refine h.trans ?_
  have hd : 0 ≤ D e := area_nn R _ _
  have h₁ := mul_le_mul_of_nonneg_right h' hd
  have h₂ := mul_le_mul_of_nonneg_left (path_product (D := D) (D e) (l e))
    (Nat.cast_nonneg (α := ℝ) (l e).length)
  unfold D at h₁ h₂ ⊢
  linarith only [h₁,h₂]

variable [IsTopologicalGroup G]

theorem continuous_area (e : Link3D Ms) : Continuous (area R e : Ω → ℝ) :=
  continuous_const.sub ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G _))

omit [Group G] [IsTopologicalGroup G] in
theorem continuous_lo : Continuous (lo : Ω → Y) := continuous_sliceAt _

theorem continuous_hi : Continuous (hi : Ω → Y) := by
  apply continuous_pi
  intro e
  dsimp only [hi,gauge3D,timeAt,sliceAt]
  fun_prop

theorem continuous_perLink (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) (e : Link3D Ms) :
    Continuous (perLink R l a e : Ω → ℝ) := by
  have h (A : Ω → Y) (ha : Continuous A) :
      Continuous (fun U ↦ current (charPlaq G R) (rotate l a e (A U))
        (plaquetteHolonomy4D U (face m e))⁻¹) := by
    have h₁ := (continuous_rotate l a e).comp ha
    have h₂ := (continuous_plaquetteHolonomy4D G (face m e)).inv
    exact (((continuous_charPlaq G R).comp (h₁.mul h₂)).sub
      ((continuous_charPlaq G R).comp (h₁.inv.mul h₂))).div_const 2
  exact (h lo continuous_lo).sub (h hi continuous_hi)

theorem continuous_cost (e : Link3D Ms) (l : Word Ms) :
    Continuous (fun U : Ω ↦ pathCost (fun i ↦ area R i U ^ 2 + area R e U ^ 2) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    exact (((continuous_area R i.1).pow 2).add ((continuous_area R e).pow 2)).add ih

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ i, NeZero (Ms i)]

theorem cost_mean {β C : ℝ}
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ area R i U ^ 2) ≤ C)
    (e : Link3D Ms) (l : Word Ms) :
    ymExpect4D G (charPlaq G R) β N
      (fun U ↦ pathCost (fun i ↦ area R i U ^ 2 + area R e U ^ 2) l) ≤
    l.length * (2 * C) := by
  have hs := continuous_charPlaq G R
  induction l with
  | nil =>
    change ymExpect4D G (charPlaq G R) β N (fun _ ↦ (0 : ℝ)) ≤ (↑(0 : ℕ) : ℝ) * (2 * C)
    rw [Aperanton.Peristrophe.ymExpect4D_const hs]
    simp
  | cons i l ih =>
    have ha (j : Link3D Ms) : Continuous (fun U : Ω ↦ area R j U ^ 2) :=
      (continuous_area R j).pow 2
    have h₁ : Continuous (fun U : Ω ↦ area R i.1 U ^ 2 + area R e U ^ 2) :=
      (ha _).add (ha _)
    change ymExpect4D G (charPlaq G R) β N (fun U ↦
      (area R i.1 U ^ 2 + area R e U ^ 2) +
        pathCost (fun j ↦ area R j U ^ 2 + area R e U ^ 2) l) ≤ _
    rw [ymExpect4D_add G hs β _ h₁ (continuous_cost R e l),
      ymExpect4D_add G hs β _ (ha i.1) (ha e),List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h i.1,h e]

theorem perLink_mean {β C : ℝ}
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ area R i U ^ 2) ≤ C)
    (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) (e : Link3D Ms) :
    ymExpect4D G (charPlaq G R) β N (fun U ↦ perLink R l a e U ^ 2) ≤
      16 * C * ((l e).length : ℝ) ^ 2 := by
  let K (U : Ω) := pathCost (fun i ↦ area R i U ^ 2 + area R e U ^ 2) (l e)
  have hf : Continuous (fun U : Ω ↦ perLink R l a e U ^ 2) :=
    (continuous_perLink R l a e).pow 2
  have hg : Continuous (fun U ↦ 8 * ((l e).length : ℝ) * K U) :=
    continuous_const.mul (continuous_cost R e (l e))
  have he := ymExpect4D_mono G (continuous_charPlaq G R) β N hf hg (perLink_bound R l a e)
  rw [ymExpect4D_const_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (cost_mean R h e (l e))
    (by positivity)).trans_eq (by ring))

theorem mismatch_mean {β C : ℝ}
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ area R i U ^ 2) ≤ C)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) :
    ymExpect4D G (charPlaq G R) β N (fun U ↦ mismatch (charPlaq G R) w (rotate l a) U ^ 2) ≤
      (∑ e, w e ^ 2) * (16 * C * ∑ e, ((l e).length : ℝ) ^ 2) := by
  let F (e : Link3D Ms) (U : Ω) := perLink R l a e U ^ 2
  have hf (e) : Continuous (F e) := (continuous_perLink R l a e).pow 2
  have hg : Continuous (fun U : Ω ↦ ∑ e, w e * perLink R l a e U) :=
    continuous_finsetSum _ fun e _ ↦ continuous_const.mul (continuous_perLink R l a e)
  have h₁ : Continuous (fun U : Ω ↦ mismatch (charPlaq G R) w (rotate l a) U ^ 2) :=
    hg.pow 2
  have h₂ : Continuous (fun U ↦ (∑ e, w e ^ 2) * ∑ e, F e U) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ ↦ hf e)
  have hs := continuous_charPlaq G R
  have hu := ymExpect4D_mono G hs β N h₁ h₂ (fun U ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun e ↦ perLink R l a e U))
  rw [ymExpect4D_const_mul,
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ F (fun i _ ↦ hf i)] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun e _ ↦ sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦ perLink_mean R h l a e

theorem transported (hm : 0 < m) {β C : ℝ} (hb : 0 < β)
    (h : ∀ i, ymExpect4D G (charPlaq G R) β N (fun U ↦ area R i U ^ 2) ≤ C)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G) :
    ymExpect4D G (charPlaq G R) β N
        (fun U ↦ measured (charPlaq G R) w (rotate l a) U ^ 2) ≤
      (d / β + 8 * C * ∑ e, ((l e).length : ℝ) ^ 2) * ∑ e, w e ^ 2 := by
  have hh := character_bound R hm hb w (continuous_rotate l a)
  dsimp only at hh
  exact hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mismatch_mean R h w l a) (by norm_num))).trans_eq (by ring))

end Error

/-! ## A uniform bound for the fundamental SU(2) representation -/

section Fundamental

open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

variable {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {m : ℕ} {β : ℝ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

theorem area_sq (hm : 0 < m) (hb : 0 < β) (e : Link3D Ms) :
    ymExpect4D G₂ χ β N (fun U ↦ area su2FundRep e U ^ 2) ≤
      64 / Real.exp 1 ^ 2 / β ^ 2 := by
  have h := su2_plaquette_moment_bound_4D (p := face m e) 0
    (Or.inl rfl) (m := m + 1) rfl (by omega) hb 2
  have he : (fun U : Link4D N → G₂ ↦
      (β * (2 - χ (plaquetteHolonomy4D U (face m e)))) ^ 2) =
      (fun U ↦ β ^ 2 * area su2FundRep e U ^ 2) := by
    funext U
    rw [area,mul_pow]
    norm_num
  rw [he,ymExpect4D_const_mul] at h
  rw [le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]
  refine h.trans_eq ?_
  push_cast
  ring

theorem su2_transport (hm : 0 < m) (hb : 0 < β)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂) :
    β * ymExpect4D G₂ χ β N (fun U ↦ measured χ w (rotate l a) U ^ 2) ≤
      (2 + 512 / Real.exp 1 ^ 2 * (∑ e, ((l e).length : ℝ) ^ 2) / β) * ∑ e, w e ^ 2 := by
  have h := transported su2FundRep hm hb (area_sq hm hb) w l a
  refine (mul_le_mul_of_nonneg_left h hb.le).trans_eq ?_
  push_cast
  field_simp
  ring

theorem su2_uniform (hm : 0 < m) (hb : 0 < β)
    (w : Link3D Ms → ℝ) (l : Link3D Ms → Word Ms) (a : Link3D Ms → G₂)
    (hl : (∑ e, ((l e).length : ℝ) ^ 2) ≤ β) :
    β * ymExpect4D G₂ χ β N (fun U ↦ measured χ w (rotate l a) U ^ 2) ≤
      (2 + 512 / Real.exp 1 ^ 2) * ∑ e, w e ^ 2 := by
  refine (su2_transport hm hb w l a).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (Finset.sum_nonneg fun e _ ↦ sq_nonneg _))
  rw [div_le_iff₀ hb]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Fundamental

end
end Aperanton.ReflectionEstimateForMovingWilsonDirections4D
