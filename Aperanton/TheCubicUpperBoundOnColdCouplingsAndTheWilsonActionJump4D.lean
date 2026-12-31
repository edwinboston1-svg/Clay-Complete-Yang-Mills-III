/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheActionJumpAtTheColdBoundaryOfTheWilsonCurvature4D
import Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.CrossoverColdWindowKantorovichEngine4D
import Aperanton.MeanOverTheGaugeMembersOfAProductOfCharactersOfEverySpinOfBondsOfSU2IsNotNegative4D
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.LatticeSchwingerO4
import Aperanton.AntiphonaMasseySatake
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.TwoSliceVarianceCluster4D
import Aperanton.ClayYangMillsDefs

/-!
# Winding transport and the half-box action increment

On a Wilson torus with all periods 4N, coldness at comparison side 2N
implies β ≤ 7680 N³. To see this, use the trace of a winding line. A
central flip makes its mean zero. Cutting the winding into two reflected
halves gives nonnegative mean in every spin, so the fundamental trace
has second moment at least one. Clustering at the antipode and convexity
at even separations force a change of mean square at least 1/(10N)
in two time steps.

Compare adjacent parallel winding lines at a common base point. The
distance between the transports is bounded by the sum of the plaquette
chords on their strip. The first Wilson moment of each squared chord
then gives a bound quadratic in the length of the line.

Combine the resulting cubic bound with the half-box variance floor.
At the radius R of root 2778 the proposed upper bound (1+β) J(R) R ≤ C T
fails on actual Wilson crossings, including levels tending to zero.
The obstruction comes from the bulk part of the single-box variance.
The signed curvature subtracts the full-box variance.
-/

namespace Aperanton.WilsonLineGap

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.PositivityOfTheSpinCharactersOfBonds4D (spinChar_two char_mul_inv)
open scoped ComplexConjugate

noncomputable section

variable {M : Fin 4 → ℕ}

/-- Reading the last `k` links backwards gives the first `k` links of the reflected field. -/
private theorem winding_cut (U : Link4D M → SU2Group) (k : ℕ) (hk : k ≤ M 0) :
    axisPathHolonomy U 0 (M 0) 0 =
      axisPathHolonomy U 0 (M 0 - k) 0 * (axisPathHolonomy (reflLinkConfig0 U) 0 k 0)⁻¹ := by
  induction k with
  | zero => simp [axisPathHolonomy]
  | succ k ih =>
    have hi : M 0 - k = M 0 - (k + 1) + 1 := by omega
    have hr : reflLinkPerm0 (iterShiftSite 0 k (0 : Site4D M), 0) =
        (iterShiftSite 0 (M 0 - (k+1)) 0, 0) := by
      rw [reflLinkPerm0_apply]
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      funext i
      by_cases h : i = 0
      · subst i
        rw [Function.update_self, iterShiftSite_self, iterShiftSite_self, Pi.zero_apply,
          zero_add, zero_add, Nat.cast_sub hk, ZMod.natCast_self, Nat.cast_add, Nat.cast_one]
        ring
      · rw [Function.update_of_ne h, iterShiftSite_of_ne h, iterShiftSite_of_ne h]
    have hl : reflLinkConfig0 U (iterShiftSite 0 k 0, 0) =
        (U (iterShiftSite 0 (M 0 - (k+1)) 0, 0))⁻¹ := by
      simp only [reflLinkConfig0, ↓reduceIte, hr]
    rw [ih (by omega), hi, axisPathHolonomy, axisPathHolonomy,
      hl, mul_inv_rev, inv_inv, mul_assoc]

private theorem winding_continuous (k : ℕ) :
    Continuous fun U : Link4D M → SU2Group ↦ axisPathHolonomy U 0 k 0 := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (continuous_apply _)

variable [∀ μ, NeZero (M μ)]

private theorem winding_support {n : ℕ} (hM : M 0 = 2 * n) (hn : 0 < n)
    (U V : Link4D M → SU2Group) (h : ∀ e : Link4D M, ¬ isNegHalfLink n e → U e = V e)
    (k : ℕ) (hk : k ≤ n) :
    axisPathHolonomy U 0 k 0 = axisPathHolonomy V 0 k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [axisPathHolonomy, axisPathHolonomy, ih (by omega)]
    congr 1
    apply h
    apply SiteReflectionSchwarz4D.not_isNegHalfLink_of_time hM hn (m := k)
      (by omega) (by omega) _ (by intros; omega)
    simp [iterShiftSite_self]

/-- In each SU(2) spin the real character of a full time winding has nonnegative mean.
The two halves contribute a matrix entry and its complex conjugate, so the real and
imaginary parts are each covered by site reflection positivity. -/
theorem winding_spin_nonneg {n : ℕ} (hM : M 0 = 2 * n) (hn : 0 < n) (β : ℝ) (m : ℕ) :
    0 ≤ ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β M
      (fun U ↦ spinChar m (axisPathHolonomy U 0 (M 0) 0)) := by
  let P := Fin (m + 1) × Fin (m + 1)
  let A (p : P) (u : SU2Group) := (spinRep m).ρ u p.1 p.2
  let H (U : Link4D M → SU2Group) := axisPathHolonomy U 0 n 0
  let Q (f : SU2Group → ℝ) (U : Link4D M → SU2Group) := f (H (reflLinkConfig0 U)) * f (H U)
  let B (p : P) (U : Link4D M → SU2Group) :=
    Q (fun u ↦ (A p u).re) U + Q (fun u ↦ (A p u).im) U
  have e : (fun U : Link4D M → SU2Group ↦ spinChar m (axisPathHolonomy U 0 (M 0) 0)) =
      fun U ↦ ∑ p : P, B p U := by
    funext U
    have he : axisPathHolonomy U 0 (M 0) 0 = H U * (H (reflLinkConfig0 U))⁻¹ := by
      have h := winding_cut U n (by omega)
      rw [show M 0 - n = n by omega] at h
      exact h
    rw [he, ← Complex.ofReal_re (spinChar m _), ← spinRep_char, char_mul_inv, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [B, Q, A, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  have cQ (f : SU2Group → ℝ) (hf : Continuous f) : Continuous (Q f) :=
    let cH : Continuous H := winding_continuous n
    ((hf.comp cH).comp (WilsonTimeSymmetries4D.continuous_reflLinkConfig0 SU2Group)).mul
      (hf.comp cH)
  have hQ (f : SU2Group → ℝ) (hf : Continuous f) :
      0 ≤ ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β M (Q f) :=
    ymExpect4D_site_reflection_positive SU2Group hM hn hs su2GaugeCarrier.wilsonPlaq_conj
      su2GaugeCarrier.wilsonPlaq_inv β (hf.comp (winding_continuous n))
      (fun U V h ↦ congrArg f (winding_support hM hn U V h n le_rfl))
  have cr (p : P) : Continuous fun u ↦ (A p u).re :=
    Complex.continuous_re.comp ((spinRep m).ρ_cont p.1 p.2)
  have ci (p : P) : Continuous fun u ↦ (A p u).im :=
    Complex.continuous_im.comp ((spinRep m).ρ_cont p.1 p.2)
  rw [e, Peristrophe.ymExpect4D_sum hs β Finset.univ B
    (fun p _ ↦ (cQ _ (cr p)).add (cQ _ (ci p)))]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  unfold B
  rw [WilsonTimeSymmetries4D.ymExpect4D_add SU2Group hs β M (cQ _ (cr p)) (cQ _ (ci p))]
  exact add_nonneg (hQ _ (cr p)) (hQ _ (ci p))

/-- The fundamental character squared is one plus the spin-one character. -/
theorem line_sq_floor {n : ℕ} (hM : M 0 = 2 * n) (hn : 0 < n) (β : ℝ) :
    1 ≤ ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β M
      (fun U ↦ charPlaq SU2Group su2FundRep (axisPathHolonomy U 0 (M 0) 0) ^ 2) := by
  have h := winding_spin_nonneg hM hn β 2
  have hs := su2GaugeCarrier.continuous_wilsonPlaq
  have hc : Continuous fun U : Link4D M → SU2Group ↦
      charPlaq SU2Group su2FundRep (axisPathHolonomy U 0 (M 0) 0) ^ 2 :=
    ((continuous_charPlaq SU2Group su2FundRep).comp (winding_continuous (M 0))).pow 2
  simp only [spinChar_two] at h
  rw [Peristrophe.ymExpect4D_sub hs β hc (continuous_const (y := (1 : ℝ))),
    Peristrophe.ymExpect4D_const hs] at h
  exact sub_nonneg.mp h

end
end Aperanton.WilsonLineGap

namespace Aperanton.WilsonLineGap

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mem_center)
open Aperanton.AntiphonaMasseySatake (centralHyperplaneFlip4D torus4d_twisted_flux_fourier_duality)
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
  (axisPathHolonomy iterShiftSite iterShiftSite_self)
open private continuous_axisPathHolonomy from
  Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D (chi_negOne_mul)
open Aperanton.MonopoleFreeOpenCylinder4D (ymExpect4D_perm_axes)

noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

private theorem axis_flip {M : Fin 4 → ℕ} [∀ i, NeZero (M i)]
    (μ : Fin 4) (x : Site4D M) (U : Link4D M → G) :
    axisPathHolonomy (centralHyperplaneFlip4D μ (x μ) su2NegOne U) μ (M μ) x =
      su2NegOne * axisPathHolonomy U μ (M μ) x := by
  suffices ∀ n : ℕ, 0 < n → n ≤ M μ →
      axisPathHolonomy (centralHyperplaneFlip4D μ (x μ) su2NegOne U) μ n x =
        su2NegOne * axisPathHolonomy U μ n x from this (M μ) (NeZero.pos _) le_rfl
  intro n hn hm
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp [axisPathHolonomy, iterShiftSite, centralHyperplaneFlip4D]
    have hne : iterShiftSite μ m x μ ≠ x μ := by
      rw [iterShiftSite_self]
      intro he
      have hd := (ZMod.natCast_eq_zero_iff m (M μ)).mp (add_eq_left.mp he)
      exact (Nat.not_le_of_lt hm) (Nat.le_of_dvd hp hd)
    rw [axisPathHolonomy, axisPathHolonomy, ih hp (Nat.le_of_succ_le hm)]
    simp [centralHyperplaneFlip4D, hne, mul_assoc]

/-- A single winding crosses the central hyperplane once, for every side length. -/
theorem axis_trace_zero (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (μ : Fin 4) (b : ℝ)
    (x : Site4D M) :
    ymExpect4D G su2GaugeCarrier.wilsonPlaq b M
      (fun U ↦ χ (axisPathHolonomy U μ (M μ) x)) = 0 := by
  have hz : ∀ g : G, su2NegOne * g = g * su2NegOne :=
    fun g ↦ (Subgroup.mem_center_iff.mp su2NegOne_mem_center g).symm
  obtain ⟨hmp, -, hw, -⟩ := torus4d_twisted_flux_fourier_duality.1
    M μ (x μ) su2NegOne hz su2GaugeCarrier.wilsonPlaq b
  let f := fun U : Link4D M → G ↦ wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq b U *
    χ (axisPathHolonomy U μ (M μ) x)
  have hf : Continuous f := (continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) b).mul
      ((continuous_charPlaq G su2FundRep).comp (continuous_axisPathHolonomy G μ (M μ) x))
  have hi := integral_map (μ := linkHaar4D G M) hmp.measurable.aemeasurable
    (f := f) (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  have he : (fun U ↦ f (centralHyperplaneFlip4D μ (x μ) su2NegOne U)) = fun U ↦ -f U := by
    funext U
    unfold f
    rw [hw, axis_flip, chi_negOne_mul, mul_neg]
  rw [hmp.map_eq, he, integral_neg] at hi
  unfold ymExpect4D
  exact div_eq_zero_iff.mpr (Or.inl (show ∫ U, f U ∂(linkHaar4D G M) = 0 by linarith))

private theorem axis_perm {M : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (μ : Fin 4)
    (U : Link4D (M ∘ σ) → G) (n : ℕ) :
    axisPathHolonomy (permLinkConfig G (N := M) σ U) (σ μ) n 0 =
      axisPathHolonomy U μ n 0 := by
  have h (k : ℕ) : permSitePull (N := M) σ (iterShiftSite (σ μ) k 0) =
      iterShiftSite μ k 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterShiftSite, permSitePull_shift, ih, iterShiftSite]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axisPathHolonomy, axisPathHolonomy, ih, permLinkConfig_apply, h]

private theorem square_perm (M : Fin 4 → ℕ) [∀ i, NeZero (M i)]
    (σ : Equiv.Perm (Fin 4)) (h : M ∘ σ = M) (μ : Fin 4) (b : ℝ) :
    ymExpect4D G su2GaugeCarrier.wilsonPlaq b M
      (fun U ↦ χ (axisPathHolonomy U (σ μ) (M (σ μ)) 0) ^ 2) =
    ymExpect4D G su2GaugeCarrier.wilsonPlaq b M
      (fun U ↦ χ (axisPathHolonomy U μ (M μ) 0) ^ 2) := by
  let _ : ∀ i, NeZero ((M ∘ σ) i) := fun i ↦ inferInstanceAs (NeZero (M (σ i)))
  let v := fun (T : Fin 4 → ℕ) [∀ i, NeZero (T i)] ↦ ymExpect4D G su2GaugeCarrier.wilsonPlaq b T
    (fun U ↦ χ (axisPathHolonomy U μ (T μ) 0) ^ 2)
  have he (T : Fin 4 → ℕ) [∀ i, NeZero (T i)] (e : T = M) : v T = v M := by
    subst T
    rfl
  refine Eq.trans (ymExpect4D_perm_axes G (charPlaq_inv G su2FundRep) b M σ _).symm ?_
  simp_rw [axis_perm]
  exact he (M ∘ σ) h

/-- All winding directions have the same second moment on the full torus. -/
theorem axis_trace_square (L : ℕ) [NeZero L] (b : ℝ) :
    ymExpect4D G su2GaugeCarrier.wilsonPlaq b (boxFull4D L)
      (fun U ↦ χ (axisPathHolonomy U 0 (boxFull4D L 0) 0) ^ 2) =
    ymExpect4D G su2GaugeCarrier.wilsonPlaq b (boxFull4D L)
      (fun U ↦ χ (axisPathHolonomy U 1 (boxFull4D L 1) 0) ^ 2) := by
  have h : boxFull4D L ∘ Equiv.swap (0 : Fin 4) 1 = boxFull4D L := by
    funext i
    fin_cases i <;> rfl
  simpa only [Equiv.swap_apply_right] using
    square_perm (boxFull4D L) (Equiv.swap 0 1) h 1 b

end
end Aperanton.WilsonLineGap

namespace Aperanton.WilsonLineGap

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.WilsonSlabCluster4D
open Aperanton.TwoSliceVarianceCluster4D
open Aperanton.ColdCubeVarianceRate4D (swapDefect4D_eq_exactAxis0Defect_cubeRep)

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
variable (N : ℕ) [NeZero N]
local notation "L" => (2 * (2 * N))
local notation "M" => (fun _ : Fin 3 ↦ L)
local notation "P" => cons4 L M
local notation "Ω" => (Link4D P → G)
local notation "X" => (Link3D M → G)
local notation "E" => ymExpect4D G χ

private def linePair (b : ℝ) (F : X → ℝ) (t : ℕ) :=
  E b P (fun U ↦ F (sliceAt 0 U) * F (sliceAt (t : ZMod L) U))

private theorem pair_reflect (b : ℝ) (F : X → ℝ) (j k : ℕ) :
    E b P (fun U ↦ F (sliceAt (j : ZMod L) (reflLinkConfig0 U)) *
      F (sliceAt (k : ZMod L) U)) = linePair N b F (j + k) := by
  rw [← ymExpect4D_shift0Conf G χ b P (j : ℤ)
    (fun U ↦ F (sliceAt (j : ZMod L) (reflLinkConfig0 U)) * F (sliceAt (k : ZMod L) U))]
  unfold linePair
  congr 1
  funext U
  simp only [sliceAt_reflLinkConfig0, sliceAt_shift0Conf, Int.cast_natCast,
    neg_add_cancel, Nat.cast_add, add_comm (k : ZMod L)]

private theorem slice_support {k : ℕ} (hk : k ≤ 2 * N) (U V : Ω)
    (h : ∀ e : Link4D P, ¬ isNegHalfLink (2 * N) e → U e = V e) :
    sliceAt (k : ZMod L) U = sliceAt (k : ZMod L) V := by
  funext e
  apply h
  refine not_isNegHalfLink_of_time (N := P) (n := 2 * N) rfl (by have := NeZero.pos N; omega)
    (m := k) (by omega) (by omega) ?_ (fun h ↦ (Fin.succ_ne_zero _ h).elim)
  change (k : ZMod L) = ((k : ℤ) : ZMod L)
  exact (Int.cast_natCast k).symm

private theorem pair_convex (b : ℝ) (F : X → ℝ) (hf : Continuous F)
    (k : ℕ) (hk : k + 2 ≤ 2 * N) :
    2 * linePair N b F (2 * (k + 1)) ≤
      linePair N b F (2 * k) + linePair N b F (2 * (k + 2)) := by
  let f : ℕ → Ω → ℝ := fun i U ↦ F (sliceAt (i : ZMod L) U)
  have cf (i : ℕ) : Continuous (f i) := hf.comp (continuous_sliceAt _)
  have cr (i : ℕ) : Continuous (fun U : Ω ↦ f i (reflLinkConfig0 U)) :=
    (cf i).comp (continuous_reflLinkConfig0 G)
  have hrp := ymExpect4D_site_reflection_positive G (N := P) (n := 2 * N) rfl
    (by have := NeZero.pos N; omega) (continuous_charPlaq G R) (charPlaq_conj G R)
    (charPlaq_inv G R) b ((cf k).sub (cf (k+2))) (by
      intro U V h
      simp only [Pi.sub_apply, f]
      rw [slice_support N (show k ≤ 2 * N by omega) U V h, slice_support N hk U V h])
  have cp (i j : ℕ) : Continuous (fun U : Ω ↦ f i (reflLinkConfig0 U) * f j U) :=
    (cr i).mul (cf j)
  have he := OneStep4D.expect_lin4 (continuous_charPlaq G R) b
    (cp k k) (cp k (k+2)) (cp (k+2) k) (cp (k+2) (k+2)) 1 (-1) (-1) 1
  have hp : (fun U : Ω ↦ (f k (reflLinkConfig0 U) - f (k+2) (reflLinkConfig0 U)) *
      (f k U - f (k+2) U)) =
      fun U ↦ 1 * (f k (reflLinkConfig0 U) * f k U) +
        -1 * (f k (reflLinkConfig0 U) * f (k+2) U) +
        -1 * (f (k+2) (reflLinkConfig0 U) * f k U) +
        1 * (f (k+2) (reflLinkConfig0 U) * f (k+2) U) := by
    funext U
    ring
  simp only [Pi.sub_apply] at hrp
  rw [hp, he] at hrp
  unfold f at hrp
  rw [pair_reflect, pair_reflect, pair_reflect, pair_reflect,
    show k + k = 2 * k by omega,
    show k + (k + 2) = 2 * (k + 1) by omega,
    show (k + 2) + k = 2 * (k + 1) by omega,
    show (k + 2) + (k + 2) = 2 * (k + 2) by omega] at hrp
  linarith only [hrp]

private theorem chord (b : ℝ) (F : X → ℝ) (hf : Continuous F) :
    linePair N b F 0 - linePair N b F (2 * N) ≤
      (N : ℝ) * (linePair N b F 0 - linePair N b F 2) := by
  let C := fun j ↦ linePair N b F (2 * j)
  have hstep (k : ℕ) (hk : k ≤ N) : C k - C (k + 1) ≤ C 0 - C 1 := by
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
      have hh : 2 * C (j + 1) ≤ C j + C (j + 2) := pair_convex N b F hf j (by omega)
      linarith only [hh, ih (by omega)]
  have hsum (k : ℕ) (hk : k ≤ N) : C 0 - C k ≤ (k : ℝ) * (C 0 - C 1) := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), hstep j (by omega)]
  exact hsum N le_rfl

private theorem exp_bar {a y : ℝ} (ha : a ≤ 1 / 80) (hp : 0 ≤ a) (hy : 3 / 4 ≤ y) :
    Real.exp a - 1 ≤ 1 / 79 ∧ (Real.exp a - 1) ^ y ≤ 1 / 16 := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  have h₂ : Real.exp a - 1 ≤ 1 / 79 := by
    linarith only [h₁, mul_le_mul_of_nonneg_left ha (Real.exp_pos a).le]
  have h₃ := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hp)
  refine ⟨h₂, (Real.rpow_le_rpow h₃ h₂ (by linarith : 0 ≤ y)).trans
    ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 79)
      (by norm_num) hy).trans ?_)⟩
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 79),
    show (3 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

set_option maxHeartbeats 600000 in
-- The cluster estimate expands two tensor products before the numerical comparison.
private theorem antipode (hN : 8 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (ha : swapDefect4D G χ b (2 * N) ≤ 1 / 80) (F : X → ℝ) (hf : Continuous F)
    (hg : ∀ g V, F (gauge3D g V) = F V) (hlim : ∀ V, |F V| ≤ 2)
    (hzero : E b P (fun U ↦ F (sliceAt 0 U)) = 0) :
    linePair N b F (2 * N) ≤ 9 / 10 := by
  let f : Unit → SliceObs G M := fun _ ↦
    ⟨fun _ ↦ 1, continuous_const, fun _ _ ↦ rfl, 1, fun _ ↦ by norm_num⟩
  let g : Unit → SliceObs G M := fun _ ↦ ⟨F, hf, hg, 2, hlim⟩
  have hfg (V W : X) : tensorSum f g V W = F W := by simp [tensorSum, f, g]
  have hfg' (V W : X) : |tensorSum f g V W| ≤ 2 := by rw [hfg]; exact hlim W
  have hex := swapDefect4D_eq_exactAxis0Defect_cubeRep G R hb (2 * N)
  have ha' := ColdCubeVarianceRate4D.lt_log_two_of_le_bar ha
  rw [hex] at ha'
  let h := 2 * N - 4
  let l := 2 * N - 1
  have hc := wilson_twoSlice_variance_cluster G R hb M (2*N) L ha' f g
    (by norm_num) hfg' 0 1 h l (by unfold h l; omega) (by unfold l; omega)
  have hm : E b P (meanFn (tensorSum f g) 0) = 0 := by
    unfold meanFn
    simp only [hfg]
    simpa only [sliceAt_shift0Conf, zero_add, Int.cast_one, Nat.cast_one] using
      (ymExpect4D_shift0Conf G χ b P 1 (fun U ↦ F (sliceAt 0 U))).trans hzero
  have hp (k : ℕ) : E b P (pairFn (tensorSum f g) 0 k) =
      linePair N b F (3 + k) := by
    unfold pairFn linePair
    simp only [hfg, show 2 * 0 + 3 = (3 : ℕ) by decide]
  have hl : (l + 1) / (2 * N) = 1 := by
    rw [show l + 1 = 2 * N by unfold l; omega, Nat.div_self (by omega)]
  rw [hm, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero, hp, hp,
    show 3 + (1 + h) = 2 * N by unfold h; omega, hl, pow_one, ← hex] at hc
  have hfour : linePair N b F (3 + 1) ≤ 4 := by
    unfold linePair
    have c : Continuous (fun U : Ω ↦ F (sliceAt 0 U) *
        F (sliceAt ((↑(3 + 1 : ℕ)) : ZMod L) U)) :=
      (hf.comp (continuous_sliceAt 0)).mul (hf.comp (continuous_sliceAt _))
    refine (le_abs_self _).trans (abs_ymExpect4D_le G (continuous_charPlaq G R) b P c ?_)
    intro U
    rw [abs_mul]
    exact (mul_le_mul (hlim _) (hlim _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : 3 / 4 ≤ (h : ℝ) / ((2 * N : ℕ) : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2 * N))]
    have hz : (3 : ℝ) * ((2 * N : ℕ) : ℝ) ≤ 4 * (h : ℝ) := by
      exact_mod_cast (show 3 * (2*N) ≤ 4 * h by unfold h; omega)
    linarith only [hz]
  have hn := (interfaceICrit_swapDefect4D_char G R).hA_nonneg b (2 * N)
  obtain ⟨h₁,h₂⟩ := exp_bar ha hn he
  have ht := Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hn))
    ((h : ℝ) / ((2 * N : ℕ) : ℝ))
  linarith only [(le_abs_self _).trans hc, h₁, h₂, mul_le_mul_of_nonneg_left hfour ht]

set_option maxHeartbeats 600000 in
-- Four products and the shifted square share the same expectation on the full torus.
private theorem line_gap_flat (hN : 8 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (ha : swapDefect4D G χ b (2 * N) ≤ 1 / 80) (F : X → ℝ) (hf : Continuous F)
    (hg : ∀ g V, F (gauge3D g V) = F V) (hlim : ∀ V, |F V| ≤ 2)
    (hzero : E b P (fun U ↦ F (sliceAt 0 U)) = 0)
    (hvar : 1 ≤ E b P (fun U ↦ F (sliceAt 0 U) ^ 2)) :
    1 / 10 ≤ (N : ℝ) * E b P (fun U ↦ (F (sliceAt 0 U) - F (sliceAt 2 U)) ^ 2) := by
  let f : ZMod L → Ω → ℝ := fun i U ↦ F (sliceAt i U)
  have cp (i j : ZMod L) : Continuous (fun U : Ω ↦ f i U * f j U) :=
    (hf.comp (continuous_sliceAt i)).mul (hf.comp (continuous_sliceAt j))
  have he := OneStep4D.expect_lin4 (continuous_charPlaq G R) b
    (cp 0 0) (cp 0 2) (cp 0 2) (cp 2 2) 1 (-1) (-1) 1
  have hd : E b P (fun U ↦ (F (sliceAt 0 U) - F (sliceAt 2 U)) ^ 2) =
      2 * (linePair N b F 0 - linePair N b F 2) := by
    have hp : (fun U : Ω ↦ (F (sliceAt 0 U) - F (sliceAt 2 U)) ^ 2) =
        fun U ↦ 1 * (f 0 U * f 0 U) + -1 * (f 0 U * f 2 U) +
          -1 * (f 0 U * f 2 U) + 1 * (f 2 U * f 2 U) := by
      funext U
      unfold f
      ring
    have hs : E b P (fun U ↦ f 2 U * f 2 U) = E b P (fun U ↦ f 0 U * f 0 U) := by
      simpa only [f, sliceAt_shift0Conf, Int.cast_ofNat, zero_add] using
        ymExpect4D_shift0Conf G χ b P 2 (fun U ↦ F (sliceAt 0 U) * F (sliceAt 0 U))
    rw [hp, he, hs]
    simp only [linePair, f, Nat.cast_zero, Nat.cast_ofNat]
    ring
  have h₀ : 1 ≤ linePair N b F 0 := by
    simpa only [linePair, Nat.cast_zero, sq] using hvar
  rw [hd]
  linarith only [h₀, antipode N hN hb ha F hf hg hlim hzero, chord N b F hf]

private theorem line_gap_side (Ms : Fin 3 → ℕ)
    [∀ i, NeZero (cons4 L Ms i)] (hMs : Ms = M)
    (hN : 8 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (ha : swapDefect4D G χ b (2 * N) ≤ 1 / 80)
    (F : (Link3D Ms → G) → ℝ) (hf : Continuous F)
    (hg : ∀ g V, F (gauge3D g V) = F V) (hlim : ∀ V, |F V| ≤ 2)
    (hzero : E b (cons4 L Ms) (fun U ↦ F (sliceAt 0 U)) = 0)
    (hvar : 1 ≤ E b (cons4 L Ms) (fun U ↦ F (sliceAt 0 U) ^ 2)) :
    1 / 10 ≤ (N : ℝ) * E b (cons4 L Ms) (fun U ↦
      (F (sliceAt 0 U) - F (sliceAt 2 U)) ^ 2) := by
  subst Ms
  exact line_gap_flat N hN hb ha F hf hg hlim hzero hvar

/-- Site reflection propagates the loss of correlation at the antipode to
a lower bound on the mean square difference over two steps. -/
theorem slice_gap (hN : 8 ≤ N) {b : ℝ} (hb : 0 ≤ b)
    (ha : swapDefect4D G χ b (2 * N) ≤ 1 / 80)
    (F : (Link3D ![L, L, L] → G) → ℝ) (hf : Continuous F)
    (hg : ∀ g V, F (gauge3D g V) = F V) (hlim : ∀ V, |F V| ≤ 2)
    (hzero : E b (boxFull4D (2 * N)) (fun U ↦ F (sliceAt (0 : ZMod L) U)) = 0)
    (hvar : 1 ≤ E b (boxFull4D (2 * N)) (fun U ↦ F (sliceAt (0 : ZMod L) U) ^ 2)) :
    1 / 10 ≤ (N : ℝ) * E b (boxFull4D (2 * N)) (fun U ↦
      (F (sliceAt (0 : ZMod L) U) - F (sliceAt (2 : ZMod L) U)) ^ 2) := by
  let _ : ∀ i, NeZero (cons4 L ![L, L, L] i) := instNeZeroBoxFull4D (2 * N)
  exact line_gap_side N ![L, L, L] (by funext i; fin_cases i <;> rfl)
    hN hb ha F hf hg hlim hzero hvar

end
end Aperanton.WilsonLineGap

namespace Aperanton.WilsonLineGap

open Finset
open Aperanton.ContinuumRungBridge4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D (su2_plaquette_moment_bound_4D)
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe (ymExpect4D_sum)
open private su2ChordDist_one_ccwk from Aperanton.CrossoverColdWindowKantorovichEngine4D

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "D" => su2ChordDist

private theorem strip_distance (u v : G) : D u v = Real.sqrt (2 - χ (u * v⁻¹)) := by
  rw [← (su2ChordDist_biinvariant_and_inv v⁻¹ u v).2.1,mul_inv_cancel,
    su2ChordDist_isBoundedPseudometric.2.1, su2ChordDist_one_ccwk]

section Strip
variable {B : Fin 4 → ℕ} [∀ i, NeZero (B i)]
local notation "Ω" => Link4D B → G
local notation "W" => fun x : Site4D B ↦ fun U : Ω ↦ χ (axisPathHolonomy U 1 (B 1) x)
local notation "up" => fun x : Site4D B ↦ shiftSite4D x 0

private def face (x : Site4D B) (j : ℕ) : Plaquette4D B :=
  (iterShiftSite 1 j x,⟨(0,1),by decide⟩)

private def debit (x : Site4D B) (j : ℕ) (U : Ω) : ℝ :=
  2 - χ (plaquetteHolonomy4D U (face x j))

omit [∀ i, NeZero (B i)] in
private theorem along_up (x : Site4D B) (j : ℕ) :
    iterShiftSite 1 j (up x) = up (iterShiftSite 1 j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterShiftSite,ih,iterShiftSite]
    exact shiftSite4D_comm _ (by decide)

omit [∀ i, NeZero (B i)] in
private theorem close_line (x : Site4D B) : iterShiftSite 1 (B 1) x = x := by
  funext i
  by_cases h : i = 1
  · subst i
    rw [iterShiftSite_self,ZMod.natCast_self,add_zero]
  exact iterShiftSite_of_ne h _ _

omit [∀ i, NeZero (B i)] in
private theorem strip_chords (x : Site4D B) (U : Ω) (n : ℕ) :
    D (U (x,0) * axisPathHolonomy U 1 n (up x))
      (axisPathHolonomy U 1 n x * U (iterShiftSite 1 n x,0)) ≤
      ∑ j ∈ range n, Real.sqrt (debit x j U) := by
  induction n with
  | zero =>
    simp only [axisPathHolonomy,iterShiftSite,mul_one,one_mul,sum_range_zero]
    rw [strip_distance,mul_inv_cancel,Aperanton.CentreFluxSU2Sectors4D.charPlaq_one,
      sub_self,Real.sqrt_zero]
  | succ n ih =>
    let y := iterShiftSite 1 n x
    let P := axisPathHolonomy U 1 n x
    let v := U (up y,1)
    let w := U (y,1) * U (shiftSite4D y 1,0)
    have hface : D (U (y,0) * v) w = Real.sqrt (debit x n U) := by
      rw [strip_distance]
      unfold w v debit face plaquetteHolonomy4D
      rw [mul_inv_rev,← mul_assoc]
    rw [axisPathHolonomy,axisPathHolonomy,along_up,iterShiftSite,← mul_assoc,
      mul_assoc (axisPathHolonomy U 1 n x),sum_range_succ]
    refine (su2ChordDist_isBoundedPseudometric.2.2.1 _
      (P * U (y,0) * v) _).trans (add_le_add ?_ ?_)
    · exact ((su2ChordDist_biinvariant_and_inv v _ _).2.1).trans_le ih
    · rw [mul_assoc P]
      exact ((su2ChordDist_biinvariant_and_inv P _ _).1).trans_le hface.le

omit [∀ i, NeZero (B i)] in
private theorem strip_pointwise (x : Site4D B) (U : Ω) :
    (W x U - W (up x) U) ^ 2 ≤
      4 * (B 1 : ℝ) * ∑ j ∈ range (B 1), debit x j U := by
  let h := U (x,0)
  let g := axisPathHolonomy U 1 (B 1) (up x)
  let f := axisPathHolonomy U 1 (B 1) x
  have hstrip := strip_chords x U (B 1)
  rw [close_line] at hstrip
  have h₁ := charPlaq_su2_lip_su2ChordDist (h * g * h⁻¹) f
  rw [charPlaq_conj,← (su2ChordDist_biinvariant_and_inv h _ _).2.1,
    inv_mul_cancel_right] at h₁
  have hl := h₁.trans (mul_le_mul_of_nonneg_left hstrip (by norm_num))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,mul_pow,sub_sq_comm] at hh
  have hs := sq_sum_le_card_mul_sum_sq (s := range (B 1)) (f := fun j ↦ Real.sqrt (debit x j U))
  rw [card_range] at hs
  have hd (j : ℕ) : 0 ≤ debit x j U := by
    have he := abs_charPlaq_le_dim G su2FundRep (plaquetteHolonomy4D U (face x j))
    rw [Nat.cast_ofNat] at he
    exact sub_nonneg.mpr ((le_abs_self _).trans he)
  simp_rw [Real.sq_sqrt (hd _)] at hs
  change (χ f - χ g) ^ 2 ≤ _
  exact hh.trans ((mul_le_mul_of_nonneg_left hs (sq_nonneg 2)).trans_eq (by ring))

omit [∀ i, NeZero (B i)] in
private theorem path_continuous (x : Site4D B) (n : ℕ) :
    Continuous (fun U : Ω ↦ axisPathHolonomy U 1 n x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

omit [∀ i, NeZero (B i)] in
private theorem line_continuous (x : Site4D B) : Continuous (W x) :=
  (continuous_charPlaq G su2FundRep).comp (path_continuous x _)

/-- Mean square of a one-step change in a winding character on the
interacting torus. The constant is independent of the other two periods. -/
theorem strip (x : Site4D B) {m : ℕ} (hB : B 0 = 2 * m) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    b * ymExpect4D G χ b B (fun U ↦ (W x U - W (up x) U) ^ 2) ≤ 12 * (B 1 : ℝ) ^ 2 := by
  have hc := continuous_charPlaq G su2FundRep
  have hd (j : ℕ) : Continuous (debit x j) :=
    continuous_const.sub (hc.comp (continuous_plaquetteHolonomy4D G (face x j)))
  have hq := ymExpect4D_mono G hc b B
    (((line_continuous x).sub (line_continuous (up x))).pow 2)
    (continuous_const.mul (continuous_finsetSum (range (B 1)) (fun j _ ↦ hd j)))
    (strip_pointwise x)
  change ymExpect4D G χ b B (fun U ↦ (W x U - W (up x) U) ^ 2) ≤
    ymExpect4D G χ b B (fun U ↦ 4 * (B 1 : ℝ) * ∑ j ∈ range (B 1), debit x j U) at hq
  rw [ymExpect4D_const_mul G χ b B _ (fun U ↦ ∑ j ∈ range (B 1), debit x j U),
    ymExpect4D_sum hc b (range (B 1)) (debit x) (fun j _ ↦ hd j)] at hq
  have hp (j : ℕ) : b * ymExpect4D G χ b B (debit x j) ≤ 3 := by
    have h := su2_plaquette_moment_bound_4D (p := face x j) 0 (Or.inl rfl) hB hm hb 1
    simp only [pow_one,Nat.cast_one] at h
    rw [← ymExpect4D_const_mul]
    refine h.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  refine (mul_le_mul_of_nonneg_left hq hb.le).trans ?_
  rw [mul_left_comm b,mul_sum]
  have hh := sum_le_sum (s := range (B 1)) (fun j _ ↦ hp j)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * (B 1 : ℝ))).trans_eq (by ring)

/-- The two-step difference used by site reflection. -/
theorem double_strip (x : Site4D B) {m : ℕ} (hB : B 0 = 2 * m) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    b * ymExpect4D G χ b B (fun U ↦ (W x U - W (up (up x)) U) ^ 2) ≤ 48 * (B 1 : ℝ) ^ 2 := by
  let f := fun U : Ω ↦ (W x U - W (up x) U) ^ 2
  let g := fun U : Ω ↦ (W (up x) U - W (up (up x)) U) ^ 2
  have hf : Continuous f := ((line_continuous _).sub (line_continuous _)).pow 2
  have hg : Continuous g := ((line_continuous _).sub (line_continuous _)).pow 2
  have hc := continuous_charPlaq G su2FundRep
  have hh := ymExpect4D_mono G hc b B
    (((line_continuous x).sub (line_continuous (up (up x)))).pow 2)
    (continuous_const.mul (hf.add hg)) (show ∀ U, (W x U - W (up (up x)) U) ^ 2 ≤
      2 * (f U + g U) from fun U ↦ by
        unfold f g
        linarith only [sq_nonneg (W x U - 2 * W (up x) U + W (up (up x)) U)])
  change ymExpect4D G χ b B (fun U ↦ (W x U - W (up (up x)) U) ^ 2) ≤
    ymExpect4D G χ b B (fun U ↦ 2 * (f U + g U)) at hh
  rw [ymExpect4D_const_mul G χ b B 2 (fun U ↦ f U + g U),
    ymExpect4D_add G hc b B hf hg] at hh
  have h₁ : b * ymExpect4D G χ b B f ≤ _ := strip x hB hm hb
  have h₂ : b * ymExpect4D G χ b B g ≤ _ := strip (up x) hB hm hb
  linarith only [mul_le_mul_of_nonneg_left hh hb.le,h₁,h₂]

end Strip

section Spatial
variable {M : Fin 3 → ℕ}

private def pos3 (n : ℕ) : Site3D M := Function.update 0 0 (n : ZMod (M 0))

private theorem step_pos (n : ℕ) :
    shiftSite3D (pos3 (M := M) n) 0 = pos3 (n + 1) := by
  unfold shiftSite3D pos3
  simp only [Function.update_self,Function.update_idem,Nat.cast_add,Nat.cast_one]

private theorem end_pos : pos3 (M := M) (M 0) = 0 := by
  unfold pos3
  rw [ZMod.natCast_self]
  exact Function.update_eq_self _ _

private def prod3 (V : Link3D M → G) : ℕ → G
  | 0 => 1
  | j + 1 => prod3 V j * V (pos3 j,0)

private def test3 (V : Link3D M → G) : ℝ := χ (prod3 V (M 0))

private theorem test3_cont : Continuous (test3 (M := M)) := by
  have hc (n : ℕ) : Continuous fun V : Link3D M → G ↦ prod3 V n := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (continuous_apply _)
  exact (continuous_charPlaq G su2FundRep).comp (hc _)

private theorem test3_gauge (g : Site3D M → G) (V : Link3D M → G) :
    test3 (gauge3D g V) = test3 V := by
  have he (n : ℕ) :
      prod3 (gauge3D g V) n = g (pos3 0) * prod3 V n * (g (pos3 n))⁻¹ := by
    induction n with
    | zero => simp [prod3]
    | succ n ih =>
      rw [prod3,ih,prod3]
      unfold gauge3D
      dsimp only
      rw [step_pos]
      group
  have h0 : pos3 (M := M) 0 = 0 := by
    unfold pos3
    rw [Nat.cast_zero]
    exact Function.update_eq_self _ _
  unfold test3
  rw [he,end_pos,h0,charPlaq_conj]

private theorem test3_slice {L : ℕ} [NeZero L] (t : ZMod L)
    (U : Link4D (cons4 L M) → G) :
    test3 (sliceAt t U) = χ (axisPathHolonomy U 1 (M 0) (consSite4D t 0)) := by
  have hloc (n : ℕ) :
      iterShiftSite 1 n (consSite4D (M := M) t 0) = consSite4D t (pos3 n) := by
    induction n with
    | zero =>
      have h0 : pos3 (M := M) 0 = 0 := by
        unfold pos3
        rw [Nat.cast_zero]
        exact Function.update_eq_self _ _
      rw [h0]; rfl
    | succ n ih =>
      rw [iterShiftSite,ih]
      exact (shiftSite4D_cons_succ t (pos3 (M := M) n) 0).trans (congrArg _ (step_pos n))
  have he (n : ℕ) :
      prod3 (sliceAt t U) n = axisPathHolonomy U 1 n (consSite4D t 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prod3,ih,axisPathHolonomy,hloc]; rfl
  exact congrArg χ (he _)

private theorem test3_move {L : ℕ} [NeZero L] (U : Link4D (cons4 L M) → G) :
    test3 (sliceAt 0 U) = χ (axisPathHolonomy U 1 (M 0) 0) ∧
    test3 (sliceAt 2 U) =
      χ (axisPathHolonomy U 1 (M 0) (shiftSite4D (shiftSite4D 0 0) 0)) := by
  have h0 : consSite4D (L := L) (M := M) 0 0 = 0 := consSite4D_self_tail 0
  have h2 : shiftSite4D (shiftSite4D (0 : Site4D (cons4 L M)) 0) 0 = consSite4D 2 0 := by
    have h := congrArg (fun x ↦ shiftSite4D (shiftSite4D x 0) 0) h0.symm
    rw [h,shiftSite4D_cons_zero,shiftSite4D_cons_zero,zero_add,one_add_one_eq_two]
  rw [test3_slice,test3_slice,h0,h2]
  exact ⟨rfl,rfl⟩

variable [∀ i, NeZero (M i)]

private theorem test3_bound {L m : ℕ} [NeZero L] (hl : L = 2 * m) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    b * ymExpect4D G χ b (cons4 L M)
      (fun U ↦ (test3 (sliceAt 0 U) - test3 (sliceAt 2 U)) ^ 2) ≤
      48 * (M 0 : ℝ) ^ 2 := by
  simp_rw [(test3_move _).1,(test3_move _).2]
  exact double_strip 0 hl hm hb

end Spatial

open Set Filter
open Aperanton.WilsonEndDisc (height)
open Aperanton.WilsonInterior (loss)
open Aperanton.WilsonBoundaryHeat (jump reach)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first_eq dyadic_start successor starting_sides)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open private jump_eq size ht_pos reach_sq from
  Aperanton.TheActionJumpAtTheColdBoundaryOfTheWilsonCurvature4D
open private small_at from Aperanton.TheVolumeFloorInTheHalfBoxVarianceTest4D

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

/-- On the full four-torus of period 4N coldness at comparison side 2N
forces a polynomial upper bound on the coupling. -/
theorem cold_cubic (N : ℕ) [NeZero N] (hN : 8 ≤ N) {b : ℝ} (hb : 0 < b)
    (ha : A b (2 * N) ≤ 1 / 80) : b ≤ 7680 * (N : ℝ) ^ 3 := by
  let L := 2 * (2 * N)
  let M : Fin 3 → ℕ := ![L,L,L]
  let _ : ∀ i, NeZero (M i) := by
    intro i
    fin_cases i <;> exact ⟨by change 2 * (2 * N) ≠ 0; omega⟩
  let _ : ∀ i, NeZero (cons4 L M i) := instNeZeroBoxFull4D (2 * N)
  let F := test3 (M := M)
  have hlim (V : Link3D M → G) : |F V| ≤ 2 := by
    simpa only [F,test3,Nat.cast_ofNat] using abs_charPlaq_le_dim G su2FundRep (prod3 V (M 0))
  have hz : ymExpect4D G χ b (cons4 L M) (fun U ↦ F (sliceAt 0 U)) = 0 := by
    unfold F
    simp_rw [fun U : Link4D (cons4 L M) → G ↦ (test3_move (M:=M) (L:=L) U).1]
    exact axis_trace_zero (boxFull4D (2*N)) 1 b 0
  have hv : 1 ≤ ymExpect4D G χ b (cons4 L M) (fun U ↦ F (sliceAt 0 U) ^ 2) := by
    unfold F
    simp_rw [fun U : Link4D (cons4 L M) → G ↦ (test3_move (M:=M) (L:=L) U).1]
    exact (line_sq_floor (M:=boxFull4D (2*N)) (n:=2*N) rfl (by omega) b).trans_eq
      (axis_trace_square (2*N) b)
  have hl := slice_gap N hN hb.le ha F test3_cont test3_gauge hlim hz hv
  have hi := test3_bound (L:=L) (M:=M) (m:=2*N) rfl (by omega) hb
  rw [show (M 0 : ℝ) = 4 * (N : ℝ) by change ((2*(2*N):ℕ):ℝ) = _; push_cast; ring] at hi
  change 1 / 10 ≤ (N : ℝ) * ymExpect4D G χ b (cons4 L M)
    (fun U ↦ (test3 (sliceAt 0 U) - test3 (sliceAt 2 U)) ^ 2) at hl
  linarith only [mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg N)]

/-- The half-box mean change at the radius of root 2778 contains a
bulk contribution even at a cold coupling. The coefficient is universal. -/
theorem jump_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], 8 ≤ n → ∀ {a b : ℝ}, 1 / 10 ≤ b →
      A b (2 * n) = a → 0 < a → a ≤ 1 / 80 →
      c * (n : ℝ) * a ^ 2 * height a ^ 4 * loss (height a) ≤
        (1 + b) * jump n b (reach a) * reach a := by
  obtain ⟨d,hd,hf⟩ := WilsonVarianceBulk.floor_all
  refine ⟨d / (2 * 7681 * 10 ^ 20),by positivity,?_⟩
  intro n _ hn a b hb he ha hu
  have hp : 0 < b := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hu' := cold_cubic n hn hp (he.trans_le hu)
  have hcb : 1 + b ≤ 7681 * (n : ℝ) ^ 3 := by
    linarith only [hu',one_le_pow₀ hn' (n:=3)]
  have ht := ht_pos ha (show a ≤ 1 / 40 by linarith)
  let s := reach a
  have hs : 0 < s := (size ha ht).1
  have hsb : s < b := (size ha ht).2.trans_le hb
  have hj : 0 ≤ jump n b s := sub_nonneg.mpr
    (Klitys.ymExpect4D_plaqSum_mono su2GaugeCarrier.continuous_wilsonPlaq
      (by linarith : b - s ≤ b + s) _)
  obtain ⟨x,hx,hj'⟩ := jump_eq n (b := b) hs
  have hv : 0 ≤ WilsonVarianceBulk.variance n x := by
    rw [hj'] at hj
    exact nonneg_of_mul_nonneg_right hj (by positivity : 0 < 2 * s)
  have hc := (hf n x (by linarith only [hsb,hx.1])).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by linarith only [hsb,hx.1] : 0 ≤ 1 + x)
      (by linarith only [hsb,hx.2] : 1 + x ≤ 2 * (1 + b)) 2) hv)
  have hv' : d * (n : ℝ) ^ 4 * s ^ 2 ≤
      2 * (1 + b) * ((1 + b) * jump n b s * s) := by
    rw [hj']
    unfold WilsonVarianceBulk.variance at hc
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg s)).trans_eq (by ring)
  have hbound := hv'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcb two_pos.le) (by positivity))
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  apply le_of_mul_le_mul_left _ (pow_pos hn0 3)
  have hr := congrArg (fun z : ℝ ↦ d * (n : ℝ) ^ 4 * z) (reach_sq ht)
  unfold s at hbound
  linarith only [hr,hbound]

private theorem excess {c C : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 8 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ a : ℝ, 0 < a → a ≤ 1 / 80 →
      1 ≤ (n : ℝ) * a ^ 2 →
      height a < ((n : ℝ) ^ 4 * a) ^ 2 * loss (height a) ∧
      C * height a < c * (n : ℝ) * a ^ 2 * height a ^ 4 * loss (height a) := by
  let K := C / c
  obtain ⟨m,hm⟩ := exists_nat_gt (K / (Real.exp (-K)) ^ 2)
  refine ⟨max 8 m,le_max_left _ _,?_⟩
  intro n hn a ha hu h
  have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast (le_max_left 8 m).trans hn
  have hn1 : 1 < (n : ℝ) := by linarith
  have ht := ht_pos ha (show a ≤ 1 / 40 by linarith)
  have ht0 := zero_lt_one.trans_le ht
  have hl : 1 ≤ loss (height a) := by
    unfold loss
    linarith only [Real.log_nonneg (show 1 ≤ 1 + height a by linarith)]
  constructor
  · have he : height a ≤ a⁻¹ := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
      rw [Real.log_inv] at hh
      unfold height
      linarith
    have han : a⁻¹ ≤ (n : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ ha]
      exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith : a ^ 2 ≤ a) (by positivity))
    refine (he.trans han).trans_lt (lt_of_lt_of_le ?_ (le_mul_of_one_le_right (sq_nonneg _) hl))
    calc
      _ < (n : ℝ) ^ 7 := by
        simpa using pow_lt_pow_right₀ hn1 (show 1 < 7 by decide)
      _ ≤ (n : ℝ) ^ 7 * ((n : ℝ) * a ^ 2) := le_mul_of_one_le_right (by positivity) h
      _ = _ := by ring
  have hg : K < (n : ℝ) * a ^ 2 * height a ^ 3 := by
    rcases lt_or_ge K (height a) with hk|hk
    · exact hk.trans_le ((show height a ≤ height a ^ 3 by
        simpa using pow_le_pow_right₀ ht (show 1 ≤ 3 by decide)).trans
          (le_mul_of_one_le_left (by positivity) h))
    have he : Real.exp (-K) ≤ a := (Real.le_log_iff_exp_le ha).mp (by
      unfold height at hk
      linarith)
    have hm' : K < (n : ℝ) * Real.exp (-K) ^ 2 :=
      (div_lt_iff₀ (by positivity : 0 < (Real.exp (-K)) ^ 2)).mp
        (hm.trans_le (by exact_mod_cast (le_max_right 8 m).trans hn))
    exact (hm'.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (by positivity))).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  have hbig := (div_lt_iff₀ hc).mp hg
  refine (mul_lt_mul_of_pos_right hbig ht0).trans_le ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
  exact le_of_eq (by ring)

variable (N : ℕ) [NeZero N]
local notation "M" => dyadicConfBase N
local notation "X" => start N
local notation "base" => ((187 : ℝ) / 1000)

/-- On every sufficiently late doubling, every level from 1/√M up
to the open cold threshold is attained. At each of these levels the
mean increment exceeds any fixed multiple of the proposed allowance. -/
theorem crossings (hs : A base N ≤ 1 / 80) (j : ℕ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, 0 < a → a < 1 / 80 → 1 ≤ (M k : ℝ) * a ^ 2 →
      ∃ b ∈ Ioo (X j) (X (k+1)), A b (2 * M k) = a ∧
        height a < ((M k : ℝ) ^ 4 * a) ^ 2 * loss (height a) ∧
        C * height a < (1 + b) * jump (M k) b (reach a) * reach a := by
  obtain ⟨c,hc,hlo⟩ := jump_lower
  obtain ⟨m,hm,hg⟩ := excess (C:=C) hc
  have hmono := strictMono_nat_of_lt_succ (start_growth N hs)
  filter_upwards [eventually_ge_atTop j,small_at N hs j,eventually_ge_atTop m] with k hk hsmall hk'
  intro a ha hu hn
  have hM : m ≤ M k := hk'.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos N)))
  have hM' : 1 ≤ (M k : ℝ) := by exact_mod_cast (show 1 ≤ M k by omega)
  have h1 : ((M k : ℝ)^2)⁻¹ ≤ a := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    refine hn.trans ?_
    rw [mul_comm a]
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
  have hlast : A (X (k+1)) (2 * M k) = 1 / 80 := by
    have h := first_eq (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
    unfold start
    rw [successor] at h ⊢
    exact h
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (hmono (Nat.lt_succ_of_le hk)).le
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * M k)).continuousOn
    (show a ∈ Icc (A (X j) (2 * M k)) (A (X (k+1)) (2 * M k)) from
      ⟨hsmall.le.trans h1,hu.le.trans hlast.ge⟩)
  have ht1 := hb.1.lt_of_ne (by rintro rfl; linarith only [hsmall,h1,he])
  have ht2 := hb.2.lt_of_ne (by rintro rfl; linarith only [hu,he,hlast])
  have hb' : 1 / 10 ≤ b := by linarith only [start_floor N j,ht1]
  obtain ⟨hl,ht⟩ := hg _ hM a ha hu.le hn
  exact ⟨b,⟨ht1,ht2⟩,he,hl,ht.trans_le (hlo _ (hm.trans hM) hb' he ha hu.le)⟩

/-- The proposed estimate fails in the surviving region even with
an arbitrarily small upper cutoff on the defect and arbitrarily large
minimum side. No assumption on the cold orbit enters. -/
theorem unbounded (C : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, ∃ _ : NeZero n, m ≤ n ∧ ∃ b a : ℝ, 1 / 10 ≤ b ∧
      A b (2 * n) = a ∧ 0 < a ∧ a < min ε (1 / 80) ∧
      height a < ((n : ℝ) ^ 4 * a) ^ 2 * loss (height a) ∧
      C * height a < (1 + b) * jump n b (reach a) * reach a := by
  obtain ⟨s,hs,hs'⟩ := starting_sides.exists
  let _ : NeZero s := ⟨hs.ne'⟩
  obtain ⟨a,ha,hu⟩ := exists_between (lt_min hε (by norm_num : (0 : ℝ) < 1 / 80))
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / a ^ 2)
  obtain ⟨k,hk,hkm,hkr⟩ := ((crossings s hs' 0 C).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop r))).exists
  have hsk : k ≤ dyadicConfBase s k := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hs)
  have hn : 1 ≤ (dyadicConfBase s k : ℝ) * a ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < a ^ 2)).mp
      (hr.le.trans (by exact_mod_cast hkr.trans hsk))
  obtain ⟨b,hb,he,hg,hj⟩ := hk a ha (hu.trans_le (min_le_right _ _)) hn
  exact ⟨dyadicConfBase s k,inferInstance,hkm.trans hsk,b,a,by linarith only [start_floor s 0,hb.1],
    he,ha,hu,hg,hj⟩

end
end Aperanton.WilsonLineGap
