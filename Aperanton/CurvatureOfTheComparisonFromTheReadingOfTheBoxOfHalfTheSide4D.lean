/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
import Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
import Aperanton.SlabPolynomialCluster4D
import Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D

/-!
# The curvature of the comparison at an even side, from the reading of the box of half the side

The comparison of the side `2N` at the coupling `β` is `swapDefect4D G (charPlaq G R) β (2N)`.
Its second derivative in the coupling is `defectCurvature (charPlaq G R) β (2N)`: twice the
variance of the plaquette sum on the half box `cons4 (2N) (slice4 N)` less its variance on the
full box `cons4 (4N) (slice4 N)`.

* `LayIdx`, `laySlab`, `layCoef`, `lay`: the layer at a time `τ` of a time circle: the
  variables `β sc(U_p)` of the plaquettes with a time side between the slices `τ` and `τ + 1`
  with the weight `1`, and those of the plaquettes of each of the two slices with the weight
  `1/2`. `slabPoly_laySlab`: it is the polynomial of a family of slabs of width one.
  `lay_shift0Conf`, `lay_reflLinkConfig0`: a shift in time moves it, the reflection through
  the slice `0` sends the layer at the time `0` to the layer at the time `-1`. `sum_lay`,
  `sum_plaqW`: the layers add up to `β` times the plaquette sum plus a constant.
* `layMean`, `layPair`, `expect_lay`, `expect_lay_mul_lay`, `layPair_neg`: the mean of a layer,
  the mean of the product of two layers `g` steps apart, even in `g`.
  `sq_mul_actionVariance_eq_sum_layPair`: on the torus `cons4 L Ms`,
  `β ^ 2 Var(S) = L ∑_g (layPair g - layMean ^ 2)`.
* `comb_block_transpose_mul_trace_cross`, `comb_pair_cs`, `poly_pair_cs`, `wilson_pair_cs`:
  the Cauchy-Schwarz inequality of the reflected pairs of a family of slabs,
  `pairE (b + b') (c' + c) ^ 2 ≤ pairE (2b) (2c) * pairE (2b') (2c')`.
* `pairE_laySlab`, `meanE_laySlab`, `sum_abs_layCoef_mul_slabC`: the reflected pairs and the
  mean of the family are `layPair` and `layMean`, its constant is the bound `layC` of a layer.
  `layPair_antipodal_le`: on the circle `2N` the product of two layers `N` steps apart has a
  mean at most that of two layers `2b + 2` steps apart. `layPair_cluster`: the decay of the
  covariance of two layers.
* `lay_congr_of_slabClosed`, `lay_gaugeTransform4D`, `lay_pullConfig`: a layer reads the closed
  slab of its two slices, does not change under a change of gauge, and is carried with its
  slab from one circle to another. `box_layMean_shift`, `box_layPair_shift`: the mean of a
  layer, and of the product of two layers `g` steps apart with `g + 1 ≤ N`, on the half box and
  on the full box.
* `sum_zmod_eq_sum_range`, `sum_half_sub_sum_full_le`: the sums over the two circles.
  `card_link3D_and_plaquette3D_slice4`, `layC_slice4`: `layC β d (slice4 N)` is
  `384 N ^ 3 β (2d + 1)`.
* `defectCurvature_eq_two_mul_actionVariance_sub`: the curvature on the two circles.
  `sq_mul_defectCurvature_le_of_le`, `defectCurvature_le_of_le`: at `β > 0` and `N ≥ 4`,
  where the box of the side `N` reads at most `r ≤ 1/86`,
  `A''(β; 2N) ≤ 589824 N ^ 7 (44 N + 35) (2d + 1) ^ 2 (86 r) ^ ((N - 4) / N)`.
* `readCurv_zero_le_of_le`: the same bound, times `b ^ 2`, for the curvature of the read tilt
  at tilt zero with the coarse side `2N` and the colder coupling `b > 0`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.TransferPositiveCoupling4D (frobenius_trace_cs)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.Klitys (plaqSum continuous_plaqSum defectSlope defectCurvature actionVariance)

noncomputable section

/-! ## Part 1. The layer that is its own mirror -/

section Family

variable {Ms : Fin 3 → ℕ}

/-- The indices of the layer: a link of the slice (the plaquette with a time side over it), a
    plaquette of the first slice, a plaquette of the second slice. -/
abbrev LayIdx (Ms : Fin 3 → ℕ) : Type := Link3D Ms ⊕ (Plaquette3D Ms ⊕ Plaquette3D Ms)

/-- The slab of width one of an index of the layer. -/
def laySlab : LayIdx Ms → SlabTail Ms × (Plaquette3D Ms → ℕ)
  | Sum.inl e => ([(Pi.single e 1, 0)], 0)
  | Sum.inr (Sum.inl q) => ([(0, 0)], Pi.single q 1)
  | Sum.inr (Sum.inr q) => ([(0, Pi.single q 1)], 0)

/-- The weights of the layer: `1` on the plaquettes with a time side, `1/2` on the plaquettes of
    each of the two slices. -/
def layCoef : LayIdx Ms → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 1 / 2

/-- The time of the one step of an index of the layer. -/
def layTime : LayIdx Ms → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- The plaquette of the one step of an index of the layer. -/
def layStep : LayIdx Ms → Link3D Ms ⊕ Plaquette3D Ms
  | Sum.inl e => Sum.inl e
  | Sum.inr (Sum.inl q) => Sum.inr q
  | Sum.inr (Sum.inr q) => Sum.inr q

lemma laySlab_length (i : LayIdx Ms) : (laySlab i).1.length = 1 := by
  rcases i with e | q | q <;> rfl

lemma meanWord_laySlab (i : LayIdx Ms) (s : ℕ) :
    meanWord laySlab i s = stepAt (s + 2) (layTime i) (oneStep (layStep i)) := by
  rcases i with e | q | q <;> rfl

lemma layTime_lt (i : LayIdx Ms) (m : ℕ) : layTime i < m + 2 := by
  rcases i with e | q | q <;> simp [layTime]

lemma layCoef_nonneg (i : LayIdx Ms) : 0 ≤ layCoef i := by
  rcases i with e | q <;> simp [layCoef]

end Family

section Layer

variable (G : Type*) [Group G] [TopologicalSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The monomial of the slab of an index of the layer is the variable of one plaquette. -/
lemma slabMono_laySlab {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (i : LayIdx Ms) (U : Link4D (cons4 L Ms) → G) :
    slabMono G R β (laySlab i) U =
      plaqW G R β U (layerPlaq L ((layTime i : ℕ) : ZMod L) (layStep i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [← plaqMono_meanWord G R β laySlab laySlab_length i m (by omega) U, meanWord_laySlab,
    plaqMono_stepAt G R β (m + 2) (layTime i) (layTime_lt i m) (layStep i) U]
  rfl

/-- **The layer at the time `τ`**: the variables `β sc(U_p)` of the plaquettes with a time side
    between the slices `τ` and `τ + 1`, and half of those of the plaquettes of each of the two
    slices. -/
def lay {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (τ : ZMod L) (U : Link4D (cons4 L Ms) → G) : ℝ :=
  ∑ e : Link3D Ms, plaqW G R β U (layerPlaq L τ (Sum.inl e)) +
    1 / 2 * ∑ q : Plaquette3D Ms, plaqW G R β U (layerPlaq L τ (Sum.inr q)) +
    1 / 2 * ∑ q : Plaquette3D Ms, plaqW G R β U (layerPlaq L (τ + 1) (Sum.inr q))

/-- The polynomial of the family is the layer at the time `0`. -/
lemma slabPoly_laySlab {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (U : Link4D (cons4 L Ms) → G) :
    slabPoly G R β laySlab layCoef U = lay G R β L Ms 0 U := by
  unfold slabPoly lay
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [slabMono_laySlab G R β hL, layCoef, layTime, layStep, one_mul, Nat.cast_zero,
    Nat.cast_one, zero_add]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A shift of the configuration in time moves the layer. -/
lemma lay_shift0Conf {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (j : ℤ)
    (τ : ZMod L) (U : Link4D (cons4 L Ms) → G) :
    lay G R β L Ms τ (shift0Conf j U) = lay G R β L Ms (τ + (j : ZMod L)) U := by
  unfold lay
  rw [plaqW_shift0Conf]
  simp only [layerPlaq, Sum.map_inl, Sum.map_inr, shift0PlaqEquiv_inl, shift0PlaqEquiv_inr]
  rw [add_right_comm τ 1 (j : ZMod L)]

/-- The reflection of the configuration through the slice `0` sends the layer at the time `0`
    to the layer at the time `-1`. -/
lemma lay_reflLinkConfig0 {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L]
    (U : Link4D (cons4 L Ms) → G) :
    lay G R β L Ms 0 (reflLinkConfig0 U) = lay G R β L Ms (-1) U := by
  unfold lay
  rw [plaqW_reflLinkConfig0]
  simp only [layerPlaq, Sum.map_inl, Sum.map_inr, reflPlaq0_inl, reflPlaq0_inr, neg_zero,
    zero_sub, zero_add, neg_add_cancel]
  ring

/-- **The layers add up to the plaquettes of the torus.** -/
lemma sum_lay {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L]
    (U : Link4D (cons4 L Ms) → G) :
    ∑ τ : ZMod L, lay G R β L Ms τ U = ∑ p : Plaquette4D (cons4 L Ms), plaqW G R β U p := by
  unfold lay
  rw [sum_plaquette_eq_sum_layer L (plaqW G R β U)]
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod L))
    (fun τ : ZMod L ↦ ∑ q : Plaquette3D Ms, plaqW G R β U (layerPlaq L τ (Sum.inr q)))
  simp only [Equiv.coe_addRight] at h
  rw [h]
  ring

/-- The sum of the plaquette variables is `β` times the plaquette sum plus a constant. -/
lemma sum_plaqW {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G) :
    ∑ p : Plaquette4D N, plaqW G R β U p =
      β * plaqSum (charPlaq G R) U +
        β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D N) : ℝ) := by
  have h : ∀ p : Plaquette4D N, plaqW G R β U p =
      β * charPlaq G R (plaquetteHolonomy4D U p) + β * ((d : ℝ) + 1) := fun p ↦ by
    unfold plaqW shiftedChar
    ring
  unfold plaqSum
  rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The variable of a plaquette lies between `0` and `β (2d + 1)`. -/
lemma plaqW_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N : Fin 4 → ℕ}
    (U : Link4D N → G) (p : Plaquette4D N) :
    0 ≤ plaqW G R β U p ∧ plaqW G R β U p ≤ β * (2 * (d : ℝ) + 1) :=
  ⟨mul_nonneg hβ (le_trans zero_le_one (shiftedChar_bounds G R _).1),
    mul_le_mul_of_nonneg_left (shiftedChar_bounds G R _).2 hβ⟩

/-- The bound of a layer: the number of the links and of the plaquettes of the slice times
    `β (2d + 1)`. -/
def layC (β : ℝ) (d : ℕ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] : ℝ :=
  ((Fintype.card (Link3D Ms) : ℝ) + (Fintype.card (Plaquette3D Ms) : ℝ)) *
    (β * (2 * (d : ℝ) + 1))

lemma layC_nonneg {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) : 0 ≤ layC β d Ms := by
  unfold layC
  positivity

/-- A layer lies between `0` and its bound. -/
lemma lay_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L]
    (τ : ZMod L) (U : Link4D (cons4 L Ms) → G) :
    0 ≤ lay G R β L Ms τ U ∧ lay G R β L Ms τ U ≤ layC β d Ms := by
  have h1 : ∑ e : Link3D Ms, plaqW G R β U (layerPlaq L τ (Sum.inl e)) ≤
      (Fintype.card (Link3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1)) := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Link3D Ms))
      (fun e ↦ plaqW G R β U (layerPlaq L τ (Sum.inl e))) (β * (2 * (d : ℝ) + 1))
      (fun e _ ↦ (plaqW_bounds G R hβ U _).2)
    rwa [nsmul_eq_mul, Finset.card_univ] at h
  have h2 : ∀ σ : ZMod L, ∑ q : Plaquette3D Ms, plaqW G R β U (layerPlaq L σ (Sum.inr q)) ≤
      (Fintype.card (Plaquette3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1)) := fun σ ↦ by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Plaquette3D Ms))
      (fun q ↦ plaqW G R β U (layerPlaq L σ (Sum.inr q))) (β * (2 * (d : ℝ) + 1))
      (fun q _ ↦ (plaqW_bounds G R hβ U _).2)
    rwa [nsmul_eq_mul, Finset.card_univ] at h
  have p1 : 0 ≤ ∑ e : Link3D Ms, plaqW G R β U (layerPlaq L τ (Sum.inl e)) :=
    Finset.sum_nonneg fun e _ ↦ (plaqW_bounds G R hβ U _).1
  have p2 : ∀ σ : ZMod L,
      0 ≤ ∑ q : Plaquette3D Ms, plaqW G R β U (layerPlaq L σ (Sum.inr q)) := fun σ ↦
    Finset.sum_nonneg fun q _ ↦ (plaqW_bounds G R hβ U _).1
  have hC : layC β d Ms = (Fintype.card (Link3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1)) +
      1 / 2 * ((Fintype.card (Plaquette3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1))) +
      1 / 2 * ((Fintype.card (Plaquette3D Ms) : ℝ) * (β * (2 * (d : ℝ) + 1))) := by
    unfold layC
    ring
  unfold lay
  constructor
  · linarith [p1, p2 τ, p2 (τ + 1)]
  · rw [hC]
    linarith [h1, h2 τ, h2 (τ + 1)]

lemma abs_lay_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L]
    (τ : ZMod L) (U : Link4D (cons4 L Ms) → G) :
    |lay G R β L Ms τ U| ≤ layC β d Ms := by
  obtain ⟨h0, h1⟩ := lay_bounds G R hβ τ U
  rwa [abs_of_nonneg h0]

/-- A layer is a continuous function of the configuration. -/
lemma continuous_lay [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ}
    [NeZero L] (τ : ZMod L) : Continuous (lay G R β L Ms τ) := by
  have hc : ∀ p : Plaquette4D (cons4 L Ms),
      Continuous (fun U : Link4D (cons4 L Ms) → G ↦ plaqW G R β U p) :=
    fun p ↦ continuous_plaqVar G R β p
  unfold lay
  exact ((continuous_finsetSum _ fun e _ ↦ hc _).add
    (continuous_const.mul (continuous_finsetSum _ fun q _ ↦ hc _))).add
    (continuous_const.mul (continuous_finsetSum _ fun q _ ↦ hc _))

end Layer

/-! ## Part 2. The variance of the action is a sum of the covariances of the layers -/

section Variance

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The variance of `a S + c` is `a ^ 2` times the variance of `S`. -/
lemma expect_affine_sq_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {S : (Link4D N → G) → ℝ} (hS : Continuous S) (a c : ℝ) :
    ymExpect4D G s β N (fun U ↦ (a * S U + c) ^ 2) -
        ymExpect4D G s β N (fun U ↦ a * S U + c) ^ 2 =
      a ^ 2 * (ymExpect4D G s β N (fun U ↦ S U ^ 2) - ymExpect4D G s β N S ^ 2) := by
  have c1 : Continuous (fun U : Link4D N → G ↦ a * S U) := continuous_const.mul hS
  have c2 : Continuous (fun U : Link4D N → G ↦ a ^ 2 * S U ^ 2) :=
    continuous_const.mul (hS.pow 2)
  have c3 : Continuous (fun U : Link4D N → G ↦ 2 * a * c * S U) := continuous_const.mul hS
  have c4 : Continuous (fun U : Link4D N → G ↦ a ^ 2 * S U ^ 2 + 2 * a * c * S U) :=
    c2.add c3
  have h1 : ymExpect4D G s β N (fun U ↦ a * S U + c) = a * ymExpect4D G s β N S + c := by
    rw [ymExpect4D_add G hs β N c1 (continuous_const (y := c)),
      ymExpect4D_const_mul, ymExpect4D_const G hs β N c]
  have h2 : ymExpect4D G s β N (fun U ↦ (a * S U + c) ^ 2) =
      a ^ 2 * ymExpect4D G s β N (fun U ↦ S U ^ 2) + 2 * a * c * ymExpect4D G s β N S +
        c ^ 2 := by
    have hfun : (fun U : Link4D N → G ↦ (a * S U + c) ^ 2) =
        fun U ↦ (a ^ 2 * S U ^ 2 + 2 * a * c * S U) + c ^ 2 := by
      funext U
      ring
    rw [hfun, ymExpect4D_add G hs β N c4 (continuous_const (y := c ^ 2)),
      ymExpect4D_add G hs β N c2 c3,
      ymExpect4D_const_mul, ymExpect4D_const_mul, ymExpect4D_const G hs β N (c ^ 2)]
  rw [h1, h2]
  ring

/-- The mean of a layer. -/
def layMean {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] : ℝ :=
  ymExpect4D G (charPlaq G R) β (cons4 L Ms) (lay G R β L Ms 0)

/-- The mean of the product of two layers, the second `g` steps of time after the first. -/
def layPair {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (g : ZMod L) : ℝ :=
  ymExpect4D G (charPlaq G R) β (cons4 L Ms)
    (fun U ↦ lay G R β L Ms 0 U * lay G R β L Ms g U)

/-- The mean of a layer does not depend on its time. -/
lemma expect_lay {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (k : ZMod L) :
    ymExpect4D G (charPlaq G R) β (cons4 L Ms) (lay G R β L Ms k) = layMean G R β L Ms := by
  have h := ymExpect4D_shift0Conf G (charPlaq G R) β (cons4 L Ms) ((ZMod.val k : ℕ) : ℤ)
    (lay G R β L Ms 0)
  have hk : (((ZMod.val k : ℕ) : ℤ) : ZMod L) = k := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [lay_shift0Conf G R β, hk, zero_add] at h
  exact h

/-- The mean of the product of two layers depends on the difference of their times only. -/
lemma expect_lay_mul_lay {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L]
    (k l : ZMod L) :
    ymExpect4D G (charPlaq G R) β (cons4 L Ms)
        (fun U ↦ lay G R β L Ms k U * lay G R β L Ms l U) = layPair G R β L Ms (l - k) := by
  have h := ymExpect4D_shift0Conf G (charPlaq G R) β (cons4 L Ms) ((ZMod.val k : ℕ) : ℤ)
    (fun U ↦ lay G R β L Ms 0 U * lay G R β L Ms (l - k) U)
  have hk : (((ZMod.val k : ℕ) : ℤ) : ZMod L) = k := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [lay_shift0Conf G R β, hk, zero_add, sub_add_cancel] at h
  exact h

/-- The product of two layers is even in the difference of their times. -/
lemma layPair_neg {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (g : ZMod L) :
    layPair G R β L Ms (-g) = layPair G R β L Ms g := by
  have h := expect_lay_mul_lay G R β (Ms := Ms) g (0 : ZMod L)
  rw [zero_sub] at h
  rw [← h]
  unfold layPair
  congr 1
  funext U
  ring

/-- **The variance of the action as a sum over the layers.** On the torus `cons4 L Ms`:
    `β ^ 2 Var(S) = L ∑_g (⟨Λ_0 Λ_g⟩ - ⟨Λ_0⟩ ^ 2)`, `Λ_τ` the layer at the time `τ`. -/
theorem sq_mul_actionVariance_eq_sum_layPair {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ)
    [NeZero L] :
    β ^ 2 * actionVariance (charPlaq G R) β (cons4 L Ms) =
      (L : ℝ) * ∑ g : ZMod L, (layPair G R β L Ms g - layMean G R β L Ms ^ 2) := by
  have hs := continuous_charPlaq G R
  have hSc : Continuous (plaqSum (charPlaq G R) : (Link4D (cons4 L Ms) → G) → ℝ) :=
    continuous_plaqSum hs
  have hY : (fun U : Link4D (cons4 L Ms) → G ↦ ∑ τ : ZMod L, lay G R β L Ms τ U) =
      fun U ↦ β * plaqSum (charPlaq G R) U +
        β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) := by
    funext U
    rw [sum_lay G R β U, sum_plaqW G R β U]
  have hY2 : (fun U : Link4D (cons4 L Ms) → G ↦ (∑ τ : ZMod L, lay G R β L Ms τ U) ^ 2) =
      fun U ↦ (β * plaqSum (charPlaq G R) U +
        β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ)) ^ 2 := by
    funext U
    rw [sum_lay G R β U, sum_plaqW G R β U]
  have hEY : ymExpect4D G (charPlaq G R) β (cons4 L Ms)
      (fun U ↦ ∑ τ : ZMod L, lay G R β L Ms τ U) = (L : ℝ) * layMean G R β L Ms := by
    rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ (fun τ ↦ lay G R β L Ms τ)
      (fun τ _ ↦ continuous_lay G R β τ)]
    simp only [expect_lay G R β]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hEY2 : ymExpect4D G (charPlaq G R) β (cons4 L Ms)
      (fun U ↦ (∑ τ : ZMod L, lay G R β L Ms τ U) ^ 2) =
        (L : ℝ) * ∑ g : ZMod L, layPair G R β L Ms g := by
    have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ (∑ τ : ZMod L, lay G R β L Ms τ U) ^ 2) =
        fun U ↦ ∑ k : ZMod L, ∑ l : ZMod L, lay G R β L Ms k U * lay G R β L Ms l U := by
      funext U
      rw [sq, Finset.sum_mul_sum]
    have hin : ∀ k : ZMod L, ymExpect4D G (charPlaq G R) β (cons4 L Ms)
        (fun U ↦ ∑ l : ZMod L, lay G R β L Ms k U * lay G R β L Ms l U) =
          ∑ g : ZMod L, layPair G R β L Ms g := fun k ↦ by
      rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun l U ↦ lay G R β L Ms k U * lay G R β L Ms l U)
        (fun l _ ↦ (continuous_lay G R β k).mul (continuous_lay G R β l))]
      simp only [expect_lay_mul_lay G R β]
      exact Equiv.sum_comp (Equiv.subRight k) (layPair G R β L Ms)
    rw [hfun, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun k U ↦ ∑ l : ZMod L, lay G R β L Ms k U * lay G R β L Ms l U)
      (fun k _ ↦ continuous_finsetSum _ fun l _ ↦
        (continuous_lay G R β k).mul (continuous_lay G R β l)),
      Finset.sum_congr rfl fun k _ ↦ hin k, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have key := expect_affine_sq_sub G hs β (cons4 L Ms) hSc β
    (β * ((d : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ))
  rw [← hY2, ← hY, hEY2, hEY] at key
  unfold actionVariance
  rw [← key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  ring

end Variance

/-! ## Part 3. The Cauchy-Schwarz inequality of the reflected pairs -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The trace of the transpose of a block `Σ a_i T^b P_i T^c` times a block
    `Σ a_i T^b' P_i T^c'`, `T` symmetric. -/
lemma comb_block_transpose_mul_trace_cross {ι : Type*} [Fintype ι] (T : Matrix I I ℝ)
    (hT : Tᵀ = T) (a : ι → ℝ) (P : ι → Matrix I I ℝ) (b c b' c' : ℕ) :
    ((∑ i, a i • (T ^ b * P i * T ^ c))ᵀ * (∑ i, a i • (T ^ b' * P i * T ^ c'))).trace =
      ∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (b + b') * P j * T ^ (c' + c)).trace := by
  have hpowT : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := fun k ↦ by rw [Matrix.transpose_pow, hT]
  have hYT : (∑ i, a i • (T ^ b * P i * T ^ c))ᵀ = ∑ i, a i • (T ^ c * (P i)ᵀ * T ^ b) := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, hpowT, hpowT,
      ← Matrix.mul_assoc]
  rw [hYT, trace_comb_mul_comb_plain]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  calc (T ^ c * (P i)ᵀ * T ^ b * (T ^ b' * P j * T ^ c')).trace
      = (T ^ c * ((P i)ᵀ * T ^ b * T ^ b' * P j * T ^ c')).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((P i)ᵀ * T ^ b * T ^ b' * P j * T ^ c' * T ^ c).trace := Matrix.trace_mul_comm _ _
    _ = ((P i)ᵀ * T ^ (b + b') * P j * T ^ (c' + c)).trace := by
        rw [pow_add, pow_add]
        simp only [Matrix.mul_assoc]

/-- The Cauchy-Schwarz inequality of the traces of the blocks. -/
lemma comb_pair_cs {ι : Type*} [Fintype ι] (T : Matrix I I ℝ) (hT : Tᵀ = T) (a : ι → ℝ)
    (P : ι → Matrix I I ℝ) (b c b' c' : ℕ) :
    (∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (b + b') * P j * T ^ (c' + c)).trace) ^ 2 ≤
      (∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (2 * b) * P j * T ^ (2 * c)).trace) *
        (∑ i, ∑ j, a i * a j * ((P i)ᵀ * T ^ (2 * b') * P j * T ^ (2 * c')).trace) := by
  have cs := frobenius_trace_cs (∑ i, a i • (T ^ b * P i * T ^ c))
    (∑ i, a i • (T ^ b' * P i * T ^ c'))
  rw [comb_block_transpose_mul_trace_cross T hT a P b c b' c',
    comb_block_transpose_mul_trace T hT a P b c,
    comb_block_transpose_mul_trace T hT a P b' c'] at cs
  exact cs

end Matrices

section PairCS

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The Cauchy-Schwarz inequality of the reflected pairs at every truncation. -/
lemma poly_pair_cs {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    [DecidableEq (SliceMode Ms d K)] {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (b c b' c' L : ℕ) :
    pairK G R β L Ms sl a (b + b') (c' + c) K ^ 2 ≤
      pairK G R β L Ms sl a (2 * b) (2 * c) K * pairK G R β L Ms sl a (2 * b') (2 * c') K := by
  have hGT := gramSlice_transpose G Ms R β (K := K)
  have cs := comb_pair_cs (gramSlice G Ms R β (K := K)) hGT a
    (fun i ↦ slabProd G Ms R β K (sl i)) b c b' c'
  rw [pairK_eq_block, pairK_eq_block, pairK_eq_block]
  generalize ((gramSlice G Ms R β (K := K)) ^ L).trace = Z
  have hZZ : Z * Z = Z ^ 2 := (sq Z).symm
  rw [div_pow, div_mul_div_comm, hZZ]
  exact div_le_div_of_nonneg_right cs (sq_nonneg Z)

/-- **The Cauchy-Schwarz inequality of the reflected pairs.** On the circle
    `L = 2 (b + w + 1 + c) = 2 (b' + w + 1 + c')`: the square of the reflected pair with the
    gaps `b + b'`, `c' + c` is at most the product of the reflected pairs with the gaps
    `2b`, `2c` and `2b'`, `2c'`. -/
theorem wilson_pair_cs {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (b c b' c' L : ℕ) [NeZero L]
    (hL : 2 * (b + (w + 1) + c) = L) (hL' : 2 * (b' + (w + 1) + c') = L) :
    pairE G R β L Ms sl a (b + b') (c' + c) ^ 2 ≤
      pairE G R β L Ms sl a (2 * b) (2 * c) * pairE G R β L Ms sl a (2 * b') (2 * c') := by
  classical
  have t : ∀ x y : ℕ, (w + 1) + x + (w + 1) + y = L →
      Tendsto (fun K : ℕ ↦ pairK G R β L Ms sl a x y K) atTop
        (𝓝 (pairE G R β L Ms sl a x y)) := by
    intro x y hxy
    unfold pairK pairE
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (tendsto_word_expect G R hβ L Ms (word := pairWord sl i j x y)
      ((pairWord_length sl hw i j _ _).trans hxy)).const_mul (a i * a j)
  have t1 := t (b + b') (c' + c) (by omega)
  have t2 := t (2 * b) (2 * c) (by omega)
  have t3 := t (2 * b') (2 * c') (by omega)
  exact le_of_tendsto_of_tendsto (t1.pow 2) (t2.mul t3)
    (Filter.Eventually.of_forall fun K ↦ poly_pair_cs G R β sl a b c b' c' L)

end PairCS

/-! ## Part 4. The reflected pairs of the layer -/

section LayerPairs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

lemma sliceB_zero_eq (β : ℝ) (d : ℕ) :
    sliceB (Ms := Ms) β d 0 = 1 := by
  unfold sliceB
  exact Finset.prod_eq_one fun q _ ↦ pow_zero _

lemma layerB_zero_eq (β : ℝ) (d : ℕ) :
    layerB (Ms := Ms) β d 0 = 1 := by
  unfold layerB
  exact Finset.prod_eq_one fun e _ ↦ pow_zero _

lemma sliceB_single (β : ℝ) (d : ℕ) (q : Plaquette3D Ms) :
    sliceB β d (Pi.single q 1) = β * (2 * (d : ℝ) + 1) := by
  unfold sliceB
  rw [Finset.prod_eq_single q]
  · rw [Pi.single_eq_same, pow_one]
  · intro q' _ hq'
    rw [Pi.single_eq_of_ne hq', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

lemma layerB_single (β : ℝ) (d : ℕ) (e : Link3D Ms) :
    layerB β d (Pi.single e 1) = β * (2 * (d : ℝ) + 1) := by
  unfold layerB
  rw [Finset.prod_eq_single e]
  · rw [Pi.single_eq_same, pow_one]
  · intro e' _ he'
    rw [Pi.single_eq_of_ne he', pow_zero]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- The constant of the slab of an index of the layer. -/
lemma slabC_laySlab (β : ℝ) (d : ℕ) (i : LayIdx Ms) :
    slabC β d (laySlab i).1 (laySlab i).2 = β * (2 * (d : ℝ) + 1) := by
  rcases i with e | q | q
  · change sliceB β d 0 * layerB β d (Pi.single e 1) * sliceB β d 0 = _
    rw [sliceB_zero_eq, layerB_single]
    ring
  · change sliceB β d (Pi.single q 1) * layerB β d 0 * sliceB β d 0 = _
    rw [sliceB_single, layerB_zero_eq, sliceB_zero_eq]
    ring
  · change sliceB β d 0 * layerB β d 0 * sliceB β d (Pi.single q 1) = _
    rw [sliceB_zero_eq, layerB_zero_eq, sliceB_single]
    ring

/-- The constant of the family of the layer is the bound of the layer. -/
lemma sum_abs_layCoef_mul_slabC (β : ℝ) (d : ℕ) :
    ∑ i : LayIdx Ms, |layCoef i| * slabC β d (laySlab i).1 (laySlab i).2 = layC β d Ms := by
  simp only [slabC_laySlab]
  rw [← Finset.sum_mul, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [layCoef, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  unfold layC
  ring

/-- The mean of the words of the layer is the mean of a layer. -/
lemma meanE_laySlab {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (s : ℕ)
    (hs : 2 + s ≤ L) :
    meanE G R β L Ms laySlab layCoef s = layMean G R β L Ms := by
  rw [meanE_eq_expect G R β laySlab layCoef laySlab_length s (by omega)]
  unfold layMean
  congr 1
  funext U
  exact slabPoly_laySlab G R β (by omega) U

/-- The reflected pair of the words of the layer with the gaps `x`, `y` is the mean of the
    product of two layers `x + 2` steps of time apart. -/
lemma pairE_laySlab {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} [NeZero L] (x y : ℕ)
    (hL : 2 * (1 + 1) + x + y = L) :
    pairE G R β L Ms laySlab layCoef x y = layPair G R β L Ms ((x + 2 : ℕ) : ZMod L) := by
  have h2 : 2 ≤ L := by omega
  rw [pairE_eq_expect G R β laySlab layCoef laySlab_length x y hL]
  have hfun : (fun U : Link4D (cons4 L Ms) → G ↦
        slabPoly G R β laySlab layCoef (reflLinkConfig0 U) *
          slabPoly G R β laySlab layCoef (shift0Conf ((x + 1 : ℕ) : ℤ) U)) =
      fun U ↦ lay G R β L Ms (-1) U * lay G R β L Ms (((x + 1 : ℕ) : ℤ) : ZMod L) U := by
    funext U
    rw [slabPoly_laySlab G R β h2, slabPoly_laySlab G R β h2, lay_reflLinkConfig0,
      lay_shift0Conf, zero_add]
  rw [hfun, expect_lay_mul_lay G R β (-1 : ZMod L) _]
  congr 1
  push_cast
  ring

/-- The mean of a layer lies between `0` and the bound of the layer. -/
lemma layMean_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    0 ≤ layMean G R β L Ms ∧ layMean G R β L Ms ≤ layC β d Ms := by
  have hs := continuous_charPlaq G R
  unfold layMean
  constructor
  · exact ymExpect4D_nonneg G hs β _ fun U ↦ (lay_bounds G R hβ 0 U).1
  · have h := abs_ymExpect4D_le G hs β (cons4 L Ms) (continuous_lay G R β (0 : ZMod L))
      (fun U ↦ abs_lay_le G R hβ 0 U)
    exact (le_abs_self _).trans h

/-- The mean of the product of two layers lies between `0` and the square of the bound. -/
lemma layPair_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (g : ZMod L) :
    0 ≤ layPair G R β L Ms g ∧ layPair G R β L Ms g ≤ layC β d Ms ^ 2 := by
  have hs := continuous_charPlaq G R
  have hc : Continuous (fun U : Link4D (cons4 L Ms) → G ↦
      lay G R β L Ms 0 U * lay G R β L Ms g U) :=
    (continuous_lay G R β (0 : ZMod L)).mul (continuous_lay G R β g)
  unfold layPair
  constructor
  · exact ymExpect4D_nonneg G hs β _ fun U ↦
      mul_nonneg (lay_bounds G R hβ 0 U).1 (lay_bounds G R hβ g U).1
  · have h := abs_ymExpect4D_le G hs β (cons4 L Ms) hc (B := layC β d Ms ^ 2) (fun U ↦ by
      show |lay G R β L Ms 0 U * lay G R β L Ms g U| ≤ layC β d Ms ^ 2
      rw [abs_mul, sq]
      exact mul_le_mul (abs_lay_le G R hβ 0 U) (abs_lay_le G R hβ g U) (abs_nonneg _)
        (layC_nonneg hβ d))
    exact (le_abs_self _).trans h

/-- **The antipodal pair of layers.** On the circle `2N`: the mean of the product of two
    layers `N` steps apart is at most the mean of the product of two layers `2b + 2` steps
    apart, for every `b` with `b + 2 ≤ N`. -/
theorem layPair_antipodal_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero (2 * N)] (b : ℕ) (hb : b + 2 ≤ N) :
    layPair G R β (2 * N) Ms ((N : ℕ) : ZMod (2 * N)) ≤
      layPair G R β (2 * N) Ms ((2 * b + 2 : ℕ) : ZMod (2 * N)) := by
  obtain ⟨c, hc⟩ : ∃ c, b + 2 + c = N := ⟨N - 2 - b, by omega⟩
  have cs := wilson_pair_cs G R hβ (Ms := Ms) laySlab layCoef 1 laySlab_length b c c b (2 * N)
    (by omega) (by omega)
  rw [pairE_laySlab G R β (b + c) (b + c) (by omega),
    pairE_laySlab G R β (2 * b) (2 * c) (by omega),
    pairE_laySlab G R β (2 * c) (2 * b) (by omega)] at cs
  have e1 : ((b + c + 2 : ℕ) : ZMod (2 * N)) = ((N : ℕ) : ZMod (2 * N)) := by
    rw [show b + c + 2 = N by omega]
  have e2 : ((2 * c + 2 : ℕ) : ZMod (2 * N)) = -((2 * b + 2 : ℕ) : ZMod (2 * N)) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show 2 * c + 2 + (2 * b + 2) = 2 * N by omega,
      ZMod.natCast_self]
  rw [e1, e2, layPair_neg G R β] at cs
  have h0 := (layPair_bounds G R hβ (2 * N) (Ms := Ms) ((2 * b + 2 : ℕ) : ZMod (2 * N))).1
  have cs2 : layPair G R β (2 * N) Ms ((N : ℕ) : ZMod (2 * N)) ^ 2 ≤
      layPair G R β (2 * N) Ms ((2 * b + 2 : ℕ) : ZMod (2 * N)) ^ 2 := by
    rw [sq (layPair G R β (2 * N) Ms ((2 * b + 2 : ℕ) : ZMod (2 * N)))]
    exact cs
  exact (le_abs_self _).trans ((sq_le_sq.mp cs2).trans (le_of_eq (abs_of_nonneg h0)))

/-- **The decay of the covariance of two layers.** On the circle `L = 4 + h + g'` over the
    slice `Ms`, where the comparison of the times `n₀` and `2 n₀` over `Ms` is nonnegative and
    below `log 2` and `n₀ ≤ g' + 1`: the covariance of two layers `h + 2` steps apart is at most
    `η ^ (h / n₀) C ^ 2 + 12 C ^ 2 η ^ ⌊(g' + 1) / n₀⌋` in absolute value, `η = exp A - 1` with
    `A` that comparison and `C` the bound of the layer. -/
theorem layPair_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n₀ : ℕ)
    [NeZero n₀] (L : ℕ) [NeZero L] (hA0 : 0 ≤ exactAxis0Defect G R β n₀ Ms)
    (hA : exactAxis0Defect G R β n₀ Ms < Real.log 2) (h g' : ℕ) (hL : 4 + h + g' = L)
    (hg' : n₀ ≤ g' + 1) :
    |layPair G R β L Ms ((h + 2 : ℕ) : ZMod L) - layMean G R β L Ms ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β n₀ Ms) - 1) ^ ((h : ℝ) / (n₀ : ℝ)) *
          layC β d Ms ^ 2 +
        12 * layC β d Ms ^ 2 *
          (Real.exp (exactAxis0Defect G R β n₀ Ms) - 1) ^ ((g' + 1) / n₀) := by
  have key := wilson_slab_variance_cluster G R hβ Ms n₀ L hA laySlab layCoef 1 laySlab_length
    0 h g' (by omega) hg'
  rw [pairE_laySlab G R β (0 + h) g' (by omega), pairE_laySlab G R β 0 (g' + h) (by omega),
    meanE_laySlab G R β (1 + 1 + 0 + h + g') (by omega), sum_abs_layCoef_mul_slabC] at key
  simp only [zero_add] at key
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β n₀ Ms) - 1 := by
    have := Real.add_one_le_exp (exactAxis0Defect G R β n₀ Ms)
    linarith
  have hpow0 : 0 ≤ (Real.exp (exactAxis0Defect G R β n₀ Ms) - 1) ^ ((h : ℝ) / (n₀ : ℝ)) :=
    Real.rpow_nonneg hη0 _
  have hfirst : layPair G R β L Ms ((2 : ℕ) : ZMod L) - layMean G R β L Ms ^ 2 ≤
      layC β d Ms ^ 2 := by
    have h1 := (layPair_bounds G R hβ L (Ms := Ms) ((2 : ℕ) : ZMod L)).2
    have h2 := sq_nonneg (layMean G R β L Ms)
    linarith
  exact key.trans (add_le_add (mul_le_mul_of_nonneg_left hfirst hpow0) le_rfl)

end LayerPairs

/-! ## Part 5. Two layers near each other, on the half box and on the full box -/

section Holonomy

variable {G : Type*} [Group G] {L : ℕ} {Ms : Fin 3 → ℕ}

/-- The holonomy of a plaquette with a time side reads the links of its two slices and the
    time-like links between them. -/
lemma hol_congr_time {U₁ U₂ : Link4D (cons4 L Ms) → G} (t : ZMod L) (x : Site3D Ms) (b : Fin 3)
    (h0 : ∀ y : Site3D Ms, U₁ (consSite4D t y, (0 : Fin 4)) = U₂ (consSite4D t y, (0 : Fin 4)))
    (hs0 : ∀ (y : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D t y, Fin.succ c) = U₂ (consSite4D t y, Fin.succ c))
    (hs1 : ∀ (y : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D (t + 1) y, Fin.succ c) = U₂ (consSite4D (t + 1) y, Fin.succ c)) :
    plaquetteHolonomy4D U₁ (plaqSplitEquiv L Ms (Sum.inl (t, (x, b)))) =
      plaquetteHolonomy4D U₂ (plaqSplitEquiv L Ms (Sum.inl (t, (x, b)))) := by
  rw [plaqSplitEquiv_inl]
  unfold plaquetteHolonomy4D
  dsimp only
  rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ, h0 x, hs1 x b, h0 (shiftSite3D x b),
    hs0 x b]

/-- The holonomy of a plaquette of a slice reads the links of that slice. -/
lemma hol_congr_space {U₁ U₂ : Link4D (cons4 L Ms) → G} (t : ZMod L) (x : Site3D Ms)
    (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 })
    (hs0 : ∀ (y : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D t y, Fin.succ c) = U₂ (consSite4D t y, Fin.succ c)) :
    plaquetteHolonomy4D U₁ (plaqSplitEquiv L Ms (Sum.inr (t, (x, ab)))) =
      plaquetteHolonomy4D U₂ (plaqSplitEquiv L Ms (Sum.inr (t, (x, ab)))) := by
  rw [plaqSplitEquiv_inr]
  unfold plaquetteHolonomy4D
  dsimp only
  rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ, hs0 x ab.1.1,
    hs0 (shiftSite3D x ab.1.1) ab.1.2, hs0 (shiftSite3D x ab.1.2) ab.1.1, hs0 x ab.1.2]

end Holonomy

section Near

open Aperanton.SlabTwoSliceReduction4D (slabClosed slabClosed_temporal slabClosed_spatial)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
  (pullConfig plaqMap_inl plaqMap_inr timeMap_add_natCast holonomy_plaqMap_inl
    holonomy_plaqMap_inr)

variable (G : Type*) [Group G] [TopologicalSpace G]
variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **A layer reads the closed slab of its two slices.** Two configurations that agree on the
    links of the closed slab of the slices `q, …, q + w` have the same layer at the time
    `q + k`, `k + 1 ≤ w`. -/
lemma lay_congr_of_slabClosed {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} (q : ZMod L)
    (w k : ℕ) (hk : k + 1 ≤ w) {U₁ U₂ : Link4D (cons4 L Ms) → G}
    (h : ∀ e : Link4D (cons4 L Ms), slabClosed q w e → U₁ e = U₂ e) :
    lay G R β L Ms (q + (k : ZMod L)) U₁ = lay G R β L Ms (q + (k : ZMod L)) U₂ := by
  have ht : ∀ y : Site3D Ms, U₁ (consSite4D (q + (k : ZMod L)) y, (0 : Fin 4)) =
      U₂ (consSite4D (q + (k : ZMod L)) y, (0 : Fin 4)) := fun y ↦
    h _ ((slabClosed_temporal q w _ y).mpr
      (show ∃ j : ℕ, j < w ∧ q + (k : ZMod L) = q + (j : ZMod L) from ⟨k, by omega, rfl⟩))
  have hs0 : ∀ (y : Site3D Ms) (c : Fin 3), U₁ (consSite4D (q + (k : ZMod L)) y, Fin.succ c) =
      U₂ (consSite4D (q + (k : ZMod L)) y, Fin.succ c) := fun y c ↦
    h _ ((slabClosed_spatial q w _ y c).mpr
      (show ∃ j : ℕ, j < w + 1 ∧ q + (k : ZMod L) = q + (j : ZMod L) from
        ⟨k, by omega, rfl⟩))
  have hs1 : ∀ (y : Site3D Ms) (c : Fin 3),
      U₁ (consSite4D (q + (k : ZMod L) + 1) y, Fin.succ c) =
        U₂ (consSite4D (q + (k : ZMod L) + 1) y, Fin.succ c) := fun y c ↦
    h _ ((slabClosed_spatial q w _ y c).mpr
      (show ∃ j : ℕ, j < w + 1 ∧ q + (k : ZMod L) + 1 = q + (j : ZMod L) from
        ⟨k + 1, by omega, by push_cast; ring⟩))
  unfold lay plaqW
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases e with ⟨x, b⟩
      rw [show layerPlaq L (q + (k : ZMod L)) (Sum.inl (x, b)) =
          plaqSplitEquiv L Ms (Sum.inl (q + (k : ZMod L), (x, b))) from rfl,
        hol_congr_time _ x b ht hs0 hs1]
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with ⟨x, ab⟩
      rw [show layerPlaq L (q + (k : ZMod L)) (Sum.inr (x, ab)) =
          plaqSplitEquiv L Ms (Sum.inr (q + (k : ZMod L), (x, ab))) from rfl,
        hol_congr_space _ x ab hs0]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ab⟩
    rw [show layerPlaq L (q + (k : ZMod L) + 1) (Sum.inr (x, ab)) =
        plaqSplitEquiv L Ms (Sum.inr (q + (k : ZMod L) + 1, (x, ab))) from rfl,
      hol_congr_space _ x ab hs1]

/-- The variable of a plaquette does not change under a change of gauge. -/
lemma plaqW_gaugeTransform4D {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : Fin 4 → ℕ}
    (γ : Site4D N → G) (U : Link4D N → G) (p : Plaquette4D N) :
    plaqW G R β (gaugeTransform4D γ U) p = plaqW G R β U p := by
  unfold plaqW
  rw [plaquetteHolonomy4D_gaugeTransform, shiftedChar_conj]

/-- A layer does not change under a change of gauge. -/
lemma lay_gaugeTransform4D {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L : ℕ} (τ : ZMod L)
    (γ : Site4D (cons4 L Ms) → G) (U : Link4D (cons4 L Ms) → G) :
    lay G R β L Ms τ (gaugeTransform4D γ U) = lay G R β L Ms τ U := by
  unfold lay
  simp only [plaqW_gaugeTransform4D]

/-- **A layer of a carried slab.** The layer at the time `q + k` of the circle `L`, read in the
    configuration pulled back from the circle `L'`, is the layer at the time `p + k` of the
    circle `L'`, for `k + 1 < L`. -/
lemma lay_pullConfig {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L L' : ℕ} (q : ZMod L)
    (p : ZMod L') {k : ℕ} (hk : k + 1 < L) (V : Link4D (cons4 L' Ms) → G) :
    lay G R β L Ms (q + (k : ZMod L)) (pullConfig q p V) =
      lay G R β L' Ms (p + (k : ZMod L')) V := by
  have e1 : q + (k : ZMod L) + 1 = q + ((k + 1 : ℕ) : ZMod L) := by
    push_cast
    ring
  have e2 : p + (k : ZMod L') + 1 = p + ((k + 1 : ℕ) : ZMod L') := by
    push_cast
    ring
  unfold lay plaqW
  rw [e1, e2]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases e with ⟨x, b⟩
      rw [show layerPlaq L (q + (k : ZMod L)) (Sum.inl (x, b)) =
          plaqSplitEquiv L Ms (Sum.inl (q + (k : ZMod L), (x, b))) from rfl,
        ← holonomy_plaqMap_inl q p hk x b V, plaqMap_inl,
        timeMap_add_natCast q p (by omega : k < L)]
      rfl
    · congr 1
      refine Finset.sum_congr rfl fun pl _ ↦ ?_
      rcases pl with ⟨x, ab⟩
      rw [show layerPlaq L (q + (k : ZMod L)) (Sum.inr (x, ab)) =
          plaqSplitEquiv L Ms (Sum.inr (q + (k : ZMod L), (x, ab))) from rfl,
        ← holonomy_plaqMap_inr q p _ x ab V, plaqMap_inr,
        timeMap_add_natCast q p (by omega : k < L)]
      rfl
  · congr 1
    refine Finset.sum_congr rfl fun pl _ ↦ ?_
    rcases pl with ⟨x, ab⟩
    rw [show layerPlaq L (q + ((k + 1 : ℕ) : ZMod L)) (Sum.inr (x, ab)) =
        plaqSplitEquiv L Ms (Sum.inr (q + ((k + 1 : ℕ) : ZMod L), (x, ab))) from rfl,
      ← holonomy_plaqMap_inr q p _ x ab V, plaqMap_inr,
      timeMap_add_natCast q p (by omega : k + 1 < L)]
    rfl

end Near

section NearBox

open Aperanton.SlabTwoSliceReduction4D (slabClosed)
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
  (pullConfig box_slabTerm_mean_shift_of_le)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The mean of a layer on the half box and on the full box.** At the side `2N` over the
    slice `slice4 N`, where the box of the side `N` reads at most `r ≤ 1/40`: the means of a
    layer on the two boxes differ by at most `3 C (exp (43 r) - 1)`, `C` the bound of the
    layer. -/
theorem box_layMean_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) :
    |layMean G R β (2 * (2 * N)) (slice4 N) - layMean G R β (2 * N) (slice4 N)| ≤
      3 * (layC β d (slice4 N) * (Real.exp (43 * r) - 1)) := by
  have hN : 0 < N := NeZero.pos N
  have hloc : ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)),
        slabClosed (0 : ZMod (2 * N)) (0 + 1) e → U₁ e = U₂ e) →
      lay G R β (2 * N) (slice4 N) 0 U₁ = lay G R β (2 * N) (slice4 N) 0 U₂ := by
    intro U₁ U₂ hU
    have a := lay_congr_of_slabClosed G R β (0 : ZMod (2 * N)) (0 + 1) 0 (by omega) hU
    simpa only [Nat.cast_zero, zero_add] using a
  have h := box_slabTerm_mean_shift_of_le G R hβ N hr hr40 0 (by omega) (0 : ZMod (2 * N))
    (0 : ZMod (2 * (2 * N))) (continuous_lay G R β (0 : ZMod (2 * N))) hloc
    (fun γ U ↦ lay_gaugeTransform4D G R β 0 γ U) (fun U ↦ abs_lay_le G R hβ 0 U)
  have hfun : (fun U : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
        lay G R β (2 * N) (slice4 N) 0 (pullConfig (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N))) U)) =
      lay G R β (2 * (2 * N)) (slice4 N) 0 := by
    funext U
    have a := lay_pullConfig G R β (Ms := slice4 N) (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N)))
      (k := 0) (by omega) U
    simpa only [Nat.cast_zero, zero_add] using a
  rw [hfun] at h
  exact h

/-- **The mean of the product of two layers on the half box and on the full box.** At the side
    `2N` over the slice `slice4 N`, where the box of the side `N` reads at most `r ≤ 1/40`: for
    two layers `g` steps of time apart, `g + 1 ≤ N`, the means of their product on the two
    boxes differ by at most `3 C ^ 2 (exp (43 r) - 1)`. -/
theorem box_layPair_shift {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr40 : r ≤ 1 / 40) (g : ℕ) (hg : g + 1 ≤ N) :
    |layPair G R β (2 * (2 * N)) (slice4 N) ((g : ℕ) : ZMod (2 * (2 * N))) -
        layPair G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N))| ≤
      3 * (layC β d (slice4 N) ^ 2 * (Real.exp (43 * r) - 1)) := by
  have hN : 0 < N := NeZero.pos N
  have hF : Continuous (fun U : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      lay G R β (2 * N) (slice4 N) 0 U *
        lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) U) :=
    (continuous_lay G R β (0 : ZMod (2 * N))).mul (continuous_lay G R β _)
  have hloc : ∀ U₁ U₂ : Link4D (cons4 (2 * N) (slice4 N)) → G,
      (∀ e : Link4D (cons4 (2 * N) (slice4 N)),
        slabClosed (0 : ZMod (2 * N)) (g + 1) e → U₁ e = U₂ e) →
      lay G R β (2 * N) (slice4 N) 0 U₁ *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) U₁ =
        lay G R β (2 * N) (slice4 N) 0 U₂ *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) U₂ := by
    intro U₁ U₂ hU
    have a := lay_congr_of_slabClosed G R β (0 : ZMod (2 * N)) (g + 1) 0 (by omega) hU
    have b := lay_congr_of_slabClosed G R β (0 : ZMod (2 * N)) (g + 1) g (by omega) hU
    simp only [Nat.cast_zero, zero_add] at a b
    rw [a, b]
  have hgauge : ∀ (γ : Site4D (cons4 (2 * N) (slice4 N)) → G)
      (U : Link4D (cons4 (2 * N) (slice4 N)) → G),
      lay G R β (2 * N) (slice4 N) 0 (gaugeTransform4D γ U) *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) (gaugeTransform4D γ U) =
        lay G R β (2 * N) (slice4 N) 0 U *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) U := by
    intro γ U
    rw [lay_gaugeTransform4D, lay_gaugeTransform4D]
  have hC : ∀ U : Link4D (cons4 (2 * N) (slice4 N)) → G,
      |lay G R β (2 * N) (slice4 N) 0 U *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N)) U| ≤
        layC β d (slice4 N) ^ 2 := by
    intro U
    rw [abs_mul, sq]
    exact mul_le_mul (abs_lay_le G R hβ 0 U) (abs_lay_le G R hβ _ U) (abs_nonneg _)
      (layC_nonneg hβ d)
  have h := box_slabTerm_mean_shift_of_le G R hβ N hr hr40 g hg (0 : ZMod (2 * N))
    (0 : ZMod (2 * (2 * N))) hF hloc hgauge hC
  have hfun : (fun U : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
        lay G R β (2 * N) (slice4 N) 0
            (pullConfig (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N))) U) *
          lay G R β (2 * N) (slice4 N) ((g : ℕ) : ZMod (2 * N))
            (pullConfig (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N))) U)) =
      fun U ↦ lay G R β (2 * (2 * N)) (slice4 N) 0 U *
        lay G R β (2 * (2 * N)) (slice4 N) ((g : ℕ) : ZMod (2 * (2 * N))) U := by
    funext U
    have a := lay_pullConfig G R β (Ms := slice4 N) (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N)))
      (k := 0) (by omega) U
    have b := lay_pullConfig G R β (Ms := slice4 N) (0 : ZMod (2 * N)) (0 : ZMod (2 * (2 * N)))
      (k := g) (by omega) U
    simp only [Nat.cast_zero, zero_add] at a b
    rw [a, b]
  rw [hfun] at h
  exact h

end NearBox

/-! ## Part 6. The sums over the two circles -/

section Sums

/-- A sum over `ZMod L` is the sum over the numbers below `L`. -/
lemma sum_zmod_eq_sum_range (L : ℕ) [NeZero L] (f : ZMod L → ℝ) :
    ∑ g : ZMod L, f g = ∑ i ∈ Finset.range L, f ((i : ℕ) : ZMod L) := by
  symm
  refine Finset.sum_nbij' (fun i : ℕ ↦ ((i : ℕ) : ZMod L)) (fun g : ZMod L ↦ ZMod.val g)
    ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro g _
    exact Finset.mem_range.mpr (ZMod.val_lt g)
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro g _
    exact ZMod.natCast_zmod_val g
  · intro i _
    rfl

/-- **The sum over the circle `2N` less the sum over the circle `4N`.** With `ch i - cf i ≤ A`
    for `i < N`, `ch i - cf (i + 2N) ≤ A` for `N < i < 2N`, `ch N ≤ B + A` and `-cf i ≤ B` for
    `N ≤ i ≤ 3N`: the difference of the two sums is at most `(2N + 1) A + (2N + 2) B`. -/
lemma sum_half_sub_sum_full_le (N : ℕ) (hN : 1 ≤ N) (ch cf : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h1 : ∀ i, i < N → ch i - cf i ≤ A)
    (h2 : ∀ i, N + 1 ≤ i → i < 2 * N → ch i - cf (i + 2 * N) ≤ A) (h3 : ch N ≤ B + A)
    (h4 : ∀ i, N ≤ i → i ≤ 3 * N → -cf i ≤ B) :
    ∑ i ∈ Finset.range (2 * N), ch i - ∑ i ∈ Finset.range (2 * (2 * N)), cf i ≤
      (2 * (N : ℝ) + 1) * A + (2 * (N : ℝ) + 2) * B := by
  have e1 : ∑ i ∈ Finset.range (2 * N), ch i =
      ∑ i ∈ Finset.range N, ch i + (ch N + ∑ i ∈ Finset.Ico (N + 1) (2 * N), ch i) := by
    rw [← Finset.sum_range_add_sum_Ico ch (show N ≤ 2 * N by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show N < 2 * N by omega)]
  have e2 : ∑ i ∈ Finset.range (2 * (2 * N)), cf i =
      ∑ i ∈ Finset.range N, cf i + (∑ i ∈ Finset.Ico N (3 * N + 1), cf i +
        ∑ i ∈ Finset.Ico (3 * N + 1) (2 * (2 * N)), cf i) := by
    rw [← Finset.sum_range_add_sum_Ico cf (show N ≤ 2 * (2 * N) by omega),
      Finset.sum_Ico_consecutive cf (show N ≤ 3 * N + 1 by omega)
        (show 3 * N + 1 ≤ 2 * (2 * N) by omega)]
  have e3 : ∑ i ∈ Finset.Ico (3 * N + 1) (2 * (2 * N)), cf i =
      ∑ i ∈ Finset.Ico (N + 1) (2 * N), cf (i + 2 * N) := by
    rw [show 3 * N + 1 = N + 1 + 2 * N by omega, show 2 * (2 * N) = 2 * N + 2 * N by omega,
      ← Finset.sum_Ico_add' cf (N + 1) (2 * N) (2 * N)]
  have b1 : ∑ i ∈ Finset.range N, ch i - ∑ i ∈ Finset.range N, cf i ≤ (N : ℝ) * A := by
    rw [← Finset.sum_sub_distrib]
    have h := Finset.sum_le_card_nsmul (Finset.range N) (fun i ↦ ch i - cf i) A
      (fun i hi ↦ h1 i (Finset.mem_range.mp hi))
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have b2 : ∑ i ∈ Finset.Ico (N + 1) (2 * N), ch i -
      ∑ i ∈ Finset.Ico (N + 1) (2 * N), cf (i + 2 * N) ≤ (N : ℝ) * A := by
    rw [← Finset.sum_sub_distrib]
    have h := Finset.sum_le_card_nsmul (Finset.Ico (N + 1) (2 * N))
      (fun i ↦ ch i - cf (i + 2 * N)) A
      (fun i hi ↦ h2 i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    have hc : ((2 * N - (N + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : 2 * N - (N + 1) ≤ N)
    exact h.trans (mul_le_mul_of_nonneg_right hc hA)
  have b3 : -∑ i ∈ Finset.Ico N (3 * N + 1), cf i ≤ (2 * (N : ℝ) + 1) * B := by
    rw [← Finset.sum_neg_distrib]
    have h := Finset.sum_le_card_nsmul (Finset.Ico N (3 * N + 1)) (fun i ↦ -cf i) B
      (fun i hi ↦ h4 i (Finset.mem_Ico.mp hi).1 (by
        have := (Finset.mem_Ico.mp hi).2
        omega))
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    have hc : ((3 * N + 1 - N : ℕ) : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      rw [show 3 * N + 1 - N = 2 * N + 1 by omega]
      push_cast
      exact le_refl _
    exact h.trans (mul_le_mul_of_nonneg_right hc hB)
  have hgoal : (2 * (N : ℝ) + 1) * A + (2 * (N : ℝ) + 2) * B =
      (N : ℝ) * A + (B + A) + (N : ℝ) * A + (2 * (N : ℝ) + 1) * B := by ring
  rw [e1, e2, e3, hgoal]
  linarith [b1, b2, b3, h3]

/-- The number of the links and of the plaquettes of the slice `slice4 N`. -/
lemma card_link3D_and_plaquette3D_slice4 (N : ℕ) [NeZero N] :
    Fintype.card (Link3D (slice4 N)) = 192 * N ^ 3 ∧
      Fintype.card (Plaquette3D (slice4 N)) = 192 * N ^ 3 := by
  have hsite : Fintype.card (Site3D (slice4 N)) = 64 * N ^ 3 := by
    have : NeZero (4 * N) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩
    change Fintype.card (Fin 3 → ZMod (4 * N)) = 64 * N ^ 3
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  have hpair3 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_prod, hsite, Fintype.card_fin]
    ring
  · rw [Fintype.card_prod, hsite, hpair3]
    ring

/-- The bound of a layer of the slice `slice4 N` is `384 N ^ 3 β (2d + 1)`. -/
lemma layC_slice4 (β : ℝ) (d N : ℕ) [NeZero N] :
    layC β d (slice4 N) = 384 * (N : ℝ) ^ 3 * (β * (2 * (d : ℝ) + 1)) := by
  obtain ⟨hlk, hpl⟩ := card_link3D_and_plaquette3D_slice4 N
  unfold layC
  rw [hlk, hpl]
  push_cast
  ring

end Sums

/-! ## Part 7. The curvature of the comparison at an even side -/

section Curvature

open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (defectSlope_eq_meanAction_shift)
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D (q0_4d_le_mul)
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
  (exp_fortythree_mul_sub_one_le)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The curvature of the comparison of the side `2N` on the two circles.** At `β > 0` it is
    twice the variance of the plaquette sum on the half box `cons4 (2N) (slice4 N)` less its
    variance on the full box `cons4 (4N) (slice4 N)`. -/
theorem defectCurvature_eq_two_mul_actionVariance_sub {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    defectCurvature (charPlaq G R) β (2 * N) =
      2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N)) -
        actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) := by
  have hs := continuous_charPlaq G R
  have h1 := Aperanton.Klitys.hasDerivAt_defectSlope (G := G) hs β (2 * N)
  have h2 := ((Aperanton.Klitys.hasDerivAt_ymExpect4D_plaqSum (G := G) hs β
      (cons4 (2 * N) (slice4 N))).const_mul 2).sub
    (Aperanton.Klitys.hasDerivAt_ymExpect4D_plaqSum (G := G) hs β
      (cons4 (2 * (2 * N)) (slice4 N)))
  have hev : (fun b : ℝ ↦ defectSlope (charPlaq G R) b (2 * N)) =ᶠ[𝓝 β]
      fun b : ℝ ↦
        2 * ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
            (plaqSum (charPlaq G R)) -
          ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
            (plaqSum (charPlaq G R)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact defectSlope_eq_meanAction_shift G R hb N
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **THE CURVATURE OF THE COMPARISON FROM THE READING OF THE BOX OF HALF THE SIDE.** At a
    coupling `β > 0` and a side `N ≥ 4`, where the box of the side `N` reads at most
    `r ≤ 1/86`: with `C` the bound of a layer of the slice `slice4 N`,

    `β ^ 2 A''(β; 2N) ≤ 4 N (44 N + 35) C ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem sq_mul_defectCurvature_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    β ^ 2 * defectCurvature (charPlaq G R) β (2 * N) ≤
      4 * (N : ℝ) * (44 * (N : ℝ) + 35) * layC β d (slice4 N) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := by
  have hβ0 : 0 ≤ β := hβ.le
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr40 : r ≤ 1 / 40 := hr86.trans (by norm_num)
  -- the readings of the box of the side `N`
  have hA0' : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have hr0 : 0 ≤ r := hA0'.trans hr
  obtain ⟨hq1, hq0⟩ := q0_4d_le_mul hA0' (hr.trans hr40)
  have hlog : (11 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ Real.log 2 := by
    have := SwapDefectChain.two_fifths_lt_log_two
    linarith
  have hE : exactAxis0Defect G R β N (slice4 N) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ0 N).2.2 (hq1.trans hlog)
  have hE0 : 0 ≤ exactAxis0Defect G R β N (slice4 N) := (kernel_box_facts G R hβ0 N).2.1
  have hE43 : exactAxis0Defect G R β N (slice4 N) ≤ 43 * r := by linarith
  have hlt : exactAxis0Defect G R β N (slice4 N) < Real.log 2 := by
    have h2 := Real.log_two_gt_d9
    have h3 : (43 : ℝ) * r ≤ 1 / 2 := by linarith
    norm_num at h2
    linarith
  -- the four numbers of the bound
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = Real.exp (exactAxis0Defect G R β N (slice4 N)) - 1 :=
    ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hηdef]
    have := Real.add_one_le_exp (exactAxis0Defect G R β N (slice4 N))
    linarith
  have hη : η ≤ 86 * r := by
    rw [hηdef]
    have h1 := Real.exp_le_exp.mpr hE43
    have h2 := exp_fortythree_mul_sub_one_le hr0 hr86
    linarith
  have hx0 : (0 : ℝ) ≤ 86 * r := by positivity
  have hx1 : 86 * r ≤ 1 := by linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = Real.exp (43 * r) - 1 := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hεdef]
    have := Real.add_one_le_exp (43 * r)
    linarith
  have hε : ε ≤ 86 * r := by
    rw [hεdef]
    exact exp_fortythree_mul_sub_one_le hr0 hr86
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := ⟨_, rfl⟩
  have he0 : (0 : ℝ) ≤ ((N : ℝ) - 4) / (N : ℝ) := div_nonneg (by linarith) hNr.le
  have he1 : ((N : ℝ) - 4) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNr]
    linarith
  have hxρ : 86 * r ≤ ρ := by
    rw [hρdef]
    have h := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he0 he1
    rwa [Real.rpow_one] at h
  have hρ0 : 0 ≤ ρ := hx0.trans hxρ
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = layC β d (slice4 N) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact layC_nonneg hβ0 d
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  rw [← hCdef, ← hρdef]
  -- the means and the covariances of the layers on the two circles
  obtain ⟨μh, hμh⟩ : ∃ μh : ℝ, μh = layMean G R β (2 * N) (slice4 N) := ⟨_, rfl⟩
  obtain ⟨μf, hμf⟩ : ∃ μf : ℝ, μf = layMean G R β (2 * (2 * N)) (slice4 N) := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℕ → ℝ, ∀ i, ch i =
      layPair G R β (2 * N) (slice4 N) ((i : ℕ) : ZMod (2 * N)) - μh ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℝ, ∀ i, cf i =
      layPair G R β (2 * (2 * N)) (slice4 N) ((i : ℕ) : ZMod (2 * (2 * N))) - μf ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hμh0 := layMean_bounds G R hβ0 (2 * N) (Ms := slice4 N)
  have hμf0 := layMean_bounds G R hβ0 (2 * (2 * N)) (Ms := slice4 N)
  rw [← hμh, ← hCdef] at hμh0
  rw [← hμf, ← hCdef] at hμf0
  have hmean : |μf - μh| ≤ 3 * (C * ε) := by
    rw [hμf, hμh, hCdef, hεdef]
    exact box_layMean_shift G R hβ0 N hr hr40
  have hmeansq : μf ^ 2 - μh ^ 2 ≤ 6 * C ^ 2 * ε := by
    have h1 := abs_le.mp hmean
    have t1 : 0 ≤ (3 * (C * ε) - (μf - μh)) * (μf + μh) :=
      mul_nonneg (by linarith [h1.2]) (by linarith [hμf0.1, hμh0.1])
    have t2 : 0 ≤ C * ε * (2 * C - (μf + μh)) :=
      mul_nonneg (mul_nonneg hC0 hε0) (by linarith [hμf0.2, hμh0.2])
    nlinarith [t1, t2]
  -- two layers near each other
  have hnear : ∀ g : ℕ, g + 1 ≤ N → ch g - cf g ≤ 9 * C ^ 2 * ε := by
    intro g hg
    have h := abs_le.mp (box_layPair_shift G R hβ0 N hr hr40 g hg)
    rw [← hCdef, ← hεdef] at h
    rw [hch g, hcf g]
    linarith [h.1, hmeansq]
  -- two layers far from each other on the full circle
  have hfar : ∀ i : ℕ, 2 ≤ i → N ≤ i + 2 → i + 1 ≤ 3 * N → |cf i| ≤ 13 * C ^ 2 * ρ := by
    intro i hi2 hiN hi3
    have key := layPair_cluster G R hβ0 N (2 * (2 * N)) (Ms := slice4 N) hE0 hlt (i - 2)
      (4 * N - 2 - i) (by omega) (by omega)
    rw [show i - 2 + 2 = i by omega, ← hμf, ← hCdef, ← hηdef] at key
    have hp1 : η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) ≤ ρ := by
      have ha : (0 : ℝ) ≤ ((i - 2 : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNr.le
      have hb : ((N : ℝ) - 4) / (N : ℝ) ≤ ((i - 2 : ℕ) : ℝ) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNr.le
        have : (N : ℝ) ≤ ((i - 2 : ℕ) : ℝ) + 4 := by
          exact_mod_cast (by omega : N ≤ i - 2 + 4)
        linarith
      calc η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ))
          ≤ (86 * r) ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) := Real.rpow_le_rpow hη0 hη ha
        _ ≤ (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he0 hb
        _ = ρ := hρdef.symm
    have hp2 : η ^ ((4 * N - 2 - i + 1) / N) ≤ ρ := by
      have hk : (4 * N - 2 - i + 1) / N ≠ 0 := by
        have h1 : N ≤ 4 * N - 2 - i + 1 := by omega
        exact Nat.pos_iff_ne_zero.mp (Nat.div_pos h1 hNpos)
      exact ((pow_le_of_le_one hη0 (hη.trans hx1) hk).trans hη).trans hxρ
    rw [hcf i]
    calc |layPair G R β (2 * (2 * N)) (slice4 N) ((i : ℕ) : ZMod (2 * (2 * N))) - μf ^ 2|
        ≤ η ^ (((i - 2 : ℕ) : ℝ) / (N : ℝ)) * C ^ 2 +
            12 * C ^ 2 * η ^ ((4 * N - 2 - i + 1) / N) := key
      _ ≤ ρ * C ^ 2 + 12 * C ^ 2 * ρ :=
          add_le_add (mul_le_mul_of_nonneg_right hp1 hC2)
            (mul_le_mul_of_nonneg_left hp2 (by positivity))
      _ = 13 * C ^ 2 * ρ := by ring
  -- the four premises of the comparison of the two sums
  have h1 : ∀ i, i < N → ch i - cf i ≤ 9 * C ^ 2 * ε := fun i hi ↦ hnear i (by omega)
  have h2 : ∀ i, N + 1 ≤ i → i < 2 * N → ch i - cf (i + 2 * N) ≤ 9 * C ^ 2 * ε := by
    intro i hi1 hi2
    have e1 : ch i = ch (2 * N - i) := by
      rw [hch i, hch (2 * N - i)]
      have hc : ((i : ℕ) : ZMod (2 * N)) = -((2 * N - i : ℕ) : ZMod (2 * N)) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show i + (2 * N - i) = 2 * N by omega,
          ZMod.natCast_self]
      rw [hc, layPair_neg G R β]
    have e2 : cf (i + 2 * N) = cf (2 * N - i) := by
      rw [hcf (i + 2 * N), hcf (2 * N - i)]
      have hc : ((i + 2 * N : ℕ) : ZMod (2 * (2 * N))) =
          -((2 * N - i : ℕ) : ZMod (2 * (2 * N))) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
          show i + 2 * N + (2 * N - i) = 2 * (2 * N) by omega, ZMod.natCast_self]
      rw [hc, layPair_neg G R β]
    rw [e1, e2]
    exact hnear (2 * N - i) (by omega)
  have h3 : ch N ≤ 13 * C ^ 2 * ρ + 9 * C ^ 2 * ε := by
    have hanti := layPair_antipodal_le G R hβ0 (Ms := slice4 N) N ((N - 3) / 2) (by omega)
    have hn := hnear (2 * ((N - 3) / 2) + 2) (by omega)
    have hf := (abs_le.mp (hfar (2 * ((N - 3) / 2) + 2) (by omega) (by omega) (by omega))).2
    have hle : ch N ≤ ch (2 * ((N - 3) / 2) + 2) := by
      rw [hch N, hch (2 * ((N - 3) / 2) + 2)]
      linarith [hanti]
    linarith
  have h4 : ∀ i, N ≤ i → i ≤ 3 * N → -cf i ≤ 13 * C ^ 2 * ρ := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (3 * N) with hlt3 | hge3
    · have h := (abs_le.mp (hfar i (by omega) (by omega) (by omega))).1
      linarith
    · have hi : i = 3 * N := by omega
      have e : cf (3 * N) = cf N := by
        rw [hcf (3 * N), hcf N]
        have hc : ((3 * N : ℕ) : ZMod (2 * (2 * N))) = -((N : ℕ) : ZMod (2 * (2 * N))) := by
          rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show 3 * N + N = 2 * (2 * N) by omega,
            ZMod.natCast_self]
        rw [hc, layPair_neg G R β]
      rw [hi, e]
      have h := (abs_le.mp (hfar N (by omega) (by omega) (by omega))).1
      linarith
  have hsum := sum_half_sub_sum_full_le N (by omega) ch cf (A := 9 * C ^ 2 * ε)
    (B := 13 * C ^ 2 * ρ) (by positivity) (by positivity) h1 h2 h3 h4
  -- the variances of the action on the two circles
  have hVh : β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N)) =
      ((2 * N : ℕ) : ℝ) * ∑ i ∈ Finset.range (2 * N), ch i := by
    rw [sq_mul_actionVariance_eq_sum_layPair G R β (2 * N) (Ms := slice4 N),
      sum_zmod_eq_sum_range, ← hμh]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hch i).symm
  have hVf : β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) =
      ((2 * (2 * N) : ℕ) : ℝ) * ∑ i ∈ Finset.range (2 * (2 * N)), cf i := by
    rw [sq_mul_actionVariance_eq_sum_layPair G R β (2 * (2 * N)) (Ms := slice4 N),
      sum_zmod_eq_sum_range, ← hμf]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hcf i).symm
  have hexp : β ^ 2 * defectCurvature (charPlaq G R) β (2 * N) =
      4 * (N : ℝ) * (∑ i ∈ Finset.range (2 * N), ch i -
        ∑ i ∈ Finset.range (2 * (2 * N)), cf i) := by
    rw [defectCurvature_eq_two_mul_actionVariance_sub G R hβ N]
    have e : β ^ 2 * (2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N)) -
        actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))) =
        2 * (β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * N) (slice4 N))) -
          β ^ 2 * actionVariance (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N)) := by
      ring
    rw [e, hVh, hVf]
    push_cast
    ring
  have hfin : (2 * (N : ℝ) + 1) * (9 * C ^ 2 * ε) + (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ) ≤
      (44 * (N : ℝ) + 35) * C ^ 2 * ρ := by
    have hερ : ε ≤ ρ := hε.trans hxρ
    have hk : (0 : ℝ) ≤ (2 * (N : ℝ) + 1) * (9 * C ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hερ hk]
  rw [hexp]
  calc 4 * (N : ℝ) * (∑ i ∈ Finset.range (2 * N), ch i -
        ∑ i ∈ Finset.range (2 * (2 * N)), cf i)
      ≤ 4 * (N : ℝ) * ((2 * (N : ℝ) + 1) * (9 * C ^ 2 * ε) +
          (2 * (N : ℝ) + 2) * (13 * C ^ 2 * ρ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 * (N : ℝ) * ((44 * (N : ℝ) + 35) * C ^ 2 * ρ) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 4 * (N : ℝ) * (44 * (N : ℝ) + 35) * C ^ 2 * ρ := by ring

/-- **The curvature of the comparison, with the coupling divided out.** At `β > 0` and a side
    `N ≥ 4`, where the box of the side `N` reads at most `r ≤ 1/86`:

    `A''(β; 2N) ≤ 589824 N ^ 7 (44 N + 35) (2d + 1) ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem defectCurvature_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) β N ≤ r) (hr86 : r ≤ 1 / 86) :
    defectCurvature (charPlaq G R) β (2 * N) ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (2 * (d : ℝ) + 1) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := by
  have h := sq_mul_defectCurvature_le_of_le G R hβ N hN hr hr86
  rw [layC_slice4] at h
  have hβ2 : 0 < β ^ 2 := by positivity
  refine le_of_mul_le_mul_left (h.trans (le_of_eq ?_)) hβ2
  ring

end Curvature

/-! ## Part 8. The curvature of the read tilt at tilt zero -/

section ReadTilt

open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D (readCurv)
open Aperanton.CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D
  (readCurv_zero)

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The curvature of the read tilt at tilt zero from the reading of the box of half the
    coarse side.** At a colder coupling `b > 0`, every hotter coupling `β` and a coarse side
    `2N`, `N ≥ 4`, where the box of the side `N` reads at most `r ≤ 1/86` at `b`:

    `readCurv G (charPlaq G R) b β (2N) 0 ≤
      589824 N ^ 7 (44 N + 35) (b (2d + 1)) ^ 2 (86 r) ^ ((N - 4) / N)`. -/
theorem readCurv_zero_le_of_le {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 < b) (β : ℝ)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] (hN : 4 ≤ N) {r : ℝ}
    (hr : swapDefect4D G (charPlaq G R) b N ≤ r) (hr86 : r ≤ 1 / 86) :
    readCurv G (charPlaq G R) b β (2 * N) 0 ≤
      589824 * (N : ℝ) ^ 7 * (44 * (N : ℝ) + 35) * (b * (2 * (d : ℝ) + 1)) ^ 2 *
        (86 * r) ^ (((N : ℝ) - 4) / (N : ℝ)) := by
  rw [readCurv_zero G (continuous_charPlaq G R) b β (2 * N)]
  refine (sq_mul_defectCurvature_le_of_le G R hb N hN hr hr86).trans (le_of_eq ?_)
  rw [layC_slice4]
  ring

end ReadTilt

end

end Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
