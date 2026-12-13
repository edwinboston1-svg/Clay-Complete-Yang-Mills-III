/-
  Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
  The joint midpoint convexity of the density of a chain of layers on ONE flat box gives the
  nested hypothesis of the chain; with it, for two exterior potentials, the mean of a bounded
  function of the innermost layer under any inner potential moves by at most
  `2 BG (exp (2 (ℓ lam / κ) sqrt (q^N) diam) - 1)`.
-/
import Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

/-!
# From the joint convexity on one flat box to the chain, and the pickup for two exteriors

Layers `0, 1, 2, …` of dimensions `D 0, D 1, …`, the layer `0` outermost; `A k y x` couples the
layer `k + 1` (coordinates `y`) to the layer `k` (coordinates `x`); `flatLayeredDensity` is the
density of all the layers on the flat box of dimension `flatDim D K`.

WHAT THE MODULE PROVES.

* `FJC0` (`append_mem_box`, `append_midpoint`, `sum_sq_append`). Appended vectors: membership
  in a box, the midpoint, and the squared distance.
* `FJC1` (`midConvexOn_convexCombo`, `FlatChainConvex`, `flatChainConvex_succ_append`,
  `flatChainConvex_slice`). `FlatChainConvex K C`: the flat density of the layers `0, …, K`
  with the inner potential `C` on the layer `K` is midpoint convex with the modulus `κ` on the
  flat box. Its inequality at two appended points; its slice at a value `y` of the layer
  `K + 1` is `FlatChainConvex K (A K y ·)`.
* `FJC2` (`midConvexOn_of_flatChainConvex`, `flatChainConvex_head_marginal`,
  `chainConvex_of_flatChainConvex`). THE CHAIN FROM THE FLAT BOX: `FlatChainConvex K C` gives
  the convexity of `C + layeredExteriorV K` on the layer `K` (the outer layers integrated),
  gives `FlatChainConvex (K - 1)` for the inner potential `x ↦ F_y[C + A (K - 1) · x]` (the
  layer `K` integrated), and so gives `ChainConvex K C`, the nested hypothesis of roots 877,
  880 and 881 (the library's Prékopa–Leindler inequality for a marginal, at both ends).
* `FJC3` (`flatLayeredDensity_linPath_eq`, `flatChainConvex_linPath_of_ends`). Along the
  straight path the flat density is the convex combination of its two ends, so
  `FlatChainConvex` at the two ends gives it at every point of the path.
* `FJC4` (`boxProbExpect_flatLayered_bounded_pickup_of_flat_ends`,
  `boxProbExpect_flatLayered_bounded_pickup_two_exteriors`,
  `boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat`). THE PICKUP FOR TWO
  EXTERIORS ON ONE FLAT BOX: if, for both exterior potentials `B₀`, `B₁` and every value `y`
  of the innermost layer `N + 1` in its box, the flat density of the layers `0, …, N` given
  `y` is midpoint convex with the modulus `κ`, the layers have the cross constant `ℓ`, and
  `B₁ - B₀` is `lam`-Lipschitz on the box of the layer `0`, then for EVERY continuous inner
  potential `J` and every continuous `G` bounded by `BG` on the box of the layer `N + 1`, the
  two means of `G` differ by at most
  `2 BG (exp (2 chainSlopeConst κ ℓ lam N (sqrt (D (N + 1)) (b - a))) - 1)`.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every number
of layers and every sequence of dimensions; a layer is coupled to the next layer only; the
convexity is asked of the flat density of the layers `0, …, N` for each value of the layer
`N + 1`, with one modulus `κ > 0`, at the two exteriors; no convexity is asked of the inner
potential `J`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

namespace Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D

noncomputable section

/-! ## Section 0 (`FJC0`). Appended vectors in a box -/

/-- An appended vector is in the box when its two parts are. -/
theorem append_mem_box {m n : ℕ} {a b : ℝ} {y : Fin m → ℝ} {w : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc a b) (hw : ∀ j, w j ∈ Set.Icc a b) :
    ∀ i : Fin (m + n), Fin.append y w i ∈ Set.Icc a b := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact hy i
  | right j =>
    rw [Fin.append_right]
    exact hw j

/-- The midpoint of two appended vectors is the appended vector of the midpoints. -/
theorem append_midpoint {m n : ℕ} (y y' : Fin m → ℝ) (w w' : Fin n → ℝ) :
    (fun i : Fin (m + n) ↦ (Fin.append y w i + Fin.append y' w' i) / 2) =
      Fin.append (fun i ↦ (y i + y' i) / 2) (fun j ↦ (w j + w' j) / 2) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

/-- The squared distance of two appended vectors is the sum of the squared distances. -/
theorem sum_sq_append {m n : ℕ} (y y' : Fin m → ℝ) (w w' : Fin n → ℝ) :
    ∑ i : Fin (m + n), (Fin.append y w i - Fin.append y' w' i) ^ 2 =
      ∑ i : Fin m, (y i - y' i) ^ 2 + ∑ j : Fin n, (w j - w' j) ^ 2 := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-! ## Section 1 (`FJC1`). The joint convexity on the flat box -/

/-- A convex combination of two functions that are midpoint convex with the modulus `κ` is
    midpoint convex with the modulus `κ`. -/
theorem midConvexOn_convexCombo {D : ℕ} {a b κ s : ℝ} {W₀ W₁ : (Fin D → ℝ) → ℝ}
    (h₀ : MidConvexOn D a b W₀ κ) (h₁ : MidConvexOn D a b W₁ κ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : MidConvexOn D a b (fun z ↦ (1 - s) * W₀ z + s * W₁ z) κ := by
  intro x y hx hy
  have e₀ := mul_le_mul_of_nonneg_left (h₀ x y hx hy) (sub_nonneg.mpr hs1)
  have e₁ := mul_le_mul_of_nonneg_left (h₁ x y hx hy) hs0
  change (1 - s) * W₀ (fun i ↦ (x i + y i) / 2) + s * W₁ (fun i ↦ (x i + y i) / 2) ≤
    (((1 - s) * W₀ x + s * W₁ x) + ((1 - s) * W₀ y + s * W₁ y)) / 2 -
      (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2
  linarith

/-- The flat density of the layers `0, …, K` with the inner potential `C` on the layer `K` is
    midpoint convex with the modulus `κ` on the flat box. -/
def FlatChainConvex (D : ℕ → ℕ) (a b κ : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ) : Prop :=
  MidConvexOn (flatDim D K) a b
    (fun z ↦ C (flatHead D K z) + flatLayeredDensity D A B K t z) κ

/-- The inequality of `FlatChainConvex (K + 1)` at two appended points. -/
theorem flatChainConvex_succ_append {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {K : ℕ} {C : (Fin (D (K + 1)) → ℝ) → ℝ}
    (hF : FlatChainConvex D a b κ A B t (K + 1) C)
    {y y' : Fin (D (K + 1)) → ℝ} (hy : ∀ i, y i ∈ Set.Icc a b)
    (hy' : ∀ i, y' i ∈ Set.Icc a b)
    {w w' : Fin (flatDim D K) → ℝ} (hw : ∀ j, w j ∈ Set.Icc a b)
    (hw' : ∀ j, w' j ∈ Set.Icc a b) :
    C (fun i ↦ (y i + y' i) / 2) +
        (A K (fun i ↦ (y i + y' i) / 2) (flatHead D K (fun j ↦ (w j + w' j) / 2)) +
          flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2)) ≤
      ((C y + (A K y (flatHead D K w) + flatLayeredDensity D A B K t w)) +
        (C y' + (A K y' (flatHead D K w') + flatLayeredDensity D A B K t w'))) / 2 -
        (κ / 8) * (∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2 +
          ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2) := by
  have h : C (flatHead D (K + 1)
          (fun i : Fin (flatDim D (K + 1)) ↦ (Fin.append y w i + Fin.append y' w' i) / 2)) +
        flatLayeredDensity D A B (K + 1) t
          (fun i : Fin (flatDim D (K + 1)) ↦ (Fin.append y w i + Fin.append y' w' i) / 2) ≤
      ((C (flatHead D (K + 1) (Fin.append y w)) +
          flatLayeredDensity D A B (K + 1) t (Fin.append y w)) +
        (C (flatHead D (K + 1) (Fin.append y' w')) +
          flatLayeredDensity D A B (K + 1) t (Fin.append y' w'))) / 2 -
        (κ / 8) * ∑ i : Fin (flatDim D (K + 1)),
          (Fin.append y w i - Fin.append y' w' i) ^ 2 :=
    hF (Fin.append y w) (Fin.append y' w') (append_mem_box hy hw) (append_mem_box hy' hw')
  have em : (fun i : Fin (flatDim D (K + 1)) ↦
        (Fin.append y w i + Fin.append y' w' i) / 2) =
      Fin.append (fun i ↦ (y i + y' i) / 2) (fun j ↦ (w j + w' j) / 2) :=
    append_midpoint y y' w w'
  have es : ∑ i : Fin (flatDim D (K + 1)), (Fin.append y w i - Fin.append y' w' i) ^ 2 =
      ∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2 +
        ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2 :=
    sum_sq_append y y' w w'
  rw [em, es, flatHead_succ_append, flatHead_succ_append, flatHead_succ_append,
    flatLayeredDensity_succ_append, flatLayeredDensity_succ_append,
    flatLayeredDensity_succ_append] at h
  exact h

/-- **`FJC1` (`flatChainConvex_slice`).** The slice of the flat density at a value of the
    innermost layer. -/
theorem flatChainConvex_slice {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {K : ℕ} {C : (Fin (D (K + 1)) → ℝ) → ℝ}
    (hF : FlatChainConvex D a b κ A B t (K + 1) C)
    (y : Fin (D (K + 1)) → ℝ) (hy : ∀ j, y j ∈ Set.Icc a b) :
    FlatChainConvex D a b κ A B t K (fun x ↦ A K y x) := by
  intro w w' hw hw'
  have h := flatChainConvex_succ_append hF hy hy hw hw'
  have em : (fun i : Fin (D (K + 1)) ↦ (y i + y i) / 2) = y := by
    funext i
    ring
  have es : ∑ i : Fin (D (K + 1)), (y i - y i) ^ 2 = 0 := by
    simp
  rw [em, es, zero_add] at h
  change A K y (flatHead D K (fun j ↦ (w j + w' j) / 2)) +
      flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2) ≤
    ((A K y (flatHead D K w) + flatLayeredDensity D A B K t w) +
      (A K y (flatHead D K w') + flatLayeredDensity D A B K t w')) / 2 -
      (κ / 8) * ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2
  linarith

/-! ## Section 2 (`FJC2`). The chain from the flat box -/

/-- **`FJC2` (`midConvexOn_of_flatChainConvex`).** The outer layers integrated: the potential
    of the innermost layer is midpoint convex with the modulus `κ`. -/
theorem midConvexOn_of_flatChainConvex {D : ℕ → ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ),
      (∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      FlatChainConvex D a b κ A B t K C →
      MidConvexOn (D K) a b (fun x ↦ C x + layeredExteriorV D a b A B K t x) κ
  | 0, _, _, hF => hF
  | K + 1, C, hAc, hF => by
      have hAc' : ∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have hAK := hAc K (Nat.lt_succ_self K)
      have hfl : Continuous (flatLayeredDensity D A B K t) :=
        continuous_flatLayeredDensity hBc K hAc'
      have hΦc : ∀ v : Fin (D (K + 1)) → ℝ, Continuous fun w : Fin (flatDim D K) → ℝ ↦
          A K v (flatHead D K w) + flatLayeredDensity D A B K t w :=
        fun v ↦ (hAK.comp
          ((continuous_const (y := v)).prodMk (continuous_flatHead D K))).add hfl
      have hid : ∀ v : Fin (D (K + 1)) → ℝ,
          boxMarginalNegLog (flatDim D K) a b
              (fun (w : Fin (flatDim D K) → ℝ) (u : Fin (D (K + 1)) → ℝ) ↦
                A K u (flatHead D K w) + flatLayeredDensity D A B K t w) v =
            layeredExteriorV D a b A B (K + 1) t v := by
        intro v
        have hE : Continuous fun x : Fin (D K) → ℝ ↦ Real.exp (-A K v x) :=
          Real.continuous_exp.comp
            (hAK.comp ((continuous_const (y := v)).prodMk continuous_id)).neg
        have h1 := boxIterIntegral_flatLayered_eq hlt hBc K hAc'
          (fun x ↦ Real.exp (-A K v x)) hE
        have e1 : (fun w : Fin (flatDim D K) → ℝ ↦
              Real.exp (-(A K v (flatHead D K w) + flatLayeredDensity D A B K t w))) =
            fun w ↦ Real.exp (-A K v (flatHead D K w)) *
              Real.exp (-flatLayeredDensity D A B K t w) := by
          funext w
          rw [neg_add, Real.exp_add]
        have e2 : (fun x : Fin (D K) → ℝ ↦
              Real.exp (-(A K v x + layeredExteriorV D a b A B K t x))) =
            fun x ↦ Real.exp (-A K v x) *
              Real.exp (-layeredExteriorV D a b A B K t x) := by
          funext x
          rw [neg_add, Real.exp_add]
        change -Real.log (boxIterIntegral (flatDim D K) a b (fun w ↦
            Real.exp (-(A K v (flatHead D K w) + flatLayeredDensity D A B K t w)))) =
          -Real.log (boxIterIntegral (D K) a b (fun x ↦
            Real.exp (-(A K v x + layeredExteriorV D a b A B K t x))))
        rw [e1, e2]
        exact congrArg (fun r ↦ -Real.log r) h1
      intro y y' hy hy'
      have hjoint : ∀ w w' : Fin (flatDim D K) → ℝ, (∀ j, w j ∈ Set.Icc a b) →
          (∀ j, w' j ∈ Set.Icc a b) →
          (A K (fun i ↦ (y i + y' i) / 2) (flatHead D K (fun j ↦ (w j + w' j) / 2)) +
              flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2)) +
            ((κ / 8) * ∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2 +
              C (fun i ↦ (y i + y' i) / 2) - (C y + C y') / 2) ≤
          ((A K y (flatHead D K w) + flatLayeredDensity D A B K t w) +
            (A K y' (flatHead D K w') + flatLayeredDensity D A B K t w')) / 2 := by
        intro w w' hw hw'
        have h := flatChainConvex_succ_append hF hy hy' hw hw'
        have hs0 : 0 ≤ ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ κ / 8) hs0
        linarith
      have hmid := boxMarginalNegLog_midpoint_le hlt (flatDim D K)
        (Φ := fun (w : Fin (flatDim D K) → ℝ) (u : Fin (D (K + 1)) → ℝ) ↦
          A K u (flatHead D K w) + flatLayeredDensity D A B K t w)
        (y := y) (y' := y') (ym := fun i ↦ (y i + y' i) / 2)
        (hΦc y) (hΦc y') (hΦc (fun i ↦ (y i + y' i) / 2))
        ((κ / 8) * ∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2 +
          C (fun i ↦ (y i + y' i) / 2) - (C y + C y') / 2) hjoint
      rw [hid, hid, hid] at hmid
      change C (fun i ↦ (y i + y' i) / 2) +
          layeredExteriorV D a b A B (K + 1) t (fun i ↦ (y i + y' i) / 2) ≤
        ((C y + layeredExteriorV D a b A B (K + 1) t y) +
          (C y' + layeredExteriorV D a b A B (K + 1) t y')) / 2 -
          (κ / 8) * ∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2
      linarith

/-- **`FJC2` (`flatChainConvex_head_marginal`).** The innermost layer integrated. -/
theorem flatChainConvex_head_marginal {D : ℕ → ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {K : ℕ} {C : (Fin (D (K + 1)) → ℝ) → ℝ}
    (hAK : Continuous fun p : (Fin (D (K + 1)) → ℝ) × (Fin (D K) → ℝ) ↦ A K p.1 p.2)
    (hC : Continuous C) (hF : FlatChainConvex D a b κ A B t (K + 1) C) :
    FlatChainConvex D a b κ A B t K
      (fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)) := by
  intro w w' hw hw'
  have hΦc : ∀ u : Fin (flatDim D K) → ℝ, Continuous fun y : Fin (D (K + 1)) → ℝ ↦
      C y + A K y (flatHead D K u) :=
    fun u ↦ hC.add (hAK.comp
      (continuous_id.prodMk (continuous_const (y := flatHead D K u))))
  have hjoint : ∀ y y' : Fin (D (K + 1)) → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      (∀ i, y' i ∈ Set.Icc a b) →
      (C (fun i ↦ (y i + y' i) / 2) +
          A K (fun i ↦ (y i + y' i) / 2) (flatHead D K (fun j ↦ (w j + w' j) / 2))) +
        ((κ / 8) * ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2 +
          flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2) -
          (flatLayeredDensity D A B K t w + flatLayeredDensity D A B K t w') / 2) ≤
      ((C y + A K y (flatHead D K w)) + (C y' + A K y' (flatHead D K w'))) / 2 := by
    intro y y' hy hy'
    have h := flatChainConvex_succ_append hF hy hy' hw hw'
    have hs0 : 0 ≤ ∑ i : Fin (D (K + 1)), (y i - y' i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ κ / 8) hs0
    linarith
  have hmid := boxMarginalNegLog_midpoint_le hlt (D (K + 1))
    (Φ := fun (y : Fin (D (K + 1)) → ℝ) (u : Fin (flatDim D K) → ℝ) ↦
      C y + A K y (flatHead D K u))
    (y := w) (y' := w') (ym := fun j ↦ (w j + w' j) / 2)
    (hΦc w) (hΦc w') (hΦc (fun j ↦ (w j + w' j) / 2))
    ((κ / 8) * ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2 +
      flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2) -
      (flatLayeredDensity D A B K t w + flatLayeredDensity D A B K t w') / 2) hjoint
  have hmid' : boxFreeEnergy (D (K + 1)) a b
        (fun y ↦ C y + A K y (flatHead D K (fun j ↦ (w j + w' j) / 2))) +
      ((κ / 8) * ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2 +
        flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2) -
        (flatLayeredDensity D A B K t w + flatLayeredDensity D A B K t w') / 2) ≤
      (boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y (flatHead D K w)) +
        boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y (flatHead D K w'))) / 2 := hmid
  change boxFreeEnergy (D (K + 1)) a b
        (fun y ↦ C y + A K y (flatHead D K (fun j ↦ (w j + w' j) / 2))) +
      flatLayeredDensity D A B K t (fun j ↦ (w j + w' j) / 2) ≤
    ((boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y (flatHead D K w)) +
        flatLayeredDensity D A B K t w) +
      (boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y (flatHead D K w')) +
        flatLayeredDensity D A B K t w')) / 2 -
      (κ / 8) * ∑ j : Fin (flatDim D K), (w j - w' j) ^ 2
  linarith

/-- **`FJC2` (`chainConvex_of_flatChainConvex`).** THE NESTED HYPOTHESIS OF THE CHAIN FROM THE
    JOINT CONVEXITY ON ONE FLAT BOX. -/
theorem chainConvex_of_flatChainConvex {D : ℕ → ℕ} {a b κ : ℝ} (hlt : a < b) (hκ : 0 ≤ κ)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ),
      (∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      Continuous C → FlatChainConvex D a b κ A B t K C → ChainConvex D a b κ A B t K C
  | 0, _, _, hC, hF => ⟨hC, hF⟩
  | K + 1, C, hAc, hC, hF => by
      have hAc' : ∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have hAK := hAc K (Nat.lt_succ_self K)
      refine ⟨hC, midConvexOn_of_flatChainConvex hlt hκ hBc (K + 1) C hAc hF, ?_, ?_⟩
      · intro y hy
        exact midConvexOn_of_flatChainConvex hlt hκ hBc K (fun x ↦ A K y x) hAc'
          (flatChainConvex_slice hF y hy)
      · have hswap : Continuous fun p : (Fin (D K) → ℝ) × (Fin (D (K + 1)) → ℝ) ↦
            A K p.2 p.1 := hAK.comp (continuous_snd.prodMk continuous_fst)
        have h1 : Continuous fun x : Fin (D K) → ℝ ↦
            boxFreeEnergy (D (K + 1)) a b (fun y ↦ A K y x + C y) :=
          continuous_fibreFreeEnergy hlt
            (A := fun (x : Fin (D K) → ℝ) (y : Fin (D (K + 1)) → ℝ) ↦ A K y x)
            (E₀ := C) hswap hC
        have e : (fun x : Fin (D K) → ℝ ↦
              boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)) =
            fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ A K y x + C y) := by
          funext x
          exact congrArg (boxFreeEnergy (D (K + 1)) a b)
            (funext fun y ↦ add_comm (C y) (A K y x))
        have hC' : Continuous fun x : Fin (D K) → ℝ ↦
            boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x) := by
          rw [e]
          exact h1
        exact chainConvex_of_flatChainConvex hlt hκ hBc K
          (fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)) hAc' hC'
          (flatChainConvex_head_marginal hlt hκ hAK hC hF)

/-! ## Section 3 (`FJC3`). The straight path on the flat box -/

/-- Along the straight path the flat density is the convex combination of its two ends. -/
theorem flatLayeredDensity_linPath_eq {D : ℕ → ℕ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (s : ℝ) :
    ∀ (n : ℕ) (z : Fin (flatDim D n) → ℝ),
      flatLayeredDensity D A (linPath B₀ h) n s z =
        (1 - s) * flatLayeredDensity D A (linPath B₀ h) n 0 z +
          s * flatLayeredDensity D A (linPath B₀ h) n 1 z
  | 0, z => by
      change B₀ z + s * h z = (1 - s) * (B₀ z + 0 * h z) + s * (B₀ z + 1 * h z)
      ring
  | n + 1, z => by
      have ih := flatLayeredDensity_linPath_eq (A := A) (B₀ := B₀) (h := h) s n
        (flatTail D n z)
      change A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A (linPath B₀ h) n s (flatTail D n z) =
        (1 - s) * (A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
            flatLayeredDensity D A (linPath B₀ h) n 0 (flatTail D n z)) +
          s * (A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
            flatLayeredDensity D A (linPath B₀ h) n 1 (flatTail D n z))
      rw [ih]
      ring

/-- **`FJC3` (`flatChainConvex_linPath_of_ends`).** The joint convexity at the two ends of the
    straight path gives it at every point of the path. -/
theorem flatChainConvex_linPath_of_ends {D : ℕ → ℕ} {a b κ : ℝ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} {K : ℕ} {C : (Fin (D K) → ℝ) → ℝ}
    (h0 : FlatChainConvex D a b κ A (linPath B₀ h) 0 K C)
    (h1 : FlatChainConvex D a b κ A (linPath B₀ h) 1 K C)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    FlatChainConvex D a b κ A (linPath B₀ h) s K C := by
  have hcomb := midConvexOn_convexCombo h0 h1 hs.1 hs.2
  intro x y hx hy
  have hxy : (1 - s) * (C (flatHead D K (fun i ↦ (x i + y i) / 2)) +
          flatLayeredDensity D A (linPath B₀ h) K 0 (fun i ↦ (x i + y i) / 2)) +
        s * (C (flatHead D K (fun i ↦ (x i + y i) / 2)) +
          flatLayeredDensity D A (linPath B₀ h) K 1 (fun i ↦ (x i + y i) / 2)) ≤
      (((1 - s) * (C (flatHead D K x) + flatLayeredDensity D A (linPath B₀ h) K 0 x) +
          s * (C (flatHead D K x) + flatLayeredDensity D A (linPath B₀ h) K 1 x)) +
        ((1 - s) * (C (flatHead D K y) + flatLayeredDensity D A (linPath B₀ h) K 0 y) +
          s * (C (flatHead D K y) + flatLayeredDensity D A (linPath B₀ h) K 1 y))) / 2 -
        (κ / 8) * ∑ i : Fin (flatDim D K), (x i - y i) ^ 2 := hcomb x y hx hy
  change C (flatHead D K (fun i ↦ (x i + y i) / 2)) +
      flatLayeredDensity D A (linPath B₀ h) K s (fun i ↦ (x i + y i) / 2) ≤
    ((C (flatHead D K x) + flatLayeredDensity D A (linPath B₀ h) K s x) +
      (C (flatHead D K y) + flatLayeredDensity D A (linPath B₀ h) K s y)) / 2 -
      (κ / 8) * ∑ i : Fin (flatDim D K), (x i - y i) ^ 2
  rw [flatLayeredDensity_linPath_eq s K (fun i ↦ (x i + y i) / 2),
    flatLayeredDensity_linPath_eq s K x, flatLayeredDensity_linPath_eq s K y]
  linarith

/-! ## Section 4 (`FJC4`). The pickup for two exteriors on one flat box -/

/-- **`FJC4` (`boxProbExpect_flatLayered_bounded_pickup_of_flat_ends`).** THE BOUNDED PICKUP
    ALONG THE STRAIGHT PATH, WITH THE JOINT CONVEXITY ASKED AT THE TWO ENDS ONLY. -/
theorem boxProbExpect_flatLayered_bounded_pickup_of_flat_ends {D : ℕ → ℕ}
    {a b κ ℓ lam BG : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B₀ h : (Fin (D 0) → ℝ) → ℝ} (hB₀ : Continuous B₀) (hh : Continuous h)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 1 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 1 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (linPath B₀ h) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a)))) - 1) := by
  -- a bound of `h` on its box (the box is compact)
  obtain ⟨Bh, hBh⟩ := (isCompact_univ_pi fun _ : Fin (D 0) ↦
    (isCompact_Icc : IsCompact (Set.Icc a b))).exists_bound_of_continuousOn hh.continuousOn
  have hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh := by
    intro x hx
    have h1 := hBh x (Set.mem_univ_pi.mpr hx)
    rwa [Real.norm_eq_abs] at h1
  have hCC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (N + 1)) → ℝ,
      (∀ j, y j ∈ Set.Icc a b) →
      ChainConvex D a b κ A (linPath B₀ h) s N (fun x ↦ A N y x) := by
    intro s hs y hy
    have hAy : Continuous fun x : Fin (D N) → ℝ ↦ A N y x :=
      (hAc N (Nat.lt_succ_self N)).comp ((continuous_const (y := y)).prodMk continuous_id)
    exact chainConvex_of_flatChainConvex (B := linPath B₀ h) (t := s) hlt hκ.le
      (continuous_linPath hB₀ hh s) N (fun x ↦ A N y x)
      (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)) hAy
      (flatChainConvex_linPath_of_ends (hflat0 y hy) (hflat1 y hy) hs)
  exact boxProbExpect_flatLayered_bounded_pickup hlt hκ hℓ hlam hB₀ hh hhb hh_lip N hAc hX
    hCC hJ hG hGb

/-- **`FJC4` (`boxProbExpect_flatLayered_bounded_pickup_two_exteriors`).** THE PICKUP FOR TWO
    EXTERIOR POTENTIALS ON ONE FLAT BOX, FROM THE JOINT MODULUS AND THE CROSS CONSTANT. -/
theorem boxProbExpect_flatLayered_bounded_pickup_two_exteriors {D : ℕ → ℕ}
    {a b κ ℓ lam BG : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hflat0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 N (fun x ↦ A N y x))
    (hflat1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 N (fun x ↦ A N y x))
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a)))) - 1) := by
  obtain ⟨h, hhdef⟩ : ∃ h : (Fin (D 0) → ℝ) → ℝ, h = fun x ↦ B₁ x - B₀ x := ⟨_, rfl⟩
  have hh : Continuous h := by
    rw [hhdef]
    exact hB₁c.sub hB₀c
  have hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by
    intro x y hx hy
    rw [hhdef]
    exact hdiff x y hx hy
  have hB1 : linPath B₀ h 1 = (fun _ : ℝ ↦ B₁) 0 := by
    funext x
    rw [hhdef]
    change B₀ x + 1 * (B₁ x - B₀ x) = B₁ x
    ring
  have hB0 : linPath B₀ h 0 = (fun _ : ℝ ↦ B₀) 0 := by
    funext x
    change B₀ x + 0 * h x = B₀ x
    ring
  have e1 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 1 =
      flatLayeredDensity D A (fun _ ↦ B₁) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₁) (t := 1) (t' := 0)
      hB1
  have e0 : ∀ n : ℕ, flatLayeredDensity D A (linPath B₀ h) n 0 =
      flatLayeredDensity D A (fun _ ↦ B₀) n 0 :=
    flatLayeredDensity_congr D A (B := linPath B₀ h) (B' := fun _ ↦ B₀) (t := 0) (t' := 0)
      hB0
  have hf0 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 0 N (fun x ↦ A N y x) := by
    intro y hy
    have h1 := hflat0 y hy
    unfold FlatChainConvex at h1 ⊢
    rw [e0 N]
    exact h1
  have hf1 : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      FlatChainConvex D a b κ A (linPath B₀ h) 1 N (fun x ↦ A N y x) := by
    intro y hy
    have h1 := hflat1 y hy
    unfold FlatChainConvex at h1 ⊢
    rw [e1 N]
    exact h1
  have hres := boxProbExpect_flatLayered_bounded_pickup_of_flat_ends hlt hκ hℓ hlam hB₀c hh
    hh_lip N hAc hX hf0 hf1 hJ hG hGb
  rw [e1 (N + 1), e0 (N + 1)] at hres
  exact hres

/-- **`FJC4` (`boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat`).** The
    same, with the joint convexity asked of the flat density of ALL the layers with one inner
    potential `J₀` (its slices are the hypothesis of the theorem before). -/
theorem boxProbExpect_flatLayered_bounded_pickup_two_exteriors_of_full_flat {D : ℕ → ℕ}
    {a b κ ℓ lam BG : ℝ} (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ} (N : ℕ)
    (hAc : ∀ k < N + 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hX : ∀ k < N + 1, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    {J₀ : (Fin (D (N + 1)) → ℝ) → ℝ}
    (hfull0 : FlatChainConvex D a b κ A (fun _ ↦ B₀) 0 (N + 1) J₀)
    (hfull1 : FlatChainConvex D a b κ A (fun _ ↦ B₁) 0 (N + 1) J₀)
    {J G : (Fin (D (N + 1)) → ℝ) → ℝ} (hJ : Continuous J) (hG : Continuous G)
    (hGb : ∀ y : Fin (D (N + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |G y| ≤ BG) :
    |boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₁) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z)) -
        boxProbExpect (flatDim D (N + 1)) a b
          (fun z ↦ J (flatHead D (N + 1) z) +
            flatLayeredDensity D A (fun _ ↦ B₀) (N + 1) 0 z)
          (fun z ↦ G (flatHead D (N + 1) z))| ≤
      2 * BG * (Real.exp (2 * (chainSlopeConst κ ℓ lam N *
        (Real.sqrt (D (N + 1)) * (b - a)))) - 1) :=
  boxProbExpect_flatLayered_bounded_pickup_two_exteriors hlt hκ hℓ hlam N hAc hX hB₀c hB₁c
    hdiff (fun y hy ↦ flatChainConvex_slice hfull0 y hy)
    (fun y hy ↦ flatChainConvex_slice hfull1 y hy) hJ hG hGb

end

end Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
