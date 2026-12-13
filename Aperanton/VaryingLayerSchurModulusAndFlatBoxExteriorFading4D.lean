/-
  Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
  The fading of the exterior through layers of varying dimensions, on one flat box.
-/
import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D

/-!
# The fading of the exterior through layers of varying dimensions, on one flat box

WHY. The shells of blocks around the origin of a region have different numbers of coordinates.
The theorems on the fading of the exterior through integrated layers (the Schur modulus of a
layer and the rate `ℓ / (m_x + μ)` per layer) are here for a sequence of dimensions
`D 0, D 1, …`, and they are stated on the one flat box that holds all the layers, in the
form in which the region form of a block step is given.

WHAT THE MODULE PROVES.

* `VLS1` (`layeredExteriorV_midConvexOn_and_coupling`). Layers `0, …, n - 1` of dimensions
  `D 0, …, D (n - 1)`: if every `A k` is jointly continuous, has the modulus `m_x` in the
  coordinates `x` of the layer `k`, the modulus `m_y` in the coordinates `y` of the layer
  `k + 1` and the cross constant `ℓ`; the path `B` of exterior potentials is continuous with
  the modulus `μ` and the coupling `lam`; and `μ ≤ m_y - ℓ^2 / (m_x + μ)`: then for every `t`
  the exterior potential seen through the `n` layers is continuous and midpoint convex with
  the modulus `μ`, and the path has the coupling `lam * (ℓ / (m_x + μ))^n`.
* `VLS2` (`boxProbExpect_response_behind_layersV`). Behind those `n` layers, under an
  innermost density of modulus `m₀`, the mean of an `L_g`-Lipschitz function of the innermost
  layer moves by at most `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)` between the two ends of
  the path.
* `VLS3` (`boxProbExpect_flatLayered_response`). THE SAME BOUND ON THE FLAT BOX: for the
  density `A₀ (head) + flatLayeredDensity` on the box of dimension `flatDim D n` and a
  function `g` of the innermost layer.
* `VLS4` (`flatLayeredDensity_congr`, `boxProbExpect_flatLayered_response_two_exteriors`).
  TWO EXTERIORS, NO PATH: for two continuous potentials `B₀, B₁` of the outermost layer, both
  of modulus `μ`, whose difference is `lam`-Lipschitz on the box, the mean on the flat box of
  an `L_g`-Lipschitz function of the innermost layer differs by at most
  `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)` between the two exteriors.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every
number of layers and every sequence of dimensions; a layer is coupled to the next layer only;
the constants `m_x`, `m_y`, `ℓ` are the same for all layers (a lower bound of the moduli and an
upper bound of the cross constants of the layers). The moduli are multiples of the Euclidean
norm.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

namespace Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

noncomputable section

/-! ## Section 1 (`VLS1`, `VLS2`). `n` layers of varying dimensions -/

/-- **`VLS1` (`layeredExteriorV_midConvexOn_and_coupling`).** THROUGH `n` LAYERS OF VARYING
    DIMENSIONS THE EXTERIOR POTENTIAL KEEPS THE MODULUS `μ` AND HAS THE COUPLING
    `lam * (ℓ / (m_x + μ))^n`. -/
theorem layeredExteriorV_midConvexOn_and_coupling {D : ℕ → ℕ} {a b m_x m_y ℓ μ lam : ℝ}
    (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hκ : 0 < m_x + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (n : ℕ)
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (D k) a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin (D (k + 1)), (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D 0) a b (B t) μ)
    (hB : PathCrossLipOn (D 0) a b B lam) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (layeredExteriorV D a b A B n t) ∧
        MidConvexOn (D n) a b (layeredExteriorV D a b A B n t) μ) ∧
      PathCrossLipOn (D n) a b (layeredExteriorV D a b A B n)
        (lam * (ℓ / (m_x + μ)) ^ n) := by
  have hC : ∀ k, k ≤ n →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (layeredExteriorV D a b A B k t) ∧
        MidConvexOn (D k) a b (layeredExteriorV D a b A B k t) μ) ∧
      PathCrossLipOn (D k) a b (layeredExteriorV D a b A B k)
        (lam * (ℓ / (m_x + μ)) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun t ht ↦ ⟨hBc t ht, hBx t ht⟩, ?_⟩
      rw [pow_zero, mul_one]
      exact hB
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      obtain ⟨hck, hpk⟩ := ih hkn.le
      have hcy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (D (k + 1)) → ℝ,
          Continuous fun x : Fin (D k) → ℝ ↦ A k y x + layeredExteriorV D a b A B k t x :=
        fun t ht y ↦
          ((hAc k hkn).comp ((continuous_const (y := y)).prodMk continuous_id)).add
            (hck t ht).1
      have hpos : 0 ≤ lam * (ℓ / (m_x + μ)) ^ k :=
        mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) k)
      refine ⟨fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
      · exact continuous_layeredExteriorV hlt (hBc t ht) (k + 1)
          (fun j hj ↦ hAc j (lt_of_lt_of_le hj hk))
      · have hlay := midConvexOn_boxFreeEnergy_of_layer (a' := a) (b' := b) hlt hκ hℓ
          (A := A k) (H₀ := layeredExteriorV D a b A B k t) (fun y _ ↦ hcy t ht y)
          (fun y hy ↦ (hAx k hkn y hy).add (hck t ht).2) (hAy k hkn) (hA k hkn)
        exact hlay.mono hfix
      · have h := pathCrossLipOn_boxFreeEnergy_of_layer (a' := a) (b' := b) hlt hκ hℓ hpos
          (A := A k) (H := layeredExteriorV D a b A B k)
          (fun y _ t ht ↦ hcy t ht y)
          (fun y hy t ht x x' hx hx' ↦
            ((hAx k hkn y hy).add (hck t ht).2) x x' hx hx')
          (hA k hkn) hpk
        have e : ℓ * (lam * (ℓ / (m_x + μ)) ^ k) / (m_x + μ) =
            lam * (ℓ / (m_x + μ)) ^ (k + 1) := by
          rw [pow_succ]
          ring
        rw [e] at h
        exact h
  exact hC n le_rfl

/-- **`VLS2` (`boxProbExpect_response_behind_layersV`).** THE FADING OF THE EXTERIOR THROUGH
    LAYERS OF VARYING DIMENSIONS, WITH ITS RATE. -/
theorem boxProbExpect_response_behind_layersV {D : ℕ → ℕ}
    {a b m_x m_y m₀ ℓ μ lam L_g : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLg : 0 ≤ L_g) (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (n : ℕ) {A₀ g : (Fin (D n) → ℝ) → ℝ}
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (D k) a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin (D (k + 1)), (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D 0) a b (B t) μ)
    (hB : PathCrossLipOn (D 0) a b B lam) (hA₀c : Continuous A₀)
    (hA₀x : MidConvexOn (D n) a b A₀ m₀) (hg : Continuous g)
    (hg_lip : ∀ x y : Fin (D n) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin (D n), (x i - y i) ^ 2)) :
    |boxProbExpect (D n) a b (fun x ↦ A₀ x + layeredExteriorV D a b A B n 1 x) g -
        boxProbExpect (D n) a b (fun x ↦ A₀ x + layeredExteriorV D a b A B n 0 x) g| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ n) / (m₀ + μ) := by
  obtain ⟨hC, hP⟩ := layeredExteriorV_midConvexOn_and_coupling hlt hℓ hlam hκ hfix n hAc hAx
    hAy hA hBc hBx hB
  exact boxProbExpect_response_of_pathCrossLipOn hlt hκ₀ hLg
    (mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n))
    (fun t ht ↦ hA₀c.add (hC t ht).1) hg
    (fun t ht x y hx hy ↦ (hA₀x.add (hC t ht).2) x y hx hy) hg_lip hP

/-! ## Section 2 (`VLS3`, `VLS4`). The flat box -/

/-- **`VLS3` (`boxProbExpect_flatLayered_response`).** THE FADING OF THE EXTERIOR ON ONE FLAT
    BOX: the mean, under `A₀ (head) + flatLayeredDensity`, of an `L_g`-Lipschitz function of
    the innermost layer moves by at most `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)` between
    the two ends of a path of exteriors. -/
theorem boxProbExpect_flatLayered_response {D : ℕ → ℕ}
    {a b m_x m_y m₀ ℓ μ lam L_g : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLg : 0 ≤ L_g) (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} (n : ℕ) {A₀ g : (Fin (D n) → ℝ) → ℝ}
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (D k) a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin (D (k + 1)), (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D 0) a b (B t) μ)
    (hB : PathCrossLipOn (D 0) a b B lam) (hA₀c : Continuous A₀)
    (hA₀x : MidConvexOn (D n) a b A₀ m₀) (hg : Continuous g)
    (hg_lip : ∀ x y : Fin (D n) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin (D n), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D n) a b
          (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A B n 1 z)
          (fun z ↦ g (flatHead D n z)) -
        boxProbExpect (flatDim D n) a b
          (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A B n 0 z)
          (fun z ↦ g (flatHead D n z))| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ n) / (m₀ + μ) := by
  have h1 := boxProbExpect_flatLayered_head_eq hlt (hBc 1 ⟨zero_le_one, le_rfl⟩) n hAc
    hA₀c hg
  have h0 := boxProbExpect_flatLayered_head_eq hlt (hBc 0 ⟨le_rfl, zero_le_one⟩) n hAc
    hA₀c hg
  rw [h1, h0]
  exact boxProbExpect_response_behind_layersV hlt hℓ hlam hLg hκ hκ₀ hfix n hAc hAx hAy hA
    hBc hBx hB hA₀c hA₀x hg hg_lip

/-- The flat density at a parameter depends only on the exterior potential at that
    parameter. -/
theorem flatLayeredDensity_congr (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    {B B' : ℝ → (Fin (D 0) → ℝ) → ℝ} {t t' : ℝ} (h : B t = B' t') :
    ∀ n : ℕ, flatLayeredDensity D A B n t = flatLayeredDensity D A B' n t'
  | 0 => h
  | n + 1 => by
      have ih := flatLayeredDensity_congr D A h n
      funext z
      change A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A B n t (flatTail D n z) =
        A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A B' n t' (flatTail D n z)
      rw [ih]

/-- **`VLS4` (`boxProbExpect_flatLayered_response_two_exteriors`).** TWO EXTERIORS, NO PATH:
    for two potentials `B₀, B₁` of the outermost layer, both of modulus `μ`, whose difference
    is `lam`-Lipschitz on the box, the mean on the flat box of an `L_g`-Lipschitz function of
    the innermost layer differs by at most `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)`. -/
theorem boxProbExpect_flatLayered_response_two_exteriors {D : ℕ → ℕ}
    {a b m_x m_y m₀ ℓ μ lam L_g : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLg : 0 ≤ L_g) (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ))
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    (n : ℕ) {A₀ g : (Fin (D n) → ℝ) → ℝ}
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      MidConvexOn (D k) a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin (D (k + 1)), (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2))
    {B₀ B₁ : (Fin (D 0) → ℝ) → ℝ} (hB₀c : Continuous B₀) (hB₁c : Continuous B₁)
    (hB₀x : MidConvexOn (D 0) a b B₀ μ) (hB₁x : MidConvexOn (D 0) a b B₁ μ)
    (hdiff : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |(B₁ x - B₀ x) - (B₁ y - B₀ y)| ≤
        lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2))
    (hA₀c : Continuous A₀) (hA₀x : MidConvexOn (D n) a b A₀ m₀) (hg : Continuous g)
    (hg_lip : ∀ x y : Fin (D n) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin (D n), (x i - y i) ^ 2)) :
    |boxProbExpect (flatDim D n) a b
          (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A (fun _ ↦ B₁) n 0 z)
          (fun z ↦ g (flatHead D n z)) -
        boxProbExpect (flatDim D n) a b
          (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A (fun _ ↦ B₀) n 0 z)
          (fun z ↦ g (flatHead D n z))| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ n) / (m₀ + μ) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ → (Fin (D 0) → ℝ) → ℝ,
      B = fun t x ↦ (1 - t) * B₀ x + t * B₁ x := ⟨_, rfl⟩
  have hB1 : B 1 = (fun _ : ℝ ↦ B₁) 0 := by
    rw [hBdef]
    funext x
    ring
  have hB0 : B 0 = (fun _ : ℝ ↦ B₀) 0 := by
    rw [hBdef]
    funext x
    ring
  have hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t) := fun t _ ↦ by
    have h0c : Continuous fun x : Fin (D 0) → ℝ ↦ (1 - t) * B₀ x := continuous_const.mul hB₀c
    have h1c : Continuous fun x : Fin (D 0) → ℝ ↦ t * B₁ x := continuous_const.mul hB₁c
    rw [hBdef]
    exact h0c.add h1c
  have hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (D 0) a b (B t) μ := by
    intro t ht x y hx hy
    have h0 := mul_le_mul_of_nonneg_left (hB₀x x y hx hy) (sub_nonneg.mpr ht.2)
    have h1 := mul_le_mul_of_nonneg_left (hB₁x x y hx hy) ht.1
    simp only [hBdef]
    linarith
  have hB : PathCrossLipOn (D 0) a b B lam := by
    intro t _ t' _ x y hx hy
    have hd := mul_le_mul_of_nonneg_left (hdiff x y hx hy) (abs_nonneg (t' - t))
    have hfin : |(t' - t) * ((B₁ x - B₀ x) - (B₁ y - B₀ y))| ≤
        lam * |t' - t| * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2) := by
      rw [abs_mul]
      exact hd.trans (le_of_eq (by ring))
    simp only [hBdef]
    exact (le_of_eq (by congr 1; ring)).trans hfin
  have key := boxProbExpect_flatLayered_response hlt hℓ hlam hLg hκ hκ₀ hfix n hAc hAx hAy
    hA hBc hBx hB hA₀c hA₀x hg hg_lip
  rw [flatLayeredDensity_congr D A (B := B) (B' := fun _ ↦ B₁) (t := 1) (t' := 0) hB1 n,
    flatLayeredDensity_congr D A (B := B) (B' := fun _ ↦ B₀) (t := 0) (t' := 0) hB0 n] at key
  exact key

end

end Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
