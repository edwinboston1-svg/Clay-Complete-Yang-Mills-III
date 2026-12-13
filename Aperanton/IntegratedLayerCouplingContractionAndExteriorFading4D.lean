/-
  Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
  One integrated layer multiplies the coupling of the exterior to the next coordinates by
  `ℓ / κ`; through `n` layers the mean of a Lipschitz function of the innermost coordinates
  moves by at most `L_g * λ * (ℓ / κ)^n / κ₀` along a path of exteriors.
-/
import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/-!
# The contraction of the coupling by an integrated layer, and the fading of the exterior

WHY. The shell statement of the far geometry is about the mean of the cell field at the origin
given the field outside a ball. Between the origin and the outside of the ball lie layers of
coordinates that are integrated. Root 866 bounds the coupling that ONE integrated layer leaves
between the two sides of it by the product `ℓ₁ ℓ₂ / κ`. This module puts that bound in a form
that repeats: the exterior is a path `t ↦ H t` of potentials of the outermost coordinates still
present, and its coupling to those coordinates is one constant.

WHAT THE MODULE PROVES.

* `ILC0` (`PathCrossLipOn`, `sqrt_sum_sq_smul`). `PathCrossLipOn D a b H λ`: for `t, t'` in
  `[0, 1]` the function `H t' - H t` is `λ |t' - t|`-Lipschitz on the box `[a, b]^D`.
* `ILC1` (`pathCrossLipOn_boxFreeEnergy_of_layer`). ONE LAYER. Let `A y x` couple the
  coordinates `y` of a box `[a', b']^D'` to the coordinates `x` of the box `[a, b]^D` with the
  cross constant `ℓ` (its mixed differences are at most `ℓ |y' - y| |x - x'|`), let the fibres
  `x ↦ A y x + H t x` be midpoint strongly convex with the modulus `κ`, and let the path `H`
  have the coupling `λ`. Then the path of free energies
  `G t y = boxFreeEnergy D a b (fun x ↦ A y x + H t x)` has the coupling `ℓ * λ / κ` to the
  coordinates `y`.
* `ILC2` (`boxProbExpect_response_of_pathCrossLipOn`). The innermost coordinates: if the fibres
  `x ↦ A₀ x + H t x` have the modulus `κ` and `H` has the coupling `λ`, the mean of an
  `L_g`-Lipschitz function moves by at most `L_g * λ / κ` between the two ends of the path.
* `ILC3` (`layeredExterior`, `pathCrossLipOn_layeredExterior`,
  `boxProbExpect_response_behind_layers`). `n` LAYERS of one dimension. The exterior potential
  seen through `n` integrated layers has the coupling `λ * (ℓ / κ)^n`, and the mean of an
  `L_g`-Lipschitz function of the coordinates behind them moves by at most
  `L_g * (λ * (ℓ / κ)^n) / κ₀` between the two ends of the path of exteriors.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes of `ℝ^D` in which consecutive layers
are coupled and no layer is coupled directly to a layer beyond the next one; the modulus `κ` of
each layer's fibre is a hypothesis (it is the layer's own stiffness plus the convexity of what
has been integrated behind it). When `ℓ < κ` the factor `(ℓ / κ)^n` decreases geometrically in
the number of layers.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

namespace Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

noncomputable section

/-! ## Section 0 (`ILC0`). The coupling of a path of potentials to a box -/

/-- The coupling of a path `t ↦ H t` of potentials to the coordinates of the box `[a, b]^D`:
    for `t, t'` in `[0, 1]`, the difference `H t' - H t` is `lam * |t' - t|`-Lipschitz. -/
def PathCrossLipOn (D : ℕ) (a b : ℝ) (H : ℝ → (Fin D → ℝ) → ℝ) (lam : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
    (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    |(H t' x - H t x) - (H t' y - H t y)| ≤
      lam * |t' - t| * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)

/-- The Euclidean norm of a multiple. -/
theorem sqrt_sum_sq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    Real.sqrt (∑ j : Fin n, (c * v j) ^ 2) = |c| * Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
  have h : ∑ j : Fin n, (c * v j) ^ 2 = c ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ## Section 1 (`ILC1`). One layer -/

/-- **`ILC1` (`pathCrossLipOn_boxFreeEnergy_of_layer`).** ONE INTEGRATED LAYER MULTIPLIES THE
    COUPLING BY `ℓ / κ`. -/
theorem pathCrossLipOn_boxFreeEnergy_of_layer {D D' : ℕ} {a b a' b' κ ℓ lam : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H : ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A y x + H t x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A y (fun i ↦ (x i + x' i) / 2) + H t (fun i ↦ (x i + x' i) / 2) ≤
        ((A y x + H t x) + (A y x' + H t x')) / 2 - (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hH : PathCrossLipOn D a b H lam) :
    PathCrossLipOn D' a' b' (fun t y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H t x))
      (ℓ * lam / κ) := by
  unfold PathCrossLipOn
  intro t ht t' ht' p q hp hq
  have hys : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, q j + s * (p j - q j) ∈ Set.Icc a' b' :=
    fun s hs j ↦ by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hq j).1),
          mul_nonneg hs.1 (sub_nonneg.mpr (hp j).1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (hq j).2),
          mul_nonneg hs.1 (sub_nonneg.mpr (hp j).2)]
  have hts : ∀ τ ∈ Set.Icc (0 : ℝ) 1, t + τ * (t' - t) ∈ Set.Icc (0 : ℝ) 1 := fun τ hτ ↦ by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) ht.1, mul_nonneg hτ.1 ht'.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr ht.2),
        mul_nonneg hτ.1 (sub_nonneg.mpr ht'.2)]
  have hY0 : 0 ≤ Real.sqrt (∑ j : Fin D', (p j - q j) ^ 2) := Real.sqrt_nonneg _
  have key := boxFreeEnergy_abs_mixed_difference_le (m := 0)
    (ℓ₁ := ℓ * Real.sqrt (∑ j : Fin D', (p j - q j) ^ 2)) (ℓ₂ := lam * |t' - t|) hlt hκ
    (mul_nonneg hℓ hY0) (mul_nonneg hlam (abs_nonneg _))
    (Φ := fun s τ x ↦ A (fun j ↦ q j + s * (p j - q j)) x + H (t + τ * (t' - t)) x)
    (fun s hs τ hτ ↦ hc _ (hys s hs) _ (hts τ hτ))
    (fun s hs τ hτ ↦ hsc _ (hys s hs) _ (hts τ hτ))
    (fun s hs s' hs' τ _ x x' hx hx' ↦ by
      have h := hA _ _ (hys s hs) (hys s' hs') x x' hx hx'
      have e : ∑ j : Fin D', ((q j + s' * (p j - q j)) - (q j + s * (p j - q j))) ^ 2 =
          ∑ j : Fin D', ((s' - s) * (p j - q j)) ^ 2 :=
        Finset.sum_congr rfl (fun j _ ↦ by ring)
      rw [e, sqrt_sum_sq_smul] at h
      have e3 : ℓ * (|s' - s| * Real.sqrt (∑ j : Fin D', (p j - q j) ^ 2)) =
          ℓ * Real.sqrt (∑ j : Fin D', (p j - q j) ^ 2) * |s' - s| := by ring
      rw [e3] at h
      exact (le_of_eq (by congr 1; ring)).trans h)
    (fun s _ τ hτ τ' hτ' x x' hx hx' ↦ by
      have h := hH _ (hts τ hτ) _ (hts τ' hτ') x x' hx hx'
      have e : t + τ' * (t' - t) - (t + τ * (t' - t)) = (τ' - τ) * (t' - t) := by ring
      rw [e, abs_mul] at h
      have e3 : lam * (|τ' - τ| * |t' - t|) = lam * |t' - t| * |τ' - τ| := by ring
      rw [e3] at h
      exact (le_of_eq (by congr 1; ring)).trans h)
    (fun s _ s' _ x _ ↦ by
      rw [zero_mul (|s' - s|)]
      exact le_of_eq (by rw [abs_eq_zero]; ring))
  have hp1 : (fun j ↦ q j + 1 * (p j - q j)) = p := by
    funext j
    ring
  have hq0 : (fun j ↦ q j + 0 * (p j - q j)) = q := by
    funext j
    ring
  have ht1 : t + 1 * (t' - t) = t' := by ring
  have ht0 : t + 0 * (t' - t) = t := by ring
  rw [hp1, hq0, ht1, ht0] at key
  exact (le_of_eq (by congr 1; ring)).trans (key.trans (le_of_eq (by ring)))

/-! ## Section 2 (`ILC2`). The innermost coordinates -/

/-- **`ILC2` (`boxProbExpect_response_of_pathCrossLipOn`).** The mean of an `L_g`-Lipschitz
    function under the fibres `x ↦ A₀ x + H t x` (modulus `κ`) moves by at most
    `L_g * lam / κ` between the two ends of a path of coupling `lam`. -/
theorem boxProbExpect_response_of_pathCrossLipOn {D : ℕ} {a b κ L_g lam : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hLg : 0 ≤ L_g) (hlam : 0 ≤ lam) {A₀ g : (Fin D → ℝ) → ℝ}
    {H : ℝ → (Fin D → ℝ) → ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous fun x ↦ A₀ x + H t x) (hg : Continuous g)
    (hsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      A₀ (fun i ↦ (x i + y i) / 2) + H t (fun i ↦ (x i + y i) / 2) ≤
        ((A₀ x + H t x) + (A₀ y + H t y)) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (hH : PathCrossLipOn D a b H lam) :
    |boxProbExpect D a b (fun x ↦ A₀ x + H 1 x) g -
        boxProbExpect D a b (fun x ↦ A₀ x + H 0 x) g| ≤ L_g * lam / κ :=
  boxProbExpect_mean_response_le_of_family hlt hκ hLg hlam (W := fun t x ↦ A₀ x + H t x) hc hg
    hsc hg_lip (fun t ht t' ht' x y hx hy ↦ by
      have h := hH t ht t' ht' x y hx hy
      exact (le_of_eq (by congr 1; ring)).trans h)

/-! ## Section 3 (`ILC3`). `n` layers -/

/-- The exterior potential seen through `n` integrated layers of the box `[a, b]^D`: `A k`
    couples the coordinates behind the layer `k` to the coordinates of the layer `k`, and `B`
    is the path of exterior potentials of the outermost layer. -/
def layeredExterior (D : ℕ) (a b : ℝ) (A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (B : ℝ → (Fin D → ℝ) → ℝ) : ℕ → ℝ → (Fin D → ℝ) → ℝ
  | 0 => B
  | n + 1 => fun t y ↦
      boxFreeEnergy D a b (fun x ↦ A n y x + layeredExterior D a b A B n t x)

/-- **`ILC3` (`pathCrossLipOn_layeredExterior`).** THROUGH `n` LAYERS THE COUPLING IS
    `lam * (ℓ / κ)^n`. -/
theorem pathCrossLipOn_layeredExterior {D : ℕ} {a b κ ℓ lam : ℝ} (hlt : a < b) (hκ : 0 < κ)
    (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    {B : ℝ → (Fin D → ℝ) → ℝ} (n : ℕ)
    (hc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A k y x + layeredExterior D a b A B k t x)
    (hsc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A k y (fun i ↦ (x i + x' i) / 2) +
          layeredExterior D a b A B k t (fun i ↦ (x i + x' i) / 2) ≤
        ((A k y x + layeredExterior D a b A B k t x) +
            (A k y x' + layeredExterior D a b A B k t x')) / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hB : PathCrossLipOn D a b B lam) :
    PathCrossLipOn D a b (layeredExterior D a b A B n) (lam * (ℓ / κ) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact hB
  | succ n ih =>
    have ih' := ih (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hsc k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hA k (Nat.lt_succ_of_lt hk))
    have hpos : 0 ≤ lam * (ℓ / κ) ^ n :=
      mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n)
    have h := pathCrossLipOn_boxFreeEnergy_of_layer (a' := a) (b' := b) hlt hκ hℓ hpos
      (A := A n) (H := layeredExterior D a b A B n) (hc n (Nat.lt_succ_self n))
      (hsc n (Nat.lt_succ_self n)) (hA n (Nat.lt_succ_self n)) ih'
    have e : ℓ * (lam * (ℓ / κ) ^ n) / κ = lam * (ℓ / κ) ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [e] at h
    exact h

/-- **`ILC3`, the mean (`boxProbExpect_response_behind_layers`).** THE FADING OF THE EXTERIOR.
    Behind `n` integrated layers, the mean of an `L_g`-Lipschitz function moves by at most
    `L_g * (lam * (ℓ / κ)^n) / κ₀` between the two ends of a path of exteriors of coupling
    `lam`. -/
theorem boxProbExpect_response_behind_layers {D : ℕ} {a b κ κ₀ ℓ lam L_g : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hLg : 0 ≤ L_g)
    {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ} {B : ℝ → (Fin D → ℝ) → ℝ}
    {A₀ g : (Fin D → ℝ) → ℝ} (n : ℕ)
    (hc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A k y x + layeredExterior D a b A B k t x)
    (hsc : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      A k y (fun i ↦ (x i + x' i) / 2) +
          layeredExterior D a b A B k t (fun i ↦ (x i + x' i) / 2) ≤
        ((A k y x + layeredExterior D a b A B k t x) +
            (A k y x' + layeredExterior D a b A B k t x')) / 2 -
          (κ / 8) * ∑ i : Fin D, (x i - x' i) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hB : PathCrossLipOn D a b B lam)
    (hc₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x ↦ A₀ x + layeredExterior D a b A B n t x) (hg : Continuous g)
    (hsc₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      A₀ (fun i ↦ (x i + y i) / 2) +
          layeredExterior D a b A B n t (fun i ↦ (x i + y i) / 2) ≤
        ((A₀ x + layeredExterior D a b A B n t x) +
            (A₀ y + layeredExterior D a b A B n t y)) / 2 -
          (κ₀ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b (fun x ↦ A₀ x + layeredExterior D a b A B n 1 x) g -
        boxProbExpect D a b (fun x ↦ A₀ x + layeredExterior D a b A B n 0 x) g| ≤
      L_g * (lam * (ℓ / κ) ^ n) / κ₀ :=
  boxProbExpect_response_of_pathCrossLipOn hlt hκ₀ hLg
    (mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n)) hc₀ hg hsc₀ hg_lip
    (pathCrossLipOn_layeredExterior hlt hκ hℓ hlam n hc hsc hA hB)

end

end Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
