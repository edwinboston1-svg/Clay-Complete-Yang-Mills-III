/-
  Aperanton.LayerSchurModulusAndExteriorFadingRate4D
  The convexity modulus of the free energy of an integrated layer, `m_y - ℓ^2 / κ`; with a
  number `μ ≤ m_y - ℓ^2 / (m_x + μ)` every integrated layer keeps the modulus `μ`, and the
  exterior fades at the rate `ℓ / (m_x + μ)` per layer.
-/
import Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
import Aperanton.MidpointBrascampLiebMarginalDefect4D

/-!
# The Schur modulus of an integrated layer and the rate of the fading

WHY. Root 867 proves that the exterior fades by the factor `ℓ / κ` per integrated layer, `κ`
being the modulus of the layer's fibre; that modulus was a hypothesis on a function defined by
iterated integrals. This module derives it from the data of the layers: the fibre's modulus is
the layer's own modulus `m_x` plus the modulus of what has been integrated behind it, and root
853 gives the modulus of an integrated layer as the Schur complement `m_y - ℓ^2 / κ`. A number
`μ` with `μ ≤ m_y - ℓ^2 / (m_x + μ)` is kept by every layer.

WHAT THE MODULE PROVES.

* `LSM0` (`MidConvexOn`, `MidConvexOn.add`, `MidConvexOn.mono`). Midpoint convexity on a box
  with a modulus; the moduli of a sum add; a smaller modulus holds.
* `LSM1` (`midConvexOn_boxFreeEnergy_of_layer`). ONE LAYER. If `A y x` has the modulus `m_y` in
  `y` at every `x`, the cross constant `ℓ`, and the fibres `x ↦ A y x + H₀ x` have the modulus
  `κ`, then `y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x)` is midpoint convex with the
  modulus `m_y - ℓ^2 / κ`.
* `LSM2` (`layeredExterior_midConvexOn_and_coupling`). `n` LAYERS. If every `A k` is jointly
  continuous, has the modulus `m_x` in `x`, the modulus `m_y` in `y` and the cross constant
  `ℓ`, the path `B` is continuous with the modulus `μ` and the coupling `lam`, and
  `0 ≤ μ ≤ m_y - ℓ^2 / (m_x + μ)`, then for every `t` the exterior potential seen through `n`
  layers is continuous and midpoint convex with the modulus `μ`, and the path has the coupling
  `lam * (ℓ / (m_x + μ))^n`.
* `LSM3` (`boxProbExpect_response_behind_layers_with_rate`). Behind those `n` layers, under an
  innermost density `A₀` of modulus `m₀`, the mean of an `L_g`-Lipschitz function moves by at
  most `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)` between the two ends of the path.

THE DOMAIN OF THE THEOREMS. Layers of one dimension on one box, consecutive layers coupled.
For the chain `(m²/2)|x|² + (J/2)|y - x|²` the data are `m_x = J + m²`, `m_y = J`, `ℓ = J`, the
equation `μ = J - J² / (J + m² + μ)` has a positive root `μ`, and the rate is `J / (J + m² + μ)`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointBrascampLiebMarginalDefect4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D

namespace Aperanton.LayerSchurModulusAndExteriorFadingRate4D

noncomputable section

/-! ## Section 0 (`LSM0`). Midpoint convexity on a box with a modulus -/

/-- `W` is midpoint convex on the box `[a, b]^D` with the modulus `κ`. -/
def MidConvexOn (D : ℕ) (a b : ℝ) (W : (Fin D → ℝ) → ℝ) (κ : ℝ) : Prop :=
  ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
    W (fun i ↦ (x i + y i) / 2) ≤ (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2

/-- The moduli of a sum add. -/
theorem MidConvexOn.add {D : ℕ} {a b κ₁ κ₂ : ℝ} {W₁ W₂ : (Fin D → ℝ) → ℝ}
    (h₁ : MidConvexOn D a b W₁ κ₁) (h₂ : MidConvexOn D a b W₂ κ₂) :
    MidConvexOn D a b (fun x ↦ W₁ x + W₂ x) (κ₁ + κ₂) := by
  intro x y hx hy
  have e₁ := h₁ x y hx hy
  have e₂ := h₂ x y hx hy
  have e : (κ₁ + κ₂) / 8 * ∑ i : Fin D, (x i - y i) ^ 2 =
      κ₁ / 8 * ∑ i : Fin D, (x i - y i) ^ 2 + κ₂ / 8 * ∑ i : Fin D, (x i - y i) ^ 2 := by ring
  rw [e]
  linarith

/-- A smaller modulus holds. -/
theorem MidConvexOn.mono {D : ℕ} {a b κ κ' : ℝ} {W : (Fin D → ℝ) → ℝ}
    (h : MidConvexOn D a b W κ) (hκ : κ' ≤ κ) : MidConvexOn D a b W κ' := by
  intro x y hx hy
  have e := h x y hx hy
  have hS : 0 ≤ ∑ i : Fin D, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h2 : κ' / 8 * ∑ i : Fin D, (x i - y i) ^ 2 ≤ κ / 8 * ∑ i : Fin D, (x i - y i) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

/-! ## Section 1 (`LSM1`). One layer -/

/-- **`LSM1` (`midConvexOn_boxFreeEnergy_of_layer`).** THE SCHUR MODULUS OF AN INTEGRATED LAYER:
    `m_y - ℓ^2 / κ`. -/
theorem midConvexOn_boxFreeEnergy_of_layer {D D' : ℕ} {a b a' b' κ ℓ m_y : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) {A : (Fin D' → ℝ) → (Fin D → ℝ) → ℝ} {H₀ : (Fin D → ℝ) → ℝ}
    (hc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → Continuous fun x ↦ A y x + H₀ x)
    (hsc : ∀ y : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') →
      MidConvexOn D a b (fun x ↦ A y x + H₀ x) κ)
    (hmy : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A (fun j ↦ (y j + y' j) / 2) x ≤
        (A y x + A y' x) / 2 - (m_y / 8) * ∑ j : Fin D', (y j - y' j) ^ 2)
    (hA : ∀ y y' : Fin D' → ℝ, (∀ j, y j ∈ Set.Icc a' b') → (∀ j, y' j ∈ Set.Icc a' b') →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A y' x - A y x) - (A y' x' - A y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D', (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2)) :
    MidConvexOn D' a' b' (fun y ↦ boxFreeEnergy D a b (fun x ↦ A y x + H₀ x))
      (m_y - ℓ ^ 2 / κ) := by
  intro y y' hy hy'
  have hym : ∀ j, (y j + y' j) / 2 ∈ Set.Icc a' b' := fun j ↦
    ⟨by linarith [(hy j).1, (hy' j).1], by linarith [(hy j).2, (hy' j).2]⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j : Fin D', (y j - y' j) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h := boxMarginalNegLog_midpoint_defect_ge hlt D (Y := Fin D' → ℝ)
    (Φ := fun x y ↦ A y x + H₀ x) (y := y) (y' := y') (ym := fun j ↦ (y j + y' j) / 2)
    (hc y hy) (hc y' hy') (hc _ hym) hκ (L := ℓ / 2 * Real.sqrt S) (d₀ := m_y / 8 * S)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hsc _ hym)
    (fun x x' hx hx' ↦ by
      have h1 := hA y' y hy' hy x x' hx hx'
      rw [← hS] at h1
      have h1' : |((A y x - A y' x) - (A y x' - A y' x')) / 2| ≤
          ℓ / 2 * Real.sqrt S * Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2) := by
        rw [abs_div, abs_two]
        linarith
      exact (le_of_eq (by congr 1; ring)).trans h1')
    (fun x hx ↦ by
      have h2 := hmy y y' hy hy' x hx
      rw [← hS] at h2
      linarith)
  have h' : boxFreeEnergy D a b (fun x ↦ A (fun j ↦ (y j + y' j) / 2) x + H₀ x) +
      (m_y / 8 * S - (ℓ / 2 * Real.sqrt S) ^ 2 / (2 * κ)) ≤
      (boxFreeEnergy D a b (fun x ↦ A y x + H₀ x) +
        boxFreeEnergy D a b (fun x ↦ A y' x + H₀ x)) / 2 := h
  have e4 : (ℓ / 2 * Real.sqrt S) ^ 2 / (2 * κ) = ℓ ^ 2 / κ / 8 * S := by
    rw [mul_pow, Real.sq_sqrt hS0]
    ring
  rw [e4] at h'
  rw [← hS]
  have e5 : (m_y - ℓ ^ 2 / κ) / 8 * S = m_y / 8 * S - ℓ ^ 2 / κ / 8 * S := by ring
  rw [e5]
  linarith

/-! ## Section 2 (`LSM2`, `LSM3`). `n` layers, with the rate -/

/-- **`LSM2` (`layeredExterior_midConvexOn_and_coupling`).** THROUGH `n` LAYERS THE EXTERIOR
    POTENTIAL KEEPS THE MODULUS `μ` AND HAS THE COUPLING `lam * (ℓ / (m_x + μ))^n`. -/
theorem layeredExterior_midConvexOn_and_coupling {D : ℕ} {a b m_x m_y ℓ μ lam : ℝ}
    (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam) (hκ : 0 < m_x + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ)) {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    {B : ℝ → (Fin D → ℝ) → ℝ} (n : ℕ)
    (hAc : ∀ k < n, Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → MidConvexOn D a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin D, (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn D a b (B t) μ)
    (hB : PathCrossLipOn D a b B lam) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (layeredExterior D a b A B n t) ∧
        MidConvexOn D a b (layeredExterior D a b A B n t) μ) ∧
      PathCrossLipOn D a b (layeredExterior D a b A B n) (lam * (ℓ / (m_x + μ)) ^ n) := by
  -- continuity and the modulus at every level up to `n`
  have hC : ∀ k, k ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (layeredExterior D a b A B k t) ∧
        MidConvexOn D a b (layeredExterior D a b A B k t) μ := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      exact ⟨hBc t ht, hBx t ht⟩
    | succ k ih =>
      intro hk t ht
      have hkn : k < n := hk
      obtain ⟨hcont, hconv⟩ := ih hkn.le t ht
      have hcy : ∀ y : Fin D → ℝ,
          Continuous fun x ↦ A k y x + layeredExterior D a b A B k t x := fun y ↦
        ((hAc k hkn).comp (continuous_const.prodMk continuous_id)).add hcont
      have hjoint : Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦
          Real.exp (-(A k p.1 p.2 + layeredExterior D a b A B k t p.2)) :=
        Real.continuous_exp.comp (((hAc k hkn).add (hcont.comp continuous_snd)).neg)
      have hI : Continuous fun y : Fin D → ℝ ↦ boxIterIntegral D a b
          (fun x ↦ Real.exp (-(A k y x + layeredExterior D a b A B k t x))) :=
        continuous_boxIterIntegral_parameter D a b hjoint
      have hpos : ∀ y : Fin D → ℝ, boxIterIntegral D a b
          (fun x ↦ Real.exp (-(A k y x + layeredExterior D a b A B k t x))) ≠ 0 := fun y ↦
        (boxPartition_pos hlt (hcy y)).ne'
      refine ⟨(hI.log hpos).neg, ?_⟩
      have hlay := midConvexOn_boxFreeEnergy_of_layer (a' := a) (b' := b) hlt hκ hℓ
        (A := A k) (H₀ := layeredExterior D a b A B k t) (fun y _ ↦ hcy y)
        (fun y hy ↦ (hAx k hkn y hy).add hconv) (hAy k hkn) (hA k hkn)
      exact hlay.mono hfix
  refine ⟨hC n le_rfl, ?_⟩
  exact pathCrossLipOn_layeredExterior hlt hκ hℓ hlam n
    (fun k hk y _ t ht ↦ ((hAc k hk).comp (continuous_const.prodMk continuous_id)).add
      (hC k hk.le t ht).1)
    (fun k hk y hy t ht x x' hx hx' ↦
      ((hAx k hk y hy).add (hC k hk.le t ht).2) x x' hx hx')
    hA hB

/-- **`LSM3` (`boxProbExpect_response_behind_layers_with_rate`).** THE FADING OF THE EXTERIOR,
    WITH ITS RATE. Behind `n` layers with the data `(m_x, m_y, ℓ)` and a number
    `μ ≤ m_y - ℓ^2 / (m_x + μ)`, under an innermost density of modulus `m₀`, the mean of an
    `L_g`-Lipschitz function moves by at most `L_g * (lam * (ℓ / (m_x + μ))^n) / (m₀ + μ)`. -/
theorem boxProbExpect_response_behind_layers_with_rate {D : ℕ}
    {a b m_x m_y m₀ ℓ μ lam L_g : ℝ} (hlt : a < b) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    (hLg : 0 ≤ L_g) (hκ : 0 < m_x + μ) (hκ₀ : 0 < m₀ + μ)
    (hfix : μ ≤ m_y - ℓ ^ 2 / (m_x + μ)) {A : ℕ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ}
    {B : ℝ → (Fin D → ℝ) → ℝ} {A₀ g : (Fin D → ℝ) → ℝ} (n : ℕ)
    (hAc : ∀ k < n, Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦ A k p.1 p.2)
    (hAx : ∀ k < n, ∀ y : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → MidConvexOn D a b (A k y) m_x)
    (hAy : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) →
      (∀ j, y' j ∈ Set.Icc a b) → ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      A k (fun j ↦ (y j + y' j) / 2) x ≤
        (A k y x + A k y' x) / 2 - (m_y / 8) * ∑ j : Fin D, (y j - y' j) ^ 2)
    (hA : ∀ k < n, ∀ y y' : Fin D → ℝ, (∀ j, y j ∈ Set.Icc a b) → (∀ j, y' j ∈ Set.Icc a b) →
      ∀ x x' : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
      |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
        ℓ * Real.sqrt (∑ j : Fin D, (y' j - y j) ^ 2) *
          Real.sqrt (∑ i : Fin D, (x i - x' i) ^ 2))
    (hBc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (B t))
    (hBx : ∀ t ∈ Set.Icc (0 : ℝ) 1, MidConvexOn D a b (B t) μ)
    (hB : PathCrossLipOn D a b B lam) (hA₀c : Continuous A₀)
    (hA₀x : MidConvexOn D a b A₀ m₀) (hg : Continuous g)
    (hg_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |g x - g y| ≤ L_g * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)) :
    |boxProbExpect D a b (fun x ↦ A₀ x + layeredExterior D a b A B n 1 x) g -
        boxProbExpect D a b (fun x ↦ A₀ x + layeredExterior D a b A B n 0 x) g| ≤
      L_g * (lam * (ℓ / (m_x + μ)) ^ n) / (m₀ + μ) := by
  obtain ⟨hC, hP⟩ := layeredExterior_midConvexOn_and_coupling hlt hℓ hlam hκ hfix n hAc hAx
    hAy hA hBc hBx hB
  exact boxProbExpect_response_of_pathCrossLipOn hlt hκ₀ hLg
    (mul_nonneg hlam (pow_nonneg (div_nonneg hℓ hκ.le) n))
    (fun t ht ↦ hA₀c.add (hC t ht).1) hg
    (fun t ht x y hx hy ↦ (hA₀x.add (hC t ht).2) x y hx hy) hg_lip hP

end

end Aperanton.LayerSchurModulusAndExteriorFadingRate4D
