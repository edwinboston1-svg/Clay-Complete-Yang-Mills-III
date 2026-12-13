/-
  Aperanton.LayerChainConditionalMeanVarianceDecay4D
  Along a chain of layers that are convex jointly, the variance of the conditional mean of a
  function of the outermost layer decays by the factor `ℓ^2 / (ℓ^2 + κ^2)` per layer.
-/
import Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
import Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D

/-!
# The decay of the variance of a conditional mean along a chain of layers

Layers `0, 1, 2, …` of dimensions `D 0, D 1, …`, the layer `0` outermost; `A k y x` couples the
layer `k + 1` (coordinates `y`) to the layer `k` (coordinates `x`); `B t` is the potential of
the exterior on the layer `0`. `layeredExteriorV` is the exterior potential seen through the
integrated layers.

WHAT THE MODULE PROVES.

* `LCV0` (`condMeanV`, `continuous_condMeanV`, `abs_condMeanV_le`). The conditional mean of a
  function `h` of the layer `0`, given the layer `n`: `condMeanV 0 = h` and
  `condMeanV (n + 1) y` is the mean of `condMeanV n` under the fibre
  `x ↦ A n y x + layeredExteriorV n x`. It is continuous and bounded by a bound of `|h|`.
* `LCV1` (`ChainConvex`). The hypothesis of the chain, for an inner potential `C` on the layer
  `K`: `C` is continuous; the potential `C + layeredExteriorV K` of the layer `K` is midpoint
  convex with the modulus `κ`; the fibres of the layer `K - 1` are; and the same holds one layer
  out for the inner potential `x ↦ F_y[C + A (K - 1) · x]`.
* `LCV2` (`condMeanV_variance_decay`). THE DECAY. Under `ChainConvex K C`, with the cross
  constant `ℓ` of the layers and a `lam`-Lipschitz bounded `h`: the variance of `condMeanV K`
  under the density `C + layeredExteriorV K` is at most
  `(ℓ^2 / (ℓ^2 + κ^2))^K * (lam^2 / κ)`.

THE DOMAIN OF THE THEOREMS. Continuous densities on boxes `[a, b]^D` with `a < b`; every number
of layers and every sequence of dimensions; a layer is coupled to the next layer only; the
inner potential `C` is any potential for which the chain is convex with the modulus `κ > 0`.
-/

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D

namespace Aperanton.LayerChainConditionalMeanVarianceDecay4D

noncomputable section

/-! ## Section 0 (`LCV0`). The conditional mean of a function of the outermost layer -/

/-- The conditional mean, given the layer `n`, of a function `h` of the layer `0`. -/
def condMeanV (D : ℕ → ℕ) (a b : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) (h : (Fin (D 0) → ℝ) → ℝ) :
    (n : ℕ) → (Fin (D n) → ℝ) → ℝ
  | 0 => h
  | n + 1 => fun y ↦
      boxProbExpect (D n) a b (fun x ↦ A n y x + layeredExteriorV D a b A B n t x)
        (condMeanV D a b A B t h n)

/-- The conditional mean is continuous. -/
theorem continuous_condMeanV {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      Continuous (condMeanV D a b A B t h n)
  | 0, _ => hh
  | n + 1, hAc => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have ih : Continuous (condMeanV D a b A B t h n) :=
        continuous_condMeanV hlt hBc hh n hAc'
      have hLE : Continuous (layeredExteriorV D a b A B n t) :=
        continuous_layeredExteriorV hlt hBc n hAc'
      exact continuous_condMean hlt (hAc n (Nat.lt_succ_self n)) hLE ih

/-- The conditional mean is bounded by a bound of the function. -/
theorem abs_condMeanV_le {D : ℕ → ℕ} {a b Bh : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      ∀ y : Fin (D n) → ℝ, (∀ j, y j ∈ Set.Icc a b) → |condMeanV D a b A B t h n y| ≤ Bh
  | 0, _, y, hy => hhb y hy
  | n + 1, hAc, y, _ => by
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have ih := abs_condMeanV_le hlt hBc hh hhb n hAc'
      have hcu : Continuous (condMeanV D a b A B t h n) :=
        continuous_condMeanV hlt hBc hh n hAc'
      have hW : Continuous fun x : Fin (D n) → ℝ ↦
          A n y x + layeredExteriorV D a b A B n t x :=
        ((hAc n (Nat.lt_succ_self n)).comp
          ((continuous_const (y := y)).prodMk continuous_id)).add
          (continuous_layeredExteriorV hlt hBc n hAc')
      have h1 := boxProbExpect_mono hlt hW (φ := fun _ ↦ -Bh)
        (ψ := condMeanV D a b A B t h n) continuous_const hcu
        (fun x hx ↦ (abs_le.mp (ih x hx)).1)
      rw [boxProbExpect_const hlt hW] at h1
      have h2 := boxProbExpect_mono hlt hW (φ := condMeanV D a b A B t h n)
        (ψ := fun _ ↦ Bh) hcu continuous_const (fun x hx ↦ (abs_le.mp (ih x hx)).2)
      rw [boxProbExpect_const hlt hW] at h2
      exact abs_le.mpr ⟨h1, h2⟩

/-! ## Section 1 (`LCV1`). The hypothesis of the chain -/

/-- The chain of the layers `K, …, 0` with the inner potential `C` on the layer `K` is convex
    with the modulus `κ`: at every layer, the potential of the layer and the fibres of the next
    layer outward. -/
def ChainConvex (D : ℕ → ℕ) (a b κ : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    (K : ℕ) → ((Fin (D K) → ℝ) → ℝ) → Prop
  | 0, C => Continuous C ∧ MidConvexOn (D 0) a b (fun x ↦ C x + B t x) κ
  | K + 1, C => Continuous C ∧
      MidConvexOn (D (K + 1)) a b
        (fun y ↦ C y + layeredExteriorV D a b A B (K + 1) t y) κ ∧
      (∀ y : Fin (D (K + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
        MidConvexOn (D K) a b (fun x ↦ A K y x + layeredExteriorV D a b A B K t x) κ) ∧
      ChainConvex D a b κ A B t K
        (fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x))

/-! ## Section 2 (`LCV2`). The decay -/

/-- **`LCV2` (`condMeanV_variance_decay`).** THE VARIANCE OF THE CONDITIONAL MEAN DECAYS BY THE
    FACTOR `ℓ^2 / (ℓ^2 + κ^2)` PER LAYER. -/
theorem condMeanV_variance_decay {D : ℕ → ℕ} {a b κ ℓ lam Bh : ℝ} (hlt : a < b)
    (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hlam : 0 ≤ lam)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} {h : (Fin (D 0) → ℝ) → ℝ}
    (hBc : Continuous (B t)) (hh : Continuous h)
    (hhb : ∀ x : Fin (D 0) → ℝ, (∀ i, x i ∈ Set.Icc a b) → |h x| ≤ Bh)
    (hh_lip : ∀ x y : Fin (D 0) → ℝ,
      (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      |h x - h y| ≤ lam * Real.sqrt (∑ i : Fin (D 0), (x i - y i) ^ 2)) :
    ∀ (K : ℕ) (C : (Fin (D K) → ℝ) → ℝ),
      (∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      (∀ k < K, ∀ y y' : Fin (D (k + 1)) → ℝ, (∀ j, y j ∈ Set.Icc a b) →
        (∀ j, y' j ∈ Set.Icc a b) →
        ∀ x x' : Fin (D k) → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, x' i ∈ Set.Icc a b) →
        |(A k y' x - A k y x) - (A k y' x' - A k y x')| ≤
          ℓ * Real.sqrt (∑ j : Fin (D (k + 1)), (y' j - y j) ^ 2) *
            Real.sqrt (∑ i : Fin (D k), (x i - x' i) ^ 2)) →
      ChainConvex D a b κ A B t K C →
      boxProbExpect (D K) a b (fun y ↦ C y + layeredExteriorV D a b A B K t y)
            (fun y ↦ (condMeanV D a b A B t h K y) ^ 2) -
          (boxProbExpect (D K) a b (fun y ↦ C y + layeredExteriorV D a b A B K t y)
            (condMeanV D a b A B t h K)) ^ 2 ≤
        (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ K * (lam ^ 2 / κ)
  | 0, C, _, _, hCC => by
      obtain ⟨hC, hconv⟩ := hCC
      rw [pow_zero, one_mul]
      exact boxProbExpect_variance_le_of_midpoint_convex hlt hκ hlam (hC.add hBc) hh hconv
        hh_lip
  | K + 1, C, hAc, hX, hCC => by
      obtain ⟨hC, hν, hfib, hrest⟩ := hCC
      have hAc' : ∀ k < K, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have hLE : Continuous (layeredExteriorV D a b A B K t) :=
        continuous_layeredExteriorV hlt hBc K hAc'
      have hU : Continuous (condMeanV D a b A B t h K) :=
        continuous_condMeanV hlt hBc hh K hAc'
      have hUb := abs_condMeanV_le hlt hBc hh hhb K hAc'
      have hstep := condMean_variance_contraction (Bu := Bh) hlt hκ hℓ
        (hAc K (Nat.lt_succ_self K)) hC hLE hU hν hfib (hX K (Nat.lt_succ_self K)) hUb
      have ih := condMeanV_variance_decay hlt hκ hℓ hlam hBc hh hhb hh_lip K
        (fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)) hAc'
        (fun k hk ↦ hX k (Nat.lt_succ_of_lt hk)) hrest
      have ecomm : (fun x : Fin (D K) → ℝ ↦ layeredExteriorV D a b A B K t x +
            boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x)) =
          fun x ↦ boxFreeEnergy (D (K + 1)) a b (fun y ↦ C y + A K y x) +
            layeredExteriorV D a b A B K t x := by
        funext x
        ring
      rw [ecomm] at hstep
      have hq0 : 0 ≤ ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) := div_nonneg (sq_nonneg ℓ) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left ih hq0
      have e : ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) * ((ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ K * (lam ^ 2 / κ)) =
          (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ (K + 1) * (lam ^ 2 / κ) := by
        rw [pow_succ]
        ring
      rw [e] at h2
      exact hstep.trans h2

end

end Aperanton.LayerChainConditionalMeanVarianceDecay4D
