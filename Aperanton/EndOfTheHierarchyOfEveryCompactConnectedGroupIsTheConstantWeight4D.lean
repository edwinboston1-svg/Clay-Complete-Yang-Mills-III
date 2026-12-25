/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
import Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
import Aperanton.WilsonSeamAndBulkInvariance4D
import Aperanton.CompactSimpleGaugeData4D

/-!
# The end of the hierarchy of every compact connected group is the constant weight

Namespace `Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D`.

One zoom of the hierarchy with blocks of two in four dimensions takes the logarithm `V` of a
weight to `convLog V 4 0`: the fourth power of the weight, then the fourfold convolution (the
moved end of the move of root 1498). `zoomLog V n` is `V` after `n` zooms.

## The statements
* `secondDiff V h x = V (x h) + V (x h⁻¹) - 2 V x`; `integral_secondDiff`: its mean under the
  Haar measure is zero.
* `neg_le_secondDiff_log_hconv`: ONE CONVOLUTION. For a continuous class function `U` whose
  oscillation is at most `O` and whose second difference along `k` is at least `-a`, the
  logarithm of the convolution of `exp U` with itself has along `k²` a second difference of at
  least `-2 a (1 - exp (-2 O))`. The factor `1 - exp (-2 O)` is what a closed group adds to the
  flat space: the law of one factor has a density of at least `exp (-2 O)`, and the mean of the
  second difference is zero.
* `neg_le_secondDiff_convLog`: ONE ZOOM. `-a ≤ secondDiff V k` everywhere and oscillation at
  most `O` give `-16 a (1 - exp (-8 O)) ≤ secondDiff (convLog V 4 0) (k⁴)` everywhere.
* `zoomLog_bounds`: if every element of the group is a product of at most `m` elements with
  chains of fourth roots along which `V` bends down by at most `C / 16 ^ j`, then after `n`
  zooms the oscillation is at most `2 ^ m C ρ ^ n` with `ρ = 1 - exp (-8 · 2 ^ m C) < 1`.
* `abs_swapDefect4D_le_of_osc`: a weight whose logarithm has the oscillation `ε ≤ 1 / 3456`
  reads at most `1548288 ε` on the boxes of EVERY side.
* `exists_zoomLog_osc_le`: THE END OF THE HIERARCHY. For every compact connected group with an
  injective continuous unitary representation and every `β ≥ 0`, the logarithm of Wilson's
  weight after `n` zooms has an oscillation of at most `K ρ ^ n`, with one `K` and one `ρ < 1`
  for all the settings `0 ≤ b ≤ β`.
* `exists_forall_abs_swapDefect4D_zoomLog_le`: for every bar `δ > 0` there is one number of zooms
  from which on, for all the settings `0 ≤ b ≤ β`, the boxes of every side read at most `δ`;
  `exists_forall_zoomLog_cold` is the bar `1 / 80`; `faithful_exists_forall_zoomLog_cold` and
  `sun_exists_forall_zoomLog_cold` are the carriers of the end theorems and `SU(N)`, `N ≥ 2`.
* `eq_zoomLog_of_step`, `convLog_four_mul`: the same for a sequence `V (n + 1) = convLog (V n)
  4 0` and for the first zoom written with the setting, `convLog s (4 β) 0`.

## The constant at the values its hypotheses force
`K` and `ρ` of `exists_zoomLog_osc_le` are existential. In `zoomLog_bounds` they are
`2 ^ m C` and `1 - exp (-8 · 2 ^ m C)`: with `C` of the order of the setting `β` the rate `ρ` is
within `exp (-c β)` of one, so the number of zooms that this proof gives grows like an
exponential of the setting; the recursion itself takes about `8 β` zooms for `SU(2)`. The
statement is used for the existence of a cold level and for no count of zooms.

## The controls
The group is not asked to be simple or non-abelian: the circle is admitted, and its hierarchy
ends at the constant weight too, while its boxes on the lattice do not go cold at high
settings. So the end of the hierarchy alone says nothing on the lattice: the bridge from the one
to the other (`grid_from_hierarchy`, root 2364) keeps its own hypothesis. On the flat line the
second difference has no mean of zero and the Gaussian weights stand still under the zoom.

## The field it works towards
The last term `A n N` of `grid_from_hierarchy` (root 2364) and the end level of a cold chain
(`ColdChainAt`, root 2443): the reading of the box of the side `N` after `n` zooms. The root 2461
takes the end from a level whose square mean is at most `1 / 8`; here that some level is as close
to a constant as asked is proved from every setting. The limit itself is known for the recursion
of Migdal and Kadanoff (Ito 1985; Mueller and Schiemann 1985, 1988; section 9 of the paper); the
proof here is by second differences and holds on the boxes of the swap defect at every side at
once.

The module was entered before its probe and its forged claim were run; the list of the roots
entered in that way names it until both are run.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix
open scoped Pointwise

namespace Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D
open Aperanton.WilsonSeamAndBulkInvariance4D

noncomputable section

/-! ## Section 1. The second difference along a group element -/

section Algebra

variable {G : Type*} [Group G]

/-- The second difference of `V` at `x` along `h`: `V (x h) + V (x h⁻¹) - 2 V x`. -/
def secondDiff (V : G → ℝ) (h x : G) : ℝ :=
  V (x * h) + V (x * h⁻¹) - 2 * V x

/-- The second difference along `h⁻¹` is the one along `h`. -/
theorem secondDiff_inv (V : G → ℝ) (h x : G) :
    secondDiff V h⁻¹ x = secondDiff V h x := by
  unfold secondDiff
  rw [inv_inv]
  ring

/-- `h` has a chain of fourth roots along which `V` bends down by at most `C / 16 ^ j`: `κ 0` is
`h`, the fourth power of `κ (j + 1)` is `κ j`, and the second difference of `V` along `κ j` is
at least `-(C / 16 ^ j)` everywhere. -/
def HasRoots (V : G → ℝ) (C : ℝ) (h : G) : Prop :=
  ∃ κ : ℕ → G, κ 0 = h ∧ (∀ j, κ (j + 1) ^ 4 = κ j) ∧
    ∀ j x, -(C / 16 ^ j) ≤ secondDiff V (κ j) x

/-- The inverse of an element with such a chain has one. -/
theorem HasRoots.inv {V : G → ℝ} {C : ℝ} {h : G} (hh : HasRoots V C h) :
    HasRoots V C h⁻¹ := by
  obtain ⟨κ, h0, h4, hκ⟩ := hh
  refine ⟨fun j ↦ (κ j)⁻¹, ?_, fun j ↦ ?_, fun j x ↦ ?_⟩
  · change (κ 0)⁻¹ = h⁻¹
    rw [h0]
  · change (κ (j + 1))⁻¹ ^ 4 = (κ j)⁻¹
    rw [inv_pow, h4]
  · change -(C / 16 ^ j) ≤ secondDiff V (κ j)⁻¹ x
    rw [secondDiff_inv]
    exact hκ j x

/-- A chain of fourth roots for `β s` serves `b s` for every setting `0 ≤ b ≤ β`. -/
theorem HasRoots.of_setting_le {s : G → ℝ} {β b C : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β)
    (hC : 0 ≤ C) {h : G} (hh : HasRoots (fun u ↦ β * s u) C h) :
    HasRoots (fun u ↦ b * s u) C h := by
  obtain ⟨κ, h0, h4, hκ⟩ := hh
  refine ⟨κ, h0, h4, fun j x ↦ ?_⟩
  have h1 := hκ j x
  have e : ∀ a : ℝ, secondDiff (fun u ↦ a * s u) (κ j) x = a * secondDiff s (κ j) x := by
    intro a
    unfold secondDiff
    ring
  rw [e] at h1 ⊢
  have h2 : 0 ≤ C / 16 ^ j := by positivity
  rcases le_total 0 (secondDiff s (κ j) x) with h3 | h3
  · linarith [mul_nonneg hb h3]
  · linarith [mul_le_mul_of_nonpos_right hbβ h3]

/-- **The loss along a product.** If `V ≤ M` and the second difference of `V` along each member
of a list is at least `-A`, then `M - V` at `x` times the product of the list is at most
`2 ^ n (M - V x) + (2 ^ n - 1) A`, `n` the length of the list. -/
theorem sub_le_of_list {V : G → ℝ} {M A : ℝ} (hM : ∀ x, V x ≤ M) :
    ∀ l : List G, (∀ h ∈ l, ∀ x, -A ≤ secondDiff V h x) → ∀ x : G,
      M - V (x * l.prod) ≤ 2 ^ l.length * (M - V x) + (2 ^ l.length - 1) * A
  | [], _, x => by simp
  | h :: t, hl, x => by
      have ih := sub_le_of_list hM t (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) (x * h)
      have h1 := hl h (by simp) x
      unfold secondDiff at h1
      have h2 := hM (x * h⁻¹)
      have h3 : M - V (x * h) ≤ 2 * (M - V x) + A := by linarith
      have h4 : (0 : ℝ) ≤ 2 ^ t.length := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      have e : x * (h :: t).prod = x * h * t.prod := by
        rw [List.prod_cons, mul_assoc]
      rw [e, List.length_cons, pow_succ]
      nlinarith [ih, h5]

end Algebra

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The second difference of a continuous function is continuous. -/
theorem continuous_secondDiff {V : G → ℝ} (hV : Continuous V) (h : G) :
    Continuous (secondDiff V h) := by
  unfold secondDiff
  exact ((hV.comp (continuous_id.mul continuous_const)).add
    (hV.comp (continuous_id.mul continuous_const))).sub (continuous_const.mul hV)

/-- **The mean of the second difference is zero.** -/
theorem integral_secondDiff {V : G → ℝ} (hV : Continuous V) (h : G) :
    ∫ x, secondDiff V h x ∂(probHaar G) = 0 := by
  have i1 : Integrable (fun x ↦ V (x * h)) (probHaar G) :=
    continuous_integrable_probHaar (hV.comp (continuous_id.mul continuous_const))
  have i2 : Integrable (fun x ↦ V (x * h⁻¹)) (probHaar G) :=
    continuous_integrable_probHaar (hV.comp (continuous_id.mul continuous_const))
  have i3 : Integrable (fun x ↦ 2 * V x) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hV)
  have i12 : Integrable (fun x ↦ V (x * h) + V (x * h⁻¹)) (probHaar G) := i1.add i2
  have e1 : ∫ x, V (x * h) ∂(probHaar G) = ∫ x, V x ∂(probHaar G) :=
    integral_mul_right_eq_self (μ := probHaar G) V h
  have e2 : ∫ x, V (x * h⁻¹) ∂(probHaar G) = ∫ x, V x ∂(probHaar G) :=
    integral_mul_right_eq_self (μ := probHaar G) V h⁻¹
  unfold secondDiff
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, e1, e2]
  ring

/-- **The law of one factor sees the mean zero.** For a weight `w` with the total `F` that is at
least `q F` everywhere and a `D ≥ -a` of mean zero: `∫ w D ≥ -a (1 - q) F`. -/
theorem neg_mul_le_integral_weight_mul {w D : G → ℝ} (hw : Continuous w) (hD : Continuous D)
    {a q F : ℝ} (hDa : ∀ y, -a ≤ D y) (hD0 : ∫ y, D y ∂(probHaar G) = 0)
    (hF : ∫ y, w y ∂(probHaar G) = F) (hwq : ∀ y, q * F ≤ w y) :
    -(a * (1 - q)) * F ≤ ∫ y, w y * D y ∂(probHaar G) := by
  have i1 : Integrable (fun y ↦ w y * D y) (probHaar G) :=
    continuous_integrable_probHaar (hw.mul hD)
  have i2 : Integrable (fun y ↦ a * w y) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hw)
  have iD : Integrable (fun y ↦ D y) (probHaar G) := continuous_integrable_probHaar hD
  have ia : Integrable (fun _ : G ↦ a) (probHaar G) :=
    continuous_integrable_probHaar continuous_const
  have h1 : ∫ y, q * F * (D y + a) ∂(probHaar G) ≤
      ∫ y, (w y * D y + a * w y) ∂(probHaar G) := by
    refine integral_mono
      (continuous_integrable_probHaar (continuous_const.mul (hD.add continuous_const)))
      (continuous_integrable_probHaar ((hw.mul hD).add (continuous_const.mul hw)))
      fun y ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hwq y) (by linarith [hDa y] : (0 : ℝ) ≤ D y + a)
    calc q * F * (D y + a) ≤ w y * (D y + a) := h
      _ = w y * D y + a * w y := by ring
  have h2 : ∫ y, q * F * (D y + a) ∂(probHaar G) = q * F * a := by
    rw [integral_const_mul, integral_add iD ia, hD0]
    simp
  have h3 : ∫ y, (w y * D y + a * w y) ∂(probHaar G) =
      ∫ y, w y * D y ∂(probHaar G) + a * F := by
    rw [integral_add i1 i2, integral_const_mul, hF]
  rw [h2, h3] at h1
  linarith [h1]

/-- The integral of a combination of three continuous functions. -/
theorem integral_combination {f₀ f₁ f₂ : G → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (α₀ α₁ α₂ : ℝ) :
    ∫ y, (α₀ * f₀ y + α₁ * f₁ y + α₂ * f₂ y) ∂(probHaar G) =
      α₀ * ∫ y, f₀ y ∂(probHaar G) + α₁ * ∫ y, f₁ y ∂(probHaar G) +
        α₂ * ∫ y, f₂ y ∂(probHaar G) := by
  have i0 : Integrable (fun y ↦ α₀ * f₀ y) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul h₀)
  have i1 : Integrable (fun y ↦ α₁ * f₁ y) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul h₁)
  have i2 : Integrable (fun y ↦ α₂ * f₂ y) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul h₂)
  have i01 : Integrable (fun y ↦ α₀ * f₀ y + α₁ * f₁ y) (probHaar G) := i0.add i1
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul]

/-! ## Section 2. One convolution -/

/-- The convolution of `exp U` with itself, `U` a class function, with the variable on the left:
`∫ exp (U (y⁻¹ z) + U y) dy`. -/
theorem hconv_exp_eq {U : G → ℝ} (hUc : ∀ g u : G, U (g * u * g⁻¹) = U u) (z : G) :
    hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) z =
      ∫ y, Real.exp (U (y⁻¹ * z) + U y) ∂(probHaar G) := by
  unfold hconv
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have e : U (z * y⁻¹) = U (y⁻¹ * z) := by
    rw [← hUc y⁻¹ (z * y⁻¹)]
    congr 1
    group
  change Real.exp (U (z * y⁻¹)) * Real.exp (U y) = Real.exp (U (y⁻¹ * z) + U y)
  rw [e, ← Real.exp_add]

/-- The step `k²` of the argument put half into each factor of the convolution. -/
theorem hconv_exp_mul_sq {U : G → ℝ} (hUc : ∀ g u : G, U (g * u * g⁻¹) = U u) (x k : G) :
    hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) (x * k ^ 2) =
      ∫ y, Real.exp (U (y⁻¹ * x * k) + U (y * k)) ∂(probHaar G) := by
  rw [hconv_exp_eq hUc,
    ← integral_mul_right_eq_self (μ := probHaar G)
      (fun y ↦ Real.exp (U (y⁻¹ * (x * k ^ 2)) + U y)) k]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have e : U ((y * k)⁻¹ * (x * k ^ 2)) = U (y⁻¹ * x * k) := by
    rw [← hUc k ((y * k)⁻¹ * (x * k ^ 2))]
    congr 1
    group
  change Real.exp (U ((y * k)⁻¹ * (x * k ^ 2)) + U (y * k)) =
    Real.exp (U (y⁻¹ * x * k) + U (y * k))
  rw [e]

/-- **One convolution.** For a continuous class function `U` with `U x - U y ≤ O` and the second
difference along `k` at least `-a` everywhere, the logarithm of the convolution of `exp U` with
itself has along `k²` a second difference of at least `-2 a (1 - exp (-2 O))`. -/
theorem neg_le_secondDiff_log_hconv {U : G → ℝ} (hU : Continuous U)
    (hUc : ∀ g u : G, U (g * u * g⁻¹) = U u) {k : G} {a O : ℝ}
    (ha : ∀ x, -a ≤ secondDiff U k x) (hO : ∀ x y, U x - U y ≤ O) (x : G) :
    -(2 * a * (1 - Real.exp (-(2 * O)))) ≤
      secondDiff (fun z ↦ Real.log (hconv G (fun y ↦ Real.exp (U y))
        (fun y ↦ Real.exp (U y)) z)) (k ^ 2) x := by
  have hRc : Continuous fun y : G ↦ U (y⁻¹ * x) + U y :=
    (hU.comp (continuous_inv.mul continuous_const)).add hU
  have hPc : Continuous fun y : G ↦ U (y⁻¹ * x * k) + U (y * k) :=
    (hU.comp ((continuous_inv.mul continuous_const).mul continuous_const)).add
      (hU.comp (continuous_id.mul continuous_const))
  have hQc : Continuous fun y : G ↦ U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹) :=
    (hU.comp ((continuous_inv.mul continuous_const).mul continuous_const)).add
      (hU.comp (continuous_id.mul continuous_const))
  have hRe : Continuous fun y : G ↦ Real.exp (U (y⁻¹ * x) + U y) :=
    Real.continuous_exp.comp hRc
  have hPe : Continuous fun y : G ↦ Real.exp (U (y⁻¹ * x * k) + U (y * k)) :=
    Real.continuous_exp.comp hPc
  have hQe : Continuous fun y : G ↦ Real.exp (U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹)) :=
    Real.continuous_exp.comp hQc
  have hD1 : Continuous fun y : G ↦ secondDiff U k (y⁻¹ * x) :=
    (continuous_secondDiff hU k).comp (continuous_inv.mul continuous_const)
  have hD2 : Continuous fun y : G ↦ secondDiff U k y := continuous_secondDiff hU k
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ, ∫ y, Real.exp (U (y⁻¹ * x) + U y) ∂(probHaar G) = F₀ :=
    ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ,
      ∫ y, Real.exp (U (y⁻¹ * x * k) + U (y * k)) ∂(probHaar G) = F₁ := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ,
      ∫ y, Real.exp (U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹)) ∂(probHaar G) = F₂ := ⟨_, rfl⟩
  have p0 : 0 < F₀ := by
    rw [← hF₀]
    exact integral_exp_pos (continuous_integrable_probHaar hRe)
  have p1 : 0 < F₁ := by
    rw [← hF₁]
    exact integral_exp_pos (continuous_integrable_probHaar hPe)
  have p2 : 0 < F₂ := by
    rw [← hF₂]
    exact integral_exp_pos (continuous_integrable_probHaar hQe)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(2 * O)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact (Real.exp_pos _).le
  -- the density of one factor is at least `q`
  have hqF : ∀ y : G, q * F₀ ≤ Real.exp (U (y⁻¹ * x) + U y) := by
    intro y
    have h1 : F₀ ≤ Real.exp (2 * O) * Real.exp (U (y⁻¹ * x) + U y) := by
      rw [← hF₀]
      have h2 : ∫ y', Real.exp (U (y'⁻¹ * x) + U y') ∂(probHaar G) ≤
          ∫ _y' : G, Real.exp (2 * O) * Real.exp (U (y⁻¹ * x) + U y) ∂(probHaar G) := by
        refine integral_mono (continuous_integrable_probHaar hRe)
          (continuous_integrable_probHaar continuous_const) fun y' ↦ ?_
        change Real.exp (U (y'⁻¹ * x) + U y') ≤
          Real.exp (2 * O) * Real.exp (U (y⁻¹ * x) + U y)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hO (y'⁻¹ * x) (y⁻¹ * x), hO y' y])
      refine h2.trans (le_of_eq ?_)
      simp
    calc q * F₀ ≤ q * (Real.exp (2 * O) * Real.exp (U (y⁻¹ * x) + U y)) :=
          mul_le_mul_of_nonneg_left h1 hq0
      _ = Real.exp (U (y⁻¹ * x) + U y) := by
          rw [hq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  -- the two means
  have m2 : ∫ y, secondDiff U k y ∂(probHaar G) = 0 := integral_secondDiff hU k
  have m1 : ∫ y, secondDiff U k (y⁻¹ * x) ∂(probHaar G) = 0 := by
    have h := integral_inv_eq_self (fun y : G ↦ secondDiff U k (y * x)) (probHaar G)
    have h' : ∫ y, secondDiff U k (y * x) ∂(probHaar G) = ∫ y, secondDiff U k y ∂(probHaar G) :=
      integral_mul_right_eq_self (μ := probHaar G) (secondDiff U k) x
    exact (h.trans h').trans m2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(a * (1 - q)) := ⟨_, rfl⟩
  have l1 : c * F₀ ≤ ∫ y, Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k (y⁻¹ * x)
      ∂(probHaar G) := by
    rw [hc]
    exact neg_mul_le_integral_weight_mul hRe hD1 (fun y ↦ ha (y⁻¹ * x)) m1 hF₀ hqF
  have l2 : c * F₀ ≤ ∫ y, Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k y ∂(probHaar G) := by
    rw [hc]
    exact neg_mul_le_integral_weight_mul hRe hD2 ha m2 hF₀ hqF
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.log F₂ - Real.log F₁) / 2 := ⟨_, rfl⟩
  -- the inequality at one point of the integral
  have hpt : ∀ y : G,
      Real.exp c * (1 - c) * Real.exp (U (y⁻¹ * x) + U y) +
          Real.exp c / 2 * (Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k (y⁻¹ * x)) +
        Real.exp c / 2 * (Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k y) ≤
      Real.exp r / 2 * Real.exp (U (y⁻¹ * x * k) + U (y * k)) +
          Real.exp (-r) / 2 * Real.exp (U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹)) +
        0 * Real.exp (U (y⁻¹ * x) + U y) := by
    intro y
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = U (y⁻¹ * x) + U y := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = U (y⁻¹ * x * k) + U (y * k) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹) := ⟨_, rfl⟩
    obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = secondDiff U k (y⁻¹ * x) := ⟨_, rfl⟩
    obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = secondDiff U k y := ⟨_, rfl⟩
    rw [← hR, ← hP, ← hQ, ← hD₁, ← hD₂]
    have e1 : R + (D₁ + D₂) / 2 = (P + Q) / 2 := by
      rw [hR, hP, hQ, hD₁, hD₂]
      unfold secondDiff
      ring
    have e2 : Real.exp c * ((D₁ + D₂) / 2 - c + 1) ≤ Real.exp ((D₁ + D₂) / 2) := by
      have h := Real.add_one_le_exp ((D₁ + D₂) / 2 - c)
      calc Real.exp c * ((D₁ + D₂) / 2 - c + 1)
          ≤ Real.exp c * Real.exp ((D₁ + D₂) / 2 - c) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos c).le
        _ = Real.exp ((D₁ + D₂) / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have e3 : Real.exp R * Real.exp ((D₁ + D₂) / 2) ≤
        Real.exp r / 2 * Real.exp P + Real.exp (-r) / 2 * Real.exp Q := by
      have h := two_mul_le_add_sq (Real.exp ((P + r) / 2)) (Real.exp ((Q - r) / 2))
      have e4 : Real.exp ((P + r) / 2) * Real.exp ((Q - r) / 2) =
          Real.exp R * Real.exp ((D₁ + D₂) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add, e1]
        congr 1
        ring
      have e5 : Real.exp ((P + r) / 2) ^ 2 = Real.exp r * Real.exp P := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have e6 : Real.exp ((Q - r) / 2) ^ 2 = Real.exp (-r) * Real.exp Q := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e5, e6, mul_assoc, e4] at h
      linarith
    calc Real.exp c * (1 - c) * Real.exp R + Real.exp c / 2 * (Real.exp R * D₁) +
          Real.exp c / 2 * (Real.exp R * D₂)
        = Real.exp R * (Real.exp c * ((D₁ + D₂) / 2 - c + 1)) := by ring
      _ ≤ Real.exp R * Real.exp ((D₁ + D₂) / 2) :=
          mul_le_mul_of_nonneg_left e2 (Real.exp_pos R).le
      _ ≤ Real.exp r / 2 * Real.exp P + Real.exp (-r) / 2 * Real.exp Q := e3
      _ = Real.exp r / 2 * Real.exp P + Real.exp (-r) / 2 * Real.exp Q +
          0 * Real.exp R := by ring
  -- the inequality of the totals
  have hint : ∫ y, (Real.exp c * (1 - c) * Real.exp (U (y⁻¹ * x) + U y) +
          Real.exp c / 2 * (Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k (y⁻¹ * x)) +
        Real.exp c / 2 * (Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k y)) ∂(probHaar G) ≤
      ∫ y, (Real.exp r / 2 * Real.exp (U (y⁻¹ * x * k) + U (y * k)) +
          Real.exp (-r) / 2 * Real.exp (U (y⁻¹ * x * k⁻¹) + U (y * k⁻¹)) +
        0 * Real.exp (U (y⁻¹ * x) + U y)) ∂(probHaar G) := integral_mono
    (continuous_integrable_probHaar (((continuous_const.mul hRe).add
      (continuous_const.mul (hRe.mul hD1))).add (continuous_const.mul (hRe.mul hD2))))
    (continuous_integrable_probHaar (((continuous_const.mul hPe).add
      (continuous_const.mul hQe)).add (continuous_const.mul hRe))) hpt
  have hRD1 : Continuous fun y ↦
      Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k (y⁻¹ * x) := hRe.mul hD1
  have hRD2 : Continuous fun y ↦ Real.exp (U (y⁻¹ * x) + U y) * secondDiff U k y :=
    hRe.mul hD2
  rw [integral_combination hRe hRD1 hRD2,
    integral_combination hPe hQe hRe, hF₀, hF₁, hF₂] at hint
  have hec : 0 ≤ Real.exp c / 2 := by positivity
  have s1 := mul_le_mul_of_nonneg_left l1 hec
  have s2 := mul_le_mul_of_nonneg_left l2 hec
  have t1 : Real.exp r * F₁ = Real.exp ((Real.log F₁ + Real.log F₂) / 2) := by
    have e : (Real.log F₁ + Real.log F₂) / 2 = r + Real.log F₁ := by
      rw [hr]
      ring
    rw [e, Real.exp_add, Real.exp_log p1]
  have t2 : Real.exp (-r) * F₂ = Real.exp ((Real.log F₁ + Real.log F₂) / 2) := by
    have e : (Real.log F₁ + Real.log F₂) / 2 = -r + Real.log F₂ := by
      rw [hr]
      ring
    rw [e, Real.exp_add, Real.exp_log p2]
  have key : Real.exp (c + Real.log F₀) ≤ Real.exp ((Real.log F₁ + Real.log F₂) / 2) := by
    rw [Real.exp_add, Real.exp_log p0]
    nlinarith [hint, s1, s2, t1, t2]
  have key' := Real.exp_le_exp.mp key
  -- the three values of the convolution
  have g0 : hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) x = F₀ :=
    (hconv_exp_eq hUc x).trans hF₀
  have g1 : hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) (x * k ^ 2) = F₁ :=
    (hconv_exp_mul_sq hUc x k).trans hF₁
  have g2 : hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) (x * (k ^ 2)⁻¹) =
      F₂ := by
    rw [← inv_pow]
    exact (hconv_exp_mul_sq hUc x k⁻¹).trans hF₂
  change -(2 * a * (1 - Real.exp (-(2 * O)))) ≤
    Real.log (hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) (x * k ^ 2)) +
      Real.log (hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) (x * (k ^ 2)⁻¹)) -
      2 * Real.log (hconv G (fun y ↦ Real.exp (U y)) (fun y ↦ Real.exp (U y)) x)
  rw [g0, g1, g2, ← hq]
  rw [hc] at key'
  linarith

end Compact

/-! ## Section 3. One zoom -/

section Zoom

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **One zoom.** For a continuous class function `V` with `V x - V y ≤ O` and the second
difference along `k` at least `-a` everywhere, `a ≥ 0`, the function `convLog V 4 0` has along
`k⁴` a second difference of at least `-16 a (1 - exp (-8 O))`. -/
theorem neg_le_secondDiff_convLog {V : G → ℝ} (hV : Continuous V)
    (hVc : ∀ g u : G, V (g * u * g⁻¹) = V u) {k : G} {a O : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ x, -a ≤ secondDiff V k x) (hO : ∀ x y, V x - V y ≤ O) (x : G) :
    -(16 * a * (1 - Real.exp (-(8 * O)))) ≤ secondDiff (convLog V 4 0) (k ^ 4) x := by
  have hUc : Continuous fun y : G ↦ 4 * V y := continuous_const.mul hV
  have hUconj : ∀ g u : G, 4 * V (g * u * g⁻¹) = 4 * V u := fun g u ↦ by rw [hVc]
  have hEc : Continuous fun y : G ↦ Real.exp (4 * V y) := Real.continuous_exp.comp hUc
  obtain ⟨F, hF⟩ : ∃ F : G → ℝ,
      hconv G (fun y ↦ Real.exp (4 * V y)) (fun y ↦ Real.exp (4 * V y)) = F := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [← hF]
    exact continuous_hconv G hEc hEc
  have hFpos : ∀ z, 0 < F z := by
    intro z
    rw [← hF, hconv_exp_eq (U := fun y ↦ 4 * V y) hUconj z]
    exact integral_exp_pos (continuous_integrable_probHaar (Real.continuous_exp.comp
      ((hUc.comp (continuous_inv.mul continuous_const)).add hUc)))
  have hFconj : ∀ g u : G, F (g * u * g⁻¹) = F u := by
    intro g u
    rw [← hF]
    exact hconv_conj G (fun g u ↦ by simp only [hVc]) (fun g u ↦ by simp only [hVc]) g u
  have hWc : Continuous fun z ↦ Real.log (F z) := hFc.log fun z ↦ (hFpos z).ne'
  have hWconj : ∀ g u : G, Real.log (F (g * u * g⁻¹)) = Real.log (F u) := fun g u ↦ by
    rw [hFconj]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  have hB' : ∀ y z, Real.log (F y) - Real.log (F z) ≤ 2 * B := by
    intro y z
    have h3 := hB y (Set.mem_univ y)
    have h4 := hB z (Set.mem_univ z)
    rw [Real.norm_eq_abs] at h3 h4
    linarith [(abs_le.mp h3).2, (abs_le.mp h4).1]
  have h1 : ∀ z, -(2 * (4 * a) * (1 - Real.exp (-(2 * (4 * O))))) ≤
      secondDiff (fun z ↦ Real.log (F z)) (k ^ 2) z := by
    intro z
    have h : -(2 * (4 * a) * (1 - Real.exp (-(2 * (4 * O))))) ≤
        secondDiff (fun z ↦ Real.log (hconv G (fun y ↦ Real.exp (4 * V y))
          (fun y ↦ Real.exp (4 * V y)) z)) (k ^ 2) z :=
      neg_le_secondDiff_log_hconv (U := fun y ↦ 4 * V y) (k := k) (a := 4 * a)
        (O := 4 * O) hUc hUconj
        (fun y ↦ by
          have h' := ha y
          simp only [secondDiff] at h' ⊢
          linarith)
        (fun y z ↦ by linarith [hO y z]) z
    rw [hF] at h
    exact h
  have h2 : -(2 * (2 * (4 * a) * (1 - Real.exp (-(2 * (4 * O))))) *
        (1 - Real.exp (-(2 * (2 * B))))) ≤
      secondDiff (fun z ↦ Real.log (hconv G (fun y ↦ Real.exp (Real.log (F y)))
        (fun y ↦ Real.exp (Real.log (F y))) z)) ((k ^ 2) ^ 2) x :=
    neg_le_secondDiff_log_hconv (U := fun z ↦ Real.log (F z)) (k := k ^ 2)
      (O := 2 * B) hWc hWconj h1 hB' x
  have e1 : (fun y ↦ Real.exp (Real.log (F y))) = F :=
    funext fun y ↦ Real.exp_log (hFpos y)
  have e : (fun z ↦ Real.log (hconv G (fun y ↦ Real.exp (Real.log (F y)))
      (fun y ↦ Real.exp (Real.log (F y))) z)) = convLog V 4 0 := by
    rw [e1]
    funext z
    have h3 : convLog V 4 0 z = Real.log (hconv G F F z) + 0 * V z := by
      rw [← hF]
      rfl
    rw [h3, zero_mul, add_zero]
  have e2 : (k ^ 2) ^ 2 = k ^ 4 := (pow_mul k 2 2).symm
  rw [e, e2] at h2
  have hO0 : 0 ≤ O := by
    have h := hO 1 1
    rwa [sub_self] at h
  have e8 : Real.exp (-(2 * (4 * O))) = Real.exp (-(8 * O)) := by
    congr 1
    ring
  rw [e8] at h2
  have hq1 : Real.exp (-(8 * O)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq2 : 0 ≤ Real.exp (-(2 * (2 * B))) := (Real.exp_pos _).le
  have h4 : 0 ≤ a * (1 - Real.exp (-(8 * O))) := mul_nonneg ha0 (by linarith)
  have h5 := mul_nonneg h4 hq2
  refine le_trans ?_ h2
  nlinarith [h5]

/-- The logarithm of the weight after `n` zooms of the hierarchy: `V` at `0`, and
`convLog (zoomLog V n) 4 0` at `n + 1`. -/
def zoomLog (V : G → ℝ) : ℕ → G → ℝ
  | 0 => V
  | n + 1 => convLog (zoomLog V n) 4 0

/-- The logarithm of the weight after `n` zooms is continuous. -/
theorem continuous_zoomLog {V : G → ℝ} (hV : Continuous V) (n : ℕ) :
    Continuous (zoomLog V n) := by
  induction n with
  | zero => exact hV
  | succ n ih => exact continuous_convLog ih 4 0

omit [SecondCountableTopology G] in
/-- The logarithm of the weight after `n` zooms is a class function. -/
theorem zoomLog_conj {V : G → ℝ} (hVc : ∀ g u : G, V (g * u * g⁻¹) = V u) (n : ℕ) :
    ∀ g u : G, zoomLog V n (g * u * g⁻¹) = zoomLog V n u := by
  induction n with
  | zero => exact hVc
  | succ n ih => exact fun g u ↦ convLog_conj ih 4 0 g u

omit [SecondCountableTopology G] in
/-- A sequence with `V (n + 1) = convLog (V n) 4 0` is `zoomLog (V 0)`. -/
theorem eq_zoomLog_of_step {V : ℕ → G → ℝ} (h : ∀ n, V (n + 1) = convLog (V n) 4 0) (n : ℕ) :
    V n = zoomLog (V 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h, ih]
    rfl

omit [SecondCountableTopology G] in
/-- The first zoom written with the setting: `convLog s (4 β) 0 = convLog (β s) 4 0`. -/
theorem convLog_four_mul (s : G → ℝ) (β : ℝ) :
    convLog s (4 * β) 0 = convLog (fun u ↦ β * s u) 4 0 := by
  funext g
  unfold convLog
  simp only [zero_mul, add_zero, mul_assoc]

/-! ## Section 4. The oscillation after `n` zooms -/

omit [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **The oscillation from the second differences.** If every element of the group is a product
of at most `m` elements along which the second difference of the continuous `V` is at least
`-A`, `A ≥ 0`, then `V x - V y ≤ 2 ^ m A`. -/
theorem sub_le_of_forall_list {V : G → ℝ} (hV : Continuous V) {A : ℝ} (hA : 0 ≤ A) {m : ℕ}
    (hl : ∀ g : G, ∃ l : List G, l.length ≤ m ∧
      (∀ h ∈ l, ∀ x, -A ≤ secondDiff V h x) ∧ l.prod = g) (x y : G) :
    V x - V y ≤ 2 ^ m * A := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hV.continuousOn
  have hmax : ∀ z, V z ≤ V x₀ := fun z ↦ hx₀ (Set.mem_univ z)
  obtain ⟨l, h1, h2, h3⟩ := hl (x₀⁻¹ * y)
  have h4 := sub_le_of_list hmax l h2 x₀
  rw [h3, mul_inv_cancel_left, sub_self, mul_zero, zero_add] at h4
  have h5 : (2 : ℝ) ^ l.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h1
  have h6 : (2 : ℝ) ^ l.length * A ≤ 2 ^ m * A := mul_le_mul_of_nonneg_right h5 hA
  have h7 : ((2 : ℝ) ^ l.length - 1) * A = 2 ^ l.length * A - A := by ring
  rw [h7] at h4
  linarith [hmax x]

/-- The factor of one zoom: `1 - exp (-8 · 2 ^ m C)`. -/
def zoomRate (m : ℕ) (C : ℝ) : ℝ := 1 - Real.exp (-(8 * (2 ^ m * C)))

/-- The factor of one zoom is not negative for `C ≥ 0`. -/
theorem zoomRate_nonneg (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ zoomRate m C := by
  unfold zoomRate
  have h : Real.exp (-(8 * (2 ^ m * C))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (2 : ℝ) ^ m * C := mul_nonneg (by positivity) hC
      linarith)
  linarith

/-- The factor of one zoom is less than one. -/
theorem zoomRate_lt_one (m : ℕ) (C : ℝ) : zoomRate m C < 1 := by
  unfold zoomRate
  linarith [Real.exp_pos (-(8 * (2 ^ m * C)))]

/-- **The bounds after `n` zooms.** If every element of the group is a product of at most `m`
elements with chains of fourth roots along which the continuous class function `V` bends down
by at most `C / 16 ^ j`, then after `n` zooms the bound along every such chain is multiplied by
`ρ ^ n`, and the oscillation is at most `2 ^ m C ρ ^ n`, `ρ = 1 - exp (-8 · 2 ^ m C)`. -/
theorem zoomLog_bounds {V : G → ℝ} (hV : Continuous V)
    (hVc : ∀ g u : G, V (g * u * g⁻¹) = V u) {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hgen : ∀ g : G, ∃ l : List G, l.length ≤ m ∧ (∀ h ∈ l, HasRoots V C h) ∧ l.prod = g)
    (n : ℕ) :
    (∀ κ : ℕ → G, (∀ j, κ (j + 1) ^ 4 = κ j) →
        (∀ j x, -(C / 16 ^ j) ≤ secondDiff V (κ j) x) →
        ∀ j x, -(C * zoomRate m C ^ n / 16 ^ j) ≤ secondDiff (zoomLog V n) (κ j) x) ∧
      ∀ x y, zoomLog V n x - zoomLog V n y ≤ 2 ^ m * (C * zoomRate m C ^ n) := by
  have hρ0 : 0 ≤ zoomRate m C := zoomRate_nonneg m hC
  have hρ1 : zoomRate m C ≤ 1 := (zoomRate_lt_one m C).le
  have key : ∀ n : ℕ,
      (∀ κ : ℕ → G, (∀ j, κ (j + 1) ^ 4 = κ j) →
        (∀ j x, -(C / 16 ^ j) ≤ secondDiff V (κ j) x) →
        ∀ j x, -(C * zoomRate m C ^ n / 16 ^ j) ≤ secondDiff (zoomLog V n) (κ j) x) →
      ∀ x y, zoomLog V n x - zoomLog V n y ≤ 2 ^ m * (C * zoomRate m C ^ n) := by
    intro n hfirst x y
    refine sub_le_of_forall_list (continuous_zoomLog hV n)
      (mul_nonneg hC (pow_nonneg hρ0 n)) (fun g ↦ ?_) x y
    obtain ⟨l, h1, h2, h3⟩ := hgen g
    refine ⟨l, h1, fun h hh z ↦ ?_, h3⟩
    obtain ⟨κ, hκ0, hκ4, hκ⟩ := h2 h hh
    have h4 := hfirst κ hκ4 hκ 0 z
    rwa [hκ0, pow_zero, div_one] at h4
  induction n with
  | zero =>
    have h0 : ∀ κ : ℕ → G, (∀ j, κ (j + 1) ^ 4 = κ j) →
        (∀ j x, -(C / 16 ^ j) ≤ secondDiff V (κ j) x) →
        ∀ j x, -(C * zoomRate m C ^ 0 / 16 ^ j) ≤ secondDiff (zoomLog V 0) (κ j) x := by
      intro κ _ hκ j x
      rw [pow_zero, mul_one]
      exact hκ j x
    exact ⟨h0, key 0 h0⟩
  | succ n ih =>
    have hs : ∀ κ : ℕ → G, (∀ j, κ (j + 1) ^ 4 = κ j) →
        (∀ j x, -(C / 16 ^ j) ≤ secondDiff V (κ j) x) →
        ∀ j x, -(C * zoomRate m C ^ (n + 1) / 16 ^ j) ≤
          secondDiff (zoomLog V (n + 1)) (κ j) x := by
      intro κ hκ4 hκ j x
      have hle : ∀ x y, zoomLog V n x - zoomLog V n y ≤ 2 ^ m * C := fun x y ↦
        (ih.2 x y).trans (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right hC (pow_le_one₀ hρ0 hρ1)) (by positivity))
      have ha0 : 0 ≤ C * zoomRate m C ^ n / 16 ^ (j + 1) :=
        div_nonneg (mul_nonneg hC (pow_nonneg hρ0 n)) (by positivity)
      have h := neg_le_secondDiff_convLog (continuous_zoomLog hV n) (zoomLog_conj hVc n)
        (k := κ (j + 1)) ha0 (ih.1 κ hκ4 hκ (j + 1)) hle x
      rw [hκ4] at h
      have e1 : 16 * (C * zoomRate m C ^ n / 16 ^ (j + 1)) = C * zoomRate m C ^ n / 16 ^ j := by
        rw [pow_succ]
        ring
      have e2 : 1 - Real.exp (-(8 * (2 ^ m * C))) = zoomRate m C := rfl
      rw [e1, e2] at h
      have e3 : C * zoomRate m C ^ (n + 1) / 16 ^ j =
          C * zoomRate m C ^ n / 16 ^ j * zoomRate m C := by
        rw [pow_succ]
        ring
      rw [e3]
      exact h
    exact ⟨hs, key (n + 1) hs⟩

end Zoom

/-! ## Section 5. A weight near the constant reads little on the boxes of every side -/

/-- `L⁴ ≤ 21 · 2 ^ L`. -/
theorem pow_four_le_mul_two_pow (L : ℕ) : L ^ 4 ≤ 21 * 2 ^ L := by
  rcases Nat.lt_or_ge L 33 with h | h
  · interval_cases L <;> norm_num
  · have h1 := mul_pow_four_le_two_pow h
    have h2 := Nat.zero_le (L ^ 4)
    linarith

section Boxes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **A weight near the constant reads little on the boxes of every side.** If the logarithm of
the weight has the oscillation `ε ≤ 1 / 3456`, the comparison of the boxes of the side `N` is at
most `1548288 ε` in size, for every `N`. -/
theorem abs_swapDefect4D_le_of_osc {V : G → ℝ} (hV : Continuous V) {ε : ℝ}
    (hε : ∀ x y, V x - V y ≤ ε) (hε1 : ε ≤ 1 / 3456) (N : ℕ) :
    |swapDefect4D G V 1 N| ≤ 1548288 * ε := by
  have hε0 : 0 ≤ ε := by
    have h := hε 1 1
    rwa [sub_self] at h
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have h : swapDefect4D G V 1 0 = 0 := by simp [swapDefect4D]
    rw [h, abs_zero]
    positivity
  have : NeZero N := ⟨h0.ne'⟩
  have hs : Continuous fun g ↦ V g + -V 1 := hV.add continuous_const
  have hb : ∀ u : G, |V u + -V 1| ≤ ε := fun u ↦
    abs_le.mpr ⟨by linarith [hε 1 u], by linarith [hε u 1]⟩
  rw [← swapDefect4D_add_const_eq G hV (-V 1) 1 N]
  have hm : max (1 : ℝ) 0 * ε = ε := by
    rw [max_eq_left zero_le_one, one_mul]
  have he : Real.exp (max (1 : ℝ) 0 * ε) - 1 ≤ 2 * ε := by
    rw [hm]
    have h := Real.abs_exp_sub_one_le (x := ε) (by
      rw [abs_of_nonneg hε0]
      linarith)
    rw [abs_of_nonneg hε0] at h
    exact (le_abs_self _).trans h
  have h1 : ((2 : ℝ) * Real.exp (288 * ε) * Real.exp (2 * (288 * ε))) ^ 4 ≤ 48 := by
    have e : ((2 : ℝ) * Real.exp (288 * ε) * Real.exp (2 * (288 * ε))) ^ 4 =
        16 * Real.exp (3456 * ε) := by
      have e' : Real.exp (3456 * ε) = Real.exp (288 * ε + 2 * (288 * ε)) ^ 4 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [e', Real.exp_add]
      ring
    have h2 : Real.exp (3456 * ε) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith : 3456 * ε ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    rw [e]
    linarith
  have hsmall : 6 * ((Real.exp (max (1 : ℝ) 0 * ε) - 1) *
      ((2 : ℝ) * Real.exp (288 * ε) * Real.exp (2 * (288 * ε))) ^ 4) ≤ 2 * (288 * ε) := by
    have h3 := mul_le_mul he h1 (by positivity) (by positivity : (0 : ℝ) ≤ 2 * ε)
    linarith
  have h := abs_swapDefect4D_le_of_small_coupling G hs hb 1 N (lam := 2) (am := 288 * ε)
    (by norm_num) (by positivity) hsmall
  rw [card_link4D_full, card_link4D_half] at h
  refine h.trans ?_
  have h4 : (N : ℝ) ^ 4 ≤ 21 * 2 ^ N := by exact_mod_cast pow_four_le_mul_two_pow N
  have h5 : (0 : ℝ) < 2 ^ N := by positivity
  have h6 : (N : ℝ) ^ 4 / 2 ^ N ≤ 21 := by
    rw [div_le_iff₀ h5]
    exact h4
  have e : ((64 * N ^ 4 : ℕ) : ℝ) * (2 * (288 * ε) / 2 ^ N) +
      2 * (((32 * N ^ 4 : ℕ) : ℝ) * (2 * (288 * ε) / 2 ^ N)) =
      73728 * ε * ((N : ℝ) ^ 4 / 2 ^ N) := by
    push_cast
    ring
  rw [e]
  calc 73728 * ε * ((N : ℝ) ^ 4 / 2 ^ N) ≤ 73728 * ε * 21 :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 1548288 * ε := by ring

end Boxes

/-! ## Section 6. The start: Wilson's weight of a compact connected group -/

section Start

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- **The second difference of the real character.** For a continuous unitary representation `R`
the second difference of `Re χ` along `h` is at least `-‖ρ(h) - 1‖²` everywhere, in the norm of
the sum of the squares of the entries. -/
theorem neg_le_secondDiff_char {d : ℕ} (R : ContUnitaryRep G d) (h x : G) :
    -(frobNorm (R.ρ h - 1) ^ 2) ≤ secondDiff (fun u ↦ (R.char u).re) h x := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d) (Fin d) ℂ, A = R.ρ h - 1 := ⟨_, rfl⟩
  have h1 : 0 ≤ frobInner (A - A * R.ρ x) (A - A * R.ρ x) := by
    rw [frobInner_self_eq_frobNorm_sq]
    exact sq_nonneg _
  have h2 : frobInner (A - A * R.ρ x) (A - A * R.ρ x) =
      frobNorm A ^ 2 + frobNorm (A * R.ρ x) ^ 2 - 2 * frobInner A (A * R.ρ x) := by
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq,
      frobInner_symm (A * R.ρ x) A]
    ring
  have h3 : frobNorm (A * R.ρ x) = frobNorm A :=
    frobNorm_unitary_mul_right A ⟨R.ρ x, unitaryGroup_mem_of_rep R x⟩
  have e : Aᴴ * (A * R.ρ x) =
      R.ρ x - (R.ρ h)ᴴ * R.ρ x - (R.ρ h * R.ρ x - R.ρ x) := by
    have e1 : Aᴴ * (A * R.ρ x) =
        (R.ρ h)ᴴ * R.ρ h * R.ρ x - (R.ρ h)ᴴ * R.ρ x - (R.ρ h * R.ρ x - R.ρ x) := by
      rw [hA, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
        Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    rw [e1, R.ρ_conjTranspose_mul, Matrix.one_mul]
  have c1 : R.char (x * h) = (R.ρ h * R.ρ x).trace := by
    unfold ContUnitaryRep.char
    rw [R.ρ_mul, Matrix.trace_mul_comm]
  have c2 : R.char (x * h⁻¹) = ((R.ρ h)ᴴ * R.ρ x).trace := by
    unfold ContUnitaryRep.char
    rw [R.ρ_mul, R.ρ_inv, Matrix.trace_mul_comm]
  have c3 : R.char x = (R.ρ x).trace := rfl
  have h4 : frobInner A (A * R.ρ x) = -secondDiff (fun u ↦ (R.char u).re) h x := by
    change (Matrix.trace (Aᴴ * (A * R.ρ x))).re =
      -((R.char (x * h)).re + (R.char (x * h⁻¹)).re - 2 * (R.char x).re)
    rw [e, c1, c2, c3, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re,
      Complex.sub_re, Complex.sub_re]
    ring
  rw [h2, h3, h4] at h1
  rw [← hA]
  linarith

/-- A neighbourhood of the unit of a compact connected group that holds the inverses of its
members generates the group in a bounded number of steps. -/
theorem exists_uniform_list [CompactSpace G] [ConnectedSpace G] {S : Set G}
    (hS : S ∈ 𝓝 (1 : G)) (hSinv : ∀ h ∈ S, h⁻¹ ∈ S) :
    ∃ m : ℕ, ∀ g : G, ∃ l : List G, l.length ≤ m ∧ (∀ h ∈ l, h ∈ S) ∧ l.prod = g := by
  let T : ℕ → Set G := fun n ↦
    {g | ∃ l : List G, l.length ≤ n ∧ (∀ h ∈ l, h ∈ S) ∧ l.prod = g}
  have hmono : Monotone T := fun a b hab g hg ↦ by
    obtain ⟨l, h1, h2, h3⟩ := hg
    exact ⟨l, h1.trans hab, h2, h3⟩
  have hcl : Subgroup.closure S = ⊤ := subgroup_closure_eq_top_of_mem_nhds_one hS
  have hcov : ∀ g : G, ∃ n, g ∈ interior (T n) := by
    intro g
    have hg : g ∈ Subgroup.closure S := by
      rw [hcl]
      exact Subgroup.mem_top g
    have hg' : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid]
      exact hg
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hg'
    refine ⟨l.length + 1, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hcont : ContinuousAt (fun y : G ↦ g⁻¹ * y) g :=
      (continuous_const.mul continuous_id).continuousAt
    have hnb : (fun y : G ↦ g⁻¹ * y) ⁻¹' S ∈ 𝓝 g := by
      refine hcont.preimage_mem_nhds ?_
      rw [inv_mul_cancel]
      exact hS
    refine Filter.mem_of_superset hnb fun y hy ↦ ?_
    refine ⟨l ++ [g⁻¹ * y], ?_, ?_, ?_⟩
    · simp
    · intro h hh
      rcases List.mem_append.mp hh with h1 | h1
      · rcases hl h h1 with h2 | h2
        · exact h2
        · have h3 := hSinv _ (Set.mem_inv.mp h2)
          rwa [inv_inv] at h3
      · rw [List.mem_singleton.mp h1]
        exact hy
    · rw [List.prod_append, hprod, List.prod_singleton, mul_inv_cancel_left]
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (fun n ↦ interior (T n))
    (fun n ↦ isOpen_interior) (fun g _ ↦ Set.mem_iUnion.mpr (hcov g))
    (directed_of_isDirected_le fun a b hab ↦ interior_mono (hmono hab))
  refine ⟨n, fun g ↦ ?_⟩
  have hg : g ∈ T n := interior_subset (hn (Set.mem_univ g))
  exact hg

omit [IsTopologicalGroup G] in
/-- A power of a representation. -/
theorem rep_pow {d : ℕ} (R : ContUnitaryRep G d) (g : G) (n : ℕ) :
    R.ρ (g ^ n) = R.ρ g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, R.ρ_one]
  | succ n ih => rw [pow_succ, pow_succ, R.ρ_mul, ih]

omit [IsTopologicalGroup G] in
/-- **Near the unit every element has a chain of fourth roots.** For an injective continuous
unitary representation `R` of a compact group and `β ≥ 0` there is one `C ≥ 0` for which every
element near the unit has a chain of fourth roots along which `β Re χ` bends down by at most
`C / 16 ^ j`. -/
theorem exists_hasRoots_mem_nhds [CompactSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧
      {h : G | HasRoots (fun u ↦ β * (R.char u).re) C h} ∈ 𝓝 (1 : G) := by
  have hcl : IsClosed ((repToUnitaryHom R).range : Set (Matrix.unitaryGroup (Fin d) ℂ)) := by
    have h : IsCompact (Set.range (repToUnitaryHom R)) :=
      isCompact_range (continuous_repToUnitaryHom R)
    exact h.isClosed
  obtain ⟨δ, hδ, hsurj⟩ := exists_ball_subset_exp_lieTangent (repToUnitaryHom R).range hcl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * δ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by
    rw [hr]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = r * (1 + r * Real.exp r) := ⟨_, rfl⟩
  refine ⟨β * K ^ 2, mul_nonneg hβ (sq_nonneg K), ?_⟩
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have hopen : IsOpen {h : G | frobNorm (R.ρ h - 1) < δ} :=
    isOpen_lt (continuous_frobNorm.comp (hρc.sub continuous_const)) continuous_const
  have hone : (1 : G) ∈ {h : G | frobNorm (R.ρ h - 1) < δ} := by
    change frobNorm (R.ρ 1 - 1) < δ
    rw [R.ρ_one, sub_self, frobNorm_zero]
    exact hδ
  refine Filter.mem_of_superset (hopen.mem_nhds hone) fun h hh ↦ ?_
  have hh' : frobNorm (R.ρ h - 1) < δ := hh
  obtain ⟨P, hP, hPn, hPe⟩ := hsurj (repToUnitaryHom R h) ⟨h, rfl⟩ hh'
  have hPn' : frobNorm P ≤ 2 * frobNorm (R.ρ h - 1) := hPn
  have hPe' : R.ρ h = NormedSpace.exp P := congrArg Subtype.val hPe
  have hch : ∀ j : ℕ, ∃ g : G, R.ρ g = NormedSpace.exp (((1 : ℝ) / 4 ^ j) • P) := by
    intro j
    obtain ⟨g, hg⟩ := hP.2 ((1 : ℝ) / 4 ^ j)
    exact ⟨g, congrArg Subtype.val hg⟩
  choose κ hκ using hch
  refine ⟨κ, ?_, fun j ↦ ?_, fun j x ↦ ?_⟩
  · apply hR
    rw [hκ 0, pow_zero, div_one, one_smul]
    exact hPe'.symm
  · apply hR
    rw [rep_pow, hκ (j + 1), hκ j, ← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 : ℝ) / 4 ^ j := ⟨_, rfl⟩
    have hκj : R.ρ (κ j) = NormedSpace.exp (t • P) := by
      rw [ht]
      exact hκ j
    have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have t0 : 0 ≤ t := by
      rw [ht]
      positivity
    have t1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      exact h4
    have n0 : frobNorm P ≤ r := by
      rw [hr]
      linarith
    have n1 : frobNorm (t • P) ≤ t * r := by
      rw [frobNorm_smul, abs_of_nonneg t0]
      exact mul_le_mul_of_nonneg_left n0 t0
    have n2 : frobNorm (t • P) ≤ r := n1.trans (mul_le_of_le_one_left r0 t1)
    have n5 : 0 ≤ frobNorm (t • P) := frobNorm_nonneg _
    have tr0 : 0 ≤ t * r := mul_nonneg t0 r0
    have n3 : frobNorm (R.ρ (κ j) - 1) ≤ t * K := by
      rw [hκj]
      have h5 := exp_sub_one_sub_self_bound (t • P)
      have h6 : NormedSpace.exp (t • P) - 1 =
          t • P + (NormedSpace.exp (t • P) - 1 - t • P) := by abel
      have h7 : frobNorm (t • P) ^ 2 * Real.exp (frobNorm (t • P)) ≤
          t * r * r * Real.exp r := by
        have h8 : frobNorm (t • P) ^ 2 ≤ t * r * r := by
          rw [sq]
          exact mul_le_mul n1 n2 n5 tr0
        exact mul_le_mul h8 (Real.exp_le_exp.mpr n2) (Real.exp_pos _).le
          (mul_nonneg tr0 r0)
      rw [h6]
      refine (frobNorm_add_le _ _).trans ?_
      calc frobNorm (t • P) + frobNorm (NormedSpace.exp (t • P) - 1 - t • P)
          ≤ t * r + t * r * r * Real.exp r := add_le_add n1 (h5.trans h7)
        _ = t * K := by
            rw [hK]
            ring
    have n4 := neg_le_secondDiff_char R (κ j) x
    have e1 : secondDiff (fun u ↦ β * (R.char u).re) (κ j) x =
        β * secondDiff (fun u ↦ (R.char u).re) (κ j) x := by
      unfold secondDiff
      ring
    have n6 : frobNorm (R.ρ (κ j) - 1) ^ 2 ≤ (t * K) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) n3 2
    have e16 : (16 : ℝ) ^ j = (4 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e2 : β * K ^ 2 / 16 ^ j = β * (t * K) ^ 2 := by
      rw [e16, ht]
      ring
    rw [e1, e2]
    have n7 := mul_le_mul_of_nonneg_left n6 hβ
    have n8 := mul_le_mul_of_nonneg_left n4 hβ
    linarith

end Start

/-! ## Section 7. The end of the hierarchy -/

section End

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **The end of the hierarchy.** For a compact connected group with an injective continuous
unitary representation `R` and `β ≥ 0` there are one `K` and one `ρ < 1` for which the logarithm of
Wilson's weight `b Re χ` after `n` zooms has an oscillation of at most `K ρ ^ n`, for every
setting `0 ≤ b ≤ β` and every `n`. -/
theorem exists_zoomLog_osc_le [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ K ρ : ℝ, 0 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ (n : ℕ) (x y : G),
      zoomLog (fun u ↦ b * (R.char u).re) n x - zoomLog (fun u ↦ b * (R.char u).re) n y ≤
        K * ρ ^ n := by
  obtain ⟨C, hC, hnb⟩ := exists_hasRoots_mem_nhds R hR hβ
  obtain ⟨m, hm⟩ := exists_uniform_list hnb fun h hh ↦ HasRoots.inv hh
  refine ⟨2 ^ m * C, zoomRate m C, mul_nonneg (by positivity) hC, zoomRate_nonneg m hC,
    zoomRate_lt_one m C, fun b hb hbβ n x y ↦ ?_⟩
  have hV : Continuous fun u : G ↦ b * (R.char u).re :=
    continuous_const.mul (Complex.continuous_re.comp R.continuous_char)
  have hVc : ∀ g u : G, b * (R.char (g * u * g⁻¹)).re = b * (R.char u).re := by
    intro g u
    have h : R.char (g * u * g⁻¹) = R.char u := by
      unfold ContUnitaryRep.char
      rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_cycle, ← R.ρ_mul, inv_mul_cancel, R.ρ_one,
        Matrix.one_mul]
    rw [h]
  have hm' : ∀ g : G, ∃ l : List G, l.length ≤ m ∧
      (∀ h ∈ l, HasRoots (fun u ↦ b * (R.char u).re) C h) ∧ l.prod = g := by
    intro g
    obtain ⟨l, h1, h2, h3⟩ := hm g
    exact ⟨l, h1, fun h hh ↦ HasRoots.of_setting_le hb hbβ hC (h2 h hh), h3⟩
  have h := (zoomLog_bounds hV hVc hC hm' n).2 x y
  rw [mul_assoc]
  exact h

/-- **The boxes of every side go cold along the hierarchy.** For a compact connected group with
an injective continuous unitary representation, `β ≥ 0` and a bar `δ > 0` there is one number of
zooms from which on, for every setting `0 ≤ b ≤ β`, the comparison of the boxes of every side `N`
for the weight of the hierarchy is at most `δ` in size. -/
theorem exists_forall_abs_swapDefect4D_zoomLog_le [ConnectedSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ N : ℕ,
      |swapDefect4D G (zoomLog (fun u ↦ b * (R.char u).re) n) 1 N| ≤ δ := by
  obtain ⟨K, ρ, -, hρ0, hρ1, hosc⟩ := exists_zoomLog_osc_le R hR hβ
  have hlim : Tendsto (fun n : ℕ ↦ K * ρ ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul K
    rwa [mul_zero] at h
  have hpos : (0 : ℝ) < min (1 / 3456) (δ / 1548288) :=
    lt_min (by norm_num) (div_pos hδ (by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨n₀, fun n hn b hb hbβ N ↦ ?_⟩
  have hV : Continuous fun u : G ↦ b * (R.char u).re :=
    continuous_const.mul (Complex.continuous_re.comp R.continuous_char)
  have h1 := hn₀ n hn
  have h2 : K * ρ ^ n ≤ 1 / 3456 := h1.le.trans (min_le_left _ _)
  have h3 : K * ρ ^ n ≤ δ / 1548288 := h1.le.trans (min_le_right _ _)
  refine (abs_swapDefect4D_le_of_osc (continuous_zoomLog hV n) (hosc b hb hbβ n) h2 N).trans ?_
  rw [le_div_iff₀ (by norm_num)] at h3
  linarith

/-- **A cold level at the end of the hierarchy.** From some number of zooms on, the same for
every setting `0 ≤ b ≤ β`, the boxes of every side `N` read at most `1 / 80` for the weight of the
hierarchy. -/
theorem exists_forall_zoomLog_cold [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ N : ℕ,
      swapDefect4D G (zoomLog (fun u ↦ b * (R.char u).re) n) 1 N ≤ 1 / 80 := by
  obtain ⟨n₀, h⟩ := exists_forall_abs_swapDefect4D_zoomLog_le R hR hβ
    (by norm_num : (0 : ℝ) < 1 / 80)
  exact ⟨n₀, fun n hn b hb hbβ N ↦ (le_abs_self _).trans (h n hn b hb hbβ N)⟩

/-- **The end of the hierarchy for a faithful carrier.** For a compact connected group with a
faithful carrier `F`, `β ≥ 0` and `δ > 0`: from one number of zooms on, for every setting
`0 ≤ b ≤ β`, the boxes of every side read at most `δ` in size for the hierarchy of Wilson's weight
`b F.wilsonPlaq`. -/
theorem faithful_exists_forall_abs_swapDefect4D_zoomLog_le [ConnectedSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ N : ℕ,
      |swapDefect4D G (zoomLog (fun u ↦ b * F.wilsonPlaq u) n) 1 N| ≤ δ :=
  exists_forall_abs_swapDefect4D_zoomLog_le F.rep F.faithful hβ hδ

/-- **A cold level for a faithful carrier**: the bar `1 / 80`. -/
theorem faithful_exists_forall_zoomLog_cold [ConnectedSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ N : ℕ,
      swapDefect4D G (zoomLog (fun u ↦ b * F.wilsonPlaq u) n) 1 N ≤ 1 / 80 :=
  exists_forall_zoomLog_cold F.rep F.faithful hβ

end End

/-- **A cold level for `SU(N)`.** For every `N ≥ 2` and every `β ≥ 0`: from one number of zooms
on, for every setting `0 ≤ b ≤ β`, the boxes of every side read at most `1 / 80` for the hierarchy
of Wilson's weight of `SU(N)`. -/
theorem sun_exists_forall_zoomLog_cold (N : ℕ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ b : ℝ, 0 ≤ b → b ≤ β → ∀ L : ℕ,
      swapDefect4D (SUNGroup N)
        (zoomLog (fun u ↦ b * (sunFaithfulGaugeCarrier N hN).wilsonPlaq u) n) 1 L ≤ 1 / 80 := by
  have : ConnectedSpace (SUNGroup N) := (sunIsCompactConnectedSimpleLieGroup N hN).connected
  exact faithful_exists_forall_zoomLog_cold (sunFaithfulGaugeCarrier N hN) hβ

end

end Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D
