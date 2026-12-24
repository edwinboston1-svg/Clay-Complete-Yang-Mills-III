/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopBackgroundDetShift4D
/-!
# The value of the split form from below by the value at any lift less its gradient term

Namespace `Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

Fields on the fine links off the tree with values in a real inner product space, coarse link
fields with values in the same space, the plaquette curl `linPlaqCurl`, the extension by zero
`extendTreeZero` and the wire `linLongTwoStep` of the library.

## What it proves

1. `newton_scalar`: if `VX = V0 + 2 g + Qc`, `m n ≤ Qc`, `g² ≤ G2 n`, `Xn ≤ 2 X0n + 2 n`,
   `0 ≤ E`, `2 E < m`: `V0 - G2 / (m - 2 E) - 2 E X0n ≤ VX - E Xn`.
2. `sum_norm_add_sq`, `sum_norm_sub_sq`, `sum_norm_add_sq_le`: sums of squared norms of sums
   and of differences.
3. `extendTreeZero_add`, `linPlaqCurl_add`, `linLongTwoStep_add`: the three maps are additive.
4. `splitValue c₁ κ X Y`: `c₁` times the sum of the squared plaquette curls of the fine field
   `X` plus `κ` times the sum over the coarse links of the squared distances of the coarse
   field `Y` from the wire of `X`; `splitGradient c₁ κ X₀ Y c`: half its derivative at `X₀`
   along `c`; `splitValue_add`: the value at `X₀ + c` is the value at `X₀`, twice the gradient
   term, and the value of `c` against the zero coarse field.
5. `splitValue_ge_lift_value`: if the split value against the zero coarse field is at least
   `m` times the squared norm at every fine field, and the square of the gradient term at a
   fine field `X₀` is at most `G2` times the squared norm at every fine field, then at every
   fine field `X`, for `0 ≤ E`, `2 E < m`:

       splitValue X₀ Y - G2 / (m - 2 E) - 2 E |X₀|² ≤ splitValue X Y - E |X|².

## The row

The joint midpoint inequality of the regional chart potential in the form of the wire (root
2368) with the linear forms near the unit (root 2367) bounds the defect of the chart density
at a pair of points of the box from below by the split value at the half difference `X` of
the pair and the coarse displacement `Y`, less errors proportional to `|X|²` and `|Y|²`.
The half difference is any field of the box. Statement 5 replaces it by a field of one's
choice: the defect is at least the value at ANY lift `X₀` of the coarse displacement, less
the square of the gradient term at the lift over the coercivity. At a lift that is smooth
the gradient term is the pairing of its curl of the curl with the fine field, of the second
order in the momentum, and the value keeps the coefficient `c₁` of the fine weight.

## The constants at the values the hypotheses force

With the coercivity `m = min (c₁ / 65900) (κ / 256)` of the pair of forms on the fields off
the tree, `c₁` of the order of the coupling and `κ` of the order of the sharpness `a`: for a
lift whose curl of the curl has the squared norm `g₂` the loss is `c₁² g₂ / (m - 2 E)`, of
the order `256 c₁² g₂ / a` against the value `c₁ q`, `q` the squared norm of the curl. For a
plane wave of the momentum `k` the ratio `g₂ / q` is of the order `k²`: the relative loss is
of the order `256 c₁ k² / a`.

## The controls

`X = X₀`: `c = 0`, and the statement reads `- G2 / (m - 2 E) - 2 E |X₀|² ≤ - E |X₀|²`. With
`E = 0` and a minimiser `X₀` of the split value (gradient term zero at every `c`, `G2 = 0`):
the value at `X₀` is at most the value at every `X`.

## The field it works towards

The value of the stiffness of the first integrated slice on a family of smooth coarse
fields with the coefficient of the fine weight (the lower half of part (d1) of the rung
theorem, the plan of the seven statements, section 3), on the way to the fields `hrung`,
`hpos`, `hneg` of root 2215 at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`newton_scalar`; `sum_norm_add_sq`; `sum_norm_sub_sq`; `sum_norm_add_sq_le`;
`extendTreeZero_add`; `linPlaqCurl_add`; `linLongTwoStep_add`; `splitValue`; `splitGradient`;
`splitValue_add`; `splitValue_ge_lift_value`.

## The domain of the statements

Every real inner product space of values, every pair of lattices.
-/

set_option autoImplicit false

namespace Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D

noncomputable section

open scoped InnerProductSpace

/-! ## Section 1. The scalar bound -/

/-- **THE SCALAR BOUND.** If `VX = V0 + 2 g + Qc` with `m n ≤ Qc` and `g² ≤ G2 n`, and
    `Xn ≤ 2 X0n + 2 n`, then for `0 ≤ E`, `2 E < m`:
    `V0 - G2 / (m - 2 E) - 2 E X0n ≤ VX - E Xn`. -/
theorem newton_scalar {V0 VX g Qc n m G2 Em X0n Xn : ℝ} (hid : VX = V0 + 2 * g + Qc)
    (hco : m * n ≤ Qc) (hg : g ^ 2 ≤ G2 * n) (hG2 : 0 ≤ G2) (hn : 0 ≤ n)
    (hX : Xn ≤ 2 * X0n + 2 * n) (hE0 : 0 ≤ Em) (hEm : 2 * Em < m) :
    V0 - G2 / (m - 2 * Em) - 2 * Em * X0n ≤ VX - Em * Xn := by
  have hm' : 0 < m - 2 * Em := by linarith only [hEm]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = G2 / (m - 2 * Em) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg hG2 hm'.le
  have htm : t * (m - 2 * Em) = G2 := by
    rw [ht]
    exact div_mul_cancel₀ G2 hm'.ne'
  have hs0 : 0 ≤ t + (m - 2 * Em) * n := add_nonneg ht0 (mul_nonneg hm'.le hn)
  rw [← htm] at hg
  have h1 : (2 * g) ^ 2 ≤ (t + (m - 2 * Em) * n) ^ 2 := by
    nlinarith only [hg, sq_nonneg (t - (m - 2 * Em) * n)]
  have h2 := abs_le_of_sq_le_sq' h1 hs0
  have h3 := mul_le_mul_of_nonneg_left hX hE0
  rw [← ht]
  linarith only [hid, hco, h2.1, h3]

/-! ## Section 2. Sums of squared norms of sums and of differences -/

/-- The sum of the squared norms of sums. -/
theorem sum_norm_add_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : ι → E) :
    ∑ i, ‖u i + v i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 + 2 * ∑ i, ⟪u i, v i⟫_ℝ + ∑ i, ‖v i‖ ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real (u i) (v i)

/-- The sum of the squared norms of differences. -/
theorem sum_norm_sub_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : ι → E) :
    ∑ i, ‖u i - v i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 - 2 * ∑ i, ⟪u i, v i⟫_ℝ + ∑ i, ‖v i‖ ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (u i) (v i)

/-- The sum of the squared norms of sums is at most twice the two sums. -/
theorem sum_norm_add_sq_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (u v : ι → E) :
    ∑ i, ‖u i + v i‖ ^ 2 ≤ 2 * ∑ i, ‖u i‖ ^ 2 + 2 * ∑ i, ‖v i‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := norm_add_le (u i) (v i)
  have h2 := norm_nonneg (u i + v i)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
    mul_nonneg (sub_nonneg.mpr h1) h2, sq_nonneg (‖u i‖ - ‖v i‖)]

/-! ## Section 3. The linear maps of the lattice -/

/-- The extension by zero on the tree links is additive. -/
theorem extendTreeZero_add {E : Type*} [AddZeroClass E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (X₁ X₂ : NonTreeLink4D Nc Nf → E) :
    extendTreeZero (X₁ + X₂) = extendTreeZero X₁ + extendTreeZero X₂ := by
  funext e
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [Pi.add_apply, extendTreeZero_mem_tree _ he, add_zero]
  · unfold extendTreeZero; simp only [Pi.add_apply, dite_eq_left he]

/-- The plaquette curl is additive. -/
theorem linPlaqCurl_add {E : Type*} [AddCommGroup E]
    {N : Fin 4 → ℕ} (A₁ A₂ : Link4D N → E) (p : Plaquette4D N) :
    linPlaqCurl (A₁ + A₂) p = linPlaqCurl A₁ p + linPlaqCurl A₂ p := by
  rcases p with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
  unfold linPlaqCurl
  dsimp
  abel

/-- The sum of the two links of a wire is additive. -/
theorem linLongTwoStep_add {E : Type*} [AddCommGroup E] {Nf : Fin 4 → ℕ}
    (A₁ A₂ : Link4D Nf → E) (z : Site4D Nf) (μ : Fin 4) :
    linLongTwoStep (A₁ + A₂) z μ = linLongTwoStep A₁ z μ + linLongTwoStep A₂ z μ := by
  unfold linLongTwoStep
  simp only [Pi.add_apply]
  abel

/-! ## Section 4. The value of the split form and its expansion at a lift -/

/-- **THE VALUE OF THE SPLIT FORM** at a fine field `X` of the links off the tree and a coarse
    field `Y`: `c₁` times the sum of the squared plaquette curls of `X` plus `κ` times the sum
    over the coarse links of the squared distances of `Y` from the wire of `X`. -/
def splitValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (c₁ κ : ℝ)
    (X : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) : ℝ :=
  c₁ * ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X) p‖ ^ 2 +
    κ * ∑ ℓ : Link4D Nc,
      ‖Y ℓ - linLongTwoStep (extendTreeZero X) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2

/-- **THE GRADIENT TERM OF THE SPLIT FORM** at a fine field `X₀` and a coarse field `Y`,
    along a fine field `c`: half the derivative of `splitValue` at `X₀` along `c`. -/
def splitGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (c₁ κ : ℝ)
    (X₀ : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) (c : NonTreeLink4D Nc Nf → E) : ℝ :=
  c₁ * ∑ p : Plaquette4D Nf,
      ⟪linPlaqCurl (extendTreeZero X₀) p, linPlaqCurl (extendTreeZero c) p⟫_ℝ -
    κ * ∑ ℓ : Link4D Nc,
      ⟪Y ℓ - linLongTwoStep (extendTreeZero X₀) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2,
        linLongTwoStep (extendTreeZero c) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2⟫_ℝ

/-- The split value at a sum of two fine fields: the value at the first, twice the gradient
    term, and the value of the second against the zero coarse field. -/
theorem splitValue_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (c₁ κ : ℝ)
    (X₀ c : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E) :
    splitValue c₁ κ (X₀ + c) Y =
      splitValue c₁ κ X₀ Y + 2 * splitGradient c₁ κ X₀ Y c + splitValue c₁ κ c 0 := by
  have hP : (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero (X₀ + c)) p‖ ^ 2) =
      (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X₀) p‖ ^ 2) +
        2 * (∑ p : Plaquette4D Nf, ⟪linPlaqCurl (extendTreeZero X₀) p,
          linPlaqCurl (extendTreeZero c) p⟫_ℝ) +
        ∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero c) p‖ ^ 2 := by
    refine Eq.trans ?_
      (sum_norm_add_sq (fun p : Plaquette4D Nf ↦ linPlaqCurl (extendTreeZero X₀) p)
        (fun p : Plaquette4D Nf ↦ linPlaqCurl (extendTreeZero c) p))
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [extendTreeZero_add, linPlaqCurl_add]
  have hW : (∑ ℓ : Link4D Nc, ‖Y ℓ - linLongTwoStep (extendTreeZero (X₀ + c))
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) =
      (∑ ℓ : Link4D Nc, ‖Y ℓ - linLongTwoStep (extendTreeZero X₀)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) -
        2 * (∑ ℓ : Link4D Nc, ⟪Y ℓ - linLongTwoStep (extendTreeZero X₀)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2,
          linLongTwoStep (extendTreeZero c) (dblSite4D (Nf := Nf) ℓ.1) ℓ.2⟫_ℝ) +
        ∑ ℓ : Link4D Nc, ‖linLongTwoStep (extendTreeZero c)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 := by
    refine Eq.trans ?_
      (sum_norm_sub_sq (fun ℓ : Link4D Nc ↦ Y ℓ - linLongTwoStep (extendTreeZero X₀)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2)
        (fun ℓ : Link4D Nc ↦ linLongTwoStep (extendTreeZero c)
          (dblSite4D (Nf := Nf) ℓ.1) ℓ.2))
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [extendTreeZero_add, linLongTwoStep_add, sub_add_eq_sub_sub]
  have hZ : (∑ ℓ : Link4D Nc, ‖(0 : Link4D Nc → E) ℓ - linLongTwoStep (extendTreeZero c)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) =
      ∑ ℓ : Link4D Nc, ‖linLongTwoStep (extendTreeZero c)
        (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Pi.zero_apply, zero_sub, norm_neg]
  unfold splitValue splitGradient
  rw [hP, hW, hZ]
  ring

/-- **THE VALUE OF THE SPLIT FORM FROM BELOW BY THE VALUE AT ANY LIFT.** For fine fields `X`,
    `X₀` and a coarse field `Y`: if the split value against the zero coarse field is at least
    `m` times the squared norm at every fine field, and the square of the gradient term at
    `X₀` is at most `G2` times the squared norm at every fine field, then for `0 ≤ Em`,
    `2 Em < m`:

        splitValue X₀ Y - G2 / (m - 2 Em) - 2 Em |X₀|² ≤ splitValue X Y - Em |X|². -/
theorem splitValue_ge_lift_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {c₁ κ m G2 Em : ℝ}
    (X₀ X : NonTreeLink4D Nc Nf → E) (Y : Link4D Nc → E)
    (hco : ∀ c : NonTreeLink4D Nc Nf → E,
      m * (∑ w : NonTreeLink4D Nc Nf, ‖c w‖ ^ 2) ≤ splitValue c₁ κ c 0)
    (hg : ∀ c : NonTreeLink4D Nc Nf → E,
      splitGradient c₁ κ X₀ Y c ^ 2 ≤ G2 * ∑ w : NonTreeLink4D Nc Nf, ‖c w‖ ^ 2)
    (hG2 : 0 ≤ G2) (hE0 : 0 ≤ Em) (hEm : 2 * Em < m) :
    splitValue c₁ κ X₀ Y - G2 / (m - 2 * Em) -
        2 * Em * (∑ w : NonTreeLink4D Nc Nf, ‖X₀ w‖ ^ 2) ≤
      splitValue c₁ κ X Y - Em * ∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2 := by
  have hX : X = X₀ + (X - X₀) := (add_sub_cancel X₀ X).symm
  have hid : splitValue c₁ κ X Y = splitValue c₁ κ X₀ Y +
      2 * splitGradient c₁ κ X₀ Y (X - X₀) + splitValue c₁ κ (X - X₀) 0 := by
    conv_lhs => rw [hX]
    exact splitValue_add c₁ κ X₀ (X - X₀) Y
  have hn : 0 ≤ ∑ w : NonTreeLink4D Nc Nf, ‖(X - X₀) w‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hXn : (∑ w : NonTreeLink4D Nc Nf, ‖X w‖ ^ 2) ≤
      2 * (∑ w : NonTreeLink4D Nc Nf, ‖X₀ w‖ ^ 2) +
        2 * ∑ w : NonTreeLink4D Nc Nf, ‖(X - X₀) w‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (sum_norm_add_sq_le X₀ (X - X₀))
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Pi.sub_apply, add_sub_cancel]
  exact newton_scalar hid (hco (X - X₀)) (hg (X - X₀)) hG2 hn hXn hE0 hEm

end

end Aperanton.ValueOfTheSplitFormFromBelowByTheValueAtAnyLiftLessItsGradientTerm4D
