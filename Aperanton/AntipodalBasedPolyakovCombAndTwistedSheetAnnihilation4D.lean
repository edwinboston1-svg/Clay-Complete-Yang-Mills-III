/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D
import Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D

/-!
# Antipodal Based-Polyakov-Comb Two-Sheet Box, Root-826 Single-Sheet Gauge Conjugation,
  and Exact `(0, 1)`-Twisted Periodic Sheet Annihilation at Arbitrary Fixed Pin Strength
  (`Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D`, `APCT1`–`APCT3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §19
(`2026-12-07 00:45 EST`, `HEAD = d540730ea5`, backed by desk check `micro/poc14.out`), answering
Sections 2 and 8 (lines 45–52 and 167–174) of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` and Section 10 of
`STDLIB/build/aperanton/exothen2/unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`.

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED.**
`W = 0`: telescoping path-holonomy gauge covariance, product-Haar central-link multiplication
(`measurePreserving_link_mul`), torus translation invariance (`Peristrophe.shiftConfig`), and
hyperbolic-sine parity splitting. Zero proof holes, zero custom postulates, zero kernel-bypass
evaluators, zero direct `Mathlib.*` imports, and zero scratch imports.

## What this file proves

1. **`APCT1` (Root-826 Single-Sheet Gauge Conjugation & Center-Element Comb Independence at Any
   Fixed Pin Strength `β_pin : ℝ`):**
   - Defines closed axis-`1` winding holonomies `axis1PolyakovHolonomy U t x₂ x₃`, the `(x₂, x₃)`
     sheet comb transport `sheetCombTransport U t x₂ x₃` from `(t, 0, 0, 0)`, the based holonomy
     `basedAxis1Polyakov U t x₂ x₃`, and `combSheetWeight s β_pin t g U` for **every** fixed
     pin strength `β_pin : ℝ` (no `2 / L^2` choice is fixed);
   - Proves under **every** site gauge transformation `γ : Site4D N → G` (including a single-sheet
     gauge transformation supported on `{x | x 0 = t}`):
     `basedAxis1Polyakov (gaugeTransform4D γ U) t x₂ x₃ =
       h * basedAxis1Polyakov U t x₂ x₃ * h⁻¹`
     and `combSheetWeight s β_pin t g (gaugeTransform4D γ U) =
       combSheetWeight s β_pin t (h⁻¹ * g * h) U` where `h = γ (t, 0, 0, 0)` (conjugating `g`,
     never translating `g`, and fixing every `z_c ∈ Subgroup.center G`);
   - Proves that at every center element `z_c ∈ Subgroup.center G`, `combSheetWeight` reduces
     identically to the comb-independent plain Polyakov sheet
     `exp (β_pin * ∑ x₂, ∑ x₃, s (z_c⁻¹ * axis1PolyakovHolonomy U t x₂ x₃))`, and proves on
     `SU2Group` at `U = 1`, `β_pin ≠ 0` that `combSheetWeight s₀ β_pin t su2NegOne 1 ≠
     combSheetWeight s₀ β_pin t 1 1`.
2. **`APCT2` (Exact Passage to `Zt` in Plane `(0, 1)` — Twisted Antipodal Sheet Annihilation &
   Periodic Difference Identity at Every Fixed `β_pin : ℝ`):**
   - On any 4D torus with `N 0 = 4 * k` (`1 ≤ k`) and antipodal sheets `t_A = k`, `t_B = 3 * k`
     (distance `2 * k = N 0 / 2` along both arcs of the time circle), for any central involution
     `z₁ ∈ Subgroup.center G` (`z₁ * z₁ = 1`) with `s (z₁ * u) = - s u` (in particular
     `z₁ = su2NegOne` on `SU2Group`), proves via the half-circle central flip `halfArcField k z₁`
     composed with `shiftConfig (2 * k)` on `linkHaar4D G N` that for **every** `β : ℝ` and
     **every** fixed pin strength `β_pin : ℝ`:
     `combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) k (3 * k) 1 =
       combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) k (3 * k) z₁`
     (equivalently, `∫ U, twBoltzmann U * sinh(β_pin * Φ(k; U)) * sinh(β_pin * Φ(3*k; U)) = 0`);
   - Deduces the exact periodic passage identity
     `combTwoSheetZ G s β β_pin N k (3 * k) 1 - combTwoSheetZ G s β β_pin N k (3 * k) z₁ =
       2 * ∫ U, (wilsonBoltzmann4D s β U - twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U) *
         (sinh (β_pin * Φ(k; U)) * sinh (β_pin * Φ(3 * k; U))) ∂(linkHaar4D G N)`.
3. **`APCT3` (Degenerate `β_pin = 0` & `β = 0` Controls):**
   - At `β_pin = 0`: `combTwoSheetZ = wilsonPartition4D` and `combTwoSheetTwistedZ = Zt`;
   - At `β = 0` (`1 ≤ k`): `combTwoSheetZ G s 0 β_pin N k (3 * k) 1 =
     combTwoSheetZ G s 0 β_pin N k (3 * k) z₁` for every `β_pin : ℝ` (zero comb deficit at
     `β = 0`, proved by single-slice central flip at `t_B = 3 * k`).

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `DyadicTwistRatioStepLaw` is NOT proved for
  `SU2Group` at couplings of order one.
- Per `STAKES.md` §19.3 (`HANDOFF_TO_f0b73852.md` §11), as `β_pin → 0` the comb deficit tends to
  `0` (`APCT3`), not `1 - r`: at second order it measures the half-time (`2 * k = N 0 / 2`)
  Polyakov-sheet correlation `2 * β_pin ^ 2 * Z_+ * ⟨Φ(k) Φ(3 * k)⟩_+`, which stays `> 0` on
  `Circle` at weak coupling and whose passage to Root 822's full-time flux odds `u` is a square
  requiring an unproved transfer-matrix overlap lower bound. Accordingly this module does NOT
  bound `1 - r` or `periodicFluxOdds` from above by a comb stiffness.
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: `APCT1`: the comb object passes the test of
`PinnedSheetGaugeConstancyAndVanishingStiffness4D` by theorem: a gauge change conjugates the
pinned element and leaves a centre element alone. `APCT2`: exact identities on `linkHaar4D`: in
the twisted box the two antipodal sheets' odd parts are uncorrelated, and the comb deficit is
twice the plain integral of the product of the two sheets' hyperbolic sines, a correlation at
HALF the time. `APCT3`: the pin strength zero and the coupling zero. No bound of the twist
ratio or of the flux odds is proved; by its own statement the file is not an instrument of the
step law.
-/

set_option autoImplicit false

namespace Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D

noncomputable section

/-!
## Section 1 (`APCT1`): Comb-Transported Closed Polyakov Loops & Root-826 Single-Sheet Gauge Test
-/

/-- Explicit site constructor `(t, x₁, x₂, x₃)` on `Site4D N`. -/
def combSite {N : Fin 4 → ℕ} (t : ZMod (N 0)) (x₁ : ZMod (N 1))
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) : Site4D N
  | ⟨0, _⟩ => t
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-- Iterated unit shift along axis `μ`. -/
def iterShiftSite {N : Fin 4 → ℕ} (μ : Fin 4) : ℕ → Site4D N → Site4D N
  | 0, x => x
  | n + 1, x => shiftSite4D (iterShiftSite μ n x) μ

lemma iterShiftSite_self {N : Fin 4 → ℕ} (μ : Fin 4) (n : ℕ) (x : Site4D N) :
    iterShiftSite μ n x μ = x μ + (n : ZMod (N μ)) := by
  induction n with
  | zero => simp [iterShiftSite]
  | succ m ihm =>
    unfold iterShiftSite shiftSite4D
    rw [Function.update_self, ihm, Nat.cast_add, Nat.cast_one]
    ring

lemma iterShiftSite_of_ne {N : Fin 4 → ℕ} {μ ν : Fin 4} (hν : ν ≠ μ) (n : ℕ)
    (x : Site4D N) :
    iterShiftSite μ n x ν = x ν := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    unfold iterShiftSite shiftSite4D
    rw [Function.update_of_ne hν, ihm]

/-- Ordered path holonomy of length `n` along axis `μ` starting at `x`. -/
def axisPathHolonomy {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (μ : Fin 4) : ℕ → Site4D N → G
  | 0, _ => 1
  | n + 1, x => axisPathHolonomy U μ n x * U (iterShiftSite μ n x, μ)

lemma axisPathHolonomy_gaugeTransform4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (γ : Site4D N → G) (U : Link4D N → G) (μ : Fin 4) (n : ℕ) (x : Site4D N) :
    axisPathHolonomy (gaugeTransform4D γ U) μ n x =
      γ x * axisPathHolonomy U μ n x * (γ (iterShiftSite μ n x))⁻¹ := by
  induction n with
  | zero =>
    simp [axisPathHolonomy, iterShiftSite]
  | succ m ihm =>
    simp only [axisPathHolonomy]
    rw [ihm]
    unfold gaugeTransform4D
    dsimp only
    change (γ x * axisPathHolonomy U μ m x * (γ (iterShiftSite μ m x))⁻¹) *
        (γ (iterShiftSite μ m x) * U (iterShiftSite μ m x, μ) *
          (γ (iterShiftSite μ (m + 1) x))⁻¹) = _
    group

/-- Closed Polyakov loop winding axis `1` once from `(t, 0, x₂, x₃)` back to `(t, 0, x₂, x₃)`. -/
def axis1PolyakovHolonomy {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (t : ZMod (N 0)) (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) : G :=
  axisPathHolonomy U 1 (N 1) (combSite t 0 x₂ x₃)

/-- Comb parallel transport on slice `t` from `(t, 0, 0, 0)` along axis `2` then axis `3` to
    `(t, 0, x₂, x₃)`. -/
def sheetCombTransport {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G) (t : ZMod (N 0)) (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) : G :=
  axisPathHolonomy U 2 (ZMod.val x₂) (combSite t 0 0 0) *
    axisPathHolonomy U 3 (ZMod.val x₃) (combSite t 0 x₂ 0)

/-- Closed axis-`1` Polyakov loop transported along the slice-`t` comb to basepoint
    `(t, 0, 0, 0)`. -/
def basedAxis1Polyakov {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → G) (t : ZMod (N 0)) (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) : G :=
  sheetCombTransport U t x₂ x₃ * axis1PolyakovHolonomy U t x₂ x₃ *
    (sheetCombTransport U t x₂ x₃)⁻¹

/-- Plain (comb-free) sum of axis-`1` Polyakov traces `Φ(t; U) = ∑_{x₂, x₃} s(P₁(U; t, x₂, x₃))`
    on time slice `t`. -/
def plainPolyakovSheetSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (t : ZMod (N 0)) (U : Link4D N → G) : ℝ :=
  ∑ x₂ : ZMod (N 2), ∑ x₃ : ZMod (N 3), s (axis1PolyakovHolonomy U t x₂ x₃)

/-- Based-Polyakov-comb pin weight on slice `t` at element `g : G` and arbitrary fixed pin
    strength `β_pin : ℝ`. -/
def combSheetWeight {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β_pin : ℝ) (t : ZMod (N 0)) (g : G) (U : Link4D N → G) : ℝ :=
  Real.exp (β_pin * ∑ x₂ : ZMod (N 2), ∑ x₃ : ZMod (N 3),
    s (g⁻¹ * basedAxis1Polyakov U t x₂ x₃))

private lemma iterShiftSite_axis1_full {N : Fin 4 → ℕ} (t : ZMod (N 0))
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) :
    iterShiftSite 1 (N 1) (combSite t 0 x₂ x₃) = combSite t 0 x₂ x₃ := by
  ext ν
  by_cases hν : ν = 1
  · subst hν
    rw [iterShiftSite_self]
    simp [combSite, CharP.cast_eq_zero]
  · exact iterShiftSite_of_ne hν (N 1) _

private lemma iterShiftSite_comb2 {N : Fin 4 → ℕ} [NeZero (N 2)] (t : ZMod (N 0))
    (x₂ : ZMod (N 2)) :
    iterShiftSite 2 (ZMod.val x₂) (combSite (N := N) t 0 0 0) = combSite t 0 x₂ 0 := by
  ext ν
  by_cases hν : ν = 2
  · subst hν
    rw [iterShiftSite_self]
    simp [combSite]
  · rw [iterShiftSite_of_ne hν]
    fin_cases ν <;> first | contradiction | rfl

private lemma iterShiftSite_comb3 {N : Fin 4 → ℕ} [NeZero (N 3)] (t : ZMod (N 0))
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) :
    iterShiftSite 3 (ZMod.val x₃) (combSite (N := N) t 0 x₂ 0) = combSite t 0 x₂ x₃ := by
  ext ν
  by_cases hν : ν = 3
  · subst hν
    rw [iterShiftSite_self]
    simp [combSite]
  · rw [iterShiftSite_of_ne hν]
    fin_cases ν <;> first | contradiction | rfl

/-- **`APCT1a` (`basedAxis1Polyakov_and_combSheetWeight_gaugeTransform4D`):**
    Root-826 single-sheet gauge test: under **any** site gauge transformation `γ : Site4D N → G`
    (even one supported on `{x | x 0 = t}`), every `basedAxis1Polyakov` on slice `t` conjugates
    simultaneously by `h = γ (t, 0, 0, 0)`, so `combSheetWeight` conjugates `g ↦ h⁻¹ * g * h`
    (never translating `g`!). -/
theorem basedAxis1Polyakov_and_combSheetWeight_gaugeTransform4D
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β_pin : ℝ) (t : ZMod (N 0)) (g : G) (γ : Site4D N → G) (U : Link4D N → G) :
    (∀ (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)),
      basedAxis1Polyakov (gaugeTransform4D γ U) t x₂ x₃ =
        γ (combSite t 0 0 0) * basedAxis1Polyakov U t x₂ x₃ *
          (γ (combSite t 0 0 0))⁻¹) ∧
    combSheetWeight s β_pin t g (gaugeTransform4D γ U) =
      combSheetWeight s β_pin t
        ((γ (combSite t 0 0 0))⁻¹ * g * γ (combSite t 0 0 0)) U := by
  have hbase : ∀ (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)),
      basedAxis1Polyakov (gaugeTransform4D γ U) t x₂ x₃ =
        γ (combSite t 0 0 0) * basedAxis1Polyakov U t x₂ x₃ *
          (γ (combSite t 0 0 0))⁻¹ := fun x₂ x₃ ↦ by
    have hP : axis1PolyakovHolonomy (gaugeTransform4D γ U) t x₂ x₃ =
        γ (combSite t 0 x₂ x₃) * axis1PolyakovHolonomy U t x₂ x₃ *
          (γ (combSite t 0 x₂ x₃))⁻¹ := by
      unfold axis1PolyakovHolonomy
      rw [axisPathHolonomy_gaugeTransform4D, iterShiftSite_axis1_full]
    have hΓ : sheetCombTransport (gaugeTransform4D γ U) t x₂ x₃ =
        γ (combSite t 0 0 0) * sheetCombTransport U t x₂ x₃ *
          (γ (combSite t 0 x₂ x₃))⁻¹ := by
      unfold sheetCombTransport
      rw [axisPathHolonomy_gaugeTransform4D, axisPathHolonomy_gaugeTransform4D,
        iterShiftSite_comb2, iterShiftSite_comb3]
      group
    unfold basedAxis1Polyakov
    rw [hΓ, hP]
    group
  refine ⟨hbase, ?_⟩
  unfold combSheetWeight
  congr 2
  refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
  rw [hbase x₂ x₃]
  set h := γ (combSite t 0 0 0)
  set B := basedAxis1Polyakov U t x₂ x₃
  have hgrp : h⁻¹ * (g⁻¹ * (h * B * h⁻¹)) * (h⁻¹)⁻¹ = (h⁻¹ * g * h)⁻¹ * B := by group
  rw [← hs_conj h⁻¹ (g⁻¹ * (h * B * h⁻¹)), hgrp]

private lemma combSheetWeight_center_eq_plain
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β_pin : ℝ) (t : ZMod (N 0)) {z_c : G} (hz : z_c ∈ Subgroup.center G)
    (U : Link4D N → G) :
    combSheetWeight s β_pin t z_c U =
      Real.exp (β_pin * ∑ x₂ : ZMod (N 2), ∑ x₃ : ZMod (N 3),
        s (z_c⁻¹ * axis1PolyakovHolonomy U t x₂ x₃)) := by
  unfold combSheetWeight basedAxis1Polyakov
  congr 2
  refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
  set Γ := sheetCombTransport U t x₂ x₃
  set P := axis1PolyakovHolonomy U t x₂ x₃
  have hcomm : z_c⁻¹ * Γ = Γ * z_c⁻¹ :=
    (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hz) Γ).symm
  have hrew : z_c⁻¹ * (Γ * P * Γ⁻¹) = Γ * (z_c⁻¹ * P) * Γ⁻¹ := by
    calc z_c⁻¹ * (Γ * P * Γ⁻¹) = (z_c⁻¹ * Γ) * P * Γ⁻¹ := by group
      _ = (Γ * z_c⁻¹) * P * Γ⁻¹ := by rw [hcomm]
      _ = Γ * (z_c⁻¹ * P) * Γ⁻¹ := by group
  rw [hrew, hs_conj Γ (z_c⁻¹ * P)]

/-- **`APCT1b` (`combSheetWeight_center_eq_plain_and_su2_nonconstant`):**
    1. At any center element `z_c ∈ Subgroup.center G`, `combSheetWeight` equals the comb-free
       plain Polyakov sheet `exp (β_pin * ∑_{x₂, x₃} s (z_c⁻¹ * P₁(U; t, x₂, x₃)))` (and when
       `z_c = 1` or `z_c * z_c = 1 ∧ ∀ u, s (z_c * u) = - s u`, equals `exp (± β_pin * Φ(t; U))`);
    2. On `SU2Group`, `combSheetWeight` is **non-constant** in `g`: at `U = 1` and any `β_pin ≠ 0`,
       `combSheetWeight s₀ β_pin t su2NegOne (fun _ ↦ 1) ≠
       combSheetWeight s₀ β_pin t 1 (fun _ ↦ 1)`. -/
theorem combSheetWeight_center_eq_plain_and_su2_nonconstant
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) :
    (∀ {G : Type} [Group G] {s : G → ℝ}
      (_hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
      (β_pin : ℝ) {z_c : G} (_hz : z_c ∈ Subgroup.center G) (U : Link4D N → G),
      combSheetWeight s β_pin t z_c U =
        Real.exp (β_pin * ∑ x₂ : ZMod (N 2), ∑ x₃ : ZMod (N 3),
          s (z_c⁻¹ * axis1PolyakovHolonomy U t x₂ x₃))) ∧
    (∀ {β_pin : ℝ}, β_pin ≠ 0 →
      combSheetWeight (charPlaq SU2Group su2FundRep) β_pin t su2NegOne (fun _ : Link4D N ↦ 1) ≠
        combSheetWeight (charPlaq SU2Group su2FundRep) β_pin t 1 (fun _ : Link4D N ↦ 1)) := by
  refine ⟨fun {G} _ {s} hs_conj β_pin {z_c} hz U ↦
      combSheetWeight_center_eq_plain hs_conj β_pin t hz U,
    fun {β_pin} hβ_ne h_eq ↦ ?_⟩
  have hpath1 : ∀ n : ℕ, ∀ x : Site4D N,
      axisPathHolonomy (fun _ : Link4D N ↦ (1 : SU2Group)) 1 n x = 1 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ihm => intro x; simp [axisPathHolonomy, ihm x]
  have hP1 : ∀ (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)),
      axis1PolyakovHolonomy (fun _ : Link4D N ↦ (1 : SU2Group)) t x₂ x₃ = 1 :=
    fun x₂ x₃ ↦ hpath1 (N 1) (combSite t 0 x₂ x₃)
  have hs_conj := charPlaq_conj SU2Group su2FundRep
  have hw_neg := combSheetWeight_center_eq_plain hs_conj β_pin t su2NegOne_mem_center
    (fun _ : Link4D N ↦ (1 : SU2Group))
  have hw_one := combSheetWeight_center_eq_plain hs_conj β_pin t (Subgroup.one_mem _)
    (fun _ : Link4D N ↦ (1 : SU2Group))
  rw [hw_neg, hw_one] at h_eq
  have harg := Real.exp_injective h_eq
  have hs_neg : charPlaq SU2Group su2FundRep (su2NegOne⁻¹ * 1) = -2 := by
    have hinv : su2NegOne⁻¹ * (1 : SU2Group) = su2NegOne * 1 := by
      rw [mul_one, mul_one, inv_eq_iff_mul_eq_one]
      exact su2NegOne_mul_self
    rw [hinv, charPlaq_negOne_mul, charPlaq_one]
  simp only [hP1, inv_one, one_mul, hs_neg, charPlaq_one, Finset.sum_const, nsmul_eq_mul] at harg
  have hc2 : (0 : ℝ) < (Finset.univ : Finset (ZMod (N 2))).card := by
    rw [Finset.card_univ, ZMod.card]; exact Nat.cast_pos.mpr (NeZero.pos (N 2))
  have hc3 : (0 : ℝ) < (Finset.univ : Finset (ZMod (N 3))).card := by
    rw [Finset.card_univ, ZMod.card]; exact Nat.cast_pos.mpr (NeZero.pos (N 3))
  have harea : (0 : ℝ) < ((Finset.univ : Finset (ZMod (N 2))).card : ℝ) *
      ((Finset.univ : Finset (ZMod (N 3))).card : ℝ) := mul_pos hc2 hc3
  have hzero : β_pin * (((Finset.univ : Finset (ZMod (N 2))).card : ℝ) *
      (((Finset.univ : Finset (ZMod (N 3))).card : ℝ) * 2)) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hβ0 | hrest
  · exact hβ_ne hβ0
  · linarith [hrest, mul_pos harea two_pos]


/-!
## Section 2 (`APCT2`): Exact Passage to `Zt` — `(0, 1)`-Twisted Antipodal Sheet Annihilation
-/

/-- Pure `(0, 1)`-plane twist vector `μ ↦ if μ = 1 then z₁ else 1`. -/
def zAxis1 {G : Type*} [One G] (z₁ : G) : Fin 4 → G :=
  fun μ ↦ if μ = 1 then z₁ else 1

/-- Untwisted two-sheet based-Polyakov-comb partition function at arbitrary fixed pin strength
    `β_pin : ℝ`. -/
def combTwoSheetZ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (t_A t_B : ZMod (N 0)) (g : G) : ℝ :=
  ∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
    combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B g U ∂(linkHaar4D G N)

/-- `(0, 1)`-twisted two-sheet based-Polyakov-comb partition function at arbitrary fixed pin
    strength `β_pin : ℝ`. -/
def combTwoSheetTwistedZ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) (t_A t_B : ZMod (N 0)) (g : G) : ℝ :=
  ∫ U : Link4D N → G, twBoltzmann s β (timeTwist 0 z) U *
    combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B g U ∂(linkHaar4D G N)

private lemma continuous_axisPathHolonomy (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} (μ : Fin 4) (n : ℕ) (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ axisPathHolonomy U μ n x) := by
  induction n with
  | zero => exact continuous_const
  | succ m ihm =>
    unfold axisPathHolonomy
    exact ihm.mul (continuous_apply (iterShiftSite μ m x, μ))

private lemma continuous_combSheetWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β_pin : ℝ) (t : ZMod (N 0)) (g : G) :
    Continuous (combSheetWeight (N := N) s β_pin t g) := by
  unfold combSheetWeight basedAxis1Polyakov sheetCombTransport axis1PolyakovHolonomy
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finsetSum Finset.univ fun x₂ _ ↦
    continuous_finsetSum Finset.univ fun x₃ _ ↦ ?_
  have hΓ := (continuous_axisPathHolonomy G 2 (ZMod.val x₂) (combSite t 0 0 0)).mul
    (continuous_axisPathHolonomy G 3 (ZMod.val x₃) (combSite t 0 x₂ 0))
  have hP := continuous_axisPathHolonomy G 1 (N 1) (combSite t 0 x₂ x₃)
  exact hs.comp (continuous_const.mul ((hΓ.mul hP).mul hΓ.inv))

/-- Central link field multiplying `(x, 1)` at `x 1 = 0` by `z₁` on a predicate `P (x 0)`. -/
private def predAxis1Field {G : Type*} [One G] {N : Fin 4 → ℕ}
    (P : ZMod (N 0) → Prop) [DecidablePred P] (z₁ : G) (e : Link4D N) : G :=
  if e.2 = 1 ∧ P (e.1 0) ∧ e.1 1 = 0 then z₁ else 1

private lemma predAxis1Field_mem_center {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (P : ZMod (N 0) → Prop) [DecidablePred P] {z₁ : G} (hz₁ : z₁ ∈ Subgroup.center G)
    (e : Link4D N) : predAxis1Field P z₁ e ∈ Subgroup.center G := by
  unfold predAxis1Field
  split_ifs
  · exact hz₁
  · exact Subgroup.one_mem _

private lemma axis1PolyakovHolonomy_predAxis1Field_mul {G : Type*} [Group G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (P : ZMod (N 0) → Prop) [DecidablePred P] (z₁ : G)
    (U : Link4D N → G) (t : ZMod (N 0)) (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) :
    axis1PolyakovHolonomy (predAxis1Field P z₁ * U) t x₂ x₃ =
      (if P t then z₁ else 1) * axis1PolyakovHolonomy U t x₂ x₃ := by
  have hstep : ∀ n : ℕ, 1 ≤ n → n ≤ N 1 →
      axisPathHolonomy (predAxis1Field P z₁ * U) 1 n (combSite t 0 x₂ x₃) =
        (if P t then z₁ else 1) * axisPathHolonomy U 1 n (combSite t 0 x₂ x₃) := by
    intro n hn1 hnN
    induction n with
    | zero => omega
    | succ m ihm =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [axisPathHolonomy, one_mul, iterShiftSite, Pi.mul_apply]
        congr 1
        unfold predAxis1Field
        simp [combSite]
      · unfold axisPathHolonomy
        rw [ihm hm_pos (Nat.le_of_succ_le hnN), Pi.mul_apply]
        have hm_ne0 : iterShiftSite 1 m (combSite t 0 x₂ x₃) 1 ≠ 0 := by
          rw [iterShiftSite_self]
          simp only [combSite, zero_add]
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff m (N 1)).mp h0
          have hle := Nat.le_of_dvd hm_pos hdvd
          omega
        have hfield1 : predAxis1Field P z₁
            (iterShiftSite 1 m (combSite t 0 x₂ x₃), 1) = 1 := by
          unfold predAxis1Field
          exact ite_false_of (fun hc ↦ hm_ne0 hc.2.2) _ _
        rw [hfield1, one_mul, mul_assoc]
  exact hstep (N 1) (NeZero.pos (N 1)) le_rfl

private lemma plaquetteHolonomy4D_predAxis1Field {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (P : ZMod (N 0) → Prop) [DecidablePred P] (z₁ : G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (predAxis1Field (N := N) P z₁) p =
      if p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 1 = 0 then
        (if P (p.1 0 + 1) then z₁ else 1) * (if P (p.1 0) then z₁ else 1)⁻¹
      else 1 := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hab' : a < b := hab
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1
      have h1 : predAxis1Field P z₁ ((x, 0) : Link4D N) = 1 := by
        unfold predAxis1Field; simp
      have h3 : predAxis1Field P z₁ ((shiftSite4D x 1, 0) : Link4D N) = 1 := by
        unfold predAxis1Field; simp
      have hs0 : (shiftSite4D x 0) 0 = x 0 + 1 := by simp [shiftSite4D]
      have hs1 : (shiftSite4D x 0) 1 = x 1 := by
        unfold shiftSite4D; exact Function.update_of_ne (by decide) _ _
      by_cases hx1 : x 1 = 0
      · have h2 : predAxis1Field P z₁ ((shiftSite4D x 0, 1) : Link4D N) =
            if P (x 0 + 1) then z₁ else 1 := by
          unfold predAxis1Field; simp [hs0, hs1, hx1]
        have h4 : predAxis1Field P z₁ ((x, 1) : Link4D N) =
            if P (x 0) then z₁ else 1 := by
          unfold predAxis1Field; simp [hx1]
        simp only [plaquetteHolonomy4D, h1, h2, h3, h4, hx1, and_self, ↓reduceIte,
          one_mul, mul_one, inv_one]
      · have h2 : predAxis1Field P z₁ ((shiftSite4D x 0, 1) : Link4D N) = 1 := by
          unfold predAxis1Field; simp [hs1, hx1]
        have h4 : predAxis1Field P z₁ ((x, 1) : Link4D N) = 1 := by
          unfold predAxis1Field; simp [hx1]
        simp [plaquetteHolonomy4D, h1, h2, h3, h4, hx1]
    · have h1 : predAxis1Field P z₁ ((x, 0) : Link4D N) = 1 := by
        unfold predAxis1Field; simp
      have h2 : predAxis1Field P z₁ ((shiftSite4D x 0, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      have h3 : predAxis1Field P z₁ ((shiftSite4D x b, 0) : Link4D N) = 1 := by
        unfold predAxis1Field; simp
      have h4 : predAxis1Field P z₁ ((x, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      simp [plaquetteHolonomy4D, h1, h2, h3, h4, hb1]
  · by_cases ha1 : a = 1
    · subst ha1
      have hb1 : b ≠ 1 := (ne_of_lt hab').symm
      have hb0 : b ≠ 0 := by
        intro h0; subst h0; exact absurd hab' (by decide)
      have h2 : predAxis1Field P z₁ ((shiftSite4D x 1, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      have h4 : predAxis1Field P z₁ ((x, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      have hsb0 : (shiftSite4D x b) 0 = x 0 := by
        unfold shiftSite4D; exact Function.update_of_ne hb0.symm _ _
      have hsb1 : (shiftSite4D x b) 1 = x 1 := by
        unfold shiftSite4D; exact Function.update_of_ne hb1.symm _ _
      have h3_eq : predAxis1Field P z₁ ((shiftSite4D x b, 1) : Link4D N) =
          predAxis1Field P z₁ ((x, 1) : Link4D N) := by
        unfold predAxis1Field; simp [hsb0, hsb1]
      simp [plaquetteHolonomy4D, h2, h4, h3_eq]
    · have hb1 : b ≠ 1 := by
        intro h1; subst h1
        have hlt : a.val < 1 := hab'
        have hne : a.val ≠ 0 := fun h0 ↦ ha0 (Fin.ext h0)
        omega
      have h1 : predAxis1Field P z₁ ((x, a) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [ha1]
      have h2 : predAxis1Field P z₁ ((shiftSite4D x a, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      have h3 : predAxis1Field P z₁ ((shiftSite4D x b, a) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [ha1]
      have h4 : predAxis1Field P z₁ ((x, b) : Link4D N) = 1 := by
        unfold predAxis1Field; simp [hb1]
      simp [plaquetteHolonomy4D, h1, h2, h3, h4, ha0]

private def isHalfArc (k : ℕ) {n₀ : ℕ} (t : ZMod n₀) : Prop :=
  1 ≤ ZMod.val t ∧ ZMod.val t ≤ 2 * k

private instance instDecidableIsHalfArc (k : ℕ) {n₀ : ℕ} :
    DecidablePred (isHalfArc k (n₀ := n₀)) :=
  fun t ↦ inferInstanceAs (Decidable (1 ≤ ZMod.val t ∧ ZMod.val t ≤ 2 * k))

private def timeShiftVec {N : Fin 4 → ℕ} (Δt : ZMod (N 0)) : Site4D N :=
  Function.update 0 0 Δt

private lemma shiftConfig_time_combSheetWeight {G : Type*} [Group G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β_pin : ℝ) {z_c : G} (hz_c : z_c ∈ Subgroup.center G)
    (Δt t : ZMod (N 0)) (U : Link4D N → G) :
    combSheetWeight s β_pin t z_c (shiftConfig (timeShiftVec Δt) U) =
      combSheetWeight s β_pin (t - Δt) z_c U := by
  rw [combSheetWeight_center_eq_plain hs_conj β_pin t hz_c,
    combSheetWeight_center_eq_plain hs_conj β_pin (t - Δt) hz_c]
  congr 2
  refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
  congr 2
  set v : Site4D N := timeShiftVec Δt
  have hpath : ∀ n : ℕ,
      axisPathHolonomy (shiftConfig v U) 1 n (combSite t 0 x₂ x₃) =
        axisPathHolonomy U 1 n (combSite (t - Δt) 0 x₂ x₃) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      unfold axisPathHolonomy
      rw [ihm]
      congr 1
      have hsite : iterShiftSite 1 m (combSite t 0 x₂ x₃) =
          iterShiftSite 1 m (combSite (t - Δt) 0 x₂ x₃) + v := by
        ext ν
        rw [Pi.add_apply]
        by_cases hν1 : ν = 1
        · subst hν1
          rw [iterShiftSite_self, iterShiftSite_self]
          have hv1 : v 1 = 0 := by
            unfold v timeShiftVec; rw [Function.update_of_ne (by decide)]; rfl
          rw [hv1, add_zero]
          rfl
        · rw [iterShiftSite_of_ne hν1, iterShiftSite_of_ne hν1]
          by_cases hν0 : ν = 0
          · subst hν0
            have hv0 : v 0 = Δt := by
              unfold v timeShiftVec; exact Function.update_self 0 Δt (0 : Site4D N)
            simp [combSite, hv0]
          · have hvν : v ν = 0 := by
              unfold v timeShiftVec; rw [Function.update_of_ne hν0]; rfl
            rw [hvν, add_zero]
            fin_cases ν <;> first | contradiction | rfl
      rw [hsite]
      exact shiftConfig_apply (G := G) v U _ 1
  exact hpath (N 1)

/-- **`APCT2a` (`combTwoSheetTwistedZ_one_eq_center_involution`):**
    On any 4D torus with `N 0 = 4 * k` (`1 ≤ k`) and antipodal sheets `t_A = k` and
    `t_B = 3 * k`, for any central involution `z₁ ∈ Subgroup.center G` (`z₁ * z₁ = 1`) with
    `s (z₁ * u) = - s u`, the `(0, 1)`-twisted periodic comb partition function satisfies
    `combTwoSheetTwistedZ ... 1 = combTwoSheetTwistedZ ... z₁` identically at **every**
    coupling `β : ℝ` and **every** fixed pin strength `β_pin : ℝ`. -/
theorem combTwoSheetTwistedZ_one_eq_center_involution
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ} (hN0 : N 0 = 4 * k) (hk : 1 ≤ k)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {z₁ : G} (hz₁ : z₁ ∈ Subgroup.center G) (hz₁_sq : z₁ * z₁ = 1)
    (β β_pin : ℝ) :
    let t_A : ZMod (N 0) := (k : ZMod (N 0))
    let t_B : ZMod (N 0) := ((3 * k : ℕ) : ZMod (N 0))
    combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B 1 =
      combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B z₁ := by
  intro t_A t_B
  have hz₁_inv : z₁⁻¹ = z₁ := inv_eq_iff_mul_eq_one.mpr hz₁_sq
  set m : Link4D N → G := predAxis1Field (isHalfArc k) z₁
  have hm_c : ∀ e, m e ∈ Subgroup.center G := predAxis1Field_mem_center (isHalfArc k) hz₁
  have htA_val : ZMod.val t_A = k := by
    dsimp only [t_A]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have htB_val : ZMod.val t_B = 3 * k := by
    dsimp only [t_B]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have htA_in : isHalfArc k t_A := by
    unfold isHalfArc; rw [htA_val]; omega
  have htB_out : ¬ isHalfArc k t_B := by
    unfold isHalfArc; rw [htB_val]; omega
  have hW_A : ∀ U : Link4D N → G,
      combSheetWeight s β_pin t_A 1 (m * U) = combSheetWeight s β_pin t_A z₁ U := fun U ↦ by
    rw [combSheetWeight_center_eq_plain hs_conj β_pin t_A (Subgroup.one_mem _) (m * U),
      combSheetWeight_center_eq_plain hs_conj β_pin t_A hz₁ U]
    congr 2
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [axis1PolyakovHolonomy_predAxis1Field_mul (isHalfArc k) z₁ U t_A x₂ x₃,
      ite_true_of htA_in, inv_one, one_mul, hz₁_inv]
  have hW_B : ∀ U : Link4D N → G,
      combSheetWeight s β_pin t_B 1 (m * U) = combSheetWeight s β_pin t_B 1 U := fun U ↦ by
    rw [combSheetWeight_center_eq_plain hs_conj β_pin t_B (Subgroup.one_mem _) (m * U),
      combSheetWeight_center_eq_plain hs_conj β_pin t_B (Subgroup.one_mem _) U]
    congr 2
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [axis1PolyakovHolonomy_predAxis1Field_mul (isHalfArc k) z₁ U t_B x₂ x₃,
      ite_false_of htB_out, one_mul]
  set t_mid : ZMod (N 0) := ((2 * k : ℕ) : ZMod (N 0))
  have htw_mul : ∀ p : Plaquette4D N,
      timeTwist 0 (zAxis1 z₁) p * plaquetteHolonomy4D m p =
        timeTwist t_mid (zAxis1 z₁) p := fun p ↦ by
    rw [plaquetteHolonomy4D_predAxis1Field (isHalfArc k) z₁ p]
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases h01 : a = 0 ∧ b = 1 ∧ x 1 = 0
    · obtain ⟨rfl, rfl, hx1⟩ := h01
      simp only [timeTwist_apply, hx1, and_self, true_and, and_true, ↓reduceIte, zAxis1]
      set v := ZMod.val (x 0)
      have hv_lt : v < 4 * k := by rw [← hN0]; exact ZMod.val_lt (x 0)
      have hv_cast : ((v : ℕ) : ZMod (N 0)) = x 0 := ZMod.natCast_zmod_val (x 0)
      have hv1_val : ZMod.val (x 0 + 1) = if v + 1 = 4 * k then 0 else v + 1 := by
        have h1 : x 0 + 1 = ((v + 1 : ℕ) : ZMod (N 0)) := by
          rw [Nat.cast_add, Nat.cast_one, hv_cast]
        rw [h1, ZMod.val_natCast]
        split_ifs with htop
        · rw [htop, ← hN0, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hx0_eq0 : (x 0 = 0) ↔ v = 0 := by
        constructor
        · intro h; dsimp only [v]; rw [h]; exact ZMod.val_zero
        · intro h; rw [← hv_cast, h, Nat.cast_zero]
      have hmid_val : ZMod.val t_mid = 2 * k := by
        dsimp only [t_mid]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hx0_mid : (x 0 = t_mid) ↔ v = 2 * k := by
        constructor
        · intro h; dsimp only [v]; rw [h, hmid_val]
        · intro h; apply ZMod.val_injective; change v = ZMod.val t_mid; rw [h, hmid_val]
      by_cases hv0 : v = 0
      · have h0 : x 0 = 0 := hx0_eq0.mpr hv0
        have hnot_mid : x 0 ≠ t_mid := fun hm ↦ by have := hx0_mid.mp hm; omega
        have hin1 : isHalfArc k (x 0 + 1) := by
          unfold isHalfArc
          rw [hv1_val, hv0, ite_false_of (by omega : ¬ (0 + 1 = 4 * k))]
          omega
        have hout0 : ¬ isHalfArc k (x 0) := by
          unfold isHalfArc; change ¬ (1 ≤ v ∧ v ≤ 2 * k); rw [hv0]; omega
        rw [ite_true_of h0, ite_true_of hin1, ite_false_of hout0, ite_false_of hnot_mid]
        simp only [inv_one, mul_one, hz₁_sq]
      · by_cases hvm : v = 2 * k
        · have hnot0 : x 0 ≠ 0 := fun h0 ↦ hv0 (hx0_eq0.mp h0)
          have hmid : x 0 = t_mid := hx0_mid.mpr hvm
          have hout1 : ¬ isHalfArc k (x 0 + 1) := by
            unfold isHalfArc
            rw [hv1_val, hvm, ite_false_of (by omega : ¬ (2 * k + 1 = 4 * k))]
            omega
          have hin0 : isHalfArc k (x 0) := by
            unfold isHalfArc; change 1 ≤ v ∧ v ≤ 2 * k; rw [hvm]; omega
          rw [ite_false_of hnot0, ite_true_of hmid, ite_false_of hout1, ite_true_of hin0]
          simp only [one_mul, hz₁_inv]
        · have hnot0 : x 0 ≠ 0 := fun h0 ↦ hv0 (hx0_eq0.mp h0)
          have hnot_mid : x 0 ≠ t_mid := fun hm ↦ hvm (hx0_mid.mp hm)
          have hsame : isHalfArc k (x 0 + 1) ↔ isHalfArc k (x 0) := by
            unfold isHalfArc
            rw [hv1_val]
            change (1 ≤ (if v + 1 = 4 * k then 0 else v + 1) ∧
                (if v + 1 = 4 * k then 0 else v + 1) ≤ 2 * k) ↔
              (1 ≤ v ∧ v ≤ 2 * k)
            split_ifs with htop <;> omega
          rw [ite_false_of hnot0, ite_false_of hnot_mid, one_mul]
          by_cases hin : isHalfArc k (x 0)
          · have hin1 : isHalfArc k (x 0 + 1) := hsame.mpr hin
            rw [ite_true_of hin1, ite_true_of hin, mul_inv_cancel]
          · have hout1 : ¬ isHalfArc k (x 0 + 1) := fun h1 ↦ hin (hsame.mp h1)
            rw [ite_false_of hout1, ite_false_of hin, inv_one, mul_one]
    · have htw0 : timeTwist 0 (zAxis1 z₁) ((x, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 := by
        rw [timeTwist_apply, zAxis1]
        split_ifs with hc1 hc2
        · exfalso; exact h01 ⟨hc1.1, hc2, hc2 ▸ hc1.2.2⟩
        · rfl
        · rfl
      have htwm : timeTwist t_mid (zAxis1 z₁) ((x, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 := by
        rw [timeTwist_apply, zAxis1]
        split_ifs with hc1 hc2
        · exfalso; exact h01 ⟨hc1.1, hc2, hc2 ▸ hc1.2.2⟩
        · rfl
        · rfl
      have hne01 : ¬ (a = 0 ∧ b = 1 ∧ x 1 = 0) := h01
      simp [hne01, htw0, htwm]
  have hmp_m := measurePreserving_link_mul G (N := N) m
  have hf_cont : Continuous (fun U : Link4D N → G ↦
      twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
        combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B 1 U) :=
    ((continuous_twBoltzmann G hs β _).mul
      (continuous_combSheetWeight G hs β_pin t_A 1)).mul
      (continuous_combSheetWeight G hs β_pin t_B 1)
  have hstep1 : combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B 1 =
      ∫ U : Link4D N → G, twBoltzmann s β (timeTwist t_mid (zAxis1 z₁)) U *
        combSheetWeight s β_pin t_A z₁ U * combSheetWeight s β_pin t_B 1 U
          ∂(linkHaar4D G N) := by
    unfold combTwoSheetTwistedZ
    have hmap := integral_map (μ := linkHaar4D G N) hmp_m.measurable.aemeasurable
      (f := fun U : Link4D N → G ↦
        twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
          combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B 1 U)
      (by rw [hmp_m.map_eq]; exact hf_cont.aestronglyMeasurable)
    rw [hmp_m.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [twBoltzmann_central_mul s β _ m U hm_c, hW_A U, hW_B U]
    have hfun : (fun p ↦ timeTwist 0 (zAxis1 z₁) p * plaquetteHolonomy4D m p) =
        timeTwist t_mid (zAxis1 z₁) := funext htw_mul
    rw [hfun]
  set v_mid : Site4D N := timeShiftVec t_mid
  have hmp_s := Peristrophe.measurePreserving_shiftConfig (G := G) (N := N) v_mid
  have htw_shift : ∀ U : Link4D N → G,
      twBoltzmann s β (timeTwist t_mid (zAxis1 z₁)) (shiftConfig v_mid U) =
        twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U := fun U ↦ by
    unfold twBoltzmann
    congr 2
    rw [← Equiv.sum_comp (Peristrophe.plaqShiftEquiv v_mid)
      (fun p : Plaquette4D N ↦
        s (timeTwist t_mid (zAxis1 z₁) p *
          plaquetteHolonomy4D (shiftConfig v_mid U) p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    change s (timeTwist t_mid (zAxis1 z₁) (x + v_mid, ⟨(a, b), hab⟩) *
        plaquetteHolonomy4D (shiftConfig v_mid U) (x + v_mid, ⟨(a, b), hab⟩)) = _
    rw [Peristrophe.plaquetteHolonomy4D_shiftConfig]
    congr 2
    rw [timeTwist_apply, timeTwist_apply]
    refine if_congr ?_ rfl rfl
    have hv0 : (x + v_mid) 0 = x 0 + t_mid := by
      change x 0 + timeShiftVec t_mid 0 = _
      unfold timeShiftVec
      rw [Function.update_self]
    have hvb : a = 0 → (x + v_mid) b = x b := fun ha ↦ by
      have hab' : a < b := hab
      have hb0 : b ≠ 0 := by
        intro hb; subst ha hb; exact lt_irrefl (0 : Fin 4) hab'
      change x b + timeShiftVec t_mid b = x b
      unfold timeShiftVec
      rw [Function.update_of_ne hb0]
      exact add_zero (x b)
    constructor
    · rintro ⟨ha, hx0, hxb⟩
      refine ⟨ha, ?_, ?_⟩
      · rw [hv0] at hx0
        calc x 0 = (x 0 + t_mid) - t_mid := (add_sub_cancel_right _ _).symm
          _ = t_mid - t_mid := by rw [hx0]
          _ = 0 := sub_self _
      · rwa [hvb ha] at hxb
    · rintro ⟨ha, hx0, hxb⟩
      refine ⟨ha, ?_, ?_⟩
      · rw [hv0, hx0, zero_add]
      · rw [hvb ha, hxb]
  have htA_sub : t_A - t_mid = t_B := by
    dsimp only [t_A, t_B, t_mid]
    have h4k : ((4 * k : ℕ) : ZMod (N 0)) = 0 := by
      rw [← hN0]; exact CharP.cast_eq_zero (ZMod (N 0)) (N 0)
    have hsum : ((3 * k : ℕ) : ZMod (N 0)) + ((2 * k : ℕ) : ZMod (N 0)) =
        (k : ZMod (N 0)) := by
      have h5 : (3 * k + 2 * k : ℕ) = 4 * k + k := by omega
      calc ((3 * k : ℕ) : ZMod (N 0)) + ((2 * k : ℕ) : ZMod (N 0))
          = ((3 * k + 2 * k : ℕ) : ZMod (N 0)) := (Nat.cast_add _ _).symm
        _ = ((4 * k + k : ℕ) : ZMod (N 0)) := by rw [h5]
        _ = ((4 * k : ℕ) : ZMod (N 0)) + (k : ZMod (N 0)) := Nat.cast_add _ _
        _ = (k : ZMod (N 0)) := by rw [h4k, zero_add]
    exact sub_eq_iff_eq_add.mpr hsum.symm
  have htB_sub : t_B - t_mid = t_A := by
    dsimp only [t_A, t_B, t_mid]
    have h3 : (3 * k : ℕ) = k + 2 * k := by omega
    rw [h3, Nat.cast_add, add_sub_cancel_right]
  rw [hstep1]
  unfold combTwoSheetTwistedZ
  conv_lhs =>
    rw [← hmp_s.map_eq, (shiftConfig (G := G) v_mid).measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change twBoltzmann s β (timeTwist t_mid (zAxis1 z₁)) (shiftConfig v_mid U) *
      combSheetWeight s β_pin t_A z₁ (shiftConfig v_mid U) *
      combSheetWeight s β_pin t_B 1 (shiftConfig v_mid U) = _
  rw [htw_shift U,
    shiftConfig_time_combSheetWeight hs_conj β_pin hz₁ t_mid t_A U,
    shiftConfig_time_combSheetWeight hs_conj β_pin (Subgroup.one_mem _) t_mid t_B U,
    htA_sub, htB_sub]
  ring

/-- **`APCT2b` (`combTwoSheetZ_diff_eq_two_wilson_sub_twBoltzmann_sinh`):**
    Exact periodic passage identity at **every** fixed pin strength `β_pin : ℝ` (`N 0 = 4 * k`,
    `1 ≤ k`): whenever `z₁ ∈ Subgroup.center G`, `z₁ * z₁ = 1`, and `∀ u, s (z₁ * u) = - s u`,
    the comb center-twist difference equals twice the `(wilsonBoltzmann4D - twBoltzmann)`
    integral against `sinh (β_pin * Φ(k)) * sinh (β_pin * Φ(3 * k))` (with the twisted `sinh`
    correlation vanishing identically). -/
theorem combTwoSheetZ_diff_eq_two_wilson_sub_twBoltzmann_sinh
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ} (hN0 : N 0 = 4 * k) (hk : 1 ≤ k)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {z₁ : G} (hz₁ : z₁ ∈ Subgroup.center G) (hz₁_sq : z₁ * z₁ = 1)
    (hs_odd : ∀ u : G, s (z₁ * u) = - s u) (β β_pin : ℝ) :
    let t_A : ZMod (N 0) := (k : ZMod (N 0))
    let t_B : ZMod (N 0) := ((3 * k : ℕ) : ZMod (N 0))
    (∫ U : Link4D N → G, twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) = 0) ∧
    combTwoSheetZ G s β β_pin N t_A t_B 1 - combTwoSheetZ G s β β_pin N t_A t_B z₁ =
      2 * ∫ U : Link4D N → G,
        (wilsonBoltzmann4D s β U - twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U) *
          (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
            Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) := by
  intro t_A t_B
  have hz₁_inv : z₁⁻¹ = z₁ := inv_eq_iff_mul_eq_one.mpr hz₁_sq
  have hW_one : ∀ (t : ZMod (N 0)) (U : Link4D N → G),
      combSheetWeight s β_pin t 1 U = Real.exp (β_pin * plainPolyakovSheetSum s t U) :=
    fun t U ↦ by
      rw [combSheetWeight_center_eq_plain hs_conj β_pin t (Subgroup.one_mem _) U]
      simp [plainPolyakovSheetSum]
  have hW_z : ∀ (t : ZMod (N 0)) (U : Link4D N → G),
      combSheetWeight s β_pin t z₁ U = Real.exp (-(β_pin * plainPolyakovSheetSum s t U)) :=
    fun t U ↦ by
      rw [combSheetWeight_center_eq_plain hs_conj β_pin t hz₁ U]
      congr 1
      unfold plainPolyakovSheetSum
      simp_rw [hz₁_inv, hs_odd, Finset.sum_neg_distrib]
      ring
  set mall : Link4D N → G := predAxis1Field (fun _ ↦ True) z₁
  have hmc : ∀ e, mall e ∈ Subgroup.center G :=
    predAxis1Field_mem_center (fun _ ↦ True) hz₁
  have hpm : ∀ p : Plaquette4D N, plaquetteHolonomy4D mall p = 1 := fun p ↦ by
    rw [plaquetteHolonomy4D_predAxis1Field (fun _ ↦ True) z₁ p]
    simp [hz₁_inv, hz₁_sq]
  have hmp_all := measurePreserving_link_mul G (N := N) mall
  have hW_flip1 : ∀ (t : ZMod (N 0)) (U : Link4D N → G),
      combSheetWeight s β_pin t 1 (mall * U) = combSheetWeight s β_pin t z₁ U := fun t U ↦ by
    rw [combSheetWeight_center_eq_plain hs_conj β_pin t (Subgroup.one_mem _) (mall * U),
      combSheetWeight_center_eq_plain hs_conj β_pin t hz₁ U]
    congr 2
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [axis1PolyakovHolonomy_predAxis1Field_mul (fun _ ↦ True) z₁ U t x₂ x₃]
    simp [hz₁_inv]
  have hW_flipz : ∀ (t : ZMod (N 0)) (U : Link4D N → G),
      combSheetWeight s β_pin t z₁ (mall * U) = combSheetWeight s β_pin t 1 U := fun t U ↦ by
    rw [combSheetWeight_center_eq_plain hs_conj β_pin t hz₁ (mall * U),
      combSheetWeight_center_eq_plain hs_conj β_pin t (Subgroup.one_mem _) U]
    congr 2
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [axis1PolyakovHolonomy_predAxis1Field_mul (fun _ ↦ True) z₁ U t x₂ x₃]
    simp [hz₁_inv, ← mul_assoc, hz₁_sq]
  have hsinh_id : ∀ (w : (Link4D N → G) → ℝ), Continuous w →
      (∀ U, w (mall * U) = w U) →
      (∫ U, w U * combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B 1 U
          ∂(linkHaar4D G N)) -
        (∫ U, w U * combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B z₁ U
          ∂(linkHaar4D G N)) =
      2 * ∫ U, w U * (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
        Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) := by
    intro w hw_c hw_m
    have hc1A := continuous_combSheetWeight G (N := N) hs β_pin t_A 1
    have hczA := continuous_combSheetWeight G (N := N) hs β_pin t_A z₁
    have hc1B := continuous_combSheetWeight G (N := N) hs β_pin t_B 1
    have hczB := continuous_combSheetWeight G (N := N) hs β_pin t_B z₁
    have hI_11 : (∫ U, w U * combSheetWeight s β_pin t_A 1 U *
          combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N)) =
        ∫ U, w U * combSheetWeight s β_pin t_A z₁ U *
          combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N) := by
      have hmap := integral_map (μ := linkHaar4D G N) hmp_all.measurable.aemeasurable
        (f := fun U : Link4D N → G ↦
          w U * combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B 1 U)
        (by rw [hmp_all.map_eq]; exact ((hw_c.mul hc1A).mul hc1B).aestronglyMeasurable)
      rw [hmp_all.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [hw_m U, hW_flip1 t_A U, hW_flip1 t_B U]
    have hI_1z : (∫ U, w U * combSheetWeight s β_pin t_A 1 U *
          combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N)) =
        ∫ U, w U * combSheetWeight s β_pin t_A z₁ U *
          combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N) := by
      have hmap := integral_map (μ := linkHaar4D G N) hmp_all.measurable.aemeasurable
        (f := fun U : Link4D N → G ↦
          w U * combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B z₁ U)
        (by rw [hmp_all.map_eq]; exact ((hw_c.mul hc1A).mul hczB).aestronglyMeasurable)
      rw [hmp_all.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [hw_m U, hW_flip1 t_A U, hW_flipz t_B U]
    have hi11 : Integrable (fun U ↦ w U * combSheetWeight s β_pin t_A 1 U *
        combSheetWeight s β_pin t_B 1 U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((hw_c.mul hc1A).mul hc1B)
    have hizz : Integrable (fun U ↦ w U * combSheetWeight s β_pin t_A z₁ U *
        combSheetWeight s β_pin t_B z₁ U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((hw_c.mul hczA).mul hczB)
    have hi1z : Integrable (fun U ↦ w U * combSheetWeight s β_pin t_A 1 U *
        combSheetWeight s β_pin t_B z₁ U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((hw_c.mul hc1A).mul hczB)
    have hiz1 : Integrable (fun U ↦ w U * combSheetWeight s β_pin t_A z₁ U *
        combSheetWeight s β_pin t_B 1 U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((hw_c.mul hczA).mul hc1B)
    have hsum : (2 : ℝ) * ((∫ U, w U * combSheetWeight s β_pin t_A 1 U *
            combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N)) -
          (∫ U, w U * combSheetWeight s β_pin t_A 1 U *
            combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N))) =
        ∫ U, w U * ((combSheetWeight s β_pin t_A 1 U - combSheetWeight s β_pin t_A z₁ U) *
          (combSheetWeight s β_pin t_B 1 U - combSheetWeight s β_pin t_B z₁ U))
            ∂(linkHaar4D G N) := by
      have hL : (2 : ℝ) * ((∫ U, w U * combSheetWeight s β_pin t_A 1 U *
              combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N)) -
            (∫ U, w U * combSheetWeight s β_pin t_A 1 U *
              combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N))) =
          ((∫ U, w U * combSheetWeight s β_pin t_A 1 U *
              combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N)) +
            (∫ U, w U * combSheetWeight s β_pin t_A z₁ U *
              combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N))) -
          ((∫ U, w U * combSheetWeight s β_pin t_A 1 U *
              combSheetWeight s β_pin t_B z₁ U ∂(linkHaar4D G N)) +
            (∫ U, w U * combSheetWeight s β_pin t_A z₁ U *
              combSheetWeight s β_pin t_B 1 U ∂(linkHaar4D G N))) := by
        linarith [hI_11, hI_1z]
      have hsub := integral_sub (hi11.add hizz) (hi1z.add hiz1)
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub
      rw [hL, ← integral_add hi11 hizz, ← integral_add hi1z hiz1, ← hsub]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      ring
    have hpt : (fun U : Link4D N → G ↦
          w U * ((combSheetWeight s β_pin t_A 1 U - combSheetWeight s β_pin t_A z₁ U) *
            (combSheetWeight s β_pin t_B 1 U - combSheetWeight s β_pin t_B z₁ U))) =
        fun U ↦ 4 * (w U * (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U))) := by
      funext U
      rw [hW_one t_A U, hW_z t_A U, hW_one t_B U, hW_z t_B U,
        Real.sinh_eq, Real.sinh_eq]
      ring
    rw [hpt, integral_const_mul] at hsum
    linarith
  have hw_un_m : ∀ U, wilsonBoltzmann4D s β (mall * U) = wilsonBoltzmann4D s β U := fun U ↦ by
    rw [← twBoltzmann_one, ← twBoltzmann_one, twBoltzmann_central_mul s β 1 mall U hmc]
    have hf : (fun p ↦ (1 : Plaquette4D N → G) p * plaquetteHolonomy4D mall p) = 1 :=
      funext fun p ↦ by simp [hpm p]
    rw [hf]
  have hw_tw_m : ∀ U, twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) (mall * U) =
      twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U := fun U ↦ by
    rw [twBoltzmann_central_mul s β _ mall U hmc]
    have hf : (fun p ↦ timeTwist 0 (zAxis1 z₁) p * plaquetteHolonomy4D mall p) =
        timeTwist 0 (zAxis1 z₁) := funext fun p ↦ by simp [hpm p]
    rw [hf]
  have htw_diff0 : combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B 1 -
      combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B z₁ = 0 :=
    sub_eq_zero.mpr (combTwoSheetTwistedZ_one_eq_center_involution G hN0 hk hs hs_conj
      hz₁ hz₁_sq β β_pin)
  have htw_sinh : combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B 1 -
      combTwoSheetTwistedZ G s β β_pin N (zAxis1 z₁) t_A t_B z₁ =
      2 * ∫ U, twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) :=
    hsinh_id _ (continuous_twBoltzmann G hs β _) hw_tw_m
  have htw_int0 : ∫ U, twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
      (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
        Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) = 0 := by
    linarith [htw_diff0, htw_sinh]
  have hun_sinh : combTwoSheetZ G s β β_pin N t_A t_B 1 -
      combTwoSheetZ G s β β_pin N t_A t_B z₁ =
      2 * ∫ U, wilsonBoltzmann4D s β U *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) ∂(linkHaar4D G N) :=
    hsinh_id _ (continuous_wilsonBoltzmann4D G hs β) hw_un_m
  have hPhi_c : ∀ t : ZMod (N 0), Continuous (plainPolyakovSheetSum (N := N) s t) := by
    intro t
    unfold plainPolyakovSheetSum axis1PolyakovHolonomy
    refine continuous_finsetSum Finset.univ (f := fun x₂ (U : Link4D N → G) ↦
      ∑ x₃ : ZMod (N 3), s (axisPathHolonomy U 1 (N 1) (combSite t 0 x₂ x₃))) fun x₂ _ ↦ ?_
    refine continuous_finsetSum Finset.univ (f := fun x₃ (U : Link4D N → G) ↦
      s (axisPathHolonomy U 1 (N 1) (combSite t 0 x₂ x₃))) fun x₃ _ ↦ ?_
    exact hs.comp (continuous_axisPathHolonomy G 1 (N 1) (combSite t 0 x₂ x₃))
  have hS_c : Continuous (fun U : Link4D N → G ↦
      Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
        Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) :=
    (Real.continuous_sinh.comp (continuous_const.mul (hPhi_c t_A))).mul
      (Real.continuous_sinh.comp (continuous_const.mul (hPhi_c t_B)))
  have hint_un : Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U))) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs β).mul hS_c)
  have hint_tw : Integrable (fun U : Link4D N → G ↦
      twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U))) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((continuous_twBoltzmann G hs β _).mul hS_c)
  refine ⟨htw_int0, ?_⟩
  have hsub_int := integral_sub hint_un hint_tw
  have hpt_sub : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U *
          (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
            Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) -
        twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U *
          (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
            Real.sinh (β_pin * plainPolyakovSheetSum s t_B U))) =
      fun U ↦ (wilsonBoltzmann4D s β U - twBoltzmann s β (timeTwist 0 (zAxis1 z₁)) U) *
        (Real.sinh (β_pin * plainPolyakovSheetSum s t_A U) *
          Real.sinh (β_pin * plainPolyakovSheetSum s t_B U)) :=
    funext fun _ ↦ by ring
  rw [hpt_sub] at hsub_int
  linarith [hun_sinh, htw_int0, hsub_int]


/-!
## Section 3 (`APCT3`): Degenerate `β_pin = 0` and `β = 0` Controls
-/

/-- **`APCT3` (`combTwoSheetZ_degenerate_pinZero_and_betaZero`):**
    1. At `β_pin = 0`, `combTwoSheetZ = wilsonPartition4D` and `combTwoSheetTwistedZ = Zt`;
    2. At `β = 0`, whenever `t_A ≠ t_B` and `z₁ ∈ Subgroup.center G` (`z₁ * z₁ = 1`),
       `combTwoSheetZ G s 0 β_pin N t_A t_B 1 = combTwoSheetZ G s 0 β_pin N t_A t_B z₁`
       for **every** fixed pin strength `β_pin : ℝ` (zero comb deficit at `β = 0`). -/
theorem combTwoSheetZ_degenerate_pinZero_and_betaZero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (β β_pin : ℝ) (z : Fin 4 → G) (t_A t_B : ZMod (N 0)) (g : G) :
    combTwoSheetZ G s β 0 N t_A t_B g = wilsonPartition4D G s β N ∧
    combTwoSheetTwistedZ G s β 0 N z t_A t_B g = Zt G s β N z ∧
    (∀ {z₁ : G}, t_A ≠ t_B → z₁ ∈ Subgroup.center G → z₁ * z₁ = 1 →
      combTwoSheetZ G s 0 β_pin N t_A t_B 1 = combTwoSheetZ G s 0 β_pin N t_A t_B z₁) := by
  have hw0 : ∀ (t : ZMod (N 0)) (h : G) (U : Link4D N → G),
      combSheetWeight s 0 t h U = 1 := fun _ _ _ ↦ by
    unfold combSheetWeight; simp
  refine ⟨?_, ?_, fun {z₁} hne hz₁ hz₁_sq ↦ ?_⟩
  · unfold combTwoSheetZ wilsonPartition4D
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only; rw [hw0, hw0, mul_one, mul_one]
  · unfold combTwoSheetTwistedZ Zt twPartition
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only; rw [hw0, hw0, mul_one, mul_one]
  · have hz₁_inv : z₁⁻¹ = z₁ := inv_eq_iff_mul_eq_one.mpr hz₁_sq
    set mB : Link4D N → G := predAxis1Field (fun t ↦ t = t_B) z₁
    have hmp := measurePreserving_link_mul G (N := N) mB
    have hf_c := ((continuous_wilsonBoltzmann4D G hs 0).mul
      (continuous_combSheetWeight G (N := N) hs β_pin t_A 1)).mul
      (continuous_combSheetWeight G (N := N) hs β_pin t_B 1)
    unfold combTwoSheetZ
    have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
      (f := fun U : Link4D N → G ↦
        wilsonBoltzmann4D s 0 U *
          combSheetWeight s β_pin t_A 1 U * combSheetWeight s β_pin t_B 1 U)
      (by rw [hmp.map_eq]; exact hf_c.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hw_zero : ∀ V : Link4D N → G, wilsonBoltzmann4D s 0 V = 1 := fun _ ↦ by
      simp [wilsonBoltzmann4D, wilsonAction4D]
    rw [hw_zero (mB * U), hw_zero U]
    have hA : combSheetWeight s β_pin t_A 1 (mB * U) = combSheetWeight s β_pin t_A 1 U := by
      rw [combSheetWeight_center_eq_plain hs_conj β_pin t_A (Subgroup.one_mem _) (mB * U),
        combSheetWeight_center_eq_plain hs_conj β_pin t_A (Subgroup.one_mem _) U]
      congr 2
      refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
      rw [axis1PolyakovHolonomy_predAxis1Field_mul (fun t ↦ t = t_B) z₁ U t_A x₂ x₃,
        ite_false_of hne, one_mul]
    have hB : combSheetWeight s β_pin t_B 1 (mB * U) = combSheetWeight s β_pin t_B z₁ U := by
      rw [combSheetWeight_center_eq_plain hs_conj β_pin t_B (Subgroup.one_mem _) (mB * U),
        combSheetWeight_center_eq_plain hs_conj β_pin t_B hz₁ U]
      congr 2
      refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
      rw [axis1PolyakovHolonomy_predAxis1Field_mul (fun t ↦ t = t_B) z₁ U t_B x₂ x₃,
        ite_true_of rfl, inv_one, one_mul, hz₁_inv]
    rw [hA, hB]

end

end Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
