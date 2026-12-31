/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
import Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D

/-!
# A fine field repaired in a cube whose surface is clean, by a flat filling

Namespace `Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D`.

## What it binds

`siteOfNat4D` and the shifts of its coordinates (`shiftSite4D_siteOfNat4D_0` and the three others),
`siteOfNat4D_val_eq`; `shiftSite4D_eq_add_unitSite`; `plaquetteHolonomy4D`, `gaugeTransform4D`;
`frobNorm_unitary_mul_sub_one_le`, `frobNorm_unitary_inv_sub_one`.

## What it holds

A field of links may be anything inside a cube `Q = x₀ + [0, L]⁴`, for instance rough. Only the
plaquettes on the surface of `Q` are asked to be small.

1. A LENGTH ON THE GROUP (`ConjLength`, `ConjLength.comp`): `f 1 = 0`, `f (u v) ≤ f u + f v`, the
   same at inverses and conjugates. The defect of a link in a gauge `h` is `f (h U h'⁻¹)`; how it
   changes along a second direction (`ConjLength.step`, `ConjLength.column_le`), between two gauges
   (`ConjLength.compare`, `ConjLength.mixed_le`); `lineProd` with `lineProd_turn`, `lineProd_congr`,
   `continuous_lineProd`; `le_add_mul_of_step`.
2. THE AXIAL GAUGE OF A SLICE: `SliceClean`, `sliceGauge` (`sliceGauge_zero`, `sliceGauge_succ_one`,
   `sliceGauge_succ_two`, `sliceGauge_succ_three`): a link of a cube of three dimensions has a
   defect of at most `2 L ε` (`SliceClean.three`, `SliceClean.two`, `SliceClean.one_zero`,
   `SliceClean.one`).
3. THE TWO GAUGES OF THE SURFACE (`SurfaceClean`): `sideGauge`, on the bottom and then up
   (`sideGauge_succ`, `sideGauge_zero`, `ConjLength.side_le`, `SurfaceClean.side_one`,
   `SurfaceClean.side_two`, `SurfaceClean.side_three`: at most `3 L ε`), and `topGauge`, up the edge
   and then on the top (`ConjLength.top_le`, `SurfaceClean.top_one`, `SurfaceClean.top_two`,
   `SurfaceClean.top_three`: at most `2 L ε`); `natCast_mul_le`.
4. THEY AGREE ON THEIR COMMON SPHERE within `15 L² ε` (`gapOf`, `gapOf_zero`,
   `SurfaceClean.gap_one`, `SurfaceClean.gap_two`, `SurfaceClean.gap_three`, `SurfaceClean.gap_le`).
5. ONE GAUGE FOR THE CUBE: `cubeGauge` (`cubeGauge_top`, `cubeGauge_side`, `two_fifteen_le`): every
   link of the surface has a defect of at most `17 L² ε` (`SurfaceClean.cube_zero`,
   `SurfaceClean.cube_top_one`, `SurfaceClean.cube_one`, `SurfaceClean.cube_top_two`,
   `SurfaceClean.cube_two`, `SurfaceClean.cube_top_three`, `SurfaceClean.cube_three`).
6. THE REPAIR ON THE TORUS: `cornerSite`, `cornerField`, `relCoord` (`shift_cornerSite`,
   `cornerSite_relCoord`, `relCoord_cornerSite`, `relCoord_shift_ne`, `relCoord_shift_self`,
   `relCoord_shift_cases`), `InsideLink`, `insideLink_iff`, `cubeTurn`, `cubeRepair`: the links with
   both ends in `Q` become a pure gauge, every other link is kept (`cubeRepair_inside`,
   `cubeRepair_outside`). THE REPAIRED FIELD IS FLAT INSIDE `Q` (`cubeRepair_plaquette_inside`), and
   for a clean surface (`CleanSurface`, `CleanSurface.at_corner`, `CleanSurface.slice`,
   `CleanSurface.surfaceClean`, `exists_fin4_iff`, `CleanSurface.defect_le`,
   `CleanSurface.repair_link_le`, `ConjLength.plaquette_change`) EVERY plaquette of the torus obeys
   (`cubeRepair_plaquette_le`)

       f (repaired field, p) ≤ f (field, p) + 17 L² ε .

7. THE REPAIR TURNS WITH THE GAUGE CHANGES (`TurnedBy`, `TurnedBy.slice`, `TurnedBy.up`,
   `TurnedBy.cube`, `turnedBy_cornerField`, `cubeRepair_gauge`), is continuous in the field
   (`continuous_cubeRepair`) and reads the links of `Q` alone (`SameInside`, `SameInside.cube`,
   `cubeRepair_congr`).
8. The Frobenius distance from the unit is such a length (`conjLength_frobNorm`).

## From which hypotheses

`L + 1 < N μ`, so that the cube does not meet itself on the torus, and `f ≤ ε` for the plaquettes on
the surface of the cube. Any group with such a length; nothing is asked of the field inside.

## The names that this module holds

`ConjLength`; `lineProd`; `ConjLength.comp`; `ConjLength.step`; `ConjLength.compare`;
`ConjLength.mixed_le`; `ConjLength.column_le`; `lineProd_turn`; `lineProd_congr`;
`continuous_lineProd`; `le_add_mul_of_step`; `SliceClean`; `sliceGauge`; `sliceGauge_zero`;
`sliceGauge_succ_one`; `sliceGauge_succ_two`; `sliceGauge_succ_three`; `SliceClean.three`;
`SliceClean.two`; `SliceClean.one_zero`; `SliceClean.one`; `SurfaceClean`; `sideGauge`;
`topGauge`; `sideGauge_succ`; `sideGauge_zero`; `ConjLength.side_le`; `ConjLength.top_le`;
`natCast_mul_le`; `SurfaceClean.side_one`; `SurfaceClean.side_two`; `SurfaceClean.side_three`;
`SurfaceClean.top_one`; `SurfaceClean.top_two`; `SurfaceClean.top_three`; `gapOf`; `gapOf_zero`;
`SurfaceClean.gap_one`; `SurfaceClean.gap_two`; `SurfaceClean.gap_three`; `SurfaceClean.gap_le`;
`cubeGauge`; `cubeGauge_top`; `cubeGauge_side`; `two_fifteen_le`; `SurfaceClean.cube_zero`;
`SurfaceClean.cube_top_one`; `SurfaceClean.cube_one`; `SurfaceClean.cube_top_two`;
`SurfaceClean.cube_two`; `SurfaceClean.cube_top_three`; `SurfaceClean.cube_three`; `cornerSite`;
`cornerField`; `relCoord`; `shift_cornerSite`; `cornerSite_relCoord`; `relCoord_cornerSite`;
`relCoord_shift_ne`; `relCoord_shift_self`; `relCoord_shift_cases`; `InsideLink`; `cubeTurn`;
`cubeRepair`; `cubeRepair_inside`; `cubeRepair_outside`; `CleanSurface`; `CleanSurface.at_corner`;
`CleanSurface.slice`; `CleanSurface.surfaceClean`; `exists_fin4_iff`; `CleanSurface.defect_le`;
`CleanSurface.repair_link_le`; `insideLink_iff`; `cubeRepair_plaquette_inside`;
`ConjLength.plaquette_change`; `cubeRepair_plaquette_le`; `TurnedBy`; `TurnedBy.slice`;
`TurnedBy.up`; `TurnedBy.cube`; `turnedBy_cornerField`; `cubeRepair_gauge`;
`continuous_cubeRepair`; `SameInside`; `SameInside.cube`; `cubeRepair_congr`;
`conjLength_frobNorm`.

## The domain of the statement

Every torus of four dimensions, every cube that does not wrap it, every group with a length that
conjugations keep, every field.

## The proof

A plaquette that touches `Q` and is not inside has at most one link in `Q`, and that link lies on
the surface. Its new value is `h⁻¹ h'`, so the plaquette changes by at most the defect of the old
link in the gauge `h` of the cube. In an axial gauge a defect is the sum of the plaquettes between a
link and the tree. Two axial gauges are needed, one for the top and one for the rest; their quotient
is the unit at the corner and moves by at most `5 L ε` along a link of their common 2-sphere, and
every point of that sphere is at most `3 L` steps from the corner, on the sphere: take away a step
that keeps a coordinate `0` or a coordinate `L`.

## The constants at the values the hypotheses force

For `L = 6` the number is 612. AGAINST THE QUANTITY IT IS DIVIDED BY: for a threshold `r` of the
repaired field it asks a surface that is clean at `r / (17 L²)`.

## The controls

A flat surface, `ε = 0`: no plaquette grows. The unit field: it is kept. The forged claim leaves the
price out: it is false for a surface with a flux.

## The row

`axialGauge_link_dev_le_coordSum_mul_Fbg` (module
`LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D`) bounds the links of a box in one axial
gauge when ALL plaquettes of the box are small. Here only the surface is small, which is a sphere of
three dimensions, and one axial gauge does not reach it.

## The field it works towards

The block step that leaves no trace of a small isolated rough cluster: the usual kernel read at the
repaired fine field (`ANSWERS_AND_ROUTE.md`, "Repair, then average"), for the chance of a rough
place of a level at every outside, which the one-step theorem reads as `hσ`, for the second premise
of the end theorem of SU(2) (root 2769).
-/

set_option autoImplicit false

namespace Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D

open Aperanton.LatticeGaugeModel4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantPlaquetteCurlAndTheWireAgainstTheirLinearFormsNearTheUnit4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D
  (unitSite shiftSite4D_eq_add_unitSite)
open Matrix (unitaryGroup)

noncomputable section

/-! ## Section 1. A length on a group, and the defect of a link in a gauge -/

/-- **(1) `ConjLength`.** A length on a group that conjugations and the inverse keep, for instance
    the distance from the unit in a norm that both translations keep. -/
structure ConjLength {G : Type*} [Group G] (f : G → ℝ) : Prop where
  one : f 1 = 0
  nonneg : ∀ u, 0 ≤ f u
  inv : ∀ u, f u⁻¹ = f u
  mul : ∀ u v, f (u * v) ≤ f u + f v
  conj : ∀ g u, f (g * u * g⁻¹) = f u

/-- The transport along a line: the product of its first `n` links. -/
def lineProd {G : Type*} [Group G] (u : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => lineProd u n * u n

section Defect

variable {G : Type*} [Group G] {f : G → ℝ}

theorem ConjLength.comp {K : Type*} [Group K] (hf : ConjLength f) (φ : K →* G) :
    ConjLength fun u ↦ f (φ u) where
  one := (congrArg f (map_one φ)).trans hf.one
  nonneg u := hf.nonneg _
  inv u := (congrArg f (map_inv φ u)).trans (hf.inv _)
  mul u v := (congrArg f (map_mul φ u v)).le.trans (hf.mul _ _)
  conj g u := by
    have e : φ (g * u * g⁻¹) = φ g * φ u * (φ g)⁻¹ := by rw [map_mul, map_mul, map_inv]
    exact (congrArg f e).trans (hf.conj _ _)

/-- One step of both ends of a link along a second direction: the defect grows by the plaquette
    between. -/
theorem ConjLength.step (hf : ConjLength f) (h h' V V' X X₁ : G) :
    f (h * V * X₁ * (h' * V')⁻¹) ≤ f (h * X * h'⁻¹) + f (X * V' * X₁⁻¹ * V⁻¹) := by
  have e : h * V * X₁ * (h' * V')⁻¹ =
      (h * (X * V' * X₁⁻¹ * V⁻¹)⁻¹ * h⁻¹) * (h * X * h'⁻¹) := by group
  have h1 := hf.mul (h * (X * V' * X₁⁻¹ * V⁻¹)⁻¹ * h⁻¹) (h * X * h'⁻¹)
  have h2 := hf.conj h (X * V' * X₁⁻¹ * V⁻¹)⁻¹
  have h3 := hf.inv (X * V' * X₁⁻¹ * V⁻¹)
  rw [e]
  linarith

/-- Two gauges `p`, `q` along a link: how far they are apart at its end. -/
theorem ConjLength.compare (hf : ConjLength f) (p p' q q' X : G) :
    f (p' * q'⁻¹) ≤ f (p * q⁻¹) + (f (p * X * p'⁻¹) + f (q * X * q'⁻¹)) := by
  have e : p' * q'⁻¹ = (p * X * p'⁻¹)⁻¹ * (p * q⁻¹) * (q * X * q'⁻¹) := by group
  have h1 := hf.mul ((p * X * p'⁻¹)⁻¹ * (p * q⁻¹)) (q * X * q'⁻¹)
  have h2 := hf.mul (p * X * p'⁻¹)⁻¹ (p * q⁻¹)
  have h3 := hf.inv (p * X * p'⁻¹)
  rw [e]
  linarith

/-- A link whose two ends may stand in different gauges. -/
theorem ConjLength.mixed_le (hf : ConjLength f) {p p' q q' s s' X : G} {d e : ℝ} (he : 0 ≤ e)
    (hd : f (q * X * q'⁻¹) ≤ d)
    (h : s = q ∧ s' = q' ∨ s = q ∧ s' = p' ∧ f (p' * q'⁻¹) ≤ e ∨
      s = p ∧ s' = q' ∧ f (p * q⁻¹) ≤ e) : f (s * X * s'⁻¹) ≤ d + e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
    linarith
  · have e1 : q * X * p'⁻¹ = (q * X * q'⁻¹) * (p' * q'⁻¹)⁻¹ := by group
    have k1 := hf.mul (q * X * q'⁻¹) (p' * q'⁻¹)⁻¹
    have k2 := hf.inv (p' * q'⁻¹)
    rw [h1, h2, e1]
    linarith
  · have e1 : p * X * q'⁻¹ = (p * q⁻¹) * (q * X * q'⁻¹) := by group
    have k1 := hf.mul (p * q⁻¹) (q * X * q'⁻¹)
    rw [h1, h2, e1]
    linarith

/-- Two columns of links and the rungs `X t` between them: the defect of a rung grows by at most
    `ε` at each step. -/
theorem ConjLength.column_le (hf : ConjLength f) {p p' V V' X : ℕ → G}
    (hp : ∀ t, p (t + 1) = p t * V t) (hp' : ∀ t, p' (t + 1) = p' t * V' t) {T : ℕ} {ε d : ℝ}
    (h : ∀ t < T, f (X t * V' t * (X (t + 1))⁻¹ * (V t)⁻¹) ≤ ε)
    (h0 : f (p 0 * X 0 * (p' 0)⁻¹) ≤ d) :
    ∀ t ≤ T, f (p t * X t * (p' t)⁻¹) ≤ d + t * ε
  | 0, _ => by
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact h0
  | t + 1, ht => by
      have ih := ConjLength.column_le hf hp hp' h h0 t (Nat.le_of_succ_le ht)
      have k1 := hf.step (p t) (p' t) (V t) (V' t) (X t) (X (t + 1))
      have k2 := h t (Nat.lt_of_succ_le ht)
      rw [hp t, hp' t, Nat.cast_succ]
      linarith

theorem lineProd_turn (u γ : ℕ → G) :
    ∀ n, lineProd (fun i ↦ γ i * u i * (γ (i + 1))⁻¹) n = γ 0 * lineProd u n * (γ n)⁻¹
  | 0 => by
      change (1 : G) = γ 0 * 1 * (γ 0)⁻¹
      rw [mul_one, mul_inv_cancel]
  | n + 1 => by
      change lineProd (fun i ↦ γ i * u i * (γ (i + 1))⁻¹) n * (γ n * u n * (γ (n + 1))⁻¹) =
        γ 0 * (lineProd u n * u n) * (γ (n + 1))⁻¹
      rw [lineProd_turn u γ n]
      group

theorem lineProd_congr {u v : ℕ → G} :
    ∀ {n : ℕ}, (∀ i < n, u i = v i) → lineProd u n = lineProd v n
  | 0, _ => rfl
  | n + 1, h => by
      change lineProd u n * u n = lineProd v n * v n
      rw [lineProd_congr fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem continuous_lineProd [TopologicalSpace G] [ContinuousMul G] {T : Type*}
    [TopologicalSpace T] {u : T → ℕ → G} (h : ∀ i, Continuous fun t ↦ u t i) :
    ∀ n, Continuous fun t ↦ lineProd (u t) n
  | 0 => continuous_const
  | n + 1 => (continuous_lineProd h n).mul (h n)

end Defect

/-- A quantity that grows by at most `s` at each step. -/
theorem le_add_mul_of_step {u : ℕ → ℝ} {s : ℝ} {T : ℕ} (h : ∀ n < T, u (n + 1) ≤ u n + s) :
    ∀ n ≤ T, u n ≤ u 0 + n * s
  | 0, _ => by
      have e : u 0 + ((0 : ℕ) : ℝ) * s = u 0 := by rw [Nat.cast_zero, zero_mul, add_zero]
      exact e.ge
  | n + 1, hn => by
      have ih := le_add_mul_of_step h n (Nat.le_of_succ_le hn)
      have k := h n (Nat.lt_of_succ_le hn)
      rw [Nat.cast_succ]
      linarith

/-! ## Section 2. The axial gauge of a slice -/

section Slice

variable {G : Type*} [Group G] {f : G → ℝ} {ε : ℝ} {L : ℕ}

/-- **(2) `SliceClean`.** The plaquettes of a cube of three dimensions are at most `ε`. The links
    are given in natural coordinates from a corner; their directions are `1`, `2`, `3`. -/
structure SliceClean (f : G → ℝ) (ε : ℝ) (L : ℕ) (B : ℕ → ℕ → ℕ → Fin 4 → G) : Prop where
  p12 : ∀ a < L, ∀ b < L, ∀ c ≤ L,
    f (B a b c 1 * B (a + 1) b c 2 * (B a (b + 1) c 1)⁻¹ * (B a b c 2)⁻¹) ≤ ε
  p13 : ∀ a < L, ∀ b ≤ L, ∀ c < L,
    f (B a b c 1 * B (a + 1) b c 3 * (B a b (c + 1) 1)⁻¹ * (B a b c 3)⁻¹) ≤ ε
  p23 : ∀ a ≤ L, ∀ b < L, ∀ c < L,
    f (B a b c 2 * B a (b + 1) c 3 * (B a b (c + 1) 2)⁻¹ * (B a b c 3)⁻¹) ≤ ε

/-- The transport from the corner of a slice, along the directions `1`, `2`, `3` in this order. -/
def sliceGauge (B : ℕ → ℕ → ℕ → Fin 4 → G) (a b c : ℕ) : G :=
  lineProd (fun i ↦ B i 0 0 1) a * lineProd (fun i ↦ B a i 0 2) b *
    lineProd (fun i ↦ B a b i 3) c

theorem sliceGauge_zero (B : ℕ → ℕ → ℕ → Fin 4 → G) : sliceGauge B 0 0 0 = 1 := by
  simp [sliceGauge, lineProd]

theorem sliceGauge_succ_one (B : ℕ → ℕ → ℕ → Fin 4 → G) (a : ℕ) :
    sliceGauge B (a + 1) 0 0 = sliceGauge B a 0 0 * B a 0 0 1 := by
  simp [sliceGauge, lineProd]

theorem sliceGauge_succ_two (B : ℕ → ℕ → ℕ → Fin 4 → G) (a b : ℕ) :
    sliceGauge B a (b + 1) 0 = sliceGauge B a b 0 * B a b 0 2 := by
  simp [sliceGauge, lineProd, mul_assoc]

theorem sliceGauge_succ_three (B : ℕ → ℕ → ℕ → Fin 4 → G) (a b c : ℕ) :
    sliceGauge B a b (c + 1) = sliceGauge B a b c * B a b c 3 :=
  (mul_assoc _ _ _).symm

theorem SliceClean.three (hf : ConjLength f) (B : ℕ → ℕ → ℕ → Fin 4 → G) (a b c : ℕ) :
    f (sliceGauge B a b c * B a b c 3 * (sliceGauge B a b (c + 1))⁻¹) = 0 := by
  rw [sliceGauge_succ_three, mul_inv_cancel, hf.one]

theorem SliceClean.two (hf : ConjLength f) {B : ℕ → ℕ → ℕ → Fin 4 → G}
    (hB : SliceClean f ε L B) {a b : ℕ} (ha : a ≤ L) (hb : b < L) :
    ∀ c ≤ L, f (sliceGauge B a b c * B a b c 2 * (sliceGauge B a (b + 1) c)⁻¹) ≤ c * ε := by
  intro c hc
  have e : f (sliceGauge B a b 0 * B a b 0 2 * (sliceGauge B a (b + 1) 0)⁻¹) = 0 := by
    rw [sliceGauge_succ_two, mul_inv_cancel, hf.one]
  have h := hf.column_le (p := fun c ↦ sliceGauge B a b c)
    (p' := fun c ↦ sliceGauge B a (b + 1) c) (V := fun c ↦ B a b c 3)
    (V' := fun c ↦ B a (b + 1) c 3) (X := fun c ↦ B a b c 2)
    (fun c ↦ sliceGauge_succ_three B a b c) (fun c ↦ sliceGauge_succ_three B a (b + 1) c)
    (T := L) (fun c hc ↦ hB.p23 a ha b hb c hc) e.le c hc
  exact h.trans_eq (zero_add _)

theorem SliceClean.one_zero (hf : ConjLength f) {B : ℕ → ℕ → ℕ → Fin 4 → G}
    (hB : SliceClean f ε L B) {a : ℕ} (ha : a < L) :
    ∀ b ≤ L, f (sliceGauge B a b 0 * B a b 0 1 * (sliceGauge B (a + 1) b 0)⁻¹) ≤ b * ε := by
  intro b hb
  have e : f (sliceGauge B a 0 0 * B a 0 0 1 * (sliceGauge B (a + 1) 0 0)⁻¹) = 0 := by
    rw [sliceGauge_succ_one, mul_inv_cancel, hf.one]
  have h := hf.column_le (p := fun b ↦ sliceGauge B a b 0)
    (p' := fun b ↦ sliceGauge B (a + 1) b 0) (V := fun b ↦ B a b 0 2)
    (V' := fun b ↦ B (a + 1) b 0 2) (X := fun b ↦ B a b 0 1)
    (fun b ↦ sliceGauge_succ_two B a b) (fun b ↦ sliceGauge_succ_two B (a + 1) b)
    (T := L) (fun b hb ↦ hB.p12 a ha b hb 0 (Nat.zero_le L)) e.le b hb
  exact h.trans_eq (zero_add _)

theorem SliceClean.one (hf : ConjLength f) {B : ℕ → ℕ → ℕ → Fin 4 → G}
    (hB : SliceClean f ε L B) {a b : ℕ} (ha : a < L) (hb : b ≤ L) :
    ∀ c ≤ L, f (sliceGauge B a b c * B a b c 1 * (sliceGauge B (a + 1) b c)⁻¹) ≤
      b * ε + c * ε := by
  intro c hc
  exact hf.column_le (p := fun c ↦ sliceGauge B a b c)
    (p' := fun c ↦ sliceGauge B (a + 1) b c) (V := fun c ↦ B a b c 3)
    (V' := fun c ↦ B (a + 1) b c 3) (X := fun c ↦ B a b c 1)
    (fun c ↦ sliceGauge_succ_three B a b c) (fun c ↦ sliceGauge_succ_three B (a + 1) b c)
    (T := L) (fun c hc ↦ hB.p13 a ha b hb c hc) (hB.one_zero hf ha b hb) c hc

end Slice

/-! ## Section 3. The two gauges of the surface of a cube -/

section Cube

variable {G : Type*} [Group G] {f : G → ℝ} {ε : ℝ} {L : ℕ}

/-- **(3) `SurfaceClean`.** The plaquettes on the surface of a cube of four dimensions are at most
    `ε`: those of the bottom and of the top, and those along the direction `0` that lie on a side.
    Nothing is asked of the plaquettes inside. -/
structure SurfaceClean (f : G → ℝ) (ε : ℝ) (L : ℕ) (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) :
    Prop where
  bottom : SliceClean f ε L (A 0)
  top : SliceClean f ε L (A L)
  p01 : ∀ t < L, ∀ a < L, ∀ b ≤ L, ∀ c ≤ L, (b = 0 ∨ b = L ∨ c = 0 ∨ c = L) →
    f (A t a b c 0 * A (t + 1) a b c 1 * (A t (a + 1) b c 0)⁻¹ * (A t a b c 1)⁻¹) ≤ ε
  p02 : ∀ t < L, ∀ a ≤ L, ∀ b < L, ∀ c ≤ L, (a = 0 ∨ a = L ∨ c = 0 ∨ c = L) →
    f (A t a b c 0 * A (t + 1) a b c 2 * (A t a (b + 1) c 0)⁻¹ * (A t a b c 2)⁻¹) ≤ ε
  p03 : ∀ t < L, ∀ a ≤ L, ∀ b ≤ L, ∀ c < L, (a = 0 ∨ a = L ∨ b = 0 ∨ b = L) →
    f (A t a b c 0 * A (t + 1) a b c 3 * (A t a b (c + 1) 0)⁻¹ * (A t a b c 3)⁻¹) ≤ ε

/-- **(3) `sideGauge`.** On the bottom to the foot of the point, then up along the direction `0`. -/
def sideGauge (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (t a b c : ℕ) : G :=
  sliceGauge (A 0) a b c * lineProd (fun i ↦ A i a b c 0) t

/-- **(3) `topGauge`.** Up the edge at the corner, then on the top to the point. -/
def topGauge (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (L a b c : ℕ) : G :=
  lineProd (fun i ↦ A i 0 0 0 0) L * sliceGauge (A L) a b c

theorem sideGauge_succ (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (t a b c : ℕ) :
    sideGauge A (t + 1) a b c = sideGauge A t a b c * A t a b c 0 :=
  (mul_assoc _ _ _).symm

theorem sideGauge_zero (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (a b c : ℕ) :
    sideGauge A 0 a b c = sliceGauge (A 0) a b c := mul_one _

/-- Going up a side: the defect of a link grows by `ε` at each step. -/
theorem ConjLength.side_le (hf : ConjLength f) {A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G}
    {a b c a' b' c' : ℕ} {μ : Fin 4} {d : ℝ}
    (h : ∀ t < L, f (A t a b c 0 * A (t + 1) a b c μ * (A t a' b' c' 0)⁻¹ *
      (A t a b c μ)⁻¹) ≤ ε)
    (h0 : f (sliceGauge (A 0) a b c * A 0 a b c μ * (sliceGauge (A 0) a' b' c')⁻¹) ≤ d) :
    ∀ t ≤ L, f (sideGauge A t a b c * A t a b c μ * (sideGauge A t a' b' c')⁻¹) ≤
      d + t * ε := by
  intro t ht
  refine hf.column_le (p := fun t ↦ sideGauge A t a b c) (p' := fun t ↦ sideGauge A t a' b' c')
    (V := fun t ↦ A t a b c 0) (V' := fun t ↦ A t a' b' c' 0) (X := fun t ↦ A t a b c μ)
    (fun t ↦ sideGauge_succ A t a b c) (fun t ↦ sideGauge_succ A t a' b' c') (T := L)
    (fun t ht ↦ ?_) ?_ t ht
  · have k := hf.inv (A t a b c 0 * A (t + 1) a b c μ * (A t a' b' c' 0)⁻¹ * (A t a b c μ)⁻¹)
    have e : (A t a b c 0 * A (t + 1) a b c μ * (A t a' b' c' 0)⁻¹ * (A t a b c μ)⁻¹)⁻¹ =
        A t a b c μ * A t a' b' c' 0 * (A (t + 1) a b c μ)⁻¹ * (A t a b c 0)⁻¹ := by group
    rw [e] at k
    exact k.le.trans (h t ht)
  · rw [sideGauge_zero, sideGauge_zero]
    exact h0

/-- A left factor that is the same at both ends does not change the defect. -/
theorem ConjLength.top_le (hf : ConjLength f) {A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G}
    {a b c a' b' c' : ℕ} {X : G} {d : ℝ}
    (h : f (sliceGauge (A L) a b c * X * (sliceGauge (A L) a' b' c')⁻¹) ≤ d) :
    f (topGauge A L a b c * X * (topGauge A L a' b' c')⁻¹) ≤ d := by
  have e : topGauge A L a b c * X * (topGauge A L a' b' c')⁻¹ =
      lineProd (fun i ↦ A i 0 0 0 0) L *
        (sliceGauge (A L) a b c * X * (sliceGauge (A L) a' b' c')⁻¹) *
        (lineProd (fun i ↦ A i 0 0 0 0) L)⁻¹ := by
    unfold topGauge
    group
  rw [e, hf.conj]
  exact h

theorem natCast_mul_le {n L : ℕ} (h : n ≤ L) {ε : ℝ} (hε : 0 ≤ ε) : (n : ℝ) * ε ≤ L * ε :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hε

section Bounds

variable {A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G} {t a b c : ℕ}

theorem SurfaceClean.side_one (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a < L) (hb : b ≤ L) (hc : c ≤ L)
    (hs : b = 0 ∨ b = L ∨ c = 0 ∨ c = L) :
    f (sideGauge A t a b c * A t a b c 1 * (sideGauge A t (a + 1) b c)⁻¹) ≤ 3 * L * ε := by
  have h := hf.side_le (A := A) (μ := 1) (fun t ht ↦ hA.p01 t ht a ha b hb c hc hs)
    (hA.bottom.one hf ha hb c hc) t ht
  linarith [natCast_mul_le ht hε, natCast_mul_le hb hε, natCast_mul_le hc hε]

theorem SurfaceClean.side_two (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a ≤ L) (hb : b < L) (hc : c ≤ L)
    (hs : a = 0 ∨ a = L ∨ c = 0 ∨ c = L) :
    f (sideGauge A t a b c * A t a b c 2 * (sideGauge A t a (b + 1) c)⁻¹) ≤ 3 * L * ε := by
  have h := hf.side_le (A := A) (μ := 2) (fun t ht ↦ hA.p02 t ht a ha b hb c hc hs)
    (hA.bottom.two hf ha hb c hc) t ht
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  linarith [natCast_mul_le ht hε, natCast_mul_le hc hε]

theorem SurfaceClean.side_three (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a ≤ L) (hb : b ≤ L) (hc : c < L)
    (hs : a = 0 ∨ a = L ∨ b = 0 ∨ b = L) :
    f (sideGauge A t a b c * A t a b c 3 * (sideGauge A t a b (c + 1))⁻¹) ≤ 3 * L * ε := by
  have h := hf.side_le (A := A) (μ := 3) (fun t ht ↦ hA.p03 t ht a ha b hb c hc hs)
    (SliceClean.three hf (A 0) a b c).le t ht
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  linarith [natCast_mul_le ht hε]

theorem SurfaceClean.top_one (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a < L) (hb : b ≤ L) (hc : c ≤ L) :
    f (topGauge A L a b c * A L a b c 1 * (topGauge A L (a + 1) b c)⁻¹) ≤ 2 * L * ε := by
  have h := hf.top_le (hA.top.one hf ha hb c hc)
  linarith [natCast_mul_le hb hε, natCast_mul_le hc hε]

theorem SurfaceClean.top_two (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a ≤ L) (hb : b < L) (hc : c ≤ L) :
    f (topGauge A L a b c * A L a b c 2 * (topGauge A L a (b + 1) c)⁻¹) ≤ 2 * L * ε := by
  have h := hf.top_le (hA.top.two hf ha hb c hc)
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  linarith [natCast_mul_le hc hε]

theorem SurfaceClean.top_three (hf : ConjLength f) (hε : 0 ≤ ε) :
    f (topGauge A L a b c * A L a b c 3 * (topGauge A L a b (c + 1))⁻¹) ≤ 2 * L * ε := by
  have h := hf.top_le (SliceClean.three hf (A L) a b c).le
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  linarith

/-! ## Section 4. The two gauges on their common sphere -/

/-- **(4) `gapOf`.** The two gauges at one point of the top. -/
def gapOf (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (L a b c : ℕ) : G :=
  sideGauge A L a b c * (topGauge A L a b c)⁻¹

theorem gapOf_zero (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (L : ℕ) : gapOf A L 0 0 0 = 1 := by
  unfold gapOf sideGauge topGauge
  rw [sliceGauge_zero, sliceGauge_zero, one_mul, mul_one, mul_inv_cancel]

theorem SurfaceClean.gap_one (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a < L) (hb : b ≤ L) (hc : c ≤ L) (hs : b = 0 ∨ b = L ∨ c = 0 ∨ c = L) :
    f (gapOf A L (a + 1) b c) ≤ f (gapOf A L a b c) + 5 * L * ε := by
  have h := hf.compare (sideGauge A L a b c) (sideGauge A L (a + 1) b c) (topGauge A L a b c)
    (topGauge A L (a + 1) b c) (A L a b c 1)
  have k1 := hA.side_one hf hε le_rfl ha hb hc hs
  have k2 := hA.top_one hf hε ha hb hc
  unfold gapOf
  linarith

theorem SurfaceClean.gap_two (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a ≤ L) (hb : b < L) (hc : c ≤ L) (hs : a = 0 ∨ a = L ∨ c = 0 ∨ c = L) :
    f (gapOf A L a (b + 1) c) ≤ f (gapOf A L a b c) + 5 * L * ε := by
  have h := hf.compare (sideGauge A L a b c) (sideGauge A L a (b + 1) c) (topGauge A L a b c)
    (topGauge A L a (b + 1) c) (A L a b c 2)
  have k1 := hA.side_two hf hε le_rfl ha hb hc hs
  have k2 := hA.top_two hf hε ha hb hc
  unfold gapOf
  linarith

theorem SurfaceClean.gap_three (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a ≤ L) (hb : b ≤ L) (hc : c < L) (hs : a = 0 ∨ a = L ∨ b = 0 ∨ b = L) :
    f (gapOf A L a b (c + 1)) ≤ f (gapOf A L a b c) + 5 * L * ε := by
  have h := hf.compare (sideGauge A L a b c) (sideGauge A L a b (c + 1)) (topGauge A L a b c)
    (topGauge A L a b (c + 1)) (A L a b c 3)
  have k1 := hA.side_three hf hε le_rfl ha hb hc hs
  have k2 := SurfaceClean.top_three (A := A) (L := L) (a := a) (b := b) (c := c) hf hε
  unfold gapOf
  linarith

/-- **(4) `SurfaceClean.gap_le`.** THE TWO GAUGES AGREE WITHIN `15 L² ε` on the sphere where the top
    meets the sides: every point of the surface of the cube `[0, L]³` is reached from its corner by
    at most `3 L` steps on that surface. -/
theorem SurfaceClean.gap_le (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L)
    (hs : a = 0 ∨ a = L ∨ b = 0 ∨ b = L ∨ c = 0 ∨ c = L) :
    f (gapOf A L a b c) ≤ 15 * (L : ℝ) ^ 2 * ε := by
  have z : f (gapOf A L 0 0 0) = 0 := by rw [gapOf_zero, hf.one]
  have hS : 0 ≤ 5 * (L : ℝ) * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg L)) hε
  have k1 : ∀ a ≤ L, f (gapOf A L a 0 0) ≤ a * (5 * L * ε) := by
    intro a ha
    have h : f (gapOf A L a 0 0) ≤ f (gapOf A L 0 0 0) + a * (5 * L * ε) :=
      le_add_mul_of_step (u := fun a ↦ f (gapOf A L a 0 0)) (fun n hn ↦
        hA.gap_one hf hε hn (Nat.zero_le L) (Nat.zero_le L) (Or.inl rfl)) a ha
    linarith
  have k2 : ∀ a ≤ L, ∀ b ≤ L, f (gapOf A L a b 0) ≤ a * (5 * L * ε) + b * (5 * L * ε) := by
    intro a ha b hb
    have h : f (gapOf A L a b 0) ≤ f (gapOf A L a 0 0) + b * (5 * L * ε) :=
      le_add_mul_of_step (u := fun b ↦ f (gapOf A L a b 0)) (fun n hn ↦
        hA.gap_two hf hε ha hn (Nat.zero_le L) (Or.inr (Or.inr (Or.inl rfl)))) b hb
    linarith [k1 a ha]
  have k3 : ∀ a ≤ L, ∀ b ≤ L, (a = 0 ∨ a = L ∨ b = 0 ∨ b = L) → ∀ c ≤ L,
      f (gapOf A L a b c) ≤ a * (5 * L * ε) + b * (5 * L * ε) + c * (5 * L * ε) := by
    intro a ha b hb hs c hc
    have h : f (gapOf A L a b c) ≤ f (gapOf A L a b 0) + c * (5 * L * ε) :=
      le_add_mul_of_step (u := fun c ↦ f (gapOf A L a b c)) (fun n hn ↦
        hA.gap_three hf hε ha hb hn hs) c hc
    linarith [k2 a ha b hb]
  have k4 : ∀ a ≤ L, ∀ b ≤ L,
      f (gapOf A L a b L) ≤ a * (5 * L * ε) + b * (5 * L * ε) + L * (5 * L * ε) := by
    intro a ha b hb
    have h : f (gapOf A L a b L) ≤ f (gapOf A L a 0 L) + b * (5 * L * ε) :=
      le_add_mul_of_step (u := fun b ↦ f (gapOf A L a b L)) (fun n hn ↦
        hA.gap_two hf hε ha hn le_rfl (Or.inr (Or.inr (Or.inr rfl)))) b hb
    have k := k3 a ha 0 (Nat.zero_le L) (Or.inr (Or.inr (Or.inl rfl))) L le_rfl
    rw [Nat.cast_zero, zero_mul, add_zero] at k
    linarith
  have key : f (gapOf A L a b c) ≤ a * (5 * L * ε) + b * (5 * L * ε) + c * (5 * L * ε) := by
    rcases hs with h | h | h | h | h | h
    · exact k3 a ha b hb (Or.inl h) c hc
    · exact k3 a ha b hb (Or.inr (Or.inl h)) c hc
    · exact k3 a ha b hb (Or.inr (Or.inr (Or.inl h))) c hc
    · exact k3 a ha b hb (Or.inr (Or.inr (Or.inr h))) c hc
    · have k := k2 a ha b hb
      rw [h, Nat.cast_zero, zero_mul, add_zero]
      exact k
    · have k := k4 a ha b hb
      rw [h]
      exact k
  have q1 := natCast_mul_le ha hS
  have q2 := natCast_mul_le hb hS
  have q3 := natCast_mul_le hc hS
  have e : (L : ℝ) * (5 * L * ε) + L * (5 * L * ε) + L * (5 * L * ε) =
      15 * (L : ℝ) ^ 2 * ε := by ring
  linarith

/-! ## Section 5. One gauge for the whole cube -/

/-- **(5) `cubeGauge`.** The gauge of the top at the inner points of the top, the gauge of the sides
    at every other point. -/
def cubeGauge (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) (L t a b c : ℕ) : G :=
  if t = L ∧ (0 < a ∧ a < L) ∧ (0 < b ∧ b < L) ∧ 0 < c ∧ c < L then topGauge A L a b c
  else sideGauge A t a b c

theorem cubeGauge_top (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G)
    (h : t = L ∧ (0 < a ∧ a < L) ∧ (0 < b ∧ b < L) ∧ 0 < c ∧ c < L) :
    cubeGauge A L t a b c = topGauge A L a b c := ite_eq_left h

theorem cubeGauge_side (A : ℕ → ℕ → ℕ → ℕ → Fin 4 → G)
    (h : ¬(t = L ∧ (0 < a ∧ a < L) ∧ (0 < b ∧ b < L) ∧ 0 < c ∧ c < L)) :
    cubeGauge A L t a b c = sideGauge A t a b c := ite_eq_right h

theorem two_fifteen_le {L : ℕ} {ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) :
    2 * (L : ℝ) * ε + 15 * (L : ℝ) ^ 2 * ε ≤ 17 * (L : ℝ) ^ 2 * ε ∧
      3 * (L : ℝ) * ε ≤ 17 * (L : ℝ) ^ 2 * ε ∧ 0 ≤ 17 * (L : ℝ) ^ 2 * ε := by
  have h1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hε
  have h4 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The links along the direction `0`, on the sides: no defect. -/
theorem SurfaceClean.cube_zero (hf : ConjLength f) (hε : 0 ≤ ε) (ht : t < L)
    (hs : a = 0 ∨ a = L ∨ b = 0 ∨ b = L ∨ c = 0 ∨ c = L) :
    f (cubeGauge A L t a b c * A t a b c 0 * (cubeGauge A L (t + 1) a b c)⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have n1 : cubeGauge A L t a b c = sideGauge A t a b c := cubeGauge_side A (by omega)
  have n2 : cubeGauge A L (t + 1) a b c = sideGauge A (t + 1) a b c :=
    cubeGauge_side A (by omega)
  rw [n1, n2, sideGauge_succ, mul_inv_cancel, hf.one]
  exact (two_fifteen_le (Nat.zero_lt_of_lt ht) hε).2.2

/-- The links of the top along the direction `1` that lie on no side. -/
theorem SurfaceClean.cube_top_one (hA : SurfaceClean f ε L A) (hf : ConjLength f)
    (hε : 0 ≤ ε) (ha : a < L) (hb : 0 < b ∧ b < L) (hc : 0 < c ∧ c < L) :
    f (cubeGauge A L L a b c * A L a b c 1 * (cubeGauge A L L (a + 1) b c)⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have he : 0 ≤ 15 * (L : ℝ) ^ 2 * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hε
  have hd := hA.top_one hf hε ha hb.2.le hc.2.le
  have key : f (cubeGauge A L L a b c * A L a b c 1 * (cubeGauge A L L (a + 1) b c)⁻¹) ≤
      2 * (L : ℝ) * ε + 15 * (L : ℝ) ^ 2 * ε := by
    refine hf.mixed_le (p := sideGauge A L a b c) (p' := sideGauge A L (a + 1) b c) he hd ?_
    by_cases h1 : a = 0
    · exact Or.inr (Or.inr ⟨cubeGauge_side A (by omega), cubeGauge_top A (by omega),
        hA.gap_le hf hε ha.le hb.2.le hc.2.le (Or.inl h1)⟩)
    · by_cases h2 : a + 1 = L
      · exact Or.inr (Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_side A (by omega),
          hA.gap_le hf hε ha hb.2.le hc.2.le (Or.inr (Or.inl h2))⟩)
      · exact Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_top A (by omega)⟩
  linarith [q.1]

/-- The links of the surface along the direction `1`. -/
theorem SurfaceClean.cube_one (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a < L) (hb : b ≤ L) (hc : c ≤ L)
    (hs : t = 0 ∨ t = L ∨ b = 0 ∨ b = L ∨ c = 0 ∨ c = L) :
    f (cubeGauge A L t a b c * A t a b c 1 * (cubeGauge A L t (a + 1) b c)⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  by_cases hside : b = 0 ∨ b = L ∨ c = 0 ∨ c = L
  · have n1 : cubeGauge A L t a b c = sideGauge A t a b c := cubeGauge_side A (by omega)
    have n2 : cubeGauge A L t (a + 1) b c = sideGauge A t (a + 1) b c :=
      cubeGauge_side A (by omega)
    rw [n1, n2]
    exact (hA.side_one hf hε ht ha hb hc hside).trans q.2.1
  · by_cases htop : t = L
    · rw [htop]
      exact hA.cube_top_one hf hε ha ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · have h00 : t = 0 := by omega
      have n1 : cubeGauge A L 0 a b c = sideGauge A 0 a b c := cubeGauge_side A (by omega)
      have n2 : cubeGauge A L 0 (a + 1) b c = sideGauge A 0 (a + 1) b c :=
        cubeGauge_side A (by omega)
      rw [h00, n1, n2, sideGauge_zero, sideGauge_zero]
      have k := hA.bottom.one hf ha hb c hc
      refine le_trans ?_ q.2.1
      linarith [natCast_mul_le hb hε, natCast_mul_le hc hε]

/-- The links of the top along the direction `2` that lie on no side. -/
theorem SurfaceClean.cube_top_two (hA : SurfaceClean f ε L A) (hf : ConjLength f)
    (hε : 0 ≤ ε) (ha : 0 < a ∧ a < L) (hb : b < L) (hc : 0 < c ∧ c < L) :
    f (cubeGauge A L L a b c * A L a b c 2 * (cubeGauge A L L a (b + 1) c)⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have he : 0 ≤ 15 * (L : ℝ) ^ 2 * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hε
  have hd := hA.top_two hf hε ha.2.le hb hc.2.le
  have key : f (cubeGauge A L L a b c * A L a b c 2 * (cubeGauge A L L a (b + 1) c)⁻¹) ≤
      2 * (L : ℝ) * ε + 15 * (L : ℝ) ^ 2 * ε := by
    refine hf.mixed_le (p := sideGauge A L a b c) (p' := sideGauge A L a (b + 1) c) he hd ?_
    by_cases h1 : b = 0
    · exact Or.inr (Or.inr ⟨cubeGauge_side A (by omega), cubeGauge_top A (by omega),
        hA.gap_le hf hε ha.2.le hb.le hc.2.le (Or.inr (Or.inr (Or.inl h1)))⟩)
    · by_cases h2 : b + 1 = L
      · exact Or.inr (Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_side A (by omega),
          hA.gap_le hf hε ha.2.le hb hc.2.le (Or.inr (Or.inr (Or.inr (Or.inl h2))))⟩)
      · exact Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_top A (by omega)⟩
  linarith [q.1]

/-- The links of the surface along the direction `2`. -/
theorem SurfaceClean.cube_two (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a ≤ L) (hb : b < L) (hc : c ≤ L)
    (hs : t = 0 ∨ t = L ∨ a = 0 ∨ a = L ∨ c = 0 ∨ c = L) :
    f (cubeGauge A L t a b c * A t a b c 2 * (cubeGauge A L t a (b + 1) c)⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  by_cases hside : a = 0 ∨ a = L ∨ c = 0 ∨ c = L
  · have n1 : cubeGauge A L t a b c = sideGauge A t a b c := cubeGauge_side A (by omega)
    have n2 : cubeGauge A L t a (b + 1) c = sideGauge A t a (b + 1) c :=
      cubeGauge_side A (by omega)
    rw [n1, n2]
    exact (hA.side_two hf hε ht ha hb hc hside).trans q.2.1
  · by_cases htop : t = L
    · rw [htop]
      exact hA.cube_top_two hf hε ⟨by omega, by omega⟩ hb ⟨by omega, by omega⟩
    · have h00 : t = 0 := by omega
      have n1 : cubeGauge A L 0 a b c = sideGauge A 0 a b c := cubeGauge_side A (by omega)
      have n2 : cubeGauge A L 0 a (b + 1) c = sideGauge A 0 a (b + 1) c :=
        cubeGauge_side A (by omega)
      rw [h00, n1, n2, sideGauge_zero, sideGauge_zero]
      have k := hA.bottom.two hf ha hb c hc
      refine le_trans ?_ q.2.1
      linarith [natCast_mul_le hc hε]

/-- The links of the top along the direction `3` that lie on no side. -/
theorem SurfaceClean.cube_top_three (hA : SurfaceClean f ε L A) (hf : ConjLength f)
    (hε : 0 ≤ ε) (ha : 0 < a ∧ a < L) (hb : 0 < b ∧ b < L) (hc : c < L) :
    f (cubeGauge A L L a b c * A L a b c 3 * (cubeGauge A L L a b (c + 1))⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have he : 0 ≤ 15 * (L : ℝ) ^ 2 * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hε
  have hd := SurfaceClean.top_three (A := A) (L := L) (a := a) (b := b) (c := c) hf hε
  have key : f (cubeGauge A L L a b c * A L a b c 3 * (cubeGauge A L L a b (c + 1))⁻¹) ≤
      2 * (L : ℝ) * ε + 15 * (L : ℝ) ^ 2 * ε := by
    refine hf.mixed_le (p := sideGauge A L a b c) (p' := sideGauge A L a b (c + 1)) he hd ?_
    by_cases h1 : c = 0
    · exact Or.inr (Or.inr ⟨cubeGauge_side A (by omega), cubeGauge_top A (by omega),
        hA.gap_le hf hε ha.2.le hb.2.le hc.le (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))⟩)
    · by_cases h2 : c + 1 = L
      · exact Or.inr (Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_side A (by omega),
          hA.gap_le hf hε ha.2.le hb.2.le hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))⟩)
      · exact Or.inl ⟨cubeGauge_top A (by omega), cubeGauge_top A (by omega)⟩
  linarith [q.1]

/-- The links of the surface along the direction `3`. -/
theorem SurfaceClean.cube_three (hA : SurfaceClean f ε L A) (hf : ConjLength f) (hε : 0 ≤ ε)
    (ht : t ≤ L) (ha : a ≤ L) (hb : b ≤ L) (hc : c < L)
    (hs : t = 0 ∨ t = L ∨ a = 0 ∨ a = L ∨ b = 0 ∨ b = L) :
    f (cubeGauge A L t a b c * A t a b c 3 * (cubeGauge A L t a b (c + 1))⁻¹) ≤
      17 * (L : ℝ) ^ 2 * ε := by
  have hL : 0 < L := by omega
  have q := two_fifteen_le hL hε
  have h0 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  by_cases hside : a = 0 ∨ a = L ∨ b = 0 ∨ b = L
  · have n1 : cubeGauge A L t a b c = sideGauge A t a b c := cubeGauge_side A (by omega)
    have n2 : cubeGauge A L t a b (c + 1) = sideGauge A t a b (c + 1) :=
      cubeGauge_side A (by omega)
    rw [n1, n2]
    exact (hA.side_three hf hε ht ha hb hc hside).trans q.2.1
  · by_cases htop : t = L
    · rw [htop]
      exact hA.cube_top_three hf hε ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc
    · have h00 : t = 0 := by omega
      have n1 : cubeGauge A L 0 a b c = sideGauge A 0 a b c := cubeGauge_side A (by omega)
      have n2 : cubeGauge A L 0 a b (c + 1) = sideGauge A 0 a b (c + 1) :=
        cubeGauge_side A (by omega)
      rw [h00, n1, n2, sideGauge_zero, sideGauge_zero]
      have k := (SliceClean.three hf (A 0) a b c).le
      refine le_trans ?_ q.2.1
      linarith

end Bounds

end Cube

/-! ## Section 6. The repair of a cube of the torus -/

section Torus

variable {N : Fin 4 → ℕ}

/-- The site with the natural coordinates `t`, `a`, `b`, `c` from the corner `x₀`. -/
def cornerSite (x₀ : Site4D N) (t a b c : ℕ) : Site4D N := x₀ + siteOfNat4D t a b c

/-- The links of a field in natural coordinates from the corner `x₀`. -/
def cornerField {G : Type*} (U : Link4D N → G) (x₀ : Site4D N) (t a b c : ℕ) (μ : Fin 4) : G :=
  U (cornerSite x₀ t a b c, μ)

/-- The coordinates of a site from the corner `x₀`. -/
def relCoord (x₀ x : Site4D N) (μ : Fin 4) : ℕ := (x μ - x₀ μ).val

theorem shift_cornerSite (x₀ : Site4D N) (t a b c : ℕ) :
    shiftSite4D (cornerSite x₀ t a b c) 0 = cornerSite x₀ (t + 1) a b c ∧
    shiftSite4D (cornerSite x₀ t a b c) 1 = cornerSite x₀ t (a + 1) b c ∧
    shiftSite4D (cornerSite x₀ t a b c) 2 = cornerSite x₀ t a (b + 1) c ∧
    shiftSite4D (cornerSite x₀ t a b c) 3 = cornerSite x₀ t a b (c + 1) := by
  unfold cornerSite
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shiftSite4D_eq_add_unitSite, add_assoc, ← shiftSite4D_eq_add_unitSite,
      shiftSite4D_siteOfNat4D_0]
  · rw [shiftSite4D_eq_add_unitSite, add_assoc, ← shiftSite4D_eq_add_unitSite,
      shiftSite4D_siteOfNat4D_1]
  · rw [shiftSite4D_eq_add_unitSite, add_assoc, ← shiftSite4D_eq_add_unitSite,
      shiftSite4D_siteOfNat4D_2]
  · rw [shiftSite4D_eq_add_unitSite, add_assoc, ← shiftSite4D_eq_add_unitSite,
      shiftSite4D_siteOfNat4D_3]

theorem cornerSite_relCoord [∀ μ, NeZero (N μ)] (x₀ x : Site4D N) :
    cornerSite x₀ (relCoord x₀ x 0) (relCoord x₀ x 1) (relCoord x₀ x 2) (relCoord x₀ x 3) =
      x := by
  have h := siteOfNat4D_val_eq (x - x₀)
  change x₀ + siteOfNat4D ((x - x₀) 0).val ((x - x₀) 1).val ((x - x₀) 2).val
    ((x - x₀) 3).val = x
  rw [h, add_sub_cancel]

theorem relCoord_cornerSite (x₀ : Site4D N) {L t a b c : ℕ} (hN : ∀ μ, L < N μ) (ht : t ≤ L)
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) :
    relCoord x₀ (cornerSite x₀ t a b c) 0 = t ∧ relCoord x₀ (cornerSite x₀ t a b c) 1 = a ∧
      relCoord x₀ (cornerSite x₀ t a b c) 2 = b ∧ relCoord x₀ (cornerSite x₀ t a b c) 3 = c := by
  have k : ∀ (μ : Fin 4) (n : ℕ), n ≤ L → siteOfNat4D (N := N) t a b c μ = (n : ZMod (N μ)) →
      relCoord x₀ (cornerSite x₀ t a b c) μ = n := by
    intro μ n hn h
    change (x₀ μ + siteOfNat4D (N := N) t a b c μ - x₀ μ).val = n
    rw [add_sub_cancel_left, h, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt hn (hN μ))]
  exact ⟨k 0 t ht rfl, k 1 a ha rfl, k 2 b hb rfl, k 3 c hc rfl⟩

theorem relCoord_shift_ne (x₀ x : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) :
    relCoord x₀ (shiftSite4D x μ) ν = relCoord x₀ x ν := by
  unfold relCoord shiftSite4D
  rw [Function.update_of_ne h]

theorem relCoord_shift_self [∀ μ, NeZero (N μ)] (x₀ x : Site4D N) (μ : Fin 4) :
    relCoord x₀ (shiftSite4D x μ) μ = (relCoord x₀ x μ + 1) % N μ := by
  unfold relCoord shiftSite4D
  have e : x μ + 1 - x₀ μ = x μ - x₀ μ + 1 := by ring
  rw [Function.update_self, e, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- One step ahead: the coordinate grows by one, or it comes back to zero. -/
theorem relCoord_shift_cases [∀ μ, NeZero (N μ)] (x₀ x : Site4D N) (μ : Fin 4) :
    relCoord x₀ x μ + 1 < N μ ∧ relCoord x₀ (shiftSite4D x μ) μ = relCoord x₀ x μ + 1 ∨
      relCoord x₀ x μ + 1 = N μ ∧ relCoord x₀ (shiftSite4D x μ) μ = 0 := by
  have h : relCoord x₀ x μ < N μ := ZMod.val_lt _
  rw [relCoord_shift_self]
  rcases Nat.lt_or_ge (relCoord x₀ x μ + 1) (N μ) with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · have h2 : relCoord x₀ x μ + 1 = N μ := by omega
    exact Or.inr ⟨h2, by rw [h2, Nat.mod_self]⟩

/-- **(6) `InsideLink`.** The links with both ends in the cube `x₀ + [0, L]⁴`. -/
def InsideLink (x₀ : Site4D N) (L : ℕ) (ℓ : Link4D N) : Prop :=
  (∀ k, relCoord x₀ ℓ.1 k ≤ L) ∧ relCoord x₀ ℓ.1 ℓ.2 < L

section Repair

variable {G : Type*} [Group G]

/-- **(6) `cubeTurn`.** The gauge of the cube at a site. -/
def cubeTurn (U : Link4D N → G) (x₀ : Site4D N) (L : ℕ) (x : Site4D N) : G :=
  cubeGauge (cornerField U x₀) L (relCoord x₀ x 0) (relCoord x₀ x 1) (relCoord x₀ x 2)
    (relCoord x₀ x 3)

open Classical in
/-- **(6) `cubeRepair`.** THE REPAIR OF A CUBE: the links with both ends in the cube become a pure
    gauge, every other link is kept. -/
def cubeRepair (x₀ : Site4D N) (L : ℕ) (U : Link4D N → G) : Link4D N → G := fun ℓ ↦
  if InsideLink x₀ L ℓ then (cubeTurn U x₀ L ℓ.1)⁻¹ * cubeTurn U x₀ L (shiftSite4D ℓ.1 ℓ.2)
  else U ℓ

theorem cubeRepair_inside {x₀ : Site4D N} {L : ℕ} (U : Link4D N → G) {ℓ : Link4D N}
    (h : InsideLink x₀ L ℓ) : cubeRepair x₀ L U ℓ =
      (cubeTurn U x₀ L ℓ.1)⁻¹ * cubeTurn U x₀ L (shiftSite4D ℓ.1 ℓ.2) := ite_eq_left h

theorem cubeRepair_outside {x₀ : Site4D N} {L : ℕ} (U : Link4D N → G) {ℓ : Link4D N}
    (h : ¬InsideLink x₀ L ℓ) : cubeRepair x₀ L U ℓ = U ℓ := ite_eq_right h

/-- **(6) `CleanSurface`.** Every plaquette with its four corners in the cube that lies on a side of
    the cube is at most `ε`. -/
def CleanSurface (f : G → ℝ) (ε : ℝ) (x₀ : Site4D N) (L : ℕ) (U : Link4D N → G) : Prop :=
  ∀ p : Plaquette4D N, (∀ k, relCoord x₀ p.1 k ≤ L) → relCoord x₀ p.1 p.2.1.1 < L →
    relCoord x₀ p.1 p.2.1.2 < L →
    (∃ k, k ≠ p.2.1.1 ∧ k ≠ p.2.1.2 ∧ (relCoord x₀ p.1 k = 0 ∨ relCoord x₀ p.1 k = L)) →
    f (plaquetteHolonomy4D U p) ≤ ε

/-- One plaquette of the surface in natural coordinates. -/
theorem CleanSurface.at_corner {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N} {L : ℕ} {U : Link4D N → G}
    (h : CleanSurface f ε x₀ L U) (hN : ∀ μ, L < N μ) {t a b c : ℕ} (ht : t ≤ L) (ha : a ≤ L)
    (hb : b ≤ L) (hc : c ≤ L) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (h1 : ![t, a, b, c] pq.1.1 < L) (h2 : ![t, a, b, c] pq.1.2 < L)
    (hs : ∃ k, k ≠ pq.1.1 ∧ k ≠ pq.1.2 ∧ (![t, a, b, c] k = 0 ∨ ![t, a, b, c] k = L)) :
    f (plaquetteHolonomy4D U (cornerSite x₀ t a b c, pq)) ≤ ε := by
  obtain ⟨r0, r1, r2, r3⟩ := relCoord_cornerSite x₀ hN ht ha hb hc
  have e : ∀ k, relCoord x₀ (cornerSite x₀ t a b c) k = ![t, a, b, c] k := by
    intro k
    match k with
    | 0 => exact r0
    | 1 => exact r1
    | 2 => exact r2
    | 3 => exact r3
  have hle : ∀ k, ![t, a, b, c] k ≤ L := by
    intro k
    match k with
    | 0 => exact ht
    | 1 => exact ha
    | 2 => exact hb
    | 3 => exact hc
  refine h (cornerSite x₀ t a b c, pq) (fun k ↦ ?_) ?_ ?_ ?_
  · rw [e]
    exact hle k
  · rw [e]
    exact h1
  · rw [e]
    exact h2
  · obtain ⟨k, k1, k2, k3⟩ := hs
    refine ⟨k, k1, k2, ?_⟩
    rw [e]
    exact k3

theorem CleanSurface.slice {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N} {L : ℕ} {U : Link4D N → G}
    (h : CleanSurface f ε x₀ L U) (hN : ∀ μ, L < N μ) {t : ℕ} (ht : t ≤ L)
    (hs : t = 0 ∨ t = L) : SliceClean f ε L (cornerField U x₀ t) where
  p12 a ha b hb c hc := by
    have k := h.at_corner hN ht ha.le hb.le hc ⟨(1, 2), by decide⟩ ha hb
      ⟨0, by decide, by decide, hs⟩
    obtain ⟨_, s1, s2, _⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 1) * U (shiftSite4D (cornerSite x₀ t a b c) 1, 2) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 2, 1))⁻¹ * (U (cornerSite x₀ t a b c, 2))⁻¹) ≤ ε at k
    rw [s1, s2] at k
    exact k
  p13 a ha b hb c hc := by
    have k := h.at_corner hN ht ha.le hb hc.le ⟨(1, 3), by decide⟩ ha hc
      ⟨0, by decide, by decide, hs⟩
    obtain ⟨_, s1, _, s3⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 1) * U (shiftSite4D (cornerSite x₀ t a b c) 1, 3) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 3, 1))⁻¹ * (U (cornerSite x₀ t a b c, 3))⁻¹) ≤ ε at k
    rw [s1, s3] at k
    exact k
  p23 a ha b hb c hc := by
    have k := h.at_corner hN ht ha hb.le hc.le ⟨(2, 3), by decide⟩ hb hc
      ⟨0, by decide, by decide, hs⟩
    obtain ⟨_, _, s2, s3⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 2) * U (shiftSite4D (cornerSite x₀ t a b c) 2, 3) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 3, 2))⁻¹ * (U (cornerSite x₀ t a b c, 3))⁻¹) ≤ ε at k
    rw [s2, s3] at k
    exact k

theorem CleanSurface.surfaceClean {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N} {L : ℕ}
    {U : Link4D N → G} (h : CleanSurface f ε x₀ L U) (hN : ∀ μ, L < N μ) :
    SurfaceClean f ε L (cornerField U x₀) where
  bottom := h.slice hN (Nat.zero_le L) (Or.inl rfl)
  top := h.slice hN le_rfl (Or.inr rfl)
  p01 t ht a ha b hb c hc hs := by
    have k := h.at_corner hN ht.le ha.le hb hc ⟨(0, 1), by decide⟩ ht ha (by
      rcases hs with h | h | h | h
      · exact ⟨2, by decide, by decide, Or.inl h⟩
      · exact ⟨2, by decide, by decide, Or.inr h⟩
      · exact ⟨3, by decide, by decide, Or.inl h⟩
      · exact ⟨3, by decide, by decide, Or.inr h⟩)
    obtain ⟨s0, s1, _, _⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 0) * U (shiftSite4D (cornerSite x₀ t a b c) 0, 1) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 1, 0))⁻¹ * (U (cornerSite x₀ t a b c, 1))⁻¹) ≤ ε at k
    rw [s0, s1] at k
    exact k
  p02 t ht a ha b hb c hc hs := by
    have k := h.at_corner hN ht.le ha hb.le hc ⟨(0, 2), by decide⟩ ht hb (by
      rcases hs with h | h | h | h
      · exact ⟨1, by decide, by decide, Or.inl h⟩
      · exact ⟨1, by decide, by decide, Or.inr h⟩
      · exact ⟨3, by decide, by decide, Or.inl h⟩
      · exact ⟨3, by decide, by decide, Or.inr h⟩)
    obtain ⟨s0, _, s2, _⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 0) * U (shiftSite4D (cornerSite x₀ t a b c) 0, 2) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 2, 0))⁻¹ * (U (cornerSite x₀ t a b c, 2))⁻¹) ≤ ε at k
    rw [s0, s2] at k
    exact k
  p03 t ht a ha b hb c hc hs := by
    have k := h.at_corner hN ht.le ha hb hc.le ⟨(0, 3), by decide⟩ ht hc (by
      rcases hs with h | h | h | h
      · exact ⟨1, by decide, by decide, Or.inl h⟩
      · exact ⟨1, by decide, by decide, Or.inr h⟩
      · exact ⟨2, by decide, by decide, Or.inl h⟩
      · exact ⟨2, by decide, by decide, Or.inr h⟩)
    obtain ⟨s0, _, _, s3⟩ := shift_cornerSite x₀ t a b c
    change f (U (cornerSite x₀ t a b c, 0) * U (shiftSite4D (cornerSite x₀ t a b c) 0, 3) *
      (U (shiftSite4D (cornerSite x₀ t a b c) 3, 0))⁻¹ * (U (cornerSite x₀ t a b c, 3))⁻¹) ≤ ε at k
    rw [s0, s3] at k
    exact k

theorem exists_fin4_iff {P : Fin 4 → Prop} : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨k, hk⟩
    match k, hk with
    | 0, h => exact Or.inl h
    | 1, h => exact Or.inr (Or.inl h)
    | 2, h => exact Or.inr (Or.inr (Or.inl h))
    | 3, h => exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

/-- The defect of a link of the surface in the gauge of the cube. -/
theorem CleanSurface.defect_le [∀ μ, NeZero (N μ)] {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N} {L : ℕ}
    {U : Link4D N → G} (h : CleanSurface f ε x₀ L U) (hf : ConjLength f) (hε : 0 ≤ ε)
    (hN : ∀ μ, L + 1 < N μ) (x : Site4D N) :
    ∀ μ : Fin 4, InsideLink x₀ L (x, μ) →
      (∃ k, k ≠ μ ∧ (relCoord x₀ x k = 0 ∨ relCoord x₀ x k = L)) →
      f (cubeTurn U x₀ L x * U (x, μ) * (cubeTurn U x₀ L (shiftSite4D x μ))⁻¹) ≤
        17 * (L : ℝ) ^ 2 * ε := by
  have hA := h.surfaceClean fun μ ↦ Nat.lt_of_succ_lt (hN μ)
  have hx := cornerSite_relCoord x₀ x
  have hU : ∀ μ, cornerField U x₀ (relCoord x₀ x 0) (relCoord x₀ x 1) (relCoord x₀ x 2)
      (relCoord x₀ x 3) μ = U (x, μ) := fun μ ↦ congrArg (fun y ↦ U (y, μ)) hx
  have hself : ∀ μ, relCoord x₀ x μ < L →
      relCoord x₀ (shiftSite4D x μ) μ = relCoord x₀ x μ + 1 := by
    intro μ hμ
    rcases relCoord_shift_cases x₀ x μ with h1 | h1
    · exact h1.2
    · have h2 := hN μ
      omega
  intro μ
  match μ with
  | 0 =>
    intro hin hs
    have hμ : relCoord x₀ x 0 < L := hin.2
    have hs' : relCoord x₀ x 1 = 0 ∨ relCoord x₀ x 1 = L ∨ relCoord x₀ x 2 = 0 ∨
        relCoord x₀ x 2 = L ∨ relCoord x₀ x 3 = 0 ∨ relCoord x₀ x 3 = L := by
      rcases exists_fin4_iff.1 hs with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact absurd rfl h1
      all_goals omega
    have k := SurfaceClean.cube_zero (A := cornerField U x₀) hf hε hμ hs'
    rw [hU 0] at k
    unfold cubeTurn
    rw [hself 0 hμ, relCoord_shift_ne x₀ x (by decide : (1 : Fin 4) ≠ 0),
      relCoord_shift_ne x₀ x (by decide : (2 : Fin 4) ≠ 0),
      relCoord_shift_ne x₀ x (by decide : (3 : Fin 4) ≠ 0)]
    exact k
  | 1 =>
    intro hin hs
    have hμ : relCoord x₀ x 1 < L := hin.2
    have b : ∀ k, relCoord x₀ x k ≤ L := hin.1
    have hs' : relCoord x₀ x 0 = 0 ∨ relCoord x₀ x 0 = L ∨ relCoord x₀ x 2 = 0 ∨
        relCoord x₀ x 2 = L ∨ relCoord x₀ x 3 = 0 ∨ relCoord x₀ x 3 = L := by
      rcases exists_fin4_iff.1 hs with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · omega
      · exact absurd rfl h1
      all_goals omega
    have k := hA.cube_one hf hε (b 0) hμ (b 2) (b 3) hs'
    rw [hU 1] at k
    unfold cubeTurn
    rw [hself 1 hμ, relCoord_shift_ne x₀ x (by decide : (0 : Fin 4) ≠ 1),
      relCoord_shift_ne x₀ x (by decide : (2 : Fin 4) ≠ 1),
      relCoord_shift_ne x₀ x (by decide : (3 : Fin 4) ≠ 1)]
    exact k
  | 2 =>
    intro hin hs
    have hμ : relCoord x₀ x 2 < L := hin.2
    have b : ∀ k, relCoord x₀ x k ≤ L := hin.1
    have hs' : relCoord x₀ x 0 = 0 ∨ relCoord x₀ x 0 = L ∨ relCoord x₀ x 1 = 0 ∨
        relCoord x₀ x 1 = L ∨ relCoord x₀ x 3 = 0 ∨ relCoord x₀ x 3 = L := by
      rcases exists_fin4_iff.1 hs with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
      · omega
      · omega
      · exact absurd rfl h1
      · omega
    have k := hA.cube_two hf hε (b 0) (b 1) hμ (b 3) hs'
    rw [hU 2] at k
    unfold cubeTurn
    rw [hself 2 hμ, relCoord_shift_ne x₀ x (by decide : (0 : Fin 4) ≠ 2),
      relCoord_shift_ne x₀ x (by decide : (1 : Fin 4) ≠ 2),
      relCoord_shift_ne x₀ x (by decide : (3 : Fin 4) ≠ 2)]
    exact k
  | 3 =>
    intro hin hs
    have hμ : relCoord x₀ x 3 < L := hin.2
    have b : ∀ k, relCoord x₀ x k ≤ L := hin.1
    have hs' : relCoord x₀ x 0 = 0 ∨ relCoord x₀ x 0 = L ∨ relCoord x₀ x 1 = 0 ∨
        relCoord x₀ x 1 = L ∨ relCoord x₀ x 2 = 0 ∨ relCoord x₀ x 2 = L := by
      rcases exists_fin4_iff.1 hs with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
      · omega
      · omega
      · omega
      · exact absurd rfl h1
    have k := hA.cube_three hf hε (b 0) (b 1) (b 2) hμ hs'
    rw [hU 3] at k
    unfold cubeTurn
    rw [hself 3 hμ, relCoord_shift_ne x₀ x (by decide : (0 : Fin 4) ≠ 3),
      relCoord_shift_ne x₀ x (by decide : (1 : Fin 4) ≠ 3),
      relCoord_shift_ne x₀ x (by decide : (2 : Fin 4) ≠ 3)]
    exact k

/-- The repaired link against the link that it replaces. -/
theorem CleanSurface.repair_link_le [∀ μ, NeZero (N μ)] {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N}
    {L : ℕ} {U : Link4D N → G} (h : CleanSurface f ε x₀ L U) (hf : ConjLength f) (hε : 0 ≤ ε)
    (hN : ∀ μ, L + 1 < N μ) {x : Site4D N} {μ : Fin 4} (hin : InsideLink x₀ L (x, μ))
    (hs : ∃ k, k ≠ μ ∧ (relCoord x₀ x k = 0 ∨ relCoord x₀ x k = L)) :
    f (cubeRepair x₀ L U (x, μ) * (U (x, μ))⁻¹) ≤ 17 * (L : ℝ) ^ 2 * ε := by
  have k := h.defect_le hf hε hN x μ hin hs
  have e : cubeRepair x₀ L U (x, μ) * (U (x, μ))⁻¹ = (cubeTurn U x₀ L x)⁻¹ *
      (cubeTurn U x₀ L x * U (x, μ) * (cubeTurn U x₀ L (shiftSite4D x μ))⁻¹)⁻¹ *
      ((cubeTurn U x₀ L x)⁻¹)⁻¹ := by
    rw [cubeRepair_inside U hin]
    change (cubeTurn U x₀ L x)⁻¹ * cubeTurn U x₀ L (shiftSite4D x μ) * (U (x, μ))⁻¹ = _
    group
  rw [e, hf.conj, hf.inv]
  exact k

/-- A link and a second direction: when it is inside. -/
theorem insideLink_iff {x₀ : Site4D N} {L : ℕ} {y : Site4D N} {μ ν : Fin 4} :
    InsideLink x₀ L (y, μ) ↔ (∀ k, k ≠ μ → k ≠ ν → relCoord x₀ y k ≤ L) ∧
      relCoord x₀ y ν ≤ L ∧ relCoord x₀ y μ < L := by
  constructor
  · intro h
    exact ⟨fun k _ _ ↦ h.1 k, h.1 ν, h.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun k ↦ ?_, h3⟩
    by_cases k1 : k = μ
    · rw [k1]
      exact h3.le
    · by_cases k2 : k = ν
      · rw [k2]
        exact h2
      · exact h1 k k1 k2

/-- **(6) `cubeRepair_plaquette_inside`.** THE REPAIRED FIELD IS FLAT INSIDE THE CUBE, whatever the
    field was there. -/
theorem cubeRepair_plaquette_inside [∀ μ, NeZero (N μ)] {x₀ : Site4D N} {L : ℕ}
    (hN : ∀ μ, L + 1 < N μ) (U : Link4D N → G) {p : Plaquette4D N}
    (hO : ∀ k, relCoord x₀ p.1 k ≤ L) (h1 : relCoord x₀ p.1 p.2.1.1 < L)
    (h2 : relCoord x₀ p.1 p.2.1.2 < L) :
    plaquetteHolonomy4D (cubeRepair x₀ L U) p = 1 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hlt
  change ∀ k, relCoord x₀ x k ≤ L at hO
  change relCoord x₀ x μ < L at h1
  change relCoord x₀ x ν < L at h2
  have hμ := hN μ
  have hν := hN ν
  have cμ := relCoord_shift_cases x₀ x μ
  have cν := relCoord_shift_cases x₀ x ν
  have eν := relCoord_shift_ne x₀ x hne.symm
  have eμ := relCoord_shift_ne x₀ x hne
  have i1 : InsideLink x₀ L (x, μ) := ⟨hO, h1⟩
  have i4 : InsideLink x₀ L (x, ν) := ⟨hO, h2⟩
  have i2 : InsideLink x₀ L (shiftSite4D x μ, ν) := by
    refine (insideLink_iff (ν := μ)).2 ⟨fun k _ k2 ↦ ?_, by omega, by omega⟩
    rw [relCoord_shift_ne x₀ x k2]
    exact hO k
  have i3 : InsideLink x₀ L (shiftSite4D x ν, μ) := by
    refine (insideLink_iff (ν := ν)).2 ⟨fun k _ k2 ↦ ?_, by omega, by omega⟩
    rw [relCoord_shift_ne x₀ x k2]
    exact hO k
  change cubeRepair x₀ L U (x, μ) * cubeRepair x₀ L U (shiftSite4D x μ, ν) *
    (cubeRepair x₀ L U (shiftSite4D x ν, μ))⁻¹ * (cubeRepair x₀ L U (x, ν))⁻¹ = 1
  rw [cubeRepair_inside U i1, cubeRepair_inside U i2, cubeRepair_inside U i3,
    cubeRepair_inside U i4]
  change (cubeTurn U x₀ L x)⁻¹ * cubeTurn U x₀ L (shiftSite4D x μ) *
    ((cubeTurn U x₀ L (shiftSite4D x μ))⁻¹ *
      cubeTurn U x₀ L (shiftSite4D (shiftSite4D x μ) ν)) *
    ((cubeTurn U x₀ L (shiftSite4D x ν))⁻¹ *
      cubeTurn U x₀ L (shiftSite4D (shiftSite4D x ν) μ))⁻¹ *
    ((cubeTurn U x₀ L x)⁻¹ * cubeTurn U x₀ L (shiftSite4D x ν))⁻¹ = 1
  rw [shiftSite4D_comm x hne]
  group

/-- One factor of a plaquette changed. -/
theorem ConjLength.plaquette_change {f : G → ℝ} (hf : ConjLength f) (u₁ u₂ u₃ u₄ : G) (d : ℝ) :
    (∀ w, f (w * u₁⁻¹) ≤ d → f (w * u₂ * u₃⁻¹ * u₄⁻¹) ≤ f (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) + d) ∧
    (∀ w, f (w * u₂⁻¹) ≤ d → f (u₁ * w * u₃⁻¹ * u₄⁻¹) ≤ f (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) + d) ∧
    (∀ w, f (w * u₃⁻¹) ≤ d → f (u₁ * u₂ * w⁻¹ * u₄⁻¹) ≤ f (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) + d) ∧
    (∀ w, f (w * u₄⁻¹) ≤ d → f (u₁ * u₂ * u₃⁻¹ * w⁻¹) ≤ f (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) + d) := by
  refine ⟨fun w h ↦ ?_, fun w h ↦ ?_, fun w h ↦ ?_, fun w h ↦ ?_⟩
  · have e : w * u₂ * u₃⁻¹ * u₄⁻¹ = (w * u₁⁻¹) * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by group
    have k := hf.mul (w * u₁⁻¹) (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)
    rw [e]
    linarith
  · have e : u₁ * w * u₃⁻¹ * u₄⁻¹ =
        (u₁ * (w * u₂⁻¹) * u₁⁻¹) * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) := by group
    have k := hf.mul (u₁ * (w * u₂⁻¹) * u₁⁻¹) (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)
    have k2 := hf.conj u₁ (w * u₂⁻¹)
    rw [e]
    linarith
  · have e : u₁ * u₂ * w⁻¹ * u₄⁻¹ =
        (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) * (u₄ * (w * u₃⁻¹)⁻¹ * u₄⁻¹) := by group
    have k := hf.mul (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) (u₄ * (w * u₃⁻¹)⁻¹ * u₄⁻¹)
    have k2 := hf.conj u₄ (w * u₃⁻¹)⁻¹
    have k3 := hf.inv (w * u₃⁻¹)
    rw [e]
    linarith
  · have e : u₁ * u₂ * u₃⁻¹ * w⁻¹ = (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) * (w * u₄⁻¹)⁻¹ := by group
    have k := hf.mul (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) (w * u₄⁻¹)⁻¹
    have k3 := hf.inv (w * u₄⁻¹)
    rw [e]
    linarith

/-- **(6) `cubeRepair_plaquette_le`.** THE PRICE OF THE REPAIR. If the plaquettes on the surface of
    the cube are at most `ε`, a repair of the cube raises no plaquette by more than `17 L² ε`,
    whatever the field is inside the cube. -/
theorem cubeRepair_plaquette_le [∀ μ, NeZero (N μ)] {f : G → ℝ} {ε : ℝ} {x₀ : Site4D N}
    {L : ℕ} {U : Link4D N → G} (h : CleanSurface f ε x₀ L U) (hf : ConjLength f) (hε : 0 ≤ ε)
    (hN : ∀ μ, L + 1 < N μ) (p : Plaquette4D N) :
    f (plaquetteHolonomy4D (cubeRepair x₀ L U) p) ≤
      f (plaquetteHolonomy4D U p) + 17 * (L : ℝ) ^ 2 * ε := by
  have hC : 0 ≤ 17 * (L : ℝ) ^ 2 * ε :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hε
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hlt
  have hμ := hN μ
  have hν := hN ν
  have cμ := relCoord_shift_cases x₀ x μ
  have cν := relCoord_shift_cases x₀ x ν
  have eν := relCoord_shift_ne x₀ x hne.symm
  have eμ := relCoord_shift_ne x₀ x hne
  have j1 := insideLink_iff (x₀ := x₀) (L := L) (y := x) (μ := μ) (ν := ν)
  have j4 := insideLink_iff (x₀ := x₀) (L := L) (y := x) (μ := ν) (ν := μ)
  have j2 := insideLink_iff (x₀ := x₀) (L := L) (y := shiftSite4D x μ) (μ := ν) (ν := μ)
  have j3 := insideLink_iff (x₀ := x₀) (L := L) (y := shiftSite4D x ν) (μ := μ) (ν := ν)
  change f (cubeRepair x₀ L U (x, μ) * cubeRepair x₀ L U (shiftSite4D x μ, ν) *
      (cubeRepair x₀ L U (shiftSite4D x ν, μ))⁻¹ * (cubeRepair x₀ L U (x, ν))⁻¹) ≤
    f (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) +
      17 * (L : ℝ) ^ 2 * ε
  have ch := hf.plaquette_change (U (x, μ)) (U (shiftSite4D x μ, ν)) (U (shiftSite4D x ν, μ))
    (U (x, ν)) (17 * (L : ℝ) ^ 2 * ε)
  by_cases hm : relCoord x₀ x μ < L
  · by_cases hn : relCoord x₀ x ν < L
    · by_cases hO : ∀ k, relCoord x₀ x k ≤ L
      · have k := cubeRepair_plaquette_inside hN U (p := (x, ⟨(μ, ν), hlt⟩)) hO hm hn
        have k' := hf.nonneg (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))
        have k2 : f (plaquetteHolonomy4D (cubeRepair x₀ L U) (x, ⟨(μ, ν), hlt⟩)) = 0 := by
          rw [k, hf.one]
        exact k2.le.trans (add_nonneg k' hC)
      · -- a coordinate off the cube: nothing changes
        have hO' : ¬∀ k, k ≠ μ → k ≠ ν → relCoord x₀ x k ≤ L := by
          intro h1
          refine hO fun k ↦ ?_
          by_cases k1 : k = μ
          · rw [k1]
            exact hm.le
          · by_cases k2 : k = ν
            · rw [k2]
              exact hn.le
            · exact h1 k k1 k2
        have o1 : ¬InsideLink x₀ L (x, μ) := fun i ↦ hO' (j1.1 i).1
        have o4 : ¬InsideLink x₀ L (x, ν) := fun i ↦ hO' fun k k1 k2 ↦ (j4.1 i).1 k k2 k1
        have o2 : ¬InsideLink x₀ L (shiftSite4D x μ, ν) := fun i ↦ hO' fun k k1 k2 ↦ by
          have k3 := (j2.1 i).1 k k2 k1
          rwa [relCoord_shift_ne x₀ x k1] at k3
        have o3 : ¬InsideLink x₀ L (shiftSite4D x ν, μ) := fun i ↦ hO' fun k k1 k2 ↦ by
          have k3 := (j3.1 i).1 k k1 k2
          rwa [relCoord_shift_ne x₀ x k2] at k3
        rw [cubeRepair_outside U o1, cubeRepair_outside U o2, cubeRepair_outside U o3,
          cubeRepair_outside U o4]
        linarith
    · have o4 : ¬InsideLink x₀ L (x, ν) := fun i ↦ hn (j4.1 i).2.2
      have o2 : ¬InsideLink x₀ L (shiftSite4D x μ, ν) := fun i ↦ by
        have k3 := (j2.1 i).2.2
        omega
      by_cases i1 : InsideLink x₀ L (x, μ)
      · have k1 := (j1.1 i1).2.1
        have o3 : ¬InsideLink x₀ L (shiftSite4D x ν, μ) := fun i ↦ by
          have k3 := (j3.1 i).2.1
          omega
        rw [cubeRepair_outside U o2, cubeRepair_outside U o3, cubeRepair_outside U o4]
        exact ch.1 _ (h.repair_link_le hf hε hN i1 ⟨ν, hne.symm, Or.inr (by omega)⟩)
      · by_cases i3 : InsideLink x₀ L (shiftSite4D x ν, μ)
        · have k3 := (j3.1 i3).2.1
          rw [cubeRepair_outside U i1, cubeRepair_outside U o2, cubeRepair_outside U o4]
          exact ch.2.2.1 _ (h.repair_link_le hf hε hN i3 ⟨ν, hne.symm, Or.inl (by omega)⟩)
        · rw [cubeRepair_outside U i1, cubeRepair_outside U o2, cubeRepair_outside U i3,
            cubeRepair_outside U o4]
          linarith
  · have o1 : ¬InsideLink x₀ L (x, μ) := fun i ↦ hm (j1.1 i).2.2
    have o3 : ¬InsideLink x₀ L (shiftSite4D x ν, μ) := fun i ↦ by
      have k3 := (j3.1 i).2.2
      omega
    by_cases i4 : InsideLink x₀ L (x, ν)
    · have k1 := (j4.1 i4).2.1
      have o2 : ¬InsideLink x₀ L (shiftSite4D x μ, ν) := fun i ↦ by
        have k3 := (j2.1 i).2.1
        omega
      rw [cubeRepair_outside U o1, cubeRepair_outside U o2, cubeRepair_outside U o3]
      exact ch.2.2.2 _ (h.repair_link_le hf hε hN i4 ⟨μ, hne, Or.inr (by omega)⟩)
    · by_cases i2 : InsideLink x₀ L (shiftSite4D x μ, ν)
      · have k3 := (j2.1 i2).2.1
        rw [cubeRepair_outside U o1, cubeRepair_outside U o3, cubeRepair_outside U i4]
        exact ch.2.1 _ (h.repair_link_le hf hε hN i2 ⟨μ, hne, Or.inl (by omega)⟩)
      · rw [cubeRepair_outside U o1, cubeRepair_outside U i2, cubeRepair_outside U o3,
          cubeRepair_outside U i4]
        linarith

/-! ## Section 7. The repair turns with the gauge, is continuous and reads the cube alone -/

/-- The gauge change `γ` between two fields in natural coordinates. -/
structure TurnedBy (γ : ℕ → ℕ → ℕ → ℕ → G) (A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) : Prop where
  e0 : ∀ t a b c, A' t a b c 0 = γ t a b c * A t a b c 0 * (γ (t + 1) a b c)⁻¹
  e1 : ∀ t a b c, A' t a b c 1 = γ t a b c * A t a b c 1 * (γ t (a + 1) b c)⁻¹
  e2 : ∀ t a b c, A' t a b c 2 = γ t a b c * A t a b c 2 * (γ t a (b + 1) c)⁻¹
  e3 : ∀ t a b c, A' t a b c 3 = γ t a b c * A t a b c 3 * (γ t a b (c + 1))⁻¹

theorem TurnedBy.slice {γ : ℕ → ℕ → ℕ → ℕ → G} {A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G}
    (h : TurnedBy γ A A') (t a b c : ℕ) :
    sliceGauge (A' t) a b c = γ t 0 0 0 * sliceGauge (A t) a b c * (γ t a b c)⁻¹ := by
  have k1 : lineProd (fun i ↦ A' t i 0 0 1) a =
      γ t 0 0 0 * lineProd (fun i ↦ A t i 0 0 1) a * (γ t a 0 0)⁻¹ := by
    exact (lineProd_congr fun i _ ↦ h.e1 t i 0 0).trans
      (lineProd_turn (fun i ↦ A t i 0 0 1) (fun i ↦ γ t i 0 0) a)
  have k2 : lineProd (fun i ↦ A' t a i 0 2) b =
      γ t a 0 0 * lineProd (fun i ↦ A t a i 0 2) b * (γ t a b 0)⁻¹ := by
    exact (lineProd_congr fun i _ ↦ h.e2 t a i 0).trans
      (lineProd_turn (fun i ↦ A t a i 0 2) (fun i ↦ γ t a i 0) b)
  have k3 : lineProd (fun i ↦ A' t a b i 3) c =
      γ t a b 0 * lineProd (fun i ↦ A t a b i 3) c * (γ t a b c)⁻¹ := by
    exact (lineProd_congr fun i _ ↦ h.e3 t a b i).trans
      (lineProd_turn (fun i ↦ A t a b i 3) (fun i ↦ γ t a b i) c)
  unfold sliceGauge
  rw [k1, k2, k3]
  group

theorem TurnedBy.up {γ : ℕ → ℕ → ℕ → ℕ → G} {A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G}
    (h : TurnedBy γ A A') (t a b c : ℕ) :
    lineProd (fun i ↦ A' i a b c 0) t =
      γ 0 a b c * lineProd (fun i ↦ A i a b c 0) t * (γ t a b c)⁻¹ :=
  (lineProd_congr fun i _ ↦ h.e0 i a b c).trans
    (lineProd_turn (fun i ↦ A i a b c 0) (fun i ↦ γ i a b c) t)

theorem TurnedBy.cube {γ : ℕ → ℕ → ℕ → ℕ → G} {A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G}
    (h : TurnedBy γ A A') (L t a b c : ℕ) :
    cubeGauge A' L t a b c = γ 0 0 0 0 * cubeGauge A L t a b c * (γ t a b c)⁻¹ := by
  by_cases k : t = L ∧ (0 < a ∧ a < L) ∧ (0 < b ∧ b < L) ∧ 0 < c ∧ c < L
  · rw [cubeGauge_top A' k, cubeGauge_top A k, k.1]
    unfold topGauge
    rw [h.up L 0 0 0, h.slice L a b c]
    group
  · rw [cubeGauge_side A' k, cubeGauge_side A k]
    unfold sideGauge
    rw [h.up t a b c, h.slice 0 a b c]
    group

theorem turnedBy_cornerField (g : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) :
    TurnedBy (fun t a b c ↦ g (cornerSite x₀ t a b c)) (cornerField U x₀)
      (cornerField (gaugeTransform4D g U) x₀) where
  e0 t a b c := by
    change g (cornerSite x₀ t a b c) * U (cornerSite x₀ t a b c, 0) *
      (g (shiftSite4D (cornerSite x₀ t a b c) 0))⁻¹ = _
    rw [(shift_cornerSite x₀ t a b c).1]
    rfl
  e1 t a b c := by
    change g (cornerSite x₀ t a b c) * U (cornerSite x₀ t a b c, 1) *
      (g (shiftSite4D (cornerSite x₀ t a b c) 1))⁻¹ = _
    rw [(shift_cornerSite x₀ t a b c).2.1]
    rfl
  e2 t a b c := by
    change g (cornerSite x₀ t a b c) * U (cornerSite x₀ t a b c, 2) *
      (g (shiftSite4D (cornerSite x₀ t a b c) 2))⁻¹ = _
    rw [(shift_cornerSite x₀ t a b c).2.2.1]
    rfl
  e3 t a b c := by
    change g (cornerSite x₀ t a b c) * U (cornerSite x₀ t a b c, 3) *
      (g (shiftSite4D (cornerSite x₀ t a b c) 3))⁻¹ = _
    rw [(shift_cornerSite x₀ t a b c).2.2.2]
    rfl

/-- **(7) `cubeRepair_gauge`.** THE REPAIR OF A CUBE TURNS WITH THE GAUGE CHANGES. -/
theorem cubeRepair_gauge [∀ μ, NeZero (N μ)] (x₀ : Site4D N) (L : ℕ) (g : Site4D N → G)
    (U : Link4D N → G) :
    cubeRepair x₀ L (gaugeTransform4D g U) = gaugeTransform4D g (cubeRepair x₀ L U) := by
  have hT : ∀ x, cubeTurn (gaugeTransform4D g U) x₀ L x =
      g (cornerSite x₀ 0 0 0 0) * cubeTurn U x₀ L x * (g x)⁻¹ := by
    intro x
    have k : cubeTurn (gaugeTransform4D g U) x₀ L x =
        g (cornerSite x₀ 0 0 0 0) * cubeTurn U x₀ L x *
          (g (cornerSite x₀ (relCoord x₀ x 0) (relCoord x₀ x 1) (relCoord x₀ x 2)
            (relCoord x₀ x 3)))⁻¹ := (turnedBy_cornerField g U x₀).cube L _ _ _ _
    rw [cornerSite_relCoord] at k
    exact k
  funext ℓ
  by_cases h : InsideLink x₀ L ℓ
  · change _ = g ℓ.1 * cubeRepair x₀ L U ℓ * (g (shiftSite4D ℓ.1 ℓ.2))⁻¹
    rw [cubeRepair_inside (gaugeTransform4D g U) h, cubeRepair_inside U h, hT, hT]
    group
  · change _ = g ℓ.1 * cubeRepair x₀ L U ℓ * (g (shiftSite4D ℓ.1 ℓ.2))⁻¹
    rw [cubeRepair_outside (gaugeTransform4D g U) h, cubeRepair_outside U h]
    rfl

/-- **(7) `continuous_cubeRepair`.** The repair of a given cube is continuous in the field. -/
theorem continuous_cubeRepair [TopologicalSpace G] [IsTopologicalGroup G] (x₀ : Site4D N)
    (L : ℕ) : Continuous (cubeRepair x₀ L : (Link4D N → G) → Link4D N → G) := by
  have hA : ∀ (t a b c : ℕ) (μ : Fin 4),
      Continuous fun U : Link4D N → G ↦ cornerField U x₀ t a b c μ := fun _ _ _ _ _ ↦
    continuous_apply _
  have hS : ∀ t a b c : ℕ,
      Continuous fun U : Link4D N → G ↦ sliceGauge (cornerField U x₀ t) a b c := fun t a b c ↦
    ((continuous_lineProd (fun i ↦ hA t i 0 0 1) a).mul
      (continuous_lineProd (fun i ↦ hA t a i 0 2) b)).mul
      (continuous_lineProd (fun i ↦ hA t a b i 3) c)
  have hT : ∀ x, Continuous fun U : Link4D N → G ↦ cubeTurn U x₀ L x := by
    intro x
    by_cases k : relCoord x₀ x 0 = L ∧ (0 < relCoord x₀ x 1 ∧ relCoord x₀ x 1 < L) ∧
        (0 < relCoord x₀ x 2 ∧ relCoord x₀ x 2 < L) ∧ 0 < relCoord x₀ x 3 ∧ relCoord x₀ x 3 < L
    · have e : (fun U : Link4D N → G ↦ cubeTurn U x₀ L x) = fun U ↦
          topGauge (cornerField U x₀) L (relCoord x₀ x 1) (relCoord x₀ x 2) (relCoord x₀ x 3) :=
        funext fun U ↦ cubeGauge_top (cornerField U x₀) k
      rw [e]
      exact (continuous_lineProd (fun i ↦ hA i 0 0 0 0) L).mul (hS L _ _ _)
    · have e : (fun U : Link4D N → G ↦ cubeTurn U x₀ L x) = fun U ↦
          sideGauge (cornerField U x₀) (relCoord x₀ x 0) (relCoord x₀ x 1) (relCoord x₀ x 2)
            (relCoord x₀ x 3) := funext fun U ↦ cubeGauge_side (cornerField U x₀) k
      rw [e]
      exact (hS 0 _ _ _).mul (continuous_lineProd (fun i ↦ hA i _ _ _ 0) _)
  refine continuous_pi fun ℓ ↦ ?_
  by_cases h : InsideLink x₀ L ℓ
  · have e : (fun U : Link4D N → G ↦ cubeRepair x₀ L U ℓ) = fun U ↦
        (cubeTurn U x₀ L ℓ.1)⁻¹ * cubeTurn U x₀ L (shiftSite4D ℓ.1 ℓ.2) :=
      funext fun U ↦ cubeRepair_inside U h
    rw [e]
    exact (hT _).inv.mul (hT _)
  · have e : (fun U : Link4D N → G ↦ cubeRepair x₀ L U ℓ) = fun U ↦ U ℓ :=
      funext fun U ↦ cubeRepair_outside U h
    rw [e]
    exact continuous_apply ℓ

/-- Two fields in natural coordinates with the same links in the cube. -/
def SameInside (L : ℕ) (A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G) : Prop :=
  ∀ t ≤ L, ∀ a ≤ L, ∀ b ≤ L, ∀ c ≤ L, (t < L → A t a b c 0 = A' t a b c 0) ∧
    (a < L → A t a b c 1 = A' t a b c 1) ∧ (b < L → A t a b c 2 = A' t a b c 2) ∧
    (c < L → A t a b c 3 = A' t a b c 3)

theorem SameInside.cube {L : ℕ} {A A' : ℕ → ℕ → ℕ → ℕ → Fin 4 → G} (h : SameInside L A A')
    {t a b c : ℕ} (ht : t ≤ L) (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) :
    cubeGauge A L t a b c = cubeGauge A' L t a b c := by
  have h0 := Nat.zero_le L
  have hS : ∀ s ≤ L, sliceGauge (A s) a b c = sliceGauge (A' s) a b c := by
    intro s hs
    have e1 : lineProd (fun i ↦ A s i 0 0 1) a = lineProd (fun i ↦ A' s i 0 0 1) a :=
      lineProd_congr fun i hi ↦ (h s hs i (by omega) 0 h0 0 h0).2.1 (by omega)
    have e2 : lineProd (fun i ↦ A s a i 0 2) b = lineProd (fun i ↦ A' s a i 0 2) b :=
      lineProd_congr fun i hi ↦ (h s hs a ha i (by omega) 0 h0).2.2.1 (by omega)
    have e3 : lineProd (fun i ↦ A s a b i 3) c = lineProd (fun i ↦ A' s a b i 3) c :=
      lineProd_congr fun i hi ↦ (h s hs a ha b hb i (by omega)).2.2.2 (by omega)
    unfold sliceGauge
    rw [e1, e2, e3]
  by_cases k : t = L ∧ (0 < a ∧ a < L) ∧ (0 < b ∧ b < L) ∧ 0 < c ∧ c < L
  · rw [cubeGauge_top A k, cubeGauge_top A' k]
    have e : lineProd (fun i ↦ A i 0 0 0 0) L = lineProd (fun i ↦ A' i 0 0 0 0) L :=
      lineProd_congr fun i hi ↦ (h i (by omega) 0 h0 0 h0 0 h0).1 (by omega)
    unfold topGauge
    rw [hS L le_rfl, e]
  · rw [cubeGauge_side A k, cubeGauge_side A' k]
    have e : lineProd (fun i ↦ A i a b c 0) t = lineProd (fun i ↦ A' i a b c 0) t :=
      lineProd_congr fun i hi ↦ (h i (by omega) a ha b hb c hc).1 (by omega)
    unfold sideGauge
    rw [hS 0 h0, e]

/-- **(7) `cubeRepair_congr`.** The repaired links read the links of the cube alone. -/
theorem cubeRepair_congr [∀ μ, NeZero (N μ)] {x₀ : Site4D N} {L : ℕ} (hN : ∀ μ, L + 1 < N μ)
    {U U' : Link4D N → G} (h : ∀ ℓ, InsideLink x₀ L ℓ → U ℓ = U' ℓ) {ℓ : Link4D N}
    (hℓ : InsideLink x₀ L ℓ) : cubeRepair x₀ L U ℓ = cubeRepair x₀ L U' ℓ := by
  have hA : SameInside L (cornerField U x₀) (cornerField U' x₀) := by
    intro t ht a ha b hb c hc
    obtain ⟨r0, r1, r2, r3⟩ :=
      relCoord_cornerSite x₀ (fun μ ↦ Nat.lt_of_succ_lt (hN μ)) ht ha hb hc
    have hin : ∀ k, relCoord x₀ (cornerSite x₀ t a b c) k ≤ L := by
      intro k
      match k with
      | 0 => exact r0.le.trans ht
      | 1 => exact r1.le.trans ha
      | 2 => exact r2.le.trans hb
      | 3 => exact r3.le.trans hc
    exact ⟨fun k ↦ h _ ⟨hin, r0.trans_lt k⟩, fun k ↦ h _ ⟨hin, r1.trans_lt k⟩,
      fun k ↦ h _ ⟨hin, r2.trans_lt k⟩, fun k ↦ h _ ⟨hin, r3.trans_lt k⟩⟩
  have hT : ∀ x, (∀ k, relCoord x₀ x k ≤ L) → cubeTurn U x₀ L x = cubeTurn U' x₀ L x :=
    fun x hx ↦ hA.cube (hx 0) (hx 1) (hx 2) (hx 3)
  have hend : ∀ k, relCoord x₀ (shiftSite4D ℓ.1 ℓ.2) k ≤ L := by
    intro k
    by_cases k1 : k = ℓ.2
    · have h2 := hN ℓ.2
      have h3 := hℓ.2
      rw [k1]
      rcases relCoord_shift_cases x₀ ℓ.1 ℓ.2 with h4 | h4 <;> omega
    · rw [relCoord_shift_ne x₀ ℓ.1 k1]
      exact hℓ.1 k
  rw [cubeRepair_inside U hℓ, cubeRepair_inside U' hℓ, hT _ hℓ.1, hT _ hend]

end Repair

end Torus

/-! ## Section 8. The distance from the unit of a unitary matrix -/

/-- **(8) `conjLength_frobNorm`.** The Frobenius distance from the unit is such a length on the
    unitary group, and with `ConjLength.comp` on every group with a unitary representation. -/
theorem conjLength_frobNorm (d : ℕ) :
    ConjLength fun A : unitaryGroup (Fin d) ℂ ↦ frobNorm (A.1 - 1) where
  one := by
    have e : (1 : unitaryGroup (Fin d) ℂ).1 - 1 = 0 := sub_self _
    change frobNorm ((1 : unitaryGroup (Fin d) ℂ).1 - 1) = 0
    rw [e]
    exact frobNorm_zero
  nonneg A := frobNorm_nonneg _
  inv A := frobNorm_unitary_inv_sub_one A
  mul A B := frobNorm_unitary_mul_sub_one_le A B
  conj P A := by
    have hinv : P.1 * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 = 1 :=
      congrArg (fun g : unitaryGroup (Fin d) ℂ ↦ g.1) (mul_inv_cancel P)
    have e : (P * A * P⁻¹).1 - 1 = P.1 * (A.1 - 1) * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 := by
      change P.1 * A.1 * (P⁻¹ : unitaryGroup (Fin d) ℂ).1 - 1 = _
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hinv]
    change frobNorm ((P * A * P⁻¹).1 - 1) = frobNorm (A.1 - 1)
    rw [e, frobNorm_unitary_mul_right, frobNorm_unitary_mul_left]

end

end Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D
