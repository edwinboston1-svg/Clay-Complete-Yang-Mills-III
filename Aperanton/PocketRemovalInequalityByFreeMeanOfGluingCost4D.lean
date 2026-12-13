/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D

/-!
# The pocket removal inequality: the weight of a pocket is at most its gain times the mean
# gluing cost under the weight of the region with the hole

A TOOL of part (c) of the rung theorem (the proof line's 16.39). It binds the product Haar
measure of a set of fine links, `Measure.pi (fun _ : Subtype S ↦ probHaar G)`, the measure of
the one-rung conditional mean `stepSetCondExpect`; the density is a pair of nonnegative
functions and is not yet tied to `stapledBlockKer * wilsonBoltzmann4D`.

## What the module proves

* `PRI0` (`exp_neg_mul_integral_le_integral_mul_exp_neg`): for a nonnegative integrable weight
  `ρ` and a function `w` with `∫ ρ w ≤ c ∫ ρ`: `e^(-c) ∫ ρ ≤ ∫ ρ e^(-w)` (the tangent line of
  the exponential at `c`, integrated; no convexity statement of the library is used).
* `PRI1` (`removal_inequality_prod`): on a product of two probability spaces `X` (the hole) and
  `Y` (the rest), for a density `φ(x, y) ψ(y)` with `φ, ψ ≥ 0` measurable and bounded, an event
  `E` on which `φ ≤ e^(-m)` (the gain), a set `N` of fillings of the hole with
  `e^(-(b + w(x, y))) ≤ φ(x, y)` for `x` in `N` (`w` the gluing cost, measurable and bounded),
  and `c` with `∫ ψ(y) w(x, y) dy ≤ c ∫ ψ` for every `x` in `N` (the mean of the gluing cost
  under the weight `ψ` of the rest alone is at most `c`):
  `μ(N) ∫ 1_E φ ψ ≤ e^(-m + b + c) ∫ φ ψ`.
* `PRI2` (`removal_ratio_prod`): the same as a ratio, when `μ(N) > 0` and `∫ φ ψ > 0`:
  the weight of `E` is at most `e^(-m + b + c) / μ(N)`.
* `PRI3` (`removal_inequality_pi`): the same for a product of one probability measure over a
  finite index set split by a decidable predicate (the hole is the coordinates that satisfy
  the predicate), through `MeasurableEquiv.piEquivPiSubtypeProd`.
* `PRI4` (`removal_inequality_linkSet`): `PRI3` for the product Haar measure of a decidable
  set `S` of fine links of a compact group and a decidable predicate on those links.

## The domain of the theorems

`PRI0`: every measure space. `PRI1`, `PRI2`: every pair of probability spaces. `PRI3`: every
finite index type, every probability measure on a measurable space. `PRI4`: every compact
group with its normalized Haar measure, every 4D lattice with nonzero sides, every decidable
set of links.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D

noncomputable section

/-- **`PRI0`.** For a nonnegative integrable weight `ρ` and `w` with `∫ ρ w ≤ c ∫ ρ`:
`e^(-c) ∫ ρ ≤ ∫ ρ e^(-w)`. -/
theorem exp_neg_mul_integral_le_integral_mul_exp_neg {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {ρ w : Y → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_int : Integrable ρ ν)
    (hρw_int : Integrable (fun y ↦ ρ y * w y) ν)
    (hρe_int : Integrable (fun y ↦ ρ y * Real.exp (-(w y))) ν)
    {c : ℝ} (hc : ∫ y, ρ y * w y ∂ν ≤ c * ∫ y, ρ y ∂ν) :
    Real.exp (-c) * ∫ y, ρ y ∂ν ≤ ∫ y, ρ y * Real.exp (-(w y)) ∂ν := by
  have hfun : (fun y ↦ ρ y * (Real.exp (-c) * (1 + c - w y))) =
      fun y ↦ (Real.exp (-c) * (1 + c)) * ρ y - Real.exp (-c) * (ρ y * w y) := by
    funext y; ring
  have hpt : ∀ y, ρ y * (Real.exp (-c) * (1 + c - w y)) ≤ ρ y * Real.exp (-(w y)) := by
    intro y
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
    have h1 : c - w y + 1 ≤ Real.exp (c - w y) := Real.add_one_le_exp _
    have h2 : Real.exp (-(w y)) = Real.exp (-c) * Real.exp (c - w y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hint : Integrable (fun y ↦ ρ y * (Real.exp (-c) * (1 + c - w y))) ν := by
    rw [hfun]
    exact (hρ_int.const_mul _).sub (hρw_int.const_mul _)
  have hmono := integral_mono hint hρe_int hpt
  have heq : ∫ y, ρ y * (Real.exp (-c) * (1 + c - w y)) ∂ν =
      Real.exp (-c) * (1 + c) * ∫ y, ρ y ∂ν - Real.exp (-c) * ∫ y, ρ y * w y ∂ν := by
    rw [hfun, integral_sub (hρ_int.const_mul _) (hρw_int.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [heq] at hmono
  have h3 := mul_le_mul_of_nonneg_left hc (Real.exp_pos (-c)).le
  have h4 : Real.exp (-c) * (1 + c) * ∫ y, ρ y ∂ν =
      Real.exp (-c) * ∫ y, ρ y ∂ν + Real.exp (-c) * (c * ∫ y, ρ y ∂ν) := by ring
  linarith

/-- **`PRI1`, THE REMOVAL INEQUALITY.** On a product of two probability spaces, for the density
`φ(x, y) ψ(y)`: if `φ ≤ e^(-m)` on the event `E`, `e^(-(b + w(x, y))) ≤ φ(x, y)` for `x` in the
set `N`, and the mean of `w(x, ·)` under the weight `ψ` is at most `c` for `x` in `N`, then
`μ(N) ∫ 1_E φ ψ ≤ e^(-m + b + c) ∫ φ ψ`. -/
theorem removal_inequality_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X × Y → ℝ} {ψ : Y → ℝ} {w : X × Y → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (X × Y)} (hE : MeasurableSet E) {m : ℝ} (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set X} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ} (hcost : ∀ x ∈ N, ∫ y, ψ y * w (x, y) ∂ν ≤ c * ∫ y, ψ y ∂ν) :
    μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
  have hψ_le : ∀ y, |ψ y| ≤ |Bψ| := fun y ↦ by
    rw [abs_of_nonneg (hψ_nn y)]; exact (hψ_b y).trans (le_abs_self _)
  have hφ_le : ∀ z, |φ z| ≤ |Bφ| := fun z ↦ by
    rw [abs_of_nonneg (hφ_nn z)]; exact (hφ_b z).trans (le_abs_self _)
  have hw_le : ∀ z, |w z| ≤ |Bw| := fun z ↦ (hw_b z).trans (le_abs_self _)
  have hψZ_int : Integrable ψ ν :=
    Integrable.of_bound hψ_m.aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_le y)
  have hψ2_int : Integrable (fun z : X × Y ↦ ψ z.2) (μ.prod ν) :=
    Integrable.of_bound (hψ_m.comp measurable_snd).aestronglyMeasurable |Bψ|
      (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hψ_le z.2)
  have hF_m : Measurable (fun z : X × Y ↦ φ z * ψ z.2) := hφ_m.mul (hψ_m.comp measurable_snd)
  have hF_int : Integrable (fun z : X × Y ↦ φ z * ψ z.2) (μ.prod ν) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (|Bφ| * |Bψ|)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hφ_le z) (hψ_le z.2) (abs_nonneg _) (abs_nonneg _))
  -- the event: its weight is at most the gain times the integral of the rest
  have hA : ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m) * ∫ y, ψ y ∂ν := by
    have hle : ∀ z : X × Y,
        E.indicator (fun z ↦ φ z * ψ z.2) z ≤ Real.exp (-m) * ψ z.2 := by
      intro z
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact mul_le_mul_of_nonneg_right (hgain z hz) (hψ_nn z.2)
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (Real.exp_pos _).le (hψ_nn z.2)
    have hmono := integral_mono (hF_int.indicator hE) (hψ2_int.const_mul (Real.exp (-m))) hle
    have hval : ∫ z : X × Y, Real.exp (-m) * ψ z.2 ∂(μ.prod ν) =
        Real.exp (-m) * ∫ y, ψ y ∂ν := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ hψ2_int]
      simp only [integral_const, probReal_univ, one_smul]
    rw [hval] at hmono
    exact hmono
  -- the whole integral: at least the fillings times the mean of the gluing weight
  have hB : μ.real N * (Real.exp (-(b + c)) * ∫ y, ψ y ∂ν) ≤
      ∫ z, φ z * ψ z.2 ∂(μ.prod ν) := by
    rw [MeasureTheory.integral_prod _ hF_int]
    have hpt : ∀ x, N.indicator (fun _ ↦ Real.exp (-(b + c)) * ∫ y, ψ y ∂ν) x ≤
        ∫ y, φ (x, y) * ψ (x, y).2 ∂ν := by
      intro x
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx]
        have hwx_m : Measurable (fun y ↦ w (x, y)) :=
          hw_m.comp (measurable_const.prodMk measurable_id)
        have hφx_m : Measurable (fun y ↦ φ (x, y)) :=
          hφ_m.comp (measurable_const.prodMk measurable_id)
        have hρw : Integrable (fun y ↦ ψ y * w (x, y)) ν :=
          Integrable.of_bound (hψ_m.mul hwx_m).aestronglyMeasurable (|Bψ| * |Bw|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hψ_le y) (hw_le (x, y)) (abs_nonneg _) (abs_nonneg _))
        have hρe : Integrable (fun y ↦ ψ y * Real.exp (-(w (x, y)))) ν :=
          Integrable.of_bound
            (hψ_m.mul (Real.measurable_exp.comp hwx_m.neg)).aestronglyMeasurable
            (|Bψ| * Real.exp |Bw|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul (hψ_le y) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
                (abs_nonneg _)
              exact (neg_le_abs _).trans (hw_le (x, y)))
        have hφψx : Integrable (fun y ↦ φ (x, y) * ψ y) ν :=
          Integrable.of_bound (hφx_m.mul hψ_m).aestronglyMeasurable (|Bφ| * |Bψ|)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hφ_le (x, y)) (hψ_le y) (abs_nonneg _) (abs_nonneg _))
        have hJ := exp_neg_mul_integral_le_integral_mul_exp_neg ν hψ_nn hψZ_int hρw hρe
          (hcost x hx)
        have hstep : Real.exp (-b) * ∫ y, ψ y * Real.exp (-(w (x, y))) ∂ν ≤
            ∫ y, φ (x, y) * ψ y ∂ν := by
          rw [← integral_const_mul]
          refine integral_mono (hρe.const_mul _) hφψx fun y ↦ ?_
          change Real.exp (-b) * (ψ y * Real.exp (-(w (x, y)))) ≤ φ (x, y) * ψ y
          have he : Real.exp (-b) * (ψ y * Real.exp (-(w (x, y)))) =
              ψ y * Real.exp (-(b + w (x, y))) := by
            rw [neg_add, Real.exp_add]; ring
          rw [he, mul_comm (φ (x, y))]
          exact mul_le_mul_of_nonneg_left (hfill x hx y) (hψ_nn y)
        calc Real.exp (-(b + c)) * ∫ y, ψ y ∂ν
            = Real.exp (-b) * (Real.exp (-c) * ∫ y, ψ y ∂ν) := by
              rw [neg_add, Real.exp_add]; ring
          _ ≤ Real.exp (-b) * ∫ y, ψ y * Real.exp (-(w (x, y))) ∂ν :=
              mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
          _ ≤ ∫ y, φ (x, y) * ψ y ∂ν := hstep
      · rw [Set.indicator_of_notMem hx]
        exact integral_nonneg fun y ↦ mul_nonneg (hφ_nn _) (hψ_nn _)
    have hmono := integral_mono ((integrable_const _).indicator hN)
      hF_int.integral_prod_left hpt
    rw [integral_indicator_const _ hN, smul_eq_mul] at hmono
    exact hmono
  have hμN_nn : 0 ≤ μ.real N := measureReal_nonneg
  have h1 : Real.exp (-m + b + c) * Real.exp (-(b + c)) = Real.exp (-m) := by
    rw [← Real.exp_add]; congr 1; ring
  calc μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν)
      ≤ μ.real N * (Real.exp (-m) * ∫ y, ψ y ∂ν) := mul_le_mul_of_nonneg_left hA hμN_nn
    _ = Real.exp (-m + b + c) * (μ.real N * (Real.exp (-(b + c)) * ∫ y, ψ y ∂ν)) := by
        rw [← h1]; ring
    _ ≤ Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) :=
        mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

/-- **`PRI2`.** The removal inequality as a ratio: when the fillings have positive measure and
the whole integral is positive, the weight of the event is at most `e^(-m + b + c) / μ(N)`. -/
theorem removal_ratio_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X × Y → ℝ} {ψ : Y → ℝ} {w : X × Y → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (X × Y)} (hE : MeasurableSet E) {m : ℝ} (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set X} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ} (hcost : ∀ x ∈ N, ∫ y, ψ y * w (x, y) ∂ν ≤ c * ∫ y, ψ y ∂ν)
    (hNpos : 0 < μ.real N) (hZpos : 0 < ∫ z, φ z * ψ z.2 ∂(μ.prod ν)) :
    (∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν)) /
        (∫ z, φ z * ψ z.2 ∂(μ.prod ν)) ≤ Real.exp (-m + b + c) / μ.real N := by
  rw [div_le_div_iff₀ hZpos hNpos]
  calc (∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν)) * μ.real N
      = μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) := mul_comm _ _
    _ ≤ Real.exp (-m + b + c) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) :=
        removal_inequality_prod μ ν hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b hE hgain hN
          hfill hcost

/-- **`PRI3`.** The removal inequality for a product of one probability measure over a finite
index set split by a decidable predicate: the hole is the coordinates that satisfy `P`. -/
theorem removal_inequality_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀] (P : ι → Prop) [DecidablePred P]
    {φ : ({i // P i} → Ω) × ({i // ¬ P i} → Ω) → ℝ} {ψ : ({i // ¬ P i} → Ω) → ℝ}
    {w : ({i // P i} → Ω) × ({i // ¬ P i} → Ω) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (({i // P i} → Ω) × ({i // ¬ P i} → Ω))} (hE : MeasurableSet E) {m : ℝ}
    (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set ({i // P i} → Ω)} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ}
    (hcost : ∀ x ∈ N,
      ∫ y, ψ y * w (x, y) ∂(Measure.pi (fun _ : {i // ¬ P i} ↦ ν₀)) ≤
        c * ∫ y, ψ y ∂(Measure.pi (fun _ : {i // ¬ P i} ↦ ν₀))) :
    (Measure.pi (fun _ : {i // P i} ↦ ν₀)).real N *
        ∫ u : ι → Ω, E.indicator (fun z ↦ φ z * ψ z.2)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Ω) P u)
          ∂(Measure.pi (fun _ : ι ↦ ν₀)) ≤
      Real.exp (-m + b + c) *
        ∫ u : ι → Ω, φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Ω) P u) *
            ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Ω) P u).2
          ∂(Measure.pi (fun _ : ι ↦ ν₀)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Ω) P)
      (Measure.pi (fun _ : ι ↦ ν₀))
      ((Measure.pi (fun _ : {i // P i} ↦ ν₀)).prod (Measure.pi (fun _ : {i // ¬ P i} ↦ ν₀))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ ν₀) P
  rw [hmp.integral_comp' (fun z ↦ E.indicator (fun z ↦ φ z * ψ z.2) z),
    hmp.integral_comp' (fun z ↦ φ z * ψ z.2)]
  exact removal_inequality_prod _ _ hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b hE hgain hN
    hfill hcost

/-- **`PRI4`.** The removal inequality for the product Haar measure of a decidable set `S` of
links of a 4D lattice (the measure of the one-rung conditional mean) and a decidable predicate
`P` on those links: the hole is the links of `S` that satisfy `P`. -/
theorem removal_inequality_linkSet (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (S : Link4D Nf → Prop) [DecidablePred S]
    (P : Subtype S → Prop) [DecidablePred P]
    {φ : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ} {ψ : ({e // ¬ P e} → G) → ℝ}
    {w : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (({e // P e} → G) × ({e // ¬ P e} → G))} (hE : MeasurableSet E) {m : ℝ}
    (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set ({e // P e} → G)} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ}
    (hcost : ∀ x ∈ N,
      ∫ y, ψ y * w (x, y) ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
        c * ∫ y, ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G))) :
    (Measure.pi (fun _ : {e // P e} ↦ probHaar G)).real N *
        ∫ u : Subtype S → G, E.indicator (fun z ↦ φ z * ψ z.2)
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u)
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) ≤
      Real.exp (-m + b + c) *
        ∫ u : Subtype S → G, φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
            ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2
          ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
  removal_inequality_pi (probHaar G) P hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b hE hgain hN
    hfill hcost

end

end Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
