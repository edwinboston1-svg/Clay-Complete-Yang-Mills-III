/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentreFluxSectorTrace4D
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
import Aperanton.DefectCurvatureSlopeBound4D

/-!
# Exact Neutral-Defect Sandwich Below `log 2`, Sector Specific-Heat Convexity, Landau Square-Root
# Slope Bounds, and the `$O(L⁻⁴)$-Free` Constant-Flux-Level `(UNB)` Reduction
# (`Aperanton.NeutralDefectLevelSplitAndLandauSlope4D`)

Manual Wave-5 attack on `(UNB)` (`UnboundedCold`), discovering and proving two major structural
strengthenings of the center-sector / slope-defect program:

1. **Exact Two-Sided Neutral-vs-Total Defect Sandwich Below `log 2` (`NDLS1`):**
   Define `neutralDefect G s β L τ := 2 * log (sector ... (boxHalf4D L) τ 0) -
   log (sector ... (boxFull4D L) τ 0)`. Using `sector_boxFull_le_sq`, we prove:
   - Quadratic time-doubling of `fluxSum`:
     `fluxSum (boxFull4D L) ≤ exp (neutralDefect) * (fluxSum (boxHalf4D L)) ^ 2`;
   - **Exact upper bound `neutralDefect ≤ swapDefect4D` across the entire `swapDefect4D ≤ log 2`
     regime** (because `e^{-A} * (1 + F)² - F² - e^{-A} = F * (2 e^{-A} - (1 - e^{-A}) F) ≥ 0`
     whenever `A ≤ log 2` and `0 ≤ F ≤ 1`), so at `lastColdOf` (`swapDefect4D = 1 / 80`) we have
     `neutralDefect ≤ 1 / 80` **unconditionally with zero loss**;
   - **Undifferentiated flux-level upper bound:**
     `swapDefect4D ≤ neutralDefect + 2 * fluxSum (boxHalf4D L)` at every `β ≥ 0` and `L ≥ 1`.

2. **Elimination of `d/dβ B_flux` and of `O(L⁻⁴)` Vortex-Spreading Precision (`NDLS2`–`NDLS4`):**
   Previously (`PCTC4c`), differentiating `swapDefect4D = neutralDefect + B_flux` required bounding
   `ymCov4D(twRatio, sitePlaqSum)` to `O((k + 1) / L ^ 4)`, demanding
   `1 - Zt / Z = O((k + 1) / L ^ 4)`.
   Instead, evolving **only `neutralDefect`** via `Klitys.sublevel_stretch_open_of_ge` from `1 / 80`
   to `19 / 1500` (gain `1 / 6000`) while holding `B_flux` at level zero requires **only the fixed
   `O(1)` constant level bound `fluxSum (boxHalf4D (2 ^ k * M)) ≤ 1 / 3000`** (`19 / 1500 +
   2 / 3000 = 1 / 75`), completely eliminating `O(L ^ (-4))` from center-twist spreading!
   Furthermore, we prove exact first and second `β`-derivatives of `log (sector ... 0)` and
   `neutralDefect`, non-negativity of `sectorSpecificHeat` (convexity of `log sector_0`), and
   Landau's square-root bound `neutralSlope ≤ 96 * d * L ^ 4 * sqrt (neutralDefect)`.

`W = 0`: reflection positivity in electric-flux blocks (`ST7`–`ST8`), Cauchy–Schwarz variance
positivity, Landau second-derivative interpolation, and harmonic divergence (`D9`).

## What this file proves

- `NDLS1` (`fluxSum_boxFull_le_exp_neutralDefect_mul_sq`,
  `neutralDefect_le_swapDefect4D_of_le_log_two`,
  `swapDefect4D_le_neutralDefect_add_two_fluxSum_half`):
  Unconditional quadratic `fluxSum` squaring, `neutralDefect ≤ swapDefect4D` whenever
  `swapDefect4D ≤ log 2`, and `swapDefect4D ≤ neutralDefect + 2 * fluxSum (boxHalf4D L)`.
- `NDLS2` (`hasDerivAt_log_sector_zero`, `hasDerivAt_neutralDefect`, `hasDerivAt_neutralSlope`,
  `sectorSpecificHeat_nonneg`, `neutralCurvature_le_two_mul_fortyeight_sq`):
  Exact first and second `β`-derivatives of `log (sector ... 0)` and `neutralDefect`, convexity
  `0 ≤ sectorSpecificHeat`, and universal ceiling `neutralCurvature ≤ 2 * (48 * B_s * L ^ 4) ^ 2`.
- `NDLS3` (`neutralSlope_le_of_curvature_window`, `neutralSlope_le_sqrt_neutralDefect`):
  Landau window inequality and `96 * d * L ^ 4 * sqrt (neutralDefect)` slope bound on
  `neutralDefect ≥ 0`.
- `NDLS4` (`lastColdOf_double_of_neutralSlope_and_const_flux`,
  `unboundedCold_of_neutralSlope_and_const_flux`):
  Doubling gain `1 / (6000 * K)` and `UnboundedCold` from `neutralSlope ≤ C_neut β * (k + 1)` plus
  the side-independent constant level bound `fluxSum (boxHalf4D (2 ^ k * M)) ≤ 1 / 3000`.

## What this file does not prove

It does not prove unconditionally that `neutralSlope ≤ C_neut β * (k + 1)` or that
`fluxSum (boxHalf4D (2 ^ k * M)) ≤ 1 / 3000` across the sublevel `{neutralDefect ≤ 19 / 1500}`;
`NDLS4` takes those two hypotheses (`hslope_neut`, `hflux_const`) explicitly by name.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

open Filter Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

noncomputable section

/-! ## Definitions: Neutral Defect, Neutral Mean Action, and Neutral Specific Heat -/

/-- Twisted plaquette sum `∑_p s (ζ p * plaquetteHolonomy4D U p)` whose exponential at `β` is
    `twBoltzmann s β ζ U`. -/
def twPlaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)

/-- Neutral-sector swap defect `2 * log (sector half 0) - log (sector full 0)`. -/
def neutralDefect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A] (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) : ℝ :=
  2 * Real.log (sector G s β (boxHalf4D L) τ (0 : AddChar A ℂ)) -
    Real.log (sector G s β (boxFull4D L) τ (0 : AddChar A ℂ))

/-- First `β`-derivative of `log (sector G s β N τ 0)`: twisted action expectation in the neutral
    sector. -/
def sectorMeanAction (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A] (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) : ℝ :=
  ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
    ∫ U : Link4D N → G,
      twPlaqSum s (timeTwist 0 (τ a)) U * twBoltzmann s β (timeTwist 0 (τ a)) U
        ∂(linkHaar4D G N)) /
    sector G s β N τ (0 : AddChar A ℂ)

/-- Second `β`-derivative of `log (sector G s β N τ 0)`: action variance in the neutral sector. -/
def sectorSpecificHeat (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A] (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) : ℝ :=
  ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
    ∫ U : Link4D N → G,
      (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 * twBoltzmann s β (timeTwist 0 (τ a)) U
        ∂(linkHaar4D G N)) /
    sector G s β N τ (0 : AddChar A ℂ) -
  (sectorMeanAction G s β N τ) ^ 2

/-- First `β`-derivative of `neutralDefect G s β L τ`. -/
def neutralSlope (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A] (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) : ℝ :=
  2 * sectorMeanAction G s β (boxHalf4D L) τ - sectorMeanAction G s β (boxFull4D L) τ

/-- Second `β`-derivative of `neutralDefect G s β L τ`. -/
def neutralCurvature (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A] (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) : ℝ :=
  2 * sectorSpecificHeat G s β (boxHalf4D L) τ - sectorSpecificHeat G s β (boxFull4D L) τ

/-! ## Section 1 (`NDLS1`). Exact Neutral-vs-Total Defect Sandwich Below `log 2` -/

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, (f i) ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith [mul_nonneg hfa hsum_nn]

section Sandwich

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`NDLS1a` (`fluxSum_boxFull_le_exp_neutralDefect_mul_sq`).**
    Unconditional quadratic time-doubling bound on `fluxSum`:
    `fluxSum (boxFull4D L) ≤ exp (neutralDefect) * (fluxSum (boxHalf4D L)) ^ 2`. -/
theorem fluxSum_boxFull_le_exp_neutralDefect_mul_sq
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    fluxSum G (charPlaq G R) β (boxFull4D L) τ ≤
      Real.exp (neutralDefect G (charPlaq G R) β L τ) *
        (fluxSum G (charPlaq G R) β (boxHalf4D L) τ) ^ 2 := by
  classical
  have hs := continuous_charPlaq G R
  have hsh0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hsf0 := sector_zero_pos G hs β (boxFull4D L) τ
  have hexp_D0 : Real.exp (neutralDefect G (charPlaq G R) β L τ) =
      (sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 /
        sector G (charPlaq G R) β (boxFull4D L) τ 0 := by
    have h2log : 2 * Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) =
        Real.log ((sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2) := by
      rw [Real.log_pow]; push_cast; rfl
    unfold neutralDefect
    rw [h2log, Real.exp_sub, Real.exp_log (pow_pos hsh0 2), Real.exp_log hsf0]
  have hterm : ∀ ψ ∈ (Finset.univ.erase (0 : AddChar A ℂ)),
      sector G (charPlaq G R) β (boxFull4D L) τ ψ /
        sector G (charPlaq G R) β (boxFull4D L) τ 0 ≤
      Real.exp (neutralDefect G (charPlaq G R) β L τ) *
        (sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
          sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 := by
    intro ψ _
    have hsq := sector_boxFull_le_sq G R hβ L hτc hρ hη hmul ψ
    have hdiv := div_le_div_of_nonneg_right hsq hsf0.le
    have hrw : (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2 /
        sector G (charPlaq G R) β (boxFull4D L) τ 0 =
        Real.exp (neutralDefect G (charPlaq G R) β L τ) *
          (sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
            sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 := by
      rw [hexp_D0]
      field_simp [hsh0.ne', hsf0.ne']
    rwa [hrw] at hdiv
  have hsum_sq := sum_sq_le_sq_sum_nonneg (Finset.univ.erase (0 : AddChar A ℂ))
    (fun ψ ↦ sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0)
    (fun ψ _ ↦ div_nonneg (sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul ψ) hsh0.le)
  unfold fluxSum
  calc ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
        sector G (charPlaq G R) β (boxFull4D L) τ ψ /
          sector G (charPlaq G R) β (boxFull4D L) τ 0
      ≤ ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          Real.exp (neutralDefect G (charPlaq G R) β L τ) *
            (sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
              sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 := Finset.sum_le_sum hterm
    _ = Real.exp (neutralDefect G (charPlaq G R) β L τ) *
          ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
            (sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
              sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (neutralDefect G (charPlaq G R) β L τ) *
          (∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
            sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
              sector G (charPlaq G R) β (boxHalf4D L) τ 0) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq (Real.exp_pos _).le

/-- **`NDLS1b` (`neutralDefect_le_swapDefect4D_of_le_log_two`).**
    **Exact Upper Bound `neutralDefect ≤ swapDefect4D` Below `log 2`:** whenever `0 ≤ β` and
    `swapDefect4D G (charPlaq G R) β L ≤ log 2` (in particular at every cold or `1 / 75`-sublevel
    box), `neutralDefect G (charPlaq G R) β L τ ≤ swapDefect4D G (charPlaq G R) β L`! -/
theorem neutralDefect_le_swapDefect4D_of_le_log_two
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hbar : swapDefect4D G (charPlaq G R) β L ≤ Real.log 2) :
    neutralDefect G (charPlaq G R) β L τ ≤ swapDefect4D G (charPlaq G R) β L := by
  classical
  have hs := continuous_charPlaq G R
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set A_def : ℝ := swapDefect4D G (charPlaq G R) β L
  set D0 : ℝ := neutralDefect G (charPlaq G R) β L τ
  set sh0 : ℝ := sector G (charPlaq G R) β (boxHalf4D L) τ 0
  set sf0 : ℝ := sector G (charPlaq G R) β (boxFull4D L) τ 0
  set Fh : ℝ := fluxSum G (charPlaq G R) β (boxHalf4D L) τ
  have hsh0 : 0 < sh0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hsf0 : 0 < sf0 := sector_zero_pos G hs β (boxFull4D L) τ
  have hZh_pos := wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hZf_pos := wilsonPartition4D_pos G hs β (boxFull4D L)
  have hFh_nn : 0 ≤ Fh := Finset.sum_nonneg fun ψ _ ↦
    div_nonneg (sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul ψ) hsh0.le
  have hlog_Fh : Real.log (1 + Fh) ≤ Real.log 2 :=
    (log_one_add_fluxSum_le_swapDefect4D G R hβ L hτ0 hτc hρ hη hmul).trans hbar
  have h1Fh_le2 : 1 + Fh ≤ 2 :=
    (Real.log_le_log_iff (by linarith) zero_lt_two).mp hlog_Fh
  have hFh_le1 : Fh ≤ 1 := by linarith
  have hexpA_le2 : Real.exp A_def ≤ 2 :=
    (Real.exp_le_exp.mpr hbar).trans_eq (Real.exp_log zero_lt_two)
  have hexp_negA_ge_half : (1 / 2 : ℝ) ≤ Real.exp (-A_def) := by
    have hprod : Real.exp (-A_def) * Real.exp A_def = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_left hexpA_le2 (Real.exp_pos (-A_def)).le
    rw [hprod] at hm
    linarith
  have hZf_le : wilsonPartition4D G (charPlaq G R) β (boxFull4D L) ≤
      sf0 + sh0 ^ 2 * Fh ^ 2 := by
    rw [← sum_sector G (charPlaq G R) β (boxFull4D L) τ hτ0,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar A ℂ))]
    have herase : ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
        sector G (charPlaq G R) β (boxFull4D L) τ ψ ≤ sh0 ^ 2 * Fh ^ 2 := by
      have h1 : ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          sector G (charPlaq G R) β (boxFull4D L) τ ψ ≤
          ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
            (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2 :=
        Finset.sum_le_sum fun ψ _ ↦ sector_boxFull_le_sq G R hβ L hτc hρ hη hmul ψ
      have h2 : (∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
          (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2) =
          sh0 ^ 2 * ∑ ψ ∈ Finset.univ.erase (0 : AddChar A ℂ),
            (sector G (charPlaq G R) β (boxHalf4D L) τ ψ / sh0) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        field_simp [hsh0.ne']
      have h3 := sum_sq_le_sq_sum_nonneg (Finset.univ.erase (0 : AddChar A ℂ))
        (fun ψ ↦ sector G (charPlaq G R) β (boxHalf4D L) τ ψ / sh0)
        (fun ψ _ ↦ div_nonneg (sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul ψ) hsh0.le)
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 (sq_nonneg sh0)))
    dsimp only [sf0]
    linarith
  have hexp_negA_eq : Real.exp (-A_def) =
      wilsonPartition4D G (charPlaq G R) β (boxFull4D L) /
        (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) ^ 2 := by
    have hA_eq : A_def = 2 * Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) :=
      swapDefect4D_of_nonneg G (charPlaq G R) hβ hL
    have hneg : -A_def = Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) -
        Real.log ((wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) ^ 2) := by
      rw [hA_eq, Real.log_pow]; push_cast; ring
    rw [hneg, Real.exp_sub, Real.exp_log hZf_pos, Real.exp_log (pow_pos hZh_pos 2)]
  have hexp_negD0_eq : Real.exp (-D0) = sf0 / sh0 ^ 2 := by
    have hneg : -D0 = Real.log sf0 - Real.log (sh0 ^ 2) := by
      dsimp only [D0, neutralDefect, sf0, sh0]
      rw [Real.log_pow]; push_cast; ring
    rw [hneg, Real.exp_sub, Real.exp_log hsf0, Real.exp_log (pow_pos hsh0 2)]
  have hZh_split : wilsonPartition4D G (charPlaq G R) β (boxHalf4D L) = sh0 * (1 + Fh) :=
    wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0
  have hdiv_le : Real.exp (-A_def) * (1 + Fh) ^ 2 ≤ Real.exp (-D0) + Fh ^ 2 := by
    have h1 : Real.exp (-A_def) * (1 + Fh) ^ 2 =
        wilsonPartition4D G (charPlaq G R) β (boxFull4D L) / sh0 ^ 2 := by
      rw [hexp_negA_eq, hZh_split]
      have h1F_ne : 1 + Fh ≠ 0 := by linarith
      field_simp [hsh0.ne', h1F_ne]
    have h2 : wilsonPartition4D G (charPlaq G R) β (boxFull4D L) / sh0 ^ 2 ≤
        sf0 / sh0 ^ 2 + Fh ^ 2 := by
      have hd := div_le_div_of_nonneg_right hZf_le (sq_nonneg sh0)
      have hrw : (sf0 + sh0 ^ 2 * Fh ^ 2) / sh0 ^ 2 = sf0 / sh0 ^ 2 + Fh ^ 2 := by
        field_simp [hsh0.ne']
      rwa [hrw] at hd
    rw [h1, hexp_negD0_eq]
    exact h2
  have hexp_le : Real.exp (-A_def) ≤ Real.exp (-D0) := by
    have hquad : 0 ≤ Fh * (2 * Real.exp (-A_def) - (1 - Real.exp (-A_def)) * Fh) := by
      have hfac : 0 ≤ 2 * Real.exp (-A_def) - (1 - Real.exp (-A_def)) * Fh := by
        nlinarith [hexp_negA_ge_half, hFh_nn, hFh_le1]
      exact mul_nonneg hFh_nn hfac
    nlinarith
  have hlog_le := Real.log_le_log (Real.exp_pos (-A_def)) hexp_le
  rw [Real.log_exp, Real.log_exp] at hlog_le
  linarith

/-- **`NDLS1c` (`swapDefect4D_le_neutralDefect_add_two_fluxSum_half`).**
    Pointwise level-zero upper bound (with NO `β`-derivative of `fluxSum` and NO `boxFull4D` flux
    hypothesis): `swapDefect4D ≤ neutralDefect + 2 * fluxSum (boxHalf4D L)`. -/
theorem swapDefect4D_le_neutralDefect_add_two_fluxSum_half
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc_all : ∀ a ν, τ a ν ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    swapDefect4D G (charPlaq G R) β L ≤
      neutralDefect G (charPlaq G R) β L τ +
        2 * fluxSum G (charPlaq G R) β (boxHalf4D L) τ := by
  have hs := continuous_charPlaq G R
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G :=
    fun a b ↦ hτc_all a (Fin.succ b)
  have hsh0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hsf0 := sector_zero_pos G hs β (boxFull4D L) τ
  have hFh_nn : 0 ≤ fluxSum G (charPlaq G R) β (boxHalf4D L) τ :=
    Finset.sum_nonneg fun ψ _ ↦
      div_nonneg (sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul ψ) hsh0.le
  have hFf_nn : 0 ≤ fluxSum G (charPlaq G R) β (boxFull4D L) τ := by
    have : NeZero (2 * L) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
      fun _ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    refine Finset.sum_nonneg fun ψ _ ↦ div_nonneg ?_ hsf0.le
    rw [sector_congr_sides G (boxFull4D_eq_cons4 L) (charPlaq G R) β τ ψ]
    exact sector_nonneg_of_sign G R hβ (2 * L) (fun _ ↦ 2 * L) hτc hρ hη hmul ψ
  have hZh := wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0
  have hZf := wilsonPartition4D_eq_sector_mul G hs β (boxFull4D L) τ hτ0
  have hlog_h : Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) =
      Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) +
        Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) := by
    conv_lhs => rw [hZh]
    exact Real.log_mul hsh0.ne' (by linarith)
  have hlog_f : Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) =
      Real.log (sector G (charPlaq G R) β (boxFull4D L) τ 0) +
        Real.log (1 + fluxSum G (charPlaq G R) β (boxFull4D L) τ) := by
    conv_lhs => rw [hZf]
    exact Real.log_mul hsf0.ne' (by linarith)
  have hlog_Fh_le : Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) ≤
      fluxSum G (charPlaq G R) β (boxHalf4D L) τ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith :
      0 < 1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ)
    linarith
  have hlog_Ff_nn : 0 ≤ Real.log (1 + fluxSum G (charPlaq G R) β (boxFull4D L) τ) :=
    Real.log_nonneg (by linarith)
  rw [swapDefect4D_of_nonneg G (charPlaq G R) hβ hL, hlog_h, hlog_f]
  unfold neutralDefect
  linarith

end Sandwich

/-! ## Section 2 (`NDLS2`). Exact First & Second Derivatives and Specific-Heat Convexity -/

section Derivatives

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma hasDerivAt_mgf_pow_ndls
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_m : AEStronglyMeasurable X μ)
    {B : ℝ} (hB_nn : 0 ≤ B) (hX_b : ∀ x, |X x| ≤ B) (k : ℕ) (β₀ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ ∫ x, (X x) ^ k * Real.exp (b * X x) ∂μ)
      (∫ x, (X x) ^ (k + 1) * Real.exp (β₀ * X x) ∂μ) β₀ := by
  set C_dom : ℝ := B ^ (k + 1) * Real.exp ((|β₀| + 1) * B)
  have hint : ∀ (m : ℕ) (b : ℝ),
      Integrable (fun x ↦ (X x) ^ m * Real.exp (b * X x)) μ := fun m b ↦ by
    refine (integrable_const (B ^ m * Real.exp (|b| * B))).mono'
      ((hX_m.pow m).mul (Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul b)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have harg : b * X x ≤ |b| * B :=
      (le_abs_self _).trans
        ((abs_mul b (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg b)))
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX_b x) m)
      (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (pow_nonneg hB_nn m)
  have hF_meas : ∀ᶠ b : ℝ in 𝓝 β₀,
      AEStronglyMeasurable (fun x ↦ (X x) ^ k * Real.exp (b * X x)) μ :=
    Eventually.of_forall fun b ↦ (hint k b).aestronglyMeasurable
  have h_bound : ∀ᵐ x : Ω ∂μ, ∀ b ∈ Metric.ball β₀ 1,
      ‖(X x) ^ (k + 1) * Real.exp (b * X x)‖ ≤ C_dom := by
    refine Eventually.of_forall fun x b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb_abs : |b| ≤ |β₀| + 1 := by linarith [abs_sub_abs_le_abs_sub b β₀]
    have harg : b * X x ≤ (|β₀| + 1) * B :=
      (le_abs_self _).trans ((abs_mul b (X x)).trans_le
        (mul_le_mul hb_abs (hX_b x) (abs_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX_b x) (k + 1))
      (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (pow_nonneg hB_nn (k + 1))
  have h_diff : ∀ᵐ x : Ω ∂μ, ∀ b ∈ Metric.ball β₀ 1,
      HasDerivAt (fun r : ℝ ↦ (X x) ^ k * Real.exp (r * X x))
        ((X x) ^ (k + 1) * Real.exp (b * X x)) b := by
    refine Eventually.of_forall fun x b _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ r * X x) (X x) b :=
      ((hasDerivAt_id b).mul_const (X x)).congr_deriv (one_mul _)
    exact (hlin.exp.const_mul ((X x) ^ k)).congr_deriv (by rw [pow_succ]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (b : ℝ) (x : Ω) ↦ (X x) ^ k * Real.exp (b * X x))
    (F' := fun (b : ℝ) (x : Ω) ↦ (X x) ^ (k + 1) * Real.exp (b * X x))
    (x₀ := β₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds β₀ one_pos)
    hF_meas (hint k β₀) (hint (k + 1) β₀).aestronglyMeasurable
    h_bound (integrable_const C_dom) h_diff).2

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma continuous_twPlaqSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (ζ : Plaquette4D N → G) :
    Continuous (twPlaqSum s ζ) :=
  continuous_finsetSum _ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma exists_twPlaqSum_bound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ζ : Plaquette4D N → G) (U : Link4D N → G), |twPlaqSum s ζ U| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  set B_s : ℝ := max B₀ 0
  have hBs_nn : 0 ≤ B_s := le_max_right B₀ 0
  refine ⟨(Fintype.card (Plaquette4D N) : ℝ) * B_s, by positivity, fun ζ U ↦ ?_⟩
  unfold twPlaqSum
  calc |∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)|
      ≤ ∑ p : Plaquette4D N, |s (ζ p * plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D N, B_s := Finset.sum_le_sum fun p _ ↦ by
        have h1 : |s (ζ p * plaquetteHolonomy4D U p)| ≤ B₀ := by
          simpa [Real.norm_eq_abs] using hB₀ (ζ p * plaquetteHolonomy4D U p) (Set.mem_univ _)
        exact h1.trans (le_max_left B₀ 0)
    _ = (Fintype.card (Plaquette4D N) : ℝ) * B_s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **`NDLS2a` (`hasDerivAt_log_sector_zero`, `hasDerivAt_sectorMeanAction`).**
    Exact first and second `β`-derivatives of `log (sector G s β N τ 0)`. -/
theorem hasDerivAt_log_sector_zero_and_meanAction
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) :
    HasDerivAt (fun b : ℝ ↦ Real.log (sector G s b N τ (0 : AddChar A ℂ)))
      (sectorMeanAction G s β N τ) β ∧
    HasDerivAt (fun b : ℝ ↦ sectorMeanAction G s b N τ)
      (sectorSpecificHeat G s β N τ) β := by
  obtain ⟨B, hB_nn, hB⟩ := exists_twPlaqSum_bound G (N := N) hs
  let S₀ : ℝ → ℝ := fun b ↦ sector G s b N τ (0 : AddChar A ℂ)
  let S₁ : ℝ → ℝ := fun b ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
    ∫ U : Link4D N → G,
      twPlaqSum s (timeTwist 0 (τ a)) U * twBoltzmann s b (timeTwist 0 (τ a)) U
        ∂(linkHaar4D G N)
  let S₂ : ℝ → ℝ := fun b ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
    ∫ U : Link4D N → G,
      (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 * twBoltzmann s b (timeTwist 0 (τ a)) U
        ∂(linkHaar4D G N)
  have hdS₀ : ∀ b : ℝ, HasDerivAt S₀ (S₁ b) b := fun b ↦ by
    have heq : S₀ = fun r : ℝ ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
        ∫ U : Link4D N → G, (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 0 *
          Real.exp (r * twPlaqSum s (timeTwist 0 (τ a)) U) ∂(linkHaar4D G N) := by
      funext r
      dsimp only [S₀]
      unfold sector Zt twPartition twBoltzmann
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [AddChar.zero_apply, Complex.one_re, one_mul]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      simp [twPlaqSum]
    rw [heq]
    have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ (Finset.univ : Finset A)) ↦
      hasDerivAt_mgf_pow_ndls (linkHaar4D G N)
        (continuous_twPlaqSum G hs (timeTwist 0 (τ a))).aestronglyMeasurable
        hB_nn (hB (timeTwist 0 (τ a))) 0 b
    refine (hsum.const_mul (Fintype.card A : ℝ)⁻¹).congr_deriv ?_
    dsimp only [S₁]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    simp only [zero_add, pow_one, twBoltzmann, twPlaqSum]
  have hdS₁ : ∀ b : ℝ, HasDerivAt S₁ (S₂ b) b := fun b ↦ by
    have heq : S₁ = fun r : ℝ ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
        ∫ U : Link4D N → G, (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 1 *
          Real.exp (r * twPlaqSum s (timeTwist 0 (τ a)) U) ∂(linkHaar4D G N) := by
      funext r
      dsimp only [S₁]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      simp only [pow_one, twBoltzmann, twPlaqSum]
    rw [heq]
    have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ (Finset.univ : Finset A)) ↦
      hasDerivAt_mgf_pow_ndls (linkHaar4D G N)
        (continuous_twPlaqSum G hs (timeTwist 0 (τ a))).aestronglyMeasurable
        hB_nn (hB (timeTwist 0 (τ a))) 1 b
    refine (hsum.const_mul (Fintype.card A : ℝ)⁻¹).congr_deriv ?_
    dsimp only [S₂]
    congr 1
  have hS₀_pos : 0 < S₀ β := sector_zero_pos G hs β N τ
  have hlog : HasDerivAt (fun b : ℝ ↦ Real.log (S₀ b)) (S₁ β / S₀ β) β :=
    (hdS₀ β).log hS₀_pos.ne'
  have hquot : HasDerivAt (fun b : ℝ ↦ S₁ b / S₀ b)
      ((S₂ β * S₀ β - S₁ β * S₁ β) / (S₀ β) ^ 2) β :=
    (hdS₁ β).div (hdS₀ β) hS₀_pos.ne'
  have hsh_eq : (S₂ β * S₀ β - S₁ β * S₁ β) / (S₀ β) ^ 2 =
      sectorSpecificHeat G s β N τ := by
    unfold sectorSpecificHeat sectorMeanAction
    dsimp only [S₀, S₁, S₂] at hS₀_pos ⊢
    field_simp [hS₀_pos.ne']
  exact ⟨hlog, hquot.congr_deriv hsh_eq⟩

/-- **`NDLS2b` (`hasDerivAt_neutralDefect_and_slope`).**
    Exact first and second `β`-derivatives of `neutralDefect G s β L τ`. -/
theorem hasDerivAt_neutralDefect_and_slope
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    HasDerivAt (fun b : ℝ ↦ neutralDefect G s b L τ) (neutralSlope G s β L τ) β ∧
    HasDerivAt (fun b : ℝ ↦ neutralSlope G s b L τ) (neutralCurvature G s β L τ) β := by
  obtain ⟨hd0_h, hd1_h⟩ := hasDerivAt_log_sector_zero_and_meanAction G hs β (boxHalf4D L) τ
  obtain ⟨hd0_f, hd1_f⟩ := hasDerivAt_log_sector_zero_and_meanAction G hs β (boxFull4D L) τ
  exact ⟨((hd0_h.const_mul 2).sub hd0_f).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
    ((hd1_h.const_mul 2).sub hd1_f).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩

/-- **`NDLS2c` (`sectorSpecificHeat_nonneg`, `sectorSpecificHeat_le_card_mul_sq`).**
    Convexity (`0 ≤ sectorSpecificHeat`) and universal ceiling `(card (Plaquette4D N) * B_s) ^ 2`
    of `log (sector ... 0)` at every real coupling `β`. -/
theorem sectorSpecificHeat_bounds
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s)
    {B_s : ℝ} (_hBs_nn : 0 ≤ B_s) (hs_bd : ∀ u : G, |s u| ≤ B_s)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) :
    0 ≤ sectorSpecificHeat G s β N τ ∧
    sectorSpecificHeat G s β N τ ≤ ((Fintype.card (Plaquette4D N) : ℝ) * B_s) ^ 2 := by
  have hs0_pos := sector_zero_pos G hs β N τ
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set μ : ℝ := sectorMeanAction G s β N τ
  have hint_sq : ∀ a : A, Integrable (fun U : Link4D N → G ↦
      (twPlaqSum s (timeTwist 0 (τ a)) U - μ) ^ 2 *
        twBoltzmann s β (timeTwist 0 (τ a)) U) (linkHaar4D G N) := fun a ↦
    ((((continuous_twPlaqSum G hs (timeTwist 0 (τ a))).sub continuous_const).pow 2).mul
      (continuous_twBoltzmann G (N := N) hs β (timeTwist 0 (τ a)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_2 : ∀ a : A, Integrable (fun U : Link4D N → G ↦
      (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
        twBoltzmann s β (timeTwist 0 (τ a)) U) (linkHaar4D G N) := fun a ↦
    (((continuous_twPlaqSum G hs (timeTwist 0 (τ a))).pow 2).mul
      (continuous_twBoltzmann G (N := N) hs β (timeTwist 0 (τ a)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_1 : ∀ a : A, Integrable (fun U : Link4D N → G ↦
      twPlaqSum s (timeTwist 0 (τ a)) U *
        twBoltzmann s β (timeTwist 0 (τ a)) U) (linkHaar4D G N) := fun a ↦
    ((continuous_twPlaqSum G hs (timeTwist 0 (τ a))).mul
      (continuous_twBoltzmann G (N := N) hs β (timeTwist 0 (τ a)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_0 : ∀ a : A, Integrable (twBoltzmann s β (timeTwist 0 (τ a))) (linkHaar4D G N) :=
    fun a ↦ (continuous_twBoltzmann G (N := N) hs β
      (timeTwist 0 (τ a))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar_nn : 0 ≤ ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
      ∫ U : Link4D N → G,
        (twPlaqSum s (timeTwist 0 (τ a)) U - μ) ^ 2 *
          twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) /
      sector G s β N τ (0 : AddChar A ℂ) := by
    refine div_nonneg (mul_nonneg (inv_nonneg.mpr hcard_pos.le) ?_) hs0_pos.le
    exact Finset.sum_nonneg fun a _ ↦ integral_nonneg fun U ↦
      mul_nonneg (sq_nonneg _) (twBoltzmann_pos s β (timeTwist 0 (τ a)) U).le
  have hvar_eq : ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
      ∫ U : Link4D N → G,
        (twPlaqSum s (timeTwist 0 (τ a)) U - μ) ^ 2 *
          twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) /
      sector G s β N τ (0 : AddChar A ℂ) = sectorSpecificHeat G s β N τ := by
    have heach : ∀ a : A,
        (∫ U : Link4D N → G,
          (twPlaqSum s (timeTwist 0 (τ a)) U - μ) ^ 2 *
            twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) =
        (∫ U : Link4D N → G,
          (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
            twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) -
        2 * μ * (∫ U : Link4D N → G,
          twPlaqSum s (timeTwist 0 (τ a)) U *
            twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) +
        μ ^ 2 * Zt G s β N (τ a) := fun a ↦ by
      have hfun : (fun U : Link4D N → G ↦
          (twPlaqSum s (timeTwist 0 (τ a)) U - μ) ^ 2 *
            twBoltzmann s β (timeTwist 0 (τ a)) U) =
          fun U ↦ ((twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
              twBoltzmann s β (timeTwist 0 (τ a)) U +
            (-2 * μ) * (twPlaqSum s (timeTwist 0 (τ a)) U *
              twBoltzmann s β (timeTwist 0 (τ a)) U)) +
            μ ^ 2 * twBoltzmann s β (timeTwist 0 (τ a)) U := by
        funext U; ring
      have hi1 := integral_add ((hint_2 a).add ((hint_1 a).const_mul (-2 * μ)))
        ((hint_0 a).const_mul (μ ^ 2))
      have hi2 := integral_add (hint_2 a) ((hint_1 a).const_mul (-2 * μ))
      dsimp only [Pi.add_apply] at hi1 hi2
      rw [hfun, hi1, hi2, integral_const_mul, integral_const_mul]
      unfold Zt twPartition
      ring
    have hs0_def : sector G s β N τ (0 : AddChar A ℂ) =
        (Fintype.card A : ℝ)⁻¹ * ∑ a : A, Zt G s β N (τ a) := by
      unfold sector
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [AddChar.zero_apply, Complex.one_re, one_mul]
    have hsum_Zt : ∑ a : A, Zt G s β N (τ a) =
        (Fintype.card A : ℝ) * sector G s β N τ (0 : AddChar A ℂ) := by
      rw [hs0_def, mul_inv_cancel_left₀ hcard_pos.ne']
    simp_rw [heach]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_Zt]
    unfold sectorSpecificHeat
    dsimp only [μ, sectorMeanAction]
    field_simp [hs0_pos.ne']
    ring
  refine ⟨by linarith, ?_⟩
  set B_tot : ℝ := (Fintype.card (Plaquette4D N) : ℝ) * B_s
  have hS_bd : ∀ (a : A) (U : Link4D N → G),
      (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 ≤ B_tot ^ 2 := fun a U ↦ by
    have habs : |twPlaqSum s (timeTwist 0 (τ a)) U| ≤ B_tot := by
      unfold twPlaqSum
      calc |∑ p : Plaquette4D N, s (timeTwist 0 (τ a) p * plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |s (timeTwist 0 (τ a) p * plaquetteHolonomy4D U p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D N, B_s := Finset.sum_le_sum fun _ _ ↦ hs_bd _
        _ = B_tot := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2_le : ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
      ∫ U : Link4D N → G,
        (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
          twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) ≤
      B_tot ^ 2 * sector G s β N τ (0 : AddChar A ℂ) := by
    have heach_le : ∀ a ∈ (Finset.univ : Finset A),
        (∫ U : Link4D N → G,
          (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
            twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) ≤
        B_tot ^ 2 * Zt G s β N (τ a) := fun a _ ↦ by
      calc _ ≤ ∫ U : Link4D N → G, B_tot ^ 2 * twBoltzmann s β (timeTwist 0 (τ a)) U
              ∂(linkHaar4D G N) :=
            integral_mono (hint_2 a) ((hint_0 a).const_mul _) fun U ↦
              mul_le_mul_of_nonneg_right (hS_bd a U)
                (twBoltzmann_pos s β (timeTwist 0 (τ a)) U).le
        _ = B_tot ^ 2 * Zt G s β N (τ a) := integral_const_mul _ _
    calc _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, B_tot ^ 2 * Zt G s β N (τ a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach_le) (inv_nonneg.mpr hcard_pos.le)
      _ = B_tot ^ 2 * ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, Zt G s β N (τ a)) := by
          rw [← Finset.mul_sum]; ring
      _ = B_tot ^ 2 * sector G s β N τ (0 : AddChar A ℂ) := by
          unfold sector
          congr 2
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [AddChar.zero_apply, Complex.one_re, one_mul]
  have hdiv_le : ((Fintype.card A : ℝ)⁻¹ * ∑ a : A,
      ∫ U : Link4D N → G,
        (twPlaqSum s (timeTwist 0 (τ a)) U) ^ 2 *
          twBoltzmann s β (timeTwist 0 (τ a)) U ∂(linkHaar4D G N)) /
      sector G s β N τ (0 : AddChar A ℂ) ≤ B_tot ^ 2 :=
    (div_le_iff₀ hs0_pos).mpr h2_le
  unfold sectorSpecificHeat
  nlinarith [sq_nonneg (sectorMeanAction G s β N τ)]

/-- **`NDLS2d` (`neutralCurvature_le_two_mul_fortyeight_sq`).**
    Universal neutral curvature ceiling `neutralCurvature G s β L τ ≤ 2 * (48 * B_s * L ^ 4) ^ 2`.
-/
theorem neutralCurvature_le_two_mul_fortyeight_sq
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s)
    {B_s : ℝ} (hBs_nn : 0 ≤ B_s) (hs_bd : ∀ u : G, |s u| ≤ B_s)
    (β : ℝ) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) :
    neutralCurvature G s β L τ ≤ 2 * (48 * B_s * (L : ℝ) ^ 4) ^ 2 := by
  have hh := (sectorSpecificHeat_bounds G hs hBs_nn hs_bd β (boxHalf4D L) τ).2
  have hf := (sectorSpecificHeat_bounds G hs hBs_nn hs_bd β (boxFull4D L) τ).1
  have hcard : (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) = 48 * (L : ℝ) ^ 4 := by
    rw [card_plaquette4D (boxHalf4D L), Fin.prod_univ_four]
    have h0 : boxHalf4D L 0 = L := rfl
    have h1 : boxHalf4D L 1 = 2 * L := rfl
    have h2 : boxHalf4D L 2 = 2 * L := rfl
    have h3 : boxHalf4D L 3 = 2 * L := rfl
    rw [h0, h1, h2, h3]
    push_cast; ring
  rw [hcard] at hh
  have heq : (48 * (L : ℝ) ^ 4 * B_s) ^ 2 = (48 * B_s * (L : ℝ) ^ 4) ^ 2 := by ring
  rw [heq] at hh
  unfold neutralCurvature
  linarith

end Derivatives

/-! ## Section 3 (`NDLS3`). Landau Window & Square-Root Slope Bounds on `neutralDefect ≥ 0` -/

section LandauNeutral

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`NDLS3a` (`neutralSlope_le_of_curvature_window`).**
    Landau's window inequality for `neutralDefect`: for `0 < h ≤ β`,
    `neutralSlope β ≤ neutralDefect β / h + M_curv * h / 2`. -/
theorem neutralSlope_le_of_curvature_window
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β h M_curv : ℝ}
    (hh : 0 < h) (hhβ : h ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hcurv : ∀ b ∈ Set.Icc (β - h) β, neutralCurvature G (charPlaq G R) b L τ ≤ M_curv) :
    neutralSlope G (charPlaq G R) β L τ ≤
      neutralDefect G (charPlaq G R) β L τ / h + M_curv * h / 2 := by
  have hs := continuous_charPlaq G R
  let D0 : ℝ → ℝ := fun x ↦ neutralDefect G (charPlaq G R) x L τ
  let D1 : ℝ → ℝ := fun x ↦ neutralSlope G (charPlaq G R) x L τ
  let D2 : ℝ → ℝ := fun x ↦ neutralCurvature G (charPlaq G R) x L τ
  have hd : ∀ x : ℝ, HasDerivAt D0 (D1 x) x ∧ HasDerivAt D1 (D2 x) x :=
    fun x ↦ hasDerivAt_neutralDefect_and_slope G hs x L τ
  let ψ : ℝ → ℝ := fun x ↦ D1 x - D1 β - M_curv * (x - β)
  have hdψ : ∀ x : ℝ, HasDerivAt ψ (D2 x - M_curv) x := fun x ↦ by
    have h1 := (hd x).2.sub_const (D1 β)
    have h2 := ((hasDerivAt_id x).sub_const β).const_mul M_curv
    exact (h1.sub h2).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Set.Icc (β - h) β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hdψ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdψ x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hdψ x).deriv]
    linarith [hcurv x ⟨hx.1.le, hx.2.le⟩]
  have hψ_nn : ∀ b ∈ Set.Icc (β - h) β, 0 ≤ ψ b := fun b hb ↦ by
    have h := hψ_anti hb ⟨by linarith, le_rfl⟩ hb.2
    dsimp only [ψ] at h
    linarith
  let φ : ℝ → ℝ := fun x ↦ D0 x - D1 β * (x - β) - M_curv / 2 * (x - β) ^ 2
  have hdφ : ∀ x : ℝ, HasDerivAt φ (ψ x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).sub_const β).const_mul (D1 β)
    have h2 := (((hasDerivAt_id x).sub_const β).pow 2).const_mul (M_curv / 2)
    exact (((hd x).1.sub h1).sub h2).congr_deriv (by dsimp only [ψ, id]; ring)
  have hφ_mono : MonotoneOn φ (Set.Icc (β - h) β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hdφ x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdφ x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hdφ x).deriv]
    exact hψ_nn x ⟨hx.1.le, hx.2.le⟩
  have hle := hφ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hD0_lo_nn : 0 ≤ D0 (β - h) :=
    neutral_defect_nonneg G R (by linarith : 0 ≤ β - h) L hτc hρ hη hmul
  dsimp only [φ] at hle
  have hsub_eq : (β - h) - β = -h := by ring
  have hself : β - β = 0 := sub_self β
  rw [hsub_eq, hself] at hle
  have hineq : D1 β * h ≤ D0 β + M_curv * h ^ 2 / 2 := by nlinarith
  calc D1 β ≤ (D0 β + M_curv * h ^ 2 / 2) / h := (le_div_iff₀ hh).mpr hineq
    _ = D0 β / h + M_curv * h / 2 := by field_simp [hh.ne']

/-- **`NDLS3b` (`neutralSlope_le_sqrt_neutralDefect`).**
    Unconditional square-root Landau slope bound: for `0 < β` and
    `sqrt (neutralDefect β) ≤ 48 * d * L ^ 4 * β`,
    `neutralSlope β ≤ 96 * d * L ^ 4 * sqrt (neutralDefect β)`. -/
theorem neutralSlope_le_sqrt_neutralDefect
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (hd_pos : 0 < d) (R : ContUnitaryRep G d) {β : ℝ} (hβ_pos : 0 < β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hwin : Real.sqrt (neutralDefect G (charPlaq G R) β L τ) ≤
      48 * (d : ℝ) * (L : ℝ) ^ 4 * β) :
    neutralSlope G (charPlaq G R) β L τ ≤
      96 * (d : ℝ) * (L : ℝ) ^ 4 *
        Real.sqrt (neutralDefect G (charPlaq G R) β L τ) := by
  set D0 : ℝ := neutralDefect G (charPlaq G R) β L τ
  set K48 : ℝ := 48 * (d : ℝ) * (L : ℝ) ^ 4
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hK48_pos : 0 < K48 := by
    dsimp only [K48]
    have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    positivity
  have hD0_nn : 0 ≤ D0 := neutral_defect_nonneg G R hβ_pos.le L hτc hρ hη hmul
  have hcurv_all : ∀ b : ℝ, neutralCurvature G (charPlaq G R) b L τ ≤ 2 * K48 ^ 2 :=
    fun b ↦ neutralCurvature_le_two_mul_fortyeight_sq G (continuous_charPlaq G R)
      (Nat.cast_nonneg d) (abs_charPlaq_le_dim G R) b L τ
  rcases eq_or_lt_of_le hD0_nn with hD0_zero | hD0_pos
  · rw [← hD0_zero, Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    set s_pos : ℝ := neutralSlope G (charPlaq G R) β L τ
    set h : ℝ := min β (s_pos / (2 * K48 ^ 2))
    have hh_pos : 0 < h := lt_min hβ_pos (div_pos hgt (by positivity))
    have hh_le_β : h ≤ β := min_le_left _ _
    have hh_le_s : h ≤ s_pos / (2 * K48 ^ 2) := min_le_right _ _
    have hlandau := neutralSlope_le_of_curvature_window G R hh_pos hh_le_β L
      hτc hρ hη hmul (fun b _ ↦ hcurv_all b)
    change s_pos ≤ D0 / h + 2 * K48 ^ 2 * h / 2 at hlandau
    rw [← hD0_zero, zero_div, zero_add] at hlandau
    have hhalf : 2 * K48 ^ 2 * h / 2 ≤ s_pos / 2 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 2 * K48 ^ 2)).mp hh_le_s
      linarith
    linarith
  · set h : ℝ := Real.sqrt D0 / K48
    have hh_pos : 0 < h := div_pos (Real.sqrt_pos.mpr hD0_pos) hK48_pos
    have hh_le_β : h ≤ β := (div_le_iff₀ hK48_pos).mpr (by dsimp only [K48]; linarith)
    have hlandau := neutralSlope_le_of_curvature_window G R hh_pos hh_le_β L
      hτc hρ hη hmul (fun b _ ↦ hcurv_all b)
    have hsq : (Real.sqrt D0) ^ 2 = D0 := Real.sq_sqrt hD0_nn
    have halg : D0 / h + 2 * K48 ^ 2 * h / 2 = 96 * (d : ℝ) * (L : ℝ) ^ 4 * Real.sqrt D0 := by
      dsimp only [h]
      have hrt_ne : Real.sqrt D0 ≠ 0 := (Real.sqrt_pos.mpr hD0_pos).ne'
      field_simp [hK48_pos.ne', hrt_ne]
      rw [hsq]
      dsimp only [K48]
      ring
    rwa [halg] at hlandau

end LandauNeutral

/-! ## Section 4 (`NDLS4`). `$O(L⁻⁴)$-Free` Constant-Flux-Level `(UNB)` Synthesis -/

section ConstantFluxUNB

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma one_div_eighty_le_log_two : (1 / 80 : ℝ) ≤ Real.log 2 := by
  have h2 : Real.exp (1 / 80 : ℝ) ≤ 2 := by
    have hneg : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 80 : ℝ))]
    have hprod : Real.exp (1 / 80 : ℝ) * Real.exp (-(1 / 80 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hm := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 80 : ℝ)).le
    rw [hprod] at hm
    linarith
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr h2

/-- **`NDLS4a` (`lastColdOf_double_of_neutralSlope_and_const_flux`).**
    Doubling gain `lastColdOf N + 1 / (6000 * K) ≤ lastColdOf (2 * N)` from a slope bound `K` on
    `neutralSlope` AND the **constant `1 / 3000` level bound** on `fluxSum (boxHalf4D N)` over
    `{neutralDefect ≤ 19 / 1500}` — with ZERO `β`-derivative of `fluxSum`! -/
theorem lastColdOf_double_of_neutralSlope_and_const_flux
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {A : Type*} [AddCommGroup A] [Fintype A]
    {N : ℕ} [NeZero N] {K : ℝ} (hK : 0 < K)
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc_all : ∀ a ν, τ a ν ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), L₀.carrier.rep.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin L₀.repDim) (Fin L₀.repDim) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hslope_neut : ∀ b : ℝ, lastColdOf G L₀ N ≤ b →
      neutralDefect G L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      neutralSlope G L₀.carrier.wilsonPlaq b N τ ≤ K)
    (hflux_const : ∀ b : ℝ, lastColdOf G L₀ N ≤ b →
      neutralDefect G L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      fluxSum G L₀.carrier.wilsonPlaq b (boxHalf4D N) τ ≤ 1 / 3000) :
    lastColdOf G L₀ N + 1 / (6000 * K) ≤ lastColdOf G L₀ (2 * N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set b₀ : ℝ := lastColdOf G L₀ N
  have hb₀_pos : 0 < b₀ := lastColdOf_pos G L₀ hN
  have hbar₀ : swapDefect4D G L₀.carrier.wilsonPlaq b₀ N ≤ 1 / 80 :=
    (lastColdOf_bar G L₀ hN).le
  have hD0_base : neutralDefect G L₀.carrier.wilsonPlaq b₀ N τ ≤ 1 / 80 :=
    (neutralDefect_le_swapDefect4D_of_le_log_two G L₀.carrier.rep hb₀_pos.le N
      hτ0 (fun a b ↦ hτc_all a (Fin.succ b)) hρ hη hmul
      (hbar₀.trans one_div_eighty_le_log_two)).trans hbar₀
  have hder : ∀ x : ℝ, b₀ ≤ x →
      HasDerivAt (fun b : ℝ ↦ neutralDefect G L₀.carrier.wilsonPlaq b N τ)
        (neutralSlope G L₀.carrier.wilsonPlaq x N τ) x :=
    fun x _ ↦ (hasDerivAt_neutralDefect_and_slope G L₀.carrier.continuous_wilsonPlaq x N τ).1
  have hstretch := sublevel_stretch_open_of_ge
    (f := fun b : ℝ ↦ neutralDefect G L₀.carrier.wilsonPlaq b N τ)
    (f' := fun x : ℝ ↦ neutralSlope G L₀.carrier.wilsonPlaq x N τ)
    hK (by norm_num : (1 / 80 : ℝ) ≤ 19 / 1500) hder hD0_base hslope_neut
  have he_len : (19 / 1500 - 1 / 80 : ℝ) / K = 1 / (6000 * K) := by
    field_simp [hK.ne']
    norm_num
  have hstep : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / (6000 * K) →
      b₀ + δ ≤ lastColdOf G L₀ (2 * N) := by
    intro δ hδ0 hδ_lt
    have hmem : b₀ + δ ∈ Set.Ico b₀ (b₀ + (19 / 1500 - 1 / 80) / K) :=
      ⟨by linarith, by rw [he_len]; linarith⟩
    have hD0_le : neutralDefect G L₀.carrier.wilsonPlaq (b₀ + δ) N τ ≤ 19 / 1500 :=
      hstretch (b₀ + δ) hmem
    have hFh_le : fluxSum G L₀.carrier.wilsonPlaq (b₀ + δ) (boxHalf4D N) τ ≤ 1 / 3000 :=
      hflux_const (b₀ + δ) (by linarith) hD0_le
    have hswap_le : swapDefect4D G L₀.carrier.wilsonPlaq (b₀ + δ) N ≤ 1 / 75 := by
      have h1 : swapDefect4D G L₀.carrier.wilsonPlaq (b₀ + δ) N ≤
          neutralDefect G L₀.carrier.wilsonPlaq (b₀ + δ) N τ +
            2 * fluxSum G L₀.carrier.wilsonPlaq (b₀ + δ) (boxHalf4D N) τ :=
        swapDefect4D_le_neutralDefect_add_two_fluxSum_half G L₀.carrier.rep
          (by linarith : 0 ≤ b₀ + δ) N hτ0 hτc_all hρ hη hmul
      linarith
    exact lastColdOf_add_le_double G L₀ hN hswap_le
  have hpos_gain : (0 : ℝ) < 1 / (6000 * K) := one_div_pos.mpr (mul_pos (by norm_num) hK)
  by_contra hcon
  have hcon' : lastColdOf G L₀ (2 * N) < b₀ + 1 / (6000 * K) := not_le.mp hcon
  have hbase := hstep 0 le_rfl hpos_gain
  have hmid := hstep ((lastColdOf G L₀ (2 * N) - b₀ + 1 / (6000 * K)) / 2)
    (by linarith) (by linarith)
  linarith

/-- **`NDLS4b` (`unboundedCold_of_neutralSlope_and_const_flux`).**
    **`$O(L⁻⁴)$-Free` Constant-Flux-Level `(UNB)` Master Bridge:** for any continuous coupling
    prefactor `C_neut : ℝ → ℝ`, bounding ONLY `neutralSlope ≤ C_neut β * (k + 1)` and the
    side-independent constant level `fluxSum (boxHalf4D (2 ^ k * M)) ≤ 1 / 3000` on
    `{neutralDefect ≤ 19 / 1500}` discharges `UnboundedCold`! -/
theorem unboundedCold_of_neutralSlope_and_const_flux
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {A : Type*} [AddCommGroup A] [Fintype A]
    {M : ℕ} (hM : 0 < M)
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc_all : ∀ a ν, τ a ν ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), L₀.carrier.rep.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin L₀.repDim) (Fin L₀.repDim) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    {C_neut : ℝ → ℝ} (hC_cont : Continuous C_neut)
    (hslope_neut : ∀ (k N : ℕ) [NeZero N] (b : ℝ),
      N = 2 ^ k * M →
      lastColdOf G L₀ N ≤ b →
      neutralDefect G L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      neutralSlope G L₀.carrier.wilsonPlaq b N τ ≤ C_neut b * ((k : ℝ) + 1))
    (hflux_const : ∀ (k N : ℕ) [NeZero N] (b : ℝ),
      N = 2 ^ k * M →
      lastColdOf G L₀ N ≤ b →
      neutralDefect G L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      fluxSum G L₀.carrier.wilsonPlaq b (boxHalf4D N) τ ≤ 1 / 3000) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  by_contra hnot
  have hnot' := hnot
  unfold UnboundedCold at hnot'
  push Not at hnot'
  obtain ⟨B₀, hB₀⟩ := hnot'
  set B : ℝ := max B₀ 1
  obtain ⟨M_B, hM_B⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := B)).bddAbove_image hC_cont.continuousOn
  set c_B : ℝ := max M_B 1
  have hcB_pos : 0 < c_B := lt_of_lt_of_le zero_lt_one (le_max_right M_B 1)
  have hgain : ∀ k : ℕ,
      lastColdOf G L₀ (2 ^ k * M) + 1 / (6000 * (c_B * ((k : ℝ) + 1))) ≤
        lastColdOf G L₀ (2 * (2 ^ k * M)) := by
    intro k
    have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
    have : NeZero (2 ^ k * M) := ⟨hNk.ne'⟩
    refine lastColdOf_double_of_neutralSlope_and_const_flux G L₀
      (N := 2 ^ k * M) (K := c_B * ((k : ℝ) + 1)) (mul_pos hcB_pos (by positivity))
      hτ0 hτc_all hρ hη hmul (fun b hlast hD0 ↦ ?_) (fun b hlast hD0 ↦ ?_)
    · have hFh_le : fluxSum G L₀.carrier.wilsonPlaq b (boxHalf4D (2 ^ k * M)) τ ≤ 1 / 3000 :=
        hflux_const k (2 ^ k * M) b rfl hlast hD0
      have hb_nn : 0 ≤ b := (lastColdOf_pos G L₀ hNk).le.trans hlast
      have h75 : swapDefect4D G L₀.carrier.wilsonPlaq b (2 ^ k * M) ≤ 1 / 75 := by
        have h1 : swapDefect4D G L₀.carrier.wilsonPlaq b (2 ^ k * M) ≤
            neutralDefect G L₀.carrier.wilsonPlaq b (2 ^ k * M) τ +
              2 * fluxSum G L₀.carrier.wilsonPlaq b (boxHalf4D (2 ^ k * M)) τ :=
          swapDefect4D_le_neutralDefect_add_two_fluxSum_half G L₀.carrier.rep
            hb_nn (2 ^ k * M) hτ0 hτc_all hρ hη hmul
        linarith
      have hb_le_B : b ≤ B := by
        by_contra hgt
        have hB₀_b : B₀ ≤ b := (le_max_left B₀ 1).trans (not_le.mp hgt).le
        have hdbl := general_double_of_le_seventy_five G L₀ b (2 ^ k * M) h75
        have hwarm := hB₀ b hB₀_b (2 * (2 ^ k * M)) (Nat.mul_pos two_pos hNk)
        linarith
      have hC_le : C_neut b ≤ c_B :=
        (hM_B (Set.mem_image_of_mem C_neut ⟨hb_nn, hb_le_B⟩)).trans (le_max_left M_B 1)
      exact (hslope_neut k (2 ^ k * M) b rfl hlast hD0).trans
        (mul_le_mul_of_nonneg_right hC_le (by positivity))
    · exact hflux_const k (2 ^ k * M) b rfl hlast hD0
  have hpos : (0 : ℝ) < 1 / (6000 * c_B) := one_div_pos.mpr (mul_pos (by norm_num) hcB_pos)
  have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos
  have hdiv : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / (6000 * (c_B * ((j : ℝ) + 1)))) atTop atTop := by
    refine h2.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_mul_one_div, mul_assoc]
  have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L₀ (2 ^ k * M)) atTop atTop :=
    tendsto_atTop_mono
      (lastColdOf_dyadic_ge G L₀ hM (fun k ↦ 1 / (6000 * (c_B * ((k : ℝ) + 1)))) hgain)
      (tendsto_atTop_add_const_left _ _ hdiv)
  obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop B₀).exists
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have hbar_k := (lastColdOf_bar G L₀ hNk).le
  have hwarm := hB₀ (lastColdOf G L₀ (2 ^ k * M)) hk (2 ^ k * M) hNk
  linarith

end ConstantFluxUNB

end

end Aperanton.NeutralDefectLevelSplitAndLandauSlope4D
