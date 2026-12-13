/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicCirclePinByPinTwistBridge4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Concrete 4D Pinned-Holonomy Reflection Positivity (`50.3(a,b,c)`) and Unconditional `SU(2)`
# Mean-Current Integral Bound (`54.3`)
# (`Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D`, `PBHR1`–`PBHR4`)

Manual Wave-8 `HEAD`-only investigation of Reading Log `50.3`, `50.10(1)`, and `54.3` toward the
flux half of `(UNB)`:
1. **Reflection-commuting gauge shift & class invariance (`PBHR1`, `50.3(a)`):**
   Constructs on any 4D torus `N` with even time side `N 0 = 2 * n` (`2 ≤ n`, `2 ≤ N 1`) the
   positive-half pinned-wall weight `posHalfPinWeight`, two-wall partition function
   `twoPinPartition4D G s β β_pin N g₁ g₂`, and single-pin holonomy partition function
   `pinnedHolonomyZ4D G s β β_pin N g := twoPinPartition4D ... g 1` on `linkHaar4D G N`. Using the
   reflection-commuting spatial gauge transformation `sliceGauge1 h` (`sliceGauge1 h ∘ reflSite0 =
   sliceGauge1 h`), proves `twoPinPartition4D ... g₁ g₂ = pinnedHolonomyZ4D ... (g₂⁻¹ * g₁)`
   (in particular `twoPinPartition4D ... g g = pinnedHolonomyZ4D ... 1`), strict positivity, and
   conjugation class invariance `pinnedHolonomyZ4D ... (k * g * k⁻¹) = pinnedHolonomyZ4D ... g`
   (`50.3(a)`).
2. **Reflection positive-definiteness on `G` & unconditional `|Z_pin(g)| ≤ Z_pin(1)` (`PBHR2`,
   `50.3(b,c)`):**
   Applying `ymExpect4D_site_reflection_positive` to `∑_i c_i * posHalfPinWeight (g_i)` proves
   `0 ≤ ∑_i ∑_j c_i * c_j * pinnedHolonomyZ4D ... ((g_j)⁻¹ * g_i)` across **all** `g : ι → G`
   (`50.3(b)`, full non-abelian group positive-definiteness, not merely on `Z(G)`!), inversion
   symmetry `Z_pin(g⁻¹) = Z_pin(g)`, and the **unconditional** bound
   `|pinnedHolonomyZ4D G s β β_pin N g| ≤ pinnedHolonomyZ4D G s β β_pin N 1` (`50.3(c)`, discharging
   the `Z(t) ≤ Z(0)` hypothesis of `PVS1` on `linkHaar4D G N`!).
3. **Unconditional concrete 4D `SU(2)` `54.3` mean-current bound (`PBHR3`):**
   Lifts `su2AxisExp n₁ n₂ n₃ t` (`n₁^2 + n₂^2 + n₃^2 = 1`) into `SU2Group` (`su2AxisGroup`),
   linking `1` (`t = 0`) to `su2NegOne` (`t = π`), differentiates `Z_pin(su2AxisGroup t)` under
   `linkHaar4D SU2Group N`, and proves **with zero unproved measure hypotheses** (`54.3`):
   `1 - Z_pin(su2NegOne) / Z_pin(1) ≤ ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D ... t|`.
4. **Zero-pinning & `SO(3)` center-blind foils (`PBHR4`):**
   Proves `pinnedHolonomyZ4D ... β 0 N g = wilsonPartition4D G s β N` (`β_pin = 0`) and exact
   vanishing `1 - Z_pin(z) / Z_pin(1) = 0` for any `z`-blind action (`SO(3)` / adjoint foil).

`W = 0` on Osterwalder–Schrader site reflection positivity, Haar gauge invariance, and FTC.

## What this file proves

- `PBHR1` (`twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv`, `pinnedHolonomyZ4D_pos`,
  `pinnedHolonomyZ4D_conj`):
  Exact gauge-shift reduction `Z_two(g₁, g₂) = Z_pin(g₂⁻¹ * g₁)`, strict positivity, and class
  invariance `Z_pin(k * g * k⁻¹) = Z_pin(g)` (`50.3(a)`).
- `PBHR2` (`pinnedHolonomyZ4D_posDef_50_3_b`, `pinnedHolonomyZ4D_inv`,
  `abs_pinnedHolonomyZ4D_le_one_50_3_c`):
  Full-group positive-definiteness (`50.3(b)`), inversion symmetry, and unconditional
  `|Z_pin(g)| ≤ Z_pin(1)` (`50.3(c)`).
- `PBHR3` (`su2AxisGroup`, `su2AxisGroup_endpoints_and_inv`, `su2PinnedMeanCurrent4D`,
  `su2_pinned_mean_current_integral_bound_54_3`):
  Unconditional 4D `SU(2)` mean-current integral bound for `1 - Z_pin(su2NegOne) / Z_pin(1)`
  along any unit axis `(n₁, n₂, n₃) ∈ S²` (`54.3`).
- `PBHR4` (`pinnedHolonomyZ4D_beta_pin_zero`, `pinnedHolonomyZ4D_eq_of_blind`):
  Exact `β_pin = 0` anchor and center-blind `SO(3)` foil (`Z_pin(z) = Z_pin(1)`).

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `su2_pinned_mean_current_integral_bound_54_3` proves the representation of `54.3` on
  `linkHaar4D SU2Group N` with no hypothesis on `Z_pin(t) ≤ Z_pin(0)`, but does not bound
  `∫_0^π |su2PinnedMeanCurrent4D ... t| dt` below `1` at intermediate or large `β`.
-/

set_option autoImplicit false

namespace Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D

noncomputable section

/-! ## Section 1 (`PBHR1`): 4D Pinned-Wall Weights, Reflection-Commuting Gauge Shift & `50.3(a)` -/

/-- Sites on the positive-half seam `x 0 = 1, x 1 = 0` inside `Site4D N`. -/
def pinSliceSites (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Finset (Site4D N) :=
  Finset.univ.filter (fun x : Site4D N ↦ x 0 = 1 ∧ x 1 = 0)

/-- Positive-half boundary-pin Boltzmann factor coupling `(x, 1)` (`x ∈ pinSliceSites N`) to `g`. -/
def posHalfPinWeight {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β_pin : ℝ) (g : G) (U : Link4D N → G) : ℝ :=
  Real.exp (β_pin * ∑ x ∈ pinSliceSites N, s (g⁻¹ * U (x, 1)))

/-- Reflection-glued two-pin 4D partition function on `linkHaar4D G N`. -/
def twoPinPartition4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (g₁ g₂ : G) : ℝ :=
  ∫ U : Link4D N → G,
    wilsonBoltzmann4D s β U *
      (posHalfPinWeight s β_pin g₁ (reflLinkConfig0 U) * posHalfPinWeight s β_pin g₂ U)
    ∂(linkHaar4D G N)

/-- Concrete 4D pinned-holonomy partition function `Z_pin(g) := Z_two(g, 1)` (`50.3`). -/
def pinnedHolonomyZ4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (g : G) : ℝ :=
  twoPinPartition4D G s β β_pin N g 1

/-- Spatial slice gauge transformation equal to `h` on `{y | y 1 = 0}` and `1` elsewhere. -/
def sliceGauge1 {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h : G) (y : Site4D N) : G :=
  if y 1 = 0 then h else 1

private lemma sliceGauge1_reflSite0 {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h : G) (y : Site4D N) :
    sliceGauge1 h (reflSite0 y) = sliceGauge1 h y := by
  unfold sliceGauge1 reflSite0
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  rw [Function.update_of_ne h10]

private lemma reflLinkConfig0_gaugeTransform_sliceGauge1
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h : G) (U : Link4D N → G) :
    reflLinkConfig0 (gaugeTransform4D (sliceGauge1 h) U) =
      gaugeTransform4D (sliceGauge1 h) (reflLinkConfig0 U) := by
  funext ⟨x, μ⟩
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  by_cases hμ : μ = 0
  · subst hμ
    unfold reflLinkConfig0 gaugeTransform4D
    simp only [↓reduceIte, reflLinkPerm0_apply]
    have hc1 : (Function.update x 0 (-x 0 - 1)) 1 = x 1 := Function.update_of_ne h10 ..
    have hc2 : (shiftSite4D (Function.update x 0 (-x 0 - 1)) 0) 1 = x 1 := by
      unfold shiftSite4D
      rw [Function.update_of_ne h10, hc1]
    have hc3 : (shiftSite4D x 0) 1 = x 1 := by
      unfold shiftSite4D
      exact Function.update_of_ne h10 ..
    have hg1 : sliceGauge1 h (Function.update x 0 (-x 0 - 1)) = sliceGauge1 h x := by
      unfold sliceGauge1; rw [hc1]
    have hg2 : sliceGauge1 h (shiftSite4D (Function.update x 0 (-x 0 - 1)) 0) =
        sliceGauge1 h x := by
      unfold sliceGauge1; rw [hc2]
    have hg3 : sliceGauge1 h (shiftSite4D x 0) = sliceGauge1 h x := by
      unfold sliceGauge1; rw [hc3]
    rw [hg1, hg2, hg3]
    group
  · unfold reflLinkConfig0 gaugeTransform4D
    simp only [hμ, ↓reduceIte, reflLinkPerm0_apply]
    have hsh : (shiftSite4D (reflSite0 x) μ) 1 = (shiftSite4D x μ) 1 := by
      unfold shiftSite4D reflSite0
      by_cases hm1 : μ = 1
      · subst hm1
        rw [Function.update_self, Function.update_self, Function.update_of_ne h10]
      · have h1m : (1 : Fin 4) ≠ μ := Ne.symm hm1
        rw [Function.update_of_ne h1m, Function.update_of_ne h1m, Function.update_of_ne h10]
    have hg_sh : sliceGauge1 h (shiftSite4D (reflSite0 x) μ) =
        sliceGauge1 h (shiftSite4D x μ) := by
      unfold sliceGauge1; rw [hsh]
    rw [sliceGauge1_reflSite0, hg_sh]

private lemma posHalfPinWeight_sliceGauge1
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN1 : 2 ≤ N 1) (s : G → ℝ) (β_pin : ℝ) (g h : G) (U : Link4D N → G) :
    posHalfPinWeight s β_pin g (gaugeTransform4D (sliceGauge1 h) U) =
      posHalfPinWeight s β_pin (h⁻¹ * g) U := by
  have : Fact (1 < N 1) := ⟨by omega⟩
  unfold posHalfPinWeight
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x 1 = 0 := ((Finset.mem_filter.mp hx).2).2
  have hsh1 : (shiftSite4D x 1) 1 ≠ 0 := by
    unfold shiftSite4D
    rw [Function.update_self, hx1, zero_add]
    exact one_ne_zero
  unfold gaugeTransform4D sliceGauge1
  simp only [hx1, ↓reduceIte, hsh1, inv_one, mul_one]
  congr 1
  group

private lemma continuous_posHalfPinWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β_pin : ℝ) (g : G) :
    Continuous (posHalfPinWeight (N := N) s β_pin g) := by
  unfold posHalfPinWeight
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun x _ ↦ hs.comp (continuous_const.mul (continuous_apply (x, 1)))

private lemma posHalfPinWeight_supp
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (s : G → ℝ) (β_pin : ℝ) (g : G) :
    ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
        posHalfPinWeight s β_pin g U = posHalfPinWeight s β_pin g V := by
  have : Fact (1 < N 0) := ⟨by omega⟩
  intro U V hUV
  unfold posHalfPinWeight
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : x 0 = 1 := ((Finset.mem_filter.mp hx).2).1
  have hnot_neg : ¬ isNegHalfLink n ((x, 1) : Link4D N) := by
    unfold isNegHalfLink
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, hx0, ZMod.val_one]
    omega
  rw [hUV (x, 1) hnot_neg]

section GeneralGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **`PBHR1a` (`twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv`).**
    Under `2 ≤ N 1`, `twoPinPartition4D G s β β_pin N g₁ g₂ = pinnedHolonomyZ4D ... (g₂⁻¹ * g₁)`,
    so in particular `twoPinPartition4D ... g g = pinnedHolonomyZ4D ... 1`. -/
theorem twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (_hs : Continuous s) (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β β_pin : ℝ) (g₁ g₂ : G) :
    twoPinPartition4D G s β β_pin N g₁ g₂ =
      pinnedHolonomyZ4D G s β β_pin N (g₂⁻¹ * g₁) := by
  unfold pinnedHolonomyZ4D twoPinPartition4D
  set me := (gaugeHomeomorph4D G (N := N) (sliceGauge1 g₂)).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) (sliceGauge1 g₂)
  conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β (gaugeTransform4D (sliceGauge1 g₂) U) *
      (posHalfPinWeight s β_pin g₁ (reflLinkConfig0 (gaugeTransform4D (sliceGauge1 g₂) U)) *
        posHalfPinWeight s β_pin g₂ (gaugeTransform4D (sliceGauge1 g₂) U)) = _
  rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β (sliceGauge1 g₂) U,
    reflLinkConfig0_gaugeTransform_sliceGauge1 g₂ U,
    posHalfPinWeight_sliceGauge1 hN1 s β_pin g₁ g₂ (reflLinkConfig0 U),
    posHalfPinWeight_sliceGauge1 hN1 s β_pin g₂ g₂ U, inv_mul_cancel]

/-- **`PBHR1b` (`pinnedHolonomyZ4D_pos`).**
    Strict positivity `0 < pinnedHolonomyZ4D G s β β_pin N g` for all `g ∈ G`. -/
theorem pinnedHolonomyZ4D_pos
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β β_pin : ℝ) (g : G) :
    0 < pinnedHolonomyZ4D G s β β_pin N g := by
  unfold pinnedHolonomyZ4D twoPinPartition4D
  have hrefl_cont : Continuous (reflLinkConfig0 (N := N) (G := G)) := by
    refine continuous_pi fun e ↦ ?_
    unfold reflLinkConfig0
    split_ifs
    · exact (continuous_apply (reflLinkPerm0 e)).inv
    · exact continuous_apply (reflLinkPerm0 e)
  let f : (Link4D N → G) → ℝ := fun U ↦
    wilsonBoltzmann4D s β U *
      (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin 1 U)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).mul
      (((continuous_posHalfPinWeight hs β_pin g).comp hrefl_cont).mul
        (continuous_posHalfPinWeight hs β_pin 1))
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hf_pos : 0 < f U₀ :=
    mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  have hm := integral_mono (integrable_continuous_linkHaar4D G (continuous_const (y := f U₀)))
    (integrable_continuous_linkHaar4D G hf_cont)
    (fun U ↦ hU₀ (Set.mem_univ U))
  rw [integral_const, probReal_univ, one_smul] at hm
  exact lt_of_lt_of_le hf_pos hm

omit [T2Space G] in
/-- **`PBHR1c` (`pinnedHolonomyZ4D_conj` — Reading Log `50.3(a)` Class Function).**
    Global constant gauge transformation `U_e ↦ k⁻¹ * U_e * k` proves exact conjugation invariance
    `pinnedHolonomyZ4D G s β β_pin N (k * g * k⁻¹) = pinnedHolonomyZ4D G s β β_pin N g`. -/
theorem pinnedHolonomyZ4D_conj
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (_hs : Continuous s) (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u)
    (β β_pin : ℝ) (k g : G) :
    pinnedHolonomyZ4D G s β β_pin N (k * g * k⁻¹) =
      pinnedHolonomyZ4D G s β β_pin N g := by
  unfold pinnedHolonomyZ4D twoPinPartition4D
  let γ_k : Site4D N → G := fun _ ↦ k⁻¹
  set me := (gaugeHomeomorph4D G (N := N) γ_k).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) γ_k
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change _ = wilsonBoltzmann4D s β (gaugeTransform4D γ_k U) *
      (posHalfPinWeight s β_pin g (reflLinkConfig0 (gaugeTransform4D γ_k U)) *
        posHalfPinWeight s β_pin 1 (gaugeTransform4D γ_k U))
  have hrefl_k : reflLinkConfig0 (gaugeTransform4D γ_k U) =
      gaugeTransform4D γ_k (reflLinkConfig0 U) := by
    funext ⟨x, μ⟩
    by_cases hμ : μ = 0
    · subst hμ
      unfold reflLinkConfig0 gaugeTransform4D
      simp only [γ_k, ↓reduceIte, reflLinkPerm0_apply]
      group
    · unfold reflLinkConfig0 gaugeTransform4D
      simp [γ_k, hμ, reflLinkPerm0_apply]
  have hpin_k : ∀ (w : G) (V : Link4D N → G),
      posHalfPinWeight s β_pin w (gaugeTransform4D γ_k V) =
        posHalfPinWeight s β_pin (k * w * k⁻¹) V := fun w V ↦ by
    unfold posHalfPinWeight gaugeTransform4D
    congr 1; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [γ_k]
    have hgrp : w⁻¹ * (k⁻¹ * V (x, 1) * (k⁻¹)⁻¹) =
        k⁻¹ * ((k * w * k⁻¹)⁻¹ * V (x, 1)) * (k⁻¹)⁻¹ := by group
    rw [hgrp, hs_conj]
  rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β γ_k U, hrefl_k,
    hpin_k g (reflLinkConfig0 U), hpin_k 1 U, mul_one, mul_inv_cancel]

/-! ## Section 2 (`PBHR2`): Full-Group Positive-Definiteness `50.3(b)` & `|Z_pin(g)| ≤ Z_pin(1)` -/

/-- **`PBHR2a` (`pinnedHolonomyZ4D_posDef_50_3_b` — Reading Log `50.3(b)`).**
    On any 4D torus with `N 0 = 2 * n` (`2 ≤ n`) and `2 ≤ N 1`, `pinnedHolonomyZ4D` is a
    positive-definite function on the **entire** group `G`: for any finite family `g : ι → G` and
    real weights `c : ι → ℝ`,
    `0 ≤ ∑ i, ∑ j, c i * c j * pinnedHolonomyZ4D G s β β_pin N ((g j)⁻¹ * g i)`. -/
theorem pinnedHolonomyZ4D_posDef_50_3_b
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β β_pin : ℝ) {ι : Type*} [Fintype ι] (g : ι → G) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j *
      pinnedHolonomyZ4D G s β β_pin N ((g j)⁻¹ * g i) := by
  have hn : 0 < n := by omega
  let F : (Link4D N → G) → ℝ := fun U ↦ ∑ i : ι, c i * posHalfPinWeight s β_pin (g i) U
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_posHalfPinWeight hs β_pin _)
  have hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U = F V := fun U V hUV ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [posHalfPinWeight_supp hN0 h2n s β_pin (g i) U V hUV]
  have hRP := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hF_cont hF_supp
  have hZ := wilsonPartition4D_pos G hs β N
  have hint_nn : 0 ≤ ∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (F (reflLinkConfig0 U) * F U) ∂(linkHaar4D G N) := by
    have h := mul_nonneg hRP hZ.le
    unfold ymExpect4D at h
    rwa [div_mul_cancel₀ _ hZ.ne'] at h
  have hrefl_cont : Continuous (reflLinkConfig0 (N := N) (G := G)) := by
    refine continuous_pi fun e ↦ ?_
    unfold reflLinkConfig0
    split_ifs
    · exact (continuous_apply (reflLinkPerm0 e)).inv
    · exact continuous_apply (reflLinkPerm0 e)
  have hterm_cont : ∀ i j : ι, Continuous (fun U : Link4D N → G ↦
      c i * c j * (wilsonBoltzmann4D s β U *
        (posHalfPinWeight s β_pin (g i) (reflLinkConfig0 U) *
          posHalfPinWeight s β_pin (g j) U))) := fun i j ↦
    continuous_const.mul ((continuous_wilsonBoltzmann4D G hs β).mul
      (((continuous_posHalfPinWeight hs β_pin (g i)).comp hrefl_cont).mul
        (continuous_posHalfPinWeight hs β_pin (g j))))
  have hexpand : (∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (F (reflLinkConfig0 U) * F U) ∂(linkHaar4D G N)) =
      ∑ i : ι, ∑ j : ι, c i * c j *
        pinnedHolonomyZ4D G s β β_pin N ((g j)⁻¹ * g i) := by
    have hpt : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U * (F (reflLinkConfig0 U) * F U)) =
        fun U ↦ ∑ i : ι, ∑ j : ι, c i * c j * (wilsonBoltzmann4D s β U *
          (posHalfPinWeight s β_pin (g i) (reflLinkConfig0 U) *
            posHalfPinWeight s β_pin (g j) U)) := by
      funext U
      dsimp only [F]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_continuous_linkHaar4D G (hterm_cont i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun j _ ↦
      integrable_continuous_linkHaar4D G (hterm_cont i j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    change c i * c j * twoPinPartition4D G s β β_pin N (g i) (g j) = _
    rw [twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv G hN1 hs hs_conj β β_pin (g i) (g j)]
  rwa [hexpand] at hint_nn

omit [T2Space G] in
/-- **`PBHR2b` (`pinnedHolonomyZ4D_inv`).**
    Inversion symmetry `pinnedHolonomyZ4D G s β β_pin N g⁻¹ = pinnedHolonomyZ4D G s β β_pin N g`. -/
theorem pinnedHolonomyZ4D_inv
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β β_pin : ℝ) (g : G) :
    pinnedHolonomyZ4D G s β β_pin N g⁻¹ = pinnedHolonomyZ4D G s β β_pin N g := by
  have hsym : twoPinPartition4D G s β β_pin N 1 g = twoPinPartition4D G s β β_pin N g 1 := by
    unfold twoPinPartition4D
    have hmp := measurePreserving_reflLinkConfig0 G N
    rw [← hmp.integral_comp' (fun V ↦ wilsonBoltzmann4D s β V *
      (posHalfPinWeight s β_pin 1 (reflLinkConfig0 V) * posHalfPinWeight s β_pin g V))]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change wilsonBoltzmann4D s β (reflLinkConfig0 U) *
        (posHalfPinWeight s β_pin 1 (reflLinkConfig0 (reflLinkConfig0 U)) *
          posHalfPinWeight s β_pin g (reflLinkConfig0 U)) = _
    unfold wilsonBoltzmann4D
    rw [wilsonAction4D_reflLinkConfig0 s hs_conj hs_inv, reflLinkConfig0_involutive]
    ring
  rw [← mul_one g⁻¹,
    ← twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv G hN1 hs hs_conj β β_pin 1 g, hsym]
  rfl

/-- **`PBHR2c` (`abs_pinnedHolonomyZ4D_le_one_50_3_c` — Reading Log `50.3(c)`).**
    **Unconditional `|Z_pin(g)| ≤ Z_pin(1)` Bound:** at **every** coupling `β, β_pin : ℝ` and
    **every** `x ∈ G`, `|pinnedHolonomyZ4D G s β β_pin N x| ≤ pinnedHolonomyZ4D G s β β_pin N 1`. -/
theorem abs_pinnedHolonomyZ4D_le_one_50_3_c
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β β_pin : ℝ) (x : G) :
    |pinnedHolonomyZ4D G s β β_pin N x| ≤ pinnedHolonomyZ4D G s β β_pin N 1 := by
  have hinv := pinnedHolonomyZ4D_inv G hN1 hs hs_conj hs_inv β β_pin x
  have hminus := pinnedHolonomyZ4D_posDef_50_3_b G hN0 h2n hN1 hs hs_conj hs_inv β β_pin
    ![x, 1] ![1, -1]
  have hplus := pinnedHolonomyZ4D_posDef_50_3_b G hN0 h2n hN1 hs hs_conj hs_inv β β_pin
    ![x, 1] ![1, 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_mul_cancel, inv_one, one_mul, mul_one, hinv] at hminus hplus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 4 (`PBHR4` First, General Foils): `β_pin = 0` & Center-Blind `SO(3)` Foil -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **`PBHR4a` (`pinnedHolonomyZ4D_beta_pin_zero`).**
    At `β_pin = 0`, `pinnedHolonomyZ4D G s β 0 N g = wilsonPartition4D G s β N`. -/
theorem pinnedHolonomyZ4D_beta_pin_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (g : G) :
    pinnedHolonomyZ4D G s β 0 N g = wilsonPartition4D G s β N := by
  unfold pinnedHolonomyZ4D twoPinPartition4D posHalfPinWeight wilsonPartition4D
  simp only [zero_mul, Real.exp_zero, mul_one]

omit [T2Space G] [SecondCountableTopology G] in
/-- **`PBHR4b` (`pinnedHolonomyZ4D_eq_of_blind` — `SO(3)` / Adjoint Foil).**
    For any `z`-blind action (`∀ u, s (z⁻¹ * u) = s u`), `pinnedHolonomyZ4D ... z =
    pinnedHolonomyZ4D ... 1` identically (`1 - Z_pin(z) / Z_pin(1) = 0`). -/
theorem pinnedHolonomyZ4D_eq_of_blind
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β β_pin : ℝ) {z : G}
    (hblind : ∀ u : G, s (z⁻¹ * u) = s u) :
    pinnedHolonomyZ4D G s β β_pin N z = pinnedHolonomyZ4D G s β β_pin N 1 := by
  unfold pinnedHolonomyZ4D twoPinPartition4D posHalfPinWeight
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have hs_eq : (∑ x ∈ pinSliceSites N, s (z⁻¹ * (reflLinkConfig0 U) (x, 1))) =
      ∑ x ∈ pinSliceSites N, s (1⁻¹ * (reflLinkConfig0 U) (x, 1)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [inv_one, one_mul, hblind]
  rw [hs_eq]

end GeneralGroup

/-! ## Section 3 (`PBHR3`): Concrete 4D `SU(2)` Axis Lift & Unconditional `54.3` Bound -/

/-- Lifts `su2AxisExp n₁ n₂ n₃ t` (`n₁^2 + n₂^2 + n₃^2 = 1`) into `SU2Group`. -/
def su2AxisGroup {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) : SU2Group :=
  let h := (su2AxisTwist_at_pi_eq_neg_one_and_periodic hunit).2.2.2.2.1 t
  ⟨⟨su2AxisExp n₁ n₂ n₃ t,
    Matrix.mem_unitaryGroup_iff'.mpr h.1⟩, h.2⟩

/-- **`PBHR3a` (`su2AxisGroup_endpoints_and_inv`).**
    `su2AxisGroup hunit 0 = 1`, `su2AxisGroup hunit Real.pi = su2NegOne`, and
    `(su2AxisGroup hunit t)⁻¹ = su2AxisGroup hunit (-t)`. -/
theorem su2AxisGroup_endpoints_and_inv {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) :
    su2AxisGroup hunit 0 = 1 ∧
    su2AxisGroup hunit Real.pi = su2NegOne ∧
    (su2AxisGroup hunit t)⁻¹ = su2AxisGroup hunit (-t) := by
  have htw := su2AxisTwist_at_pi_eq_neg_one_and_periodic hunit
  refine ⟨?_, ?_, ?_⟩
  · rw [su2_ext_iff, su2_coe_one]
    exact htw.2.1
  · rw [su2_ext_iff, su2NegOne_val]
    change su2AxisExp n₁ n₂ n₃ Real.pi = -1
    exact htw.2.2.1
  · apply mul_left_cancel (a := su2AxisGroup hunit t)
    rw [mul_inv_cancel]
    rw [su2_ext_iff, su2_coe_mul, su2_coe_one]
    refine Eq.symm ?_
    change su2AxisExp n₁ n₂ n₃ t * su2AxisExp n₁ n₂ n₃ (-t) = 1
    have hconj_eq : su2AxisExp n₁ n₂ n₃ (-t) = (su2AxisExp n₁ n₂ n₃ t)ᴴ := by
      have hP_herm : (su2PauliDot n₁ n₂ n₃)ᴴ = su2PauliDot n₁ n₂ n₃ := by
        ext ⟨_ | _ | m, hm⟩ ⟨_ | _ | k, hk⟩ <;> try omega
        · rw [Matrix.conjTranspose_apply]; unfold su2PauliDot
          simp [Complex.conj_ofReal]
        · rw [Matrix.conjTranspose_apply]; unfold su2PauliDot
          simp [Complex.conj_ofReal]; ring
        · rw [Matrix.conjTranspose_apply]; unfold su2PauliDot
          simp [sub_eq_add_neg, Complex.conj_ofReal]
        · rw [Matrix.conjTranspose_apply]; unfold su2PauliDot
          simp [Complex.conj_ofReal]
      unfold su2AxisExp
      rw [Real.cos_neg, Real.sin_neg]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hP_herm]
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, neg_mul, mul_neg, neg_smul]
    rw [hconj_eq]
    exact ((Matrix.mem_unitaryGroup_iff).mp (su2AxisGroup hunit t).1.2)

/-- Tangent boundary current `-∂_t S_pin(t, U)` along `(n₁, n₂, n₃)` on `reflLinkConfig0 U`. -/
def su2PinCurrentObs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β_pin n₁ n₂ n₃ t : ℝ) (U : Link4D N → SU2Group) : ℝ :=
  β_pin * ∑ x ∈ pinSliceSites N,
    (Real.sin t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) +
      Real.cos t * (Matrix.trace
        ((Complex.I • su2PauliDot n₁ n₂ n₃) * ((reflLinkConfig0 U) (x, 1)).1.1)).re)

/-- Normalized 4D `SU(2)` pinned mean boundary current `E_{pin, t}[-∂_t S_pin]` (`54.3`). -/
def su2PinnedMeanCurrent4D (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) : ℝ :=
  (∫ U : Link4D N → SU2Group,
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
            (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
        su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)) /
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit t)

private lemma charPlaq_su2AxisGroup_inv_mul {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (t : ℝ) (u : SU2Group) :
    charPlaq SU2Group su2FundRep ((su2AxisGroup hunit t)⁻¹ * u) =
      Real.cos t * charPlaq SU2Group su2FundRep u -
        Real.sin t * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re := by
  rw [(su2AxisGroup_endpoints_and_inv hunit t).2.2]
  unfold charPlaq ContUnitaryRep.char
  change (Matrix.trace (su2AxisExp n₁ n₂ n₃ (-t) * u.1.1)).re =
    Real.cos t * (Matrix.trace u.1.1).re -
      Real.sin t * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re
  have hlin : su2AxisExp n₁ n₂ n₃ (-t) * u.1.1 =
      (Real.cos t : ℂ) • u.1.1 -
        (Real.sin t : ℂ) • ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1) := by
    unfold su2AxisExp
    rw [Real.cos_neg, Real.sin_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_neg] <;> ring
  have hsmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
    fun r z ↦ by simp [smul_eq_mul]
  rw [hlin, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Complex.sub_re, hsmul, hsmul]

private lemma pbhr_cont_slice {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) (x : X) :
    Continuous (F x) :=
  hF.comp (continuous_const.prodMk continuous_id)

private lemma pbhr_cont_slice_right {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) (y : Y) :
    Continuous (fun x ↦ F x y) :=
  hF.comp (continuous_id.prodMk continuous_const)

private lemma hasDerivAt_su2PinnedZ
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    (∀ t₀ : ℝ, HasDerivAt
      (fun t ↦ pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
        (su2AxisGroup hunit t))
      (-(∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t₀)
                (reflLinkConfig0 U) *
              posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
            su2PinCurrentObs β_pin n₁ n₂ n₃ t₀ U ∂(linkHaar4D SU2Group N))) t₀) ∧
    ContinuousOn
      (fun t ↦ ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
              (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
          su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N))
      (Set.Icc 0 Real.pi) := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group N) := linkHaar4D_isProbabilityMeasure SU2Group N
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  let W_int : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)
  let J_int : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    W_int t U * su2PinCurrentObs β_pin n₁ n₂ n₃ t U
  have hrefl_cont : Continuous (reflLinkConfig0 (N := N) (G := SU2Group)) := by
    refine continuous_pi fun e ↦ ?_
    unfold reflLinkConfig0
    split_ifs
    · exact (continuous_apply (reflLinkPerm0 e)).inv
    · exact continuous_apply (reflLinkPerm0 e)
  have haxis_cont : Continuous (su2AxisGroup hunit) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold su2AxisExp
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const |>.add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  have hW_uncurry : Continuous (Function.uncurry W_int) := by
    refine ((continuous_wilsonBoltzmann4D SU2Group hs β).comp continuous_snd).mul ?_
    refine (Real.continuous_exp.comp (continuous_const.mul ?_)).mul
      ((continuous_posHalfPinWeight hs β_pin 1).comp continuous_snd)
    refine continuous_finsetSum _ fun x _ ↦ hs.comp ?_
    exact (haxis_cont.comp continuous_fst).inv.mul
      ((continuous_apply (x, 1)).comp (hrefl_cont.comp continuous_snd))
  have hcur_uncurry : Continuous (Function.uncurry (su2PinCurrentObs (N := N) β_pin n₁ n₂ n₃)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ ?_)
    have hu_cont : Continuous (fun p : ℝ × (Link4D N → SU2Group) ↦
        (reflLinkConfig0 p.2) (x, 1)) :=
      (continuous_apply (x, 1)).comp (hrefl_cont.comp continuous_snd)
    have htr_cont : Continuous (fun u : SU2Group ↦
        (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))
    exact ((Real.continuous_sin.comp continuous_fst).mul (hs.comp hu_cont)).add
      ((Real.continuous_cos.comp continuous_fst).mul (htr_cont.comp hu_cont))
  have hJ_uncurry : Continuous (Function.uncurry J_int) := hW_uncurry.mul hcur_uncurry
  refine ⟨fun t₀ ↦ ?_, ?_⟩
  · let K_compact : Set (ℝ × (Link4D N → SU2Group)) := Metric.closedBall t₀ 1 ×ˢ Set.univ
    have hK_comp : IsCompact K_compact := (isCompact_closedBall t₀ 1).prod isCompact_univ
    obtain ⟨B_der, hB_der⟩ := hK_comp.exists_bound_of_continuousOn hJ_uncurry.neg.continuousOn
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := W_int) (F' := fun τ U ↦ -J_int τ U)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun t ↦ (pbhr_cont_slice hW_uncurry t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D SU2Group (pbhr_cont_slice hW_uncurry t₀))
      (pbhr_cont_slice (F := fun τ U ↦ -J_int τ U) hJ_uncurry.neg t₀).aestronglyMeasurable
      (Eventually.of_forall fun U t ht ↦
        hB_der (t, U) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D SU2Group (continuous_const (y := B_der)))
      (Eventually.of_forall fun U t _ht ↦ ?_)).2
    · rw [← integral_neg]; exact hd
    · dsimp only [W_int, J_int]
      have hexp_eq : ∀ τ : ℝ,
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit τ)
              (reflLinkConfig0 U) =
            Real.exp (β_pin * ∑ x ∈ pinSliceSites N,
              (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
                Real.sin τ * (Matrix.trace
                  ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                    ((reflLinkConfig0 U) (x, 1)).1.1)).re)) := fun τ ↦ by
        unfold posHalfPinWeight
        congr 2
        exact Finset.sum_congr rfl fun x _ ↦
          charPlaq_su2AxisGroup_inv_mul hunit τ ((reflLinkConfig0 U) (x, 1))
      have hsum_d : HasDerivAt
          (fun τ : ℝ ↦ ∑ x ∈ pinSliceSites N,
            (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.sin τ * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re))
          (∑ x ∈ pinSliceSites N,
            (-Real.sin t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.cos t * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re)) t :=
        HasDerivAt.fun_sum fun x (_ : x ∈ pinSliceSites N) ↦
          ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
      have hinner : HasDerivAt
          (fun τ : ℝ ↦ β_pin * ∑ x ∈ pinSliceSites N,
            (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.sin τ * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re))
          (-su2PinCurrentObs β_pin n₁ n₂ n₃ t U) t := by
        refine (hsum_d.const_mul β_pin).congr_deriv ?_
        unfold su2PinCurrentObs
        rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hexp_d := hinner.exp
      rw [← hexp_eq t] at hexp_d
      have hexp_der := hexp_d.congr_of_eventuallyEq (Eventually.of_forall hexp_eq)
      exact ((hexp_der.mul_const _).const_mul _).congr_deriv (by ring)
  · refine (continuous_iff_continuousAt.mpr fun t₀ ↦ ?_).continuousOn
    obtain ⟨M_der, hM_der⟩ :=
      ((isCompact_closedBall t₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
        hJ_uncurry.continuousOn
    exact continuousAt_of_dominated (bound := fun _ ↦ M_der)
      (Eventually.of_forall fun τ ↦ (pbhr_cont_slice hJ_uncurry τ).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ one_pos) fun τ hτ ↦
        Eventually.of_forall fun U ↦
          hM_der (τ, U) ⟨Metric.ball_subset_closedBall hτ, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D SU2Group (continuous_const (y := M_der)))
      (Eventually.of_forall fun U ↦ (pbhr_cont_slice_right hJ_uncurry U).continuousAt)

/-- **`PBHR3b` (`su2_pinned_mean_current_integral_bound_54_3` — `54.3`, Unconditional).**
    On any 4D torus `N` with `N 0 = 2 * n` (`2 ≤ n`), `2 ≤ N 1`, and any unit axis
    `(n₁, n₂, n₃) ∈ S²` (`n₁^2 + n₂^2 + n₃^2 = 1`), **with zero unproved hypotheses on the
    measure**:
    `1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D β β_pin N hunit t|`. -/
theorem su2_pinned_mean_current_integral_bound_54_3
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      ∫ t in (0 : ℝ)..Real.pi, |su2PinnedMeanCurrent4D β β_pin N hunit t| := by
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨hZ_deriv, hJ_contOn⟩ := hasDerivAt_su2PinnedZ (N := N) β β_pin hunit
  let Z : ℝ → ℝ := fun t ↦
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit t)
  have hZ0_pos : 0 < Z 0 := pinnedHolonomyZ4D_pos SU2Group hs β β_pin _
  have hZt_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ pinnedHolonomyZ4D_pos SU2Group hs β β_pin _
  have hZt_le_Z0 : ∀ t : ℝ, Z t ≤ Z 0 := fun t ↦ by
    have h0_eq : Z 0 = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 := by
      dsimp only [Z]; rw [(su2AxisGroup_endpoints_and_inv hunit 0).1]
    rw [h0_eq]
    exact (abs_le.mp (abs_pinnedHolonomyZ4D_le_one_50_3_c SU2Group hN0 h2n hN1 hs
      (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
      β β_pin (su2AxisGroup hunit t))).2
  have hZ_cont : Continuous Z :=
    continuous_iff_continuousAt.mpr fun t ↦ (hZ_deriv t).continuousAt
  let J : ℝ → ℝ := fun t ↦ ∫ U : Link4D N → SU2Group,
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
      su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)
  have hcur_contOn : ContinuousOn (su2PinnedMeanCurrent4D β β_pin N hunit) (Set.Icc 0 Real.pi) :=
    hJ_contOn.div hZ_cont.continuousOn (fun t _ ↦ (hZt_pos t).ne')
  let g_norm : ℝ → ℝ := fun t ↦ 1 - Z t / Z 0
  have hg_deriv : ∀ t : ℝ, HasDerivAt g_norm (J t / Z 0) t := fun t ↦ by
    have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hZ_deriv t).div_const (Z 0))
    exact hd.congr_deriv (by dsimp only [J]; ring)
  have hint_lhs : IntervalIntegrable (fun t ↦ J t / Z 0) volume 0 Real.pi :=
    (hJ_contOn.div_const (Z 0)).intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_rhs : IntervalIntegrable
      (fun t ↦ |su2PinnedMeanCurrent4D β β_pin N hunit t|) volume 0 Real.pi :=
    (hcur_contOn.abs).intervalIntegrable_of_Icc Real.pi_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g_norm) (f' := fun t ↦ J t / Z 0) (a := 0) (b := Real.pi)
    (fun t _ ↦ hg_deriv t) hint_lhs
  have hg0 : g_norm 0 = 0 := by dsimp only [g_norm]; rw [div_self hZ0_pos.ne', sub_self]
  have hgpi : g_norm Real.pi =
      1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 := by
    dsimp only [g_norm, Z]
    rw [(su2AxisGroup_endpoints_and_inv hunit Real.pi).2.1,
      (su2AxisGroup_endpoints_and_inv hunit 0).1]
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs hint_rhs fun t _ ↦ by
    have hrel : J t / Z 0 = (Z t / Z 0) * su2PinnedMeanCurrent4D β β_pin N hunit t := by
      unfold su2PinnedMeanCurrent4D
      change J t / Z 0 = (Z t / Z 0) * (J t / Z t)
      have hZt_ne : Z t ≠ 0 := (hZt_pos t).ne'
      have hZ0_ne : Z 0 ≠ 0 := hZ0_pos.ne'
      field_simp [hZt_ne, hZ0_ne]
    rw [hrel]
    have h1 : (Z t / Z 0) * su2PinnedMeanCurrent4D β β_pin N hunit t ≤
        (Z t / Z 0) * |su2PinnedMeanCurrent4D β β_pin N hunit t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (hZt_pos t).le hZ0_pos.le)
    have h2 : (Z t / Z 0) * |su2PinnedMeanCurrent4D β β_pin N hunit t| ≤
        1 * |su2PinnedMeanCurrent4D β β_pin N hunit t| :=
      mul_le_mul_of_nonneg_right ((div_le_one hZ0_pos).mpr (hZt_le_Z0 t)) (abs_nonneg _)
    linarith
  rw [hftc, hg0, sub_zero, hgpi] at hmono
  exact hmono

end

end Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
