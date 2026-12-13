/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-!
# Kovács–Tomboulis Finite-Subgroup Coset Twist Identity, Strict Positivity, and Markov Lower Bounds
# Toward `(UNB)` (`Aperanton.KovacsTomboulisCosetTwistIdentity4D`)

Manual attack on `(UNB)` (`UnboundedCold` / `NeutralColdFluxSeqHyp` via `Zt / wilsonPartition4D`).

`W = 0`: Mack–Petkova (1979) and Kovács–Tomboulis (1998, `hep-lat/9711009`) finite-subgroup /
center-coset decomposition of lattice gauge partition functions.

## What this file proves

For every compact topological group `G`, continuous plaquette function `s : G → ℝ`, coupling `β`,
lattice `N : Fin 4 → ℕ`, twist field `ζ : Plaquette4D N → G`, and finite subgroup `C : Subgroup G`
(`[Fintype C]`):

- `KT1` (`cosetWilsonBoltzmannAvg_pos`, `cosetTwBoltzmannAvg_pos`, `cosetTwistRatio_pos`,
  `continuous_cosetTwistRatio`): the `C`-link-averaged untwisted weight, twisted weight, and their
  Kovács–Tomboulis coset ratio `cosetTwistRatio G C s β ζ U` are continuous and **strictly
  positive at every link configuration `U`** (eliminating the negative `[-1, 0)` tail of one-wall
  transfer ratios).
- `KT2` (`cosetWilsonBoltzmannAvg_mul_left`, `cosetTwBoltzmannAvg_mul_left`,
  `cosetTwistRatio_mul_left`): all three observables are strictly invariant under left
  multiplication by every `C`-valued link configuration `m : Link4D N → C` (descending to the
  quotient coset space `(G / C)^{|E|}`, e.g. `SO(3)^{|E|}` for `C = {±1} ≤ SU(2)`).
- `KT3` (`twPartition_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio`,
  `Zt_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio`): **Exact Kovács–Tomboulis Identity** —
  `twPartition G s β N ζ / wilsonPartition4D G s β N = ymExpect4D G s β N (cosetTwistRatio ...)`,
  and in particular for every temporal twist `z : Fin 4 → G`,
  `Zt G s β N z / wilsonPartition4D G s β N =
    ymExpect4D G s β N (cosetTwistRatio G C s β (timeTwist 0 z))`.
- `KT4` (`Zt_ge_of_cutoff_cosetTwistRatio_ge`, `fluxSum_le_of_cutoff_cosetTwistRatio_ge`,
  `su2_unboundedCold_of_neutralCold_and_cosetTwistRatio`): because `0 < cosetTwistRatio` everywhere,
  a continuous `[0, 1]`-valued cutoff `χ` on which `χ U * c ≤ χ U * cosetTwistRatio U` (`0 ≤ c`)
  yields `Zt / wilsonPartition4D ≥ c * ymExpect4D χ` with **zero negative complement penalty**,
  bounding `fluxSum` and feeding `PeriodicTwistWalshAndThickVortexStiffness4D` (`PTWV5`) into
  `UnboundedCold (swapDefect4D SU2Group ...)`.
- `KT5` (`cosetTwistRatio_eq_one_of_blind`): exact center-blind / equator control where
  `s (ζ p * u) = s u` forces `cosetTwistRatio = 1` identically (`SO(3)` / `β = 0` separation).

## What this file does not prove

It does not prove unconditionally that `ymExpect4D SU2Group ... (cosetTwistRatio ...)` tends to `1`
as `L → ∞` at fixed large `β > 0` (`50.10(1)` / thick-vortex spreading across `H²(T⁴; ℤ₂)` sectors),
nor does it prove `SectorCold` for the neutral sector at arbitrary coupling. `KT4`'s `(UNB)` bridge
takes those two inputs (`hcold`, `hcoset`) as explicit hypotheses by name.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.KovacsTomboulisCosetTwistIdentity4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

section GeneralCompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Action of a `C`-valued link field `m : Link4D N → C` on `U : Link4D N → G` by linkwise left
    multiplication. -/
def subLinkAct {C : Subgroup G} {N : Fin 4 → ℕ} (m : Link4D N → C) (U : Link4D N → G) :
    Link4D N → G :=
  fun e ↦ (m e : G) * U e

/-- Finite-subgroup coset average of the untwisted Wilson Boltzmann weight over `Link4D N → C`. -/
def cosetWilsonBoltzmannAvg (C : Subgroup G) [Fintype C] (s : G → ℝ) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) : ℝ :=
  (Fintype.card (Link4D N → C) : ℝ)⁻¹ *
    ∑ m : Link4D N → C, wilsonBoltzmann4D s β (subLinkAct G m U)

/-- Finite-subgroup coset average of the `ζ`-twisted Wilson Boltzmann weight over `Link4D N → C`. -/
def cosetTwBoltzmannAvg (C : Subgroup G) [Fintype C] (s : G → ℝ) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  (Fintype.card (Link4D N → C) : ℝ)⁻¹ *
    ∑ m : Link4D N → C, twBoltzmann s β ζ (subLinkAct G m U)

/-- **Kovács–Tomboulis Coset Twist Ratio (`cosetTwistRatio`):** ratio of the `C`-averaged
    `ζ`-twisted Boltzmann weight to the `C`-averaged untwisted Boltzmann weight. -/
def cosetTwistRatio (C : Subgroup G) [Fintype C] (s : G → ℝ) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  cosetTwBoltzmannAvg G C s β ζ U / cosetWilsonBoltzmannAvg G C s β U

/-! ## Section 1 (`KT1`). Strict positivity and continuity at every configuration -/

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_subLinkAct {C : Subgroup G} {N : Fin 4 → ℕ} (m : Link4D N → C) :
    Continuous (subLinkAct G m) :=
  continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_cosetWilsonBoltzmannAvg (C : Subgroup G) [Fintype C]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Continuous (cosetWilsonBoltzmannAvg G C s β : (Link4D N → G) → ℝ) :=
  continuous_const.mul <| continuous_finsetSum _ fun m _ ↦
    (continuous_wilsonBoltzmann4D G (N := N) hs β).comp (continuous_subLinkAct G m)

theorem continuous_cosetTwBoltzmannAvg (C : Subgroup G) [Fintype C]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) :
    Continuous (cosetTwBoltzmannAvg G C s β ζ) :=
  continuous_const.mul <| continuous_finsetSum _ fun m _ ↦
    (continuous_twBoltzmann G (N := N) hs β ζ).comp (continuous_subLinkAct G m)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT1`, untwisted positivity (`cosetWilsonBoltzmannAvg_pos`).** -/
theorem cosetWilsonBoltzmannAvg_pos (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    0 < cosetWilsonBoltzmannAvg G C s β U := by
  unfold cosetWilsonBoltzmannAvg
  have hcard : (0 : ℝ) < (Fintype.card (Link4D N → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ m : Link4D N → C, wilsonBoltzmann4D s β (subLinkAct G m U) :=
    Finset.sum_pos (fun m _ ↦ wilsonBoltzmann4D_pos s β (subLinkAct G m U))
      Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT1`, twisted positivity (`cosetTwBoltzmannAvg_pos`).** -/
theorem cosetTwBoltzmannAvg_pos (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    0 < cosetTwBoltzmannAvg G C s β ζ U := by
  unfold cosetTwBoltzmannAvg
  have hcard : (0 : ℝ) < (Fintype.card (Link4D N → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ m : Link4D N → C, twBoltzmann s β ζ (subLinkAct G m U) :=
    Finset.sum_pos (fun m _ ↦ twBoltzmann_pos s β ζ (subLinkAct G m U))
      Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT1`, ratio positivity (`cosetTwistRatio_pos`).** At every link configuration `U`,
    `0 < cosetTwistRatio G C s β ζ U`. -/
theorem cosetTwistRatio_pos (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    0 < cosetTwistRatio G C s β ζ U :=
  div_pos (cosetTwBoltzmannAvg_pos G C s β ζ U) (cosetWilsonBoltzmannAvg_pos G C s β U)

theorem continuous_cosetTwistRatio (C : Subgroup G) [Fintype C]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) :
    Continuous (cosetTwistRatio G C s β ζ) :=
  (continuous_cosetTwBoltzmannAvg G C hs β ζ).div
    (continuous_cosetWilsonBoltzmannAvg G C hs β)
    (fun U ↦ (cosetWilsonBoltzmannAvg_pos G C s β U).ne')

/-! ## Section 2 (`KT2`). Exact `C`-coset invariance -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma subLinkAct_mul {C : Subgroup G} {N : Fin 4 → ℕ}
    (m m₀ : Link4D N → C) (U : Link4D N → G) :
    subLinkAct G (m * m₀) U = subLinkAct G m (subLinkAct G m₀ U) := by
  funext e
  unfold subLinkAct
  simp only [Pi.mul_apply, Subgroup.coe_mul, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT2`, untwisted coset invariance (`cosetWilsonBoltzmannAvg_mul_left`).** -/
theorem cosetWilsonBoltzmannAvg_mul_left (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (m₀ : Link4D N → C) (U : Link4D N → G) :
    cosetWilsonBoltzmannAvg G C s β (subLinkAct G m₀ U) =
      cosetWilsonBoltzmannAvg G C s β U := by
  unfold cosetWilsonBoltzmannAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight m₀)
    (fun m ↦ wilsonBoltzmann4D s β (subLinkAct G m (subLinkAct G m₀ U)))
    (fun m ↦ wilsonBoltzmann4D s β (subLinkAct G m U))
    (fun m ↦ by simp only [Equiv.coe_mulRight, ← subLinkAct_mul G m m₀ U])

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT2`, twisted coset invariance (`cosetTwBoltzmannAvg_mul_left`).** -/
theorem cosetTwBoltzmannAvg_mul_left (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G)
    (m₀ : Link4D N → C) (U : Link4D N → G) :
    cosetTwBoltzmannAvg G C s β ζ (subLinkAct G m₀ U) =
      cosetTwBoltzmannAvg G C s β ζ U := by
  unfold cosetTwBoltzmannAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight m₀)
    (fun m ↦ twBoltzmann s β ζ (subLinkAct G m (subLinkAct G m₀ U)))
    (fun m ↦ twBoltzmann s β ζ (subLinkAct G m U))
    (fun m ↦ by simp only [Equiv.coe_mulRight, ← subLinkAct_mul G m m₀ U])

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT2`, ratio coset invariance (`cosetTwistRatio_mul_left`).** -/
theorem cosetTwistRatio_mul_left (C : Subgroup G) [Fintype C]
    (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G)
    (m₀ : Link4D N → C) (U : Link4D N → G) :
    cosetTwistRatio G C s β ζ (subLinkAct G m₀ U) =
      cosetTwistRatio G C s β ζ U := by
  unfold cosetTwistRatio
  rw [cosetTwBoltzmannAvg_mul_left G C s β ζ m₀ U,
    cosetWilsonBoltzmannAvg_mul_left G C s β m₀ U]

/-! ## Section 3 (`KT3`). Exact Kovács–Tomboulis identity on `ymExpect4D` -/

omit [T2Space G] in
private lemma integral_subLinkAct_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C : Subgroup G} (m : Link4D N → C)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    (∫ U : Link4D N → G, F (subLinkAct G m U) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, F U ∂(linkHaar4D G N) := by
  let mG : Link4D N → G := fun e ↦ (m e : G)
  have hmp := measurePreserving_link_mul G (N := N) mG
  have hfun : (fun U : Link4D N → G ↦ F (subLinkAct G m U)) = fun U ↦ F (mG * U) := rfl
  rw [hfun]
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := F) (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **`KT3` (`twPartition_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio`).**
    For every finite subgroup `C ≤ G` and twist `ζ`, the twisted-to-untwisted partition ratio
    equals the Wilson expectation of `cosetTwistRatio G C s β ζ`. -/
theorem twPartition_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio
    (C : Subgroup G) [Fintype C] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) :
    twPartition G s β N ζ / wilsonPartition4D G s β N =
      ymExpect4D G s β N (cosetTwistRatio G C s β ζ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Link4D N → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (Link4D N → C) : ℝ) ≠ 0 := hcard_pos.ne'
  have hR_cont : Continuous (cosetTwistRatio G C s β ζ) :=
    continuous_cosetTwistRatio G C hs β ζ
  have hwB_cont : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G (N := N) hs β
  have htw_cont : Continuous (twBoltzmann s β ζ) :=
    continuous_twBoltzmann G (N := N) hs β ζ
  have hm_int : ∀ m : Link4D N → C,
      (∫ U : Link4D N → G,
          wilsonBoltzmann4D s β (subLinkAct G m U) *
            cosetTwistRatio G C s β ζ U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * cosetTwistRatio G C s β ζ U ∂(linkHaar4D G N) := by
    intro m
    have hinv : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β (subLinkAct G m U) * cosetTwistRatio G C s β ζ U) =
        fun U ↦ (fun V ↦ wilsonBoltzmann4D s β V * cosetTwistRatio G C s β ζ V)
          (subLinkAct G m U) := by
      funext U
      dsimp only
      rw [cosetTwistRatio_mul_left G C s β ζ m U]
    rw [hinv]
    exact integral_subLinkAct_eq G m (hwB_cont.mul hR_cont)
  have havg_num :
      (∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * cosetTwistRatio G C s β ζ U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, cosetTwBoltzmannAvg G C s β ζ U ∂(linkHaar4D G N) := by
    have h1 : (Fintype.card (Link4D N → C) : ℝ)⁻¹ *
        (∑ m : Link4D N → C,
          ∫ U : Link4D N → G,
            wilsonBoltzmann4D s β (subLinkAct G m U) *
              cosetTwistRatio G C s β ζ U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * cosetTwistRatio G C s β ζ U ∂(linkHaar4D G N) := by
      simp_rw [hm_int]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
    rw [← h1]
    have hint_m : ∀ m : Link4D N → C,
        Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β (subLinkAct G m U) * cosetTwistRatio G C s β ζ U)
          (linkHaar4D G N) := fun m ↦
      ((hwB_cont.comp (continuous_subLinkAct G m)).mul hR_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ (fun m _ ↦ hint_m m), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← mul_assoc]
    have hden_pos := (cosetWilsonBoltzmannAvg_pos G C s β U).ne'
    change cosetWilsonBoltzmannAvg G C s β U * cosetTwistRatio G C s β ζ U =
      cosetTwBoltzmannAvg G C s β ζ U
    unfold cosetTwistRatio
    exact mul_div_cancel₀ _ hden_pos
  have htw_avg :
      (∫ U : Link4D N → G, cosetTwBoltzmannAvg G C s β ζ U ∂(linkHaar4D G N)) =
        twPartition G s β N ζ := by
    unfold cosetTwBoltzmannAvg
    have hint_tw : ∀ m : Link4D N → C,
        Integrable (fun U : Link4D N → G ↦ twBoltzmann s β ζ (subLinkAct G m U))
          (linkHaar4D G N) := fun m ↦
      (htw_cont.comp (continuous_subLinkAct G m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ ↦ hint_tw m)]
    have hm_tw : ∀ m : Link4D N → C,
        (∫ U : Link4D N → G, twBoltzmann s β ζ (subLinkAct G m U) ∂(linkHaar4D G N)) =
          twPartition G s β N ζ := fun m ↦
      integral_subLinkAct_eq G m htw_cont
    simp_rw [hm_tw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  unfold ymExpect4D
  rw [havg_num, htw_avg]

/-- **`KT3`, temporal center twists (`Zt_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio`).** -/
theorem Zt_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio
    (C : Subgroup G) [Fintype C] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    Zt G s β N z / wilsonPartition4D G s β N =
      ymExpect4D G s β N (cosetTwistRatio G C s β (timeTwist 0 z)) :=
  twPartition_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio G C hs β N (timeTwist 0 z)

/-! ## Section 4 (`KT4`, `KT5`). Zero-penalty Markov lower bounds, `fluxSum`, `(UNB)`, and foil -/

/-- **`KT4`, Markov lower bound (`Zt_ge_of_cutoff_cosetTwistRatio_ge`).** Because
    `0 < cosetTwistRatio` everywhere, if `0 ≤ χ U` is continuous and
    `χ U * c ≤ χ U * cosetTwistRatio U` for all `U`, then
    `c * ymExpect4D χ * wilsonPartition4D ≤ Zt` with zero negative complement loss. -/
theorem Zt_ge_of_cutoff_cosetTwistRatio_ge
    (C : Subgroup G) [Fintype C] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G)
    {χ : (Link4D N → G) → ℝ} (hχ_cont : Continuous χ) (_hχ_nn : ∀ U, 0 ≤ χ U)
    (hχ_le1 : ∀ U, χ U ≤ 1) {c : ℝ}
    (hdom : ∀ U : Link4D N → G,
      χ U * c ≤ χ U * cosetTwistRatio G C s β (timeTwist 0 z) U) :
    (c * ymExpect4D G s β N χ) * wilsonPartition4D G s β N ≤ Zt G s β N z := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hR_cont := continuous_cosetTwistRatio G C hs β (N := N) (timeTwist 0 z)
  have hpt : ∀ U : Link4D N → G,
      c * χ U ≤ cosetTwistRatio G C s β (timeTwist 0 z) U := by
    intro U
    have hR_pos := (cosetTwistRatio_pos G C s β (timeTwist 0 z) U).le
    have h1_nn : 0 ≤ 1 - χ U := sub_nonneg.mpr (hχ_le1 U)
    have hextra : 0 ≤ (1 - χ U) * cosetTwistRatio G C s β (timeTwist 0 z) U :=
      mul_nonneg h1_nn hR_pos
    have hhd := hdom U
    linarith
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ c * χ U) (F' := cosetTwistRatio G C s β (timeTwist 0 z))
    (continuous_const.mul hχ_cont) hR_cont hpt
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c χ,
    ← Zt_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio G C hs β N z] at hmono
  exact (le_div_iff₀ hZ_pos).mp hmono

/-- **`KT4`, `fluxSum` bound (`fluxSum_le_of_cutoff_cosetTwistRatio_ge`).** -/
theorem fluxSum_le_of_cutoff_cosetTwistRatio_ge
    {A : Type*} [AddCommGroup A] [Fintype A]
    (C : Subgroup G) [Fintype C] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    {y : ℝ} (hy1 : y < 1)
    (hdom : ∀ a : A, ∃ (χ : (Link4D N → G) → ℝ) (c : ℝ),
      Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
      1 - y ≤ c * ymExpect4D G s β N χ ∧
      ∀ U, χ U * c ≤ χ U * cosetTwistRatio G C s β (timeTwist 0 (τ a)) U) :
    fluxSum G s β N τ ≤ y / (1 - y) := by
  refine fluxSum_le_of_twistRatio_ge G hs β N τ hτ0 hy1 fun a ↦ ?_
  obtain ⟨χ, c, hχ_cont, hχ_nn, hχ_le1, hcy, ha_dom⟩ := hdom a
  have hZ_pos := wilsonPartition4D_pos G hs β N
  calc (1 - y) * wilsonPartition4D G s β N
      ≤ (c * ymExpect4D G s β N χ) * wilsonPartition4D G s β N :=
        mul_le_mul_of_nonneg_right hcy hZ_pos.le
    _ ≤ Zt G s β N (τ a) :=
        Zt_ge_of_cutoff_cosetTwistRatio_ge G C hs β N (τ a) hχ_cont hχ_nn hχ_le1 ha_dom

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`KT5` (`cosetTwistRatio_eq_one_of_blind`).** Center-blind / zero-coupling foil control:
    whenever `s (ζ p * u) = s u` for all `p, u`, `cosetTwistRatio G C s β ζ U = 1` identically. -/
theorem cosetTwistRatio_eq_one_of_blind
    (C : Subgroup G) [Fintype C] (s : G → ℝ) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) (hblind : ∀ p u, s (ζ p * u) = s u) (U : Link4D N → G) :
    cosetTwistRatio G C s β ζ U = 1 := by
  have htw_eq : ∀ V : Link4D N → G, twBoltzmann s β ζ V = wilsonBoltzmann4D s β V := by
    intro V
    unfold twBoltzmann wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
    exact hblind p _
  have havg_eq : cosetTwBoltzmannAvg G C s β ζ U = cosetWilsonBoltzmannAvg G C s β U := by
    unfold cosetTwBoltzmannAvg cosetWilsonBoltzmannAvg
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ htw_eq _
  unfold cosetTwistRatio
  rw [havg_eq, div_self (cosetWilsonBoltzmannAvg_pos G C s β U).ne']

end GeneralCompactGroup

section SU2Bridge

/-- **`KT4`, `SU(2)` `(UNB)` bridge (`su2_unboundedCold_of_neutralCold_and_cosetTwistRatio`).**
    For any finite subgroup `C : Subgroup SU2Group` (such as `{±1}` or `Q₈`), if above every `B`
    there exist `β ≥ B` and a half-box `boxHalf4D (L + 1)` with neutral sector cold at `ε` and
    cutoff `C`-coset twist ratios bounded below by `1 - y` (`ε - 2 log (1 - y) ≤ 1/80`), then
    `UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep))` holds. -/
theorem su2_unboundedCold_of_neutralCold_and_cosetTwistRatio
    (C : Subgroup SU2Group) [Fintype C]
    (h : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 1 / 80 ∧
      SectorCold (secH SU2Group su2FundRep β (L + 1) su2Twist)
        (secF SU2Group su2FundRep β (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists, ∃ (χ : (Link4D (boxHalf4D (L + 1)) → SU2Group) → ℝ) (c : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
        1 - y ≤ c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) χ ∧
        ∀ U, χ U * c ≤ χ U *
          cosetTwistRatio SU2Group C (charPlaq SU2Group su2FundRep) β
            (timeTwist 0 (su2Twist a)) U) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  refine su2_unboundedCold_of_neutralCold_and_twistRatio fun B ↦ ?_
  obtain ⟨β, hB, hβ, L, ε, y, hy0, hy1, hbar, hcold, hcos⟩ := h B
  refine ⟨β, hB, hβ, L, ε, y, hy0, hy1, hbar, hcold, fun a ↦ ?_⟩
  obtain ⟨χ, c, hχ_cont, hχ_nn, hχ_le1, hcy, ha_dom⟩ := hcos a
  have hs : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  have hZ_pos := wilsonPartition4D_pos SU2Group hs β (boxHalf4D (L + 1))
  calc (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
          (boxHalf4D (L + 1))
      ≤ (c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) χ) *
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) :=
        mul_le_mul_of_nonneg_right hcy hZ_pos.le
    _ ≤ Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) (su2Twist a) :=
        Zt_ge_of_cutoff_cosetTwistRatio_ge SU2Group C hs β (boxHalf4D (L + 1))
          (su2Twist a) hχ_cont hχ_nn hχ_le1 ha_dom

end SU2Bridge

end

end Aperanton.KovacsTomboulisCosetTwistIdentity4D
