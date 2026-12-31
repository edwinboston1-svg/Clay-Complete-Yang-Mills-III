/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D
import Aperanton.MidpointLocalShiftUnwrapping4D
import Aperanton.ColdBoxSectorMeans4D

/-!
# Pinned Kovács–Tomboulis Coset Twist Ratios, One-Sided-to-`L¹` Covariance Bounds via `Zt_le`,
# and Neutral-Sector / Vortex-Spreading `(UNB)` Slope Reduction
# (`Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D`)

Manual Wave-4 attack on `(UNB)` (`UnboundedCold`), resolving three structural obstacles between
`KovacsTomboulisCosetTwistIdentity4D` (`KT1`–`KT5`), `ColdBoxSectorMeans4D` (`SM1`–`SM6`), and
`MidpointLocalShiftUnwrapping4D` (`MLSU1`–`MLSU6`):
1. **No small-sector-weight denominator (`p_ψ → 0` for `ψ ≠ 0`) and no `swapInner` sup-norm:**
   As `Zt(τ a) / Z → 1`, non-neutral sector weights `p_ψ` (`ψ ≠ 0`) tend to `0`, whereas the
   neutral weight `p_0 = ymExpect4D (sectorRatio ... 0)` satisfies `|A| * p_0 ≥ 1` at EVERY
   coupling `β` and EVERY torus `N` (`CB5`). Decomposing `localShift = E_half[φ] - E_full[φ]`
   relative to `sectorMean ... 0 φ` (`φ = sitePlaqSum G s 0`, `|φ| ≤ 6 * s 1`) eliminates BOTH
   `p_ψ⁻¹` (`ψ ≠ 0`) AND the `exp(O(β L³))` sup-norm of `swapInner`, with prefactor `(|A| * p_0)⁻¹
   ≤ 1` (`PCTC4a`, `PCTC4b`).
2. **Pinned Kovács–Tomboulis coset identity with an observable (`PCTC1`, `PCTC2`):**
   Averaging over `C`-valued link fields pinned to `1` on a finite link support `S` (`≤ 24` links
   for `sitePlaqLinks4D x` out of `4 |V|` torus links) yields a strictly positive ratio
   `pinnedCosetTwistRatio G C S s β ζ` whose covariance with any `S`-local observable `F` equals
   `ymCov4D (twRatio s β ζ) F` identically.
3. **One-sided lower bound `⟹` two-sided `L¹` and covariance decay (`PCTC3`):**
   Even though `pinnedCosetTwistRatio` can exceed `1`, reflection positivity `Zt_le` (`CB4`) on any
   even-time-side torus forces `ymExpect4D pinnedCosetTwistRatio ≤ 1`. Via the exact identity
   `|x - 1| = (x - 1) + 2 * max (1 - x) 0` and `0 < pinnedCosetTwistRatio`, a **purely one-sided
   lower bound** `χ * (1 - η) ≤ χ * pinnedCosetTwistRatio` (`0 ≤ χ ≤ 1`) implies the two-sided
   `L¹` bound `ymExpect4D |pinnedCosetTwistRatio - 1| ≤ 2 * η + 2 * ymExpect4D (1 - χ)` and the
   covariance bound `|ymCov4D (twRatio (timeTwist 0 z)) F| ≤ 4 * B_F * (η + ymExpect4D (1 - χ))`,
   welding into `UnboundedCold` on even dyadic boxes `2 ^ k * (2 * M₀)` (`PCTC4c`).

`W = 0`: Kovács–Tomboulis coset averaging (`hep-lat/9711009`), reflection-positive twist free
energy (`Zt_le`), and Fourier sector projection (`SM4`).

## What this file proves

- `PCTC1` (`pinnedCosetTwistRatio_pos`, `continuous_pinnedCosetTwistRatio`,
  `pinnedCosetTwistRatio_pinnedLinkAct`):
  For any finite subgroup `C ≤ G` and pinned link set `S : Finset (Link4D N)`, the `S`-pinned
  coset twist ratio is continuous, strictly positive everywhere, and invariant under `C`-link
  multiplications supported outside `S`.
- `PCTC2` (`ymExpect4D_pinnedCosetTwistRatio_mul_eq`, `ymExpect4D_pinnedCosetTwistRatio_eq`,
  `ymCov4D_twRatio_eq_pinnedCosetTwistRatio`):
  For every continuous `F` invariant under `pinnedLinkAct G S` (in particular `sitePlaqSum G s x`
  for `S = sitePlaqLinks4D x`), `ymCov4D (twRatio s β ζ) F =
  ymCov4D (pinnedCosetTwistRatio G C S s β ζ) F`.
- `PCTC3` (`abs_sub_one_eq_sub_one_add_two_max`,
  `ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le`, `abs_ymCov4D_twRatio_le_of_oneSided_pinned`):
  On any torus with even time side `N 0 = 2 * n` (`0 < n`), a one-sided cutoff lower bound
  `χ * (1 - η) ≤ χ * pinnedCosetTwistRatio` implies `ymExpect4D |r - 1| ≤ 2 * η + 2 * E[1 - χ]`
  and `|ymCov4D (twRatio (timeTwist 0 z)) F| ≤ 4 * B_F * (η + E[1 - χ])`.
- `PCTC4` (`abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov`,
  `localShift_le_neutralShift_add_twistCovs`,
  `unboundedCold_of_neutralShift_and_oneSided_pinnedCoset`):
  Bounds `|sectorMean ... 0 F - ymExpect4D F|` by `∑_a |ymCov4D (twRatio (τ a)) F|` with unit
  prefactor (`1 ≤ |A| * p_0`), splits `localShift` into neutral shift plus half/full twist
  covariances of `sitePlaqSum G s 0`, and bridges to `UnboundedCold`.

## What this file does not prove

It does not prove unconditionally the `O((k + 1) / L ^ 4)` neutral-sector shift bound or the
`O((k + 1) / L ^ 4)` one-sided vortex-spreading bound on `pinnedCosetTwistRatio`; `PCTC4c` takes
both as explicit hypotheses by name.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.ColdBoxSectorMeans4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D
open Aperanton.MidpointLocalShiftUnwrapping4D

noncomputable section

section PinnedCosetIdentity

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Extends a `C`-valued link configuration defined outside `S` by `1` on `S`. -/
def extendOutside {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m : {e : Link4D N // e ∉ S} → C) (e : Link4D N) : C :=
  if h : e ∈ S then 1 else m ⟨e, h⟩

/-- Left multiplication on `Link4D N → G` by a `C`-valued link field pinned to `1` on `S`. -/
def pinnedLinkAct {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G) : Link4D N → G :=
  subLinkAct G (extendOutside G S m) U

/-- Untwisted Wilson Boltzmann weight averaged over `C`-link fields pinned to `1` on `S`. -/
def pinnedWilsonBoltzmannAvg (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ)⁻¹ *
    ∑ m : {e : Link4D N // e ∉ S} → C, wilsonBoltzmann4D s β (pinnedLinkAct G S m U)

/-- Twisted Wilson Boltzmann weight averaged over `C`-link fields pinned to `1` on `S`. -/
def pinnedTwBoltzmannAvg (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G)
    (U : Link4D N → G) : ℝ :=
  (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ)⁻¹ *
    ∑ m : {e : Link4D N // e ∉ S} → C, twBoltzmann s β ζ (pinnedLinkAct G S m U)

/-- **`PCTC1` (`pinnedCosetTwistRatio`).** Ratio of `S`-pinned `C`-averaged twisted and untwisted
    Wilson Boltzmann weights. -/
def pinnedCosetTwistRatio (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G)
    (U : Link4D N → G) : ℝ :=
  pinnedTwBoltzmannAvg G C S s β ζ U / pinnedWilsonBoltzmannAvg G C S s β U

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma extendOutside_mul {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m₁ m₂ : {e : Link4D N // e ∉ S} → C) :
    extendOutside G S (m₁ * m₂) = extendOutside G S m₁ * extendOutside G S m₂ := by
  funext e
  unfold extendOutside
  by_cases h : e ∈ S
  · simp [h]
  · simp [h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma pinnedLinkAct_mul {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m m₀ : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G) :
    pinnedLinkAct G S (m * m₀) U = pinnedLinkAct G S m (pinnedLinkAct G S m₀ U) := by
  unfold pinnedLinkAct subLinkAct
  funext e
  have hm := congrFun (extendOutside_mul G S m m₀) e
  rw [hm]
  simp only [Pi.mul_apply, Subgroup.coe_mul, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem pinnedLinkAct_apply_of_mem {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G) {e : Link4D N} (he : e ∈ S) :
    pinnedLinkAct G S m U e = U e := by
  unfold pinnedLinkAct subLinkAct extendOutside
  simp [he]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_pinnedLinkAct {C : Subgroup G} {N : Fin 4 → ℕ} (S : Finset (Link4D N))
    (m : {e : Link4D N // e ∉ S} → C) :
    Continuous (pinnedLinkAct G S m) :=
  continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem pinnedWilsonBoltzmannAvg_pos (C : Subgroup G) [Fintype C]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Finset (Link4D N))
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    0 < pinnedWilsonBoltzmannAvg G C S s β U := by
  unfold pinnedWilsonBoltzmannAvg
  have hcard : (0 : ℝ) < (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ m : {e : Link4D N // e ∉ S} → C,
      wilsonBoltzmann4D s β (pinnedLinkAct G S m U) :=
    Finset.sum_pos (fun m _ ↦ wilsonBoltzmann4D_pos s β (pinnedLinkAct G S m U))
      Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem pinnedTwBoltzmannAvg_pos (C : Subgroup G) [Fintype C]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Finset (Link4D N))
    (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    0 < pinnedTwBoltzmannAvg G C S s β ζ U := by
  unfold pinnedTwBoltzmannAvg
  have hcard : (0 : ℝ) < (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ m : {e : Link4D N // e ∉ S} → C,
      twBoltzmann s β ζ (pinnedLinkAct G S m U) :=
    Finset.sum_pos (fun m _ ↦ twBoltzmann_pos s β ζ (pinnedLinkAct G S m U))
      Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hcard) hsum

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`PCTC1a` (`pinnedCosetTwistRatio_pos`).** Strict positivity at every configuration `U`. -/
theorem pinnedCosetTwistRatio_pos (C : Subgroup G) [Fintype C]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Finset (Link4D N))
    (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    0 < pinnedCosetTwistRatio G C S s β ζ U :=
  div_pos (pinnedTwBoltzmannAvg_pos G C S s β ζ U) (pinnedWilsonBoltzmannAvg_pos G C S s β U)

/-- **`PCTC1b` (`continuous_pinnedCosetTwistRatio`).** Continuity of `pinnedCosetTwistRatio`. -/
theorem continuous_pinnedCosetTwistRatio (C : Subgroup G) [Fintype C]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Finset (Link4D N))
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (ζ : Plaquette4D N → G) :
    Continuous (pinnedCosetTwistRatio G C S s β ζ) := by
  have hnum : Continuous (pinnedTwBoltzmannAvg G C S s β ζ) :=
    continuous_const.mul <| continuous_finsetSum _ fun m _ ↦
      (continuous_twBoltzmann G (N := N) hs β ζ).comp (continuous_pinnedLinkAct G S m)
  have hden : Continuous (pinnedWilsonBoltzmannAvg G C S s β) :=
    continuous_const.mul <| continuous_finsetSum _ fun m _ ↦
      (continuous_wilsonBoltzmann4D G (N := N) hs β).comp (continuous_pinnedLinkAct G S m)
  exact hnum.div hden fun U ↦ (pinnedWilsonBoltzmannAvg_pos G C S s β U).ne'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`PCTC1c` (`pinnedCosetTwistRatio_pinnedLinkAct`).** Invariance under `pinnedLinkAct G S`. -/
theorem pinnedCosetTwistRatio_pinnedLinkAct (C : Subgroup G) [Fintype C]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (S : Finset (Link4D N))
    (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G)
    (m₀ : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G) :
    pinnedCosetTwistRatio G C S s β ζ (pinnedLinkAct G S m₀ U) =
      pinnedCosetTwistRatio G C S s β ζ U := by
  have hnum : pinnedTwBoltzmannAvg G C S s β ζ (pinnedLinkAct G S m₀ U) =
      pinnedTwBoltzmannAvg G C S s β ζ U := by
    unfold pinnedTwBoltzmannAvg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight m₀)
      (fun m ↦ twBoltzmann s β ζ (pinnedLinkAct G S m (pinnedLinkAct G S m₀ U)))
      (fun m ↦ twBoltzmann s β ζ (pinnedLinkAct G S m U))
      (fun m ↦ by simp only [Equiv.coe_mulRight, ← pinnedLinkAct_mul G S m m₀ U])
  have hden : pinnedWilsonBoltzmannAvg G C S s β (pinnedLinkAct G S m₀ U) =
      pinnedWilsonBoltzmannAvg G C S s β U := by
    unfold pinnedWilsonBoltzmannAvg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight m₀)
      (fun m ↦ wilsonBoltzmann4D s β (pinnedLinkAct G S m (pinnedLinkAct G S m₀ U)))
      (fun m ↦ wilsonBoltzmann4D s β (pinnedLinkAct G S m U))
      (fun m ↦ by simp only [Equiv.coe_mulRight, ← pinnedLinkAct_mul G S m m₀ U])
  unfold pinnedCosetTwistRatio
  rw [hnum, hden]

omit [T2Space G] in
private lemma integral_pinnedLinkAct_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {C : Subgroup G} (S : Finset (Link4D N)) (m : {e : Link4D N // e ∉ S} → C)
    {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ) :
    (∫ U : Link4D N → G, Φ (pinnedLinkAct G S m U) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, Φ U ∂(linkHaar4D G N) := by
  let mG : Link4D N → G := fun e ↦ (extendOutside G S m e : G)
  have hmp := measurePreserving_link_mul G (N := N) mG
  have hfun : (fun U : Link4D N → G ↦ Φ (pinnedLinkAct G S m U)) = fun U ↦ Φ (mG * U) := rfl
  rw [hfun]
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := Φ) (by rw [hmp.map_eq]; exact hΦ.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **`PCTC2a` (`ymExpect4D_pinnedCosetTwistRatio_mul_eq`).**
    For any continuous `F` invariant under `pinnedLinkAct G S`, `pinnedCosetTwistRatio` and
    `twRatio` have the exact same expectation against `F`. -/
theorem ymExpect4D_pinnedCosetTwistRatio_mul_eq
    (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → G) {F : (Link4D N → G) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G),
      F (pinnedLinkAct G S m U) = F U) :
    ymExpect4D G s β N (fun U ↦ pinnedCosetTwistRatio G C S s β ζ U * F U) =
      ymExpect4D G s β N (fun U ↦ twRatio s β ζ U * F U) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ) ≠ 0 := hcard_pos.ne'
  have hR_cont : Continuous (pinnedCosetTwistRatio G C S s β ζ) :=
    continuous_pinnedCosetTwistRatio G C S hs β ζ
  have hwB_cont : Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G (N := N) hs β
  have htw_cont : Continuous (twBoltzmann s β ζ) :=
    continuous_twBoltzmann G (N := N) hs β ζ
  have hm_int : ∀ m : {e : Link4D N // e ∉ S} → C,
      (∫ U : Link4D N → G,
          wilsonBoltzmann4D s β (pinnedLinkAct G S m U) *
            (pinnedCosetTwistRatio G C S s β ζ U * F U) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U *
            (pinnedCosetTwistRatio G C S s β ζ U * F U) ∂(linkHaar4D G N) := by
    intro m
    have hinv : (fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β (pinnedLinkAct G S m U) *
          (pinnedCosetTwistRatio G C S s β ζ U * F U)) =
        fun U ↦ (fun V ↦ wilsonBoltzmann4D s β V *
          (pinnedCosetTwistRatio G C S s β ζ V * F V)) (pinnedLinkAct G S m U) := by
      funext U
      dsimp only
      rw [pinnedCosetTwistRatio_pinnedLinkAct G C S s β ζ m U, hF_inv m U]
    rw [hinv]
    exact integral_pinnedLinkAct_eq G S m (hwB_cont.mul (hR_cont.mul hF_cont))
  have havg_num :
      (∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U *
            (pinnedCosetTwistRatio G C S s β ζ U * F U) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, pinnedTwBoltzmannAvg G C S s β ζ U * F U ∂(linkHaar4D G N) := by
    have h1 : (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ)⁻¹ *
        (∑ m : {e : Link4D N // e ∉ S} → C,
          ∫ U : Link4D N → G,
            wilsonBoltzmann4D s β (pinnedLinkAct G S m U) *
              (pinnedCosetTwistRatio G C S s β ζ U * F U) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U *
            (pinnedCosetTwistRatio G C S s β ζ U * F U) ∂(linkHaar4D G N) := by
      simp_rw [hm_int]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
    rw [← h1]
    have hint_m : ∀ m : {e : Link4D N // e ∉ S} → C,
        Integrable (fun U : Link4D N → G ↦
          wilsonBoltzmann4D s β (pinnedLinkAct G S m U) *
            (pinnedCosetTwistRatio G C S s β ζ U * F U)) (linkHaar4D G N) := fun m ↦
      ((hwB_cont.comp (continuous_pinnedLinkAct G S m)).mul
        (hR_cont.mul hF_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ (fun m _ ↦ hint_m m), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
    have hden_ne := (pinnedWilsonBoltzmannAvg_pos G C S s β U).ne'
    have hcancel : pinnedWilsonBoltzmannAvg G C S s β U *
        pinnedCosetTwistRatio G C S s β ζ U = pinnedTwBoltzmannAvg G C S s β ζ U := by
      unfold pinnedCosetTwistRatio
      exact mul_div_cancel₀ _ hden_ne
    change (pinnedWilsonBoltzmannAvg G C S s β U * pinnedCosetTwistRatio G C S s β ζ U) * F U = _
    rw [hcancel]
  have htw_avg :
      (∫ U : Link4D N → G, pinnedTwBoltzmannAvg G C S s β ζ U * F U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, twBoltzmann s β ζ U * F U ∂(linkHaar4D G N) := by
    unfold pinnedTwBoltzmannAvg
    have hfun : (fun U : Link4D N → G ↦
        (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ)⁻¹ *
          (∑ m : {e : Link4D N // e ∉ S} → C, twBoltzmann s β ζ (pinnedLinkAct G S m U)) * F U) =
        fun U ↦ (Fintype.card ({e : Link4D N // e ∉ S} → C) : ℝ)⁻¹ *
          ∑ m : {e : Link4D N // e ∉ S} → C,
            (twBoltzmann s β ζ (pinnedLinkAct G S m U) * F (pinnedLinkAct G S m U)) := by
      funext U
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hF_inv m U]
    rw [hfun, integral_const_mul]
    have hint_tw : ∀ m : {e : Link4D N // e ∉ S} → C,
        Integrable (fun U : Link4D N → G ↦
          twBoltzmann s β ζ (pinnedLinkAct G S m U) * F (pinnedLinkAct G S m U))
          (linkHaar4D G N) := fun m ↦
      ((htw_cont.mul hF_cont).comp
        (continuous_pinnedLinkAct G S m)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ (fun m _ ↦ hint_tw m)]
    have heach : ∀ m : {e : Link4D N // e ∉ S} → C,
        (∫ U : Link4D N → G,
          twBoltzmann s β ζ (pinnedLinkAct G S m U) * F (pinnedLinkAct G S m U)
            ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, twBoltzmann s β ζ U * F U ∂(linkHaar4D G N) :=
      fun m ↦ integral_pinnedLinkAct_eq G S m (htw_cont.mul hF_cont)
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  rw [ymExpect4D_twRatio_mul G β ζ F]
  unfold ymExpect4D
  rw [havg_num, htw_avg]

/-- **`PCTC2b` (`ymExpect4D_pinnedCosetTwistRatio_eq`).**
    Mean identity `ymExpect4D pinnedCosetTwistRatio = ymExpect4D twRatio = twPartition / Z`. -/
theorem ymExpect4D_pinnedCosetTwistRatio_eq
    (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → G) :
    ymExpect4D G s β N (pinnedCosetTwistRatio G C S s β ζ) =
      ymExpect4D G s β N (twRatio s β ζ) := by
  have h1 := ymExpect4D_pinnedCosetTwistRatio_mul_eq G C S hs β ζ
    (F := fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl)
  simpa only [mul_one] using h1

/-- **`PCTC2c` (`ymCov4D_twRatio_eq_pinnedCosetTwistRatio`).**
    Exact covariance identity between `twRatio` and `pinnedCosetTwistRatio` against any
    `S`-invariant observable `F`. -/
theorem ymCov4D_twRatio_eq_pinnedCosetTwistRatio
    (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S : Finset (Link4D N)) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (ζ : Plaquette4D N → G) {F : (Link4D N → G) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G),
      F (pinnedLinkAct G S m U) = F U) :
    ymCov4D G s β N (twRatio s β ζ) F =
      ymCov4D G s β N (pinnedCosetTwistRatio G C S s β ζ) F := by
  unfold ymCov4D
  rw [ymExpect4D_pinnedCosetTwistRatio_mul_eq G C S hs β ζ hF_cont hF_inv,
    ymExpect4D_pinnedCosetTwistRatio_eq G C S hs β ζ]

/-! ## Section 2 (`PCTC3`). One-Sided Lower Bound `⟹` Two-Sided `L¹` and Covariance Decay -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`PCTC3a` (`abs_sub_one_eq_sub_one_add_two_max`).**
    Exact real identity `|x - 1| = (x - 1) + 2 * max (1 - x) 0`, converting a one-sided deficit
    into two-sided `L¹` control whenever `E[x] ≤ 1`. -/
theorem abs_sub_one_eq_sub_one_add_two_max (x : ℝ) :
    |x - 1| = (x - 1) + 2 * max (1 - x) 0 := by
  rcases le_total 1 x with hx | hx
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring

/-- **`PCTC3b` (`ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le`).**
    On any torus with even time side `N 0 = 2 * n` (`0 < n`), if `χ` is a continuous `[0, 1]`
    cutoff with `χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio ... U` (`0 ≤ η`), then
    `ymExpect4D |pinnedCosetTwistRatio - 1| ≤ 2 * η + 2 * ymExpect4D (1 - χ)` with ZERO upper
    bound assumed on `pinnedCosetTwistRatio`. -/
theorem ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le
    (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → G) (hz : ∀ ν, z ν ∈ Subgroup.center G)
    {χ : (Link4D N → G) → ℝ} (hχ_cont : Continuous χ)
    (_hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo : ∀ U,
      χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C S s β (timeTwist 0 z) U) :
    ymExpect4D G s β N
        (fun U ↦ |pinnedCosetTwistRatio G C S s β (timeTwist 0 z) U - 1|) ≤
      2 * η + 2 * ymExpect4D G s β N (fun U ↦ 1 - χ U) := by
  let r : (Link4D N → G) → ℝ := pinnedCosetTwistRatio G C S s β (timeTwist 0 z)
  have hr_cont : Continuous r := continuous_pinnedCosetTwistRatio G C S hs β (timeTwist 0 z)
  have hr_mean_le1 : ymExpect4D G s β N r ≤ 1 := by
    dsimp only [r]
    rw [ymExpect4D_pinnedCosetTwistRatio_eq G C S hs β (timeTwist 0 z),
      ymExpect4D_twRatio G β N (timeTwist 0 z)]
    have hZ_pos := wilsonPartition4D_pos G hs β N
    exact (div_le_one hZ_pos).mpr (Zt_le G hN0 hn hs hs_conj hs_inv β z hz)
  have hpt : ∀ U : Link4D N → G,
      |r U - 1| ≤ (r U - 1) + 2 * (η + (1 - χ U)) := fun U ↦ by
    rw [abs_sub_one_eq_sub_one_add_two_max (r U)]
    have hr_pos : 0 < r U := pinnedCosetTwistRatio_pos G C S s β (timeTwist 0 z) U
    have hmax_le : max (1 - r U) 0 ≤ η + (1 - χ U) := by
      refine max_le ?_ (by linarith [hχ1 U])
      have h1 : χ U * (1 - r U) ≤ χ U * η := by linarith [h_lo U]
      have h2 : χ U * η ≤ 1 * η := mul_le_mul_of_nonneg_right (hχ1 U) hη
      have h3 : (1 - χ U) * (1 - r U) ≤ (1 - χ U) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (hχ1 U))
      linarith
    linarith
  have hcL : Continuous (fun U : Link4D N → G ↦ |r U - 1|) :=
    (hr_cont.sub continuous_const).abs
  have hc1 : Continuous (fun U : Link4D N → G ↦ r U + (-1 : ℝ)) :=
    hr_cont.add continuous_const
  have hc2 : Continuous (fun U : Link4D N → G ↦ 2 * (η + (1 - χ U))) :=
    continuous_const.mul (continuous_const.add (continuous_const.sub hχ_cont))
  have hpt' : ∀ U : Link4D N → G,
      |r U - 1| ≤ (r U + (-1 : ℝ)) + 2 * (η + (1 - χ U)) := fun U ↦ by
    have := hpt U; linarith
  have hm := ymExpect4D_mono G hs β N
    (F := fun U ↦ |r U - 1|)
    (F' := fun U ↦ (r U + (-1 : ℝ)) + 2 * (η + (1 - χ U)))
    hcL (hc1.add hc2) hpt'
  rw [ymExpect4D_add G hs β N
      (F := fun U ↦ r U + (-1 : ℝ))
      (F' := fun U ↦ 2 * (η + (1 - χ U))) hc1 hc2,
    ymExpect4D_add G hs β N (F := r) (F' := fun _ ↦ (-1 : ℝ)) hr_cont continuous_const,
    ymExpect4D_const G hs β N (-1),
    ymExpect4D_const_mul G s β N 2 (fun U ↦ η + (1 - χ U)),
    ymExpect4D_add G hs β N (F := fun _ ↦ η) (F' := fun U ↦ 1 - χ U)
      continuous_const (continuous_const.sub hχ_cont),
    ymExpect4D_const G hs β N η] at hm
  linarith

/-- **`PCTC3c` (`abs_ymCov4D_twRatio_le_of_oneSided_pinned`).**
    One-sided lower bound on `pinnedCosetTwistRatio` bounds `|ymCov4D (twRatio (timeTwist 0 z)) F|`
    for every `S`-invariant continuous `F` with `|F U| ≤ B_F`. -/
theorem abs_ymCov4D_twRatio_le_of_oneSided_pinned
    (C : Subgroup G) [Fintype C] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (S : Finset (Link4D N)) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (z : Fin 4 → G) (hz : ∀ ν, z ν ∈ Subgroup.center G)
    {F : (Link4D N → G) → ℝ} (hF_cont : Continuous F)
    {B_F : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
    (hF_inv : ∀ (m : {e : Link4D N // e ∉ S} → C) (U : Link4D N → G),
      F (pinnedLinkAct G S m U) = F U)
    {χ : (Link4D N → G) → ℝ} (hχ_cont : Continuous χ)
    (_hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (h_lo : ∀ U,
      χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C S s β (timeTwist 0 z) U) :
    |ymCov4D G s β N (twRatio s β (timeTwist 0 z)) F| ≤
      4 * B_F * (η + ymExpect4D G s β N (fun U ↦ 1 - χ U)) := by
  rw [ymCov4D_twRatio_eq_pinnedCosetTwistRatio G C S hs β (timeTwist 0 z) hF_cont hF_inv]
  let r : (Link4D N → G) → ℝ := pinnedCosetTwistRatio G C S s β (timeTwist 0 z)
  let mF : ℝ := ymExpect4D G s β N F
  have hr_cont : Continuous r := continuous_pinnedCosetTwistRatio G C S hs β (timeTwist 0 z)
  have hmF_bd : |mF| ≤ B_F := by
    have hlo := ymExpect4D_mono G hs β N (F := fun _ ↦ -B_F) (F' := F)
      continuous_const hF_cont (fun U ↦ (abs_le.mp (hF_bd U)).1)
    have hhi := ymExpect4D_mono G hs β N (F := F) (F' := fun _ ↦ B_F)
      hF_cont continuous_const (fun U ↦ (abs_le.mp (hF_bd U)).2)
    rw [ymExpect4D_const G hs β N (-B_F)] at hlo
    rw [ymExpect4D_const G hs β N B_F] at hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hcov_id : ymCov4D G s β N r F =
      ymExpect4D G s β N (fun U ↦ (r U - 1) * (F U - mF)) := by
    have hfun : (fun U : Link4D N → G ↦ (r U - 1) * (F U - mF)) =
        fun U ↦ (r U * F U + (-mF) * r U) + ((-1 : ℝ) * F U + mF) := by
      funext U; ring
    have hc1 : Continuous (fun U : Link4D N → G ↦ r U * F U) := hr_cont.mul hF_cont
    have hc2 : Continuous (fun U : Link4D N → G ↦ (-mF) * r U) := continuous_const.mul hr_cont
    have hc3 : Continuous (fun U : Link4D N → G ↦ (-1 : ℝ) * F U) := continuous_const.mul hF_cont
    rw [hfun,
      ymExpect4D_add G hs β N (F := fun U ↦ r U * F U + (-mF) * r U)
        (F' := fun U ↦ (-1 : ℝ) * F U + mF) (hc1.add hc2) (hc3.add continuous_const),
      ymExpect4D_add G hs β N (F := fun U ↦ r U * F U) (F' := fun U ↦ (-mF) * r U) hc1 hc2,
      ymExpect4D_add G hs β N (F := fun U ↦ (-1 : ℝ) * F U) (F' := fun _ ↦ mF)
        hc3 continuous_const,
      ymExpect4D_const_mul G s β N (-mF) r,
      ymExpect4D_const_mul G s β N (-1) F,
      ymExpect4D_const G hs β N mF]
    unfold ymCov4D
    dsimp only [mF]
    ring
  rw [hcov_id]
  have hpt_hi : ∀ U : Link4D N → G,
      (r U - 1) * (F U - mF) ≤ 2 * B_F * |r U - 1| := fun U ↦ by
    have hFm : |F U - mF| ≤ 2 * B_F := by linarith [abs_sub (F U) mF, hF_bd U, hmF_bd]
    calc (r U - 1) * (F U - mF)
        ≤ |(r U - 1) * (F U - mF)| := le_abs_self _
      _ = |r U - 1| * |F U - mF| := abs_mul _ _
      _ ≤ |r U - 1| * (2 * B_F) := mul_le_mul_of_nonneg_left hFm (abs_nonneg _)
      _ = 2 * B_F * |r U - 1| := mul_comm _ _
  have hpt_lo : ∀ U : Link4D N → G,
      (-2 * B_F) * |r U - 1| ≤ (r U - 1) * (F U - mF) := fun U ↦ by
    have hFm : |F U - mF| ≤ 2 * B_F := by linarith [abs_sub (F U) mF, hF_bd U, hmF_bd]
    have h1 : |(r U - 1) * (F U - mF)| ≤ 2 * B_F * |r U - 1| := by
      rw [abs_mul]
      calc |r U - 1| * |F U - mF| ≤ |r U - 1| * (2 * B_F) :=
            mul_le_mul_of_nonneg_left hFm (abs_nonneg _)
        _ = 2 * B_F * |r U - 1| := mul_comm _ _
    linarith [neg_abs_le ((r U - 1) * (F U - mF))]
  have hc_prod : Continuous (fun U : Link4D N → G ↦ (r U - 1) * (F U - mF)) :=
    (hr_cont.sub continuous_const).mul (hF_cont.sub continuous_const)
  have hc_abs : Continuous (fun U : Link4D N → G ↦ |r U - 1|) :=
    (hr_cont.sub continuous_const).abs
  have hhi := ymExpect4D_mono G hs β N
    (F := fun U ↦ (r U - 1) * (F U - mF))
    (F' := fun U ↦ (2 * B_F) * |r U - 1|)
    hc_prod (continuous_const.mul hc_abs) hpt_hi
  have hlo := ymExpect4D_mono G hs β N
    (F := fun U ↦ (-2 * B_F) * |r U - 1|)
    (F' := fun U ↦ (r U - 1) * (F U - mF))
    (continuous_const.mul hc_abs) hc_prod hpt_lo
  rw [ymExpect4D_const_mul G s β N (2 * B_F) (fun U ↦ |r U - 1|)] at hhi
  rw [ymExpect4D_const_mul G s β N (-2 * B_F) (fun U ↦ |r U - 1|)] at hlo
  have habs_cov : |ymExpect4D G s β N (fun U ↦ (r U - 1) * (F U - mF))| ≤
      2 * B_F * ymExpect4D G s β N (fun U ↦ |r U - 1|) :=
    abs_le.mpr ⟨by linarith, hhi⟩
  have hl1 := ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le G C hN0 hn S hs hs_conj hs_inv
    β z hz hχ_cont _hχ0 hχ1 hη h_lo
  calc |ymExpect4D G s β N (fun U ↦ (r U - 1) * (F U - mF))|
      ≤ 2 * B_F * ymExpect4D G s β N (fun U ↦ |r U - 1|) := habs_cov
    _ ≤ 2 * B_F * (2 * η + 2 * ymExpect4D G s β N (fun U ↦ 1 - χ U)) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = 4 * B_F * (η + ymExpect4D G s β N (fun U ↦ 1 - χ U)) := by ring

end PinnedCosetIdentity

/-! ## Section 3 (`PCTC4`). Neutral-Sector Shift Split and Even-Dyadic `(UNB)` Bridge -/

section NeutralSectorSlope

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The finite set of at most `24` links read by the `6` positive plaquettes based at `x`. -/
def sitePlaqLinks4D {N : Fin 4 → ℕ} (x : Site4D N) : Finset (Link4D N) :=
  Finset.univ.biUnion fun pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} ↦
    {(x, pq.1.1), (shiftSite4D x pq.1.1, pq.1.2), (shiftSite4D x pq.1.2, pq.1.1), (x, pq.1.2)}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- `sitePlaqSum G s x` is strictly invariant under `pinnedLinkAct G (sitePlaqLinks4D x)`. -/
theorem sitePlaqSum_pinnedLinkAct_eq {C : Subgroup G} {N : Fin 4 → ℕ}
    (s : G → ℝ) (x : Site4D N)
    (m : {e : Link4D N // e ∉ sitePlaqLinks4D x} → C) (U : Link4D N → G) :
    sitePlaqSum G s x (pinnedLinkAct G (sitePlaqLinks4D x) m U) = sitePlaqSum G s x U := by
  unfold sitePlaqSum
  refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
  have hmem : ∀ e ∈ ({(x, pq.1.1), (shiftSite4D x pq.1.1, pq.1.2),
      (shiftSite4D x pq.1.2, pq.1.1), (x, pq.1.2)} : Finset (Link4D N)),
      e ∈ sitePlaqLinks4D x :=
    fun e he ↦ Finset.mem_biUnion.mpr ⟨pq, Finset.mem_univ pq, he⟩
  dsimp only [plaquetteHolonomy4D]
  rw [pinnedLinkAct_apply_of_mem G (sitePlaqLinks4D x) m U (hmem _ (by simp)),
    pinnedLinkAct_apply_of_mem G (sitePlaqLinks4D x) m U (hmem _ (by simp)),
    pinnedLinkAct_apply_of_mem G (sitePlaqLinks4D x) m U (hmem _ (by simp)),
    pinnedLinkAct_apply_of_mem G (sitePlaqLinks4D x) m U (hmem _ (by simp))]

/-- **`PCTC4a` (`abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov`).**
    Because `1 ≤ |A| * ymExpect4D (sectorRatio ... 0)` at every coupling `β` and lattice `N`,
    `|sectorMean G s β N τ 0 F - ymExpect4D G s β N F| ≤
      ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F|` with unit prefactor! -/
theorem abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov
    {A : Type*} [AddCommGroup A] [Fintype A]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    |sectorMean G s β N τ (0 : AddChar A ℂ) F - ymExpect4D G s β N F| ≤
      ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hp0_eq : ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) =
      sector G s β N τ 0 / wilsonPartition4D G s β N :=
    ymExpect4D_sectorRatio G hs β τ 0
  have hp0_pos : 0 < ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) := by
    rw [hp0_eq]
    exact div_pos (sector_zero_pos G hs β N τ) hZ_pos
  have hcard_p0_ge1 : 1 ≤ (Fintype.card A : ℝ) *
      ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) := by
    rw [hp0_eq, ← mul_div_assoc, one_le_div hZ_pos]
    exact wilsonPartition4D_le_card_mul_sector_zero G hs β N τ hτ0
  rw [sectorMean_sub G s β τ 0 hp0_pos.ne' F,
    sectorPart_sub_eq_cov G hs β τ 0 hF, abs_div, abs_of_pos hp0_pos]
  have hcard_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  have hsum_le : |∑ a : A, ((0 : AddChar A ℂ) a).re *
      (ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) -
        ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) * ymExpect4D G s β N F)| ≤
      ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| := by
    calc _ ≤ ∑ a : A, |((0 : AddChar A ℂ) a).re *
            (ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) -
              ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) * ymExpect4D G s β N F)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [AddChar.zero_apply, Complex.one_re, one_mul]
          rfl
  rw [div_le_iff₀ hp0_pos]
  have hinv_le : (Fintype.card A : ℝ)⁻¹ ≤
      ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) :=
    (inv_le_iff_one_le_mul₀' hcard_pos).mpr hcard_p0_ge1
  have hS_nn : 0 ≤ ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc (Fintype.card A : ℝ)⁻¹ *
        |∑ a : A, ((0 : AddChar A ℂ) a).re *
          (ymExpect4D G s β N (fun U ↦ twRatio s β (timeTwist 0 (τ a)) U * F U) -
            ymExpect4D G s β N (twRatio s β (timeTwist 0 (τ a))) * ymExpect4D G s β N F)|
      ≤ (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) *
          ∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F| :=
        mul_le_mul_of_nonneg_right hinv_le hS_nn
    _ = (∑ a : A, |ymCov4D G s β N (twRatio s β (timeTwist 0 (τ a))) F|) *
          ymExpect4D G s β N (sectorRatio G s β τ (0 : AddChar A ℂ)) := mul_comm _ _

/-- **`PCTC4b` (`localShift_le_neutralShift_add_twistCovs`).**
    Zero-`swapInner`-sup-norm split of `localShift s β L` (`0 < L`) into the neutral-sector shift
    of `sitePlaqSum G s 0` plus the half-box and full-box twist covariances of `sitePlaqSum G s 0`.
-/
theorem localShift_le_neutralShift_add_twistCovs
    {A : Type*} [AddCommGroup A] [Fintype A]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {L : ℕ} [NeZero L]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) :
    localShift (G := G) s β L ≤
      (sectorMean G s β (boxHalf4D L) τ (0 : AddChar A ℂ) (sitePlaqSum G s 0) -
        sectorMean G s β (boxFull4D L) τ (0 : AddChar A ℂ) (sitePlaqSum G s 0)) +
      (∑ a : A, |ymCov4D G s β (boxHalf4D L) (twRatio s β (timeTwist 0 (τ a)))
          (sitePlaqSum G s 0)|) +
      (∑ a : A, |ymCov4D G s β (boxFull4D L) (twRatio s β (timeTwist 0 (τ a)))
          (sitePlaqSum G s 0)|) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hls : localShift (G := G) s β L =
      ymExpect4D G s β (boxHalf4D L) (sitePlaqSum G s 0) -
        ymExpect4D G s β (boxFull4D L) (sitePlaqSum G s 0) := by
    rw [localShift_of_pos s β hL]
    unfold sitePlaqSum
    rw [ymExpect4D_sum (G := G) hs β (N := boxHalf4D L) Finset.univ
        (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D (boxHalf4D L) → G) ↦
          s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      ymExpect4D_sum (G := G) hs β (N := boxFull4D L) Finset.univ
        (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D (boxFull4D L) → G) ↦
          s (plaquetteHolonomy4D U (0, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (0, pq))),
      Finset.sum_sub_distrib]
  rw [hls]
  have hh := abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov G (N := boxHalf4D L) hs β hτ0
    (continuous_sitePlaqSum G hs 0)
  have hf := abs_sectorMean_zero_sub_ymExpect4D_le_sum_cov G (N := boxFull4D L) hs β hτ0
    (continuous_sitePlaqSum G hs 0)
  linarith [abs_le.mp hh, abs_le.mp hf]

/-- **`PCTC4c` (`unboundedCold_of_neutralShift_and_oneSided_pinnedCoset`).**
    Even-dyadic `(UNB)` synthesis (`M = 2 * M₀`, `0 < M₀`) for any
    `IsCompactConnectedSimpleLieGroup G` and finite central subgroup `C ≤ G` + twist group `A`:
    reduces `UnboundedCold` purely to
    (1) neutral-sector `sitePlaqSum` shift decay and
    (2) one-sided `pinnedCosetTwistRatio` lower bounds on `boxHalf4D` and `boxFull4D` across the
    `1 / 75` sublevel, with continuous `β`-prefactors. -/
theorem unboundedCold_of_neutralShift_and_oneSided_pinnedCoset
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    (C : Subgroup G) [Fintype C]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {C_neut C_vort : ℝ → ℝ} (hCn_cont : Continuous C_neut) (hCv_cont : Continuous C_vort)
    (hneut : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      sectorMean G L₀.carrier.wilsonPlaq β (boxHalf4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) -
        sectorMean G L₀.carrier.wilsonPlaq β (boxFull4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) ≤
        C_neut β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))
    (hvort_half : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxHalf4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxHalf4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))
    (hvort_full : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxFull4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxFull4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  set M : ℕ := 2 * M₀
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let s := L₀.carrier.wilsonPlaq
  have hs_cont : Continuous s := continuous_charPlaq G L₀.carrier.rep
  have hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u := charPlaq_conj G L₀.carrier.rep
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G L₀.carrier.rep
  set B_φ : ℝ := 6 * s 1
  have hone_dim : charPlaq G L₀.carrier.rep 1 = (L₀.repDim : ℝ) := by
    unfold charPlaq ContUnitaryRep.char
    rw [L₀.carrier.rep.ρ_one, Matrix.trace_one]
    simp
  have hs1_pos : 0 < s 1 := by
    change 0 < charPlaq G L₀.carrier.rep 1
    rw [hone_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L₀.carrier.two_le_dim)
  have hBφ_nn : 0 ≤ B_φ := by dsimp only [B_φ]; positivity
  have hφ_bd : ∀ {N : Fin 4 → ℕ} (U : Link4D N → G), |sitePlaqSum G s 0 U| ≤ B_φ := by
    intro N U
    unfold sitePlaqSum
    calc |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (0, pq))|
        ≤ ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, |s (plaquetteHolonomy4D U (0, pq))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s 1 := by
          refine Finset.sum_le_sum fun pq _ ↦ ?_
          change |charPlaq G L₀.carrier.rep _| ≤ charPlaq G L₀.carrier.rep 1
          rw [hone_dim]
          exact abs_charPlaq_le_dim G L₀.carrier.rep _
      _ = B_φ := by
          have hc6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
          rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]
          dsimp only [B_φ]; norm_num
  let C_tot : ℝ → ℝ := fun β ↦ C_neut β + 8 * B_φ * (Fintype.card A : ℝ) * C_vort β
  have hCtot_cont : Continuous C_tot :=
    hCn_cont.add (continuous_const.mul hCv_cont)
  refine unboundedCold_of_continuous_linear_slopes G L₀ hM_pos hCtot_cont
    fun k β hlast h75 ↦ ?_
  set L : ℕ := 2 ^ k * M
  have hpow_pos : 0 < 2 ^ k := pow_pos two_pos k
  have hL_pos : 0 < L := Nat.mul_pos hpow_pos hM_pos
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hL_even : L = 2 * (2 ^ k * M₀) := by dsimp only [L, M]; ring
  have hn_half_pos : 0 < 2 ^ k * M₀ := Nat.mul_pos hpow_pos hM₀
  have hHalf0 : boxHalf4D L 0 = 2 * (2 ^ k * M₀) := hL_even
  have hFull0 : boxFull4D L 0 = 2 * L := rfl
  have hsplit := localShift_le_neutralShift_add_twistCovs G hs_cont β (L := L) hτ0
  have hn_bd := hneut k L β rfl hlast h75
  have hhalf_each : ∀ a ∈ (Finset.univ : Finset A),
      |ymCov4D G s β (boxHalf4D L) (twRatio s β (timeTwist 0 (τ a))) (sitePlaqSum G s 0)| ≤
        4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) := by
    intro a _
    obtain ⟨χ, η, hχ_c, hχ0, hχ1, hη, hlo, htail⟩ := hvort_half k L β rfl hlast h75 a
    have hcov := abs_ymCov4D_twRatio_le_of_oneSided_pinned G C hHalf0 hn_half_pos
      (sitePlaqLinks4D 0) hs_cont hs_conj hs_inv β (τ a) (hτc a)
      (continuous_sitePlaqSum G hs_cont 0) hBφ_nn hφ_bd
      (sitePlaqSum_pinnedLinkAct_eq G s 0) hχ_c hχ0 hχ1 hη hlo
    exact hcov.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hfull_each : ∀ a ∈ (Finset.univ : Finset A),
      |ymCov4D G s β (boxFull4D L) (twRatio s β (timeTwist 0 (τ a))) (sitePlaqSum G s 0)| ≤
        4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) := by
    intro a _
    obtain ⟨χ, η, hχ_c, hχ0, hχ1, hη, hlo, htail⟩ := hvort_full k L β rfl hlast h75 a
    have hcov := abs_ymCov4D_twRatio_le_of_oneSided_pinned G C hFull0 hL_pos
      (sitePlaqLinks4D 0) hs_cont hs_conj hs_inv β (τ a) (hτc a)
      (continuous_sitePlaqSum G hs_cont 0) hBφ_nn hφ_bd
      (sitePlaqSum_pinnedLinkAct_eq G s 0) hχ_c hχ0 hχ1 hη hlo
    exact hcov.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  have hhalf_sum : (∑ a : A,
      |ymCov4D G s β (boxHalf4D L) (twRatio s β (timeTwist 0 (τ a))) (sitePlaqSum G s 0)|) ≤
      (Fintype.card A : ℝ) *
        (4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))) := by
    calc _ ≤ ∑ _a : A, 4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) :=
          Finset.sum_le_sum hhalf_each
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfull_sum : (∑ a : A,
      |ymCov4D G s β (boxFull4D L) (twRatio s β (timeTwist 0 (τ a))) (sitePlaqSum G s 0)|) ≤
      (Fintype.card A : ℝ) *
        (4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))) := by
    calc _ ≤ ∑ _a : A, 4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) :=
          Finset.sum_le_sum hfull_each
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hls_bd : localShift (G := G) s β L ≤
      C_tot β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4) := by
    have hcomb : (C_neut β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) +
        (Fintype.card A : ℝ) * (4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))) +
        (Fintype.card A : ℝ) * (4 * B_φ * (C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))) =
        C_tot β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4) := by
      dsimp only [C_tot]
      ring
    linarith
  rw [defectSlope_eq_localShift (G := G) hs_cont β L]
  have h16_pos : (0 : ℝ) < 16 * (L : ℝ) ^ 4 := by
    have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_left hls_bd h16_pos.le
  rwa [mul_div_cancel₀ _ h16_pos.ne'] at hmul

end NeutralSectorSlope

end

end Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D
