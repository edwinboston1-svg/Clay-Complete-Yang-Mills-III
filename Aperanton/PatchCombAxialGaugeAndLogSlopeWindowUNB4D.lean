/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D
import Aperanton.LogSlopeCouplingWindowUnboundedCold4D
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Patch Comb Axial Gauge, Unconditional Patch Holley–Stroock Gap, and Two-Regime Log-Slope `(UNB)`
(`Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`, `PCAG1`–`PCAG4`)

Addresses Wall 1B Wave-10 (`#157`) and `§9BR.1` / `§9BU`:
1. **`PCAG1` (`patchCombTree4D`, `PatchNonTreeLinks`, `extendPatchNonTree`, `patchCombGauge`,
   `patchCombGaugedCfg`, `patchCombTree_card_and_interior_gauge_fixing`,
   `patchCombGauge_haar_jacobian_one_gibbsVar`, `patchHolleyStroockGap`,
   `cutMidSlab_patch_holleyStroock_gap_pos_unconditional`):**
   * On any proper cube patch `dressedCubePatch4D m x₀` (`2 ≤ m`, `∀ ρ, m < N ρ`), proves that
     `IsInteriorPatchSite4D m x₀` has cardinality `(m - 1) ^ 4` and constructs the boundary-rooted
     axis-`0` comb forest `patchCombTree4D m x₀` (`card = (m - 1) ^ 4`,
     `Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4`) together with the
     interior-supported gauge transformation `patchCombGauge m x₀ τ` gauging all `(m - 1) ^ 4`
     comb-tree links simultaneously to `1 : G` while preserving every
     `IsInteriorPatchGaugeInvariant m x₀` observable and annihilating all interior gauge orbits.
   * Proves **exact Haar product Jacobian `1` (`det = 1`, zero Faddeev–Popov ghost)** via Fubini
     factorization over `(patchCombTree4D → G) × (PatchNonTreeLinks → G)` and `probHaar G`
     bi-invariance, identifying `Measure.gibbs` and `gibbsVar` on `dressedCubePatch4D m x₀ → G`
     with the reduced `PatchNonTreeLinks m x₀ → G` expectations at clamped tree links `= 1`.
   * Cancels exterior plaquettes not touching `dressedCubePatch4D m x₀` (`≤ 24 * m ^ 4` touching
     plaquettes) to prove unconditionally (`0` open hypotheses) the `N, L`-independent strictly
     positive patch Poincaré lower bound `patchHolleyStroockGap b β m = exp(-96 * b * |β| * m^4)`
     at every `(m, β)` (`1 ≤ m`, `τ, u ∈ [-1, 1]`).
2. **`PCAG2` (`unboundedCold_of_threshold_seed_and_weakCoupling_logSlope`,
   `twoRegime_patchKnabe_and_logSlope_unboundedCold`,
   `twoRegime_bar45_seed_and_logSlope_groundedYangMills4D`,
   `unconditional_dobrushin37_and_weakCoupling_logSlope_unboundedCold`):**
   * Upgrades `LogSlopeCouplingWindowUnboundedCold4D` (`§9BR.1`): a cold seed at a crossover
     coupling `β₀ ≥ 0` (supplied either by `BCKP3a`'s `36 / m₀ < Γ_{m₀}` patch-Knabe bound or by
     `SSDB2`'s `≤ 1 / 700 + 131 / 6300 = 1 / 45` contraction) anchors `β₀ ≤ lastColdAt G L
     (17 / 1600) (2 ^ k * (2 * L₀))` across all `k : ℕ`, so compact-bounded logarithmic slope
     `defectSlope ≤ C β * A * log(1 / A)` assumed **solely in the weak-coupling regime `β ≥ β₀`**
     yields `UnboundedCold` (and `Nonempty (GroundedYangMills4D G L)` via `U1`).
   * At `m = 37` and `β₀ = 1 / (700 * (L.repDim : ℝ))` (`36 / 37 < 682 / 700` via `CSH3` +
     `BCKP3a`), reduces `UnboundedCold` with **zero strong-coupling hypotheses** to weak-coupling
     log-slope solely on `β ≥ 1 / (700 * d)`.
3. **`PCAG3` (`gramRayleigh_subgaussian_young_rate_bound`,
   `twoRegime_patchKnabe_and_gramRayleigh_logSlope_unboundedCold`):**
   * Combines `GSFD2` + `SSDB1` Young/Donsker–Varadhan bounds on 3D spatial slices and transfers
     finite-`K` summed factored Rayleigh log-slope bounds on `β ≥ β₀` via `GSFD3c` (zero
     derivative-limit interchange on even sides `2 ^ k * (2 * L_exit)`) directly into `PCAG2`.
4. **`PCAG4` (`torusPolyakovLoop4D`, `flatPolyakovCfg`,
   `torusPolyakovLoop_conj_and_flat_winding_obstruction`,
   `su2_su3_combGauge_crossover37_and_polyakov_checks`):**
   * Proves exact global gauge conjugation covariance of the 4 periodic Polyakov loops, constructs
     genuinely flat (`plaquetteHolonomy4D = 1` everywhere) torus connections with prescribed
     commuting holonomies `(w 0, w 1, w 2, w 3)` that no global gauge transformation can
     trivialize when `w μ ≠ 1` (plus full-torus `m = N` wrap-around where `0` boundary sites
     remain), and instantiates `PCAG1`–`PCAG4` on `SU2Group` and `SUNGroup 3` (`SU3Group`).

## Attribution & Freshness (`W = 0` on classical tools)

Spanning-forest axial gauge fixing on open lattice subgraphs (Creutz 1977), Holley–Stroock bounded
perturbation (1987), Donsker–Varadhan / Young Legendre duality, and ODE sublevel comparison are
classical (`W = 0`). `BCKP` is imported from `Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D`,
`L1`/`L2` from `Aperanton.LogSlopeCouplingWindowUnboundedCold4D`, `GSFD` from
`Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`, and `SSDB` from
`Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`.

## What this file does not prove

* While `patchHolleyStroockGap b β m = exp(-96 * b * |β| * m ^ 4) > 0` holds unconditionally at
  every `(m, β)`, its exponential volume factor meets `36 / m < Γ_m` only at small `β`; above the
  strong-coupling threshold `18 * b * β < 1 / 37`, both finite-patch `36 / m < Γ_m` at `β₀` and
  weak-coupling logarithmic slope `defectSlope ≤ C β * A * log(1 / A)` on `β ≥ β₀` remain explicit
  hypotheses (and per `§9BR.2`, constant-`c` log-slope targets `(UNB)` rather than `hcold_sc`).
* `(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `hseq` and `hmgf` are not
  proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.GaugeInvariantKnabeAndLemmExitWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SliceTransferDeriv4D
open Aperanton.TraceRung
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.BareCutMidPatchKnabeAndCompactSlopeUNB4D
open Aperanton.LogSlopeCouplingWindowUnboundedCold4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

noncomputable section

/-! ## Section 1 (`PCAG1`): Boundary-Anchored Comb Axial Gauge & Unconditional Patch Gap -/

/-- Decidability of `IsInteriorPatchSite4D m x₀` on `Site4D N`. -/
instance instDecidablePredIsInteriorPatchSite4D {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    (m : ℕ) (x₀ : Site4D N) : DecidablePred (IsInteriorPatchSite4D m x₀) :=
  fun z ↦ by unfold IsInteriorPatchSite4D; exact inferInstance

/-- Parametrization of interior sites `(x₀ ρ + (u ρ + 1))` (`u : Fin 4 → Fin (m - 1)`) inside
    `dressedCubePatch4D m x₀`. -/
def patchInteriorSiteMap {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N)
    (u : Fin 4 → Fin (m - 1)) : Site4D N :=
  fun ρ ↦ x₀ ρ + (((u ρ).val + 1 : ℕ) : ZMod (N ρ))

/-- Axis-`0` geodesic ray site `(x₀ 0 + k, x₀ 1 + (u' 0 + 1), x₀ 2 + (u' 1 + 1), x₀ 3 + (u' 2 + 1))`
    starting at the non-interior boundary face `k = 0`. -/
def combRaySite {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N)
    (u' : Fin 3 → Fin (m - 1)) (k : ℕ) : Site4D N :=
  Fin.cases (x₀ 0 + (k : ZMod (N 0)))
    (fun i ↦ x₀ i.succ + (((u' i).val + 1 : ℕ) : ZMod (N i.succ)))

/-- Bijection from `Fin (m - 1) × (Fin 3 → Fin (m - 1))` onto the `(m - 1) ^ 4` axis-`0` links of
    the boundary-rooted comb forest on `dressedCubePatch4D m x₀`. -/
def patchCombLinkMap {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N)
    (q : Fin (m - 1) × (Fin 3 → Fin (m - 1))) : Link4D N :=
  (combRaySite m x₀ q.2 q.1.val, 0)

/-- **`PCAG1` (`patchCombTree4D`).** Explicit boundary-anchored axis-`0` comb spanning forest inside
    `dressedCubePatch4D m x₀`, consisting of `(m - 1) ^ 3` disjoint rays of length `m - 1` rooted on
    the non-interior boundary face `v_0 = 0`. -/
def patchCombTree4D {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N) : Finset (Link4D N) :=
  Finset.univ.image (patchCombLinkMap m x₀)

/-- **`PCAG1` (`PatchNonTreeLinks`).** Reduced subtype of non-tree links in
    `dressedCubePatch4D m x₀` (`4 * m ^ 4 - (m - 1) ^ 4` links when `2 ≤ m ≤ N ρ`). -/
abbrev PatchNonTreeLinks {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N) : Type :=
  { b : dressedCubePatch4D m x₀ // b.1 ∉ patchCombTree4D m x₀ }

/-- **`PCAG1` (`extendPatchNonTree`).** Embeds a non-tree link assignment
    `σ : PatchNonTreeLinks m x₀ → G` into `dressedCubePatch4D m x₀ → G` by clamping all comb-tree
    links in `patchCombTree4D m x₀` to `1 : G`. -/
def extendPatchNonTree {N : Fin 4 → ℕ} {G : Type*} [One G] (m : ℕ) (x₀ : Site4D N)
    (σ : PatchNonTreeLinks m x₀ → G) : dressedCubePatch4D m x₀ → G :=
  fun b ↦ if hb : b.1 ∈ patchCombTree4D m x₀ then 1 else σ ⟨b, hb⟩

/-- Ordered holonomy product along the axis-`0` comb ray `u'` from `0` to `k`. -/
def combRayProd {N : Fin 4 → ℕ} {G : Type*} [Group G] (m : ℕ) (x₀ : Site4D N)
    (U : Link4D N → G) (u' : Fin 3 → Fin (m - 1)) (k : ℕ) : G :=
  match k with
  | 0 => 1
  | k' + 1 => combRayProd m x₀ U u' k' * U (combRaySite m x₀ u' k', 0)

/-- **`PCAG1` (`patchCombGauge`).** Explicit interior-supported comb axial gauge transformation
    (`= 1` off `range (patchInteriorSiteMap m x₀)`) trivializing all links in
    `patchCombTree4D m x₀`. -/
def patchCombGauge {N : Fin 4 → ℕ} {G : Type*} [Group G] (m : ℕ) (x₀ : Site4D N)
    (τ : dressedCubePatch4D m x₀ → G) : Site4D N → G := by
  classical
  exact fun z ↦
    if hz : ∃ u : Fin 4 → Fin (m - 1), patchInteriorSiteMap m x₀ u = z then
      let u := Classical.choose hz
      combRayProd m x₀ (patchUpdate (fun _ ↦ 1) τ) (fun i ↦ u i.succ) ((u 0).val + 1)
    else 1

/-- **`PCAG1` (`patchCombGaugedCfg`).** Comb-tree axial-gauged patch configuration obtained from
    `τ : dressedCubePatch4D m x₀ → G`. -/
def patchCombGaugedCfg {N : Fin 4 → ℕ} {G : Type*} [Group G] (m : ℕ) (x₀ : Site4D N)
    (τ : dressedCubePatch4D m x₀ → G) : dressedCubePatch4D m x₀ → G :=
  fun b ↦ (gaugeTransform4D (patchCombGauge m x₀ τ) (patchUpdate (fun _ ↦ 1) τ)) b.1

private lemma patchInteriorSiteMap_injective {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hmN : ∀ ρ : Fin 4, m ≤ N ρ) (x₀ : Site4D N) :
    Function.Injective (patchInteriorSiteMap m x₀) := by
  intro u₁ u₂ heq
  funext ρ
  have hρ := congrFun heq ρ
  unfold patchInteriorSiteMap at hρ
  have hcast := add_left_cancel hρ
  have hv := congrArg ZMod.val hcast
  have hlt1 : (u₁ ρ).val + 1 < N ρ := by
    have h := (u₁ ρ).isLt; have hm := hmN ρ; omega
  have hlt2 : (u₂ ρ).val + 1 < N ρ := by
    have h := (u₂ ρ).isLt; have hm := hmN ρ; omega
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext (Nat.add_right_cancel hv)

private lemma isInteriorPatchSite4D_iff_mem_range {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ) (x₀ z : Site4D N) :
    IsInteriorPatchSite4D m x₀ z ↔
      ∃ u : Fin 4 → Fin (m - 1), patchInteriorSiteMap m x₀ u = z := by
  constructor
  · intro hz
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hz 0).1
    have hsite : ∀ ρ : Fin 4, x₀ ρ + ((p.1 ρ).val : ZMod (N ρ)) = z ρ :=
      fun ρ ↦ congrFun (Prod.ext_iff.mp hp).1 ρ
    have hge1 : ∀ μ : Fin 4, 1 ≤ (p.1 μ).val := by
      intro μ
      by_contra hlt1
      have hp0 : (p.1 μ).val = 0 := by omega
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (hz μ).2
      have hqμ := congrFun (Prod.ext_iff.mp hq).1 μ
      have hzμ := hsite μ
      rw [hp0, Nat.cast_zero, add_zero] at hzμ
      have hback : (z - Function.update (0 : Site4D N) μ 1) μ = x₀ μ - 1 := by
        change z μ - Function.update (0 : Site4D N) μ 1 μ = x₀ μ - 1
        rw [Function.update_self, ← hzμ]
      dsimp only at hqμ
      rw [hback] at hqμ
      have hzero : (((q.1 μ).val + 1 : ℕ) : ZMod (N μ)) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]
        have h1 : x₀ μ + (((q.1 μ).val : ZMod (N μ)) + 1) = x₀ μ + 0 := by
          calc x₀ μ + (((q.1 μ).val : ZMod (N μ)) + 1)
              = (x₀ μ + ((q.1 μ).val : ZMod (N μ))) + 1 := by ring
            _ = (x₀ μ - 1) + 1 := by rw [hqμ]
            _ = x₀ μ + 0 := by ring
        exact add_left_cancel h1
      have hlt_q : (q.1 μ).val + 1 < N μ := by
        have h := (q.1 μ).isLt; have hm' := hm_lt μ; omega
      have hv := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt hlt_q, ZMod.val_zero] at hv
      omega
    let u : Fin 4 → Fin (m - 1) := fun ρ ↦
      ⟨(p.1 ρ).val - 1, by have h := (p.1 ρ).isLt; have h1 := hge1 ρ; omega⟩
    refine ⟨u, funext fun ρ ↦ ?_⟩
    unfold patchInteriorSiteMap
    have hsub : (u ρ).val + 1 = (p.1 ρ).val := Nat.sub_add_cancel (hge1 ρ)
    rw [hsub, hsite ρ]
  · rintro ⟨u, rfl⟩
    intro μ
    let p₁ : Fin 4 → Fin m := fun ρ ↦
      ⟨(u ρ).val + 1, by have h := (u ρ).isLt; omega⟩
    let p₀ : Fin 4 → Fin m :=
      Function.update p₁ μ ⟨(u μ).val, by have h := (u μ).isLt; omega⟩
    constructor
    · refine Finset.mem_image.mpr ⟨(p₁, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
      simp [p₁, patchInteriorSiteMap]
    · refine Finset.mem_image.mpr ⟨(p₀, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
      by_cases hρ : ρ = μ
      · subst hρ
        change x₀ ρ + ((p₀ ρ).val : ZMod (N ρ)) =
          patchInteriorSiteMap m x₀ u ρ - Function.update (0 : Site4D N) ρ 1 ρ
        simp only [p₀, Function.update_self, patchInteriorSiteMap, Nat.cast_add, Nat.cast_one]
        ring
      · change x₀ ρ + ((p₀ ρ).val : ZMod (N ρ)) =
          patchInteriorSiteMap m x₀ u ρ - Function.update (0 : Site4D N) μ 1 ρ
        simp only [p₀, p₁, Function.update_of_ne hρ, patchInteriorSiteMap, Pi.zero_apply, sub_zero]

private lemma shiftSite4D_combRaySite_zero {N : Fin 4 → ℕ} (m : ℕ) (x₀ : Site4D N)
    (u' : Fin 3 → Fin (m - 1)) (k : ℕ) :
    shiftSite4D (combRaySite m x₀ u' k) 0 = combRaySite m x₀ u' (k + 1) := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · unfold shiftSite4D combRaySite
    simp only [Function.update_self, Fin.cases_zero, Nat.cast_add, Nat.cast_one]
    ring
  · unfold shiftSite4D combRaySite
    rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    simp only [Fin.cases_succ]

private lemma patchCombLinkMap_mem_patch {N : Fin 4 → ℕ} {m : ℕ} (hm : 2 ≤ m) (x₀ : Site4D N)
    (q : Fin (m - 1) × (Fin 3 → Fin (m - 1))) :
    patchCombLinkMap m x₀ q ∈ dressedCubePatch4D m x₀ := by
  let v : Fin 4 → Fin m := Fin.cases
    ⟨q.1.val, by have h := q.1.isLt; omega⟩
    (fun i ↦ ⟨(q.2 i).val + 1, by have h := (q.2 i).isLt; omega⟩)
  refine Finset.mem_image.mpr ⟨(v, 0), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
  refine Fin.cases ?_ (fun i ↦ ?_) ρ <;> simp [v, patchCombLinkMap, combRaySite]

private lemma patchCombTree_subset {N : Fin 4 → ℕ} {m : ℕ} (hm : 2 ≤ m) (x₀ : Site4D N) :
    patchCombTree4D m x₀ ⊆ dressedCubePatch4D m x₀ := by
  intro e he
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp he
  exact patchCombLinkMap_mem_patch hm x₀ q

private lemma patchCombLinkMap_injective {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hmN : ∀ ρ : Fin 4, m ≤ N ρ) (x₀ : Site4D N) :
    Function.Injective (patchCombLinkMap m x₀) := by
  rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ heq
  have hsite := (Prod.ext_iff.mp heq).1
  have hj : j₁ = j₂ := by
    have h0 := congrFun hsite 0
    simp only [patchCombLinkMap, combRaySite, Fin.cases_zero] at h0
    have hv := congrArg ZMod.val (add_left_cancel h0)
    have hlt1 : j₁.val < N 0 := j₁.isLt.trans_le ((Nat.sub_le m 1).trans (hmN 0))
    have hlt2 : j₂.val < N 0 := j₂.isLt.trans_le ((Nat.sub_le m 1).trans (hmN 0))
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext hv
  have hu : u₁ = u₂ := by
    funext i
    have hi := congrFun hsite i.succ
    simp only [patchCombLinkMap, combRaySite, Fin.cases_succ] at hi
    have hv := congrArg ZMod.val (add_left_cancel hi)
    have hlt1 : (u₁ i).val + 1 < N i.succ := by
      have h := (u₁ i).isLt; have hm := hmN i.succ; omega
    have hlt2 : (u₂ i).val + 1 < N i.succ := by
      have h := (u₂ i).isLt; have hm := hmN i.succ; omega
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  subst hj; subst hu; rfl

private lemma dressedCubePatch4D_card_eq {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {m : ℕ} (hmN : ∀ ρ : Fin 4, m ≤ N ρ) (x₀ : Site4D N) :
    (dressedCubePatch4D m x₀).card = 4 * m ^ 4 := by
  let emb : (Fin 4 → Fin m) × Fin 4 → Link4D N :=
    fun p ↦ (fun ρ ↦ x₀ ρ + ((p.1 ρ).val : ZMod (N ρ)), p.2)
  have hinj : Function.Injective emb := by
    rintro ⟨v₁, μ₁⟩ ⟨v₂, μ₂⟩ heq
    obtain ⟨hs, hμ⟩ := Prod.ext_iff.mp heq
    subst hμ
    have hv_eq : v₁ = v₂ := by
      funext ρ
      have hρ := congrFun hs ρ
      dsimp only [emb] at hρ
      have hv := congrArg ZMod.val (add_left_cancel hρ)
      rw [ZMod.val_natCast_of_lt ((v₁ ρ).isLt.trans_le (hmN ρ)),
        ZMod.val_natCast_of_lt ((v₂ ρ).isLt.trans_le (hmN ρ))] at hv
      exact Fin.ext hv
    subst hv_eq; rfl
  unfold dressedCubePatch4D
  change (Finset.univ.image emb).card = 4 * m ^ 4
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma patchCombGauge_eq_one_of_not_interior {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ)
    (x₀ : Site4D N) (τ : dressedCubePatch4D m x₀ → G)
    {z : Site4D N} (hz : ¬ IsInteriorPatchSite4D m x₀ z) :
    patchCombGauge m x₀ τ z = 1 := by
  have hnot : ¬ ∃ u : Fin 4 → Fin (m - 1), patchInteriorSiteMap m x₀ u = z :=
    fun hex ↦ hz ((isInteriorPatchSite4D_iff_mem_range hm hm_lt x₀ z).mpr hex)
  unfold patchCombGauge
  simp [hnot]

private lemma patchCombGauge_on_ray {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] {m : ℕ} (hmN : ∀ ρ : Fin 4, m ≤ N ρ)
    (x₀ : Site4D N) (τ : dressedCubePatch4D m x₀ → G)
    (u' : Fin 3 → Fin (m - 1)) {k : ℕ} (hk : k ≤ m - 1) :
    patchCombGauge m x₀ τ (combRaySite m x₀ u' k) =
      combRayProd m x₀ (patchUpdate (fun _ ↦ 1) τ) u' k := by
  rcases k with _ | j
  · have hnot : ¬ ∃ u : Fin 4 → Fin (m - 1),
        patchInteriorSiteMap m x₀ u = combRaySite m x₀ u' 0 := by
      rintro ⟨u, hu⟩
      have h0 := congrFun hu 0
      simp only [patchInteriorSiteMap, combRaySite, Fin.cases_zero, Nat.cast_zero, add_zero] at h0
      have hzero : (((u 0).val + 1 : ℕ) : ZMod (N 0)) = 0 := by
        have h1 : x₀ 0 + (((u 0).val + 1 : ℕ) : ZMod (N 0)) = x₀ 0 + 0 := by simpa using h0
        exact add_left_cancel h1
      have hlt : (u 0).val + 1 < N 0 := by
        have h := (u 0).isLt; have hm0 := hmN 0; omega
      have hv := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    unfold patchCombGauge combRayProd
    simp [hnot]
  · have hj : j < m - 1 := by omega
    let u₀ : Fin 4 → Fin (m - 1) := Fin.cases ⟨j, hj⟩ u'
    have hu₀ : patchInteriorSiteMap m x₀ u₀ = combRaySite m x₀ u' (j + 1) := by
      funext ρ
      refine Fin.cases ?_ (fun i ↦ ?_) ρ <;> simp [u₀, patchInteriorSiteMap, combRaySite]
    have hex : ∃ u : Fin 4 → Fin (m - 1),
        patchInteriorSiteMap m x₀ u = combRaySite m x₀ u' (j + 1) := ⟨u₀, hu₀⟩
    unfold patchCombGauge
    simp only [hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = u₀ :=
      patchInteriorSiteMap_injective hmN x₀ ((Classical.choose_spec hex).trans hu₀.symm)
    rw [hchoose]
    rfl

private lemma combRayProd_succ {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (m : ℕ) (x₀ : Site4D N) (U : Link4D N → G) (u' : Fin 3 → Fin (m - 1)) (k : ℕ) :
    combRayProd m x₀ U u' (k + 1) = combRayProd m x₀ U u' k * U (combRaySite m x₀ u' k, 0) :=
  rfl

private lemma combRayProd_congr_tree {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (m : ℕ) (x₀ : Site4D N) {U₁ U₂ : Link4D N → G}
    (htree : ∀ e ∈ patchCombTree4D m x₀, U₁ e = U₂ e)
    (u' : Fin 3 → Fin (m - 1)) {k : ℕ} (hk : k ≤ m - 1) :
    combRayProd m x₀ U₁ u' k = combRayProd m x₀ U₂ u' k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j < m - 1 := by omega
    have hmem : (combRaySite m x₀ u' j, 0) ∈ patchCombTree4D m x₀ :=
      Finset.mem_image.mpr ⟨(⟨j, hj⟩, u'), Finset.mem_univ _, rfl⟩
    unfold combRayProd
    rw [ih (by omega), htree _ hmem]

/-- **`PCAG1a` (`patchCombTree_card_and_interior_gauge_fixing`).** On any proper cube patch
    `dressedCubePatch4D m x₀` (`2 ≤ m`, `∀ ρ, m < N ρ`):
    1. `IsInteriorPatchSite4D m x₀` has exact cardinality `(m - 1) ^ 4`, matching
       `(patchCombTree4D m x₀).card = (m - 1) ^ 4`, with
       `Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4`.
    2. `patchCombGauge m x₀ τ` equals `1` at every non-interior site and gauges all `(m - 1) ^ 4`
       links of `patchCombTree4D m x₀` simultaneously to `1 : G` for any exterior `ω`.
    3. Every `IsInteriorPatchGaugeInvariant m x₀ g` satisfies `g (patchCombGaugedCfg m x₀ τ) = g τ`,
       and `patchCombGaugedCfg m x₀` is a complete interior gauge-orbit invariant. -/
theorem patchCombTree_card_and_interior_gauge_fixing
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ)
    (x₀ : Site4D N) :
    ((Finset.univ.filter fun z : Site4D N ↦ IsInteriorPatchSite4D m x₀ z).card = (m - 1) ^ 4) ∧
    (patchCombTree4D m x₀ ⊆ dressedCubePatch4D m x₀) ∧
    ((patchCombTree4D m x₀).card = (m - 1) ^ 4) ∧
    (Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4) ∧
    (∀ (τ : dressedCubePatch4D m x₀ → G) (z : Site4D N),
      ¬ IsInteriorPatchSite4D m x₀ z → patchCombGauge m x₀ τ z = 1) ∧
    (∀ (ω : Link4D N → G) (τ : dressedCubePatch4D m x₀ → G)
        (b : dressedCubePatch4D m x₀),
      b.1 ∈ patchCombTree4D m x₀ →
      (gaugeTransform4D (patchCombGauge m x₀ τ) (patchUpdate ω τ)) b.1 = 1 ∧
        patchCombGaugedCfg m x₀ τ b = 1) ∧
    (∀ (τ : dressedCubePatch4D m x₀ → G) {g : (dressedCubePatch4D m x₀ → G) → ℝ},
      IsInteriorPatchGaugeInvariant m x₀ g → g (patchCombGaugedCfg m x₀ τ) = g τ) ∧
    (∀ (γ : Site4D N → G), (∀ z : Site4D N, ¬ IsInteriorPatchSite4D m x₀ z → γ z = 1) →
      ∀ (ω : Link4D N → G) (τ : dressedCubePatch4D m x₀ → G),
        patchCombGaugedCfg m x₀
          (fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1) =
          patchCombGaugedCfg m x₀ τ) := by
  have hmN : ∀ ρ : Fin 4, m ≤ N ρ := fun ρ ↦ (hm_lt ρ).le
  have hcard_int :
      (Finset.univ.filter fun z : Site4D N ↦ IsInteriorPatchSite4D m x₀ z).card = (m - 1) ^ 4 := by
    have hset : (Finset.univ.filter fun z : Site4D N ↦ IsInteriorPatchSite4D m x₀ z) =
        Finset.univ.image (patchInteriorSiteMap m x₀) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact isInteriorPatchSite4D_iff_mem_range hm hm_lt x₀ z
    rw [hset, Finset.card_image_of_injective _ (patchInteriorSiteMap_injective hmN x₀),
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_tree : (patchCombTree4D m x₀).card = (m - 1) ^ 4 := by
    unfold patchCombTree4D
    rw [Finset.card_image_of_injective _ (patchCombLinkMap_injective hmN x₀),
      Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_nt : Fintype.card (PatchNonTreeLinks m x₀) = 4 * m ^ 4 - (m - 1) ^ 4 := by
    let P_tree : dressedCubePatch4D m x₀ → Prop := fun b ↦ b.1 ∈ patchCombTree4D m x₀
    let _ : DecidablePred P_tree := fun b ↦ Finset.decidableMem b.1 (patchCombTree4D m x₀)
    have hsum := Fintype.card_subtype_compl P_tree
    have htree_sub_card : Fintype.card { b : dressedCubePatch4D m x₀ // P_tree b } =
        Fintype.card (patchCombTree4D m x₀) := by
      refine Fintype.card_of_bijective
        (f := fun x : { b // P_tree b } ↦ (⟨x.1.1, x.2⟩ : patchCombTree4D m x₀)) ⟨?_, ?_⟩
      · rintro ⟨⟨e₁, _⟩, _⟩ ⟨⟨e₂, _⟩, _⟩ heq
        have h1 : e₁ = e₂ := congrArg Subtype.val heq
        subst h1; rfl
      · rintro ⟨e, he⟩
        exact ⟨⟨⟨e, patchCombTree_subset hm x₀ he⟩, he⟩, rfl⟩
    change Fintype.card { b : dressedCubePatch4D m x₀ // ¬ P_tree b } = _
    rw [hsum, Fintype.card_coe, dressedCubePatch4D_card_eq hmN x₀,
      htree_sub_card, Fintype.card_coe, hcard_tree]
  have hbdry : ∀ (τ : dressedCubePatch4D m x₀ → G) (z : Site4D N),
      ¬ IsInteriorPatchSite4D m x₀ z → patchCombGauge m x₀ τ z = 1 :=
    fun τ z hz ↦ patchCombGauge_eq_one_of_not_interior hm hm_lt x₀ τ hz
  have htriv : ∀ (ω : Link4D N → G) (τ : dressedCubePatch4D m x₀ → G)
      (b : dressedCubePatch4D m x₀),
      b.1 ∈ patchCombTree4D m x₀ →
      (gaugeTransform4D (patchCombGauge m x₀ τ) (patchUpdate ω τ)) b.1 = 1 := by
    intro ω τ b hb
    obtain ⟨⟨j, u'⟩, _, heq⟩ := Finset.mem_image.mp hb
    have hb_eq : b.1 = (combRaySite m x₀ u' j.val, 0) := heq.symm
    have hpu_ω : patchUpdate ω τ b.1 = τ b := by simp [patchUpdate, b.2]
    have hpu_1 : patchUpdate (fun _ : Link4D N ↦ (1 : G)) τ (combRaySite m x₀ u' j.val, 0) =
        τ b := by
      rw [← hb_eq]
      simp [patchUpdate, b.2]
    unfold gaugeTransform4D
    rw [hpu_ω, hb_eq]
    dsimp only
    rw [shiftSite4D_combRaySite_zero,
      patchCombGauge_on_ray hmN x₀ τ u' (Nat.le_of_lt j.isLt),
      patchCombGauge_on_ray hmN x₀ τ u' j.isLt, combRayProd_succ, hpu_1]
    group
  refine ⟨hcard_int, patchCombTree_subset hm x₀, hcard_tree, hcard_nt, hbdry,
    fun ω τ b hb ↦ ⟨htriv ω τ b hb, htriv (fun _ ↦ 1) τ b hb⟩,
    fun τ {g} hg ↦ hg (patchCombGauge m x₀ τ) (hbdry τ) (fun _ ↦ 1) τ, ?_⟩
  intro γ hγ ω τ
  let τ' : dressedCubePatch4D m x₀ → G := fun b ↦ (gaugeTransform4D γ (patchUpdate ω τ)) b.1
  have hray_γ : ∀ (u' : Fin 3 → Fin (m - 1)) (k : ℕ), k ≤ m - 1 →
      combRayProd m x₀ (patchUpdate (fun _ ↦ 1) τ') u' k =
        combRayProd m x₀ (patchUpdate (fun _ ↦ 1) τ) u' k *
          (γ (combRaySite m x₀ u' k))⁻¹ := by
    intro u' k hk
    induction k with
    | zero =>
      have hnot0 : ¬ IsInteriorPatchSite4D m x₀ (combRaySite m x₀ u' 0) := by
        intro hint
        obtain ⟨u, hu⟩ := (isInteriorPatchSite4D_iff_mem_range hm hm_lt x₀ _).mp hint
        have h0 := congrFun hu 0
        simp only [patchInteriorSiteMap, combRaySite, Fin.cases_zero, Nat.cast_zero, add_zero] at h0
        have hzero : (((u 0).val + 1 : ℕ) : ZMod (N 0)) = 0 := by
          have h1 : x₀ 0 + (((u 0).val + 1 : ℕ) : ZMod (N 0)) = x₀ 0 + 0 := by simpa using h0
          exact add_left_cancel h1
        have hlt : (u 0).val + 1 < N 0 := by
          have h := (u 0).isLt; have hm0 := hmN 0; omega
        have hv := congrArg ZMod.val hzero
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        omega
      simp [combRayProd, hγ _ hnot0]
    | succ j ih =>
      have hj : j < m - 1 := by omega
      have hmem_patch : (combRaySite m x₀ u' j, 0) ∈ dressedCubePatch4D m x₀ :=
        patchCombLinkMap_mem_patch hm x₀ (⟨j, hj⟩, u')
      unfold combRayProd
      rw [ih (by omega)]
      simp only [patchUpdate, hmem_patch, ↓reduceDIte, τ']
      unfold gaugeTransform4D
      simp only [patchUpdate, hmem_patch, ↓reduceDIte, shiftSite4D_combRaySite_zero]
      group
  have hgauge_rel : ∀ z : Site4D N,
      patchCombGauge m x₀ τ' z = patchCombGauge m x₀ τ z * (γ z)⁻¹ := by
    intro z
    by_cases hint : IsInteriorPatchSite4D m x₀ z
    · obtain ⟨u, rfl⟩ := (isInteriorPatchSite4D_iff_mem_range hm hm_lt x₀ z).mp hint
      have heq_ray : patchInteriorSiteMap m x₀ u =
          combRaySite m x₀ (fun i ↦ u i.succ) ((u 0).val + 1) := by
        funext ρ
        refine Fin.cases ?_ (fun i ↦ ?_) ρ <;> simp [patchInteriorSiteMap, combRaySite]
      have hk_le : (u 0).val + 1 ≤ m - 1 := (u 0).isLt
      rw [heq_ray, patchCombGauge_on_ray hmN x₀ τ', patchCombGauge_on_ray hmN x₀ τ,
        hray_γ _ _ hk_le]
      · exact hk_le
      · exact hk_le
    · rw [hbdry τ' z hint, hbdry τ z hint, hγ z hint, inv_one, mul_one]
  funext b
  change patchCombGauge m x₀ τ' b.1.1 * patchUpdate (fun _ ↦ 1) τ' b.1 *
      (patchCombGauge m x₀ τ' (shiftSite4D b.1.1 b.1.2))⁻¹ =
    patchCombGauge m x₀ τ b.1.1 * patchUpdate (fun _ ↦ 1) τ b.1 *
      (patchCombGauge m x₀ τ (shiftSite4D b.1.1 b.1.2))⁻¹
  have hmid : patchUpdate (fun _ : Link4D N ↦ (1 : G)) τ' b.1 =
      γ b.1.1 * τ b * (γ (shiftSite4D b.1.1 b.1.2))⁻¹ := by
    simp only [patchUpdate, b.2, ↓reduceDIte]
    dsimp only [τ']
    unfold gaugeTransform4D
    simp only [patchUpdate, b.2, ↓reduceDIte]
  have hrhs : patchUpdate (fun _ : Link4D N ↦ (1 : G)) τ b.1 = τ b := by
    simp only [patchUpdate, b.2, ↓reduceDIte]
  rw [hmid, hrhs, hgauge_rel b.1.1, hgauge_rel (shiftSite4D b.1.1 b.1.2)]
  group

private lemma measurable_extendPatchNonTree {N : Fin 4 → ℕ} {G : Type*} [One G]
    [MeasurableSpace G] (m : ℕ) (x₀ : Site4D N) :
    Measurable (extendPatchNonTree (G := G) m x₀) := by
  rw [measurable_pi_iff]
  intro b
  unfold extendPatchNonTree
  by_cases hb : b.1 ∈ patchCombTree4D m x₀
  · simp only [hb, ↓reduceDIte]
    exact measurable_const
  · simp only [hb, ↓reduceDIte]
    exact measurable_pi_apply (⟨b, hb⟩ : PatchNonTreeLinks m x₀)

/-- Exact product-Haar integral identity (`det = 1`) reducing `dressedCubePatch4D m x₀ → G` to
    `PatchNonTreeLinks m x₀ → G` on any `IsInteriorPatchGaugeInvariant` bounded observable. -/
private lemma integral_conf_eq_nonTree_of_interiorPatchGaugeInvariant
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ) (x₀ : Site4D N)
    {F : (dressedCubePatch4D m x₀ → G) → ℝ} {KF : ℝ}
    (hF : Measure.Obs F KF) (hF_gi : IsInteriorPatchGaugeInvariant m x₀ F) :
    ∫ τ : dressedCubePatch4D m x₀ → G, F τ ∂(Measure.conf (probHaar G)) =
      ∫ σ : PatchNonTreeLinks m x₀ → G,
        F (extendPatchNonTree m x₀ σ) ∂(Measure.conf (probHaar G)) := by
  let B := dressedCubePatch4D m x₀
  let P : B → Prop := fun b ↦ b.1 ∈ patchCombTree4D m x₀
  let _ : DecidablePred P := fun b ↦ Finset.decidableMem b.1 (patchCombTree4D m x₀)
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B ↦ G) P
  have hme_symm : ∀ (p : (Subtype P → G) × (PatchNonTreeLinks m x₀ → G)) (b : B),
      me.symm p b = if h : b.1 ∈ patchCombTree4D m x₀ then p.1 ⟨b, h⟩ else p.2 ⟨b, h⟩ :=
    fun _ _ ↦ rfl
  let μT : Measure (Subtype P → G) :=
    @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
  let μNT : Measure (PatchNonTreeLinks m x₀ → G) := Measure.conf (probHaar G)
  have _ : IsProbabilityMeasure μT :=
    @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G)
      (Subtype.fintype P) _ (fun _ ↦ probHaar G) _
  have hμNT_eq : (@Measure.pi (Subtype (fun b : B ↦ ¬ P b)) (fun _ ↦ G)
      (Subtype.fintype (fun b : B ↦ ¬ P b)) _ (fun _ ↦ probHaar G)) = μNT := rfl
  have hmp : MeasurePreserving me.symm (μT.prod μNT) (Measure.conf (probHaar G)) := by
    rw [← hμNT_eq]
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : B ↦ probHaar G) P).symm
  have hintF : Integrable F (Measure.conf (probHaar G)) :=
    MeasureTheory.Integrable.of_bound hF.meas.aestronglyMeasurable KF
      (Eventually.of_forall fun τ ↦ by rw [Real.norm_eq_abs]; exact hF.bd τ)
  have hint_prod : Integrable (fun p : (Subtype P → G) × (PatchNonTreeLinks m x₀ → G) ↦
      F (me.symm p)) (μT.prod μNT) := by
    change Integrable (F ∘ me.symm) (μT.prod μNT)
    rw [← me.symm.measurableEmbedding.integrable_map_iff, hmp.map_eq]
    exact hintF
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ τT : Subtype P → G,
      (∫ σ : PatchNonTreeLinks m x₀ → G, F (me.symm (τT, σ)) ∂μNT) =
        ∫ σ : PatchNonTreeLinks m x₀ → G, F (extendPatchNonTree m x₀ σ) ∂μNT := by
    intro τT
    let τ_base : B → G := me.symm (τT, fun _ ↦ 1)
    let γ : Site4D N → G := patchCombGauge m x₀ τ_base
    have hγ_bdry : ∀ z : Site4D N, ¬ IsInteriorPatchSite4D m x₀ z → γ z = 1 :=
      (patchCombTree_card_and_interior_gauge_fixing (G := G) hm hm_lt x₀).2.2.2.2.1 τ_base
    have hγ_eq : ∀ σ : PatchNonTreeLinks m x₀ → G, patchCombGauge m x₀ (me.symm (τT, σ)) = γ := by
      intro σ
      funext z
      change patchCombGauge m x₀ (me.symm (τT, σ)) z = patchCombGauge m x₀ τ_base z
      unfold patchCombGauge
      by_cases hz : ∃ u : Fin 4 → Fin (m - 1), patchInteriorSiteMap m x₀ u = z
      · simp only [hz, ↓reduceDIte]
        set u := Classical.choose hz
        refine combRayProd_congr_tree m x₀ (fun e he ↦ ?_)
          (fun i ↦ u i.succ) (u 0).isLt
        have he_B : e ∈ dressedCubePatch4D m x₀ := patchCombTree_subset hm x₀ he
        simp only [patchUpdate, he_B, ↓reduceDIte]
        dsimp only [τ_base]
        rw [hme_symm, hme_symm]
        simp only [he, ↓reduceDIte]
      · simp only [hz, ↓reduceDIte]
    let mulEq : PatchNonTreeLinks m x₀ → (G ≃ᵐ G) := fun q ↦
      (MeasurableEquiv.mulLeft (γ q.1.1.1)).trans
        (MeasurableEquiv.mulRight (γ (shiftSite4D q.1.1.1 q.1.1.2))⁻¹)
    have hmp_coord : ∀ q : PatchNonTreeLinks m x₀,
        MeasurePreserving (mulEq q) (probHaar G) (probHaar G) := fun q ↦
      (MeasureTheory.measurePreserving_mul_right (probHaar G) _).comp
        (MeasureTheory.measurePreserving_mul_left (probHaar G) _)
    let Φ_γ : (PatchNonTreeLinks m x₀ → G) ≃ᵐ (PatchNonTreeLinks m x₀ → G) :=
      MeasurableEquiv.piCongrRight mulEq
    have hmp_NT : MeasurePreserving Φ_γ μNT μNT :=
      MeasureTheory.measurePreserving_pi _ _ hmp_coord
    have hpt_F : ∀ σ : PatchNonTreeLinks m x₀ → G,
        F (me.symm (τT, σ)) = F (extendPatchNonTree m x₀ (Φ_γ σ)) := by
      intro σ
      have hgi := (hF_gi γ hγ_bdry (fun _ ↦ 1) (me.symm (τT, σ))).symm
      rw [hgi]
      congr 1
      funext b
      by_cases hb : b.1 ∈ patchCombTree4D m x₀
      · have htr := ((patchCombTree_card_and_interior_gauge_fixing
            (G := G) hm hm_lt x₀).2.2.2.2.2.1 (fun _ ↦ 1) (me.symm (τT, σ)) b hb).1
        rw [hγ_eq σ] at htr
        simp [extendPatchNonTree, hb, htr]
      · simp only [gaugeTransform4D, patchUpdate, b.2, extendPatchNonTree, hb, ↓reduceDIte]
        rw [hme_symm]
        simp only [hb, ↓reduceDIte]
        rfl
    simp_rw [hpt_F]
    exact hmp_NT.integral_comp' (fun η ↦ F (extendPatchNonTree m x₀ η))
  simp_rw [hinner]
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rfl

/-- **`PCAG1b` (`patchCombGauge_haar_jacobian_one_gibbsVar`).** Exact Haar product Jacobian `1`
    (`det = 1`, zero Faddeev–Popov ghost) on `cutMidSlabBoltzmann4D`: for every proper patch
    `dressedCubePatch4D m x₀` (`2 ≤ m`, `∀ ρ, m < N ρ`), conjugation-invariant `s`, exterior `ω`,
    and bounded `IsInteriorPatchGaugeInvariant m x₀ g`, both `Measure.gibbs` and `gibbsVar` on
    `dressedCubePatch4D m x₀ → G` equal the comb-gauged expectations on `PatchNonTreeLinks m x₀ → G`
    with all `(m - 1) ^ 4` comb-tree links clamped to `1 : G`. -/
theorem patchCombGauge_haar_jacobian_one_gibbsVar
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {m : ℕ} (hm : 2 ≤ m) (hm_lt : ∀ ρ : Fin 4, m < N ρ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ₀ u₀ : ℝ) (x₀ : Site4D N) (ω : Link4D N → G)
    {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ}
    (hg : Measure.Obs g Kg) (hg_gi : IsInteriorPatchGaugeInvariant m x₀ g) :
    Measure.gibbs (probHaar G)
        (fun τ : dressedCubePatch4D m x₀ → G ↦
          cutMidSlabBoltzmann4D (N := N) L s β τ₀ u₀ (patchUpdate ω τ)) g =
      Measure.gibbs (probHaar G)
        (fun σ : PatchNonTreeLinks m x₀ → G ↦
          cutMidSlabBoltzmann4D (N := N) L s β τ₀ u₀
            (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ)) ∧
    gibbsVar (probHaar G)
        (fun τ : dressedCubePatch4D m x₀ → G ↦
          cutMidSlabBoltzmann4D (N := N) L s β τ₀ u₀ (patchUpdate ω τ)) g =
      gibbsVar (probHaar G)
        (fun σ : PatchNonTreeLinks m x₀ → G ↦
          cutMidSlabBoltzmann4D (N := N) L s β τ₀ u₀
            (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ)) := by
  set W := cutMidSlabBoltzmann4D (N := N) L s β τ₀ u₀
  have hW_gi : IsGaugeInvariantObs W := by
    intro γ U
    unfold W cutMidSlabBoltzmann4D
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  have hWp_gi : IsInteriorPatchGaugeInvariant m x₀
      (fun τ : dressedCubePatch4D m x₀ → G ↦ W (patchUpdate ω τ)) :=
    isInteriorPatchGaugeInvariant_patchUpdate_of_global m x₀ hW_gi ω
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set C_max : ℝ := (|τ₀ * β| + |u₀ * β| + |β|) * b * (Fintype.card (Plaquette4D N) : ℝ)
  have hW_cont : Continuous W := by
    unfold W cutMidSlabBoltzmann4D
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hW_bd : ∀ U : Link4D N → G, |W U| ≤ Real.exp C_max := by
    intro U
    dsimp only [W]
    unfold cutMidSlabBoltzmann4D
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hterm : ∀ p : Plaquette4D N,
        |cutMidPlaqCoupling L β τ₀ u₀ p * s (plaquetteHolonomy4D U p)| ≤
          (|τ₀ * β| + |u₀ * β| + |β|) * b := by
      intro p
      rw [abs_mul]
      have hc : |cutMidPlaqCoupling L β τ₀ u₀ p| ≤ |τ₀ * β| + |u₀ * β| + |β| := by
        unfold cutMidPlaqCoupling
        split_ifs
        · linarith [abs_nonneg (u₀ * β), abs_nonneg β]
        · linarith [abs_nonneg (τ₀ * β), abs_nonneg β]
        · linarith [abs_nonneg (τ₀ * β), abs_nonneg (u₀ * β)]
      exact mul_le_mul hc (hb _) (abs_nonneg _) (by positivity)
    calc ∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ₀ u₀ p * s (plaquetteHolonomy4D U p)
        ≤ |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ₀ u₀ p * s (plaquetteHolonomy4D U p)| :=
          le_abs_self _
      _ ≤ ∑ _p : Plaquette4D N, ((|τ₀ * β| + |u₀ * β| + |β|) * b) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hterm p)
      _ = C_max := by dsimp [C_max]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hpu_meas : Measurable (fun τ : dressedCubePatch4D m x₀ → G ↦ patchUpdate ω τ) := by
    rw [measurable_pi_iff]
    intro e
    unfold patchUpdate
    by_cases he : e ∈ dressedCubePatch4D m x₀
    · simp only [he, ↓reduceDIte]
      exact measurable_pi_apply (⟨e, he⟩ : dressedCubePatch4D m x₀)
    · simp only [he, ↓reduceDIte]; exact measurable_const
  have hWp_obs : Measure.Obs (fun τ ↦ W (patchUpdate ω τ)) (Real.exp C_max) :=
    ⟨hW_cont.measurable.comp hpu_meas, fun τ ↦ hW_bd _⟩
  have hZ : ∫ τ : dressedCubePatch4D m x₀ → G,
      W (patchUpdate ω τ) ∂(Measure.conf (probHaar G)) =
      ∫ σ : PatchNonTreeLinks m x₀ → G,
        W (patchUpdate ω (extendPatchNonTree m x₀ σ)) ∂(Measure.conf (probHaar G)) :=
    integral_conf_eq_nonTree_of_interiorPatchGaugeInvariant hm hm_lt x₀ hWp_obs hWp_gi
  have hmean : Measure.gibbs (probHaar G) (fun τ ↦ W (patchUpdate ω τ)) g =
      Measure.gibbs (probHaar G)
        (fun σ ↦ W (patchUpdate ω (extendPatchNonTree m x₀ σ)))
        (fun σ ↦ g (extendPatchNonTree m x₀ σ)) := by
    unfold Measure.gibbs
    rw [← hZ]
    congr 1
    exact integral_conf_eq_nonTree_of_interiorPatchGaugeInvariant hm hm_lt x₀
      (obs_mul hWp_obs hg)
      (fun γ hγ ω' τ ↦ by rw [hWp_gi γ hγ ω' τ, hg_gi γ hγ ω' τ])
  refine ⟨hmean, ?_⟩
  unfold gibbsVar
  rw [hmean]
  set c := Measure.gibbs (probHaar G)
    (fun σ ↦ W (patchUpdate ω (extendPatchNonTree m x₀ σ)))
    (fun σ ↦ g (extendPatchNonTree m x₀ σ))
  unfold Measure.gibbs
  rw [← hZ]
  congr 1
  have hsq_obs : Measure.Obs (fun τ ↦ (g τ - c) ^ 2) ((Kg + |c|) * (Kg + |c|)) :=
    obs_sq (obs_sub hg (obs_const c))
  exact integral_conf_eq_nonTree_of_interiorPatchGaugeInvariant hm hm_lt x₀
    (obs_mul hWp_obs hsq_obs)
    (fun γ hγ ω' τ ↦ by
      have h1 : W (patchUpdate ω (fun b ↦ gaugeTransform4D γ (patchUpdate ω' τ) b.1)) =
          W (patchUpdate ω τ) := hWp_gi γ hγ ω' τ
      have h2 : g (fun b ↦ gaugeTransform4D γ (patchUpdate ω' τ) b.1) = g τ := hg_gi γ hγ ω' τ
      dsimp only
      rw [h1, h2])

/-- **`PCAG1` (`patchHolleyStroockGap`).** Explicit `N, L`-independent Holley–Stroock / Efron–Stein
    patch Poincaré constant `exp(-96 * b * |β| * m ^ 4) > 0` on `dressedCubePatch4D m x₀`. -/
def patchHolleyStroockGap (b β : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-96 * b * |β| * (m : ℝ) ^ 4)

private lemma gibbsVar_le_crude_dirichlet_pcag
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {mW MW : ℝ} (hW : Measure.Weight W mW MW)
    {g : (S → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    gibbsVar μ W g ≤ (MW / mW) ^ 2 * heatBathDirichlet μ W g := by
  let W₀ : (S → G) → ℝ := fun _ ↦ 1
  have hW₀ : Measure.Weight W₀ 1 1 :=
    ⟨measurable_const, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hm_pos : 0 < mW := hW.mpos
  have hm_le_M : mW ≤ MW :=
    (hW.lo (fun _ ↦ Classical.arbitrary G)).trans (hW.hi (fun _ ↦ Classical.arbitrary G))
  have hM_pos : 0 < MW := lt_of_lt_of_le hm_pos hm_le_M
  have hZ₀ : ∫ ω, W₀ ω ∂(Measure.conf μ) = 1 := by
    dsimp [W₀]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hZW_lo : mW ≤ ∫ ω, W ω ∂(Measure.conf μ) := by
    have h := MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (μ := Measure.conf μ) mW)
      (Measure.integrable_W (μ := μ) hW) hW.lo
    simpa only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using h
  have hZW_hi : ∫ ω, W ω ∂(Measure.conf μ) ≤ MW := by
    have h := MeasureTheory.integral_mono
      (Measure.integrable_W (μ := μ) hW)
      (MeasureTheory.integrable_const (μ := Measure.conf μ) MW) hW.hi
    simpa only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using h
  have hZW_pos : 0 < ∫ ω, W ω ∂(Measure.conf μ) := lt_of_lt_of_le hm_pos hZW_lo
  have hW_le_W₀ : ∀ {φ : (S → G) → ℝ} {Kφ : ℝ}, Measure.Obs φ Kφ → (∀ ω, 0 ≤ φ ω) →
      Measure.gibbs μ W φ ≤ (MW / mW) * Measure.gibbs μ W₀ φ := by
    intro φ Kφ hφ hφ_nn
    unfold Measure.gibbs
    rw [hZ₀, div_one]
    have hint_nn : 0 ≤ ∫ ω, W ω * φ ω ∂(Measure.conf μ) :=
      MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg (hW.pos ω).le (hφ_nn ω)
    have hint_le : ∫ ω, W ω * φ ω ∂(Measure.conf μ) ≤
        MW * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (Measure.integrable_W_mul hW hφ)
        ((Measure.integrable_W_mul hW₀ hφ).const_mul MW) fun ω ↦ ?_
      dsimp [W₀]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hW.hi ω) (hφ_nn ω)
    calc (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / ∫ ω, W ω ∂(Measure.conf μ)
        ≤ (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / mW :=
          div_le_div_of_nonneg_left hint_nn hm_pos hZW_lo
      _ ≤ (MW * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ)) / mW :=
          div_le_div_of_nonneg_right hint_le hm_pos.le
      _ = (MW / mW) * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) := by ring
  have hW₀_le_W : ∀ {φ : (S → G) → ℝ} {Kφ : ℝ}, Measure.Obs φ Kφ → (∀ ω, 0 ≤ φ ω) →
      Measure.gibbs μ W₀ φ ≤ (MW / mW) * Measure.gibbs μ W φ := by
    intro φ Kφ hφ hφ_nn
    unfold Measure.gibbs
    rw [hZ₀, div_one]
    have hint_nn : 0 ≤ ∫ ω, W ω * φ ω ∂(Measure.conf μ) :=
      MeasureTheory.integral_nonneg fun ω ↦ mul_nonneg (hW.pos ω).le (hφ_nn ω)
    have hint_lo : mW * ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤
        ∫ ω, W ω * φ ω ∂(Measure.conf μ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono ((Measure.integrable_W_mul hW₀ hφ).const_mul mW)
        (Measure.integrable_W_mul hW hφ) fun ω ↦ ?_
      dsimp [W₀]
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hW.lo ω) (hφ_nn ω)
    have hdiv_M : (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / MW ≤
        (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / ∫ ω, W ω ∂(Measure.conf μ) :=
      div_le_div_of_nonneg_left hint_nn hZW_pos hZW_hi
    have h1 : ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤ (MW / mW) *
        ((∫ ω, W ω * φ ω ∂(Measure.conf μ)) / MW) := by
      have hm : ∫ ω, W₀ ω * φ ω ∂(Measure.conf μ) ≤
          (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / mW :=
        (le_div_iff₀ hm_pos).mpr (by linarith [hint_lo])
      have heq : (∫ ω, W ω * φ ω ∂(Measure.conf μ)) / mW =
          (MW / mW) * ((∫ ω, W ω * φ ω ∂(Measure.conf μ)) / MW) := by
        field_simp [hM_pos.ne', hm_pos.ne']
      rwa [heq] at hm
    exact h1.trans (mul_le_mul_of_nonneg_left hdiv_M (div_nonneg hM_pos.le hm_pos.le))
  set c₀ := Measure.gibbs μ W₀ g
  set cW := Measure.gibbs μ W g
  let uW : (S → G) → ℝ := fun ω ↦ g ω - cW
  let u₀ : (S → G) → ℝ := fun ω ↦ g ω - c₀
  have huW : Measure.Obs uW (Kg + |cW|) := obs_sub hg (obs_const cW)
  have hu₀ : Measure.Obs u₀ (Kg + |c₀|) := obs_sub hg (obs_const c₀)
  have huW_mean : Measure.gibbs μ W uW = 0 := by
    change Measure.gibbs μ W (fun ω ↦ g ω - cW) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hg (obs_const cW), gibbs_const μ hW cW, sub_self]
  have hvar_W_le : gibbsVar μ W g ≤ (MW / mW) * gibbsVar μ W₀ g := by
    have hdecomp : (fun ω ↦ (u₀ ω) ^ 2) =
        fun ω ↦ (uW ω) ^ 2 + (2 * (cW - c₀) * uW ω + (cW - c₀) ^ 2) := by
      funext ω; dsimp [u₀, uW]; ring
    have heq := congrArg (Measure.gibbs μ W) hdecomp
    rw [gibbs_add hW (obs_sq huW)
        (obs_add (obs_smul (2 * (cW - c₀)) huW) (obs_const ((cW - c₀) ^ 2))),
      gibbs_add hW (obs_smul (2 * (cW - c₀)) huW) (obs_const ((cW - c₀) ^ 2)),
      gibbs_smul (2 * (cW - c₀)) W uW, huW_mean, mul_zero, zero_add,
      gibbs_const μ hW ((cW - c₀) ^ 2)] at heq
    have h1 : gibbsVar μ W g ≤ Measure.gibbs μ W (fun ω ↦ (u₀ ω) ^ 2) := by
      change Measure.gibbs μ W (fun ω ↦ (uW ω) ^ 2) ≤ _
      linarith [heq, sq_nonneg (cW - c₀)]
    exact h1.trans (hW_le_W₀ (obs_sq hu₀) (fun _ ↦ sq_nonneg _))
  have hW₀_int : Measure.Interdep μ W₀ (fun _ _ ↦ 0) := by
    intro s t _ ω x
    have hc : Measure.cond μ W₀ s (Function.update ω t x) = Measure.cond μ W₀ s ω := rfl
    rw [hc, Measure.tv_self]
  have hpoinc₀ : gibbsVar μ W₀ g ≤ heatBathDirichlet μ W₀ g := by
    have h := heatBathDirichlet_ge_of_interdep μ hW₀ (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) hW₀_int
      le_rfl zero_le_one (fun _ ↦ by simp) hg
    linarith
  have hdir_le : heatBathDirichlet μ W₀ g ≤ (MW / mW) * heatBathDirichlet μ W g := by
    unfold heatBathDirichlet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    let d₀ : (S → G) → ℝ := gibbsFluctProj μ W₀ s g
    let ψ : (S → G) → ℝ := fun ω ↦ Measure.condExp μ W₀ s g ω - Measure.condExp μ W s g ω
    have hd₀ : Measure.Obs d₀ (Kg + Kg) :=
      obs_sub hg (Measure.condExp_obs (μ := μ) hW₀ s hg)
    have hψ : Measure.Obs ψ (Kg + Kg) :=
      obs_sub (Measure.condExp_obs (μ := μ) hW₀ s hg) (Measure.condExp_obs (μ := μ) hW s hg)
    have hψ_inv : ∀ ω, Measure.condExp μ W₀ s ψ ω = ψ ω := by
      intro ω
      unfold Measure.condExp
      have hupd : ∀ x : G, ψ (Function.update ω s x) = ψ ω := fun x ↦ by
        dsimp [ψ]
        rw [Measure.condExp_update, Measure.condExp_update]
      simp_rw [hupd]
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW₀ s ω, one_mul]
    have horth : Measure.gibbs μ W₀ (fun ω ↦ d₀ ω * ψ ω) = 0 := by
      have hmul : (fun ω ↦ d₀ ω * ψ ω) =
          fun ω ↦ g ω * ψ ω - Measure.condExp μ W₀ s g ω * ψ ω := by
        funext ω; dsimp [d₀, gibbsFluctProj]; ring
      rw [hmul, Measure.gibbs_sub (μ := μ) hW₀ (obs_mul hg hψ)
        (obs_mul (Measure.condExp_obs (μ := μ) hW₀ s hg) hψ)]
      have hcs := (gibbs_condExp_mul_eq μ hW₀ s hg hψ).2
      simp_rw [hψ_inv] at hcs
      linarith
    have hsq_split : Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) =
        Measure.gibbs μ W₀ (fun ω ↦ (d₀ ω) ^ 2) +
          Measure.gibbs μ W₀ (fun ω ↦ (ψ ω) ^ 2) := by
      have hpt : (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) =
          fun ω ↦ (d₀ ω) ^ 2 + (2 * (d₀ ω * ψ ω) + (ψ ω) ^ 2) := by
        funext ω; dsimp [d₀, ψ, gibbsFluctProj]; ring
      rw [hpt, gibbs_add hW₀ (obs_sq hd₀) (obs_add (obs_smul 2 (obs_mul hd₀ hψ)) (obs_sq hψ)),
        gibbs_add hW₀ (obs_smul 2 (obs_mul hd₀ hψ)) (obs_sq hψ),
        gibbs_smul 2 W₀ _, horth, mul_zero, zero_add]
    have hψ2_nn : 0 ≤ Measure.gibbs μ W₀ (fun ω ↦ (ψ ω) ^ 2) :=
      gibbs_nonneg hW₀ (obs_sq hψ) (fun _ ↦ sq_nonneg _)
    have hd₀_le : Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W₀ s g ω) ^ 2) ≤
        Measure.gibbs μ W₀ (fun ω ↦ (g ω - Measure.condExp μ W s g ω) ^ 2) := by
      change Measure.gibbs μ W₀ (fun ω ↦ (d₀ ω) ^ 2) ≤ _
      linarith [hsq_split, hψ2_nn]
    exact hd₀_le.trans
      (hW₀_le_W (obs_sq (obs_sub hg (Measure.condExp_obs (μ := μ) hW s hg)))
        (fun _ ↦ sq_nonneg _))
  have hratio_nn : 0 ≤ MW / mW := div_nonneg hM_pos.le hm_pos.le
  calc gibbsVar μ W g
      ≤ (MW / mW) * gibbsVar μ W₀ g := hvar_W_le
    _ ≤ (MW / mW) * heatBathDirichlet μ W₀ g := mul_le_mul_of_nonneg_left hpoinc₀ hratio_nn
    _ ≤ (MW / mW) * ((MW / mW) * heatBathDirichlet μ W g) :=
        mul_le_mul_of_nonneg_left hdir_le hratio_nn
    _ = (MW / mW) ^ 2 * heatBathDirichlet μ W g := by ring

/-- **`PCAG1c` (`cutMidSlab_patch_holleyStroock_gap_pos_unconditional`).** Unconditional
    (`0` open hypotheses!) `N, L`-independent strictly positive finite-volume patch Poincaré
    inequality on `cutMidSlabBoltzmann4D`: cancelling all exterior plaquettes disjoint from
    `dressedCubePatch4D m x₀` (`≤ 24 * m ^ 4` touching plaquettes) yields
    `patchHolleyStroockGap b β m * gibbsVar ≤ heatBathDirichlet` for every `1 ≤ m`, `2 ≤ N μ`,
    `τ, u ∈ [-1, 1]`, and `β : ℝ`. -/
theorem cutMidSlab_patch_holleyStroock_gap_pos_unconditional
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β : ℝ) {τ u : ℝ} (hτ : |τ| ≤ 1) (hu : |u| ≤ 1)
    {m : ℕ} (hm1 : 1 ≤ m) (x₀ : Site4D N) (ω : Link4D N → G)
    {g : (dressedCubePatch4D m x₀ → G) → ℝ} {Kg : ℝ} (hg : Measure.Obs g Kg) :
    0 < patchHolleyStroockGap b β m ∧
    patchHolleyStroockGap b β m *
        gibbsVar (probHaar G)
          (fun σ : dressedCubePatch4D m x₀ → G ↦
            cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g ≤
      heatBathDirichlet (probHaar G)
        (fun σ : dressedCubePatch4D m x₀ → G ↦
          cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g := by
  classical
  refine ⟨Real.exp_pos _, ?_⟩
  have hmem0 : (x₀, (0 : Fin 4)) ∈ dressedCubePatch4D m x₀ :=
    Finset.mem_image.mpr
      ⟨(fun _ ↦ ⟨0, hm1⟩, 0), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ by simp) rfl⟩
  let _ : Nonempty (dressedCubePatch4D m x₀) := ⟨⟨(x₀, 0), hmem0⟩⟩
  let B := dressedCubePatch4D m x₀
  let P_touch : Finset (Plaquette4D N) := B.biUnion (linkStaplePlaquettes N)
  let P_ext : Finset (Plaquette4D N) := Finset.univ.filter fun p ↦ p ∉ P_touch
  have hcard_B : B.card ≤ 4 * m ^ 4 := by
    calc B.card
        ≤ (Finset.univ : Finset ((Fin 4 → Fin m) × Fin 4)).card := Finset.card_image_le
      _ = 4 * m ^ 4 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          ring
  have hcard_touch : P_touch.card ≤ 24 * m ^ 4 := by
    calc P_touch.card
        ≤ ∑ e ∈ B, (linkStaplePlaquettes N e).card := Finset.card_biUnion_le
      _ = ∑ _e ∈ B, 6 := Finset.sum_congr rfl fun e _ ↦ card_linkStaplePlaquettes hN2 e
      _ = B.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * m ^ 4) * 6 := Nat.mul_le_mul_right 6 hcard_B
      _ = 24 * m ^ 4 := by ring
  let term : Plaquette4D N → (Link4D N → G) → ℝ :=
    fun p U ↦ cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)
  let W_touch : (B → G) → ℝ :=
    fun σ ↦ Real.exp (∑ p ∈ P_touch, term p (patchUpdate ω σ))
  let c_ext : ℝ := Real.exp (∑ p ∈ P_ext, term p ω)
  have hc_pos : 0 < c_ext := Real.exp_pos _
  have hfact : ∀ σ : B → G,
      cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ) = c_ext * W_touch σ := by
    intro σ
    dsimp only [c_ext, W_touch, P_ext]
    unfold cutMidSlabBoltzmann4D
    rw [← Real.exp_add]
    congr 1
    have hp := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Plaquette4D N ↦ p ∉ P_touch)
      (f := fun p ↦ term p (patchUpdate ω σ))).symm
    have hext_eq : (∑ p ∈ Finset.univ.filter (fun p ↦ p ∉ P_touch),
        term p (patchUpdate ω σ)) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ p ∉ P_touch), term p ω := by
      refine Finset.sum_congr rfl fun p hp_not ↦ ?_
      have hnot_mem : p ∉ P_touch := (Finset.mem_filter.mp hp_not).2
      have hdisj : ∀ e ∈ plaqBoundary p, e ∉ B := by
        intro e he_pb he_B
        exact hnot_mem (Finset.mem_biUnion.mpr
          ⟨e, he_B, (mem_linkStaplePlaquettes_iff e p).mpr he_pb⟩)
      dsimp only [term]
      congr 2
      rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      have hb1 : ((x, μ) : Link4D N) ∉ B := hdisj (x, μ) (by simp [plaqBoundary])
      have hb2 : ((shiftSite4D x μ, ν) : Link4D N) ∉ B :=
        hdisj (shiftSite4D x μ, ν) (by simp [plaqBoundary])
      have hb3 : ((shiftSite4D x ν, μ) : Link4D N) ∉ B :=
        hdisj (shiftSite4D x ν, μ) (by simp [plaqBoundary])
      have hb4 : ((x, ν) : Link4D N) ∉ B := hdisj (x, ν) (by simp [plaqBoundary])
      unfold plaquetteHolonomy4D
      simp [patchUpdate, hb1, hb2, hb3, hb4]
    have htouch_eq : (Finset.univ.filter fun p : Plaquette4D N ↦ ¬ p ∉ P_touch) = P_touch := by
      ext p
      simp
    rw [hp, hext_eq, htouch_eq]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set E : ℝ := 24 * b * |β| * (m : ℝ) ^ 4
  have hpu_cont : Continuous (fun σ : B → G ↦ patchUpdate ω σ) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchUpdate
    by_cases he : e ∈ B
    · simp only [he, ↓reduceDIte]; exact continuous_apply (⟨e, he⟩ : B)
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hWt_cont : Continuous W_touch := by
    dsimp only [W_touch, term]
    refine Real.continuous_exp.comp (continuous_finsetSum P_touch fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp ((continuous_plaquetteHolonomy4D G p).comp hpu_cont))
  have hWt_bd : ∀ σ : B → G, |∑ p ∈ P_touch, term p (patchUpdate ω σ)| ≤ E := by
    intro σ
    have hterm : ∀ p ∈ P_touch, |term p (patchUpdate ω σ)| ≤ b * |β| := by
      intro p _
      dsimp only [term]
      rw [abs_mul]
      have hc : |cutMidPlaqCoupling L β τ u p| ≤ |β| := by
        unfold cutMidPlaqCoupling
        split_ifs
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg β) hτ
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg β) hu
        · exact le_rfl
      have hs_bd := hb (plaquetteHolonomy4D (patchUpdate ω σ) p)
      calc |cutMidPlaqCoupling L β τ u p| * |s (plaquetteHolonomy4D (patchUpdate ω σ) p)|
          ≤ |β| * b := mul_le_mul hc hs_bd (abs_nonneg _) (abs_nonneg β)
        _ = b * |β| := mul_comm _ _
    have hcard_r : (P_touch.card : ℝ) ≤ 24 * (m : ℝ) ^ 4 := by exact_mod_cast hcard_touch
    calc |∑ p ∈ P_touch, term p (patchUpdate ω σ)|
        ≤ ∑ p ∈ P_touch, |term p (patchUpdate ω σ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_touch, (b * |β|) := Finset.sum_le_sum hterm
      _ = (P_touch.card : ℝ) * (b * |β|) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * (m : ℝ) ^ 4) * (b * |β|) :=
          mul_le_mul_of_nonneg_right hcard_r (mul_nonneg hb0 (abs_nonneg β))
      _ = E := by dsimp [E]; ring
  have hWt_w : Measure.Weight W_touch (Real.exp (-E)) (Real.exp E) :=
    ⟨hWt_cont.measurable, Real.exp_pos _,
      fun σ ↦ Real.exp_le_exp.mpr (abs_le.mp (hWt_bd σ)).1,
      fun σ ↦ Real.exp_le_exp.mpr (abs_le.mp (hWt_bd σ)).2⟩
  have hgibbs_scale : ∀ φ : (B → G) → ℝ,
      Measure.gibbs (probHaar G) (fun σ ↦ c_ext * W_touch σ) φ =
        Measure.gibbs (probHaar G) W_touch φ := by
    intro φ
    unfold Measure.gibbs
    have hnum : (∫ σ, c_ext * W_touch σ * φ σ ∂(Measure.conf (probHaar G))) =
        c_ext * ∫ σ, W_touch σ * φ σ ∂(Measure.conf (probHaar G)) := by
      have hp : (fun σ ↦ c_ext * W_touch σ * φ σ) = fun σ ↦ c_ext * (W_touch σ * φ σ) := by
        funext σ; ring
      rw [hp, MeasureTheory.integral_const_mul]
    rw [hnum, MeasureTheory.integral_const_mul, mul_div_mul_left _ _ hc_pos.ne']
  have hvar_eq : gibbsVar (probHaar G)
      (fun σ : B → G ↦ cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g =
      gibbsVar (probHaar G) W_touch g := by
    simp_rw [hfact]
    unfold gibbsVar
    rw [hgibbs_scale, hgibbs_scale]
  have hdir_eq : heatBathDirichlet (probHaar G)
      (fun σ : B → G ↦ cutMidSlabBoltzmann4D (N := N) L s β τ u (patchUpdate ω σ)) g =
      heatBathDirichlet (probHaar G) W_touch g := by
    simp_rw [hfact]
    unfold heatBathDirichlet
    refine Finset.sum_congr rfl fun b_link _ ↦ ?_
    have hcond_eq : ∀ σ : B → G,
        Measure.condExp (probHaar G) (fun η ↦ c_ext * W_touch η) b_link g σ =
          Measure.condExp (probHaar G) W_touch b_link g σ := by
      intro σ
      unfold Measure.condExp Measure.cond Measure.zsite
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [MeasureTheory.integral_const_mul, mul_div_mul_left _ _ hc_pos.ne']
    simp_rw [hcond_eq]
    exact hgibbs_scale _
  rw [hvar_eq, hdir_eq]
  have hcrude := gibbsVar_le_crude_dirichlet_pcag (probHaar G) hWt_w hg
  have hratio_sq : (Real.exp E / Real.exp (-E)) ^ 2 = Real.exp (96 * b * |β| * (m : ℝ) ^ 4) := by
    rw [← Real.exp_sub, sub_neg_eq_add, sq, ← Real.exp_add]
    congr 1
    dsimp [E]
    ring
  rw [hratio_sq] at hcrude
  have hmul := mul_le_mul_of_nonneg_left hcrude (Real.exp_pos (-96 * b * |β| * (m : ℝ) ^ 4)).le
  have hcan : Real.exp (-96 * b * |β| * (m : ℝ) ^ 4) *
      (Real.exp (96 * b * |β| * (m : ℝ) ^ 4) * heatBathDirichlet (probHaar G) W_touch g) =
      heatBathDirichlet (probHaar G) W_touch g := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -96 * b * |β| * (m : ℝ) ^ 4 + 96 * b * |β| * (m : ℝ) ^ 4 = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rw [hcan] at hmul
  exact hmul

/-! ## Section 2 (`PCAG2`): Two-Regime `[0, β₀]` Seed / Patch-Knabe + `[β₀, ∞)` Log-Slope `(UNB)` -/

/-- **`PCAG2a` (`unboundedCold_of_threshold_seed_and_weakCoupling_logSlope`).** Two-regime
    upgrade of `LogSlopeCouplingWindowUnboundedCold4D` (`§9BR.1`): if a crossover threshold
    `β₀ ≥ 0` admits ONE cold side `L₀ > 0` (`swapDefect4D G L.carrier.wilsonPlaq β₀ L₀ ≤ 1 / 80`),
    then `M₀ = 2 * L₀` anchors `β₀ ≤ lastColdAt G L (17 / 1600) (2 ^ k * M₀)` across **every**
    dyadic step `k : ℕ`, so compact-bounded logarithmic slope `defectSlope ≤ C β * A * log(1 / A)`
    assumed **solely for `β ≥ β₀`** yields `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`. -/
theorem unboundedCold_of_threshold_seed_and_weakCoupling_logSlope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β₀ : ℝ} (_hβ₀ : 0 ≤ β₀) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hseed : swapDefect4D G L.carrier.wilsonPlaq β₀ L₀ ≤ 1 / 80)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C β ≤ c_B)
    (hslope_weak : ∀ (k : ℕ) (β : ℝ),
      β₀ ≤ β →
      lastColdAt G L (17 / 1600) (2 ^ k * (2 * L₀)) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)))) :
    (∀ k : ℕ, β₀ ≤ lastColdAt G L (17 / 1600) (2 ^ k * (2 * L₀))) ∧
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  set M₀ : ℕ := 2 * L₀
  have hM₀ : 0 < M₀ := Nat.mul_pos two_pos hL₀
  have ha_pos : (0 : ℝ) < 17 / 1600 := by norm_num
  have ha_lt : (17 / 1600 : ℝ) < 1 / 80 := by norm_num
  have ha_le : (17 / 1600 : ℝ) ≤ 1 / 80 := ha_lt.le
  have h68 : 68 * (1 / 80 : ℝ) ^ 2 ≤ 17 / 1600 := by norm_num
  have hM₀_bar : swapDefect4D G L.carrier.wilsonPlaq β₀ M₀ ≤ 17 / 1600 :=
    general_double_of_two_bars G L le_rfl h68 β₀ L₀ hseed
  have hanchor0 : β₀ ≤ lastColdAt G L (17 / 1600) M₀ :=
    le_lastColdAt G L ha_le hM₀ hM₀_bar
  have hanchor : ∀ k : ℕ, β₀ ≤ lastColdAt G L (17 / 1600) (2 ^ k * M₀) := by
    intro k
    induction k with
    | zero => simpa using hanchor0
    | succ j ih =>
      set N_j : ℕ := 2 ^ j * M₀
      have hNj_pos : 0 < N_j := Nat.mul_pos (pow_pos two_pos j) hM₀
      have h2Nj_pos : 0 < 2 * N_j := Nat.mul_pos two_pos hNj_pos
      have heq_mul : 2 ^ (j + 1) * M₀ = 2 * N_j := by dsimp [N_j]; ring
      rw [heq_mul]
      have hcold_at_j := lastColdAt_bar G L ha_pos.le ha_le hNj_pos
      have hcold_2j : swapDefect4D G L.carrier.wilsonPlaq
          (lastColdAt G L (17 / 1600) N_j) (2 * N_j) ≤ 17 / 1600 :=
        general_double_of_two_bars G L le_rfl h68 _ N_j (hcold_at_j.le.trans ha_le)
      exact ih.trans (le_lastColdAt G L ha_le h2Nj_pos hcold_2j)
  refine ⟨hanchor, ?_⟩
  let C_ext : ℝ → ℝ := fun β ↦ if β < β₀ then 1 else max (C β) 1
  have hC_ext_bdd : ∀ B : ℝ, 0 ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc 0 B, C_ext β ≤ c_B := by
    intro B _
    obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd (max B β₀) (le_max_right B β₀)
    refine ⟨max c_B 1, lt_of_lt_of_le zero_lt_one (le_max_right c_B 1), fun β hβ ↦ ?_⟩
    dsimp only [C_ext]
    split_ifs with hlt
    · exact le_max_right c_B 1
    · have hge : β₀ ≤ β := not_lt.mp hlt
      have hle_max : β ≤ max B β₀ := hβ.2.trans (le_max_left B β₀)
      exact max_le ((hc_le β ⟨hge, hle_max⟩).trans (le_max_left c_B 1)) (le_max_right c_B 1)
  refine unboundedCold_of_compact_bounded_log_slopes G L hM₀ ha_pos ha_lt le_rfl h68 hC_ext_bdd
    fun k β hlast hpos hband ↦ ?_
  have hβ_ge : β₀ ≤ β := (hanchor k).trans hlast
  have hnot_lt : ¬ β < β₀ := not_lt.mpr hβ_ge
  have hC_le : C β ≤ C_ext β := by
    dsimp only [C_ext]
    simp only [hnot_lt, ↓reduceIte]
    exact le_max_left _ _
  have hA_le1 : swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) ≤ 1 := by linarith
  have hprod_nn : 0 ≤ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) *
      Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀)) :=
    mul_nonneg hpos.le (Real.log_nonneg ((one_le_div hpos).mpr hA_le1))
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M₀)
      ≤ C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀)) :=
        hslope_weak k β hβ_ge hlast hpos hband
    _ = C β * (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀))) := mul_assoc _ _ _
    _ ≤ C_ext β * (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀))) :=
        mul_le_mul_of_nonneg_right hC_le hprod_nn
    _ = C_ext β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₀)) :=
        (mul_assoc _ _ _).symm

/-- **`PCAG2b` (`twoRegime_patchKnabe_and_logSlope_unboundedCold`).** Direct weld of `BCKP3a`
    (`swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m`) at a crossover coupling `β₀ ≥ 0`
    with weak-coupling `[β₀, ∞)` logarithmic slope (`PCAG2a`): if `β₀` admits ONE finite patch
    side `m₀ ≥ 2` with `36 / (m₀ : ℝ) < Γ₀` on `IsInteriorPatchGaugeInvariant m₀ x₀`, and for
    `β ≥ β₀` and all even sides `2 * N` (`N ≥ 6`) the weak-coupling log-slope bound holds with
    compact-bounded `C(β)`, then `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` holds. -/
theorem twoRegime_patchKnabe_and_logSlope_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {Γ₀ : ℝ} (hΓ₀ : 36 / (m₀ : ℝ) < Γ₀)
    (hpatch_β₀ : ∃ (L_seed : ℕ) (_ : NeZero L_seed),
      (∀ L_exit : ℕ, 6 ≤ L_exit → m₀ ≤ L_exit →
        ∃ (L₁ : ℕ) (_ : NeZero L₁), L_exit ≤ L₁ ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L₁)) (ω : Link4D (boxHalf4D L₁) → G)
              {g : (dressedCubePatch4D m₀ x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m₀ x₀ g →
              Γ₀ * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L₁) L₁ L.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L₁) L₁ L.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L₁)) (ω : Link4D (boxFull4D L₁) → G)
              {g : (dressedCubePatch4D m₀ x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m₀ x₀ g →
              Γ₀ * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L₁) L₁ L.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L₁) L₁ L.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g)))
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C β ≤ c_B)
    (hslope_even : ∀ (N : ℕ), 6 ≤ N → ∀ β : ℝ, β₀ ≤ β →
      lastColdAt G L (17 / 1600) (2 * N) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 * N) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 * N) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 * N) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hb : ∀ g : G, |L.carrier.wilsonPlaq g| ≤ (L.repDim : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G L.carrier.rep g
  have hs_conj : ∀ h x : G, L.carrier.wilsonPlaq (h * x * h⁻¹) = L.carrier.wilsonPlaq x :=
    charPlaq_conj G L.carrier.rep
  obtain ⟨L_exit, hL6, hm_exit, hcold_exit⟩ :=
    swapDefect4D_cold_of_bareCutMidSlab_patch_thirtySix_div_m
      L.carrier.continuous_wilsonPlaq hs_conj hb hβ₀ hm₀ hΓ₀
  obtain ⟨_, _, hget⟩ := hpatch_β₀
  obtain ⟨L₁, hL₁_nz, hL₁_ge, hph, hpf⟩ := hget L_exit hL6 hm_exit
  let _ : NeZero L₁ := hL₁_nz
  have hL₁_6 : 6 ≤ L₁ := hL6.trans hL₁_ge
  have hseed : swapDefect4D G L.carrier.wilsonPlaq β₀ L₁ ≤ 1 / 80 :=
    hcold_exit L₁ hL₁_ge hph hpf
  refine (unboundedCold_of_threshold_seed_and_weakCoupling_logSlope G L hβ₀
    (by omega : 0 < L₁) hseed hC_bdd fun k β hβ_ge hlast hpos hband ↦ ?_).2
  have heven : 2 ^ k * (2 * L₁) = 2 * (2 ^ k * L₁) := by ring
  have hk_ge6 : 6 ≤ 2 ^ k * L₁ := by
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc 6 ≤ 1 * L₁ := by simpa using hL₁_6
      _ ≤ 2 ^ k * L₁ := Nat.mul_le_mul_right L₁ hpow1
  rw [heven] at hlast hpos hband ⊢
  exact hslope_even (2 ^ k * L₁) hk_ge6 β hβ_ge hlast hpos hband

/-- **`PCAG2c` (`twoRegime_bar45_seed_and_logSlope_groundedYangMills4D`).** Welds `SSDB2a`
    (`direct_bar45_to_sixteen_cold80_of_base700_and_error`, `131 / 6300 = 1 / 45 - 1 / 700` margin)
    at a crossover threshold `β₀ ≥ 0` with weak-coupling `[β₀, ∞)` log-slope (`PCAG2a`) and `U1`
    (`groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A`)
    to obtain `UnboundedCold` and `Nonempty (GroundedYangMills4D G L)`. -/
theorem twoRegime_bar45_seed_and_logSlope_groundedYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (b r₀ M₀ : ℕ) (hM₀ : 0 < M₀) (hb_pos : 0 < b)
    {β₀ b_stop m_err : ℝ} (hβ₀ : 0 ≤ β₀)
    (hbase : swapDefect4D G L.carrier.wilsonPlaq b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D G L.carrier.wilsonPlaq β₀ (b ^ r₀ * M₀) ≤
      swapDefect4D G L.carrier.wilsonPlaq b_stop M₀ + m_err)
    (hm_err : m_err ≤ 131 / 6300)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C β ≤ c_B)
    (hslope_weak : ∀ (k : ℕ) (β : ℝ),
      β₀ ≤ β →
      lastColdAt G L (17 / 1600) (2 ^ k * (2 * (16 * (b ^ r₀ * M₀)))) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * (16 * (b ^ r₀ * M₀)))) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * (16 * (b ^ r₀ * M₀)))) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * (2 * (16 * (b ^ r₀ * M₀)))) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * (16 * (b ^ r₀ * M₀)))) *
          Real.log (1 /
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * (16 * (b ^ r₀ * M₀))))))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M_lat : ℕ} [NeZero M_lat]
    (hlayer2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      CoverSpanningCutSetLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M_lat K (dyadicLastColdSchedule G L M_lat)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Nonempty (GroundedYangMills4D G L) := by
  have h16 := (direct_bar45_to_sixteen_cold80_of_base700_and_error
    L.carrier b r₀ M₀ β₀ b_stop m_err hbase hdesc hm_err).2
  have hL₀_pos : 0 < 16 * (b ^ r₀ * M₀) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos hb_pos r₀) hM₀)
  have hunb := (unboundedCold_of_threshold_seed_and_weakCoupling_logSlope
    G L hβ₀ hL₀_pos h16 hC_bdd hslope_weak).2
  exact ⟨hunb,
    groundedYangMills4D_of_unboundedCold_and_spanningCutSet_layer2A L hfaith hℓ hunb hlayer2A⟩

private lemma pcag_plain_scale_of_generalRange {x K L γ c₁ c₂ : ℝ}
    (hx : 0 ≤ x) (hK : x ≤ K) (hL : 0 < L) (hc1 : 16000 ≤ c₁) (hc2 : 30000 ≤ c₂)
    (h1 : c₁ * Real.log (Real.exp 1 + K) ≤ L)
    (h2 : c₂ * Real.log (Real.exp 1 + K) / L ≤ γ) :
    16000 * Real.log (Real.exp 1 + x) ≤ L ∧
      30000 * Real.log (Real.exp 1 + x) / L ≤ γ := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < Real.exp 1 + x := by linarith
  have hlog_le : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + K) :=
    Real.log_le_log hpos (by linarith)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := by
    have h := Real.log_le_log he (by linarith : Real.exp 1 ≤ Real.exp 1 + x)
    rw [Real.log_exp] at h
    linarith
  refine ⟨?_, ?_⟩
  · calc 16000 * Real.log (Real.exp 1 + x) ≤ c₁ * Real.log (Real.exp 1 + K) :=
          mul_le_mul hc1 hlog_le hlog_nn (by linarith)
      _ ≤ L := h1
  · have hnum : 30000 * Real.log (Real.exp 1 + x) ≤ c₂ * Real.log (Real.exp 1 + K) :=
      mul_le_mul hc2 hlog_le hlog_nn (by linarith)
    exact (div_le_div_of_nonneg_right hnum hL.le).trans h2

/-- **`PCAG2d` (`unconditional_dobrushin37_and_weakCoupling_logSlope_unboundedCold`).**
    Unconditional strong-coupling crossover at `m = 37` and `β₀ = 1 / (700 * (L.repDim : ℝ))`
    (`36 / 37 < 682 / 700 = 1 - 18 * d * β₀` via `CSH3` + `CSH2` / `BCKP`): reduces `UnboundedCold`
    with **zero strong-coupling hypotheses** to weak-coupling logarithmic slope assumed **solely
    for `β ≥ 1 / (700 * (L.repDim : ℝ))`** and `N ≥ 6`. -/
theorem unconditional_dobrushin37_and_weakCoupling_logSlope_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, 1 / (700 * (L.repDim : ℝ)) ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc (1 / (700 * (L.repDim : ℝ))) B, C β ≤ c_B)
    (hslope_even : ∀ (N : ℕ), 6 ≤ N → ∀ β : ℝ,
      1 / (700 * (L.repDim : ℝ)) ≤ β →
      lastColdAt G L (17 / 1600) (2 * N) ≤ β →
      0 < swapDefect4D G L.carrier.wilsonPlaq β (2 * N) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 * N) ≤ 1 / 80 →
      defectSlope L.carrier.wilsonPlaq β (2 * N) ≤
        C β * swapDefect4D G L.carrier.wilsonPlaq β (2 * N) *
          Real.log (1 / swapDefect4D G L.carrier.wilsonPlaq β (2 * N))) :
    ((36 : ℝ) / 37 < 1 - 18 * (L.repDim : ℝ) * (1 / (700 * (L.repDim : ℝ)))) ∧
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have hge2 : 2 ≤ L.repDim := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  set β₀ : ℝ := 1 / (700 * (L.repDim : ℝ))
  have hβ₀_nn : 0 ≤ β₀ := by dsimp [β₀]; positivity
  have hwin_val : 1 - 18 * (L.repDim : ℝ) * β₀ = 682 / 700 := by
    dsimp [β₀]
    field_simp [hd_pos.ne']
    norm_num
  have hgt37 : (36 : ℝ) / 37 < 1 - 18 * (L.repDim : ℝ) * β₀ := by
    rw [hwin_val]; norm_num
  refine ⟨hgt37, ?_⟩
  have hb : ∀ g : G, |L.carrier.wilsonPlaq g| ≤ (L.repDim : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G L.carrier.rep g
  have hs_conj : ∀ h x : G, L.carrier.wilsonPlaq (h * x * h⁻¹) = L.carrier.wilsonPlaq x :=
    charPlaq_conj G L.carrier.rep
  obtain ⟨M_min, h16, _, hscale⟩ :=
    Aperanton.EvenParityJacobianAndFirstCrossingWeld4D.exists_exitSide_for_generalRange_heatBath_gap
      0 2 (by norm_num) (B_Φ := (L.repDim : ℝ) * β₀) (β_max := 0) (C_rect := 0)
      (γ₀ := 682 / 700) (mul_nonneg hd_pos.le hβ₀_nn) le_rfl le_rfl (by norm_num)
  let _ : NeZero M_min := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M_min : ℝ) := by exact_mod_cast (by omega : 0 < M_min)
  obtain ⟨hlen2, hgap2⟩ := @hscale M_min le_rfl 0 0 (by simp) (by simp)
  have hx : 0 ≤ (L.repDim : ℝ) * β₀ * (M_min : ℝ) ^ 3 := by positivity
  obtain ⟨hlen, hgs⟩ := pcag_plain_scale_of_generalRange hx
    (by
      simp only [Nat.cast_zero, Nat.cast_ofNat, abs_zero, mul_zero, zero_add]
      nlinarith [hx])
    hM_pos (by norm_num) (by norm_num) hlen2 hgap2
  have h2_half : ∀ μ : Fin 4, 2 ≤ boxHalf4D M_min μ := by
    intro μ; fin_cases μ <;> (simp [boxHalf4D]; omega)
  have h2_full : ∀ μ : Fin 4, 2 ≤ boxFull4D M_min μ := by
    intro μ; fin_cases μ <;> (simp [boxFull4D]; omega)
  have hwin_le : 18 * (L.repDim : ℝ) * β₀ ≤ 1 - 682 / 700 := by linarith [hwin_val]
  have hseed : swapDefect4D G L.carrier.wilsonPlaq β₀ M_min ≤ 1 / 80 :=
    swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap (by omega) L.carrier.continuous_wilsonPlaq
      hs_conj hb hβ₀_nn (by norm_num) hlen hgs
      (fun τ hτ u hu {_ _} hf _ ↦ wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
        h2_half M_min L.carrier.continuous_wilsonPlaq hb hβ₀_nn hτ hu
        (by norm_num) (by norm_num) hwin_le hf)
      (fun τ hτ u hu {_ _} hf _ ↦ wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
        h2_full M_min L.carrier.continuous_wilsonPlaq hb hβ₀_nn hτ hu
        (by norm_num) (by norm_num) hwin_le hf)
  refine (unboundedCold_of_threshold_seed_and_weakCoupling_logSlope G L hβ₀_nn
    (by omega : 0 < M_min) hseed hC_bdd fun k β hβ_ge hlast hpos hband ↦ ?_).2
  have heven : 2 ^ k * (2 * M_min) = 2 * (2 ^ k * M_min) := by ring
  have hk_ge6 : 6 ≤ 2 ^ k * M_min := by
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc 6 ≤ 1 * M_min := by omega
      _ ≤ 2 ^ k * M_min := Nat.mul_le_mul_right M_min hpow1
  rw [heven] at hlast hpos hband ⊢
  exact hslope_even (2 ^ k * M_min) hk_ge6 β hβ_ge hlast hpos hband

/-! ## Section 3 (`PCAG3`): `GSFD` + `SSDB` Gram-Rayleigh Reduction of Weak-Coupling Log-Slope -/

/-- **`PCAG3a` (`gramRayleigh_subgaussian_young_rate_bound`).** Combines `GSFD2`
    (`gramModeSpatialMean_diff_le_donsker_varadhan`,
    `subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound`) and `SSDB1`
    (`spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound`): under centered spatial
    sub-Gaussian variance `σ ^ 2` of `spatSliceScore` on `spatGibbsDensity`, every positive
    eigenmode `i` (`0 < gramEig G M R β K i`, `0 < β`) and Young parameter `θ > 0` satisfy
    `|gramModeSpatialMean i - ∫ S q| ≤ σ ^ 2 / (2 * θ) + θ * densityKL (sliceHaar3D G M)
    (gramModeDensity i) (spatGibbsDensity)`. -/
theorem gramRayleigh_subgaussian_young_rate_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β σ θ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (K : ℕ) {i : SliceMode M d K} (hi : 0 < gramEig G M R β K i)
    (hsubg : ∀ η : ℝ,
      Real.log (∫ V : Link3D M → G,
        Real.exp (η * (spatSliceScore G R β K V -
          ∫ W : Link3D M → G,
            spatSliceScore G R β K W * spatGibbsDensity G M R β K W ∂(sliceHaar3D G M))) *
          spatGibbsDensity G M R β K V ∂(sliceHaar3D G M)) ≤
        σ ^ 2 * η ^ 2 / 2) :
    Fintype.card (Link3D M) = 3 * (M 0 * M 1 * M 2) ∧
    0 ≤ densityKL (sliceHaar3D G M) (gramModeDensity G M R β K i)
      (spatGibbsDensity G M R β K) ∧
    |gramModeSpatialMean G M R β K i -
        ∫ V : Link3D M → G,
          spatSliceScore G R β K V * spatGibbsDensity G M R β K V ∂(sliceHaar3D G M)| ≤
      σ ^ 2 / (2 * θ) +
        θ * densityKL (sliceHaar3D G M) (gramModeDensity G M R β K i)
          (spatGibbsDensity G M R β K) := by
  have hcard := (spatSlice3D_card_fourPlaq_oscillation_and_young_kl_bound G M R).2.1
  have hdv_i := gramModeSpatialMean_diff_le_donsker_varadhan G M R hβ.le hi hi 0
  have hD_nn : 0 ≤ densityKL (sliceHaar3D G M) (gramModeDensity G M R β K i)
      (spatGibbsDensity G M R β K) := hdv_i.2.1
  obtain ⟨hp_nn, -, hp_cont, hp_int, -⟩ := gramModeDensity_prob_and_orthogonality G M R hβ.le hi
  have hsp_ge1 : ∀ V : Link3D M → G, 1 ≤ spatWeight3D G R β K V := fun V ↦ by
    calc (1 : ℝ) = ∏ _p : Plaquette3D M, (1 : ℝ) := by simp
      _ ≤ ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p) :=
        prod_le_prod_real Finset.univ (fun _ ↦ 1)
          (fun p ↦ wPoly G R β K (plaquetteHolonomy3D V p))
          (fun _ _ ↦ zero_le_one)
          (fun p _ ↦ (wPoly_bounds G R hβ.le K (plaquetteHolonomy3D V p)).1)
  have hsp_cont : Continuous (spatWeight3D G R β K : (Link3D M → G) → ℝ) := by
    have hsq : (spatWeight3D G R β K : (Link3D M → G) → ℝ) =
        fun V : Link3D M → G ↦ (halfSpat3D G R β K V) ^ 2 := by
      funext V
      rw [sq, halfSpat3D_sq G R hβ.le K V]
    rw [hsq]
    exact (continuous_halfSpat3D G R β K (M := M)).pow 2
  have hZ_ge1 : 1 ≤ spatGibbsZ G M R β K := hdv_i.1
  have hZ_pos : 0 < spatGibbsZ G M R β K := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hq_cont : Continuous (spatGibbsDensity G M R β K) := hsp_cont.div_const _
  have hq_pos : ∀ V : Link3D M → G, 0 < spatGibbsDensity G M R β K V := fun V ↦
    div_pos (lt_of_lt_of_le zero_lt_one (hsp_ge1 V)) hZ_pos
  have hq_int : (∫ V : Link3D M → G, spatGibbsDensity G M R β K V ∂(sliceHaar3D G M)) = 1 := by
    unfold spatGibbsDensity
    rw [MeasureTheory.integral_div, ← spatGibbsZ, div_self hZ_pos.ne']
  have hsc_cont : Continuous (spatSliceScore G R β K : (Link3D M → G) → ℝ) := by
    unfold spatSliceScore wPolyScore
    refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
    have hhol : Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
      (((continuous_apply (p.1, p.2.1.1)).mul
        (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
        (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
        (continuous_apply (p.1, p.2.1.2)).inv
    have hnum : Continuous (fun V : Link3D M → G ↦
        wPolyDerivGSFD G R β K (plaquetteHolonomy3D V p)) := by
      unfold wPolyDerivGSFD shiftedChar
      refine continuous_finsetSum _ fun n _ ↦ ?_
      have hc : Continuous (fun V : Link3D M → G ↦
          (d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy3D V p)) :=
        (continuous_const.add (continuous_charPlaq G R)).comp hhol
      exact ((continuous_const.mul ((continuous_const.mul hc).pow (n - 1))).mul hc).div_const _
    have hden : Continuous (fun V : Link3D M → G ↦
        wPoly G R β K (plaquetteHolonomy3D V p)) := (continuous_wPoly G R β K).comp hhol
    exact hnum.div hden fun V ↦
      (lt_of_lt_of_le zero_lt_one (wPoly_bounds G R hβ.le K _).1).ne'
  have hopt := subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound (sliceHaar3D G M) hσ
    hp_cont hp_nn hp_int hp_cont hp_nn hp_int hq_cont hq_pos hq_int hsc_cont hsubg
  exact ⟨hcard, hD_nn, hopt.1.trans (hopt.2.2 hD_nn hθ)⟩

/-- **`PCAG3b` (`twoRegime_patchKnabe_and_gramRayleigh_logSlope_unboundedCold`).** Transfers
    finite-`K` summed factored Rayleigh log-slope bounds in the weak-coupling regime `β ≥ β₀`
    (`0 < β₀`) via `GSFD3c` (`defectSlope_le_of_eventually_summed_factored_rates`, zero
    derivative-limit interchange on even sides `2 * N`) directly into `PCAG2b`, yielding
    `UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq)`. -/
theorem twoRegime_patchKnabe_and_gramRayleigh_logSlope_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    {β₀ : ℝ} (hβ₀_pos : 0 < β₀) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    {Γ₀ : ℝ} (hΓ₀ : 36 / (m₀ : ℝ) < Γ₀)
    (hpatch_β₀ : ∃ (L_seed : ℕ) (_ : NeZero L_seed),
      (∀ L_exit : ℕ, 6 ≤ L_exit → m₀ ≤ L_exit →
        ∃ (L₁ : ℕ) (_ : NeZero L₁), L_exit ≤ L₁ ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxHalf4D L₁)) (ω : Link4D (boxHalf4D L₁) → G)
              {g : (dressedCubePatch4D m₀ x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m₀ x₀ g →
              Γ₀ * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L₁) L₁ L₀.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxHalf4D L₁) L₁ L₀.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∀ (x₀ : Site4D (boxFull4D L₁)) (ω : Link4D (boxFull4D L₁) → G)
              {g : (dressedCubePatch4D m₀ x₀ → G) → ℝ} {Kg : ℝ},
              Measure.Obs g Kg → IsInteriorPatchGaugeInvariant m₀ x₀ g →
              Γ₀ * gibbsVar (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L₁) L₁ L₀.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g ≤
                heatBathDirichlet (probHaar G)
                  (fun σ : dressedCubePatch4D m₀ x₀ → G ↦
                    cutMidSlabBoltzmann4D (N := boxFull4D L₁) L₁ L₀.carrier.wilsonPlaq β₀ τ u
                      (patchUpdate ω σ)) g)))
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C β ≤ c_B)
    (hgram_weak : ∀ (N : ℕ) [NeZero N] [NeZero (2 * N)], 6 ≤ N → ∀ β : ℝ,
      β₀ ≤ β →
      lastColdAt G L₀ (17 / 1600) (2 * N) ≤ β →
      0 < swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N) →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N) ≤ 1 / 80 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates G (slice4 N) L₀.carrier.rep b K N γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect G L₀.carrier.rep b K N (slice4 N) +
            γ_up * polyAxis0Defect G L₀.carrier.rep b K (2 * N) (slice4 N) ≤
            C β * swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N) *
              Real.log (1 / swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N))) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  refine twoRegime_patchKnabe_and_logSlope_unboundedCold G L₀ hβ₀_pos.le hm₀ hΓ₀ hpatch_β₀
    hC_bdd fun N hN6 β hβ_ge hlast hpos hband ↦ ?_
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ_ge
  let inst1 : NeZero N := ⟨by omega⟩
  let inst2 : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨δ, hδ, hev⟩ := @hgram_weak N inst1 inst2 hN6 β hβ_ge hlast hpos hband
  have hplaq : L₀.carrier.wilsonPlaq = charPlaq G L₀.carrier.rep := rfl
  rw [hplaq]
  exact @defectSlope_le_of_eventually_summed_factored_rates G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    L₀.repDim L₀.carrier.rep β δ
    (C β * swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N) *
      Real.log (1 / swapDefect4D G L₀.carrier.wilsonPlaq β (2 * N)))
    hβ_pos hδ N inst1 inst2 hev

/-! ## Section 4 (`PCAG4`): Torus Polyakov Winding Obstruction & `SU(2)` / `SU(3)` Checks -/

/-- Partial product of `k` links along axis `μ` starting at `x₀`. -/
def polyakovWalkProd {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) (k : ℕ) : G :=
  match k with
  | 0 => 1
  | k' + 1 =>
    polyakovWalkProd U x₀ μ k' *
      U (Function.update x₀ μ (x₀ μ + (k' : ZMod (N μ))), μ)

/-- **`PCAG4` (`torusPolyakovLoop4D`).** Non-contractible periodic Polyakov holonomy loop of length
    `N μ` along axis `μ : Fin 4` based at `x₀ : Site4D N`. -/
def torusPolyakovLoop4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) : G :=
  polyakovWalkProd U x₀ μ (N μ)

/-- **`PCAG4` (`flatPolyakovCfg`).** Periodic 4-torus connection placing `w μ` on the wrap-around
    hyperplane `e.1 e.2 = 0` and `1` elsewhere (`4` independent axis holonomies). -/
def flatPolyakovCfg {N : Fin 4 → ℕ} {G : Type*} [One G] (w : Fin 4 → G) : Link4D N → G :=
  fun e ↦ if e.1 e.2 = 0 then w e.2 else 1

private lemma polyakovWalkProd_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (γ : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4) (k : ℕ) :
    polyakovWalkProd (gaugeTransform4D γ U) x₀ μ k =
      γ x₀ * polyakovWalkProd U x₀ μ k *
        (γ (Function.update x₀ μ (x₀ μ + (k : ZMod (N μ)))))⁻¹ := by
  induction k with
  | zero =>
    simp [polyakovWalkProd]
  | succ k' ih =>
    have hsh : shiftSite4D (Function.update x₀ μ (x₀ μ + (k' : ZMod (N μ)))) μ =
        Function.update x₀ μ (x₀ μ + ((k' + 1 : ℕ) : ZMod (N μ))) := by
      funext ρ
      by_cases hρ : ρ = μ
      · subst hρ
        unfold shiftSite4D
        simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
        ring
      · unfold shiftSite4D
        simp [hρ]
    unfold polyakovWalkProd
    rw [ih]
    unfold gaugeTransform4D
    dsimp only
    rw [hsh]
    group

/-- **`PCAG4a` (`torusPolyakovLoop_conj_and_flat_winding_obstruction`).** Topological contrast
    control between the periodic torus `(ℤ / N ℤ)^4` and a proper patch `dressedCubePatch4D m x₀`
    (`m < N ρ`):
    1. Every global gauge transformation `γ : Site4D N → G` conjugates all 4 Polyakov loops
       (`torusPolyakovLoop4D (gaugeTransform4D γ U) x₀ μ = γ x₀ * torusPolyakovLoop4D U x₀ μ *
       (γ x₀)⁻¹`), so `s ∘ torusPolyakovLoop4D` is globally gauge-invariant.
    2. Whenever `w : Fin 4 → G` commutes pairwise, `flatPolyakovCfg w` is **strictly flat**
       (`plaquetteHolonomy4D (flatPolyakovCfg w) p = 1` on every plaquette `p`), has
       `torusPolyakovLoop4D (flatPolyakovCfg w) 0 μ = w μ` along all 4 axes, and **no** global
       gauge transformation `γ : Site4D N → G` can trivialize axis `μ` when `w μ ≠ 1`.
    3. At `m = c` on the isotropic torus `N = fun _ ↦ c` (`1 ≤ c`), `dressedCubePatch4D c x₀ =
       Finset.univ` wraps around the full torus with **all `c ^ 4` sites interior** (`0` boundary
       sites!), proving sharpness of `∀ ρ, m < N ρ` in `PCAG1`. -/
theorem torusPolyakovLoop_conj_and_flat_winding_obstruction
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] {G : Type*} [Group G] :
    (∀ (γ : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4),
      torusPolyakovLoop4D (gaugeTransform4D γ U) x₀ μ =
        γ x₀ * torusPolyakovLoop4D U x₀ μ * (γ x₀)⁻¹) ∧
    (∀ (w : Fin 4 → G), (∀ μ ν : Fin 4, w μ * w ν = w ν * w μ) →
      (∀ p : Plaquette4D N, plaquetteHolonomy4D (flatPolyakovCfg (N := N) w) p = 1) ∧
      (∀ μ : Fin 4, torusPolyakovLoop4D (flatPolyakovCfg (N := N) w) 0 μ = w μ) ∧
      (∀ (μ : Fin 4), w μ ≠ 1 → ∀ γ : Site4D N → G,
        ∃ e : Link4D N, e.2 = μ ∧
          gaugeTransform4D γ (flatPolyakovCfg (N := N) w) e ≠ 1)) ∧
    (∀ {c : ℕ} [NeZero c] (x₀ : Site4D (fun _ ↦ c)),
      dressedCubePatch4D c x₀ = Finset.univ ∧
      (Finset.univ.filter fun z : Site4D (fun _ ↦ c) ↦
        IsInteriorPatchSite4D c x₀ z).card = c ^ 4) := by
  have hconj : ∀ (γ : Site4D N → G) (U : Link4D N → G) (x₀ : Site4D N) (μ : Fin 4),
      torusPolyakovLoop4D (gaugeTransform4D γ U) x₀ μ =
        γ x₀ * torusPolyakovLoop4D U x₀ μ * (γ x₀)⁻¹ := by
    intro γ U x₀ μ
    unfold torusPolyakovLoop4D
    rw [polyakovWalkProd_gaugeTransform]
    have hwrap : Function.update x₀ μ (x₀ μ + (N μ : ZMod (N μ))) = x₀ := by
      funext ρ
      by_cases hρ : ρ = μ
      · subst hρ; simp
      · simp [hρ]
    rw [hwrap]
  refine ⟨hconj, ?_, ?_⟩
  · intro w hcomm
    have hflat : ∀ p : Plaquette4D N,
        plaquetteHolonomy4D (flatPolyakovCfg (N := N) w) p = 1 := by
      rintro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
      have hne : μ ≠ ν := ne_of_lt hμν
      unfold plaquetteHolonomy4D flatPolyakovCfg
      have hs1 : shiftSite4D x μ ν = x ν := by
        unfold shiftSite4D; exact Function.update_of_ne hne.symm _ _
      have hs2 : shiftSite4D x ν μ = x μ := by
        unfold shiftSite4D; exact Function.update_of_ne hne _ _
      change ((if x μ = 0 then w μ else 1) * if shiftSite4D x μ ν = 0 then w ν else 1) *
        (if shiftSite4D x ν μ = 0 then w μ else 1)⁻¹ *
        (if x ν = 0 then w ν else 1)⁻¹ = 1
      rw [hs1, hs2]
      by_cases hxμ : x μ = 0 <;> by_cases hxν : x ν = 0
      · simp only [hxμ, hxν, ↓reduceIte]
        calc w μ * w ν * (w μ)⁻¹ * (w ν)⁻¹
            = (w ν * w μ) * (w μ)⁻¹ * (w ν)⁻¹ := by rw [hcomm μ ν]
          _ = 1 := by group
      · simp only [hxμ, hxν, ↓reduceIte]; group
      · simp only [hxμ, hxν, ↓reduceIte]; group
      · simp only [hxμ, hxν, ↓reduceIte]; group
    have hloop : ∀ μ : Fin 4,
        torusPolyakovLoop4D (flatPolyakovCfg (N := N) w) 0 μ = w μ := by
      intro μ
      have hwalk : ∀ k : ℕ, 1 ≤ k → k ≤ N μ →
          polyakovWalkProd (flatPolyakovCfg (N := N) w) 0 μ k = w μ := by
        intro k hk1 hkle
        induction k with
        | zero => omega
        | succ j ih =>
          rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
          · simp [polyakovWalkProd, flatPolyakovCfg]
          · unfold polyakovWalkProd
            rw [ih hj_pos (by omega)]
            have hj_lt : j < N μ := by omega
            have hne0 : (j : ZMod (N μ)) ≠ 0 := by
              intro hz
              have hv := congrArg ZMod.val hz
              rw [ZMod.val_natCast_of_lt hj_lt, ZMod.val_zero] at hv
              omega
            simp [flatPolyakovCfg, hne0]
      exact hwalk (N μ) (Nat.pos_of_ne_zero (NeZero.ne (N μ))) le_rfl
    refine ⟨hflat, hloop, fun μ hw_ne γ ↦ ?_⟩
    by_contra hall
    have hall_one : ∀ e : Link4D N, e.2 = μ →
        gaugeTransform4D γ (flatPolyakovCfg (N := N) w) e = 1 := by
      intro e heμ
      by_contra hne1
      exact hall ⟨e, heμ, hne1⟩
    have hprod_one : ∀ k : ℕ,
        polyakovWalkProd (gaugeTransform4D γ (flatPolyakovCfg (N := N) w)) 0 μ k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k' ih =>
        unfold polyakovWalkProd
        rw [ih, hall_one _ rfl, mul_one]
    have h1 := hconj γ (flatPolyakovCfg (N := N) w) 0 μ
    unfold torusPolyakovLoop4D at h1 hloop
    rw [hprod_one (N μ), hloop μ] at h1
    have hwm_one : w μ = 1 := by
      calc w μ = (γ 0)⁻¹ * (γ 0 * w μ * (γ 0)⁻¹) * γ 0 := by group
        _ = (γ 0)⁻¹ * 1 * γ 0 := by rw [← h1]
        _ = 1 := by group
    exact hw_ne hwm_one
  · intro c _ x₀
    have huniv : dressedCubePatch4D c x₀ = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr ?_
      rintro ⟨y, μ⟩
      let v : Fin 4 → Fin c := fun ρ ↦ ⟨(y ρ - x₀ ρ).val, (y ρ - x₀ ρ).val_lt⟩
      refine Finset.mem_image.mpr ⟨(v, μ), Finset.mem_univ _, Prod.ext (funext fun ρ ↦ ?_) rfl⟩
      dsimp only [v]
      rw [ZMod.natCast_zmod_val]
      ring
    have hall_int : ∀ z : Site4D (fun _ ↦ c), IsInteriorPatchSite4D c x₀ z := by
      intro z μ
      rw [huniv]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hfilt : (Finset.univ.filter fun z : Site4D (fun _ ↦ c) ↦
        IsInteriorPatchSite4D c x₀ z) = Finset.univ :=
      Finset.filter_eq_self.mpr fun z _ ↦ hall_int z
    refine ⟨huniv, ?_⟩
    rw [hfilt, Finset.card_univ, card_site4D, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- **`PCAG4b` (`su2_su3_combGauge_crossover37_and_polyakov_checks`).** Concrete `Rule 15.6`
    instantiations on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    1. Explicit `m = 37` Dobrushin-to-Patch-Knabe crossover on `SU(2)` (`β₀ = 1 / 1400`,
       `36 / 37 < 682 / 700`) and `SU(3)` (`β₀ = 1 / 2100`, `36 / 37 < 682 / 700`).
    2. Strictly positive `N, L`-independent `patchHolleyStroockGap` on `SUNGroup 3`.
    3. Concrete `SU2Group` flat Polyakov winding obstruction (`LatticeGaugeModel4D.su2DiagI ≠ 1`):
       `plaquetteHolonomy4D = 1` on every plaquette while no global gauge transformation on
       `Site4D N` can gauge any of the 4 axes to `1`. -/
theorem su2_su3_combGauge_crossover37_and_polyakov_checks
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)] :
    ((36 : ℝ) / 37 <
      1 - 18 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) *
        (1 / (700 * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ)))) ∧
    ((36 : ℝ) / 37 <
      1 - 18 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ) *
        (1 / (700 * (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ)))) ∧
    (∀ (β : ℝ) (m : ℕ), 0 < patchHolleyStroockGap 3 β m) ∧
    (∀ (μ : Fin 4) (γ : Site4D N → SU2Group),
      (∀ p : Plaquette4D N,
        plaquetteHolonomy4D
          (flatPolyakovCfg (N := N) (fun _ ↦ LatticeGaugeModel4D.su2DiagI)) p = 1) ∧
      ∃ e : Link4D N, e.2 = μ ∧
        gaugeTransform4D γ
          (flatPolyakovCfg (N := N) (fun _ ↦ LatticeGaugeModel4D.su2DiagI)) e ≠ 1) := by
  have hd2 : (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) = 2 := rfl
  have hd3 : (su3IsCompactConnectedSimpleLieGroup.repDim : ℝ) = 3 := by
    change ((3 : ℕ) : ℝ) = 3
    norm_num
  have hc2 : (36 : ℝ) / 37 < 1 - 18 * (2 : ℝ) * (1 / (700 * (2 : ℝ))) := by norm_num
  have hc3 : (36 : ℝ) / 37 < 1 - 18 * (3 : ℝ) * (1 / (700 * (3 : ℝ))) := by norm_num
  rw [hd2, hd3]
  refine ⟨hc2, hc3, fun β m ↦ Real.exp_pos _, fun μ γ ↦ ?_⟩
  have hcomm : ∀ a b : Fin 4,
      LatticeGaugeModel4D.su2DiagI * LatticeGaugeModel4D.su2DiagI =
        LatticeGaugeModel4D.su2DiagI * LatticeGaugeModel4D.su2DiagI := fun _ _ ↦ rfl
  have hne1 : LatticeGaugeModel4D.su2DiagI ≠ (1 : SU2Group) := by
    intro heq
    have htr : charPlaq SU2Group su2FundRep LatticeGaugeModel4D.su2DiagI =
        charPlaq SU2Group su2FundRep 1 := congrArg (charPlaq SU2Group su2FundRep) heq
    have h1 : charPlaq SU2Group su2FundRep 1 = 2 := by
      unfold charPlaq ContUnitaryRep.char
      rw [su2FundRep.ρ_one, Matrix.trace_one]
      norm_num
    have hi : charPlaq SU2Group su2FundRep LatticeGaugeModel4D.su2DiagI = 0 := by
      unfold charPlaq ContUnitaryRep.char su2FundRep LatticeGaugeModel4D.su2DiagI
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [hi, h1] at htr
    norm_num at htr
  have hp := (torusPolyakovLoop_conj_and_flat_winding_obstruction (N := N) (G := SU2Group)).2.1
    (fun _ ↦ LatticeGaugeModel4D.su2DiagI) hcomm
  exact ⟨hp.1, hp.2.2 μ hne1 γ⟩

end

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D
