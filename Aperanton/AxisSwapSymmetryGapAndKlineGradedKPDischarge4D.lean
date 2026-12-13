/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

/-!
# `S_4` Axis-Swap Spectral Symmetry, Discrete 4D 6-Plane Dipole Cancellation & `t`-Integrated
  Electric-Toron Seam Bound, Post-Bulk Slope Reduction, and Bałaban–Kotecký–Preiss Reduction of
  `KlineGradedKPEntranceHyp` (`Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`,
  `ASGK1`–`ASGK4`)

Pre-code stake: `STAKE_ASGK_WAVE6_2026-12-01.md` (with C numerical verification
`checks/asgk_wave6_check.out.txt`, `SUMMARY: violations = 0`).

## Summary of Main Results (`ASGK1`–`ASGK4`)

1. **`ASGK1` (`ymCov4D`, `plane01_4D`, `plane23_4D`, `mkSiteFull4D`, `actPermBoxFull4D`,
   `transverse23PlaqAvg`, `timeSlice23Obs`, `space1Slice23Obs`,
   `axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer`,
   `localShift_and_defectSlope_eq_three_elec_add_three_mag`):**
   - Exact `Equiv.swap 0 1` pointwise equivariance on `boxFull4D L = (2L)^4` mapping temporal
     `(2, 3)`-plaquette slice averages `timeSlice23Obs` to spatial-$x_1$ slice averages
     `space1Slice23Obs`, proving exact equality of `ymExpect4D` means and connected Wilson
     covariances `ymCov4D` at all separations `d : ZMod (2 * L)`, plus spatial-to-temporal
     spectral decay transfer `r i ≤ Real.exp (-m_sp)` for every coupled mode `0 < w i`.
   - Exact non-perturbative `S_4` / `S_3` (`axis0Fix`) 2-orbit reduction of the 6-plane sums in
     `localShift` and `defectSlope` into `3 * Δ_elec + 3 * Δ_mag` and
     `48 * L^4 * (Δ_elec + Δ_mag)` on `ymExpect4D`.
2. **`ASGK2` (`freeElectricPlaqSymbol`, `freeMagneticPlaqSymbol`, `freeSixPlanePlaqSymbol`,
   `electricToronSeamCov`, `su2MixedPlaqLogCurv`,
   `freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split`,
   `electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7`,
   `unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave`):**
   - Exact discrete 4D Brillouin-zone cancellation `freeSixPlanePlaqSymbol pSq = 3` for all
     `∑ α, pSq α ≠ 0` between directional electric (`(3, 0)` vs `(1, 2)`) and magnetic symbols,
     leaving exact `L`-independent 1-loop zero-mode slope `(3 * dim_g) / (2 * β)`.
   - Pointwise-in-`t` `62.41(2)` refutation of `O((k + 1) / L_k^7)` at `t = 0` by the
     zero-momentum electric toron (`c_R^2 dim_g / (512 β^2 L_k^6)`) paired with exact `t ∈ [0, 1]`
     interval integration `∫_0^1 electricToronSeamCov dt = c_R^2 dim_g / (256 β^2 L^6 N_0) ≤
     c_R^2 dim_g / (256 β^2 L^7)` for all `1 ≤ L ≤ N_0`.
   - Post-bulk floor weakening of `CWCS1a` via `carrier_far` (restricting `hslope` to
     `β_floor ≤ β` above any single cold box `swapDefect4D β_floor M₀ ≤ 1 / 80` on `32 * M₀`,
     bypassing `SU(n ≥ 5)`'s finite `β_bulk(n)` transition) paired with exact `HasDerivAt`
     verification that fundamental `SU(2)` (`β_A ≤ 0`) has `su2MixedPlaqLogCurv β_A u ≤ -1` on
     `(-1, 1)` whereas Bhanot–Creutz (`1 / 8 < β_A`) flips convex `0 < su2MixedPlaqLogCurv β_A 0`.
3. **`ASGK3` (`klineCanonFluctKer4D`, `klineBalabanEpsilon4D`, `gradedKPSqLogCutoff`,
   `klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881`,
   `gradedKP_sqMargin_logCutoff_and_untruncated_tail_absorption`,
   `KlineCoarseSymanzikKPMatchHyp`,
   `klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch`):**
   - Exact cancellation of `wilsonBoltzmann4D * klineGlobalBlockKer4D` under
     `klineCanonFluctKer4D` (retiring `q_h`, `q_f`, `hqh_cont`, `hqh_pos`, `hqf_cont`, `hqf_pos`,
     and the fine `∀ U ∈ Ω_sf(ε)` quantifier from `KlineGradedKPEntranceHyp`), paired with the
     Bałaban `O((log β) / β)` window `klineBalabanEpsilon4D` discharging `htail_cap ≤ 1 / 2881`
     unconditionally for all `1 ≤ β`, `1 ≤ L_half` while `β * ε^2 ≤ C_log^2 / √β`.
   - Unconditional dyadic existence of `L_half = 2^m` and logarithmic cutoff
     `K_s = gradedKPSqLogCutoff L_half A ρ` satisfying `128 * K_s^2 ≤ 2 * L_half` and uniform
     `k ∈ (K_s, K_max]` polymer truncation error `≤ 1 / 1440`, welding `7 / 480 + 1 / 1440 =
     11 / 720` so `KlineCoarseSymanzikKPMatchHyp F → KlineGradedKPEntranceHyp F → UnboundedCold`.
4. **`ASGK4` (`klineZeroWire_antiCheat_requires_fineCold_4D`,
   `asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor`):**
   - `62.41(2)` anti-cheat theorem proving `klineGlobalBlockKer4D G s 0 U V = 1` and that matching
     at `a = 0, β_eff = 0, c_rect = 0, w = 0` with one shared `c_bulk` and
     `2 * η_h + η_f ≤ 11 / 720` forces `swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45`.
   - Concrete unconditional `SU(2)` (`SUNGroup 2`) and `#P1 SU(3)` (`SUNGroup 3`) verification
     across all four sections, plus `¬ SimplyConnectedSpace (SONGroup 3)`.

## Attribution (`W = 0` on classical tools)

Cubic `S_4` lattice rotation invariance, discrete Brillouin-zone projection, Fundamental Theorem
of Calculus interval integration, single-plaquette `SU(2)` Haar curvature, and geometric tail
bounds are classical (`W = 0`); only their Lean 4 formalization and exact composition with
`ymExpect4D`, `swapDefect4D`, `localShift`, `defectSlope`, and `KlineGradedKPEntranceHyp` are
earned here.

## What this file does not prove

- `ASGK1a`'s spectral rate bound takes a nonneg mode lower bound and spatial exponential decay on
  `boxFull4D L` as hypotheses; neither spatial exponential decay nor a positive mass gap is proved
  here for Wilson's measure above strong coupling.
- `ASGK2a` and `ASGK2b` prove algebraic and 1D interval-integral identities for the Gaussian
  Brillouin-zone symbol and electric-toron seam kernel; `ASGK2c` takes `hslope` above `β_floor` as
  a hypothesis and proves single-plaquette `SU(2)` class-angle concavity without upgrading it to a
  4D collective non-perturbative bound.
- `KlineCoarseSymanzikKPMatchHyp` remains an explicit open hypothesis in `ASGK3c`: no theorem in
  this file proves that raw 4D fine-link integration `klineSmallFieldEffBoltzmann4D` at large bare
  coupling `β → +∞` matches a coarse Symanzik + graded Kotecký–Preiss weight inside
  `gradedKPDobrushinAlpha ≤ 1 / 2` (and `ASGK4a` proves `a = 0` cannot bypass fine coldness).
- **`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

open MeasureTheory Set Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys Aperanton.WilsonTimeSymmetries4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

noncomputable section

/-! ## Section 1 (`ASGK1`): `S_4` Axis-Swap Symmetry on `boxFull4D L`, `(2, 3)`-Slice Connected
Covariance & Spectral Rate Transfer, and `3 + 3` Electric-Magnetic `localShift` Split -/

/-- Connected Wilson covariance `E[F * H] - E[F] * E[H]` on a 4D periodic torus `N`. -/
def ymCov4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U) - ymExpect4D G s β N F * ymExpect4D G s β N H

/-- Canonical `(0, 1)` electric plaquette plane in `4D`. -/
def plane01_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(0, 1), by decide⟩

/-- Canonical `(2, 3)` magnetic plaquette plane in `4D` (fixed pointwise by `Equiv.swap 0 1`). -/
def plane23_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(2, 3), by decide⟩

private def plane02_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(0, 2), by decide⟩
private def plane03_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(0, 3), by decide⟩
private def plane12_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(1, 2), by decide⟩
private def plane13_4D : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(1, 3), by decide⟩

private lemma sum_orientedPlanes4D_eq_six (f : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) :
    (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f pq) =
      f plane01_4D + f plane02_4D + f plane03_4D +
        f plane12_4D + f plane13_4D + f plane23_4D := by
  have huniv : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
      {plane01_4D, plane02_4D, plane03_4D, plane12_4D, plane13_4D, plane23_4D} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- Explicit site constructor `(x₀, x₁, x₂, x₃) ↦ Site4D (boxFull4D L)` on `(2L)^4`. -/
def mkSiteFull4D {L : ℕ} (x₀ x₁ x₂ x₃ : ZMod (2 * L)) : Site4D (boxFull4D L)
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

private lemma boxFullCompat (L : ℕ) (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    boxFull4D L ((ofPerm σ).perm μ) = boxFull4D L μ := by
  have hfull : ∀ ν : Fin 4, boxFull4D L ν = 2 * L := fun ν ↦ by fin_cases ν <;> rfl
  exact (hfull _).trans (hfull _).symm

/-- Action of any axis permutation `σ : Equiv.Perm (Fin 4)` on `Link4D (boxFull4D L) → G`. -/
def actPermBoxFull4D {G : Type*} [Group G] {L : ℕ} (σ : Equiv.Perm (Fin 4))
    (U : Link4D (boxFull4D L) → G) : Link4D (boxFull4D L) → G :=
  actConf (ofPerm σ) (boxFullCompat L σ) U

/-- Transverse `(x₂, x₃)`-averaged `(2, 3)`-plaquette observable at `(x₀, x₁)` on `boxFull4D L`. -/
def transverse23PlaqAvg {G : Type*} [Group G] (s : G → ℝ) (L : ℕ) [NeZero L]
    (x₀ x₁ : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G) : ℝ :=
  (((2 * L : ℕ) : ℝ) ^ 2)⁻¹ *
    ∑ x₂ : ZMod (2 * L), ∑ x₃ : ZMod (2 * L),
      s (plaquetteHolonomy4D U (mkSiteFull4D x₀ x₁ x₂ x₃, plane23_4D))

/-- Temporal-slice (`x₀ = d`) `(2, 3)`-plaquette average across `x₁, x₂, x₃` on `boxFull4D L`. -/
def timeSlice23Obs {G : Type*} [Group G] (s : G → ℝ) (L : ℕ) [NeZero L]
    (d : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G) : ℝ :=
  ((2 * L : ℕ) : ℝ)⁻¹ * ∑ x₁ : ZMod (2 * L), transverse23PlaqAvg s L d x₁ U

/-- Spatial-`x₁` slice (`x₁ = d`) `(2, 3)`-plaquette average across `x₀, x₂, x₃` on
`boxFull4D L`. -/
def space1Slice23Obs {G : Type*} [Group G] (s : G → ℝ) (L : ℕ) [NeZero L]
    (d : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G) : ℝ :=
  ((2 * L : ℕ) : ℝ)⁻¹ * ∑ x₀ : ZMod (2 * L), transverse23PlaqAvg s L x₀ d U

private lemma plaquetteHolonomy4D_actConf_ofPerm_raw {G : Type*} [Group G]
    (σ : Equiv.Perm (Fin 4)) {N N' : Fin 4 → ℕ} (h : ∀ μ, N ((ofPerm σ).perm μ) = N' μ)
    (U : Link4D N → G) (y : Site4D N') (α γ : Fin 4) (hαγ : α < γ) :
    plaquetteHolonomy4D (actConf (ofPerm σ) h U) (y, ⟨(α, γ), hαγ⟩) =
      let x := actSite (ofPerm σ)⁻¹ (invCompat h) y
      U (x, σ α) * U (shiftSite4D x (σ α), σ γ) *
        (U (shiftSite4D x (σ γ), σ α))⁻¹ * (U (x, σ γ))⁻¹ := by
  set x : Site4D N := actSite (ofPerm σ)⁻¹ (invCompat h) y
  have hpull_shift : ∀ c : Fin 4,
      actSite (ofPerm σ)⁻¹ (invCompat h) (shiftSite4D y c) = shiftSite4D x (σ c) := fun c ↦ by
    have hfw : actSite (ofPerm σ) h (shiftSite4D x (σ c)) = shiftSite4D y c := by
      have hupd := actSite_update_add (ofPerm σ) h x c 1
      rw [zmodCast_one (h c)] at hupd
      simp only [ofPerm_perm, ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true] at hupd
      change actSite (ofPerm σ) h (shiftSite4D x (σ c)) =
        shiftSite4D (actSite (ofPerm σ) h x) c at hupd
      rwa [actSite_inv_right (ofPerm σ) h y] at hupd
    rw [← hfw, actSite_inv_left (ofPerm σ) h]
  have hlink : ∀ (z : Site4D N') (c : Fin 4),
      actConf (ofPerm σ) h U (z, c) =
        U (actSite (ofPerm σ)⁻¹ (invCompat h) z, σ c) := fun z c ↦ by
    simp [actConf, pullLink]
  simp only [plaquetteHolonomy4D, hlink, hpull_shift]
  rfl

private lemma actSite_inv_ofPerm_zero {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)]
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ, N ((ofPerm σ).perm μ) = N' μ) :
    actSite (ofPerm σ)⁻¹ (invCompat h) (0 : Site4D N') = (0 : Site4D N) := by
  funext μ
  rw [actSite_apply]
  have hneg : (ofPerm σ)⁻¹.neg μ = false := by rw [← ofPerm_inv]; rfl
  simp only [hneg, ↓reduceIte, Bool.false_eq_true]
  exact zmodCast_zero _

private lemma ymExpect4D_origin_plaq_ofPerm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ, N ((ofPerm σ).perm μ) = N μ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (pq₁ pq₂ : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (h_eq : (σ pq₁.1.1 = pq₂.1.1 ∧ σ pq₁.1.2 = pq₂.1.2) ∨
      (σ pq₁.1.1 = pq₂.1.2 ∧ σ pq₁.1.2 = pq₂.1.1)) :
    ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (0, pq₁))) =
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (0, pq₂))) := by
  rcases pq₁ with ⟨⟨α, γ⟩, hαγ⟩
  rcases pq₂ with ⟨⟨a, b⟩, hab⟩
  dsimp only at h_eq
  have hact := ymExpect4D_actConf G (ofPerm σ) h hs_conj hs_inv β
    (fun U ↦ s (plaquetteHolonomy4D U (0, ⟨(α, γ), hαγ⟩)))
  have hx0 : actSite (ofPerm σ)⁻¹ (invCompat h) (0 : Site4D N) = (0 : Site4D N) :=
    actSite_inv_ofPerm_zero σ h
  rw [hact]
  congr 1; funext U
  rw [plaquetteHolonomy4D_actConf_ofPerm_raw σ h U 0 α γ hαγ]
  dsimp only
  rw [hx0]
  rcases h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    have hinv_hol : U (0, b) * U (shiftSite4D 0 b, a) *
          (U (shiftSite4D 0 a, b))⁻¹ * (U (0, a))⁻¹ =
        (U (0, a) * U (shiftSite4D 0 a, b) *
          (U (shiftSite4D 0 b, a))⁻¹ * (U (0, b))⁻¹)⁻¹ := by
      group
    rw [hinv_hol, hs_inv]
    rfl

private lemma actSite_swap01_mkSiteFull4D {L : ℕ} (x₀ x₁ x₂ x₃ : ZMod (2 * L)) :
    actSite (ofPerm (Equiv.swap (0 : Fin 4) 1))⁻¹
      (invCompat (boxFullCompat L (Equiv.swap 0 1)))
      (mkSiteFull4D x₀ x₁ x₂ x₃) = mkSiteFull4D x₁ x₀ x₂ x₃ := by
  funext μ
  rw [actSite_apply]
  have hneg : (ofPerm (Equiv.swap (0 : Fin 4) 1))⁻¹.neg μ = false := by
    rw [← ofPerm_inv]; rfl
  simp only [hneg, ↓reduceIte, Bool.false_eq_true]
  fin_cases μ <;> exact zmodCast_proof_irrel _ rfl _

/-- **`ASGK1a` (`axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer`, `#77` §1.1).**
1. Pointwise `Equiv.swap 0 1` equivariance on `boxFull4D L = (2L)^4` exchanging `timeSlice23Obs`
   and `space1Slice23Obs` for all `d : ZMod (2 * L)` and all link configurations `U`;
2. Exact `ymExpect4D` mean and connected `ymCov4D` equality between `x₀`-separated temporal
   slices and `x₁`-separated spatial slices on `boxFull4D L`;
3. Spatial-to-temporal spectral decay rate transfer: if a nonneg finite mode family `(w, r)`
   (`0 ≤ w j`, `0 ≤ r j`, `0 ≤ Z_wrap`) lower-bounds `ymCov4D ... (timeSlice23Obs 0)
   (timeSlice23Obs d)` for all `1 ≤ d ≤ L` and spatial slice covariance decays as
   `C_sp * exp(-m_sp * d)`, then `r i ≤ exp(-m_sp)` for every coupled mode `0 < w i`. -/
theorem axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) :
    (∀ (L : ℕ) [NeZero L] (d : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G),
      timeSlice23Obs s L d (actPermBoxFull4D (Equiv.swap 0 1) U) = space1Slice23Obs s L d U ∧
      space1Slice23Obs s L d (actPermBoxFull4D (Equiv.swap 0 1) U) = timeSlice23Obs s L d U) ∧
    (∀ (L : ℕ) [NeZero L] (d : ZMod (2 * L)),
      ymExpect4D G s β (boxFull4D L) (timeSlice23Obs s L d) =
        ymExpect4D G s β (boxFull4D L) (space1Slice23Obs s L d) ∧
      ymCov4D G s β (boxFull4D L) (timeSlice23Obs s L 0) (timeSlice23Obs s L d) =
        ymCov4D G s β (boxFull4D L) (space1Slice23Obs s L 0) (space1Slice23Obs s L d)) ∧
    (∀ {ι : Type*} [Fintype ι] {w r : ι → ℝ} {Z_wrap C_sp m_sp : ℝ},
      (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ r j) → 0 ≤ Z_wrap →
      (∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
        (∑ j : ι, w j * (r j) ^ d) / (1 + Z_wrap) ≤
          ymCov4D G s β (boxFull4D L) (timeSlice23Obs s L 0)
            (timeSlice23Obs s L (d : ZMod (2 * L)))) →
      (∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
        ymCov4D G s β (boxFull4D L) (space1Slice23Obs s L 0)
          (space1Slice23Obs s L (d : ZMod (2 * L))) ≤
          C_sp * Real.exp (-m_sp * (d : ℝ))) →
      ∀ i : ι, 0 < w i → r i ≤ Real.exp (-m_sp)) := by
  have htr : ∀ (L : ℕ) [NeZero L] (a b : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G),
      transverse23PlaqAvg s L a b (actPermBoxFull4D (Equiv.swap 0 1) U) =
        transverse23PlaqAvg s L b a U := by
    intro L _ a b U
    unfold transverse23PlaqAvg actPermBoxFull4D plane23_4D
    congr 1
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦ ?_
    rw [plaquetteHolonomy4D_actConf_ofPerm_raw (Equiv.swap 0 1)
      (boxFullCompat L (Equiv.swap 0 1)) U (mkSiteFull4D a b x₂ x₃) 2 3 (by decide)]
    dsimp only
    rw [actSite_swap01_mkSiteFull4D a b x₂ x₃]
    have hs2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have hs3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [hs2, hs3]
    rfl
  have hpt : ∀ (L : ℕ) [NeZero L] (d : ZMod (2 * L)) (U : Link4D (boxFull4D L) → G),
      timeSlice23Obs s L d (actPermBoxFull4D (Equiv.swap 0 1) U) = space1Slice23Obs s L d U ∧
      space1Slice23Obs s L d (actPermBoxFull4D (Equiv.swap 0 1) U) = timeSlice23Obs s L d U := by
    intro L _ d U
    refine ⟨?_, ?_⟩
    · unfold timeSlice23Obs space1Slice23Obs
      congr 1; exact Finset.sum_congr rfl fun x₁ _ ↦ htr L d x₁ U
    · unfold space1Slice23Obs timeSlice23Obs
      congr 1; exact Finset.sum_congr rfl fun x₀ _ ↦ htr L x₀ d U
  have hcov : ∀ (L : ℕ) [NeZero L] (d : ZMod (2 * L)),
      ymExpect4D G s β (boxFull4D L) (timeSlice23Obs s L d) =
        ymExpect4D G s β (boxFull4D L) (space1Slice23Obs s L d) ∧
      ymCov4D G s β (boxFull4D L) (timeSlice23Obs s L 0) (timeSlice23Obs s L d) =
        ymCov4D G s β (boxFull4D L) (space1Slice23Obs s L 0) (space1Slice23Obs s L d) := by
    intro L _ d
    have hm : ∀ c : ZMod (2 * L),
        ymExpect4D G s β (boxFull4D L) (timeSlice23Obs s L c) =
          ymExpect4D G s β (boxFull4D L) (space1Slice23Obs s L c) := fun c ↦ by
      rw [ymExpect4D_actConf G (ofPerm (Equiv.swap 0 1)) (boxFullCompat L (Equiv.swap 0 1))
        hs_conj hs_inv β (timeSlice23Obs s L c)]
      congr 1; funext U; exact (hpt L c U).1
    refine ⟨hm d, ?_⟩
    unfold ymCov4D
    rw [hm 0, hm d]
    congr 1
    rw [ymExpect4D_actConf G (ofPerm (Equiv.swap 0 1)) (boxFullCompat L (Equiv.swap 0 1))
      hs_conj hs_inv β (fun U ↦ timeSlice23Obs s L 0 U * timeSlice23Obs s L d U)]
    congr 1; funext U
    change timeSlice23Obs s L 0 (actPermBoxFull4D (Equiv.swap 0 1) U) *
        timeSlice23Obs s L d (actPermBoxFull4D (Equiv.swap 0 1) U) =
      space1Slice23Obs s L 0 U * space1Slice23Obs s L d U
    rw [(hpt L 0 U).1, (hpt L d U).1]
  refine ⟨hpt, hcov, ?_⟩
  intro ι _ w r Z_wrap C_sp m_sp hw_nn hr_nn hZ_nn hspec hsp_bd i hwi
  by_contra hgt_r
  have hlt_r : Real.exp (-m_sp) < r i := not_le.mp hgt_r
  set q : ℝ := r i * Real.exp m_sp
  have hq_gt1 : 1 < q := by
    have hm1 : Real.exp (-m_sp) * Real.exp m_sp = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_right hlt_r (Real.exp_pos m_sp)
    rwa [hm1] at hmul
  set δ : ℝ := q - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hq_gt1
  set M_cap : ℝ := max 0 (C_sp * (1 + Z_wrap) / w i)
  let d : ℕ := Nat.ceil (M_cap / δ) + 1
  have hd1 : 1 ≤ d := by omega
  let : NeZero d := ⟨by omega⟩
  have h1Z_pos : 0 < 1 + Z_wrap := by linarith
  have hsingle : w i * (r i) ^ d ≤ ∑ j : ι, w j * (r j) ^ d :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_nn j) (pow_nonneg (hr_nn j) d))
      (Finset.mem_univ i)
  have hchain : (w i * (r i) ^ d) / (1 + Z_wrap) ≤ C_sp * Real.exp (-m_sp * (d : ℝ)) := by
    calc (w i * (r i) ^ d) / (1 + Z_wrap)
        ≤ (∑ j : ι, w j * (r j) ^ d) / (1 + Z_wrap) :=
          div_le_div_of_nonneg_right hsingle h1Z_pos.le
      _ ≤ ymCov4D G s β (boxFull4D d) (timeSlice23Obs s d 0)
            (timeSlice23Obs s d (d : ZMod (2 * d))) := hspec d d hd1 le_rfl
      _ = ymCov4D G s β (boxFull4D d) (space1Slice23Obs s d 0)
            (space1Slice23Obs s d (d : ZMod (2 * d))) := (hcov d (d : ZMod (2 * d))).2
      _ ≤ C_sp * Real.exp (-m_sp * (d : ℝ)) := hsp_bd d d hd1 le_rfl
  have hqd_le : q ^ d ≤ M_cap := by
    have hexp_d : Real.exp (-m_sp * (d : ℝ)) * (Real.exp m_sp) ^ d = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have hz : -m_sp * (d : ℝ) + (d : ℝ) * m_sp = 0 := by ring
      rw [hz, Real.exp_zero]
    have hmul1 := (div_le_iff₀ h1Z_pos).mp hchain
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (Real.exp_pos m_sp).le d)
    have hlhs : w i * (r i) ^ d * (Real.exp m_sp) ^ d = w i * q ^ d := by
      dsimp only [q]; rw [mul_pow]; ring
    have hrhs : C_sp * Real.exp (-m_sp * (d : ℝ)) * (1 + Z_wrap) * (Real.exp m_sp) ^ d =
        C_sp * (1 + Z_wrap) * (Real.exp (-m_sp * (d : ℝ)) * (Real.exp m_sp) ^ d) := by ring
    rw [hlhs, hrhs, hexp_d, mul_one] at hmul2
    exact ((le_div_iff₀' hwi).mpr hmul2).trans (le_max_right 0 _)
  have hbern : 1 + (d : ℝ) * δ ≤ q ^ d := by
    have hq_eq : q = 1 + δ := by dsimp only [δ]; ring
    rw [hq_eq]
    exact one_add_mul_le_pow (by linarith) d
  have hd_gt : M_cap < (d : ℝ) * δ := by
    have hc : M_cap / δ ≤ ((Nat.ceil (M_cap / δ) : ℕ) : ℝ) := Nat.le_ceil _
    have hlt1 : M_cap / δ < (d : ℝ) := by dsimp only [d]; push_cast; linarith
    exact (div_lt_iff₀ hδ_pos).mp hlt1
  linarith

private lemma boxHalfCompat_of_fix0 (L : ℕ) {σ : Equiv.Perm (Fin 4)} (h0 : σ 0 = 0)
    (μ : Fin 4) : boxHalf4D L ((ofPerm σ).perm μ) = boxHalf4D L μ := by
  change boxHalf4D L (σ μ) = boxHalf4D L μ
  by_cases hμ : μ = 0
  · subst hμ; rw [h0]
  · have hσμ : σ μ ≠ 0 := fun e ↦ hμ (σ.injective (e.trans h0.symm))
    have hsp : ∀ ν : Fin 4, ν ≠ 0 → boxHalf4D L ν = 2 * L := fun ν hν ↦ by
      fin_cases ν
      · exact absurd rfl hν
      · rfl
      · rfl
      · rfl
    exact (hsp (σ μ) hσμ).trans (hsp μ hμ).symm

/-- **`ASGK1b` (`localShift_and_defectSlope_eq_three_elec_add_three_mag`).**
Exact non-perturbative `S_4` / `S_3` 2-orbit reduction on `ymExpect4D`:
1. On `boxFull4D L` (`[NeZero L]`), all 6 oriented planes have identical `ymExpect4D` mean
   plaquette at `0` (equal to both `plane01_4D` and `plane23_4D`);
2. On `boxHalf4D L` (`[NeZero L]`), all 3 electric planes `(0, 1), (0, 2), (0, 3)` equal
   `plane01_4D` and all 3 magnetic planes `(1, 2), (1, 3), (2, 3)` equal `plane23_4D`;
3. For every `0 < L` (`[NeZero L]`), `localShift s β L = 3 * Δ_elec + 3 * Δ_mag` and
   `defectSlope s β L = 48 * L^4 * (Δ_elec + Δ_mag)`. -/
theorem localShift_and_defectSlope_eq_three_elec_add_three_mag
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (L : ℕ) [NeZero L] :
    (∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) =
        ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))) ∧
    ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) =
      ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) ∧
    localShift s β L =
      3 * (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))) +
      3 * (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))) ∧
    defectSlope s β L =
      48 * (L : ℝ) ^ 4 *
        ((ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))) +
         (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))))) := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hf_01 : ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 0 2 * Equiv.swap 1 3)
      (boxFullCompat L _) hs_conj hs_inv β plane23_4D plane01_4D (by decide)
  have hf_02 : ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane02_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 0 3)
      (boxFullCompat L _) hs_conj hs_inv β plane23_4D plane02_4D (by decide)
  have hf_03 : ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane03_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 0 2)
      (boxFullCompat L _) hs_conj hs_inv β plane23_4D plane03_4D (by decide)
  have hf_12 : ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane12_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 3)
      (boxFullCompat L _) hs_conj hs_inv β plane23_4D plane12_4D (by decide)
  have hf_13 : ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxFull4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane13_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 2)
      (boxFullCompat L _) hs_conj hs_inv β plane23_4D plane13_4D (by decide)
  have hfull_all : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, pq))) =
        ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) := by
    intro pq
    have hmem : pq ∈ ({plane01_4D, plane02_4D, plane03_4D,
        plane12_4D, plane13_4D, plane23_4D} : Finset _) := by
      have huniv : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
          {plane01_4D, plane02_4D, plane03_4D, plane12_4D, plane13_4D, plane23_4D} := by decide
      rw [← huniv]; exact Finset.mem_univ pq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf_01.symm
    · exact hf_02.symm
    · exact hf_03.symm
    · exact hf_12.symm
    · exact hf_13.symm
    · rfl
  have hh_02 : ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) =
      ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane02_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 2)
      (boxHalfCompat_of_fix0 L (by decide)) hs_conj hs_inv β plane01_4D plane02_4D (by decide)
  have hh_03 : ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) =
      ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane03_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 3)
      (boxHalfCompat_of_fix0 L (by decide)) hs_conj hs_inv β plane01_4D plane03_4D (by decide)
  have hh_12 : ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane12_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 3)
      (boxHalfCompat_of_fix0 L (by decide)) hs_conj hs_inv β plane23_4D plane12_4D (by decide)
  have hh_13 : ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
      ymExpect4D G s β (boxHalf4D L)
      (fun U ↦ s (plaquetteHolonomy4D U (0, plane13_4D))) :=
    ymExpect4D_origin_plaq_ofPerm (Equiv.swap 1 2)
      (boxHalfCompat_of_fix0 L (by decide)) hs_conj hs_inv β plane23_4D plane13_4D (by decide)
  have hls : localShift s β L =
      3 * (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))) +
      3 * (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))) := by
    rw [localShift_of_pos s β hL_pos, sum_orientedPlanes4D_eq_six]
    rw [← hh_02, ← hh_03, ← hh_12, ← hh_13,
      hfull_all plane01_4D, hfull_all plane02_4D, hfull_all plane03_4D,
      hfull_all plane12_4D, hfull_all plane13_4D]
    ring
  have hds : defectSlope s β L =
      48 * (L : ℝ) ^ 4 *
        ((ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))) +
         (ymExpect4D G s β (boxHalf4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L)
            (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))))) := by
    rw [defectSlope_eq_localShift hs β L, hls]
    ring
  exact ⟨hfull_all, hf_01.symm, hls, hds⟩

/-! ## Section 2 (`ASGK2`): Discrete 4D 6-Plane Dipole Cancellation (`= 3`), `t = 0` vs
`t ∈ [0, 1]` Electric-Toron Seam Integral, & Post-Bulk Slope / `SU(2)` Log-Concavity -/

/-- Sum of free-field Fourier field-strength trace symbols across the 3 electric planes
`(0, 1), (0, 2), (0, 3)` at lattice momentum squares `pSq : Fin 4 → ℝ`. -/
def freeElectricPlaqSymbol (pSq : Fin 4 → ℝ) : ℝ :=
  (3 * pSq 0 + pSq 1 + pSq 2 + pSq 3) / (∑ α : Fin 4, pSq α)

/-- Sum of free-field Fourier field-strength trace symbols across the 3 magnetic planes
`(1, 2), (1, 3), (2, 3)` at lattice momentum squares `pSq : Fin 4 → ℝ`. -/
def freeMagneticPlaqSymbol (pSq : Fin 4 → ℝ) : ℝ :=
  (2 * (pSq 1 + pSq 2 + pSq 3)) / (∑ α : Fin 4, pSq α)

/-- Total 6-plane free-field Fourier field-strength trace symbol
`(∑_{μ < ν} (pSq μ + pSq ν)) / (∑_α pSq α)` on the 4D Brillouin zone. -/
def freeSixPlanePlaqSymbol (pSq : Fin 4 → ℝ) : ℝ :=
  (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (pSq pq.1.1 + pSq pq.1.2)) /
    (∑ α : Fin 4, pSq α)

/-- Zero-spatial-momentum (`p_sp = 0`) electric-toron seam covariance kernel along `t ∈ [0, 1]`
on `cylinderBox N₀ L` (`#77` §1.2 Eq. (65)). -/
def electricToronSeamCov (c_R : ℝ) (dim_g N₀ L : ℕ) (β t : ℝ) : ℝ :=
  (c_R ^ 2 * (dim_g : ℝ)) /
    (128 * β ^ 2 * (L : ℝ) ^ 6 * (((N₀ : ℝ) - 2) * t + 2) ^ 2)

/-- Second derivative `f''(u) = 8 β_A - (1 + u^2) / (1 - u^2)^2` of the single-plaquette `SU(2)`
fundamental+adjoint class-angle log-density `2 β_F u + 4 β_A u^2 + (1/2) log(1 - u^2)`. -/
def su2MixedPlaqLogCurv (β_A u : ℝ) : ℝ :=
  8 * β_A - (1 + u ^ 2) / (1 - u ^ 2) ^ 2

/-- **`ASGK2a` (`freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split`, `#77` §1.2(1)).**
1. Exact additive split `freeSixPlanePlaqSymbol pSq = freeElectricPlaqSymbol pSq +
   freeMagneticPlaqSymbol pSq` for all `pSq : Fin 4 → ℝ`;
2. Exact Brillouin-zone constancy `freeSixPlanePlaqSymbol pSq = 3` whenever `∑ α, pSq α ≠ 0`
   (cancelling all `p ≠ 0` `O(|x|^{-4})` dipole anisotropy), whereas electric and magnetic sub-sums
   separately vary from `(3, 0)` at `![q, 0, 0, 0]` to `(1, 2)` at `![0, q, 0, 0]` (`q ≠ 0`);
3. Resulting `L`-independent 1-loop zero-mode slope `(3 * dim_g) / (2 * β)` across `8 * L^4` vs
   `16 * L^4`. -/
theorem freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split :
    (∀ pSq : Fin 4 → ℝ,
      freeSixPlanePlaqSymbol pSq =
        freeElectricPlaqSymbol pSq + freeMagneticPlaqSymbol pSq) ∧
    (∀ pSq : Fin 4 → ℝ, (∑ α : Fin 4, pSq α) ≠ 0 → freeSixPlanePlaqSymbol pSq = 3) ∧
    (∀ {q : ℝ}, q ≠ 0 →
      freeElectricPlaqSymbol ![q, 0, 0, 0] = 3 ∧
      freeMagneticPlaqSymbol ![q, 0, 0, 0] = 0 ∧
      freeElectricPlaqSymbol ![0, q, 0, 0] = 1 ∧
      freeMagneticPlaqSymbol ![0, q, 0, 0] = 2) ∧
    (∀ (dim_g L : ℕ) {β : ℝ}, 1 ≤ L → β ≠ 0 →
      16 * (L : ℝ) ^ 4 *
        ((3 * (dim_g : ℝ)) / (2 * β * (8 * (L : ℝ) ^ 4)) -
         (3 * (dim_g : ℝ)) / (2 * β * (16 * (L : ℝ) ^ 4))) =
        (3 * (dim_g : ℝ)) / (2 * β)) := by
  have hnum : ∀ pSq : Fin 4 → ℝ,
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (pSq pq.1.1 + pSq pq.1.2)) =
        3 * (∑ α : Fin 4, pSq α) := by
    intro pSq
    rw [sum_orientedPlanes4D_eq_six, Fin.sum_univ_four]
    dsimp only [plane01_4D, plane02_4D, plane03_4D, plane12_4D, plane13_4D, plane23_4D]
    ring
  refine ⟨fun pSq ↦ ?_, fun pSq hne ↦ ?_, fun {q} hq ↦ ?_, fun dim_g L {β} hL hβ ↦ ?_⟩
  · unfold freeSixPlanePlaqSymbol freeElectricPlaqSymbol freeMagneticPlaqSymbol
    rw [hnum pSq, Fin.sum_univ_four]
    ring
  · unfold freeSixPlanePlaqSymbol
    rw [hnum pSq, mul_div_cancel_right₀ 3 hne]
  · unfold freeElectricPlaqSymbol freeMagneticPlaqSymbol
    have ht0 : (![q, 0, 0, 0] : Fin 4 → ℝ) 0 = q := rfl
    have ht1 : (![q, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
    have ht2 : (![q, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
    have ht3 : (![q, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
    have hs0 : (![0, q, 0, 0] : Fin 4 → ℝ) 0 = 0 := rfl
    have hs1 : (![0, q, 0, 0] : Fin 4 → ℝ) 1 = q := rfl
    have hs2 : (![0, q, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
    have hs3 : (![0, q, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
    simp only [Fin.sum_univ_four, ht0, ht1, ht2, ht3, hs0, hs1, hs2, hs3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hq]; ring
    · simp
    · field_simp [hq]; ring
    · field_simp [hq]; ring
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL4_ne : (L : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hL_pos.ne'
    field_simp [hβ, hL4_ne]
    ring

/-- **`ASGK2b` (`electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7`, `#77` §1.2(2)).**
1. **`62.41(2)` Pointwise `t = 0` Refutation:** For every `c_R ≠ 0`, `1 ≤ dim_g`, `0 < β`,
   `1 ≤ M`, `N₀ : ℕ`, and **every** `C_pair : ℝ`, there exists `k : ℕ` such that at `L_k = 2^k * M`,
   `C_pair * ((k : ℝ) + 1) / (L_k : ℝ) ^ 7 < electricToronSeamCov c_R dim_g N₀ L_k β 0`;
2. **Exact `t ∈ [0, 1]` Interval Integral Recovery (`∀ 1 ≤ N₀`):**
   `∫ t in (0 : ℝ)..1, electricToronSeamCov c_R dim_g N₀ L β t =
     (c_R ^ 2 * dim_g) / (256 * β ^ 2 * L ^ 6 * N₀)`,
   and when `1 ≤ L ≤ N₀` and `0 < β`,
   `|∫ t in (0 : ℝ)..1, electricToronSeamCov c_R dim_g N₀ L β t| ≤
     (c_R ^ 2 * dim_g) / (256 * β ^ 2 * L ^ 7)`. -/
theorem electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7 :
    (∀ {c_R β : ℝ} {dim_g M : ℕ} (N₀ : ℕ),
      c_R ≠ 0 → 1 ≤ dim_g → 0 < β → 1 ≤ M →
      ∀ C_pair : ℝ, ∃ k : ℕ,
        C_pair * ((k : ℝ) + 1) / ((2 ^ k * M : ℕ) : ℝ) ^ 7 <
          electricToronSeamCov c_R dim_g N₀ (2 ^ k * M) β 0) ∧
    (∀ (c_R β : ℝ) (dim_g N₀ L : ℕ), 1 ≤ N₀ →
      (∫ t in (0 : ℝ)..1, electricToronSeamCov c_R dim_g N₀ L β t) =
        (c_R ^ 2 * (dim_g : ℝ)) / (256 * β ^ 2 * (L : ℝ) ^ 6 * (N₀ : ℝ))) ∧
    (∀ (c_R β : ℝ) (dim_g N₀ L : ℕ), 1 ≤ L → L ≤ N₀ → 0 < β →
      |∫ t in (0 : ℝ)..1, electricToronSeamCov c_R dim_g N₀ L β t| ≤
        (c_R ^ 2 * (dim_g : ℝ)) / (256 * β ^ 2 * (L : ℝ) ^ 7)) := by
  have hquad_aux : ∀ n : ℕ, n * (n + 1) ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases m with _ | _ | m'
      · decide
      · decide
      · have hlin : 2 * (m' + 3) ≤ (m' + 2) * (m' + 3) :=
          Nat.mul_le_mul_right (m' + 3) (by omega)
        have hpow : 2 * 2 ^ (m' + 2) + 2 * 2 ^ (m' + 2) = 2 * 2 ^ (m' + 3) := by
          rw [show m' + 3 = (m' + 2) + 1 by omega, pow_succ]
          ring
        calc (m' + 3) * (m' + 4)
            = (m' + 2) * (m' + 3) + 2 * (m' + 3) := by ring
          _ ≤ 2 * 2 ^ (m' + 2) + 2 * 2 ^ (m' + 2) := Nat.add_le_add ih (hlin.trans ih)
          _ = 2 * 2 ^ (m' + 3) := hpow
  have hint_core : ∀ N₀ : ℕ, 1 ≤ N₀ →
      (∫ t in (0 : ℝ)..1, (1 / (((N₀ : ℝ) - 2) * t + 2) ^ 2)) = 1 / (2 * (N₀ : ℝ)) := by
    intro N₀ hN₀
    have hN₀_r : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN₀
    let F : ℝ → ℝ := fun t ↦ t / (2 * (((N₀ : ℝ) - 2) * t + 2))
    let f' : ℝ → ℝ := fun t ↦ 1 / (((N₀ : ℝ) - 2) * t + 2) ^ 2
    have hden_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < ((N₀ : ℝ) - 2) * t + 2 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hrew : ((N₀ : ℝ) - 2) * t + 2 = (N₀ : ℝ) * t + 2 * (1 - t) := by ring
      rw [hrew]
      nlinarith [ht.1, ht.2]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' t) t := by
      intro t ht
      have hdp := hden_pos t ht
      have h2dp : (2 * (((N₀ : ℝ) - 2) * t + 2)) ≠ 0 := by linarith
      have hg : HasDerivAt (fun x : ℝ ↦ 2 * (((N₀ : ℝ) - 2) * x + 2))
          (2 * (((N₀ : ℝ) - 2) * 1)) t :=
        (((hasDerivAt_id t).const_mul ((N₀ : ℝ) - 2)).add_const 2).const_mul 2
      have hq := (hasDerivAt_id t).div hg h2dp
      exact hq.congr_deriv (by dsimp only [f', id]; field_simp [hdp.ne']; ring)
    have hf'_cont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
      refine continuousOn_const.div ?_ (fun t ht ↦ pow_ne_zero 2 (hden_pos t ht).ne')
      exact (((continuous_const.mul continuous_id).add continuous_const).pow 2).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_cont.intervalIntegrable
    rw [hftc]
    dsimp only [F]
    have hN₀_ne : (N₀ : ℝ) ≠ 0 := by linarith
    field_simp [hN₀_ne]
    ring
  have hint_full : ∀ (c_R β : ℝ) (dim_g N₀ L : ℕ), 1 ≤ N₀ →
      (∫ t in (0 : ℝ)..1, electricToronSeamCov c_R dim_g N₀ L β t) =
        (c_R ^ 2 * (dim_g : ℝ)) / (256 * β ^ 2 * (L : ℝ) ^ 6 * (N₀ : ℝ)) := by
    intro c_R β dim_g N₀ L hN₀
    set K_c : ℝ := (c_R ^ 2 * (dim_g : ℝ)) / (128 * β ^ 2 * (L : ℝ) ^ 6)
    have hfun : (fun t : ℝ ↦ electricToronSeamCov c_R dim_g N₀ L β t) =
        fun t ↦ K_c * (1 / (((N₀ : ℝ) - 2) * t + 2) ^ 2) := by
      funext t; unfold electricToronSeamCov; dsimp only [K_c]
      rw [div_mul_div_comm, mul_one]
    rw [hfun, intervalIntegral.integral_const_mul, hint_core N₀ hN₀]
    dsimp only [K_c]
    rw [div_mul_div_comm, mul_one]
    congr 1; ring
  refine ⟨?_, hint_full, ?_⟩
  · intro c_R β dim_g M N₀ hcR hdim hβ hM C_pair
    set A₀ : ℝ := (c_R ^ 2 * (dim_g : ℝ)) / (512 * β ^ 2)
    have hcR2 : 0 < c_R ^ 2 := sq_pos_of_ne_zero hcR
    have hdim_pos : (0 : ℝ) < (dim_g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA₀_pos : 0 < A₀ := by positivity
    let K_cap : ℕ := 2 * Nat.ceil (max 0 C_pair / A₀) + 2
    refine ⟨K_cap, ?_⟩
    set L_k : ℕ := 2 ^ K_cap * M
    have hLk_pos : 0 < L_k := Nat.mul_pos (pow_pos two_pos K_cap) (by omega)
    have hLk_r : (0 : ℝ) < (L_k : ℝ) := Nat.cast_pos.mpr hLk_pos
    have ht0 : electricToronSeamCov c_R dim_g N₀ L_k β 0 = A₀ / (L_k : ℝ) ^ 6 := by
      unfold electricToronSeamCov; dsimp only [A₀]; ring
    rw [ht0]
    have hquad_nat : K_cap * (K_cap + 1) ≤ 2 * L_k := by
      have h1 := hquad_aux K_cap
      have h2 : 2 * 2 ^ K_cap ≤ 2 * (2 ^ K_cap * M) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))
      exact h1.trans h2
    have hquad_r : ((K_cap : ℝ) / 2) * ((K_cap : ℝ) + 1) ≤ (L_k : ℝ) := by
      have hcast : (K_cap : ℝ) * ((K_cap : ℝ) + 1) ≤ 2 * (L_k : ℝ) := by exact_mod_cast hquad_nat
      linarith
    have hK_half_gt : C_pair / A₀ < (K_cap : ℝ) / 2 := by
      have hc1 : C_pair / A₀ ≤ max 0 C_pair / A₀ :=
        div_le_div_of_nonneg_right (le_max_right 0 C_pair) hA₀_pos.le
      have hc2 : max 0 C_pair / A₀ ≤ ((Nat.ceil (max 0 C_pair / A₀) : ℕ) : ℝ) := Nat.le_ceil _
      have hK_eq : (K_cap : ℝ) / 2 = ((Nat.ceil (max 0 C_pair / A₀) : ℕ) : ℝ) + 1 := by
        dsimp only [K_cap]; push_cast; ring
      linarith
    have hKp1_pos : (0 : ℝ) < (K_cap : ℝ) + 1 := by positivity
    have hnum_lt : C_pair * ((K_cap : ℝ) + 1) < A₀ * (L_k : ℝ) := by
      have h1 := (div_lt_iff₀ hA₀_pos).mp hK_half_gt
      have h2 := mul_lt_mul_of_pos_right h1 hKp1_pos
      have h3 := mul_le_mul_of_nonneg_left hquad_r hA₀_pos.le
      linarith [show (K_cap : ℝ) / 2 * A₀ * ((K_cap : ℝ) + 1) =
        A₀ * (((K_cap : ℝ) / 2) * ((K_cap : ℝ) + 1)) by ring]
    have hLk7_pos : (0 : ℝ) < (L_k : ℝ) ^ 7 := pow_pos hLk_r 7
    have hrew_rhs : A₀ / (L_k : ℝ) ^ 6 = (A₀ * (L_k : ℝ)) / (L_k : ℝ) ^ 7 := by
      field_simp [hLk_r.ne']
    rw [hrew_rhs]
    exact div_lt_div_of_pos_right hnum_lt hLk7_pos
  · intro c_R β dim_g N₀ L hL1 hLN₀ hβ
    rw [hint_full c_R β dim_g N₀ L (hL1.trans hLN₀)]
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL1
    have hLN_r : (L : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hLN₀
    have hnn : 0 ≤ (c_R ^ 2 * (dim_g : ℝ)) / (256 * β ^ 2 * (L : ℝ) ^ 6 * (N₀ : ℝ)) := by
      positivity
    rw [abs_of_nonneg hnn]
    have hden_pos : 0 < 256 * β ^ 2 * (L : ℝ) ^ 7 := by positivity
    have hden_le : 256 * β ^ 2 * (L : ℝ) ^ 7 ≤ 256 * β ^ 2 * (L : ℝ) ^ 6 * (N₀ : ℝ) := by
      have hpow7 : 256 * β ^ 2 * (L : ℝ) ^ 7 = (256 * β ^ 2 * (L : ℝ) ^ 6) * (L : ℝ) := by ring
      rw [hpow7]
      exact mul_le_mul_of_nonneg_left hLN_r (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- **`ASGK2c` (`unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave`,
`WAVE9` `UNB-L2` + `UNB-L1`).**
1. **Post-Bulk Floor Slope Reduction (`UNB-L2`):** Given ANY single cold box
   `swapDefect4D G L₀.carrier.wilsonPlaq β_floor M₀ ≤ 1 / 80` (`0 ≤ β_floor`, `0 < M₀`),
   `CWCS1a`'s linear-slope hypothesis only needs to hold for couplings `β_floor ≤ β` on the
   enlarged dyadic tower `2 ^ k * (32 * M₀)` (bypassing any finite-coupling bulk transition
   below `β_floor` such as `SU(n ≥ 5)`'s `β_bulk(n)`).
2. **`SU(2)` Fundamental Strict Log-Concavity vs Bhanot–Creutz Bimodality (`UNB-L1`):**
   Verifies via `HasDerivAt` twice that `2 β_F u + 4 β_A u^2 + (1/2) log(1 - u^2)` on `(-1, 1)`
   has exact second derivative `su2MixedPlaqLogCurv β_A u`, satisfying `≤ -1` everywhere on
   `(-1, 1)` for `β_A ≤ 0` while flipping strictly positive `0 < su2MixedPlaqLogCurv β_A 0` for
   `1 / 8 < β_A`. -/
theorem unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L₀ : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (_hM₀ : 0 < M₀)
      {β_floor : ℝ} (_hβ_fl : 0 ≤ β_floor)
      (_hcold_fl : swapDefect4D G L₀.carrier.wilsonPlaq β_floor M₀ ≤ 1 / 80)
      {C : ℝ → ℝ}
      (_hC_bdd : ∀ B : ℝ, β_floor ≤ B →
        ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β_floor B, C β ≤ c_B)
      (_hslope : ∀ (k : ℕ) (β : ℝ),
        β_floor ≤ β →
        lastColdOf G L₀ (2 ^ k * (32 * M₀)) ≤ β →
        swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (32 * M₀)) ≤ 1 / 75 →
        defectSlope L₀.carrier.wilsonPlaq β (2 ^ k * (32 * M₀)) ≤ C β * ((k : ℝ) + 1)),
      UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq)) ∧
    (∀ (β_F β_A : ℝ) {u : ℝ}, u ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun x : ℝ ↦ 2 * β_F * x + 4 * β_A * x ^ 2 + (1 / 2 : ℝ) * Real.log (1 - x ^ 2))
        (2 * β_F + 8 * β_A * u - u / (1 - u ^ 2)) u ∧
      HasDerivAt (fun x : ℝ ↦ 2 * β_F + 8 * β_A * x - x / (1 - x ^ 2))
        (su2MixedPlaqLogCurv β_A u) u ∧
      (β_A ≤ 0 → su2MixedPlaqLogCurv β_A u ≤ -1)) ∧
    (∀ {β_A : ℝ}, 1 / 8 < β_A → 0 < su2MixedPlaqLogCurv β_A 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ L₀ M₀ hM₀ β_floor _hβ_fl hcold_fl C hC_bdd hslope
    have hM32 : 0 < 32 * M₀ := by omega
    let C_ext : ℝ → ℝ := fun β ↦ if β_floor ≤ β then C β else 1
    refine unboundedCold_of_compact_bounded_linear_slopes G L₀ hM32 (C := C_ext)
      (fun B _ ↦ ?_) (fun k β hlast h75 ↦ ?_)
    · by_cases hflB : β_floor ≤ B
      · obtain ⟨c_B, hc_pos, hc_le⟩ := hC_bdd B hflB
        refine ⟨max c_B 1, lt_of_lt_of_le zero_lt_one (le_max_right c_B 1), fun β hβ ↦ ?_⟩
        dsimp only [C_ext]
        by_cases hflβ : β_floor ≤ β
        · rw [ite_eq_left hflβ]
          exact (hc_le β ⟨hflβ, hβ.2⟩).trans (le_max_left c_B 1)
        · rw [ite_eq_right hflβ]
          exact le_max_right c_B 1
      · refine ⟨1, zero_lt_one, fun β hβ ↦ ?_⟩
        dsimp only [C_ext]
        have hnot : ¬ β_floor ≤ β := fun hle ↦ hflB (hle.trans hβ.2)
        rw [ite_eq_right hnot]
    · have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hge32 : 32 * M₀ ≤ 2 ^ k * (32 * M₀) := by nlinarith
      have hNk : 0 < 2 ^ k * (32 * M₀) := by positivity
      have hfar700 : swapDefect4D G L₀.carrier.wilsonPlaq β_floor (2 ^ k * (32 * M₀)) ≤ 1 / 700 :=
        (carrier_far L₀.carrier β_floor hM₀ hcold_fl hge32).2
      have hfl_last : β_floor ≤ lastColdOf G L₀ (2 ^ k * (32 * M₀)) :=
        le_lastColdOf G L₀ hNk (by linarith)
      have hflβ : β_floor ≤ β := hfl_last.trans hlast
      have hC_eq : C_ext β = C β := ite_eq_left hflβ
      rw [hC_eq]
      exact hslope k β hflβ hlast h75
  · intro β_F β_A u hu
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd_quad : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    have hd1 : HasDerivAt
        (fun x : ℝ ↦ 2 * β_F * x + 4 * β_A * x ^ 2 + (1 / 2 : ℝ) * Real.log (1 - x ^ 2))
        (2 * β_F + 8 * β_A * u - u / (1 - u ^ 2)) u := by
      have hp1 : HasDerivAt (fun x : ℝ ↦ 2 * β_F * x) (2 * β_F * 1) u :=
        (hasDerivAt_id u).const_mul (2 * β_F)
      have hp2 : HasDerivAt (fun x : ℝ ↦ 4 * β_A * x ^ 2) (4 * β_A * (2 * u ^ (2 - 1))) u :=
        (hasDerivAt_pow 2 u).const_mul (4 * β_A)
      have hp3 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - x ^ 2))
          ((1 / 2 : ℝ) * (-(2 * u) / (1 - u ^ 2))) u :=
        (hd_quad.log h1mu2.ne').const_mul (1 / 2 : ℝ)
      exact ((hp1.add hp2).add hp3).congr_deriv (by field_simp [h1mu2.ne']; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * β_F + 8 * β_A * x - x / (1 - x ^ 2))
        (su2MixedPlaqLogCurv β_A u) u := by
      have hq1 : HasDerivAt (fun x : ℝ ↦ 2 * β_F + 8 * β_A * x) (0 + 8 * β_A * 1) u :=
        (hasDerivAt_const u (2 * β_F)).add ((hasDerivAt_id u).const_mul (8 * β_A))
      have hq2 : HasDerivAt (fun x : ℝ ↦ x / (1 - x ^ 2))
          ((1 * (1 - u ^ 2) - u * -(2 * u)) / (1 - u ^ 2) ^ 2) u :=
        (hasDerivAt_id u).div hd_quad h1mu2.ne'
      exact (hq1.sub hq2).congr_deriv (by unfold su2MixedPlaqLogCurv; ring)
    refine ⟨hd1, hd2, fun hβA ↦ ?_⟩
    unfold su2MixedPlaqLogCurv
    have hge1 : 1 ≤ (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos h1mu2)]
      have hdiff : (1 + u ^ 2) - (1 - u ^ 2) ^ 2 = u ^ 2 * (3 - u ^ 2) := by ring
      have h3u : 0 ≤ 3 - u ^ 2 := by nlinarith [hu.1, hu.2]
      nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) h3u]
    linarith
  · intro β_A hβA
    unfold su2MixedPlaqLogCurv
    norm_num
    linarith

/-! ## Section 3 (`ASGK3`): Canonical Fluctuation Kernel, Bałaban `O((log β) / β)` Tail
(`≤ 1 / 2881` & `β ε^2 → 0`), Quadratic-Logarithmic Cutoff `128 K_s^2 ≤ 2 L_half`, and
Coarse-`V`-Only Reduction of `KlineGradedKPEntranceHyp` -/

/-- Canonical fine-fluctuation reference kernel
`wilsonBoltzmann4D (charPlaq G R) β U * klineGlobalBlockKer4D G (charPlaq G R) a U V`
whose substitution into `klineDressedSaddleRef4D` cancels all fine-link dependence identically. -/
def klineCanonFluctKer4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a : ℝ) (V : Link4D M → G) (U : Link4D N → G) : ℝ :=
  wilsonBoltzmann4D (charPlaq G R) β U * klineGlobalBlockKer4D G (charPlaq G R) a U V

/-- Explicit Bałaban `O((log β) / β)` small-field plaquette deficit window
`ε_kline(d, L_half, β)` (`11201328 = 2881 * 3888`) guaranteeing BOTH
`htail_cap ≤ 1 / 2881` at `θ = β ≥ 1` AND `β * ε_kline^2 ≤ C_log^2 / √β → 0` as `β → +∞`. -/
def klineBalabanEpsilon4D (d L_half : ℕ) (β : ℝ) : ℝ :=
  (Real.log (11201328 * ((2 * L_half : ℕ) : ℝ) ^ 4 * max (carrierRateConst d) 1) +
    ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1) / β

/-- Explicit logarithmic Kotecký–Preiss truncation scale `K_s = O(log L_half)` bounding the
`k > K_s` polymer tail across both `boxHalf4D (2 * L_half)` and `boxFull4D (2 * L_half)` below
`1 / 1440`. -/
def gradedKPSqLogCutoff (L_half : ℕ) (A ρ : ℝ) : ℕ :=
  max 2 (Nat.ceil (Real.log
    (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1) / (-Real.log ρ)))

private lemma klineZ_pos_asgk
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    0 < ∫ v : G, Real.exp (a * s v) ∂(probHaar G) := by
  have hexp_cont : Continuous (fun v : G ↦ Real.exp (a * s v)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  obtain ⟨g₀, _, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hexp_cont.continuousOn
  have hint : Integrable (fun v : G ↦ Real.exp (a * s v)) (probHaar G) :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono (integrable_const (Real.exp (a * s g₀))) hint
    (fun v ↦ hg₀ (Set.mem_univ v))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma klineCanonFluctKer4D_cont_and_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a : ℝ) (V : Link4D M → G) :
    Continuous (klineCanonFluctKer4D G R (N := N) (M := M) β a V) ∧
    ∀ U : Link4D N → G, 0 < klineCanonFluctKer4D G R (N := N) (M := M) β a V U := by
  have hs := continuous_charPlaq G R
  have hZ := klineZ_pos_asgk G hs a
  have hcont_w : Continuous (fun U : Link4D N → G ↦ wilsonBoltzmann4D (charPlaq G R) β U) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)))
  have hcont_k : Continuous
      (fun U : Link4D N → G ↦ klineGlobalBlockKer4D G (charPlaq G R) a U V) := by
    unfold klineGlobalBlockKer4D
    refine continuous_finsetProd Finset.univ fun b _ ↦ ?_
    have hraw : Continuous (fun U : Link4D N → G ↦ raw3LinkLineProd4D (M := M) U b) := by
      unfold raw3LinkLineProd4D
      let x0 : Site4D N := fun ν ↦ ((3 * (b.1 ν).val : ℕ) : ZMod (N ν))
      let x1 : Site4D N := shiftSite4D x0 b.2
      let x2 : Site4D N := shiftSite4D x1 b.2
      exact ((continuous_apply (x0, b.2)).mul (continuous_apply (x1, b.2))).mul
        (continuous_apply (x2, b.2))
    exact (Real.continuous_exp.comp
      (continuous_const.mul (hs.comp (continuous_const.mul hraw)))).div_const _
  refine ⟨hcont_w.mul hcont_k, fun U ↦ ?_⟩
  unfold klineCanonFluctKer4D wilsonBoltzmann4D klineGlobalBlockKer4D
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ div_pos (Real.exp_pos _) hZ)

/-- **`ASGK3a` (`klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881`).**
1. **Exact Fine-Coordinate Cancellation:** Substituting `klineCanonFluctKer4D` into
   `klineDressedSaddleRef4D` (`0 < ε`) discharges `hq_cont` and `hq_pos` automatically and yields
   for **every** `(V, U)` the exact `U`-independent identity
   `(wilsonBoltzmann4D ... U * klineGlobalBlockKer4D ... U V) / klineDressedSaddleRef4D ... V U =
    klineSmallFieldEffBoltzmann4D ... V / klineCoarseSaddleTarget4D ... V`;
2. **Unconditional Bałaban `O((log β) / β)` Tail & Quartic Vanishing:** For all `d : ℕ`,
   `1 ≤ L_half`, and `1 ≤ β`, `0 < klineBalabanEpsilon4D d L_half β`, the `KBGD3b` large-field
   tail at `θ = β` satisfies `≤ 1 / 2881`, and both `klineBalabanEpsilon4D` and
   `β * (klineBalabanEpsilon4D ...)^2` decay algebraically as `O(β^{-3/4})` and `O(β^{-1/2})`. -/
theorem klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881 :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d : ℕ} (R : ContUnitaryRep G d)
      {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
      (β a c_bulk β_eff c_rect : ℝ) {ε : ℝ}, 0 < ε →
      ∀ (K_s : ℕ) (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ) (V : Link4D M → G),
        Continuous (klineCanonFluctKer4D G R (N := N) (M := M) β a V) ∧
        (∀ U : Link4D N → G, 0 < klineCanonFluctKer4D G R (N := N) (M := M) β a V U) ∧
        0 < klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V ∧
        (∀ U : Link4D N → G,
          (wilsonBoltzmann4D (charPlaq G R) β U *
            klineGlobalBlockKer4D G (charPlaq G R) a U V) /
            klineDressedSaddleRef4D G R (N := N) (M := M) c_bulk β_eff c_rect ε K_s w
              (klineCanonFluctKer4D G R (N := N) (M := M) β a) V U =
          klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V /
            klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V)) ∧
    (∀ (d L_half : ℕ) {β : ℝ}, 1 ≤ L_half → 1 ≤ β →
      0 < klineBalabanEpsilon4D d L_half β ∧
      (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
        Real.exp (-(β * klineBalabanEpsilon4D d L_half β)) ≤ 1 / 2881 ∧
      β * (klineBalabanEpsilon4D d L_half β) ^ 2 ≤
        (Real.log (11201328 * ((2 * L_half : ℕ) : ℝ) ^ 4 * max (carrierRateConst d) 1) +
          1 + 4 * ((d * d * 16 : ℕ) : ℝ)) ^ 2 / Real.sqrt β) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ d R N M _ _ β a c_bulk β_eff c_rect ε hε K_s w V
    obtain ⟨hq_cont, hq_pos⟩ := klineCanonFluctKer4D_cont_and_pos G R (N := N) (M := M) β a V
    have hZsf_pos : 0 < klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V := by
      unfold klineSmallFieldEffBoltzmann4D
      exact ((klineSmallFieldEvent4D_meas_pos_and_neg_empty G R N).1 hε).2.2 hq_cont
        (fun U _ ↦ hq_pos U)
    have hTarg_pos : 0 < klineCoarseSaddleTarget4D G R c_bulk β_eff c_rect K_s w V := by
      unfold klineCoarseSaddleTarget4D dressedBoltzmann4D wilsonBoltzmann4D
      exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    refine ⟨hq_cont, hq_pos, hZsf_pos, fun U ↦ ?_⟩
    unfold klineDressedSaddleRef4D
    have hint_eq : (∫ U' in klineSmallFieldEvent4D G R (N := N) ε,
        klineCanonFluctKer4D G R (N := N) (M := M) β a V U' ∂(linkHaar4D G N)) =
        klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V := rfl
    rw [hint_eq]
    have hqu : wilsonBoltzmann4D (charPlaq G R) β U *
        klineGlobalBlockKer4D G (charPlaq G R) a U V =
        klineCanonFluctKer4D G R (N := N) (M := M) β a V U := rfl
    rw [hqu]
    have hq_ne : klineCanonFluctKer4D G R (N := N) (M := M) β a V U ≠ 0 := (hq_pos U).ne'
    field_simp [hq_ne, hZsf_pos.ne', hTarg_pos.ne']
  · intro d L_half β hLh hβ1
    have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    have h2Lh_ge2 : (2 : ℝ) ≤ ((2 * L_half : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * L_half)
    have hvol_ge1 : (1 : ℝ) ≤ ((2 * L_half : ℕ) : ℝ) ^ 4 :=
      one_le_pow₀ (by linarith : (1 : ℝ) ≤ ((2 * L_half : ℕ) : ℝ))
    have hmax_ge1 : (1 : ℝ) ≤ max (carrierRateConst d) 1 := le_max_right _ 1
    set C_vol : ℝ := 11201328 * ((2 * L_half : ℕ) : ℝ) ^ 4 * max (carrierRateConst d) 1
    have hC_ge1 : 1 ≤ C_vol := by
      dsimp only [C_vol]
      nlinarith [mul_le_mul hvol_ge1 hmax_ge1 zero_le_one (by positivity)]
    have hC_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one hC_ge1
    have hlogC_nn : 0 ≤ Real.log C_vol := Real.log_nonneg hC_ge1
    have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
    have hnum_pos : 0 < Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1 := by positivity
    have hε_pos : 0 < klineBalabanEpsilon4D d L_half β := by
      unfold klineBalabanEpsilon4D; exact div_pos hnum_pos hβ_pos
    have hprod_βε : β * klineBalabanEpsilon4D d L_half β =
        Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1 := by
      unfold klineBalabanEpsilon4D
      exact mul_div_cancel₀ _ hβ_pos.ne'
    have hexp_eq : Real.exp (Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1) =
        C_vol * β ^ (d * d * 16) * Real.exp 1 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hC_pos, Real.exp_nat_mul, Real.exp_log hβ_pos]
    have htail_le : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst d * β ^ (d * d * 16)) *
        Real.exp (-(β * klineBalabanEpsilon4D d L_half β)) ≤ 1 / 2881 := by
      rw [hprod_βε, Real.exp_neg, hexp_eq]
      have hcrc_le : carrierRateConst d ≤ max (carrierRateConst d) 1 := le_max_left _ 1
      have he1_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlhs_le : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) *
          (carrierRateConst d * β ^ (d * d * 16)) ≤
          (1 / 2881 : ℝ) * (C_vol * β ^ (d * d * 16) * Real.exp 1) := by
        have h1 : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) *
            (carrierRateConst d * β ^ (d * d * 16)) ≤
            (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) *
            (max (carrierRateConst d) 1 * β ^ (d * d * 16)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcrc_le (pow_nonneg hβ_pos.le _)) (by positivity)
        have h2 : (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) *
            (max (carrierRateConst d) 1 * β ^ (d * d * 16)) =
            (1 / 2881 : ℝ) * (C_vol * β ^ (d * d * 16)) * 1 := by
          dsimp only [C_vol]; ring
        have h3 : (1 / 2881 : ℝ) * (C_vol * β ^ (d * d * 16)) * 1 ≤
            (1 / 2881 : ℝ) * (C_vol * β ^ (d * d * 16)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left he1_ge1 (by positivity)
        linarith
      have hden_pos : 0 < C_vol * β ^ (d * d * 16) * Real.exp 1 := by positivity
      have hm := mul_le_mul_of_nonneg_right hlhs_le (inv_nonneg.mpr hden_pos.le)
      rw [mul_assoc (1 / 2881 : ℝ), mul_inv_cancel₀ hden_pos.ne', mul_one] at hm
      linarith
    have hquartic : β * (klineBalabanEpsilon4D d L_half β) ^ 2 ≤
        (Real.log C_vol + 1 + 4 * ((d * d * 16 : ℕ) : ℝ)) ^ 2 / Real.sqrt β := by
      set q : ℝ := Real.sqrt (Real.sqrt β)
      have hq_ge1 : 1 ≤ q := by
        dsimp only [q]
        exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hβ1)
      have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
      have hq2 : q ^ 2 = Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg β)
      have hq4 : q ^ 4 = β := by
        calc q ^ 4 = (q ^ 2) ^ 2 := by ring
          _ = (Real.sqrt β) ^ 2 := by rw [hq2]
          _ = β := Real.sq_sqrt hβ_pos.le
      have hlog_le : Real.log β ≤ 4 * q := by
        have hs1 := Real.log_sqrt (Real.sqrt_nonneg β)
        have hs2 := Real.log_sqrt hβ_pos.le
        have hs3 := Real.log_le_sub_one_of_pos hq_pos
        dsimp only [q] at hs3 ⊢
        linarith
      set K_log : ℝ := Real.log C_vol + 1 + 4 * ((d * d * 16 : ℕ) : ℝ)
      have hnum_le : Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1 ≤ K_log * q := by
        have h1 : Real.log C_vol + 1 ≤ (Real.log C_vol + 1) * q := by
          have := mul_le_mul_of_nonneg_left hq_ge1 (by linarith : 0 ≤ Real.log C_vol + 1)
          rwa [mul_one] at this
        have h2 : ((d * d * 16 : ℕ) : ℝ) * Real.log β ≤
            (4 * ((d * d * 16 : ℕ) : ℝ)) * q := by
          have hm := mul_le_mul_of_nonneg_left hlog_le
            (Nat.cast_nonneg (d * d * 16))
          linarith
        dsimp only [K_log]
        linarith
      have hsq_le : (Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1) ^ 2 ≤
          K_log ^ 2 * q ^ 2 := by
        have hsq := pow_le_pow_left₀ hnum_pos.le hnum_le 2
        rwa [mul_pow] at hsq
      have hlhs_eq : β * (klineBalabanEpsilon4D d L_half β) ^ 2 =
          (Real.log C_vol + ((d * d * 16 : ℕ) : ℝ) * Real.log β + 1) ^ 2 / q ^ 4 := by
        conv_lhs => rw [← hq4]
        unfold klineBalabanEpsilon4D
        dsimp only [C_vol]
        rw [← hq4]
        field_simp [hq_pos.ne']
      rw [hlhs_eq, ← hq2]
      have hdiv := div_le_div_of_nonneg_right hsq_le (pow_nonneg hq_pos.le 4)
      have hcancel : (K_log ^ 2 * q ^ 2) / q ^ 4 = K_log ^ 2 / q ^ 2 := by
        field_simp [hq_pos.ne']
      rwa [hcancel] at hdiv
    exact ⟨hε_pos, htail_le, hquartic⟩

private lemma cube_le_six_mul_two_pow_asgk (m : ℕ) : m ^ 3 ≤ 6 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | _ | _ | k'
    · decide
    · decide
    · decide
    · decide
    · have hk_eq : k' + 1 + 1 + 1 + 1 = k' + 4 := rfl
      rw [hk_eq] at ih
      have hk4 : 4 ≤ k' + 4 := by omega
      have hsub : 3 * (k' + 4) + 1 ≤ (k' + 4) ^ 2 := by nlinarith
      have htail : 3 * (k' + 4) ^ 2 + (3 * (k' + 4) + 1) ≤ (k' + 4) ^ 3 := by
        have h4 : 4 * (k' + 4) ^ 2 ≤ (k' + 4) ^ 3 := by
          calc 4 * (k' + 4) ^ 2 ≤ (k' + 4) * (k' + 4) ^ 2 := Nat.mul_le_mul_right _ hk4
            _ = (k' + 4) ^ 3 := by ring
        nlinarith [hsub, h4]
      have hpow : 2 * (6 * 2 ^ (k' + 4)) = 6 * 2 ^ (k' + 5) := by
        rw [show k' + 5 = (k' + 4) + 1 by omega, pow_succ]
        ring
      calc (k' + 5) ^ 3
          = (k' + 4) ^ 3 + (3 * (k' + 4) ^ 2 + (3 * (k' + 4) + 1)) := by ring
        _ ≤ (k' + 4) ^ 3 + (k' + 4) ^ 3 := Nat.add_le_add_left htail _
        _ = 2 * (k' + 4) ^ 3 := by ring
        _ ≤ 2 * (6 * 2 ^ (k' + 4)) := Nat.mul_le_mul_left 2 ih
        _ = 6 * 2 ^ (k' + 5) := hpow

private lemma geom_Ioc_sum_le_asgk {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K K_max : ℕ) :
    ∑ k ∈ Finset.Ioc K K_max, ρ ^ k ≤ ρ ^ (K + 1) / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htel : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.Ioc K n, ρ ^ k ≤ ρ ^ (K + 1) := by
    intro n
    by_cases hKn : n ≤ K
    · rw [Finset.Ioc_eq_empty_of_le hKn, Finset.sum_empty, mul_zero]
      exact pow_nonneg hρ0 _
    · have hexact : ∀ d : ℕ,
          (1 - ρ) * ∑ k ∈ Finset.Ioc K (K + d), ρ ^ k = ρ ^ (K + 1) - ρ ^ (K + d + 1) := by
        intro d
        induction d with
        | zero => simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
        | succ j ihj =>
          have hs : Finset.Ioc K (K + (j + 1)) = insert (K + j + 1) (Finset.Ioc K (K + j)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hn : K + j + 1 ∉ Finset.Ioc K (K + j) := by simp only [Finset.mem_Ioc]; omega
          have he : K + (j + 1) + 1 = (K + j + 1) + 1 := by omega
          rw [hs, Finset.sum_insert hn, mul_add, ihj, he, pow_succ]
          ring
      have hnd : n = K + (n - K) := by omega
      rw [hnd, hexact (n - K)]
      linarith [pow_nonneg hρ0 (K + (n - K) + 1)]
  exact (le_div_iff₀' h1m).mpr (htel K_max)

private lemma gradedKPSqLogCutoff_tail_le (L_half : ℕ) {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
      (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440 := by
  set K : ℕ := gradedKPSqLogCutoff L_half A ρ
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  set X : ℝ := 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ))
  have hX_nn : 0 ≤ X := by positivity
  have hK_ge_ceil : Nat.ceil (Real.log (X + 1) / (-Real.log ρ)) ≤ K := le_max_right 2 _
  have hK_ge_real : Real.log (X + 1) / (-Real.log ρ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hK_ge_ceil)
  have hmul_log : Real.log (X + 1) ≤ (K : ℝ) * (-Real.log ρ) :=
    (div_le_iff₀ hneglog).mp hK_ge_real
  have hexp_le : (X + 1) * ρ ^ K ≤ 1 := by
    have h1 : Real.log (X + 1) + (K : ℝ) * Real.log ρ ≤ 0 := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < X + 1), Real.exp_nat_mul,
      Real.exp_log hρ0, Real.exp_zero] at h2
    exact h2
  have hXρ_le : X * ρ ^ K ≤ 1 := by
    have hnn : 0 ≤ ρ ^ K := pow_nonneg hρ0.le K
    rw [add_mul, one_mul] at hexp_le
    linarith
  have hpow_step : ρ ^ (K + 1) ≤ ρ ^ K := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hρ0.le K) hρ1.le
  have hstep1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K + 1) / (1 - ρ)) ≤
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step hA) h1m.le
  have hstep2 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) ≤ 1 / 1440 := by
    have hden : 0 < (1 / 1440 : ℝ) * (1 - ρ) := by positivity
    have hdiv1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A * ρ ^ K /
        ((1 / 1440 : ℝ) * (1 - ρ)) ≤ 1 := by
      have heq : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A * ρ ^ K / ((1 / 1440 : ℝ) * (1 - ρ)) =
          X * ρ ^ K := by dsimp only [X]; ring
      rwa [heq]
    have hmul1 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) ≤ (1 / 1440 : ℝ) * (1 - ρ) := by
      have h := (div_le_iff₀ hden).mp hdiv1; linarith
    have hdiv2 : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) ≤ 1 / 1440 :=
      (div_le_iff₀ h1m).mpr hmul1
    linarith [show 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K / (1 - ρ)) =
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ K) / (1 - ρ) by ring]
  exact hstep1.trans hstep2

private lemma gradedKPPatch_trunc_diff_le {G : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K_s K_max : ℕ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ)
    (hw_bd : ∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k)
    (V : Link4D N → G) :
    |(∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x)) -
      localPatchAction4D (N := N)
        (gradedKPPatchPotential K_s (fun k P ↦ if k ≤ K_max then w k P else 0)) V| ≤
      (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
  let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun k P ↦ if k ≤ K_max then w k P else 0
  have hloc_eq : localPatchAction4D (N := N) (gradedKPPatchPotential K_s w_ext) V =
      ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x) := by
    unfold localPatchAction4D
    have hpt : ∀ x : Site4D N, gradedKPPatchPotential K_s w_ext (patchAt4D K_s V x) =
        ∑ k ∈ Finset.Icc 1 K_s, w_ext k (patchAt4D k V x) := by
      intro x; unfold gradedKPPatchPotential
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ K_s := (Finset.mem_Icc.mp hk).2
      simp only [hkle, ↓reduceDIte]
      congr 1
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hloc_eq]
  by_cases hKm : K_max ≤ K_s
  · have hsplit : Finset.Icc 1 K_s = Finset.Icc 1 K_max ∪ Finset.Ioc K_max K_s := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_max) (Finset.Ioc K_max K_s) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_max, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := (Finset.mem_Icc.mp hk).2
      exact ite_eq_left hle
    have h2 : (∑ k ∈ Finset.Ioc K_max K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      have hgt : ¬ k ≤ K_max := not_le.mpr (Finset.mem_Ioc.mp hk).1
      exact ite_eq_right hgt
    rw [h1, h2, add_zero, sub_self, abs_zero]
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  · have hKs_lt : K_s < K_max := not_le.mp hKm
    have hsplit : Finset.Icc 1 K_max = Finset.Icc 1 K_s ∪ Finset.Ioc K_s K_max := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 K_s) (Finset.Ioc K_s K_max) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : (∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w_ext k (patchAt4D k V x)) =
        ∑ k ∈ Finset.Icc 1 K_s, ∑ x : Site4D N, w k (patchAt4D k V x) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hle : k ≤ K_max := ((Finset.mem_Icc.mp hk).2).trans hKs_lt.le
      exact ite_eq_left hle
    rw [h1, add_sub_cancel_left]
    calc |∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, w k (patchAt4D k V x)|
        ≤ ∑ k ∈ Finset.Ioc K_s K_max, |∑ x : Site4D N, w k (patchAt4D k V x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, ∑ x : Site4D N, |w k (patchAt4D k V x)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K_s K_max, (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_icc : k ∈ Finset.Icc 1 K_max := by
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
          calc ∑ x : Site4D N, |w k (patchAt4D k V x)|
              ≤ ∑ _x : Site4D N, (A * ρ ^ k) :=
                Finset.sum_le_sum fun x _ ↦ hw_bd k hk_icc _
            _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ k) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card (Site4D N) : ℝ) * A) * ∑ k ∈ Finset.Ioc K_s K_max, ρ ^ k := by
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
      _ ≤ ((Fintype.card (Site4D N) : ℝ) * A) * (ρ ^ (K_s + 1) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (geom_Ioc_sum_le_asgk hρ0 hρ1 K_s K_max) (by positivity)
      _ = (Fintype.card (Site4D N) : ℝ) * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by ring

/-- **`ASGK3b` (`gradedKP_sqMargin_logCutoff_and_untruncated_tail_absorption`).**
For ANY `0 ≤ A` and `0 < ρ < 1`, constructs an explicit dyadic half-side `L_half = 2 ^ m`
(`[NeZero L_half]`) such that at `K_s := gradedKPSqLogCutoff L_half A ρ`:
1. `2 ≤ K_s` and **`128 * K_s ^ 2 ≤ 2 * L_half`** (discharging `KBGD3`'s quadratic Dobrushin
   margin);
2. `32 * (2 * L_half)^4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) ≤ 1 / 1440`;
3. For **every** untruncated depth `K_max : ℕ` and hierarchy `|w k P| ≤ A * ρ ^ k`, truncating
   `∑_{k=1}^{K_max} ∑_x w k` to `gradedKPPatchPotential K_s` shifts `2 * |ΔS_h| + |ΔS_f|` by at
   most `1 / 1440` uniformly across all `V_h` and `V_f`. -/
theorem gradedKP_sqMargin_logCutoff_and_untruncated_tail_absorption
    (G : Type*) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (L_half : ℕ) (_ : NeZero L_half),
      2 ≤ gradedKPSqLogCutoff L_half A ρ ∧
      128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ 2 * L_half ∧
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
        (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440 ∧
      (∀ (K_max : ℕ) (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) →
        ∀ (V_h : Link4D (boxHalf4D (2 * L_half)) → G)
          (V_f : Link4D (boxFull4D (2 * L_half)) → G),
          2 * |(∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x)) -
              localPatchAction4D (N := boxHalf4D (2 * L_half))
                (gradedKPPatchPotential (gradedKPSqLogCutoff L_half A ρ)
                  (fun k P ↦ if k ≤ K_max then w k P else 0)) V_h| +
            |(∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x)) -
              localPatchAction4D (N := boxFull4D (2 * L_half))
                (gradedKPPatchPotential (gradedKPSqLogCutoff L_half A ρ)
                  (fun k P ↦ if k ≤ K_max then w k P else 0)) V_f| ≤ 1 / 1440) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hneglog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  set C_A : ℝ := 512 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1
  have hCA_ge1 : 1 ≤ C_A := by
    dsimp only [C_A]
    have hnn : 0 ≤ 512 * A / ((1 / 1440 : ℝ) * (1 - ρ)) := by positivity
    linarith
  have hlogCA_nn : 0 ≤ Real.log C_A := Real.log_nonneg hCA_ge1
  let B₁ : ℕ := Nat.ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) + 2
  have hB1_ge2 : 2 ≤ B₁ := by omega
  let m : ℕ := max 10 (6 * (64 * B₁ ^ 2 + 1))
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 10) (le_max_left _ _)
  have hm_pow : (64 * B₁ ^ 2 + 1) * m ^ 2 ≤ 2 ^ m := by
    have hcube := cube_le_six_mul_two_pow_asgk m
    have hge : 6 * (64 * B₁ ^ 2 + 1) ≤ m := le_max_right _ _
    have hmul : 6 * ((64 * B₁ ^ 2 + 1) * m ^ 2) ≤ 6 * 2 ^ m := by
      calc 6 * ((64 * B₁ ^ 2 + 1) * m ^ 2)
          = (6 * (64 * B₁ ^ 2 + 1)) * m ^ 2 := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hge
        _ = m ^ 3 := by ring
        _ ≤ 6 * 2 ^ m := hcube
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  let L_half : ℕ := 2 ^ m
  have hLh_pos : 0 < L_half := pow_pos two_pos m
  let instNZ : NeZero L_half := ⟨hLh_pos.ne'⟩
  refine ⟨L_half, instNZ, le_max_left 2 _, ?_,
    gradedKPSqLogCutoff_tail_le L_half hA hρ0 hρ1, ?_⟩
  · have hK_ub : gradedKPSqLogCutoff L_half A ρ ≤ m * B₁ := by
      have h2Lh_cast : ((2 * L_half : ℕ) : ℝ) ^ 4 = 16 * ((2 : ℝ) ^ m) ^ 4 := by
        dsimp only [L_half]; push_cast; ring
      have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 4 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have harg_le : 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1 ≤
          C_A * ((2 : ℝ) ^ m) ^ 4 := by
        rw [h2Lh_cast]
        have heq : 32 * (16 * ((2 : ℝ) ^ m) ^ 4) * A / ((1 / 1440 : ℝ) * (1 - ρ)) =
            (512 * A / ((1 / 1440 : ℝ) * (1 - ρ))) * ((2 : ℝ) ^ m) ^ 4 := by ring
        rw [heq]; dsimp only [C_A]; rw [add_mul, one_mul]; linarith
      have harg_pos : 0 < 32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A /
          ((1 / 1440 : ℝ) * (1 - ρ)) + 1 := by positivity
      have hlog1 := Real.log_le_log harg_pos harg_le
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 4 := by positivity
      rw [Real.log_mul (by linarith) hpow_pos.ne', Real.log_pow, Real.log_pow] at hlog1
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hCA_m : Real.log C_A ≤ (m : ℝ) * Real.log C_A := by
        have := mul_le_mul_of_nonneg_right hm_r hlogCA_nn
        rwa [one_mul] at this
      have hlog_bd : Real.log
          (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1) ≤
          (m : ℝ) * (Real.log C_A + 4 * Real.log 2) := by linarith
      have hdiv_bd : Real.log
          (32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * A / ((1 / 1440 : ℝ) * (1 - ρ)) + 1) /
          (-Real.log ρ) ≤ ((m * B₁ : ℕ) : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hlog_bd hneglog.le
        have h2 : (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) ≤ (B₁ : ℝ) := by
          have hc := Nat.le_ceil ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ))
          dsimp only [B₁]; push_cast; linarith
        have heq : (m : ℝ) * (Real.log C_A + 4 * Real.log 2) / (-Real.log ρ) =
            (m : ℝ) * ((Real.log C_A + 4 * Real.log 2) / (-Real.log ρ)) := by ring
        rw [heq] at h1
        rw [Nat.cast_mul m B₁]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
      have h2_le : 2 ≤ m * B₁ := by
        have := Nat.mul_le_mul hm1 hB1_ge2; omega
      exact max_le h2_le (Nat.ceil_le.mpr hdiv_bd)
    have hsq : (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ (m * B₁) ^ 2 := Nat.pow_le_pow_left hK_ub 2
    calc 128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2
        ≤ 128 * (m * B₁) ^ 2 := Nat.mul_le_mul_left 128 hsq
      _ = 2 * ((64 * B₁ ^ 2) * m ^ 2) := by ring
      _ ≤ 2 * ((64 * B₁ ^ 2 + 1) * m ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (m ^ 2) (by omega))
      _ ≤ 2 * L_half := Nat.mul_le_mul_left 2 hm_pow
  · intro K_max w hw_bd V_h V_f
    have hdh := gradedKPPatch_trunc_diff_le (gradedKPSqLogCutoff L_half A ρ) K_max
      hA hρ0.le hρ1 w hw_bd V_h
    have hdf := gradedKPPatch_trunc_diff_le (gradedKPSqLogCutoff L_half A ρ) K_max
      hA hρ0.le hρ1 w hw_bd V_f
    have hch : (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) =
        8 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      rw [card_site4D_half (2 * L_half)]; push_cast; ring
    have hcf : (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) =
        16 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
      rw [card_site4D_full (2 * L_half)]; push_cast; ring
    rw [hch] at hdh
    rw [hcf] at hdf
    have htail := gradedKPSqLogCutoff_tail_le L_half hA hρ0 hρ1
    linarith

/-- Minimal **coarse-`V`-only** Symanzik + untruncated Kotecký–Preiss small-field matching
hypothesis on `klineSmallFieldEffBoltzmann4D` at the Bałaban `O((log β) / β)` window
`klineBalabanEpsilon4D` (`q_h`, `q_f`, `θ`, `ε`, `htail_cap`, `128 * K_s^2 ≤ 2 * L_half`,
`K_s` polymer truncation error, and the fine `∀ U ∈ Ω_sf` quantifier all retired!). -/
def KlineCoarseSymanzikKPMatchHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : Prop :=
  ∃ (β_hi C_rect A ρ : ℝ),
    0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
    gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 ∧
    ∀ (L_half : ℕ) [NeZero L_half],
      128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ 2 * L_half →
      32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
        (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440 →
      ∀ B : ℝ, ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
        (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
        B ≤ β ∧ 1 ≤ β ∧ |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
        (∀ k ∈ Finset.Icc 1 K_max, Continuous (w k)) ∧
        (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) ∧
        2 * η_h + η_f ≤ 7 / 480 ∧
        (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_h) -
            (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_h +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x))| ≤ η_h) ∧
        (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
          |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
              (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
              β a (klineBalabanEpsilon4D d L_half β) V_f) -
            (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
              wilsonAction4D (charPlaq G F.rep) β_eff V_f +
              c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
              ∑ k ∈ Finset.Icc 1 K_max,
                ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x))| ≤ η_f)

/-- **`ASGK3c` (`klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch`).**
Welds `ASGK3a` + `ASGK3b` + `KBGD3c`: `KlineCoarseSymanzikKPMatchHyp F` unconditionally implies
`KlineGradedKPEntranceHyp F`, `UnboundedCold (swapDefect4D G F.wilsonPlaq)`, and
`UnboundedCold (cubicDefect G F.rep)` across all 20 simple Lie families. -/
theorem klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hmatch : KlineCoarseSymanzikKPMatchHyp F) :
    KlineGradedKPEntranceHyp F ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G F.rep) := by
  have hent : KlineGradedKPEntranceHyp F := by
    obtain ⟨β_hi, C_rect, A, ρ, hβ_hi, hCr, hA, hρ0, hρ1, halpha_hi, hstep⟩ := hmatch
    obtain ⟨L_half, hLh_nz, hK2, hsq_L, htail32, _htrunc⟩ :=
      gradedKP_sqMargin_logCutoff_and_untruncated_tail_absorption G hA hρ0 hρ1
    let : NeZero L_half := hLh_nz
    have hLh_ge1 : 1 ≤ L_half := Nat.pos_of_ne_zero (NeZero.ne L_half)
    set K_s : ℕ := gradedKPSqLogCutoff L_half A ρ
    intro B
    obtain ⟨β, a, c_bulk, β_eff, c_rect, η_h, η_f, K_max, w,
      hB, hβ1, hβe_le, hcr_le, hw_cont, hw_bd, hη7, hm_h, hm_f⟩ := hstep L_half hsq_L htail32 B
    set ε : ℝ := klineBalabanEpsilon4D d L_half β
    obtain ⟨hε_pos, htail_2881, _⟩ :=
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
        d L_half hLh_ge1 hβ1
    let w_ext : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ :=
      fun k P ↦ if k ≤ K_max then w k P else 0
    have hw_ext_cont : ∀ k ∈ Finset.Icc 1 K_s, Continuous (w_ext k) := by
      intro k hk
      dsimp only [w_ext]
      by_cases hkm : k ≤ K_max
      · simp only [hkm, ↓reduceIte]
        exact hw_cont k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩)
      · simp only [hkm, ↓reduceIte]
        exact continuous_const
    have hw_ext_bd : ∀ k ∈ Finset.Icc 1 K_s, ∀ P, |w_ext k P| ≤ A * ρ ^ k := by
      intro k hk P
      dsimp only [w_ext]
      by_cases hkm : k ≤ K_max
      · rw [ite_eq_left hkm]
        exact hw_bd k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm⟩) P
      · rw [ite_eq_right hkm, abs_zero]
        exact mul_nonneg hA (pow_nonneg hρ0.le k)
    have halpha : gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect A ρ ≤ 1 / 2 := by
      unfold gradedKPDobrushinAlpha at halpha_hi ⊢
      rw [abs_of_nonneg hβ_hi, abs_of_nonneg hCr] at halpha_hi
      have h1 : 18 * (d : ℝ) * |β_eff| ≤ 18 * (d : ℝ) * β_hi :=
        mul_le_mul_of_nonneg_left hβe_le (by positivity)
      have h2 : 90 * (d : ℝ) * |c_rect| ≤ 90 * (d : ℝ) * C_rect :=
        mul_le_mul_of_nonneg_left hcr_le (by positivity)
      linarith
    let δ_tr_h : ℝ := (8 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
    let δ_tr_f : ℝ := (16 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (A * ρ ^ (K_s + 1) / (1 - ρ))
    have hη_tot : 2 * (η_h + δ_tr_h) + (η_f + δ_tr_f) ≤ 11 / 720 := by
      have heq_tr : 2 * δ_tr_h + δ_tr_f =
          32 * ((2 * L_half : ℕ) : ℝ) ^ 4 * (A * ρ ^ (K_s + 1) / (1 - ρ)) := by
        dsimp only [δ_tr_h, δ_tr_f]; ring
      linarith [htail32, hη7]
    let q_h := klineCanonFluctKer4D G F.rep
      (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a
    let q_f := klineCanonFluctKer4D G F.rep
      (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a
    have hqh_all := fun V_h ↦
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
        G F.rep (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
        β a c_bulk β_eff c_rect hε_pos K_s w_ext V_h
    have hqf_all := fun V_f ↦
      (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
        G F.rep (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
        β a c_bulk β_eff c_rect hε_pos K_s w_ext V_f
    refine ⟨K_s, L_half, β, β, a, c_bulk, β_eff, c_rect, ε, A, ρ,
      η_h + δ_tr_h, η_f + δ_tr_f, w_ext, q_h, q_f,
      hB, hβ1, (by linarith), le_rfl, hε_pos, hK2, hsq_L, hA, hρ0.le, hρ1, halpha, htail_2881,
      hw_ext_cont, hw_ext_bd,
      (fun V_h ↦ (hqh_all V_h).1), (fun V_h U _ ↦ (hqh_all V_h).2.1 U),
      (fun V_f ↦ (hqf_all V_f).1), (fun V_f U _ ↦ (hqf_all V_f).2.1 U),
      hη_tot, ?_⟩
    intro instLh
    have hinst_eq : instLh = hLh_nz := Subsingleton.elim _ _
    subst hinst_eq
    have hlog_targ : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (V : Link4D M → G),
        0 < klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V ∧
        Real.log (klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V) =
          c_bulk * (Fintype.card (Site4D M) : ℝ) +
            wilsonAction4D (charPlaq G F.rep) β_eff V +
            c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
            localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V := by
      intro M _ V
      have hexp_eq : klineCoarseSaddleTarget4D G F.rep c_bulk β_eff c_rect K_s w_ext V =
          Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ) +
            wilsonAction4D (charPlaq G F.rep) β_eff V +
            c_rect * symanzikRectAction4D (charPlaq G F.rep) V +
            localPatchAction4D (N := M) (gradedKPPatchPotential K_s w_ext) V) := by
        unfold klineCoarseSaddleTarget4D dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq, Real.log_exp]
      exact ⟨Real.exp_pos _, rfl⟩
    refine ⟨fun V_h U _ ↦ ?_, fun V_f U _ ↦ ?_⟩
    · rw [(hqh_all V_h).2.2.2 U,
        Real.log_div (hqh_all V_h).2.2.1.ne' (hlog_targ V_h).1.ne', (hlog_targ V_h).2]
      have hdh := gradedKPPatch_trunc_diff_le K_s K_max hA hρ0.le hρ1 w hw_bd V_h
      have hch : (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) =
          8 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
        rw [card_site4D_half (2 * L_half)]; push_cast; ring
      rw [hch] at hdh
      have hm := hm_h V_h
      set X_h := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
        (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β a ε V_h)
      set B_h := c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
        wilsonAction4D (charPlaq G F.rep) β_eff V_h +
        c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h
      set S_max := ∑ k ∈ Finset.Icc 1 K_max,
        ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x)
      set S_ks := localPatchAction4D (N := boxHalf4D (2 * L_half))
        (gradedKPPatchPotential K_s w_ext) V_h
      have hsplit : X_h - (B_h + S_ks) = (X_h - (B_h + S_max)) + (S_max - S_ks) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hm hdh)
    · rw [(hqf_all V_f).2.2.2 U,
        Real.log_div (hqf_all V_f).2.2.1.ne' (hlog_targ V_f).1.ne', (hlog_targ V_f).2]
      have hdf := gradedKPPatch_trunc_diff_le K_s K_max hA hρ0.le hρ1 w hw_bd V_f
      have hcf : (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) =
          16 * ((2 * L_half : ℕ) : ℝ) ^ 4 := by
        rw [card_site4D_full (2 * L_half)]; push_cast; ring
      rw [hcf] at hdf
      have hm := hm_f V_f
      set X_f := Real.log (klineSmallFieldEffBoltzmann4D G F.rep
        (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β a ε V_f)
      set B_f := c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
        wilsonAction4D (charPlaq G F.rep) β_eff V_f +
        c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f
      set S_max := ∑ k ∈ Finset.Icc 1 K_max,
        ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x)
      set S_ks := localPatchAction4D (N := boxFull4D (2 * L_half))
        (gradedKPPatchPotential K_s w_ext) V_f
      have hsplit : X_f - (B_f + S_ks) = (X_f - (B_f + S_max)) + (S_max - S_ks) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hm hdf)
  exact ⟨hent, unboundedCold_of_klineGradedKPEntrance F hent⟩

/-! ## Section 4 (`ASGK4`): `62.41(2)` `a = 0` Anti-Cheat Theorem & `SU(2)` / `#P1 SU(3)` Anchor -/

/-- **`ASGK4a` (`klineZeroWire_antiCheat_requires_fineCold_4D`, `62.41(2)`).**
1. At zero blocking wire `a = 0`, `klineGlobalBlockKer4D G s 0 U V = 1` identically for all `U, V`,
   so `klineSmallFieldEffBoltzmann4D G F.rep β 0 ε V` is constant in `V`;
2. If at `a = 0, β_eff = 0, c_rect = 0, w = 0` the coarse matching bound holds on
   `boxHalf4D (2 * L_half)` and `boxFull4D (2 * L_half)` (`[NeZero L_half]`, `1 ≤ β`) with one
   shared `c_bulk` and `2 * η_h + η_f ≤ 11 / 720` at `ε = klineBalabanEpsilon4D d L_half β`, then
   `swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 23 / 1440 ≤ 1 / 45` and
   `swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80` — proving `a = 0` cannot bypass fine
   coldness! -/
theorem klineZeroWire_antiCheat_requires_fineCold_4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (s : G → ℝ)
      (U : Link4D N → G) (V : Link4D M → G),
      klineGlobalBlockKer4D G s 0 U V = 1) ∧
    (∀ (L_half : ℕ) [NeZero L_half] {β c_bulk η_h η_f : ℝ},
      1 ≤ β → 2 * η_h + η_f ≤ 11 / 720 →
      (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
        |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
            (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
            β 0 (klineBalabanEpsilon4D d L_half β) V_h) -
          c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ)| ≤ η_h) →
      (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
        |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
            (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
            β 0 (klineBalabanEpsilon4D d L_half β) V_f) -
          c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ)| ≤ η_f) →
      swapDefect4D G F.wilsonPlaq β (6 * L_half) ≤ 1 / 45 ∧
      swapDefect4D G F.wilsonPlaq β (96 * L_half) ≤ 1 / 80) := by
  have hker0 : ∀ {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (s : G → ℝ)
      (U : Link4D N → G) (V : Link4D M → G),
      klineGlobalBlockKer4D G s 0 U V = 1 := by
    intro N M _ s U V
    unfold klineGlobalBlockKer4D
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, div_one,
      Finset.prod_const_one]
  refine ⟨hker0, ?_⟩
  intro L_half _ β c_bulk η_h η_f hβ1 hη_bud hm_h hm_f
  have hLh_ge1 : 1 ≤ L_half := Nat.pos_of_ne_zero (NeZero.ne L_half)
  set ε : ℝ := klineBalabanEpsilon4D d L_half β
  obtain ⟨hε_pos, htail_2881, _⟩ :=
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
      d L_half hLh_ge1 hβ1
  let w0 : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ := fun _ _ ↦ 0
  have hgrad0 : gradedKPPatchPotential 2 w0 = 0 := by
    funext P; unfold gradedKPPatchPotential
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hkle : k ≤ 2 := (Finset.mem_Icc.mp hk).2
      simp [hkle, w0]
  let q_h := klineCanonFluctKer4D G F.rep
    (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half)) β 0
  let q_f := klineCanonFluctKer4D G F.rep
    (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half)) β 0
  have hqh_all := fun V_h ↦
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
      G F.rep (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
      β 0 c_bulk 0 0 hε_pos 2 w0 V_h
  have hqf_all := fun V_f ↦
    (klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881).1
      G F.rep (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
      β 0 c_bulk 0 0 hε_pos 2 w0 V_f
  have htarg0 : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (V : Link4D M → G),
      klineCoarseSaddleTarget4D G F.rep c_bulk 0 0 2 w0 V =
        Real.exp (c_bulk * (Fintype.card (Site4D M) : ℝ)) := by
    intro M _ V
    unfold klineCoarseSaddleTarget4D dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D
      symanzikPolymerTilt
    rw [hgrad0, localPatchAction4D_zero]
    simp
  have hrem_h : ∀ (V_h : Link4D (boxHalf4D (2 * L_half)) → G),
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
          klineGlobalBlockKer4D G (charPlaq G F.rep) 0 U V_h) /
          klineDressedSaddleRef4D G F.rep (N := boxHalf4D (3 * (2 * L_half)))
            (M := boxHalf4D (2 * L_half)) c_bulk 0 0 ε 2 w0 q_h V_h U)| ≤ η_h := by
    intro V_h U _
    rw [(hqh_all V_h).2.2.2 U, htarg0 V_h,
      Real.log_div (hqh_all V_h).2.2.1.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact hm_h V_h
  have hrem_f : ∀ (V_f : Link4D (boxFull4D (2 * L_half)) → G),
      ∀ U ∈ klineSmallFieldEvent4D G F.rep (N := boxFull4D (3 * (2 * L_half))) ε,
        |Real.log ((wilsonBoltzmann4D (charPlaq G F.rep) β U *
          klineGlobalBlockKer4D G (charPlaq G F.rep) 0 U V_f) /
          klineDressedSaddleRef4D G F.rep (N := boxFull4D (3 * (2 * L_half)))
            (M := boxFull4D (2 * L_half)) c_bulk 0 0 ε 2 w0 q_f V_f U)| ≤ η_f := by
    intro V_f U _
    rw [(hqf_all V_f).2.2.2 U, htarg0 V_f,
      Real.log_div (hqf_all V_f).2.2.1.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact hm_f V_f
  have h6_eq : 3 * (2 * L_half) = 6 * L_half := by ring
  have hlf_raw := (faithfulCarrier_klineLargeField_tail_evenBox F).2.2 L_half 0 ε
    hβ1 (by linarith : 0 ≤ β) le_rfl
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hlf_2881 :
      ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → G,
          klineLargeFieldEffBoltzmann4D G F.rep (N := boxHalf4D (3 * (2 * L_half))) β 0 ε V'
            ∂(linkHaar4D G (boxHalf4D (2 * L_half)))) /
        wilsonPartition4D G (charPlaq G F.rep) β (boxHalf4D (3 * (2 * L_half))) ≤ 1 / 2881) := by
    have hlf' :
        ((∫ V' : Link4D (boxHalf4D (2 * L_half)) → G,
            klineLargeFieldEffBoltzmann4D G F.rep (N := boxHalf4D (6 * L_half)) β 0 ε V'
              ∂(linkHaar4D G (boxHalf4D (2 * L_half)))) /
          wilsonPartition4D G (charPlaq G F.rep) β (boxHalf4D (6 * L_half)) ≤ 1 / 2881) := by
      rw [← hplaq]; exact hlf_raw.trans htail_2881
    simpa only [h6_eq] using hlf'
  have hbulk := (klineBulkCancel_swapDefect_to_dressedSwapDefect4D G F.rep (2 * L_half)
    (by linarith : 0 ≤ β) 0 c_bulk 0 0 hε_pos 2 w0 (fun _ _ ↦ continuous_const)
    q_h (fun V_h ↦ (hqh_all V_h).1) (fun V_h U _ ↦ (hqh_all V_h).2.1 U)
    q_f (fun V_f ↦ (hqf_all V_f).1) (fun V_f U _ ↦ (hqf_all V_f).2.1 U)
    hrem_h hrem_f).2 (δ_lf_h := 1 / 2881) (by norm_num) hlf_2881
  have hdr0 : dressedSwapDefect4D G (charPlaq G F.rep) 0 0 (2 * L_half)
      (localPatchAction4D (N := boxHalf4D (2 * L_half)) (gradedKPPatchPotential 2 w0))
      (localPatchAction4D (N := boxFull4D (2 * L_half)) (gradedKPPatchPotential 2 w0)) = 0 := by
    have hlz : ∀ {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)],
        localPatchAction4D (N := M) (0 : (PatchLinkIdx 2 → G) → ℝ) = fun _ ↦ 0 := by
      intro M _; funext V; exact localPatchAction4D_zero V
    rw [hgrad0, hlz, hlz]
    unfold dressedSwapDefect4D
    have hp0 : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)],
        dressedPartition4D G (charPlaq G F.rep) 0 0 M (fun _ ↦ 0) = 1 := by
      intro M _
      rw [dressedPartition4D_zero_eq_wilsonPartition4D]
      unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
      have hprob : IsProbabilityMeasure (linkHaar4D G M) := by unfold linkHaar4D; infer_instance
      simp
    rw [hp0 (boxHalf4D (2 * L_half)), hp0 (boxFull4D (2 * L_half)), Real.log_one]
    ring
  have hlog2880 : -2 * Real.log (1 - (1 / 2881 : ℝ)) ≤ 1 / 1440 := by
    have h1 := Real.add_one_le_exp (1 / 2880 : ℝ)
    have hprod : Real.exp (1 / 2880 : ℝ) * Real.exp (-(1 / 2880 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (-(1 / 2880 : ℝ)) := Real.exp_pos _
    have hle : Real.exp (-(1 / 2880 : ℝ)) ≤ 1 - (1 / 2881 : ℝ) := by nlinarith
    have hlog_le := Real.log_le_log hpos hle
    rw [Real.log_exp] at hlog_le
    linarith
  have h45 : swapDefect4D G (charPlaq G F.rep) β (6 * L_half) ≤ 1 / 45 := by
    rw [← h6_eq]
    linarith [hbulk, hdr0, hη_bud, hlog2880]
  have h96 := swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G F.rep β (6 * L_half) h45
  have hmul96 : 16 * (6 * L_half) = 96 * L_half := by ring
  rw [hmul96] at h96
  rw [← hplaq] at h45 h96
  exact ⟨h45, h96⟩

/-- **`ASGK4b` (`asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor`).**
Unconditional `Rule 15.6` verification across `ASGK1`–`ASGK4` on `SUNGroup 2` (`SU(2)`) and
`#P1 SUNGroup 3` (`SU(3)`):
1. Exact `x₀ ↔ x₁` connected `ymCov4D` identity on `SUNGroup 3` at `boxFull4D L` and exact `3 + 3`
   `defectSlope` decomposition on `SUNGroup 2`;
2. Exact 6-plane Brillouin-zone symbol `= 3`, `SU(2)` class-angle log-concavity `≤ -1` vs
   Bhanot–Creutz convexity at `β_A = 1`, and `SU(3)` (`dim_g = 8`, `c_R = 1`) `t ∈ [0, 1]`
   electric-toron integral `= 1 / (32 * β ^ 2 * L ^ 6 * N₀)`;
3. Unconditional `SU(2)` and `SU(3)` `klineBalabanEpsilon4D` tail `≤ 1 / 2881` at all `1 ≤ β`,
   `1 ≤ L_half`, plus `a = 0` kernel identity and `¬ SimplyConnectedSpace (SONGroup 3)`. -/
theorem asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor :
    (∀ (β : ℝ) (L : ℕ) [NeZero L] (d : ZMod (2 * L)),
      ymCov4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D L)
          (timeSlice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) L 0)
          (timeSlice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) L d) =
        ymCov4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D L)
          (space1Slice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) L 0)
          (space1Slice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) L d)) ∧
    (∀ (β : ℝ) (L : ℕ) [NeZero L],
      defectSlope (charPlaq (SUNGroup 2) (sunFundRep 2)) β L =
        48 * (L : ℝ) ^ 4 *
          ((ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxHalf4D L)
              (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
                (plaquetteHolonomy4D U (0, plane01_4D))) -
            ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxFull4D L)
              (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
                (plaquetteHolonomy4D U (0, plane01_4D)))) +
           (ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxHalf4D L)
              (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
                (plaquetteHolonomy4D U (0, plane23_4D))) -
            ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxFull4D L)
              (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
                (plaquetteHolonomy4D U (0, plane23_4D)))))) ∧
    freeSixPlanePlaqSymbol ![1, 2, 3, 4] = 3 ∧
    su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1 ∧
    0 < su2MixedPlaqLogCurv 1 0 ∧
    (∀ (β : ℝ) (N₀ L : ℕ), 1 ≤ N₀ →
      (∫ t in (0 : ℝ)..1, electricToronSeamCov 1 8 N₀ L β t) =
        1 / (32 * β ^ 2 * (L : ℝ) ^ 6 * (N₀ : ℝ))) ∧
    (∀ (L_half : ℕ) {β : ℝ}, 1 ≤ L_half → 1 ≤ β →
      (3888 * ((2 * L_half : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * β ^ 144) *
        Real.exp (-(β * klineBalabanEpsilon4D 3 L_half β)) ≤ 1 / 2881) ∧
    (∀ (U : Link4D (boxFull4D 3) → SUNGroup 2) (V : Link4D (boxFull4D 1) → SUNGroup 2),
      klineGlobalBlockKer4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 0 U V = 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, so3_not_simplyConnectedSpace_and_guard_refusal.1⟩
  · intro β L _ d
    exact ((axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer.{0, 0}
      (charPlaq_conj (SUNGroup 3) (sunFundRep 3))
      (charPlaq_inv (SUNGroup 3) (sunFundRep 3)) β).2.1 L d).2
  · intro β L _
    exact (localShift_and_defectSlope_eq_three_elec_add_three_mag
      (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
      (charPlaq_conj (SUNGroup 2) (sunFundRep 2))
      (charPlaq_inv (SUNGroup 2) (sunFundRep 2)) β L).2.2.2
  · refine freeSixPlanePlaqSymbol_eq_three_and_anisotropic_elec_mag_split.2.1 ![1, 2, 3, 4] ?_
    norm_num [Fin.sum_univ_four]
  · exact (unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}.2.1 1 0
      (u := 1 / 2) ⟨by norm_num, by norm_num⟩).2.2 le_rfl
  · exact unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}.2.2 (by norm_num)
  · intro β N₀ L hN₀
    have hi := electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7.2.1 1 β 8 N₀ L hN₀
    rw [hi]; ring
  · intro L_half β hLh hβ1
    exact ((klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
      3 L_half hLh hβ1).2.1
  · intro U V
    exact (klineZeroWire_antiCheat_requires_fineCold_4D
      (sunFaithfulGaugeCarrier 2 le_rfl)).1 _ U V

end

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
