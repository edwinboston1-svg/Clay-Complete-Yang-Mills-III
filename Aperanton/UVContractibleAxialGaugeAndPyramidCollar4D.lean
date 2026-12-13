/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedFibreAndCoarseCumulant4D
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Contractible-Box Axial Tree Gauge, Sharp Linear-`R` Plaquette-Ladder Curvature Bound, and
Disjoint-Pyramid Single-Site `L^k`-Moment Discharge of `hoffB`
(`Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 18,
rows `UCPC1`–`UCPC4` (staked strictly prior to placing this file in `LEAN/`, commit `db0299c14a`).

`W = 0` on classical axial comb gauge fixing on contractible lattice boxes, Cauchy–Schwarz
telescoping of unitary representations, AM-GM / Hölder moment bounds, and flat Polyakov holonomy
obstructions on periodic tori. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`UCPC1` (`prodRangeG`, `deficit_and_frob_prodRangeG_le`, `relBoxCoord4D`, `boxPlaqs4D`,
  `boxAxialTreeHolonomy4D`, `boxAxialGauge4D`, `boxAxialGauge4D_gauge_and_tree_links_eq_one`,
  `boxAxialGauge4D_plaqLadder_deficit_and_frob_le`):**
  Constructs on any four-dimensional periodic torus `Site4D (cube4 M)` (`[NeZero M]`) the global
  axial comb gauge transformation `boxAxialTreeHolonomy4D U z₀` anchored at `z₀`, setting
  `boxAxialGauge4D U z₀ := gaugeTransform4D (boxAxialTreeHolonomy4D U z₀) U`. Proves without any
  small-field hypothesis or `[SimplyConnectedSpace G]` hypothesis that whenever `R + 1 < M`:
  1. All comb-tree links inside `[0, R]^4` around `z₀` equal `1` identically;
  2. Every link `boxAxialGauge4D U z₀ (x, μ)` inside `[0, R]^4` has inverse equal to an ordered
     product `prodRangeG` of at most `3 * R` distinct elementary plaquette holonomies in
     `boxPlaqs4D M R z₀`, yielding the sharp linear-`R` non-perturbative bounds
     `((d : ℝ) - charPlaq G rep (boxAxialGauge4D U z₀ (x, μ))) ≤
       3 * (R : ℝ) * ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p))`
     and squared Frobenius distance to `1` at most `6 * (R : ℝ) * ∑ p ∈ boxPlaqs4D M R z₀, ...`,
     together with exact flat-holonomy trivialization (`plaquetteHolonomy4D U p = 1 →
     boxAxialGauge4D U z₀ (x, μ) = 1`).
* **`UCPC2` (`real_prod_abs_le_avg_pow`, `siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le`):**
  Combines `UCFC1` (`iterCondExpect_disjoint_pyramids_prod_eq`), `UCFC2`
  (`coarseProjSite_idxSite_cellIdx_eq`), `USAA3c-2`, and `ROB1a` with the `k`-variable real AM-GM
  inequality `|∏_{i : Fin k} y i| * (k : ℝ) ≤ ∑_{i : Fin k} |y i| ^ k` to prove that on every
  separated off-diagonal configuration `x ∈ offDiagShell4D k δ ∩ ballN k (N_m * a_m / 4)`, once
  `2 * (2 * (R₀ : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ s ≤ δ` (`1 ≤ R₀`, `s ≤ m`), the `k`-point
  correlator `siteCorr` factorizes **identically** into `k` disjoint coarse-octave pyramids of
  fixed radius `R₀` and satisfies the single-site `L^k`-moment bound
  `|siteCorr ... k x| ≤ (1 / (k : ℝ)) * ∑_{i : Fin k} E_{(V, ω)}[|pyrCondExpect ... (z_c i) ...|^k]`
  with **zero** multi-point cluster expansion and **zero** infinite annulus sum.
* **`UCPC3` (`faithful_hoffB_of_single_pyr_subexp_moment`):**
  Proves that if at a fixed coarse pyramid radius `R₀ ≥ 1` there exists `C_pyr > 0` such that at
  each fixed octave `s : ℕ` and order `k ≥ 2`, eventually in `m`, every single-site radius-`R₀`
  pyramid conditional expectation of `faithfulRescaledCubeField` satisfies
  `E_{(V, ω)}[|pyrCondExpect ...| ^ k] ≤ (C_pyr * (a_s)⁻¹ ^ 4) ^ k * k!`, then choosing `s_δ`
  dyadically via `W ≤ 2^{s_δ} ≤ 2 * (1 + W)` discharges quarter-box linear-`k!` `hoffB` (`OS (E0')`)
  and `(k!)^2` `hoffB` across all `k ≥ 2` and `δ > 0`.
* **`UCPC4` (`su2_flat_toron_contractible_vs_periodic_obstruction`):**
  Two-sided geometric control on `SU2Group` over `cube4 2`: the directional flat connection
  `U_tor e := if e.2 = 3 then su2DiagI else 1` has `plaquetteHolonomy4D U_tor p = 1` on every
  plaquette `p` and gauges to `1` on all four directions at `0` (`R = 0`, `R + 1 < 2`), yet no
  periodic gauge transformation `g : Site4D (cube4 2) → SU2Group` can gauge all axis-3 links to `1`
  (`R = 1`, violating `R + 1 < 2`) because `(su2DiagI)^2 = su2NegOne ≠ 1`.

## What this file does not prove

* `UCPC1` bounds link deviations of `boxAxialGauge4D` on contractible sub-boxes `R + 1 < M` in
  terms of plaquette action deficits; it does not by itself evaluate multi-plaquette Haar–Wilson
  integrals without small-field conditioning.
* `UCPC2` and `UCPC3` reduce quarter-box `hoffB` across all orders `k ≥ 2` and separations `δ > 0`
  to single-site radius-`R₀` pyramid `L^k` moment bounds `hpyr_mom`; that curved multiscale moment
  bound is an explicit hypothesis in `UCPC3` and is not discharged unconditionally here.
* `(UNB)`, unconditional `hoffB`, unconditional `hrot`, unconditional `hv_floor`, unconditional
  `hUrsell4_lb`, and the four-dimensional continuum Yang-Mills mass gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ContinuumO4Restoration4D

noncomputable section

/-!
## Section 1 (`UCPC1`): Contractible-Box Axial Comb Gauge and Sharp Linear-`R` Plaquette-Ladder
Curvature Bound
-/

section ContractibleBoxAxialGauge

/-- Left-to-right ordered group product `u 0 * u 1 * ⋯ * u (k - 1)` of length `k`. -/
def prodRangeG {G : Type*} [Group G] (u : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => prodRangeG u k * u k

@[simp]
private lemma prodRangeG_zero {G : Type*} [Group G] (u : ℕ → G) :
    prodRangeG u 0 = 1 := rfl

@[simp]
private lemma prodRangeG_succ {G : Type*} [Group G] (u : ℕ → G) (k : ℕ) :
    prodRangeG u (k + 1) = prodRangeG u k * u k := rfl

private lemma prodRangeG_congr {G : Type*} [Group G] {u v : ℕ → G} :
    ∀ {k : ℕ}, (∀ r < k, u r = v r) → prodRangeG u k = prodRangeG v k
  | 0, _ => rfl
  | k + 1, h => by
    rw [prodRangeG_succ, prodRangeG_succ,
      prodRangeG_congr (fun r hr ↦ h r (Nat.lt_succ_of_lt hr)),
      h k (Nat.lt_succ_self k)]

private lemma prodRangeG_one {G : Type*} [Group G] {u : ℕ → G} :
    ∀ {k : ℕ}, (∀ r < k, u r = 1) → prodRangeG u k = 1
  | 0, _ => rfl
  | k + 1, hu => by
    rw [prodRangeG_succ, prodRangeG_one (fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)),
      hu k (Nat.lt_succ_self k), mul_one]

private lemma prodRangeG_append {G : Type*} [Group G] (u₁ u₂ : ℕ → G) (n₁ : ℕ) :
    ∀ n₂ : ℕ, prodRangeG u₁ n₁ * prodRangeG u₂ n₂ =
      prodRangeG (fun r ↦ if r < n₁ then u₁ r else u₂ (r - n₁)) (n₁ + n₂)
  | 0 => by
    rw [Nat.add_zero, prodRangeG_zero, mul_one]
    exact prodRangeG_congr fun r hr ↦ by simp [hr]
  | n₂ + 1 => by
    have hlt : ¬ (n₁ + n₂ < n₁) := by omega
    have hsub : n₁ + n₂ - n₁ = n₂ := by omega
    calc prodRangeG u₁ n₁ * prodRangeG u₂ (n₂ + 1)
        = (prodRangeG u₁ n₁ * prodRangeG u₂ n₂) * u₂ n₂ := by
            rw [prodRangeG_succ, mul_assoc]
      _ = prodRangeG (fun r ↦ if r < n₁ then u₁ r else u₂ (r - n₁)) (n₁ + n₂) * u₂ n₂ := by
            rw [prodRangeG_append u₁ u₂ n₁ n₂]
      _ = prodRangeG (fun r ↦ if r < n₁ then u₁ r else u₂ (r - n₁)) (n₁ + (n₂ + 1)) := by
            rw [show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega, prodRangeG_succ]
            simp only [hlt, ↓reduceIte, hsub]

private lemma complex_normSq_sum_range_le {K : ℕ} (z : ℕ → ℂ) :
    Complex.normSq (∑ r ∈ Finset.range K, z r) ≤
      (K : ℝ) * ∑ r ∈ Finset.range K, Complex.normSq (z r) := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, ← sq, ← sq]
  have hre := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun _ ↦ (1 : ℝ)) (fun r ↦ (z r).re)
  have him := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun _ ↦ (1 : ℝ)) (fun r ↦ (z r).im)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hre him
  have hsum : (∑ r ∈ Finset.range K, (z r).re ^ 2) + (∑ r ∈ Finset.range K, (z r).im ^ 2) =
      ∑ r ∈ Finset.range K, Complex.normSq (z r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Complex.normSq_apply]; ring
  have hkh := congrArg ((K : ℝ) * ·) hsum
  rw [mul_add] at hkh
  linarith

private lemma charPlaq_deficit_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (g : G) :
    0 ≤ (d : ℝ) - charPlaq G rep g := by
  have h2 := two_deficit_eq rep 1 g
  rw [inv_one, one_mul] at h2
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (rep.ρ g i j - rep.ρ 1 i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith

private lemma charPlaq_inv_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (g : G) :
    charPlaq G rep g⁻¹ = charPlaq G rep g := by
  have h1 := two_deficit_eq rep g 1
  have h2 := two_deficit_eq rep 1 g
  rw [mul_one] at h1
  rw [inv_one, one_mul] at h2
  have hsym : (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (rep.ρ 1 i j - rep.ρ g i j)) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (rep.ρ g i j - rep.ρ 1 i j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show rep.ρ 1 i j - rep.ρ g i j = -(rep.ρ g i j - rep.ρ 1 i j) by ring,
        Complex.normSq_neg]
  linarith

/-- **UCPC1a (`deficit_and_frob_prodRangeG_le`):**
    Sharp linear-`K` unitary telescoping inequality (zero `2^K` triangle-iteration loss):
    for any unitary representation `rep : ContUnitaryRep G d` and any sequence `u : ℕ → G` of
    length `K : ℕ`:
    1. `∑_{i,j} ‖rep.ρ (prodRangeG u K) i j - δ_{ij}‖² ≤
        2 * K * ∑_{r < K} (d - charPlaq G rep (u r))`;
    2. `(d - charPlaq G rep (prodRangeG u K)) ≤ K * ∑_{r < K} (d - charPlaq G rep (u r))`. -/
theorem deficit_and_frob_prodRangeG_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (u : ℕ → G) (K : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (rep.ρ (prodRangeG u K) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j)) ≤
      2 * (K : ℝ) * ∑ r ∈ Finset.range K, ((d : ℝ) - charPlaq G rep (u r)) ∧
    ((d : ℝ) - charPlaq G rep (prodRangeG u K)) ≤
      (K : ℝ) * ∑ r ∈ Finset.range K, ((d : ℝ) - charPlaq G rep (u r)) := by
  have htel : ∀ (m : ℕ) (i j : Fin d),
      rep.ρ (prodRangeG u m) i j - rep.ρ 1 i j =
        ∑ r ∈ Finset.range m,
          (rep.ρ (prodRangeG u (r + 1)) i j - rep.ρ (prodRangeG u r) i j) := by
    intro m i j
    induction m with
    | zero => simp [prodRangeG]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hstep_sum : ∀ r : ℕ,
      (∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (rep.ρ (prodRangeG u (r + 1)) i j - rep.ρ (prodRangeG u r) i j)) =
      2 * ((d : ℝ) - charPlaq G rep (u r)) := fun r ↦ by
    have h2 := two_deficit_eq rep (prodRangeG u r) (prodRangeG u (r + 1))
    have hcan : (prodRangeG u r)⁻¹ * prodRangeG u (r + 1) = u r := by
      rw [prodRangeG_succ]
      exact inv_mul_cancel_left (prodRangeG u r) (u r)
    rw [hcan] at h2
    exact h2.symm
  have hfrob :
      (∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (rep.ρ (prodRangeG u K) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j)) ≤
      2 * (K : ℝ) * ∑ r ∈ Finset.range K, ((d : ℝ) - charPlaq G rep (u r)) := by
    rw [← rep.ρ_one]
    calc (∑ i : Fin d, ∑ j : Fin d,
            Complex.normSq (rep.ρ (prodRangeG u K) i j - rep.ρ 1 i j))
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            ((K : ℝ) * ∑ r ∈ Finset.range K,
              Complex.normSq (rep.ρ (prodRangeG u (r + 1)) i j - rep.ρ (prodRangeG u r) i j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [htel K i j]
            exact complex_normSq_sum_range_le _
      _ = (K : ℝ) * ∑ r ∈ Finset.range K,
            ∑ i : Fin d, ∑ j : Fin d,
              Complex.normSq (rep.ρ (prodRangeG u (r + 1)) i j - rep.ρ (prodRangeG u r) i j) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = 2 * (K : ℝ) * ∑ r ∈ Finset.range K, ((d : ℝ) - charPlaq G rep (u r)) := by
          simp_rw [hstep_sum, ← Finset.mul_sum]
          ring
  have htot := two_deficit_eq rep 1 (prodRangeG u K)
  rw [inv_one, one_mul, rep.ρ_one] at htot
  exact ⟨hfrob, by linarith⟩

/-- Forward relative coordinate `(x μ - z₀ μ).val ∈ {0, ..., M - 1}` on `Site4D (cube4 M)`. -/
def relBoxCoord4D {M : ℕ} (z₀ x : Site4D (cube4 M)) (μ : Fin 4) : ℕ :=
  (x μ - z₀ μ).val

/-- Finset of all plaquettes on `cube4 M` whose base site `p.1` lies in `[0, R]^4` relative to
    `z₀`. -/
def boxPlaqs4D (M R : ℕ) [NeZero M] (z₀ : Site4D (cube4 M)) : Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (fun p ↦ ∀ α : Fin 4, relBoxCoord4D z₀ p.1 α ≤ R)

private def combSite1 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D z₀ 0 (relBoxCoord4D z₀ x 0)

private def combSite2 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D (combSite1 z₀ x) 1 (relBoxCoord4D z₀ x 1)

private def combSite3 {M : ℕ} (z₀ x : Site4D (cube4 M)) : Site4D (cube4 M) :=
  shiftSiteIter4D (combSite2 z₀ x) 2 (relBoxCoord4D z₀ x 2)

/-- Ordered 4-axis comb holonomy from `z₀` to `x` along axes `0 → 1 → 2 → 3` on `cube4 M`. -/
def boxAxialTreeHolonomy4D {G : Type*} [Group G] {M : ℕ}
    (U : Link4D (cube4 M) → G) (z₀ x : Site4D (cube4 M)) : G :=
  polyakovChain4D U z₀ 0 (relBoxCoord4D z₀ x 0) *
    polyakovChain4D U (combSite1 z₀ x) 1 (relBoxCoord4D z₀ x 1) *
    polyakovChain4D U (combSite2 z₀ x) 2 (relBoxCoord4D z₀ x 2) *
    polyakovChain4D U (combSite3 z₀ x) 3 (relBoxCoord4D z₀ x 3)

/-- Global gauge-transformed configuration `gaugeTransform4D (boxAxialTreeHolonomy4D U z₀) U` on
    `cube4 M`. -/
def boxAxialGauge4D {G : Type*} [Group G] {M : ℕ}
    (U : Link4D (cube4 M) → G) (z₀ : Site4D (cube4 M)) : Link4D (cube4 M) → G :=
  gaugeTransform4D (boxAxialTreeHolonomy4D U z₀) U

private lemma shiftSiteIter4D_coord {M : ℕ} (y : Site4D (cube4 M)) (μ : Fin 4) :
    ∀ (m : ℕ) (α : Fin 4),
      shiftSiteIter4D y μ m α = if α = μ then y α + (m : ZMod (cube4 M α)) else y α
  | 0, α => by
    change y α = _
    split_ifs <;> simp
  | m + 1, α => by
    change Function.update (shiftSiteIter4D y μ m) μ (shiftSiteIter4D y μ m μ + 1) α = _
    by_cases hα : α = μ
    · subst hα
      rw [Function.update_self, shiftSiteIter4D_coord y α m α]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne hα, shiftSiteIter4D_coord y μ m α]
      simp [hα]

@[simp]
private lemma polyakovChain4D_zero {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (y : Site4D N) (μ : Fin 4) :
    polyakovChain4D U y μ 0 = 1 := rfl

private lemma polyakovChain4D_succ {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (y : Site4D N) (μ : Fin 4) (m : ℕ) :
    polyakovChain4D U y μ (m + 1) =
      polyakovChain4D U y μ m * U (shiftSiteIter4D y μ m, μ) := rfl

private lemma charPlaq_conj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (rep : ContUnitaryRep G d) (h u : G) :
    charPlaq G rep (h * u * h⁻¹) = charPlaq G rep u := by
  unfold charPlaq ContUnitaryRep.char
  congr 1
  rw [rep.ρ_mul, rep.ρ_mul, Matrix.trace_mul_comm (rep.ρ h * rep.ρ u) (rep.ρ h⁻¹),
    ← mul_assoc, ← rep.ρ_mul, inv_mul_cancel, rep.ρ_one, one_mul]

private lemma combSite_coords {M : ℕ} [NeZero M] (z₀ x : Site4D (cube4 M)) :
    combSite1 z₀ x 0 = x 0 ∧
    combSite1 z₀ x 1 = z₀ 1 ∧
    combSite1 z₀ x 2 = z₀ 2 ∧
    combSite1 z₀ x 3 = z₀ 3 ∧
    combSite2 z₀ x 0 = x 0 ∧
    combSite2 z₀ x 1 = x 1 ∧
    combSite2 z₀ x 2 = z₀ 2 ∧
    combSite2 z₀ x 3 = z₀ 3 ∧
    combSite3 z₀ x 0 = x 0 ∧
    combSite3 z₀ x 1 = x 1 ∧
    combSite3 z₀ x 2 = x 2 ∧
    combSite3 z₀ x 3 = z₀ 3 ∧
    shiftSiteIter4D (combSite3 z₀ x) 3 (relBoxCoord4D z₀ x 3) = x := by
  have hadd : ∀ μ : Fin 4, z₀ μ + ((relBoxCoord4D z₀ x μ : ℕ) : ZMod (cube4 M μ)) = x μ :=
    fun μ ↦ by
      unfold relBoxCoord4D
      have : NeZero (cube4 M μ) := inferInstance
      rw [ZMod.natCast_zmod_val]
      ring
  have c1_0 : combSite1 z₀ x 0 = x 0 := by
    unfold combSite1; rw [shiftSiteIter4D_coord]; simp only [↓reduceIte]; exact hadd 0
  have c1_1 : combSite1 z₀ x 1 = z₀ 1 := by
    unfold combSite1; rw [shiftSiteIter4D_coord]; simp
  have c1_2 : combSite1 z₀ x 2 = z₀ 2 := by
    unfold combSite1; rw [shiftSiteIter4D_coord]; simp
  have c1_3 : combSite1 z₀ x 3 = z₀ 3 := by
    unfold combSite1; rw [shiftSiteIter4D_coord]; simp
  have c2_0 : combSite2 z₀ x 0 = x 0 := by
    unfold combSite2; rw [shiftSiteIter4D_coord]; simp [c1_0]
  have c2_1 : combSite2 z₀ x 1 = x 1 := by
    unfold combSite2; rw [shiftSiteIter4D_coord]; simp only [↓reduceIte]; rw [c1_1, hadd 1]
  have c2_2 : combSite2 z₀ x 2 = z₀ 2 := by
    unfold combSite2; rw [shiftSiteIter4D_coord]; simp [c1_2]
  have c2_3 : combSite2 z₀ x 3 = z₀ 3 := by
    unfold combSite2; rw [shiftSiteIter4D_coord]; simp [c1_3]
  have c3_0 : combSite3 z₀ x 0 = x 0 := by
    unfold combSite3; rw [shiftSiteIter4D_coord]; simp [c2_0]
  have c3_1 : combSite3 z₀ x 1 = x 1 := by
    unfold combSite3; rw [shiftSiteIter4D_coord]; simp [c2_1]
  have c3_2 : combSite3 z₀ x 2 = x 2 := by
    unfold combSite3; rw [shiftSiteIter4D_coord]; simp only [↓reduceIte]; rw [c2_2, hadd 2]
  have c3_3 : combSite3 z₀ x 3 = z₀ 3 := by
    unfold combSite3; rw [shiftSiteIter4D_coord]; simp [c2_3]
  refine ⟨c1_0, c1_1, c1_2, c1_3, c2_0, c2_1, c2_2, c2_3, c3_0, c3_1, c3_2, c3_3, ?_⟩
  funext α
  rw [shiftSiteIter4D_coord]
  rcases (show α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 by fin_cases α <;> decide) with rfl | rfl | rfl | rfl
  · simp [c3_0]
  · simp [c3_1]
  · simp [c3_2]
  · simp only [↓reduceIte]; rw [c3_3, hadd 3]

private lemma relBoxCoord4D_shiftSite4D {M : ℕ} [NeZero M] (z₀ y : Site4D (cube4 M))
    (ν α : Fin 4) (hno_wrap : relBoxCoord4D z₀ y ν + 1 < M) :
    relBoxCoord4D z₀ (shiftSite4D y ν) α =
      if α = ν then relBoxCoord4D z₀ y ν + 1 else relBoxCoord4D z₀ y α := by
  by_cases hα : α = ν
  · subst hα
    simp only [↓reduceIte, relBoxCoord4D]
    unfold shiftSite4D
    rw [Function.update_self]
    have : NeZero (cube4 M α) := inferInstance
    have hsub : y α + 1 - z₀ α = ((relBoxCoord4D z₀ y α + 1 : ℕ) : ZMod (cube4 M α)) := by
      unfold relBoxCoord4D
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hsub]
    have hlt : relBoxCoord4D z₀ y α + 1 < cube4 M α := hno_wrap
    exact ZMod.val_natCast_of_lt hlt
  · simp only [hα, ↓reduceIte, relBoxCoord4D]
    unfold shiftSite4D
    rw [Function.update_of_ne hα]

/-- **UCPC1b (`boxAxialGauge4D_gauge_and_tree_links_eq_one`):**
    Exact gauge-equivalence and comb-tree link trivialization of `boxAxialGauge4D U z₀`:
    1. `boxAxialGauge4D U z₀ = gaugeTransform4D (boxAxialTreeHolonomy4D U z₀) U` and preserves
       `charPlaq G rep (plaquetteHolonomy4D ... p)` at every plaquette `p`;
    2. Axis-3 links equal `1` whenever `relBoxCoord4D z₀ y 3 + 1 < M`;
    3. Axis-2 links equal `1` on the `n₃ = 0` hyperplane whenever `relBoxCoord4D z₀ y 2 + 1 < M`;
    4. Axis-1 links equal `1` on the `n₃ = n₂ = 0` plane whenever `relBoxCoord4D z₀ y 1 + 1 < M`;
    5. Axis-0 links equal `1` on the `n₃ = n₂ = n₁ = 0` line whenever
       `relBoxCoord4D z₀ y 0 + 1 < M`. -/
theorem boxAxialGauge4D_gauge_and_tree_links_eq_one
    {G : Type*} [Group G] [TopologicalSpace G] {d M : ℕ} [NeZero M]
    (rep : ContUnitaryRep G d) (U : Link4D (cube4 M) → G) (z₀ : Site4D (cube4 M)) :
    boxAxialGauge4D U z₀ = gaugeTransform4D (boxAxialTreeHolonomy4D U z₀) U ∧
    (∀ p : Plaquette4D (cube4 M),
      charPlaq G rep (plaquetteHolonomy4D (boxAxialGauge4D U z₀) p) =
        charPlaq G rep (plaquetteHolonomy4D U p)) ∧
    (∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 + 1 < M →
      boxAxialGauge4D U z₀ (y, 3) = 1) ∧
    (∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 + 1 < M →
      boxAxialGauge4D U z₀ (y, 2) = 1) ∧
    (∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 →
      relBoxCoord4D z₀ y 1 + 1 < M → boxAxialGauge4D U z₀ (y, 1) = 1) ∧
    (∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 →
      relBoxCoord4D z₀ y 1 = 0 → relBoxCoord4D z₀ y 0 + 1 < M →
      boxAxialGauge4D U z₀ (y, 0) = 1) := by
  have hplaq_inv : ∀ p : Plaquette4D (cube4 M),
      charPlaq G rep (plaquetteHolonomy4D (boxAxialGauge4D U z₀) p) =
        charPlaq G rep (plaquetteHolonomy4D U p) := fun p ↦ by
    unfold boxAxialGauge4D
    rw [plaquetteHolonomy4D_gaugeTransform]
    exact charPlaq_conj rep (boxAxialTreeHolonomy4D U z₀ p.1) (plaquetteHolonomy4D U p)
  have h3 : ∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 + 1 < M →
      boxAxialGauge4D U z₀ (y, 3) = 1 := by
    intro y hy3
    have hc0 : relBoxCoord4D z₀ (shiftSite4D y 3) 0 = relBoxCoord4D z₀ y 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 3 0 hy3]; simp
    have hc1 : relBoxCoord4D z₀ (shiftSite4D y 3) 1 = relBoxCoord4D z₀ y 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 3 1 hy3]; simp
    have hc2 : relBoxCoord4D z₀ (shiftSite4D y 3) 2 = relBoxCoord4D z₀ y 2 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 3 2 hy3]; simp
    have hc3 : relBoxCoord4D z₀ (shiftSite4D y 3) 3 = relBoxCoord4D z₀ y 3 + 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 3 3 hy3]; simp
    have hs1 : combSite1 z₀ (shiftSite4D y 3) = combSite1 z₀ y := by
      unfold combSite1; rw [hc0]
    have hs2 : combSite2 z₀ (shiftSite4D y 3) = combSite2 z₀ y := by
      unfold combSite2; rw [hs1, hc1]
    have hs3 : combSite3 z₀ (shiftSite4D y 3) = combSite3 z₀ y := by
      unfold combSite3; rw [hs2, hc2]
    have hshift_hol : boxAxialTreeHolonomy4D U z₀ (shiftSite4D y 3) =
        boxAxialTreeHolonomy4D U z₀ y * U (y, 3) := by
      unfold boxAxialTreeHolonomy4D
      rw [hc0, hs1, hc1, hs2, hc2, hs3, hc3, polyakovChain4D_succ,
        (combSite_coords z₀ y).2.2.2.2.2.2.2.2.2.2.2.2]
      simp only [mul_assoc]
    unfold boxAxialGauge4D gaugeTransform4D
    dsimp only
    rw [hshift_hol, mul_inv_cancel]
  have h2 : ∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 + 1 < M →
      boxAxialGauge4D U z₀ (y, 2) = 1 := by
    intro y hy30 hy2
    have hc0 : relBoxCoord4D z₀ (shiftSite4D y 2) 0 = relBoxCoord4D z₀ y 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 2 0 hy2]; simp
    have hc1 : relBoxCoord4D z₀ (shiftSite4D y 2) 1 = relBoxCoord4D z₀ y 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 2 1 hy2]; simp
    have hc2 : relBoxCoord4D z₀ (shiftSite4D y 2) 2 = relBoxCoord4D z₀ y 2 + 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 2 2 hy2]; simp
    have hc3 : relBoxCoord4D z₀ (shiftSite4D y 2) 3 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 2 3 hy2]; simp [hy30]
    have hs1 : combSite1 z₀ (shiftSite4D y 2) = combSite1 z₀ y := by
      unfold combSite1; rw [hc0]
    have hs2 : combSite2 z₀ (shiftSite4D y 2) = combSite2 z₀ y := by
      unfold combSite2; rw [hs1, hc1]
    have hy_eq : shiftSiteIter4D (combSite2 z₀ y) 2 (relBoxCoord4D z₀ y 2) = y := by
      have hend := (combSite_coords z₀ y).2.2.2.2.2.2.2.2.2.2.2.2
      rw [hy30] at hend
      exact hend
    have hshift_hol : boxAxialTreeHolonomy4D U z₀ (shiftSite4D y 2) =
        boxAxialTreeHolonomy4D U z₀ y * U (y, 2) := by
      unfold boxAxialTreeHolonomy4D
      simp only [hc0, hc1, hc2, hc3, hy30, hs1, hs2, polyakovChain4D_zero, mul_one,
        polyakovChain4D_succ, hy_eq, mul_assoc]
    unfold boxAxialGauge4D gaugeTransform4D
    dsimp only
    rw [hshift_hol, mul_inv_cancel]
  have h1 : ∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 →
      relBoxCoord4D z₀ y 1 + 1 < M → boxAxialGauge4D U z₀ (y, 1) = 1 := by
    intro y hy30 hy20 hy1
    have hc0 : relBoxCoord4D z₀ (shiftSite4D y 1) 0 = relBoxCoord4D z₀ y 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 1 0 hy1]; simp
    have hc1 : relBoxCoord4D z₀ (shiftSite4D y 1) 1 = relBoxCoord4D z₀ y 1 + 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 1 1 hy1]; simp
    have hc2 : relBoxCoord4D z₀ (shiftSite4D y 1) 2 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 1 2 hy1]; simp [hy20]
    have hc3 : relBoxCoord4D z₀ (shiftSite4D y 1) 3 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 1 3 hy1]; simp [hy30]
    have hs1 : combSite1 z₀ (shiftSite4D y 1) = combSite1 z₀ y := by
      unfold combSite1; rw [hc0]
    have hy_eq : shiftSiteIter4D (combSite1 z₀ y) 1 (relBoxCoord4D z₀ y 1) = y := by
      have hend := (combSite_coords z₀ y).2.2.2.2.2.2.2.2.2.2.2.2
      rw [hy30] at hend
      change combSite3 z₀ y = y at hend
      unfold combSite3 at hend
      rw [hy20] at hend
      exact hend
    have hshift_hol : boxAxialTreeHolonomy4D U z₀ (shiftSite4D y 1) =
        boxAxialTreeHolonomy4D U z₀ y * U (y, 1) := by
      unfold boxAxialTreeHolonomy4D
      simp only [hc0, hc1, hc2, hc3, hy20, hy30, hs1, polyakovChain4D_zero, mul_one,
        polyakovChain4D_succ, hy_eq, mul_assoc]
    unfold boxAxialGauge4D gaugeTransform4D
    dsimp only
    rw [hshift_hol, mul_inv_cancel]
  have h0 : ∀ y : Site4D (cube4 M), relBoxCoord4D z₀ y 3 = 0 → relBoxCoord4D z₀ y 2 = 0 →
      relBoxCoord4D z₀ y 1 = 0 → relBoxCoord4D z₀ y 0 + 1 < M →
      boxAxialGauge4D U z₀ (y, 0) = 1 := by
    intro y hy30 hy20 hy10 hy0
    have hc0 : relBoxCoord4D z₀ (shiftSite4D y 0) 0 = relBoxCoord4D z₀ y 0 + 1 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 0 0 hy0]; simp
    have hc1 : relBoxCoord4D z₀ (shiftSite4D y 0) 1 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 0 1 hy0]; simp [hy10]
    have hc2 : relBoxCoord4D z₀ (shiftSite4D y 0) 2 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 0 2 hy0]; simp [hy20]
    have hc3 : relBoxCoord4D z₀ (shiftSite4D y 0) 3 = 0 := by
      rw [relBoxCoord4D_shiftSite4D z₀ y 0 3 hy0]; simp [hy30]
    have hy_eq : shiftSiteIter4D z₀ 0 (relBoxCoord4D z₀ y 0) = y := by
      have hend := (combSite_coords z₀ y).2.2.2.2.2.2.2.2.2.2.2.2
      rw [hy30] at hend
      change combSite3 z₀ y = y at hend
      unfold combSite3 at hend
      rw [hy20] at hend
      change combSite2 z₀ y = y at hend
      unfold combSite2 at hend
      rw [hy10] at hend
      exact hend
    have hshift_hol : boxAxialTreeHolonomy4D U z₀ (shiftSite4D y 0) =
        boxAxialTreeHolonomy4D U z₀ y * U (y, 0) := by
      unfold boxAxialTreeHolonomy4D
      simp only [hc0, hc1, hc2, hc3, hy10, hy20, hy30, polyakovChain4D_zero, mul_one,
        polyakovChain4D_succ, hy_eq]
    unfold boxAxialGauge4D gaugeTransform4D
    dsimp only
    rw [hshift_hol, mul_inv_cancel]
  exact ⟨rfl, hplaq_inv, h3, h2, h1, h0⟩

private lemma plaq_ladder_inv_iter {G : Type*} [Group G] {M : ℕ}
    (V : Link4D (cube4 M) → G) (y : Site4D (cube4 M)) {μ ν : Fin 4} (hμν : μ < ν) :
    ∀ {n : ℕ},
      (∀ k < n, V (shiftSiteIter4D y ν k, ν) = 1 ∧
        V (shiftSite4D (shiftSiteIter4D y ν k) μ, ν) = 1) →
      (V (shiftSiteIter4D y ν n, μ))⁻¹ =
        (V (y, μ))⁻¹ *
          prodRangeG (fun k ↦ plaquetteHolonomy4D V (shiftSiteIter4D y ν k, ⟨(μ, ν), hμν⟩)) n
  | 0, _ => by change (V (y, μ))⁻¹ = _; rw [prodRangeG_zero, mul_one]
  | n + 1, h1 => by
    have ih := plaq_ladder_inv_iter V y hμν (fun k hk ↦ h1 k (Nat.lt_succ_of_lt hk))
    obtain ⟨hv0, hv1⟩ := h1 n (Nat.lt_succ_self n)
    set y_n := shiftSiteIter4D y ν n
    have hplaq : plaquetteHolonomy4D V (y_n, ⟨(μ, ν), hμν⟩) =
        V (y_n, μ) * (V (shiftSite4D y_n ν, μ))⁻¹ := by
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hv0, hv1, mul_one, inv_one, mul_one]
    have hstep : (V (shiftSite4D y_n ν, μ))⁻¹ =
        (V (y_n, μ))⁻¹ * plaquetteHolonomy4D V (y_n, ⟨(μ, ν), hμν⟩) := by
      rw [hplaq, inv_mul_cancel_left]
    change (V (shiftSite4D y_n ν, μ))⁻¹ = _
    rw [hstep, ih, prodRangeG_succ, mul_assoc]

/-- **UCPC1c (`boxAxialGauge4D_plaqLadder_deficit_and_frob_le`):**
    Non-perturbative contractible-box curvature bound on `[0, R]^4 ⊂ cube4 M` (`R + 1 < M`) with
    **zero** small-field hypothesis and **zero** `[SimplyConnectedSpace G]` hypothesis:
    for every `x` with `∀ α, relBoxCoord4D z₀ x α ≤ R` and every `μ : Fin 4`:
    1. Flat-holonomy trivialization: if `plaquetteHolonomy4D U p = 1` for all
       `p ∈ boxPlaqs4D M R z₀`, then `boxAxialGauge4D U z₀ (x, μ) = 1`;
    2. Plaquette-deficit bound:
       `((d : ℝ) - charPlaq G rep (boxAxialGauge4D U z₀ (x, μ))) ≤
         3 * (R : ℝ) * ∑ p ∈ boxPlaqs4D M R z₀,
           ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p))`;
    3. Squared Frobenius norm bound:
       `∑_{i,j} ‖rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j - δ_{ij}‖² ≤
         6 * (R : ℝ) * ∑ p ∈ boxPlaqs4D M R z₀,
           ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p))`. -/
theorem boxAxialGauge4D_plaqLadder_deficit_and_frob_le
    {G : Type*} [Group G] [TopologicalSpace G] {d M R : ℕ} [NeZero M]
    (hRM : R + 1 < M)
    (rep : ContUnitaryRep G d) (U : Link4D (cube4 M) → G) (z₀ x : Site4D (cube4 M))
    (hx : ∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R) (μ : Fin 4) :
    ((∀ p ∈ boxPlaqs4D M R z₀, plaquetteHolonomy4D U p = 1) →
      boxAxialGauge4D U z₀ (x, μ) = 1) ∧
    ((d : ℝ) - charPlaq G rep (boxAxialGauge4D U z₀ (x, μ))) ≤
      3 * (R : ℝ) *
        ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) ∧
    (∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq
          (rep.ρ (boxAxialGauge4D U z₀ (x, μ)) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j)) ≤
      6 * (R : ℝ) *
        ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) := by
  set V := boxAxialGauge4D U z₀
  obtain ⟨hV_eq, hV_plaq, hV3, hV2, hV1, hV0⟩ :=
    boxAxialGauge4D_gauge_and_tree_links_eq_one rep U z₀
  obtain ⟨c1_0, c1_1, c1_2, c1_3, c2_0, c2_1, c2_2, c2_3, c3_0, c3_1, c3_2, c3_3, hc3_end⟩ :=
    combSite_coords z₀ x
  have hrel_iter : ∀ (y : Site4D (cube4 M)) (ν : Fin 4), relBoxCoord4D z₀ y ν = 0 →
      ∀ {k : ℕ}, k < M → ∀ α : Fin 4,
        relBoxCoord4D z₀ (shiftSiteIter4D y ν k) α =
          if α = ν then k else relBoxCoord4D z₀ y α := by
    intro y ν hy0 k hk α
    unfold relBoxCoord4D
    rw [shiftSiteIter4D_coord]
    by_cases hα : α = ν
    · subst hα
      simp only [↓reduceIte]
      have hy_eq : y α = z₀ α := by
        have hv : (y α - z₀ α).val = 0 := hy0
        have h0 : y α - z₀ α = 0 := by
          rw [← ZMod.natCast_zmod_val (y α - z₀ α), hv, Nat.cast_zero]
        exact sub_eq_zero.mp h0
      rw [hy_eq, add_sub_cancel_left]
      exact ZMod.val_natCast_of_lt hk
    · simp [hα]
  -- Express `(V (x, μ))⁻¹` as `prodRangeG (fun r ↦ plaquetteHolonomy4D V (pSeq r)) L`
  -- with `L ≤ 3 * R`, `Set.InjOn pSeq (Finset.range L)`, and `pSeq r ∈ boxPlaqs4D M R z₀`!
  have hex_seq : ∃ (L : ℕ) (pSeq : ℕ → Plaquette4D (cube4 M)),
      L ≤ 3 * R ∧
      (V (x, μ))⁻¹ = prodRangeG (fun r ↦ plaquetteHolonomy4D V (pSeq r)) L ∧
      (∀ r < L, pSeq r ∈ boxPlaqs4D M R z₀) ∧
      (∀ a < L, ∀ b < L, pSeq a = pSeq b → a = b) := by
    have hn0 : relBoxCoord4D z₀ x 0 ≤ R := hx 0
    have hn1 : relBoxCoord4D z₀ x 1 ≤ R := hx 1
    have hn2 : relBoxCoord4D z₀ x 2 ≤ R := hx 2
    have hn3 : relBoxCoord4D z₀ x 3 ≤ R := hx 3
    have hc1_r0 : relBoxCoord4D z₀ (combSite1 z₀ x) 0 = relBoxCoord4D z₀ x 0 := by
      unfold relBoxCoord4D; rw [c1_0]
    have hc1_r1 : relBoxCoord4D z₀ (combSite1 z₀ x) 1 = 0 := by
      unfold relBoxCoord4D; rw [c1_1, sub_self, ZMod.val_zero]
    have hc1_r2 : relBoxCoord4D z₀ (combSite1 z₀ x) 2 = 0 := by
      unfold relBoxCoord4D; rw [c1_2, sub_self, ZMod.val_zero]
    have hc1_r3 : relBoxCoord4D z₀ (combSite1 z₀ x) 3 = 0 := by
      unfold relBoxCoord4D; rw [c1_3, sub_self, ZMod.val_zero]
    have hc2_r0 : relBoxCoord4D z₀ (combSite2 z₀ x) 0 = relBoxCoord4D z₀ x 0 := by
      unfold relBoxCoord4D; rw [c2_0]
    have hc2_r1 : relBoxCoord4D z₀ (combSite2 z₀ x) 1 = relBoxCoord4D z₀ x 1 := by
      unfold relBoxCoord4D; rw [c2_1]
    have hc2_r2 : relBoxCoord4D z₀ (combSite2 z₀ x) 2 = 0 := by
      unfold relBoxCoord4D; rw [c2_2, sub_self, ZMod.val_zero]
    have hc2_r3 : relBoxCoord4D z₀ (combSite2 z₀ x) 3 = 0 := by
      unfold relBoxCoord4D; rw [c2_3, sub_self, ZMod.val_zero]
    have hc3_r0 : relBoxCoord4D z₀ (combSite3 z₀ x) 0 = relBoxCoord4D z₀ x 0 := by
      unfold relBoxCoord4D; rw [c3_0]
    have hc3_r1 : relBoxCoord4D z₀ (combSite3 z₀ x) 1 = relBoxCoord4D z₀ x 1 := by
      unfold relBoxCoord4D; rw [c3_1]
    have hc3_r2 : relBoxCoord4D z₀ (combSite3 z₀ x) 2 = relBoxCoord4D z₀ x 2 := by
      unfold relBoxCoord4D; rw [c3_2]
    have hc3_r3 : relBoxCoord4D z₀ (combSite3 z₀ x) 3 = 0 := by
      unfold relBoxCoord4D; rw [c3_3, sub_self, ZMod.val_zero]
    -- Helper for Step A (`ν = 3`, `hμ3 : μ' < 3`):
    have hstepA : ∀ (μ' : Fin 4) (hμ3 : μ' < 3),
        let pA : ℕ → Plaquette4D (cube4 M) :=
          fun k ↦ (shiftSiteIter4D (combSite3 z₀ x) 3 k, ⟨(μ', 3), hμ3⟩)
        (V (x, μ'))⁻¹ = (V (combSite3 z₀ x, μ'))⁻¹ *
          prodRangeG (fun k ↦ plaquetteHolonomy4D V (pA k)) (relBoxCoord4D z₀ x 3) ∧
        (∀ k < relBoxCoord4D z₀ x 3, pA k ∈ boxPlaqs4D M R z₀ ∧
          (pA k).2.1.2 = 3 ∧ relBoxCoord4D z₀ (pA k).1 3 = k) := by
      intro μ' hμ3 pA
      have hcondA : ∀ k < relBoxCoord4D z₀ x 3,
          V (shiftSiteIter4D (combSite3 z₀ x) 3 k, 3) = 1 ∧
          V (shiftSite4D (shiftSiteIter4D (combSite3 z₀ x) 3 k) μ', 3) = 1 := by
        intro k hk
        have hkM : k < M := by omega
        have hr3 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite3 z₀ x) 3 k) 3 = k := by
          rw [hrel_iter (combSite3 z₀ x) 3 hc3_r3 hkM 3]; simp
        have hne : (3 : Fin 4) ≠ μ' := ne_of_gt hμ3
        have hr3_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite3 z₀ x) 3 k) μ') 3 = k := by
          unfold relBoxCoord4D shiftSite4D
          rw [Function.update_of_ne hne]
          exact hr3
        exact ⟨hV3 _ (by omega), hV3 _ (by omega)⟩
      have hit := plaq_ladder_inv_iter V (combSite3 z₀ x) hμ3 hcondA
      rw [hc3_end] at hit
      refine ⟨hit, fun k hk ↦ ⟨?_, rfl, ?_⟩⟩
      · rw [boxPlaqs4D, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun α ↦ ?_⟩
        rw [hrel_iter (combSite3 z₀ x) 3 hc3_r3 (by omega) α]
        fin_cases α
        · simp [hc3_r0, hn0]
        · simp [hc3_r1, hn1]
        · simp [hc3_r2, hn2]
        · simp; omega
      · rw [hrel_iter (combSite3 z₀ x) 3 hc3_r3 (by omega) 3]; simp
    -- Helper for Step B (`ν = 2`, `hμ2 : μ' < 2`):
    have hstepB : ∀ (μ' : Fin 4) (hμ2 : μ' < 2),
        let pB : ℕ → Plaquette4D (cube4 M) :=
          fun k ↦ (shiftSiteIter4D (combSite2 z₀ x) 2 k, ⟨(μ', 2), hμ2⟩)
        (V (combSite3 z₀ x, μ'))⁻¹ = (V (combSite2 z₀ x, μ'))⁻¹ *
          prodRangeG (fun k ↦ plaquetteHolonomy4D V (pB k)) (relBoxCoord4D z₀ x 2) ∧
        (∀ k < relBoxCoord4D z₀ x 2, pB k ∈ boxPlaqs4D M R z₀ ∧
          (pB k).2.1.2 = 2 ∧ relBoxCoord4D z₀ (pB k).1 2 = k) := by
      intro μ' hμ2 pB
      have hcondB : ∀ k < relBoxCoord4D z₀ x 2,
          V (shiftSiteIter4D (combSite2 z₀ x) 2 k, 2) = 1 ∧
          V (shiftSite4D (shiftSiteIter4D (combSite2 z₀ x) 2 k) μ', 2) = 1 := by
        intro k hk
        have hkM : k < M := by omega
        have hr2 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite2 z₀ x) 2 k) 2 = k := by
          rw [hrel_iter (combSite2 z₀ x) 2 hc2_r2 hkM 2]; simp
        have hr3 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite2 z₀ x) 2 k) 3 = 0 := by
          rw [hrel_iter (combSite2 z₀ x) 2 hc2_r2 hkM 3]; simp [hc2_r3]
        have hne2 : (2 : Fin 4) ≠ μ' := ne_of_gt hμ2
        have hne3 : (3 : Fin 4) ≠ μ' := ne_of_gt (lt_trans hμ2 (by decide : (2 : Fin 4) < 3))
        have hr2_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite2 z₀ x) 2 k) μ') 2 = k := by
          unfold relBoxCoord4D shiftSite4D; rw [Function.update_of_ne hne2]; exact hr2
        have hr3_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite2 z₀ x) 2 k) μ') 3 = 0 := by
          unfold relBoxCoord4D shiftSite4D; rw [Function.update_of_ne hne3]; exact hr3
        exact ⟨hV2 _ hr3 (by omega), hV2 _ hr3_sh (by omega)⟩
      have hit := plaq_ladder_inv_iter V (combSite2 z₀ x) hμ2 hcondB
      refine ⟨hit, fun k hk ↦ ⟨?_, rfl, ?_⟩⟩
      · rw [boxPlaqs4D, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun α ↦ ?_⟩
        rw [hrel_iter (combSite2 z₀ x) 2 hc2_r2 (by omega) α]
        fin_cases α
        · simp [hc2_r0, hn0]
        · simp [hc2_r1, hn1]
        · simp; omega
        · simp [hc2_r3]
      · rw [hrel_iter (combSite2 z₀ x) 2 hc2_r2 (by omega) 2]; simp
    -- Helper for Step C (`ν = 1`, `μ = 0`):
    have hstepC :
        let pC : ℕ → Plaquette4D (cube4 M) :=
          fun k ↦ (shiftSiteIter4D (combSite1 z₀ x) 1 k, ⟨(0, 1), by decide⟩)
        (V (combSite2 z₀ x, 0))⁻¹ = (V (combSite1 z₀ x, 0))⁻¹ *
          prodRangeG (fun k ↦ plaquetteHolonomy4D V (pC k)) (relBoxCoord4D z₀ x 1) ∧
        (∀ k < relBoxCoord4D z₀ x 1, pC k ∈ boxPlaqs4D M R z₀ ∧
          (pC k).2.1.2 = 1 ∧ relBoxCoord4D z₀ (pC k).1 1 = k) := by
      intro pC
      have hcondC : ∀ k < relBoxCoord4D z₀ x 1,
          V (shiftSiteIter4D (combSite1 z₀ x) 1 k, 1) = 1 ∧
          V (shiftSite4D (shiftSiteIter4D (combSite1 z₀ x) 1 k) 0, 1) = 1 := by
        intro k hk
        have hkM : k < M := by omega
        have hr1 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite1 z₀ x) 1 k) 1 = k := by
          rw [hrel_iter (combSite1 z₀ x) 1 hc1_r1 hkM 1]; simp
        have hr2 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite1 z₀ x) 1 k) 2 = 0 := by
          rw [hrel_iter (combSite1 z₀ x) 1 hc1_r1 hkM 2]; simp [hc1_r2]
        have hr3 : relBoxCoord4D z₀ (shiftSiteIter4D (combSite1 z₀ x) 1 k) 3 = 0 := by
          rw [hrel_iter (combSite1 z₀ x) 1 hc1_r1 hkM 3]; simp [hc1_r3]
        have hr1_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite1 z₀ x) 1 k) 0) 1 = k := by
          unfold relBoxCoord4D shiftSite4D
          rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
          exact hr1
        have hr2_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite1 z₀ x) 1 k) 0) 2 = 0 := by
          unfold relBoxCoord4D shiftSite4D
          rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
          exact hr2
        have hr3_sh : relBoxCoord4D z₀
            (shiftSite4D (shiftSiteIter4D (combSite1 z₀ x) 1 k) 0) 3 = 0 := by
          unfold relBoxCoord4D shiftSite4D
          rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
          exact hr3
        exact ⟨hV1 _ hr3 hr2 (by omega), hV1 _ hr3_sh hr2_sh (by omega)⟩
      have hit := plaq_ladder_inv_iter V (combSite1 z₀ x) (by decide : (0 : Fin 4) < 1) hcondC
      refine ⟨hit, fun k hk ↦ ⟨?_, rfl, ?_⟩⟩
      · rw [boxPlaqs4D, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun α ↦ ?_⟩
        rw [hrel_iter (combSite1 z₀ x) 1 hc1_r1 (by omega) α]
        fin_cases α
        · simp [hc1_r0, hn0]
        · simp; omega
        · simp [hc1_r2]
        · simp [hc1_r3]
      · rw [hrel_iter (combSite1 z₀ x) 1 hc1_r1 (by omega) 1]; simp
    -- Dispatch on `μ ∈ {0, 1, 2, 3}`:
    rcases (show μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 by fin_cases μ <;> decide) with rfl | rfl | rfl | rfl
    · -- `μ = 0`: `n₁ + n₂ + n₃ ≤ 3 * R` plaquettes
      obtain ⟨hA_eq, hA_pr⟩ := hstepA 0 (by decide : (0 : Fin 4) < 3)
      obtain ⟨hB_eq, hB_pr⟩ := hstepB 0 (by decide : (0 : Fin 4) < 2)
      obtain ⟨hC_eq, hC_pr⟩ := hstepC
      have hbase0 : V (combSite1 z₀ x, 0) = 1 :=
        hV0 _ hc1_r3 hc1_r2 hc1_r1 (by omega)
      set n1 := relBoxCoord4D z₀ x 1
      set n2 := relBoxCoord4D z₀ x 2
      set n3 := relBoxCoord4D z₀ x 3
      let pC : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite1 z₀ x) 1 k, ⟨(0, 1), by decide⟩)
      let pB : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite2 z₀ x) 2 k, ⟨(0, 2), by decide⟩)
      let pA : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite3 z₀ x) 3 k, ⟨(0, 3), by decide⟩)
      let pCB : ℕ → Plaquette4D (cube4 M) := fun r ↦ if r < n1 then pC r else pB (r - n1)
      let pSeq : ℕ → Plaquette4D (cube4 M) :=
        fun r ↦ if r < n1 + n2 then pCB r else pA (r - (n1 + n2))
      refine ⟨(n1 + n2) + n3, pSeq, by omega, ?_, ?_, ?_⟩
      · rw [hA_eq, hB_eq, hC_eq, hbase0, inv_one, one_mul]
        have hap1 := prodRangeG_append
          (fun k ↦ plaquetteHolonomy4D V (pC k))
          (fun k ↦ plaquetteHolonomy4D V (pB k)) n1 n2
        have hcb_fn : (fun r ↦ if r < n1 then plaquetteHolonomy4D V (pC r)
            else plaquetteHolonomy4D V (pB (r - n1))) =
            fun r ↦ plaquetteHolonomy4D V (pCB r) := by
          funext r; dsimp [pCB]; split_ifs <;> rfl
        rw [hcb_fn] at hap1
        rw [hap1]
        have hap2 := prodRangeG_append
          (fun r ↦ plaquetteHolonomy4D V (pCB r))
          (fun k ↦ plaquetteHolonomy4D V (pA k)) (n1 + n2) n3
        have hseq_fn : (fun r ↦ if r < n1 + n2 then plaquetteHolonomy4D V (pCB r)
            else plaquetteHolonomy4D V (pA (r - (n1 + n2)))) =
            fun r ↦ plaquetteHolonomy4D V (pSeq r) := by
          funext r; dsimp [pSeq]; split_ifs <;> rfl
        rw [hseq_fn] at hap2
        exact hap2
      · intro r hr
        dsimp only [pSeq, pCB]
        split_ifs with h12 h1
        · exact (hC_pr r h1).1
        · exact (hB_pr (r - n1) (by omega)).1
        · exact (hA_pr (r - (n1 + n2)) (by omega)).1
      · intro a ha b hb hab
        have tag : ∀ r < (n1 + n2) + n3,
            (r < n1 → (pSeq r).2.1.2 = 1 ∧ relBoxCoord4D z₀ (pSeq r).1 1 = r) ∧
            (n1 ≤ r ∧ r < n1 + n2 →
              (pSeq r).2.1.2 = 2 ∧ relBoxCoord4D z₀ (pSeq r).1 2 = r - n1) ∧
            (n1 + n2 ≤ r →
              (pSeq r).2.1.2 = 3 ∧ relBoxCoord4D z₀ (pSeq r).1 3 = r - (n1 + n2)) := by
          intro r hr
          refine ⟨fun h1 ↦ ?_, fun ⟨hge1, h12⟩ ↦ ?_, fun hge12 ↦ ?_⟩
          · have h12 : r < n1 + n2 := by omega
            dsimp only [pSeq, pCB]
            simp only [h12, h1, ↓reduceIte]
            exact (hC_pr r h1).2
          · have nh1 : ¬ (r < n1) := by omega
            dsimp only [pSeq, pCB]
            simp only [h12, nh1, ↓reduceIte]
            exact (hB_pr (r - n1) (by omega)).2
          · have nh12 : ¬ (r < n1 + n2) := by omega
            dsimp only [pSeq]
            simp only [nh12, ↓reduceIte]
            exact (hA_pr (r - (n1 + n2)) (by omega)).2
        have ta := tag a ha
        have tb := tag b hb
        have hdir : (pSeq a).2.1.2 = (pSeq b).2.1.2 := congrArg (fun p ↦ p.2.1.2) hab
        have hsite : (pSeq a).1 = (pSeq b).1 := congrArg Prod.fst hab
        by_cases ha1 : a < n1
        · have da := (ta.1 ha1).1
          by_cases hb1 : b < n1
          · have ca := (ta.1 ha1).2
            have cb := (tb.1 hb1).2
            rw [hsite] at ca; omega
          · by_cases hb12 : b < n1 + n2
            · have db := (tb.2.1 ⟨by omega, hb12⟩).1
              rw [da, db] at hdir; exact absurd hdir (by decide)
            · have db := (tb.2.2 (by omega)).1
              rw [da, db] at hdir; exact absurd hdir (by decide)
        · by_cases ha12 : a < n1 + n2
          · have da := (ta.2.1 ⟨by omega, ha12⟩).1
            by_cases hb1 : b < n1
            · have db := (tb.1 hb1).1
              rw [da, db] at hdir; exact absurd hdir (by decide)
            · by_cases hb12 : b < n1 + n2
              · have ca := (ta.2.1 ⟨by omega, ha12⟩).2
                have cb := (tb.2.1 ⟨by omega, hb12⟩).2
                rw [hsite] at ca; omega
              · have db := (tb.2.2 (by omega)).1
                rw [da, db] at hdir; exact absurd hdir (by decide)
          · have da := (ta.2.2 (by omega)).1
            by_cases hb12 : b < n1 + n2
            · by_cases hb1 : b < n1
              · have db := (tb.1 hb1).1
                rw [da, db] at hdir; exact absurd hdir (by decide)
              · have db := (tb.2.1 ⟨by omega, hb12⟩).1
                rw [da, db] at hdir; exact absurd hdir (by decide)
            · have ca := (ta.2.2 (by omega)).2
              have cb := (tb.2.2 (by omega)).2
              rw [hsite] at ca; omega
    · -- `μ = 1`: `n₂ + n₃ ≤ 2 * R ≤ 3 * R` plaquettes
      obtain ⟨hA_eq, hA_pr⟩ := hstepA 1 (by decide : (1 : Fin 4) < 3)
      obtain ⟨hB_eq, hB_pr⟩ := hstepB 1 (by decide : (1 : Fin 4) < 2)
      have hbase1 : V (combSite2 z₀ x, 1) = 1 :=
        hV1 _ hc2_r3 hc2_r2 (by omega)
      set n2 := relBoxCoord4D z₀ x 2
      set n3 := relBoxCoord4D z₀ x 3
      let pB : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite2 z₀ x) 2 k, ⟨(1, 2), by decide⟩)
      let pA : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite3 z₀ x) 3 k, ⟨(1, 3), by decide⟩)
      let pSeq : ℕ → Plaquette4D (cube4 M) := fun r ↦ if r < n2 then pB r else pA (r - n2)
      refine ⟨n2 + n3, pSeq, by omega, ?_, ?_, ?_⟩
      · rw [hA_eq, hB_eq, hbase1, inv_one, one_mul]
        have hap := prodRangeG_append
          (fun k ↦ plaquetteHolonomy4D V (pB k))
          (fun k ↦ plaquetteHolonomy4D V (pA k)) n2 n3
        have hfn : (fun r ↦ if r < n2 then plaquetteHolonomy4D V (pB r)
            else plaquetteHolonomy4D V (pA (r - n2))) =
            fun r ↦ plaquetteHolonomy4D V (pSeq r) := by
          funext r; dsimp [pSeq]; split_ifs <;> rfl
        rw [hfn] at hap
        exact hap
      · intro r hr
        dsimp only [pSeq]
        split_ifs with h2
        · exact (hB_pr r h2).1
        · exact (hA_pr (r - n2) (by omega)).1
      · intro a ha b hb hab
        have hdir : (pSeq a).2.1.2 = (pSeq b).2.1.2 := congrArg (fun p ↦ p.2.1.2) hab
        have hsite : (pSeq a).1 = (pSeq b).1 := congrArg Prod.fst hab
        by_cases ha2 : a < n2 <;> by_cases hb2 : b < n2
        · dsimp only [pSeq] at hsite
          simp only [ha2, hb2, ↓reduceIte] at hsite
          have ca := (hB_pr a ha2).2.2
          have cb := (hB_pr b hb2).2.2
          exact ca.symm.trans ((congrArg (fun s ↦ relBoxCoord4D z₀ s 2) hsite).trans cb)
        · dsimp only [pSeq] at hdir
          simp only [ha2, hb2, ↓reduceIte] at hdir
          rw [(hB_pr a ha2).2.1, (hA_pr (b - n2) (by omega)).2.1] at hdir
          exact absurd hdir (by decide)
        · dsimp only [pSeq] at hdir
          simp only [ha2, hb2, ↓reduceIte] at hdir
          rw [(hA_pr (a - n2) (by omega)).2.1, (hB_pr b hb2).2.1] at hdir
          exact absurd hdir (by decide)
        · dsimp only [pSeq] at hsite
          simp only [ha2, hb2, ↓reduceIte] at hsite
          have ca := (hA_pr (a - n2) (by omega)).2.2
          have cb := (hA_pr (b - n2) (by omega)).2.2
          have heq : a - n2 = b - n2 :=
            ca.symm.trans ((congrArg (fun s ↦ relBoxCoord4D z₀ s 3) hsite).trans cb)
          omega
    · -- `μ = 2`: `n₃ ≤ R ≤ 3 * R` plaquettes
      obtain ⟨hA_eq, hA_pr⟩ := hstepA 2 (by decide : (2 : Fin 4) < 3)
      have hbase2 : V (combSite3 z₀ x, 2) = 1 :=
        hV2 _ hc3_r3 (by omega)
      set n3 := relBoxCoord4D z₀ x 3
      let pA : ℕ → Plaquette4D (cube4 M) :=
        fun k ↦ (shiftSiteIter4D (combSite3 z₀ x) 3 k, ⟨(2, 3), by decide⟩)
      refine ⟨n3, pA, by omega, ?_, fun r hr ↦ (hA_pr r hr).1, ?_⟩
      · rw [hA_eq, hbase2, inv_one, one_mul]
      · intro a ha b hb hab
        have hsite : (pA a).1 = (pA b).1 := congrArg Prod.fst hab
        have ca := (hA_pr a ha).2.2
        have cb := (hA_pr b hb).2.2
        exact ca.symm.trans ((congrArg (fun s ↦ relBoxCoord4D z₀ s 3) hsite).trans cb)
    · -- `μ = 3`: `0` plaquettes
      have hbase3 : V (x, 3) = 1 := hV3 x (by omega)
      refine ⟨0, fun _ ↦ (z₀, ⟨(0, 1), by decide⟩), Nat.zero_le _, ?_,
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun _ ha _ _ _ ↦ absurd ha (Nat.not_lt_zero _)⟩
      rw [hbase3, inv_one]; rfl
  obtain ⟨L, pSeq, hL_le, hV_inv, hp_mem, hp_inj⟩ := hex_seq
  -- 1. Flat-holonomy trivialization:
  have hflat : (∀ p ∈ boxPlaqs4D M R z₀, plaquetteHolonomy4D U p = 1) → V (x, μ) = 1 := by
    intro hfl
    have hV_fl : ∀ r < L, plaquetteHolonomy4D V (pSeq r) = 1 := fun r hr ↦ by
      dsimp only [V]
      rw [hV_eq, plaquetteHolonomy4D_gaugeTransform, hfl (pSeq r) (hp_mem r hr),
        mul_one, mul_inv_cancel]
    have hinv1 : (V (x, μ))⁻¹ = 1 := by
      rw [hV_inv]
      exact prodRangeG_one hV_fl
    exact inv_eq_one.mp hinv1
  -- 2 & 3. Plaquette-deficit and Frobenius bounds:
  have hsum_le : (∑ r ∈ Finset.range L,
        ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D V (pSeq r)))) ≤
      ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) := by
    have hpt_eq : ∀ r ∈ Finset.range L,
        ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D V (pSeq r))) =
          ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U (pSeq r))) :=
      fun r _ ↦ by rw [hV_plaq (pSeq r)]
    rw [Finset.sum_congr rfl hpt_eq,
      ← Finset.sum_image (f := fun p ↦ (d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p))
        (fun a ha b hb hab ↦ hp_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun r hr ↦ hp_mem r (Finset.mem_range.mp hr))
      (fun p _ _ ↦ charPlaq_deficit_nonneg rep _)
  have hsum_nn : 0 ≤ ∑ p ∈ boxPlaqs4D M R z₀,
      ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) :=
    Finset.sum_nonneg fun _ _ ↦ charPlaq_deficit_nonneg rep _
  have hL_real : (L : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast hL_le
  have hprod_bnds := deficit_and_frob_prodRangeG_le rep
    (fun r ↦ plaquetteHolonomy4D V (pSeq r)) L
  rw [← hV_inv, charPlaq_inv_eq] at hprod_bnds
  have hdef_le : ((d : ℝ) - charPlaq G rep (V (x, μ))) ≤
      3 * (R : ℝ) *
        ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) := by
    calc ((d : ℝ) - charPlaq G rep (V (x, μ)))
        ≤ (L : ℝ) * ∑ r ∈ Finset.range L,
            ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D V (pSeq r))) := hprod_bnds.2
      _ ≤ (3 * (R : ℝ)) *
            ∑ p ∈ boxPlaqs4D M R z₀, ((d : ℝ) - charPlaq G rep (plaquetteHolonomy4D U p)) :=
          mul_le_mul hL_real hsum_le
            (Finset.sum_nonneg fun _ _ ↦ charPlaq_deficit_nonneg rep _) (by positivity)
  have hfrob_eq : (∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (rep.ρ (V (x, μ)) i j - (1 : Matrix (Fin d) (Fin d) ℂ) i j)) =
      2 * ((d : ℝ) - charPlaq G rep (V (x, μ))) := by
    have h2 := two_deficit_eq rep 1 (V (x, μ))
    rw [inv_one, one_mul, rep.ρ_one] at h2
    exact h2.symm
  refine ⟨hflat, hdef_le, ?_⟩
  rw [hfrob_eq]
  linarith

end ContractibleBoxAxialGauge


/-!
## Section 2 (`UCPC2`): `k`-Variable Real AM-GM and Exact Disjoint-Pyramid Single-Site `L^k`-Moment
Bound on Separated Off-Diagonal Shells
-/

section DisjointPyramidOffDiagMoment

/-- **UCPC2a (`real_prod_abs_le_avg_pow`):**
    Elementary `k`-variable real AM-GM inequality (`1 ≤ k`):
    `|∏_{i : Fin k} y i| * (k : ℝ) ≤ ∑_{i : Fin k} |y i| ^ k` and
    `|∏_{i : Fin k} y i| ≤ (1 / (k : ℝ)) * ∑_{i : Fin k} |y i| ^ k`. -/
theorem real_prod_abs_le_avg_pow {k : ℕ} (hk : 1 ≤ k) (y : Fin k → ℝ) :
    |∏ i : Fin k, y i| * (k : ℝ) ≤ ∑ i : Fin k, |y i| ^ k ∧
    |∏ i : Fin k, y i| ≤ (1 / (k : ℝ)) * ∑ i : Fin k, |y i| ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [Finset.abs_prod]
  set a : Fin k → ℝ := fun i ↦ |y i|
  have ha_nn : ∀ i : Fin k, 0 ≤ a i := fun i ↦ abs_nonneg (y i)
  have hmain : (∏ i : Fin k, a i) * (k : ℝ) ≤ ∑ i : Fin k, a i ^ k := by
    by_cases hzero : ∃ i : Fin k, a i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, zero_mul]
      exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (ha_nn i) k
    · push Not at hzero
      have ha_pos : ∀ i : Fin k, 0 < a i :=
        fun i ↦ lt_of_le_of_ne (ha_nn i) (Ne.symm (hzero i))
      set A : ℝ := (∑ i : Fin k, a i ^ k) / (k : ℝ)
      have hA_pos : 0 < A := by
        dsimp [A]
        refine div_pos (Finset.sum_pos (fun i _ ↦ pow_pos (ha_pos i) k) ?_) hk_pos
        exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      set b : ℝ := Real.rpow A ((1 : ℝ) / (k : ℝ))
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hA_pos _
      have hb_pow : b ^ k = A := by
        dsimp [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hk_ne,
          Real.rpow_one]
      set u : Fin k → ℝ := fun i ↦ a i / b
      have hu_pos : ∀ i : Fin k, 0 < u i := fun i ↦ div_pos (ha_pos i) hb_pos
      have hlog_le : ∀ i : Fin k, (k : ℝ) * Real.log (u i) ≤ u i ^ k - 1 := fun i ↦ by
        have h1 := Real.add_one_le_exp (Real.log (u i ^ k))
        rw [Real.exp_log (pow_pos (hu_pos i) k), Real.log_pow] at h1
        linarith
      have hsum_uk : (∑ i : Fin k, u i ^ k) = (k : ℝ) := by
        dsimp [u]
        simp_rw [div_pow]
        rw [← Finset.sum_div, hb_pow]
        dsimp [A]
        exact div_div_cancel₀ (mul_pos hk_pos hA_pos |>.ne' |> fun _ ↦
          (Finset.sum_pos (fun i _ ↦ pow_pos (ha_pos i) k)
            ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne')
      have hlog_prod : (k : ℝ) * Real.log (∏ i : Fin k, u i) ≤ 0 := by
        rw [Real.log_prod (fun i _ ↦ (hu_pos i).ne'), Finset.mul_sum]
        calc (∑ i : Fin k, (k : ℝ) * Real.log (u i))
            ≤ ∑ i : Fin k, (u i ^ k - 1) := Finset.sum_le_sum fun i _ ↦ hlog_le i
          _ = (∑ i : Fin k, u i ^ k) - (k : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
          _ = 0 := by rw [hsum_uk, sub_self]
      have hlog_np : Real.log (∏ i : Fin k, u i) ≤ 0 :=
        nonpos_of_mul_nonpos_right hlog_prod hk_pos
      have hu_prod_le : (∏ i : Fin k, u i) ≤ 1 := by
        have hpr_pos : 0 < ∏ i : Fin k, u i := Finset.prod_pos fun i _ ↦ hu_pos i
        rw [← Real.exp_log hpr_pos, Real.exp_le_one_iff]
        exact hlog_np
      have ha_prod_eq : (∏ i : Fin k, a i) = (∏ i : Fin k, u i) * b ^ k := by
        have hpt : ∀ i : Fin k, a i = u i * b := fun i ↦ by
          dsimp [u]; exact (div_mul_cancel₀ (a i) hb_pos.ne').symm
        simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [ha_prod_eq, hb_pow]
      have hm := mul_le_mul_of_nonneg_right hu_prod_le (mul_pos hA_pos hk_pos).le
      calc ((∏ i : Fin k, u i) * A) * (k : ℝ)
          = (∏ i : Fin k, u i) * (A * (k : ℝ)) := by ring
        _ ≤ 1 * (A * (k : ℝ)) := hm
        _ = ∑ i : Fin k, a i ^ k := by
            rw [one_mul]; dsimp [A]; exact div_mul_cancel₀ _ hk_ne
  refine ⟨hmain, ?_⟩
  dsimp only [a] at hmain ⊢
  rw [one_div, le_inv_mul_iff₀' hk_pos]
  exact hmain

private lemma int_sep_nowrap_torusCoordDist_ge
    {M L : ℕ} [NeZero M] (hL_pos : 1 ≤ L) {a b : ℤ}
    (hsep : (L : ℤ) ≤ |a - b|)
    (hnowrap : |a - b| + (L : ℤ) ≤ (M : ℤ)) :
    L ≤ torusCoordDist M (a : ZMod M) (b : ZMod M) := by
  let d : ℕ := (a - b).natAbs
  have hd_cast : (d : ℤ) = |a - b| := Int.natCast_natAbs (a - b)
  have hd_ge_L : L ≤ d := by omega
  have hd_lt_M : d < M := by omega
  have hMd_ge_L : L ≤ M - d := by omega
  have hMd_lt_M : M - d < M := by omega
  have hcase : ∀ u v : ℤ, u - v = (d : ℤ) →
      L ≤ torusCoordDist M (u : ZMod M) (v : ZMod M) := by
    intro u v huv
    have hsub1 : (u : ZMod M) - (v : ZMod M) = (d : ZMod M) := by
      rw [← Int.cast_sub, huv, Int.cast_natCast]
    have hsub2 : (v : ZMod M) - (u : ZMod M) = ((M - d : ℕ) : ZMod M) := by
      have hsum0 : ((M - d : ℕ) : ZMod M) + (d : ZMod M) = 0 := by
        rw [← Nat.cast_add, show M - d + d = M by omega, ZMod.natCast_self]
      calc (v : ZMod M) - (u : ZMod M)
          = -((u : ZMod M) - (v : ZMod M)) := by abel
        _ = -(d : ZMod M) + (((M - d : ℕ) : ZMod M) + (d : ZMod M)) := by
            rw [hsub1, hsum0, add_zero]
        _ = ((M - d : ℕ) : ZMod M) := by abel
    unfold torusCoordDist
    rw [hsub1, hsub2, ZMod.val_natCast_of_lt hd_lt_M, ZMod.val_natCast_of_lt hMd_lt_M]
    exact le_min hd_ge_L hMd_ge_L
  rcases Int.natAbs_eq (a - b) with hp | hn
  · exact hcase a b hp
  · rw [torusCoordDist_symm M]
    exact hcase b a (by omega)

/-- `NeZero` instance for `uvCoarseSide M₁ K s m` whenever `[NeZero M₁]`. -/
instance instNeZeroUVCoarseSide (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (s m : ℕ) :
    NeZero (uvCoarseSide M₁ K s m) :=
  ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s).ne'⟩

private lemma continuous_trajLevelConfig_joint (G : Type*) [TopologicalSpace G]
    {Nc : Fin 4 → ℕ} {r : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        trajLevelConfig p.1 p.2 k hk)
  | 0, _ => continuous_fst
  | j + 1, hj =>
    continuous_pi fun e ↦
      (continuous_apply (⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩ : TrajLink4D Nc r)).comp continuous_snd

private lemma continuous_iterTrajBoltzmann_joint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r p.1 p.2) := by
  unfold iterTrajBoltzmann trajTopConfig
  refine ((continuous_wilsonBoltzmann4D G hs β₀).comp
    (continuous_trajLevelConfig_joint G r le_rfl)).mul ?_
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  exact (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G
    (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) hs (aSeq j.1)).comp
      ((continuous_trajLevelConfig_joint G (j.1 + 1) j.isLt).prodMk
        (continuous_trajLevelConfig_joint G j.1 j.isLt.le))

private lemma continuous_uncurry_comp₂ {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    {B : Z → W} {g : X × Y → Z} (hB : Continuous B) (hg : Continuous g) :
    Continuous (Function.uncurry fun (x : X) (y : Y) ↦ B (g (x, y))) :=
  hB.comp hg

private lemma continuous_pyrCondExpect_joint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF : Continuous F) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      pyrCondExpect G s aSeq β₀ M r R z F p.1 p.2) := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by unfold pyrLinkHaar; infer_instance
  have hpatch : Continuous
      (fun q : ((Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) ×
          (Subtype (pyrLinkPred M r R z) → G) ↦
        (q.1.1, patchPyrTraj M r R z q.2 q.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB := continuous_uncurry_comp₂
    (continuous_iterTrajBoltzmann_joint G hs aSeq β₀ (cube4 M) r) hpatch
  have hF_q := continuous_uncurry_comp₂
    (hF.comp (continuous_trajLevelConfig_joint G r le_rfl)) hpatch
  have hpart_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G))
        (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2))
    hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun (p : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G))
        (u_in : Subtype (pyrLinkPred M r R z) → G) ↦
      iterTrajBoltzmann G s aSeq β₀ (cube4 M) r p.1 (patchPyrTraj M r R z u_in p.2) *
        F (trajTopConfig p.1 (patchPyrTraj M r R z u_in p.2)))
    (hB.mul hF_q) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hpart_s fun p ↦ (pyrCondPartition_pos G hs aSeq β₀ M r R z p.1 p.2).ne'

private lemma continuous_iterTrajExpect_of_joint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {H : (Link4D Nc → G) → (TrajLink4D Nc r → G) → ℝ}
    (hH : Continuous (fun p : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦ H p.1 p.2)) :
    Continuous (fun V : Link4D Nc → G ↦ iterTrajExpect G s aSeq β₀ Nc r V (H V)) := by
  have : IsProbabilityMeasure (trajHaar4D G Nc r) := by unfold trajHaar4D; infer_instance
  have hB := continuous_iterTrajBoltzmann_joint G hs aSeq β₀ Nc r
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := trajHaar4D G Nc r)
    (f := fun (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V ω * H V ω)
    (hB.mul hH) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  have hden_eq : iterTrajPartition G s aSeq β₀ Nc r =
      iterStapledBoltzmann4D G s aSeq β₀ Nc r :=
    funext (iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r)
  have hden_c : Continuous (iterTrajPartition G s aSeq β₀ Nc r) := by
    rw [hden_eq]
    exact continuous_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
  exact hnum_s.div hden_c fun V ↦ by
    rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β₀ Nc r V]
    exact (iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
      (fun _ ↦ Real.exp_pos _) V).ne'

/-- **UCPC2b (`siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le`):**
    Exact disjoint-pyramid trajectory factorization and single-pyramid `L^k`-moment bound for
    `siteCorr` on separated quarter-box configurations `x ∈ offDiagShell4D k δ ∩ ballN k (L_m / 4)`:
    whenever `1 ≤ k`, `1 ≤ R₀`, `s ≤ m`, `2 * (2 * (R₀ : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ s ≤ δ`,
    and `2 * δ ≤ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m`:
    1. All `k` coarse projections `z_c i := coarseProjSite (m - s) (σ_x i)` on
       `cube4 (uvCoarseSide M₁ K s m)` have pairwise periodic `ℓ^∞` separation `≥ 2 * R₀ + 3`;
    2. `siteCorr` equals the coarse `iterStapledBoltzmann4D` expectation of
       `iterTrajExpect ... V (fun ω ↦ ∏ i, pyrCondExpect ... R₀ (z_c i) (F_x i) V ω)` identically;
    3. `|siteCorr ... k x| ≤ (1 / (k : ℝ)) * ∑_{i : Fin k} E_{(V, ω)}[|pyrCondExpect ...|^k]`! -/
theorem siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℝ) (aSeq : ℕ → ℝ) (K : ℕ → ℕ)
    {k R₀ s m : ℕ} (hk : 1 ≤ k) (hR₀ : 1 ≤ R₀) (hsm : s ≤ m)
    {δ : ℝ} (hsep_s : 2 * (2 * (R₀ : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ s ≤ δ)
    (hbox_m : 2 * δ ≤ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
    {x : SpacetimeN k}
    (hx_sh : x ∈ offDiagShell4D k δ)
    (hx_bl : x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4)) :
    let M_c := uvCoarseSide M₁ K s m
    let Nc := cube4 M_c
    let r := m - s
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    let φ_f := faithfulRescaledCubeField F_sc Z_m β_sc (scaleBox4D r Nc)
    let σ_x : Fin k → Site4D (scaleBox4D r Nc) :=
      fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx a_m k x i)
    (∀ i j : Fin k, i ≠ j →
      2 * R₀ + 3 ≤ torusInfDist M_c (coarseProjSite r (σ_x i)) (coarseProjSite r (σ_x j))) ∧
    siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m)) a_m
        (faithfulRescaledCubeField F_sc Z_m β_sc (cube4 (twoLoopTorusSide M₁ K m))) k x =
      (∫ V : Link4D Nc → G_sc,
          iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
            iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
              (fun ω ↦ ∏ i : Fin k,
                pyrCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc M_c r R₀
                  (coarseProjSite r (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω)
          ∂(linkHaar4D G_sc Nc)) /
        wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (scaleBox4D r Nc) ∧
    |siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m)) a_m
        (faithfulRescaledCubeField F_sc Z_m β_sc (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
      (1 / (k : ℝ)) * ∑ i : Fin k,
        (∫ V : Link4D Nc → G_sc,
            iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
              iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
                (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc M_c r R₀
                  (coarseProjSite r (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω| ^ k)
            ∂(linkHaar4D G_sc Nc)) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (scaleBox4D r Nc) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  intro M_c Nc r a_m Z_m φ_f σ_x
  have hsplit := uvOctave_dyadic_box_and_scale_split su2IsCompactConnectedSimpleLieGroup
    hℓ (M₀ := M₁) K 0 s m hsm
  have hbox_eq : scaleBox4D r Nc = cube4 (twoLoopTorusSide M₁ K m) := hsplit.2.1
  have hsp_eq : (2 : ℝ) ^ r * a_m = twoLoopSpacing ℓ_conf M₁ s := hsplit.2.2.1
  have ha_m_pos : 0 < a_m := (twoLoopSpacing_properties hℓ hM₁_pos).1 m
  have ha_s_pos : 0 < twoLoopSpacing ℓ_conf M₁ s := (twoLoopSpacing_properties hℓ hM₁_pos).1 s
  have hIR_eq : (M_c : ℝ) * twoLoopSpacing ℓ_conf M₁ s =
      (twoLoopTorusSide M₁ K m : ℝ) * a_m := by
    have hside : twoLoopTorusSide M₁ K m = 2 ^ r * M_c := by
      have h0 := congrFun hbox_eq 0
      exact h0.symm.trans (scaleBox4D_apply r Nc 0)
    calc (M_c : ℝ) * twoLoopSpacing ℓ_conf M₁ s
        = (M_c : ℝ) * ((2 : ℝ) ^ r * a_m) := by rw [hsp_eq]
      _ = ((twoLoopTorusSide M₁ K m : ℝ)) * a_m := by rw [hside]; push_cast; ring
  -- 1. Coarse separation `2 * R₀ + 3 ≤ torusInfDist M_c`:
  have hsep_c : ∀ i j : Fin k, i ≠ j →
      2 * R₀ + 3 ≤ torusInfDist M_c (coarseProjSite r (σ_x i)) (coarseProjSite r (σ_x j)) := by
    intro i j hij
    have hp_i : coarseProjSite r (σ_x i) =
        idxSite Nc (cellIdx (twoLoopSpacing ℓ_conf M₁ s) k x i) := by
      dsimp only [σ_x]
      rw [coarseProjSite_idxSite_cellIdx_eq r Nc ha_m_pos k x i, hsp_eq]
    have hp_j : coarseProjSite r (σ_x j) =
        idxSite Nc (cellIdx (twoLoopSpacing ℓ_conf M₁ s) k x j) := by
      dsimp only [σ_x]
      rw [coarseProjSite_idxSite_cellIdx_eq r Nc ha_m_pos k x j, hsp_eq]
    rw [hp_i, hp_j]
    set R_q : ℝ := (twoLoopTorusSide M₁ K m : ℝ) * a_m / 4
    have hRq_nn : 0 ≤ R_q := by
      dsimp only [R_q]; positivity
    have hsep_r1 : 2 * (2 * ((R₀ + 1 : ℕ) : ℝ) + 1) * twoLoopSpacing ℓ_conf M₁ s ≤ δ := by
      push_cast
      linarith [hsep_s]
    have hbox_ac : 2 * R_q + δ ≤ (M_c : ℝ) * twoLoopSpacing ℓ_conf M₁ s := by
      rw [hIR_eq]
      dsimp only [R_q]
      linarith [hbox_m]
    have hdisj := siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D
      (r_loc := R₀ + 1) ha_s_pos hRq_nn hsep_r1 hbox_ac ⟨hx_sh, hx_bl⟩
    obtain ⟨μ, hμ_sep⟩ := hdisj.2.1 i j hij
    have hnow_μ := hdisj.1 i j μ
    set a_s := twoLoopSpacing ℓ_conf M₁ s
    have hL_pos : 1 ≤ 2 * R₀ + 3 := by omega
    have hsep_z : ((2 * R₀ + 3 : ℕ) : ℤ) ≤ |cellIdx a_s k x i μ - cellIdx a_s k x j μ| := by
      push_cast; omega
    have hnow_z : |cellIdx a_s k x i μ - cellIdx a_s k x j μ| + ((2 * R₀ + 3 : ℕ) : ℤ) ≤
        (M_c : ℤ) := by
      push_cast; omega
    have hcoord := int_sep_nowrap_torusCoordDist_ge (M := M_c) hL_pos hsep_z hnow_z
    exact hcoord.trans
      (Finset.le_sup (f := fun ν : Fin 4 ↦
        torusCoordDist M_c (idxSite Nc (cellIdx a_s k x i) ν)
          (idxSite Nc (cellIdx a_s k x j) ν))
        (Finset.mem_univ μ))
  -- 2. Exact `siteCorr` pushforward and `k`-pyramid factorization:
  have hs_cont : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hφ_cont : ∀ z, Continuous (φ_f z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hF_loc : ∀ (i : Fin k) (U₁ U₂ : Link4D (scaleBox4D r Nc) → G_sc),
      (∀ e : Link4D (scaleBox4D r Nc),
        torusInfDist M_c (coarseProjSite r (σ_x i)) (coarseProjSite r e.1) ≤ R₀ →
        U₁ e = U₂ e) →
      φ_f (σ_x i) U₁ = φ_f (σ_x i) U₂ := by
    intro i U₁ U₂ hU
    dsimp only [φ_f, faithfulRescaledCubeField, aff]
    congr 1; congr 1
    refine plaqCubeCellField_local F_sc.wilsonPlaq (σ_x i) U₁ U₂ fun e he ↦ hU e ?_
    have hd1 : siteInfDist (σ_x i) e.1 ≤ 1 := siteNear4D_imp_siteInfDist_le he
    have hd2 : torusInfDist M_c (coarseProjSite r (σ_x i)) (coarseProjSite r e.1) ≤ 1 := by
      rw [← siteInfDist_cube4]
      exact (siteInfDist_coarseProjSite_le r (σ_x i) e.1).trans hd1
    omega
  -- Transport `siteCorr` across `scaleBox4D r Nc = cube4 (twoLoopTorusSide M₁ K m)`:
  have hsiteCorr_box :
      siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m)) a_m
        (faithfulRescaledCubeField F_sc Z_m β_sc (cube4 (twoLoopTorusSide M₁ K m))) k x =
      siteCorr F_sc.wilsonPlaq β_sc (scaleBox4D r Nc) a_m φ_f k x := by
    have hN : cube4 (twoLoopTorusSide M₁ K m) = scaleBox4D r Nc := hbox_eq.symm
    dsimp only [φ_f]
    -- `hN` is a propositionally equal `Fin 4 → ℕ`; rewrite `cube4 (twoLoopTorusSide M₁ K m)`!
    let P : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], ℝ :=
      fun N' _ ↦ siteCorr F_sc.wilsonPlaq β_sc N' a_m
        (faithfulRescaledCubeField F_sc Z_m β_sc N') k x
    change P (cube4 (twoLoopTorusSide M₁ K m)) = P (scaleBox4D r Nc)
    congr!
  have hcoarse_pt := (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse
    G_sc hs_cont aSeq β_sc Nc r a_m φ_f hφ_cont k 0).1 x
  have hprod_pyr : ∀ V : Link4D Nc → G_sc,
      iterCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r
          (fun U ↦ ∏ i : Fin k, φ_f (σ_x i) U) V =
        iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
          (fun ω ↦ ∏ i : Fin k,
            pyrCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc M_c r R₀
              (coarseProjSite r (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω) :=
    fun V ↦ iterCondExpect_disjoint_pyramids_prod_eq G_sc hs_cont aSeq β_sc
      (fun i ↦ coarseProjSite r (σ_x i)) (fun _ ↦ R₀)
      (fun i j hij ↦ by have h := hsep_c i j hij; omega)
      (fun i U ↦ φ_f (σ_x i) U) (fun i ↦ hφ_cont (σ_x i)) hF_loc V
  have hsiteCorr_eq :
      siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m)) a_m
        (faithfulRescaledCubeField F_sc Z_m β_sc (cube4 (twoLoopTorusSide M₁ K m))) k x =
      (∫ V : Link4D Nc → G_sc,
          iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
            iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
              (fun ω ↦ ∏ i : Fin k,
                pyrCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc M_c r R₀
                  (coarseProjSite r (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω)
          ∂(linkHaar4D G_sc Nc)) /
        wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (scaleBox4D r Nc) := by
    rw [hsiteCorr_box, hcoarse_pt]
    unfold iterCoarseSiteCorr iterCoarseExpect
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun V ↦ by dsimp only [σ_x]; rw [hprod_pyr V])
  -- 3. Pointwise AM-GM inside `(V, ω)` probability integral:
  refine ⟨hsep_c, hsiteCorr_eq, ?_⟩
  rw [hsiteCorr_eq]
  have hZ_pos : 0 < wilsonPartition4D G_sc F_sc.wilsonPlaq β_sc (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G_sc hs_cont β_sc (scaleBox4D r Nc)
  let g_fn : Fin k → (Link4D Nc → G_sc) → (TrajLink4D Nc r → G_sc) → ℝ :=
    fun i V ω ↦ pyrCondExpect G_sc F_sc.wilsonPlaq aSeq β_sc M_c r R₀
      (coarseProjSite r (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω
  have hg_joint_cont : ∀ i : Fin k,
      Continuous (fun p : (Link4D Nc → G_sc) × (TrajLink4D Nc r → G_sc) ↦ g_fn i p.1 p.2) :=
    fun i ↦ continuous_pyrCondExpect_joint G_sc hs_cont aSeq β_sc M_c r R₀
      (coarseProjSite r (σ_x i)) (hφ_cont (σ_x i))
  have hB_V_cont : Continuous (iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r) :=
    continuous_iterStapledWeight G_sc hs_cont aSeq Nc r
      (continuous_wilsonBoltzmann4D G_sc hs_cont β_sc)
  have htraj_prod_cont : Continuous (fun V : Link4D Nc → G_sc ↦
      iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
        (fun ω ↦ ∏ i : Fin k, g_fn i V ω)) :=
    continuous_iterTrajExpect_of_joint G_sc hs_cont aSeq β_sc Nc r
      (continuous_finsetProd Finset.univ fun i _ ↦ hg_joint_cont i)
  have htraj_pow_cont : ∀ i : Fin k, Continuous (fun V : Link4D Nc → G_sc ↦
      iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
        (fun ω ↦ |g_fn i V ω| ^ k)) := fun i ↦
    continuous_iterTrajExpect_of_joint G_sc hs_cont aSeq β_sc Nc r
      ((hg_joint_cont i).abs.pow k)
  have hpt_V : ∀ V : Link4D Nc → G_sc,
      |iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
          iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
            (fun ω ↦ ∏ i : Fin k, g_fn i V ω)| ≤
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
          ((1 / (k : ℝ)) * ∑ i : Fin k,
            iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
              (fun ω ↦ |g_fn i V ω| ^ k)) := by
    intro V
    have hBV_pos : 0 < iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V :=
      iterStapledWeight_pos G_sc hs_cont aSeq Nc r
        (continuous_wilsonBoltzmann4D G_sc hs_cont β_sc) (fun _ ↦ Real.exp_pos _) V
    rw [abs_mul, abs_of_pos hBV_pos]
    refine mul_le_mul_of_nonneg_left ?_ hBV_pos.le
    have hZ_t : 0 < iterTrajPartition G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V := by
      rw [iterTrajPartition_eq_iterStapledBoltzmann4D G_sc hs_cont aSeq β_sc Nc r V]
      exact hBV_pos
    unfold iterTrajExpect
    rw [abs_div, abs_of_pos hZ_t, ← Finset.sum_div, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hZ_t]
    have : IsProbabilityMeasure (trajHaar4D G_sc Nc r) := by unfold trajHaar4D; infer_instance
    have hw_cont := continuous_iterTrajBoltzmann G_sc hs_cont aSeq β_sc Nc r V
    have hg_ω_cont : ∀ i : Fin k, Continuous (fun ω ↦ g_fn i V ω) :=
      fun i ↦ (UVCurvedFibreAndCoarseCumulant4D.continuous_pyrCondExpect G_sc hs_cont aSeq β_sc
        M_c r R₀ (coarseProjSite r (σ_x i)) (hφ_cont (σ_x i)) V).2
    have hint_lhs : Integrable (fun ω ↦ iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω *
        |∏ i : Fin k, g_fn i V ω|) (trajHaar4D G_sc Nc r) :=
      (hw_cont.mul (continuous_finsetProd Finset.univ fun i _ ↦ hg_ω_cont i).abs
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_i : ∀ i : Fin k, Integrable
        (fun ω ↦ iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω * |g_fn i V ω| ^ k)
        (trajHaar4D G_sc Nc r) := fun i ↦
      (hw_cont.mul ((hg_ω_cont i).abs.pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun ω ↦ (1 / (k : ℝ)) * ∑ i : Fin k,
        iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω * |g_fn i V ω| ^ k)
        (trajHaar4D G_sc Nc r) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul (1 / (k : ℝ))
    calc |∫ ω, iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω *
            (∏ i : Fin k, g_fn i V ω) ∂(trajHaar4D G_sc Nc r)|
        ≤ ∫ ω, |iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω *
            (∏ i : Fin k, g_fn i V ω)| ∂(trajHaar4D G_sc Nc r) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ = ∫ ω, iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω *
            |∏ i : Fin k, g_fn i V ω| ∂(trajHaar4D G_sc Nc r) :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only
            rw [abs_mul, abs_of_pos (iterTrajBoltzmann_pos G_sc hs_cont aSeq β_sc Nc r V ω)])
      _ ≤ ∫ ω, ((1 / (k : ℝ)) * ∑ i : Fin k,
            iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω * |g_fn i V ω| ^ k)
            ∂(trajHaar4D G_sc Nc r) :=
          integral_mono hint_lhs hint_rhs fun ω ↦ by
            dsimp only
            rw [← Finset.mul_sum, ← mul_Left_comm_aux_ucpc]
            exact mul_le_mul_of_nonneg_left (real_prod_abs_le_avg_pow hk (fun i ↦ g_fn i V ω)).2
              (iterTrajBoltzmann_pos G_sc hs_cont aSeq β_sc Nc r V ω).le
      _ = (1 / (k : ℝ)) * ∑ i : Fin k,
            ∫ ω, iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V ω * |g_fn i V ω| ^ k
              ∂(trajHaar4D G_sc Nc r) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  rw [abs_div, abs_of_pos hZ_pos, ← Finset.sum_div, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hZ_pos]
  have hint_V_lhs : Integrable (fun V : Link4D Nc → G_sc ↦
      |iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
        iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V (fun ω ↦ ∏ i : Fin k, g_fn i V ω)|)
      (linkHaar4D G_sc Nc) :=
    integrable_continuous_linkHaar4D G_sc (hB_V_cont.mul htraj_prod_cont).abs
  have hint_V_i : ∀ i : Fin k, Integrable (fun V : Link4D Nc → G_sc ↦
      iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
        iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V (fun ω ↦ |g_fn i V ω| ^ k))
      (linkHaar4D G_sc Nc) := fun i ↦
    integrable_continuous_linkHaar4D G_sc (hB_V_cont.mul (htraj_pow_cont i))
  have hint_V_rhs : Integrable (fun V : Link4D Nc → G_sc ↦
      iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
        ((1 / (k : ℝ)) * ∑ i : Fin k,
          iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V (fun ω ↦ |g_fn i V ω| ^ k)))
      (linkHaar4D G_sc Nc) :=
    integrable_continuous_linkHaar4D G_sc
      (hB_V_cont.mul (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦ htraj_pow_cont i)))
  calc |∫ V : Link4D Nc → G_sc,
          iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
            iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
              (fun ω ↦ ∏ i : Fin k, g_fn i V ω) ∂(linkHaar4D G_sc Nc)|
      ≤ ∫ V : Link4D Nc → G_sc,
          |iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
            iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
              (fun ω ↦ ∏ i : Fin k, g_fn i V ω)| ∂(linkHaar4D G_sc Nc) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ V : Link4D Nc → G_sc,
          (iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
            ((1 / (k : ℝ)) * ∑ i : Fin k,
              iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
                (fun ω ↦ |g_fn i V ω| ^ k))) ∂(linkHaar4D G_sc Nc) :=
        integral_mono hint_V_lhs hint_V_rhs hpt_V
    _ = (1 / (k : ℝ)) * ∑ i : Fin k,
          ∫ V : Link4D Nc → G_sc,
            iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
              iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
                (fun ω ↦ |g_fn i V ω| ^ k) ∂(linkHaar4D G_sc Nc) := by
        have hpt_lin : (fun V : Link4D Nc → G_sc ↦
              iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
                ((1 / (k : ℝ)) * ∑ i : Fin k,
                  iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
                    (fun ω ↦ |g_fn i V ω| ^ k))) =
            fun V ↦ (1 / (k : ℝ)) * ∑ i : Fin k,
              (iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V *
                iterTrajExpect G_sc F_sc.wilsonPlaq aSeq β_sc Nc r V
                  (fun ω ↦ |g_fn i V ω| ^ k)) := by
          funext V
          rw [← Finset.mul_sum]
          ring
        rw [hpt_lin, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_V_i i]
where
  mul_Left_comm_aux_ucpc (a b c : ℝ) : a * (b * c) = b * (a * c) := by ring

end DisjointPyramidOffDiagMoment


/-!
## Section 3 (`UCPC3`): Dyadic Octave Selection and Discharge of Quarter-Box Linear-`k!` `hoffB`
from Single-Pyramid Sub-Exponential Moments
-/

section SinglePyramidMomentHoffB

private lemma exists_pow_two_sandwich {W : ℝ} (hW : 0 < W) :
    ∃ s : ℕ, W ≤ (2 : ℝ) ^ s ∧ (2 : ℝ) ^ s ≤ 2 * (1 + W) := by
  by_cases h1 : W ≤ 1
  · exact ⟨0, by simpa using h1, by norm_num; linarith⟩
  · push Not at h1
    have htop : Tendsto (fun s : ℕ ↦ (2 : ℝ) ^ s) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hex : ∃ s : ℕ, W ≤ (2 : ℝ) ^ s :=
      (htop.eventually_ge_atTop W).exists
    classical
    let s := Nat.find hex
    have hs_ge : W ≤ (2 : ℝ) ^ s := Nat.find_spec hex
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hs_ge
      linarith
    obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne
    have hlt_prev : (2 : ℝ) ^ s' < W := not_le.mp (Nat.find_min hex (by omega))
    refine ⟨s, hs_ge, ?_⟩
    rw [hs', pow_succ']
    linarith

private lemma one_add_inv_pow_4k_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ⁻¹) ^ (4 * k) ≤
      ((2 : ℝ) ^ 4) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  rw [← pow_mul]
  by_cases hge1 : 1 ≤ δ
  · have hinv_le1 : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    have hpow : (1 + δ⁻¹) ^ (4 * k) ≤ (2 : ℝ) ^ (4 * k) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (4 * k)
    have hz_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
    calc (1 + δ⁻¹) ^ (4 * k)
        ≤ (2 : ℝ) ^ (4 * k) * 1 := by rw [mul_one]; exact hpow
      _ ≤ (2 : ℝ) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hlt1 : δ < 1 := not_le.mp hge1
    have hinv_ge1 : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hlt1.le
    have hsum_le : 1 + δ⁻¹ ≤ 2 * δ⁻¹ := by linarith
    have hpow1 : (1 + δ⁻¹) ^ (4 * k) ≤ (2 * δ⁻¹) ^ (4 * k) :=
      pow_le_pow_left₀ (by positivity) hsum_le (4 * k)
    rw [mul_pow] at hpow1
    have hpow2 : (δ⁻¹) ^ (4 * k) ≤ (δ⁻¹) ^ (4 * k + 3) :=
      pow_le_pow_right₀ hinv_ge1 (by omega)
    have hz_eq : (δ⁻¹) ^ (4 * k + 3) = δ ^ (-(4 * (k : ℤ) + 3)) := by
      rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
      congr 1
    calc (1 + δ⁻¹) ^ (4 * k)
        ≤ (2 : ℝ) ^ (4 * k) * (δ⁻¹) ^ (4 * k) := hpow1
      _ ≤ (2 : ℝ) ^ (4 * k) * (δ⁻¹) ^ (4 * k + 3) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = (2 : ℝ) ^ (4 * k) * δ ^ (-(4 * (k : ℤ) + 3)) := by rw [hz_eq]
      _ ≤ (2 : ℝ) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **UCPC3 (`faithful_hoffB_of_single_pyr_subexp_moment`):**
    Complete discharge of quarter-box linear-`k!` `hoffB` (`OS (E0')`) and `(k!)^2` `hoffB` on
    `(G_sc, F_sc)` from **single-site fixed-radius `R₀` pyramid `L^k` moments** (zero annulus sum,
    zero multi-point cluster expansion!):
    if there exist `R₀ ≥ 1`, `C_pyr > 0`, and `aSeq : ℕ → ℕ → ℝ` such that for each fixed octave
    `s : ℕ` and order `k ≥ 2`, eventually in `m`, every single-site pyramid conditional expectation
    `pyrCondExpect` of `faithfulRescaledCubeField` has `k`-th absolute moment at most
    `(C_pyr * (twoLoopSpacing ℓ_conf M₁ s)⁻¹ ^ 4) ^ k * k!`, then there exists `C₀ > 0`
    (independent of `k` and `δ`) satisfying both linear-`k!` and `(k!)^2` quarter-box `hoffB`! -/
theorem faithful_hoffB_of_single_pyr_subexp_moment
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {C_pyr : ℝ} (hC_pyr : 0 < C_pyr)
    (aSeq : ℕ → ℕ → ℝ)
    (hpyr_mom : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      let M_c := uvCoarseSide M₁ K s m
      let Nc := cube4 M_c
      let r := m - s
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D r Nc)
      ∀ y : Site4D (scaleBox4D r Nc),
        (∫ V : Link4D Nc → G_sc,
            iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
              iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V
                (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀
                  (coarseProjSite r y) (fun U ↦ φ_f y U) V ω| ^ k)
            ∂(linkHaar4D G_sc Nc)) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) ≤
        (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set C_R : ℝ := 2 * (M₁ : ℝ) / ℓ_conf + 4 * (2 * (R₀ : ℝ) + 3)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  set C₀ : ℝ := C_pyr * (2 * C_R) ^ 4
  have hC₀_pos : 0 < C₀ := mul_pos hC_pyr (pow_pos (mul_pos zero_lt_two hCR_pos) 4)
  refine ⟨C₀, hC₀_pos, fun {k} hk {δ} hδ ↦ ?_⟩
  set W : ℝ := 2 * (2 * (R₀ : ℝ) + 3) * ℓ_conf / ((M₁ : ℝ) * δ)
  have hW_pos : 0 < W := by dsimp [W]; positivity
  obtain ⟨s_δ, hs_lo, hs_hi⟩ := exists_pow_two_sandwich hW_pos
  have hsep_s : 2 * (2 * (R₀ : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ s_δ ≤ δ := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ s_δ * (M₁ : ℝ) := by positivity
    have hMδ_pos : (0 : ℝ) < (M₁ : ℝ) * δ := by positivity
    have h1 : 2 * (2 * (R₀ : ℝ) + 3) * (ℓ_conf / ((2 : ℝ) ^ s_δ * (M₁ : ℝ))) =
        (2 * (2 * (R₀ : ℝ) + 3) * ℓ_conf) / ((2 : ℝ) ^ s_δ * (M₁ : ℝ)) := by ring
    rw [h1, div_le_iff₀ h2M_pos]
    have hm := mul_le_mul_of_nonneg_right hs_lo hMδ_pos.le
    dsimp [W] at hm
    rw [div_mul_cancel₀ _ hMδ_pos.ne'] at hm
    linarith
  have hainv_le : (twoLoopSpacing ℓ_conf M₁ s_δ)⁻¹ ≤ C_R * (1 + δ⁻¹) := by
    unfold twoLoopSpacing dyadicConfBase
    push_cast
    rw [inv_div]
    have hM_ne : (M₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM₁_pos).ne'
    have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
    have hstep1 : ((2 : ℝ) ^ s_δ * (M₁ : ℝ)) / ℓ_conf ≤
        (2 * (1 + W) * (M₁ : ℝ)) / ℓ_conf :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs_hi (by positivity)) hℓ.le
    have hstep2 : (2 * (1 + W) * (M₁ : ℝ)) / ℓ_conf =
        2 * (M₁ : ℝ) / ℓ_conf + 4 * (2 * (R₀ : ℝ) + 3) * δ⁻¹ := by
      dsimp [W]
      field_simp [hM_ne, hℓ_ne, hδ.ne']
      ring
    have hstep3 : 2 * (M₁ : ℝ) / ℓ_conf + 4 * (2 * (R₀ : ℝ) + 3) * δ⁻¹ ≤
        C_R * (1 + δ⁻¹) := by
      dsimp [C_R]
      have h1 : 0 ≤ (2 * (M₁ : ℝ) / ℓ_conf) * δ⁻¹ := by positivity
      have h2 : 0 ≤ 4 * (2 * (R₀ : ℝ) + 3) := by positivity
      linarith
    exact hstep1.trans (hstep2.trans_le hstep3)
  have hIR_top := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_box : ∀ᶠ m : ℕ in atTop,
      2 * δ ≤ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hIR_top.eventually (eventually_ge_atTop (2 * δ))
  filter_upwards [eventually_ge_atTop s_δ, hev_box, hpyr_mom s_δ k hk] with
    m hsm hbox_m hmom_m x hx_sh hx_bl
  have : NeZero (uvCoarseSide M₁ K s_δ m) :=
    ⟨(twoLoopTorusSide_pos hM₁_pos (fun _ ↦ K m) s_δ).ne'⟩
  have hk1 : 1 ≤ k := by omega
  have hbnd_x := (siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le F_sc hℓ (β_sc m)
    (aSeq m) K hk1 hR₀ hsm hsep_s hbox_m hx_sh hx_bl).2.2
  set B_mom : ℝ := (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s_δ)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)
  have havg_le :
      (1 / (k : ℝ)) * (∑ i : Fin k,
        (∫ V : Link4D (cube4 (uvCoarseSide M₁ K s_δ m)) → G_sc,
            iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
              (cube4 (uvCoarseSide M₁ K s_δ m)) (m - s_δ) V *
              iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                (cube4 (uvCoarseSide M₁ K s_δ m)) (m - s_δ) V
                (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
                  (uvCoarseSide M₁ K s_δ m) (m - s_δ) R₀
                  (coarseProjSite (m - s_δ)
                    (idxSite (scaleBox4D (m - s_δ) (cube4 (uvCoarseSide M₁ K s_δ m)))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) k x i)))
                  (fun U ↦ faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                    (scaleBox4D (m - s_δ) (cube4 (uvCoarseSide M₁ K s_δ m)))
                    (idxSite (scaleBox4D (m - s_δ) (cube4 (uvCoarseSide M₁ K s_δ m)))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) k x i)) U) V ω| ^ k)
            ∂(linkHaar4D G_sc (cube4 (uvCoarseSide M₁ K s_δ m)))) /
          wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m)
            (scaleBox4D (m - s_δ) (cube4 (uvCoarseSide M₁ K s_δ m)))) ≤ B_mom := by
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    calc (1 / (k : ℝ)) * ∑ i : Fin k, _
        ≤ (1 / (k : ℝ)) * ∑ _i : Fin k, B_mom :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmom_m _) (by positivity)
      _ = B_mom := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk_ne]
  have ha_s_pos : 0 < twoLoopSpacing ℓ_conf M₁ s_δ := (twoLoopSpacing_properties hℓ hM₁_pos).1 s_δ
  have hBmom_le : B_mom ≤ C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    dsimp [B_mom, C₀]
    have hp4 : ((twoLoopSpacing ℓ_conf M₁ s_δ)⁻¹) ^ 4 ≤ (C_R * (1 + δ⁻¹)) ^ 4 :=
      pow_le_pow_left₀ (inv_pos.mpr ha_s_pos).le hainv_le 4
    have hpk : (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s_δ)⁻¹) ^ 4) ^ k ≤
        (C_pyr * (C_R * (1 + δ⁻¹)) ^ 4) ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp4 hC_pyr.le) k
    have hexp_eq : (C_pyr * (C_R * (1 + δ⁻¹)) ^ 4) ^ k =
        (C_pyr * C_R ^ 4) ^ k * (1 + δ⁻¹) ^ (4 * k) := by
      rw [mul_pow (C_R) (1 + δ⁻¹) 4, ← mul_assoc, mul_pow, ← pow_mul]
    have h4k := one_add_inv_pow_4k_le (k := k) hδ
    have hc0_eq : (C_pyr * C_R ^ 4) ^ k * ((2 : ℝ) ^ 4) ^ k =
        (C_pyr * (2 * C_R) ^ 4) ^ k := by
      rw [← mul_pow]
      congr 1; ring
    have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    calc (C_pyr * ((twoLoopSpacing ℓ_conf M₁ s_δ)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)
        ≤ (C_pyr * (C_R * (1 + δ⁻¹)) ^ 4) ^ k * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hpk hfac_nn
      _ = (C_pyr * C_R ^ 4) ^ k * (1 + δ⁻¹) ^ (4 * k) * (k.factorial : ℝ) := by
          rw [hexp_eq]
      _ ≤ (C_pyr * C_R ^ 4) ^ k *
            (((2 : ℝ) ^ 4) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4k (by positivity)) hfac_nn
      _ = (C_pyr * (2 * C_R) ^ 4) ^ k * (k.factorial : ℝ) *
            (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
          rw [← mul_assoc ((C_pyr * C_R ^ 4) ^ k), hc0_eq]
          ring
  have hlin : |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
      C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
    hbnd_x.trans (havg_le.trans hBmom_le)
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hfac_sq : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
  refine ⟨hlin, hlin.trans ?_⟩
  have hpos_r : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) :=
    add_nonneg zero_le_one (zpow_nonneg hδ.le _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfac_sq (pow_nonneg hC₀_pos.le k)) hpos_r

end SinglePyramidMomentHoffB


/-!
## Section 4 (`UCPC4`): Two-Sided Geometric Control on `SU2Group` (`cube4 2`) — Contractible
`R = 0` Trivialization vs Periodic `R = 1` Polyakov Obstruction
-/

section SU2PeriodicPolyakovFoil

/-- **UCPC4 (`su2_flat_toron_contractible_vs_periodic_obstruction`):**
    Two-sided control certifying that the contractible sub-box condition `R + 1 < M` in `UCPC1c`
    is sharp and non-vacuous on `SU2Group` (`M = 2`):
    for `U_tor : Link4D (cube4 2) → SU2Group := fun e ↦ if e.2 = 3 then su2DiagI else 1`:
    1. Every plaquette on `cube4 2` is strictly flat (`plaquetteHolonomy4D U_tor p = 1`);
    2. On the contractible `R = 0` sub-box (`0 + 1 < 2`), `boxAxialGauge4D U_tor 0 (0, μ) = 1`
       for all `μ : Fin 4`;
    3. On the full periodic torus (`R = 1`), **no** periodic gauge transformation
       `g : Site4D (cube4 2) → SU2Group` satisfies `∀ x, gaugeTransform4D g U_tor (x, 3) = 1`! -/
theorem su2_flat_toron_contractible_vs_periodic_obstruction :
    let U_tor : Link4D (cube4 2) → SU2Group :=
      fun e ↦ if e.2 = 3 then LatticeGaugeModel4D.su2DiagI else 1
    (∀ p : Plaquette4D (cube4 2), plaquetteHolonomy4D U_tor p = 1) ∧
    (∀ μ : Fin 4, boxAxialGauge4D U_tor 0 (0, μ) = 1) ∧
    (∀ g : Site4D (cube4 2) → SU2Group,
      ∃ x : Site4D (cube4 2), gaugeTransform4D g U_tor (x, 3) ≠ 1) := by
  intro U_tor
  have hflat : ∀ p : Plaquette4D (cube4 2), plaquetteHolonomy4D U_tor p = 1 := by
    intro ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩
    unfold plaquetteHolonomy4D
    dsimp only [U_tor]
    have hμ_ne3 : μ ≠ 3 := fun h ↦ by
      subst h
      fin_cases ν <;> exact absurd hμν (by decide)
    by_cases hν3 : ν = 3
    · simp [hμ_ne3, hν3]
    · simp [hμ_ne3, hν3]
  have hbox0 : ∀ μ : Fin 4, boxAxialGauge4D U_tor 0 (0, μ) = 1 := by
    intro μ
    have hx0 : ∀ α : Fin 4, relBoxCoord4D (0 : Site4D (cube4 2)) 0 α ≤ 0 := fun α ↦ by
      unfold relBoxCoord4D
      simp
    exact (boxAxialGauge4D_plaqLadder_deficit_and_frob_le (by decide : 0 + 1 < 2)
      su2FundRep U_tor 0 0 hx0 μ).1 (fun p _ ↦ hflat p)
  refine ⟨hflat, hbox0, fun g ↦ ?_⟩
  by_contra hall
  push Not at hall
  set e3 : Site4D (cube4 2) := shiftSite4D 0 3
  have h_e3_shift : shiftSite4D e3 3 = 0 := by
    funext α
    dsimp [e3, shiftSite4D]
    by_cases hα : α = 3
    · subst hα
      decide
    · simp [hα]
  have h0_eq : g 0 * LatticeGaugeModel4D.su2DiagI * (g e3)⁻¹ = 1 := by
    have h := hall 0
    simpa [gaugeTransform4D, U_tor, e3] using h
  have h1_eq : g e3 * LatticeGaugeModel4D.su2DiagI * (g 0)⁻¹ = 1 := by
    have h := hall e3
    rw [gaugeTransform4D] at h
    dsimp only [U_tor] at h
    rw [h_e3_shift] at h
    simpa using h
  have hprod :
      (g 0 * LatticeGaugeModel4D.su2DiagI * (g e3)⁻¹) *
        (g e3 * LatticeGaugeModel4D.su2DiagI * (g 0)⁻¹) = 1 := by
    rw [h0_eq, h1_eq, mul_one]
  have hsimp :
      (g 0 * LatticeGaugeModel4D.su2DiagI * (g e3)⁻¹) *
        (g e3 * LatticeGaugeModel4D.su2DiagI * (g 0)⁻¹) =
      g 0 * (LatticeGaugeModel4D.su2DiagI ^ 2) * (g 0)⁻¹ := by
    rw [sq]
    group
  rw [hsimp, ← su2NegOne_eq_su2DiagI_sq] at hprod
  have hcent : g 0 * su2NegOne = su2NegOne * g 0 :=
    (Subgroup.mem_center_iff.mp su2NegOne_mem_center) (g 0)
  have hneg1 : su2NegOne = 1 := by
    calc su2NegOne = su2NegOne * (g 0 * (g 0)⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (su2NegOne * g 0) * (g 0)⁻¹ := (mul_assoc _ _ _).symm
      _ = (g 0 * su2NegOne) * (g 0)⁻¹ := by rw [← hcent]
      _ = 1 := hprod
  have htr : charPlaq SU2Group su2FundRep su2NegOne = charPlaq SU2Group su2FundRep 1 := by
    rw [hneg1]
  have htr_neg : charPlaq SU2Group su2FundRep su2NegOne = -2 := by
    have h := charPlaq_negOne_mul 1
    rw [mul_one, charPlaq_one] at h
    exact h
  rw [htr_neg, charPlaq_one] at htr
  norm_num at htr

end SU2PeriodicPolyakovFoil

end

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
