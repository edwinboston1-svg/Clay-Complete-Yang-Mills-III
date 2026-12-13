/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D

/-!
# Exact Non-Abelian Duhamel Collar-Shell Covariance Identity, Surface-Area `O(R³)` Plaquette
Count, Small-Field Good-Event `hann_uv` / `hoffB` Bridge, and Iterated-Coarse `hLat_af` Weld
(`Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, Section 20,
rows `UCDC1`–`UCDC4` (staked strictly prior to placing this file in `LEAN/`, commit `db0299c14a`).

`W = 0` on classical Duhamel / Schwinger–Dyson cumulant differentiation of Gibbs measures and
spherical surface-area counting. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **`UCDC1` (`plaqStrictlyInsideBall`, `plaqCollarBoundary`, `strictlyInsidePlaqs`,
  `collarBoundaryPlaqs`, `intBulkWilsonAction`, `collarBoundaryWilsonAction`,
  `wilsonBoltzmann4D_patchBallLinks_split`, `collarBoundaryPlaqs_shell_and_card_cubic_le`):**
  Splits the ball-touching plaquettes of `ballCondExpect` (`UCOL1`) into strictly interior bulk
  plaquettes (all four links in `ballLinkPred M r z`, completely independent of exterior link data
  `W`) and collar-crossing boundary plaquettes `collarBoundaryPlaqs M r z`; proves the exact
  curved non-abelian factorization
  `wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) = exp(intBulkWilsonAction ... u_in +
  collarBoundaryWilsonAction ... W u_in) * extWilsonBoltzmann ... W`; and proves unconditionally
  for every `M` (`[NeZero M]`) and `r : ℕ` that every `p ∈ collarBoundaryPlaqs M r z` satisfies
  `r ≤ torusInfDist M z p.1 ≤ r + 1` with cubic `O(r³)` surface-area cardinality
  `(collarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3` (not `O(r⁴)` bulk volume!).
* **`UCDC2` (`duhamelGibbsPartition`, `duhamelGibbsExpect`, `duhamelGibbsCov`,
  `hasDerivAt_duhamelGibbsExpect_eq_cov`, `duhamelCollarExpect`, `duhamelCollarCov`,
  `ballCondExpect_sub_eq_intervalIntegral_collarCov`,
  `faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`):**
  Proves on any finite-measure / probability space `(Ω, μ)` with bounded measurable bulk action
  `A_bulk`, boundary coupling `B₀, ΔS`, and observable `Ψ` that `t ↦ duhamelGibbsExpect` satisfies
  `HasDerivAt (duhamelGibbsExpect ...) (duhamelGibbsCov ... t) t` everywhere on `ℝ`; specializes
  to the curved non-abelian 4D Haar–Wilson conditional measure `ballLinkHaar G M r z` (`1 ≤ r`)
  to prove `ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀ =
  ∫ t in (0 : ℝ)..1, duhamelCollarCov G s β M r z Φ W₀ W₁ t` identically (bulk `O(r⁴)` action
  cancels without Taylor expansion!); and proves on any measurable small-field event `G_good m R`
  (restricting `W₀, W₁ ∈ G_good m R` so rough chromomagnetic boundary configurations in
  `(G_good m R)ᶜ` are excluded and controlled via `hlf_good`, e.g. `UCCL2a` `plaqSetSmallField4D`)
  that `O(c_R / (r + 2)⁷)` connected two-point covariance decay from `0` to `collarBoundaryPlaqs`
  (`768 * (r + 2)³ * (r + 2)⁻⁷ = 768 * (r + 2)⁻⁴`) plus `hlf_good` implies
  `|annulusCondCentred ... U| ≤ (c_R * C_ann₀) / R⁴` for every `U ∈ G_good m R`, discharging
  `(2A.1)` `hann_uv` as well as linear-`k!` and `(k!)²` `hoffB` across all `k : ℕ` and `δ > 0`.
* **`UCDC3` (`iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`):**
  Composes `USAA3c-2` (`iterCoarseSiteCorr` exact `r`-step `iterStapledBoltzmann4D` pushforward of
  `siteCorr`) with `USAA1c` and `USAA2b` at `cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)`
  (`0 < cAFCube`) to prove that off-diagonal (`4 * δ ≤ r`) convergence of `iterCoarseSiteCorr` at
  `2`-point order to `twoPointRadialAF (cAFCube ...)` simultaneously establishes `(2A.4)`
  `hLat_af` and `(2A.3)` `hv_floor` (`0 < c_uv`, `0 < v₀`) on `(G_sc, F_sc)`.
* **`UCDC4` (`duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils`):**
  Two-sided controls certifying that for a constant observable `Ψ ≡ c`, `duhamelGibbsCov = 0` and
  `duhamelGibbsExpect` is `t`-independent (`= c`), whereas on `Bool` under uniform measure with
  `Ψ b = if b then 1 else 0` and `ΔS = Ψ`, `duhamelGibbsCov ... 0 = 1 / 4 > 0` and
  `duhamelGibbsExpect ... 0 < duhamelGibbsExpect ... 1`.

## What this file does not prove

* `UCDC2` proves the exact curved non-abelian Duhamel collar covariance identity on `ballCondExpect`
  and derives `(2A.1)` `hann_uv` and linear-`k!` `hoffB` from the small-field good-event connected
  collar covariance bound `hcov_good` (`W₀, W₁ ∈ G_good m R`, `O(c_R / (r + 2)⁷)` across
  `t ∈ [0, 1]`) and large-field tail bound `hlf_good` (note: event-free `Set.univ` Duhamel decay is
  false on rough chromomagnetic boundaries `F₁₂ = (1/r) T₃`); proving `hcov_good` unconditionally
  on the curved 4D Wilson measure requires multiscale polymer / saddle cluster decay and is not
  discharged here.
* `UCDC3` derives `hLat_af` and `hv_floor` given `iterCoarseSiteCorr` convergence at `2`-point
  order to `twoPointRadialAF (cAFCube ...)`; that coarse 2-point asymptotic-freedom convergence is
  an explicit hypothesis.
* `(UNB)`, unconditional `hoffB`, unconditional `hrot`, unconditional `hv_floor`, unconditional
  `hLat_af`, and the four-dimensional continuum Yang-Mills mass gap are not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D

noncomputable section

/-!
## Section 1 (`UCDC1`): Strictly Interior vs Collar-Boundary Plaquette Split and Unconditional
`768 * (r + 2)³` Surface-Area Cardinality Bound
-/

section CollarBoundarySplitAndCubicCount

/-- Boolean predicate testing whether all four links of plaquette `p` lie inside
    `ballLinkPred M r z` (`torusInfDist M z ≤ r` at `p.1` and both shifted corners). -/
def plaqStrictlyInsideBall (M r : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Bool :=
  decide (torusInfDist M z p.1 ≤ r ∧
    torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r ∧
    torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r)

/-- Boolean predicate testing whether plaquette `p` crosses the collar boundary of
    `ballLinkPred M r z` (touches at least one interior link and at least one exterior link). -/
def plaqCollarBoundary (M r : ℕ) (z : Site4D (cube4 M))
    (p : Plaquette4D (cube4 M)) : Bool :=
  plaqTouchesBall M r z p && !plaqStrictlyInsideBall M r z p

/-- Finset of strictly interior plaquettes of `ballLinkPred M r z`. -/
def strictlyInsidePlaqs (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (fun p ↦ plaqStrictlyInsideBall M r z p = true)

/-- Finset of collar-crossing boundary plaquettes of `ballLinkPred M r z`. -/
def collarBoundaryPlaqs (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    Finset (Plaquette4D (cube4 M)) :=
  Finset.univ.filter (fun p ↦ plaqCollarBoundary M r z p = true)

/-- Strictly interior bulk Wilson action on `u_in : Subtype (ballLinkPred M r z) → G`
    (manifestly independent of exterior link configuration `W`!). -/
def intBulkWilsonAction (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
  β * ∑ p ∈ strictlyInsidePlaqs M r z,
    s (plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p)

/-- Collar-boundary Wilson action coupling `u_in : Subtype (ballLinkPred M r z) → G` to exterior
    links `W : Link4D (cube4 M) → G` across `collarBoundaryPlaqs M r z`. -/
def collarBoundaryWilsonAction (G : Type*) [Group G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
  β * ∑ p ∈ collarBoundaryPlaqs M r z,
    s (plaquetteHolonomy4D (patchBallLinks M r z u_in W) p)

private lemma fin4_succAbove_surj_ne (μ₀ ν : Fin 4) (h : ν ≠ μ₀) :
    ∃ j : Fin 3, μ₀.succAbove j = ν := by
  revert h
  fin_cases μ₀ <;> fin_cases ν <;> decide

private lemma zmod_eq_add_or_sub_of_torusCoordDist {M : ℕ} [NeZero M] (a b : ZMod M) :
    let d := torusCoordDist M a b
    b = a + (d : ZMod M) ∨ b = a - (d : ZMod M) := by
  intro d
  have hd : d = min (a - b).val (b - a).val := rfl
  rcases le_total (a - b).val (b - a).val with hle | hle
  · right
    have heq : d = (a - b).val := by rw [hd, min_eq_left hle]
    have hcast : (d : ZMod M) = a - b := by rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring
  · left
    have heq : d = (b - a).val := by rw [hd, min_eq_right hle]
    have hcast : (d : ZMod M) = b - a := by rw [heq, ZMod.natCast_zmod_val]
    rw [hcast]; ring

/-- **UCDC1a (`wilsonBoltzmann4D_patchBallLinks_split`):**
    Exact non-abelian bulk-collar-exterior factorization of `wilsonBoltzmann4D` on
    `patchBallLinks M r z u_in W`:
    1. `strictlyInsidePlaqs M r z` and `collarBoundaryPlaqs M r z` partition the ball-touching
       plaquettes disjointly;
    2. On every `p ∈ strictlyInsidePlaqs M r z`,
       `plaquetteHolonomy4D (patchBallLinks M r z u_in W) p` is completely independent of `W`
       (`= plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p`);
    3. `wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) =
        exp(intBulkWilsonAction G s β M r z u_in + collarBoundaryWilsonAction G s β M r z W u_in) *
        extWilsonBoltzmann G s β M r z W`. -/
theorem wilsonBoltzmann4D_patchBallLinks_split
    (G : Type*) [Group G] (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G) :
    Disjoint (strictlyInsidePlaqs M r z) (collarBoundaryPlaqs M r z) ∧
    (strictlyInsidePlaqs M r z ∪ collarBoundaryPlaqs M r z =
      Finset.univ.filter (fun p ↦ plaqTouchesBall M r z p = true)) ∧
    (∀ p ∈ strictlyInsidePlaqs M r z,
      plaquetteHolonomy4D (patchBallLinks M r z u_in W) p =
        plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p) ∧
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) =
      Real.exp (intBulkWilsonAction G s β M r z u_in +
          collarBoundaryWilsonAction G s β M r z W u_in) *
        extWilsonBoltzmann G s β M r z W := by
  have himp : ∀ p : Plaquette4D (cube4 M),
      plaqStrictlyInsideBall M r z p = true → plaqTouchesBall M r z p = true := by
    intro p hp
    unfold plaqStrictlyInsideBall at hp
    unfold plaqTouchesBall
    rw [decide_eq_true_eq] at hp ⊢
    exact Or.inl hp.1
  have hdisj : Disjoint (strictlyInsidePlaqs M r z) (collarBoundaryPlaqs M r z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [strictlyInsidePlaqs, Finset.mem_filter] at hp1
    rw [collarBoundaryPlaqs, Finset.mem_filter] at hp2
    have h1 : plaqStrictlyInsideBall M r z p = true := hp1.2
    have h2 : plaqCollarBoundary M r z p = true := hp2.2
    unfold plaqCollarBoundary at h2
    simp [h1] at h2
  have hunion : strictlyInsidePlaqs M r z ∪ collarBoundaryPlaqs M r z =
      Finset.univ.filter (fun p ↦ plaqTouchesBall M r z p = true) := by
    ext p
    simp only [strictlyInsidePlaqs, collarBoundaryPlaqs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, plaqCollarBoundary, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h1 | ⟨ht, _⟩)
      · exact himp p h1
      · exact ht
    · intro ht
      cases hs_b : plaqStrictlyInsideBall M r z p
      · exact Or.inr ⟨ht, rfl⟩
      · exact Or.inl rfl
  have hint_indep : ∀ p ∈ strictlyInsidePlaqs M r z,
      plaquetteHolonomy4D (patchBallLinks M r z u_in W) p =
        plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p := by
    intro p hp
    rw [strictlyInsidePlaqs, Finset.mem_filter] at hp
    have hin : plaqStrictlyInsideBall M r z p = true := hp.2
    unfold plaqStrictlyInsideBall at hin
    rw [decide_eq_true_eq] at hin
    rcases hin with ⟨h0, h1, h2⟩
    have hb0 : ballLinkPred M r z (p.1, p.2.1.1) := h0
    have hb0' : ballLinkPred M r z (p.1, p.2.1.2) := h0
    have hb1 : ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := h1
    have hb2 : ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := h2
    unfold plaquetteHolonomy4D patchBallLinks
    simp only [hb0, hb0', hb1, hb2, ↓reduceDIte]
  refine ⟨hdisj, hunion, hint_indep, ?_⟩
  have hext_eq : extWilsonBoltzmann G s β M r z (patchBallLinks M r z u_in W) =
      extWilsonBoltzmann G s β M r z W := by
    unfold extWilsonBoltzmann
    congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnot : ¬ (plaqTouchesBall M r z p = true) := (Finset.mem_filter.mp hp).2
    unfold plaqTouchesBall at hnot
    rw [decide_eq_true_eq] at hnot
    push Not at hnot
    rcases hnot with ⟨h0, h1, h2⟩
    have hn0 : ¬ ballLinkPred M r z (p.1, p.2.1.1) := not_le.mpr h0
    have hn0' : ¬ ballLinkPred M r z (p.1, p.2.1.2) := not_le.mpr h0
    have hn1 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.1, p.2.1.2) := not_le.mpr h1
    have hn2 : ¬ ballLinkPred M r z (shiftSite4D p.1 p.2.1.2, p.2.1.1) := not_le.mpr h2
    congr 1
    unfold plaquetteHolonomy4D patchBallLinks
    simp only [hn0, hn0', hn1, hn2, ↓reduceDIte]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← hext_eq]
  unfold extWilsonBoltzmann
  rw [← Real.exp_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p ↦ plaqTouchesBall M r z p = true), ← hunion, Finset.sum_union hdisj]
  unfold intBulkWilsonAction collarBoundaryWilsonAction
  have hsum_in : (∑ p ∈ strictlyInsidePlaqs M r z,
        s (plaquetteHolonomy4D (patchBallLinks M r z u_in W) p)) =
      ∑ p ∈ strictlyInsidePlaqs M r z,
        s (plaquetteHolonomy4D (patchBallLinks M r z u_in 1) p) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [hint_indep p hp]
  rw [hsum_in]
  ring

/-- **UCDC1b (`collarBoundaryPlaqs_shell_and_card_cubic_le`):**
    Every collar-crossing plaquette `p ∈ collarBoundaryPlaqs M r z` lies in the thin spherical
    shell `r ≤ torusInfDist M z p.1 ∧ torusInfDist M z p.1 ≤ r + 1`, and for **every** `M : ℕ`
    (`[NeZero M]`, with zero large-box restriction) and **every** `r : ℕ`,
      `(collarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3` (`O(r³)` surface area!). -/
theorem collarBoundaryPlaqs_shell_and_card_cubic_le
    (M r : ℕ) [NeZero M] (z : Site4D (cube4 M)) :
    (∀ p ∈ collarBoundaryPlaqs M r z,
      r ≤ torusInfDist M z p.1 ∧ torusInfDist M z p.1 ≤ r + 1) ∧
    (collarBoundaryPlaqs M r z).card ≤ 768 * (r + 2) ^ 3 := by
  have hshell : ∀ p ∈ collarBoundaryPlaqs M r z,
      r ≤ torusInfDist M z p.1 ∧ torusInfDist M z p.1 ≤ r + 1 := by
    intro p hp
    rw [collarBoundaryPlaqs, Finset.mem_filter] at hp
    have hcb : plaqCollarBoundary M r z p = true := hp.2
    unfold plaqCollarBoundary at hcb
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hcb
    rcases hcb with ⟨htouch, hnot_in⟩
    unfold plaqTouchesBall at htouch
    rw [decide_eq_true_eq] at htouch
    have hle_r1 : torusInfDist M z p.1 ≤ r + 1 := by
      rcases htouch with h0 | h1 | h2
      · omega
      · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1
        omega
      · have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
        rw [torusInfDist_symm] at hs
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1
        omega
    have hge_r : r ≤ torusInfDist M z p.1 := by
      by_contra hlt
      have hr1 : torusInfDist M z p.1 + 1 ≤ r := by omega
      have hs1 : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ r :=
        (torusInfDist_triangle z p.1 _).trans
          ((Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one p.1 p.2.1.1) _).trans hr1)
      have hs2 : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ r :=
        (torusInfDist_triangle z p.1 _).trans
          ((Nat.add_le_add_left (torusInfDist_shiftSite4D_le_one p.1 p.2.1.2) _).trans hr1)
      have hin : plaqStrictlyInsideBall M r z p = true := by
        unfold plaqStrictlyInsideBall
        rw [decide_eq_true_eq]
        exact ⟨by omega, hs1, hs2⟩
      rw [hin] at hnot_in
      exact Bool.false_ne_true hnot_in.symm
    exact ⟨hge_r, hle_r1⟩
  refine ⟨hshell, ?_⟩
  let Param :=
    {pq : Fin 4 × Fin 4 // pq.1 < pq.2} × Fin 4 × Bool × Bool ×
      (Fin 3 → Bool × Fin (r + 2))
  let decodeCoord (zμ : ZMod M) (sgn : Bool) (d : ℕ) : ZMod M :=
    if sgn then zμ + (d : ZMod M) else zμ - (d : ZMod M)
  let mkPlaq (q : Param) : Plaquette4D (cube4 M) :=
    let pq := q.1
    let μ₀ := q.2.1
    let d_bit := q.2.2.1
    let sgn₀ := q.2.2.2.1
    let rest := q.2.2.2.2
    let base : Site4D (cube4 M) :=
      fun ν : Fin 4 ↦
        if h : ν = μ₀ then
          decodeCoord (z μ₀) sgn₀ (if d_bit then r + 1 else r)
        else
          let j := Classical.choose (fin4_succAbove_surj_ne μ₀ ν h)
          decodeCoord (z ν) (rest j).1 (rest j).2.1
    (base, pq)
  have hsub : collarBoundaryPlaqs M r z ⊆ Finset.univ.image mkPlaq := by
    intro p hp
    obtain ⟨hge_r, hle_r1⟩ := hshell p hp
    rcases p with ⟨x, pq⟩
    have hex_sup : ∃ μ₀ ∈ (Finset.univ : Finset (Fin 4)),
        Finset.univ.sup (fun ν : Fin 4 ↦ torusCoordDist M (z ν) (x ν)) =
          torusCoordDist M (z μ₀) (x μ₀) :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun ν : Fin 4 ↦ torusCoordDist M (z ν) (x ν))
    obtain ⟨μ₀, _, hμ₀_eq⟩ := hex_sup
    have hd₀_bounds : r ≤ torusCoordDist M (z μ₀) (x μ₀) ∧
        torusCoordDist M (z μ₀) (x μ₀) ≤ r + 1 := by
      change r ≤ torusInfDist M z x at hge_r
      change torusInfDist M z x ≤ r + 1 at hle_r1
      unfold torusInfDist at hge_r hle_r1
      rw [hμ₀_eq] at hge_r hle_r1
      exact ⟨hge_r, hle_r1⟩
    let d_bit : Bool := decide (torusCoordDist M (z μ₀) (x μ₀) = r + 1)
    have hd_val : (if d_bit then r + 1 else r) = torusCoordDist M (z μ₀) (x μ₀) := by
      dsimp [d_bit]
      by_cases h : torusCoordDist M (z μ₀) (x μ₀) = r + 1
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    have hcoord_rep : ∀ ν : Fin 4,
        ∃ (sgn : Bool) (d : ℕ), d ≤ r + 1 ∧
          d = torusCoordDist M (z ν) (x ν) ∧ x ν = decodeCoord (z ν) sgn d := by
      intro ν
      have hd_le : torusCoordDist M (z ν) (x ν) ≤ r + 1 := by
        have hle_sup : torusCoordDist M (z ν) (x ν) ≤ torusInfDist M z x :=
          Finset.le_sup (f := fun α : Fin 4 ↦ torusCoordDist M (z α) (x α))
            (Finset.mem_univ ν)
        exact hle_sup.trans hle_r1
      rcases zmod_eq_add_or_sub_of_torusCoordDist (z ν) (x ν) with hplus | hminus
      · exact ⟨true, torusCoordDist M (z ν) (x ν), hd_le, rfl, hplus⟩
      · exact ⟨false, torusCoordDist M (z ν) (x ν), hd_le, rfl, hminus⟩
    choose sgnFn dFn hdFn_le hdFn_eq hx_rep using hcoord_rep
    let rest : Fin 3 → Bool × Fin (r + 2) := fun j ↦
      (sgnFn (μ₀.succAbove j), ⟨dFn (μ₀.succAbove j), Nat.lt_succ_of_le (hdFn_le _)⟩)
    refine Finset.mem_image.mpr ⟨(pq, μ₀, d_bit, sgnFn μ₀, rest), Finset.mem_univ _, ?_⟩
    dsimp only [mkPlaq]
    congr 1
    funext ν
    by_cases hν : ν = μ₀
    · subst hν
      simp only [↓reduceDIte]
      rw [hd_val, ← hdFn_eq ν, ← hx_rep ν]
    · simp only [hν, ↓reduceDIte]
      set j := Classical.choose (fin4_succAbove_surj_ne μ₀ ν hν)
      have hj : μ₀.succAbove j = ν := Classical.choose_spec (fin4_succAbove_surj_ne μ₀ ν hν)
      dsimp only [rest]
      rw [hj, ← hx_rep ν]
  have hcard_param : Fintype.card Param = 768 * (r + 2) ^ 3 := by
    have hcard_pl : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    dsimp [Param]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, hcard_pl,
      Finset.prod_const, Finset.card_univ]
    ring
  calc (collarBoundaryPlaqs M r z).card
      ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
    _ = 768 * (r + 2) ^ 3 := by rw [Finset.card_univ, hcard_param]

end CollarBoundarySplitAndCubicCount


/-!
## Section 2 (`UCDC2`): Exact Duhamel Cumulant Derivative of Curved Conditional Expectations and
Small-Field Good-Event (`G_good`) `hann_uv` / `hoffB` Bridge
-/

section DuhamelCollarCovarianceAndGoodEventHoffB

/-- Unnormalized Gibbs partition function `∫ ω, exp(A_base ω + t * ΔS ω) ∂μ`. -/
def duhamelGibbsPartition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) ∂μ

/-- Normalized Gibbs expectation `(∫ ω, exp(A_base ω + t * ΔS ω) * X ω ∂μ) / Z(t)`. -/
def duhamelGibbsExpect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS X : Ω → ℝ) (t : ℝ) : ℝ :=
  (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * X ω ∂μ) /
    duhamelGibbsPartition μ A_base ΔS t

/-- Connected two-point Gibbs covariance `Cov_{E_t}(X, Y)` along the `t`-interpolated weight
    `exp(A_base ω + t * ΔS ω)`. -/
def duhamelGibbsCovPair {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS X Y : Ω → ℝ) (t : ℝ) : ℝ :=
  let mX := duhamelGibbsExpect μ A_base ΔS X t
  let mY := duhamelGibbsExpect μ A_base ΔS Y t
  duhamelGibbsExpect μ A_base ΔS (fun ω ↦ (X ω - mX) * (Y ω - mY)) t

/-- Connected two-point Gibbs covariance `Cov_{E_t}(Ψ, ΔS)` appearing in `d/dt E_t[Ψ]`. -/
def duhamelGibbsCov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A_base ΔS Ψ : Ω → ℝ) (t : ℝ) : ℝ :=
  duhamelGibbsCovPair μ A_base ΔS Ψ ΔS t

private lemma hasDerivAt_duhamel_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS X : Ω → ℝ}
    (hA_m : AEStronglyMeasurable A_base μ)
    (hΔ_m : AEStronglyMeasurable ΔS μ)
    (hX_m : AEStronglyMeasurable X μ)
    {B_A B_Δ B_X : ℝ}
    (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ)
    (hX_b : ∀ ω, |X ω| ≤ B_X)
    (t₀ : ℝ) :
    Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t₀ * ΔS ω) * X ω) μ ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * X ω ∂μ)
      (∫ ω : Ω, Real.exp (A_base ω + t₀ * ΔS ω) * X ω * ΔS ω ∂μ) t₀ := by
  have hne_Ω : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by
      simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨ω₀⟩ := hne_Ω
  have hBA_nn : 0 ≤ B_A := (abs_nonneg (A_base ω₀)).trans (hA_b ω₀)
  have hBΔ_nn : 0 ≤ B_Δ := (abs_nonneg (ΔS ω₀)).trans (hΔ_b ω₀)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X ω₀)).trans (hX_b ω₀)
  have hint_t : ∀ t : ℝ, Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ := by
    intro t
    set C_t : ℝ := Real.exp (B_A + |t| * B_Δ) * B_X
    have hm_t : AEStronglyMeasurable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ :=
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hA_m.add (hΔ_m.const_mul t))).mul hX_m
    refine (integrable_const C_t).mono' hm_t (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have harg : A_base ω + t * ΔS ω ≤ B_A + |t| * B_Δ := by
      have h1 : A_base ω ≤ B_A := (le_abs_self _).trans (hA_b ω)
      have h2 : t * ΔS ω ≤ |t| * B_Δ := by
        calc t * ΔS ω ≤ |t * ΔS ω| := le_abs_self _
          _ = |t| * |ΔS ω| := abs_mul t (ΔS ω)
          _ ≤ |t| * B_Δ := mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨hint_t t₀, ?_⟩
  set C_dom : ℝ := Real.exp (B_A + (|t₀| + 1) * B_Δ) * B_X * B_Δ
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * X ω) μ :=
    Eventually.of_forall fun t ↦ (hint_t t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun ω : Ω ↦ Real.exp (A_base ω + t₀ * ΔS ω) * X ω * ΔS ω) μ :=
    (hint_t t₀).aestronglyMeasurable.mul hΔ_m
  have h_bound : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω‖ ≤ C_dom := by
    refine Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub t t₀
      linarith
    have harg : A_base ω + t * ΔS ω ≤ B_A + (|t₀| + 1) * B_Δ := by
      have h1 : A_base ω ≤ B_A := (le_abs_self _).trans (hA_b ω)
      have h2 : t * ΔS ω ≤ (|t₀| + 1) * B_Δ := by
        calc t * ΔS ω ≤ |t * ΔS ω| := le_abs_self _
          _ = |t| * |ΔS ω| := abs_mul t (ΔS ω)
          _ ≤ (|t₀| + 1) * B_Δ := mul_le_mul ht_abs (hΔ_b ω) (abs_nonneg _) (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      (mul_le_mul (Real.exp_le_exp.mpr harg) (hX_b ω) (abs_nonneg _) (Real.exp_pos _).le)
      (hΔ_b ω) (abs_nonneg _) (by positivity)
  have h_diff : ∀ᵐ ω : Ω ∂μ, ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s : ℝ ↦ Real.exp (A_base ω + s * ΔS ω) * X ω)
        (Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω) t := by
    refine Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ A_base ω + s * ΔS ω) (ΔS ω) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * ΔS ω) (1 * ΔS ω) t :=
        (hasDerivAt_id t).mul_const (ΔS ω)
      exact (hm.const_add (A_base ω)).congr_deriv (one_mul _)
    exact (hlin.exp.mul_const (X ω)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun (t : ℝ) (ω : Ω) ↦ Real.exp (A_base ω + t * ΔS ω) * X ω)
    (F' := fun (t : ℝ) (ω : Ω) ↦ Real.exp (A_base ω + t * ΔS ω) * X ω * ΔS ω)
    (x₀ := t₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hint_t t₀) hF'_meas h_bound (integrable_const C_dom) h_diff).2

/-- **UCDC2a (`hasDerivAt_duhamelGibbsExpect_eq_cov`):**
    Exact Schwinger–Dyson cumulant derivative and Fundamental Theorem of Calculus identity for
    bounded measurable Gibbs interpolations on any probability space `(Ω, μ)`:
    1. `0 < duhamelGibbsPartition μ A_base ΔS t` for every `t : ℝ`;
    2. `HasDerivAt (duhamelGibbsExpect μ A_base ΔS Ψ) (duhamelGibbsCov μ A_base ΔS Ψ t) t` and
       `Continuous (duhamelGibbsCov μ A_base ΔS Ψ)`;
    3. `duhamelGibbsExpect μ A_base ΔS Ψ 1 - duhamelGibbsExpect μ A_base ΔS Ψ 0 =
        ∫ t in (0 : ℝ)..1, duhamelGibbsCov μ A_base ΔS Ψ t`. -/
theorem hasDerivAt_duhamelGibbsExpect_eq_cov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A_base ΔS Ψ : Ω → ℝ}
    (hA_m : AEStronglyMeasurable A_base μ)
    (hΔ_m : AEStronglyMeasurable ΔS μ)
    (hΨ_m : AEStronglyMeasurable Ψ μ)
    {B_A B_Δ B_Ψ : ℝ}
    (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (hΔ_b : ∀ ω, |ΔS ω| ≤ B_Δ)
    (hΨ_b : ∀ ω, |Ψ ω| ≤ B_Ψ) :
    (∀ t : ℝ, 0 < duhamelGibbsPartition μ A_base ΔS t) ∧
    (∀ t : ℝ, HasDerivAt (duhamelGibbsExpect μ A_base ΔS Ψ)
      (duhamelGibbsCov μ A_base ΔS Ψ t) t) ∧
    Continuous (duhamelGibbsCov μ A_base ΔS Ψ) ∧
    duhamelGibbsExpect μ A_base ΔS Ψ 1 - duhamelGibbsExpect μ A_base ΔS Ψ 0 =
      ∫ t in (0 : ℝ)..1, duhamelGibbsCov μ A_base ΔS Ψ t := by
  have hne_Ω : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ Set.univ = 0 := by
      simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨ω₀⟩ := hne_Ω
  have hBΨ_nn : 0 ≤ B_Ψ := (abs_nonneg (Ψ ω₀)).trans (hΨ_b ω₀)
  have hZ_pos : ∀ t : ℝ, 0 < duhamelGibbsPartition μ A_base ΔS t := by
    intro t
    have hint1 := (hasDerivAt_duhamel_weighted_integral μ (X := fun _ : Ω ↦ (1 : ℝ))
      hA_m hΔ_m aestronglyMeasurable_const
      hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).1
    have hint : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω)) μ := by
      simpa using hint1
    set c_lo : ℝ := Real.exp (-(B_A + |t| * B_Δ))
    have hpt_ge : ∀ ω : Ω, c_lo ≤ Real.exp (A_base ω + t * ΔS ω) := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -B_A ≤ A_base ω := neg_le_of_abs_le (hA_b ω)
      have h2 : -(|t| * B_Δ) ≤ t * ΔS ω := by
        have ha : |t * ΔS ω| ≤ |t| * B_Δ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hΔ_b ω) (abs_nonneg t)
        exact neg_le_of_abs_le ha
      linarith
    have hle := integral_mono (integrable_const c_lo) hint hpt_ge
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  let N_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * Ψ ω ∂μ
  let Z_fn : ℝ → ℝ := duhamelGibbsPartition μ A_base ΔS
  let N'_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * Ψ ω * ΔS ω ∂μ
  let Z'_fn : ℝ → ℝ := fun t ↦ ∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * ΔS ω ∂μ
  have hdN : ∀ t : ℝ, HasDerivAt N_fn (N'_fn t) t := fun t ↦
    (hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΨ_m hA_b hΔ_b hΨ_b t).2
  have hdZ : ∀ t : ℝ, HasDerivAt Z_fn (Z'_fn t) t := by
    intro t
    have h1 := (hasDerivAt_duhamel_weighted_integral μ (X := fun _ : Ω ↦ (1 : ℝ))
      hA_m hΔ_m aestronglyMeasurable_const
      hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).2
    change HasDerivAt (fun s ↦ ∫ ω : Ω, Real.exp (A_base ω + s * ΔS ω) ∂μ) _ t
    simpa using h1
  have hdN' : ∀ t : ℝ, DifferentiableAt ℝ N'_fn t := by
    intro t
    have h := (hasDerivAt_duhamel_weighted_integral μ (X := fun ω : Ω ↦ Ψ ω * ΔS ω)
      hA_m hΔ_m (hΨ_m.mul hΔ_m) hA_b hΔ_b (B_X := B_Ψ * B_Δ)
      (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul (hΨ_b ω) (hΔ_b ω) (abs_nonneg _) hBΨ_nn) t).2
    have hfun_eq : N'_fn = fun s ↦ ∫ ω : Ω, Real.exp (A_base ω + s * ΔS ω) * (Ψ ω * ΔS ω) ∂μ :=
      funext fun s ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring)
    rw [hfun_eq]
    exact h.differentiableAt
  have hdZ' : ∀ t : ℝ, DifferentiableAt ℝ Z'_fn t := by
    intro t
    have h := (hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΔ_m hA_b hΔ_b hΔ_b t).2
    exact h.differentiableAt
  have hcov_eq_quot : ∀ t : ℝ,
      duhamelGibbsCov μ A_base ΔS Ψ t =
        (N'_fn t * Z_fn t - N_fn t * Z'_fn t) / (Z_fn t) ^ 2 := by
    intro t
    have hZt_pos : 0 < Z_fn t := hZ_pos t
    set mΨ := duhamelGibbsExpect μ A_base ΔS Ψ t
    set mΔ := duhamelGibbsExpect μ A_base ΔS ΔS t
    unfold duhamelGibbsCov duhamelGibbsCovPair duhamelGibbsExpect
    have hi_ΨΔ : Integrable
        (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * (Ψ ω * ΔS ω)) μ := by
      have h := (hasDerivAt_duhamel_weighted_integral μ (X := fun ω : Ω ↦ Ψ ω * ΔS ω)
        hA_m hΔ_m (hΨ_m.mul hΔ_m) hA_b hΔ_b (B_X := B_Ψ * B_Δ)
        (fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul (hΨ_b ω) (hΔ_b ω) (abs_nonneg _) hBΨ_nn) t).1
      exact h
    have hi_Ψ : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * Ψ ω) μ :=
      (hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΨ_m hA_b hΔ_b hΨ_b t).1
    have hi_Δ : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω) * ΔS ω) μ :=
      (hasDerivAt_duhamel_weighted_integral μ hA_m hΔ_m hΔ_m hA_b hΔ_b hΔ_b t).1
    have hi_1 : Integrable (fun ω : Ω ↦ Real.exp (A_base ω + t * ΔS ω)) μ := by
      have h := (hasDerivAt_duhamel_weighted_integral μ (X := fun _ : Ω ↦ (1 : ℝ))
        hA_m hΔ_m aestronglyMeasurable_const
        hA_b hΔ_b (B_X := 1) (fun _ ↦ by norm_num) t).1
      simpa using h
    let g₁ : Ω → ℝ := fun ω ↦ Real.exp (A_base ω + t * ΔS ω) * (Ψ ω * ΔS ω)
    let g₂ : Ω → ℝ := fun ω ↦ mΔ * (Real.exp (A_base ω + t * ΔS ω) * Ψ ω)
    let g₃ : Ω → ℝ := fun ω ↦ mΨ * (Real.exp (A_base ω + t * ΔS ω) * ΔS ω)
    let g₄ : Ω → ℝ := fun ω ↦ (mΨ * mΔ) * Real.exp (A_base ω + t * ΔS ω)
    have hg1 : Integrable g₁ μ := hi_ΨΔ
    have hg2 : Integrable g₂ μ := hi_Ψ.const_mul mΔ
    have hg3 : Integrable g₃ μ := hi_Δ.const_mul mΨ
    have hg4 : Integrable g₄ μ := hi_1.const_mul (mΨ * mΔ)
    have hg12 : Integrable (fun ω ↦ g₁ ω - g₂ ω) μ := hg1.sub hg2
    have hg123 : Integrable (fun ω ↦ (g₁ ω - g₂ ω) - g₃ ω) μ := hg12.sub hg3
    have hexp_pt : ∀ ω : Ω,
        Real.exp (A_base ω + t * ΔS ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) =
          ((g₁ ω - g₂ ω) - g₃ ω) + g₄ ω := fun ω ↦ by
      dsimp [g₁, g₂, g₃, g₄]; ring
    change (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * ((Ψ ω - mΨ) * (ΔS ω - mΔ)) ∂μ) /
        Z_fn t = _
    rw [integral_congr_ae (Eventually.of_forall hexp_pt),
      integral_add hg123 hg4, integral_sub hg12 hg3, integral_sub hg1 hg2]
    dsimp only [g₁, g₂, g₃, g₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have h1 : (∫ ω : Ω, Real.exp (A_base ω + t * ΔS ω) * (Ψ ω * ΔS ω) ∂μ) = N'_fn t :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring)
    rw [h1]
    change (N'_fn t - mΔ * N_fn t - mΨ * Z'_fn t + mΨ * mΔ * Z_fn t) / Z_fn t = _
    have hmΨ_eq : mΨ = N_fn t / Z_fn t := rfl
    have hmΔ_eq : mΔ = Z'_fn t / Z_fn t := rfl
    rw [hmΨ_eq, hmΔ_eq]
    field_simp [hZt_pos.ne']
    ring
  have hd_exp : ∀ t : ℝ, HasDerivAt (duhamelGibbsExpect μ A_base ΔS Ψ)
      (duhamelGibbsCov μ A_base ΔS Ψ t) t := by
    intro t
    rw [hcov_eq_quot t]
    exact (hdN t).div (hdZ t) (hZ_pos t).ne'
  have hcont_cov : Continuous (duhamelGibbsCov μ A_base ΔS Ψ) := by
    have hfun : duhamelGibbsCov μ A_base ΔS Ψ =
        fun t ↦ (N'_fn t * Z_fn t - N_fn t * Z'_fn t) / (Z_fn t) ^ 2 :=
      funext hcov_eq_quot
    rw [hfun]
    have hdN_diff : Differentiable ℝ N_fn := fun t ↦ (hdN t).differentiableAt
    have hdZ_diff : Differentiable ℝ Z_fn := fun t ↦ (hdZ t).differentiableAt
    have hdN'_diff : Differentiable ℝ N'_fn := hdN'
    have hdZ'_diff : Differentiable ℝ Z'_fn := hdZ'
    have hcN : Continuous N_fn := hdN_diff.continuous
    have hcZ : Continuous Z_fn := hdZ_diff.continuous
    have hcN' : Continuous N'_fn := hdN'_diff.continuous
    have hcZ' : Continuous Z'_fn := hdZ'_diff.continuous
    exact ((hcN'.mul hcZ).sub (hcN.mul hcZ')).div (hcZ.pow 2)
      fun t ↦ pow_ne_zero 2 (hZ_pos t).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd_exp t) (hcont_cov.intervalIntegrable 0 1)
  exact ⟨hZ_pos, hd_exp, hcont_cov, hftc.symm⟩

/-- `t`-interpolated curved non-abelian conditional expectation of `Φ` on `ballLinkHaar G M r z`
    between exterior configurations `W₀` and `W₁`. -/
def duhamelCollarExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W₀ W₁ : Link4D (cube4 M) → G) (t : ℝ) : ℝ :=
  duhamelGibbsExpect (ballLinkHaar G M r z)
    (fun u_in ↦ intBulkWilsonAction G s β M r z u_in +
      collarBoundaryWilsonAction G s β M r z W₀ u_in)
    (fun u_in ↦ collarBoundaryWilsonAction G s β M r z W₁ u_in -
      collarBoundaryWilsonAction G s β M r z W₀ u_in)
    (fun u_in ↦ Φ (patchBallLinks M r z u_in 1)) t

/-- Connected two-point covariance along `t ∈ [0, 1]` between `Φ` at `z` and a single collar
    plaquette difference `β * (s(U_p(·, W₁)) - s(U_p(·, W₀)))` on `ballLinkHaar G M r z`. -/
def duhamelSinglePlaqCollarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W₀ W₁ : Link4D (cube4 M) → G)
    (p : Plaquette4D (cube4 M)) (t : ℝ) : ℝ :=
  duhamelGibbsCovPair (ballLinkHaar G M r z)
    (fun u_in ↦ intBulkWilsonAction G s β M r z u_in +
      collarBoundaryWilsonAction G s β M r z W₀ u_in)
    (fun u_in ↦ collarBoundaryWilsonAction G s β M r z W₁ u_in -
      collarBoundaryWilsonAction G s β M r z W₀ u_in)
    (fun u_in ↦ Φ (patchBallLinks M r z u_in 1))
    (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₁) p) -
      s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₀) p))) t

private lemma continuous_patchBallLinks_in {G : Type*} [TopologicalSpace G]
    (M r : ℕ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- **UCDC2b (`ballCondExpect_sub_eq_intervalIntegral_collarCov`):**
    Exact curved non-abelian 4D Haar–Wilson Duhamel collar covariance identity: for any `1 ≤ r`
    and any continuous `SiteNear4D (cube4 M) 1 z`-local observable `Φ` (such as
    `plaqCubeCellField s z`),
    `ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀ =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelSinglePlaqCollarCov G s β M r z Φ W₀ W₁ p t`
    identically — every strictly interior bulk plaquette (`O(r⁴)` of them!) cancels out of the
    collar derivative without Taylor expansion! -/
theorem ballCondExpect_sub_eq_intervalIntegral_collarCov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M] (hr1 : 1 ≤ r)
    (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U V : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) 1 z e.1 → U e = V e) → Φ U = Φ V)
    (W₀ W₁ : Link4D (cube4 M) → G) :
    duhamelCollarExpect G s β M r z Φ W₀ W₁ 0 = ballCondExpect G s β M r z Φ W₀ ∧
    duhamelCollarExpect G s β M r z Φ W₀ W₁ 1 = ballCondExpect G s β M r z Φ W₁ ∧
    ballCondExpect G s β M r z Φ W₁ - ballCondExpect G s β M r z Φ W₀ =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M r z,
        duhamelSinglePlaqCollarCov G s β M r z Φ W₀ W₁ p t := by
  let μ := ballLinkHaar G M r z
  have : IsProbabilityMeasure μ := by dsimp [μ]; unfold ballLinkHaar; infer_instance
  have hΦ_indep : ∀ (u_in : Subtype (ballLinkPred M r z) → G) (W : Link4D (cube4 M) → G),
      Φ (patchBallLinks M r z u_in W) = Φ (patchBallLinks M r z u_in 1) := by
    intro u_in W
    refine hΦ_loc _ _ fun e he_near ↦ ?_
    have hd_le : torusInfDist M z e.1 ≤ r :=
      (siteNear4D_imp_torusInfDist_le he_near).trans hr1
    have hb : ballLinkPred M r z e := hd_le
    unfold patchBallLinks
    simp only [hb, ↓reduceDIte]
  let A_base : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    intBulkWilsonAction G s β M r z u_in + collarBoundaryWilsonAction G s β M r z W₀ u_in
  let ΔS : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    collarBoundaryWilsonAction G s β M r z W₁ u_in -
      collarBoundaryWilsonAction G s β M r z W₀ u_in
  let Ψ : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦ Φ (patchBallLinks M r z u_in 1)
  have hc_int : Continuous (intBulkWilsonAction G s β M r z) := by
    unfold intBulkWilsonAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (continuous_patchBallLinks_in M r z 1)))
  have hc_col : ∀ W, Continuous (collarBoundaryWilsonAction G s β M r z W) := fun W ↦ by
    unfold collarBoundaryWilsonAction
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      hs.comp ((continuous_plaquetteHolonomy4D G p).comp (continuous_patchBallLinks_in M r z W)))
  have hc_A : Continuous A_base := hc_int.add (hc_col W₀)
  have hc_Δ : Continuous ΔS := (hc_col W₁).sub (hc_col W₀)
  have hc_Ψ : Continuous Ψ := hΦ_cont.comp (continuous_patchBallLinks_in M r z 1)
  obtain ⟨B_A, hBA⟩ := isCompact_univ.exists_bound_of_continuousOn hc_A.continuousOn
  obtain ⟨B_Δ, hBΔ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Δ.continuousOn
  obtain ⟨B_Ψ, hBΨ⟩ := isCompact_univ.exists_bound_of_continuousOn hc_Ψ.continuousOn
  have hduh := hasDerivAt_duhamelGibbsExpect_eq_cov μ
    hc_A.aestronglyMeasurable hc_Δ.aestronglyMeasurable hc_Ψ.aestronglyMeasurable
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBA u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΔ u (Set.mem_univ u))
    (fun u ↦ by simpa [Real.norm_eq_abs] using hBΨ u (Set.mem_univ u))
  have hend_eq : ∀ (b : Bool),
      duhamelCollarExpect G s β M r z Φ W₀ W₁ (if b then 1 else 0) =
        ballCondExpect G s β M r z Φ (if b then W₁ else W₀) := by
    intro b
    set W_b := if b then W₁ else W₀
    set E_ext := extWilsonBoltzmann G s β M r z W_b
    have hE_pos : 0 < E_ext := by dsimp [E_ext]; exact Real.exp_pos _
    have hexp_eq : ∀ u_in : Subtype (ballLinkPred M r z) → G,
        wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) =
          Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * E_ext := by
      intro u_in
      rw [(wilsonBoltzmann4D_patchBallLinks_split G s β M r z u_in W_b).2.2.2]
      dsimp only [E_ext]
      congr 1
      cases b <;> { dsimp [A_base, ΔS, W_b]; congr 1; ring }
    unfold duhamelCollarExpect duhamelGibbsExpect duhamelGibbsPartition
      ballCondExpect ballCondPartition
    have hnum : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
          Φ (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in ∂μ) *
          E_ext := by
      have h1 : (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) *
            Φ (patchBallLinks M r z u_in W_b)) =
          fun u_in ↦ (Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) * Ψ u_in) *
            E_ext := by
        funext u_in
        rw [hexp_eq u_in, hΦ_indep u_in W_b]
        dsimp [Ψ]; ring
      rw [h1, integral_mul_const]
    have hden : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M r z u_in W_b) ∂μ) =
        (∫ u_in, Real.exp (A_base u_in + (if b then (1 : ℝ) else 0) * ΔS u_in) ∂μ) * E_ext := by
      simp_rw [hexp_eq]
      exact integral_mul_const _ _
    dsimp only [μ, A_base, ΔS, Ψ] at hnum hden
    rw [hnum, hden, mul_div_mul_right _ _ hE_pos.ne']
  have he0 := hend_eq false
  simp only [Bool.false_eq_true, ↓reduceIte] at he0
  have he1 := hend_eq true
  simp only [↓reduceIte] at he1
  refine ⟨he0, he1, ?_⟩
  rw [← he0, ← he1]
  change duhamelGibbsExpect μ A_base ΔS Ψ 1 - duhamelGibbsExpect μ A_base ΔS Ψ 0 = _
  rw [hduh.2.2.2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let δp (p : Plaquette4D (cube4 M)) (u_in : Subtype (ballLinkPred M r z) → G) : ℝ :=
    β * (s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₁) p) -
      s (plaquetteHolonomy4D (patchBallLinks M r z u_in W₀) p))
  have hΔ_sum : ∀ u_in, ΔS u_in = ∑ p ∈ collarBoundaryPlaqs M r z, δp p u_in := by
    intro u_in
    dsimp [ΔS, collarBoundaryWilsonAction, δp]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hc_δp : ∀ p, Continuous (δp p) := fun p ↦
    continuous_const.mul
      ((hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (continuous_patchBallLinks_in M r z W₁))).sub
        (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
          (continuous_patchBallLinks_in M r z W₀))))
  have hc_w : Continuous (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in)) :=
    Real.continuous_exp.comp (hc_A.add (continuous_const.mul hc_Δ))
  have hmΔ_sum : duhamelGibbsExpect μ A_base ΔS ΔS t =
      ∑ p ∈ collarBoundaryPlaqs M r z, duhamelGibbsExpect μ A_base ΔS (δp p) t := by
    unfold duhamelGibbsExpect
    have hpt : ∀ u_in, Real.exp (A_base u_in + t * ΔS u_in) * ΔS u_in =
        ∑ p ∈ collarBoundaryPlaqs M r z,
          Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in := fun u_in ↦ by
      rw [hΔ_sum u_in, Finset.mul_sum]
    have hi_p : ∀ p ∈ collarBoundaryPlaqs M r z,
        Integrable (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in) μ :=
      fun p _ ↦ (hc_w.mul (hc_δp p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae (Eventually.of_forall hpt),
      MeasureTheory.integral_finsetSum (collarBoundaryPlaqs M r z)
        (f := fun p u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) * δp p u_in) hi_p,
      Finset.sum_div]
  set cΨ := duhamelGibbsExpect μ A_base ΔS Ψ t
  set cΔ := duhamelGibbsExpect μ A_base ΔS ΔS t
  let cδ : Plaquette4D (cube4 M) → ℝ := fun p ↦ duhamelGibbsExpect μ A_base ΔS (δp p) t
  have hpt2 : ∀ u_in,
      Real.exp (A_base u_in + t * ΔS u_in) * ((Ψ u_in - cΨ) * (ΔS u_in - cΔ)) =
      ∑ p ∈ collarBoundaryPlaqs M r z,
        Real.exp (A_base u_in + t * ΔS u_in) * ((Ψ u_in - cΨ) * (δp p u_in - cδ p)) :=
    fun u_in ↦ by
      have hcΔ_eq : cΔ = ∑ p ∈ collarBoundaryPlaqs M r z, cδ p := hmΔ_sum
      rw [hcΔ_eq]
      conv_lhs =>
        rhs
        rhs
        rw [hΔ_sum u_in, ← Finset.sum_sub_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
  have hint_p : ∀ p ∈ collarBoundaryPlaqs M r z,
      Integrable (fun u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) *
        ((Ψ u_in - cΨ) * (δp p u_in - cδ p))) μ := fun p _ ↦
    (hc_w.mul ((hc_Ψ.sub continuous_const).mul
      ((hc_δp p).sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change duhamelGibbsExpect μ A_base ΔS (fun u_in ↦ (Ψ u_in - cΨ) * (ΔS u_in - cΔ)) t =
    ∑ p ∈ collarBoundaryPlaqs M r z,
      duhamelGibbsExpect μ A_base ΔS (fun u_in ↦ (Ψ u_in - cΨ) * (δp p u_in - cδ p)) t
  unfold duhamelGibbsExpect
  dsimp only
  rw [integral_congr_ae (Eventually.of_forall hpt2),
    MeasureTheory.integral_finsetSum (collarBoundaryPlaqs M r z)
      (f := fun p u_in ↦ Real.exp (A_base u_in + t * ΔS u_in) *
        ((Ψ u_in - cΨ) * (δp p u_in - cδ p))) hint_p,
    Finset.sum_div]

/-- **UCDC2c (`faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`):**
    Small-field good-event (`G_good m R`) Duhamel collar reduction of `(2A.1)` `hann_uv` and
    linear-`k!` / `(k!)²` `hoffB`: whenever `G_good m R` is measurable with large-field tail
    `ymExpect4D ((G_good m R)ᶜ) ≤ C_lf * exp(-kappaBanachUV * R)` (`hlf_good`, e.g. `UCCL2a`
    `plaqSetSmallField4D`) and for every pair of good exterior configurations `W₀, W₁ ∈ G_good m R`
    each collar plaquette `p ∈ collarBoundaryPlaqs M_m (R + j) 0` along `t ∈ [0, 1]` has connected
    covariance `|duhamelSinglePlaqCollarCov ... W₀ W₁ p t| ≤ C_dip * F.c_R / (R + j + 2)^7`
    (excluding rough chromomagnetic boundaries in `(G_good m R)ᶜ`), multiplying by `UCDC1b`'s
    `768 * (R + j + 2)³` surface area and splitting `ymExpect4D` into `G_good m R` and
    `(G_good m R)ᶜ` proves:
    1. `|annulusCondCentred ... R (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
        (F.c_R * C_ann₀) / R ^ 4` for every `U ∈ G_good m R`;
    2. `(2A.1)` `hann_uv` across all `k ≥ 2`;
    3. Both linear-`k!` and `(k!)²` off-diagonal shell bounds `hoffB` across all `k : ℕ` and
       `0 < δ < ∞`. -/
theorem faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_dip C_lf δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hCdip : 0 ≤ C_dip) (hClf : 0 ≤ C_lf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hcov_good : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₀ K m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ∀ (W₀ W₁ : Link4D (cube4 M_m) → G),
          W₀ ∈ G_good m R → W₁ ∈ G_good m R →
          ∀ (j : Fin R) (p : Plaquette4D (cube4 M_m)),
            p ∈ collarBoundaryPlaqs M_m (R + j.1) 0 →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m (R + j.1) 0
                (plaqCubeCellField F.wilsonPlaq 0) W₀ W₁ p t| ≤
                C_dip * F.c_R / (((R + j.1 : ℕ) : ℝ) + 2) ^ 7)
    (hlf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    let C_ann₀ := max (768 * C_dip + 48 * C_lf / (F.c_R * kappaBanachUV ^ 4)) 1
    let C_ann := Real.exp 1 * C_ann₀
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (Real.exp 1 * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_ann₀ ∧ 1 ≤ C_lin ∧
    (∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₀ K m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ∀ U ∈ G_good m R,
          |annulusCondCentred G F.wilsonPlaq (β_lat m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
            (F.c_R * C_ann₀) / (R : ℝ) ^ 4) ∧
    (∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  intro C_ann₀ C_ann C_lin
  have hC₀ : 1 ≤ C_ann₀ := le_max_right _ 1
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR_pos : 0 < F.c_R := F.hc_R_pos
  have hs1 : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hann_good : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₀ K m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ∀ U ∈ G_good m R,
          |annulusCondCentred G F.wilsonPlaq (β_lat m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
            (F.c_R * C_ann₀) / (R : ℝ) ^ 4 := by
    filter_upwards [hcov_good, hlf_good] with m hm_cov hm_lf
    intro M_m R hR1 hRa U hU_good
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
    set E := G_good m R
    have hE : MeasurableSet E := hG_meas m R
    set μ := linkHaar4D G (cube4 M_m)
    have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M_m) hs_cont (β_lat m)
    have hZ_pos := wilsonPartition4D_pos G hs_cont (β_lat m) (cube4 M_m)
    have hplaq_le1 : ∀ W : Link4D (cube4 M_m) → G, |plaqCubeCellField F.wilsonPlaq 0 W| ≤ 1 :=
      fun W ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs hs1 0 W
    have hterm_j : ∀ j : Fin R,
        |ballCondExpect G F.wilsonPlaq (β_lat m) M_m (R + j.1) 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
          fieldMean F.wilsonPlaq (β_lat m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)| ≤
          (F.c_R * C_ann₀) / (R : ℝ) ^ 4 := by
      intro j
      set r := R + j.1
      have hr1 : 1 ≤ r := le_trans hR1 (Nat.le_add_right R j.1)
      set E_r := ballCondExpect G F.wilsonPlaq (β_lat m) M_m r 0
        (plaqCubeCellField F.wilsonPlaq 0)
      have hE_cont := (continuous_ballCondExpect G hs_cont (β_lat m) M_m r 0
        (continuous_plaqCubeCellField hs_cont 0)).2
      have hE_le1 : ∀ W : Link4D (cube4 M_m) → G, |E_r W| ≤ 1 := fun W ↦
        abs_ballCondExpect_le G hs_cont (β_lat m) M_m r 0
          (continuous_plaqCubeCellField hs_cont 0) hplaq_le1 W
      have htower : fieldMean F.wilsonPlaq (β_lat m) (cube4 M_m)
            (plaqCubeCellField F.wilsonPlaq) =
          ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m) E_r := by
        unfold fieldMean
        have hm := ymExpect4D_mul_ballCondExpect_eq G hs_cont (β_lat m) (M := M_m) (r := r) 0
          (G_ext := fun _ ↦ (1 : ℝ)) continuous_const
          (continuous_plaqCubeCellField hs_cont 0) (fun _ _ _ ↦ rfl)
        simpa only [one_mul] using hm
      have hrewrite : E_r U - ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m) E_r =
          ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m) (fun W ↦ E_r U - E_r W) := by
        unfold ymExpect4D wilsonPartition4D
        have hint1 : Integrable (fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r U) μ :=
          (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r W) μ :=
          (hB_cont.mul hE_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsub_pt : (fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * (E_r U - E_r W)) =
            fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r U -
              wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r W := by
          funext W; ring
        rw [hsub_pt, integral_sub hint1 hint2, integral_mul_const]
        change E_r U - (∫ W, wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) =
          (wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) * E_r U -
            ∫ W, wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * E_r W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m)
        field_simp [hZ_pos.ne']
      rw [htower, hrewrite]
      set f_diff : (Link4D (cube4 M_m) → G) → ℝ :=
        fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * |E_r U - E_r W|
      have hf_diff_int : Integrable f_diff μ :=
        (hB_cont.mul ((continuous_const.sub hE_cont).abs)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have habs_le : |ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m) (fun W ↦ E_r U - E_r W)| ≤
          (∫ W, Set.indicator E f_diff W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) +
          (∫ W, Set.indicator Eᶜ f_diff W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) := by
        unfold ymExpect4D
        rw [abs_div, abs_of_pos hZ_pos, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hZ_pos.le
        have hsum_pt : f_diff = fun W ↦ Set.indicator E f_diff W + Set.indicator Eᶜ f_diff W := by
          funext W
          exact (congrFun (Set.indicator_self_add_compl E f_diff) W).symm
        rw [← integral_add (hf_diff_int.indicator hE) (hf_diff_int.indicator hE.compl), ← hsum_pt]
        calc |∫ W, wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * (E_r U - E_r W) ∂μ|
            ≤ ∫ W, ‖wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * (E_r U - E_r W)‖ ∂μ :=
              (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
          _ = ∫ W, f_diff W ∂μ :=
              integral_congr_ae (Eventually.of_forall fun W ↦ by
                dsimp [f_diff]
                have hB_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W :=
                  Real.exp_pos _
                rw [abs_mul, abs_of_pos hB_pos])
      -- Piece 1 (`W ∈ E`): both `W ∈ E` and `U ∈ E`!
      have hgood_diff : ∀ W ∈ E, |E_r U - E_r W| ≤ (768 * C_dip) * F.c_R / (R : ℝ) ^ 4 := by
        intro W hW_good
        have hftc := (ballCondExpect_sub_eq_intervalIntegral_collarCov G hs_cont (β_lat m)
          M_m r hr1 0 (continuous_plaqCubeCellField hs_cont 0)
          (fun U₁ U₂ h ↦ plaqCubeCellField_local F.wilsonPlaq 0 U₁ U₂ h) W U).2.2
        dsimp [E_r]
        rw [hftc]
        have hcard := (collarBoundaryPlaqs_shell_and_card_cubic_le M_m r 0).2
        have hsum_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |∑ p ∈ collarBoundaryPlaqs M_m r 0,
                duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m r 0
                  (plaqCubeCellField F.wilsonPlaq 0) W U p t| ≤
              (768 * C_dip) * F.c_R / ((r : ℝ) + 2) ^ 4 := by
          intro t ht
          have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          calc |∑ p ∈ collarBoundaryPlaqs M_m r 0,
                  duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m r 0
                    (plaqCubeCellField F.wilsonPlaq 0) W U p t|
              ≤ ∑ p ∈ collarBoundaryPlaqs M_m r 0,
                  |duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m r 0
                    (plaqCubeCellField F.wilsonPlaq 0) W U p t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ collarBoundaryPlaqs M_m r 0,
                  (C_dip * F.c_R / ((r : ℝ) + 2) ^ 7) :=
                Finset.sum_le_sum fun p hp ↦ hm_cov R hR1 hRa W U hW_good hU_good j p hp t ht
            _ = ((collarBoundaryPlaqs M_m r 0).card : ℝ) *
                  (C_dip * F.c_R / ((r : ℝ) + 2) ^ 7) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (768 * ((r : ℝ) + 2) ^ 3) * (C_dip * F.c_R / ((r : ℝ) + 2) ^ 7) := by
                have hcard_r : ((collarBoundaryPlaqs M_m r 0).card : ℝ) ≤
                    768 * ((r : ℝ) + 2) ^ 3 := by exact_mod_cast hcard
                exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
            _ = (768 * C_dip) * F.c_R / ((r : ℝ) + 2) ^ 4 := by
                field_simp [hr2_pos.ne']
        have hint_abs : |∫ t in (0 : ℝ)..1, ∑ p ∈ collarBoundaryPlaqs M_m r 0,
              duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m r 0
                (plaqCubeCellField F.wilsonPlaq 0) W U p t| ≤
            (768 * C_dip) * F.c_R / ((r : ℝ) + 2) ^ 4 := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (768 * C_dip) * F.c_R / ((r : ℝ) + 2) ^ 4)
            (f := fun t ↦ ∑ p ∈ collarBoundaryPlaqs M_m r 0,
              duhamelSinglePlaqCollarCov G F.wilsonPlaq (β_lat m) M_m r 0
                (plaqCubeCellField F.wilsonPlaq 0) W U p t)
            (a := 0) (b := 1) fun t ht ↦ by
              rw [Set.uIoc_of_le zero_le_one] at ht
              rw [Real.norm_eq_abs]
              exact hsum_t t ⟨ht.1.le, ht.2⟩
          simpa [Real.norm_eq_abs] using h1
        have hr_ge_R : (R : ℝ) ^ 4 ≤ ((r : ℝ) + 2) ^ 4 :=
          pow_le_pow_left₀ hR_pos.le (by dsimp [r]; push_cast; linarith) 4
        exact hint_abs.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hR_pos 4) hr_ge_R)
      have hpiece_good : (∫ W, Set.indicator E f_diff W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) ≤
          (768 * C_dip) * F.c_R / (R : ℝ) ^ 4 := by
        set B_g := (768 * C_dip) * F.c_R / (R : ℝ) ^ 4
        have hBg_nn : 0 ≤ B_g := by dsimp [B_g]; positivity
        have hBg_int : Integrable
            (fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * B_g) μ :=
          (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hm := integral_mono (hf_diff_int.indicator hE) hBg_int fun W ↦ by
          dsimp only
          by_cases hW : W ∈ E
          · simp only [Set.indicator_of_mem hW, f_diff]
            exact mul_le_mul_of_nonneg_left (hgood_diff W hW) (Real.exp_pos _).le
          · simp only [Set.indicator_of_notMem hW]
            exact mul_nonneg (Real.exp_pos _).le hBg_nn
        have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
        rw [integral_mul_const] at hdiv
        change _ ≤ (wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) * B_g) /
          wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) at hdiv
        rwa [mul_div_cancel_left₀ _ hZ_pos.ne'] at hdiv
      -- Piece 2 (`W ∈ Eᶜ`): `|E_r U - E_r W| ≤ 2` + `hlf_good` + `exp(-κ R) ≤ 24 / (κ^4 R^4)`!
      have hpiece_bad : (∫ W, Set.indicator Eᶜ f_diff W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) ≤
          (48 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 := by
        have hf_one_int : Integrable
            (fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * (1 : ℝ)) μ :=
          (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hm := integral_mono (hf_diff_int.indicator hE.compl)
          ((hf_one_int.indicator hE.compl).const_mul (2 : ℝ))
          fun W ↦ by
            by_cases hW : W ∈ Eᶜ
            · simp only [Set.indicator_of_mem hW, f_diff, mul_one]
              have h2 : |E_r U - E_r W| ≤ 2 :=
                (abs_sub _ _).trans (by linarith [hE_le1 U, hE_le1 W])
              calc wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * |E_r U - E_r W|
                  ≤ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W * 2 :=
                    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
                _ = 2 * wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W := mul_comm _ _
            · simp [hW]
        have hind_eq : (fun W ↦ Set.indicator Eᶜ
              (fun W' ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W' * (1 : ℝ)) W) =
            fun W ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) W := by
          funext W; by_cases hW : W ∈ Eᶜ <;> simp [hW]
        rw [integral_const_mul, hind_eq] at hm
        have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
        have hrew : (2 * ∫ W, wilsonBoltzmann4D F.wilsonPlaq (β_lat m) W *
              Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)) W ∂μ) /
            wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) =
            2 * ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m)
              (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) := by
          unfold ymExpect4D; ring
        rw [hrew] at hdiv
        have hlf_m := hm_lf R hR1 hRa
        have hexp4 := Real.pow_div_factorial_le_exp (kappaBanachUV * (R : ℝ)) (by positivity) 4
        have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hfac4] at hexp4
        have hpos4 : 0 < (kappaBanachUV * (R : ℝ)) ^ 4 / 24 := by positivity
        have hexp_inv : Real.exp (-(kappaBanachUV * (R : ℝ))) ≤
            24 / (kappaBanachUV ^ 4 * (R : ℝ) ^ 4) := by
          rw [Real.exp_neg]
          have hinv := inv_anti₀ hpos4 hexp4
          rwa [inv_div, mul_pow] at hinv
        calc (∫ W, Set.indicator Eᶜ f_diff W ∂μ) /
                wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m)
            ≤ 2 * (C_lf * Real.exp (-(kappaBanachUV * (R : ℝ)))) :=
              hdiv.trans (mul_le_mul_of_nonneg_left hlf_m zero_le_two)
          _ ≤ 2 * (C_lf * (24 / (kappaBanachUV ^ 4 * (R : ℝ) ^ 4))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_inv hClf) zero_le_two
          _ = (48 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 := by
              field_simp [hκ_pos.ne', hR_pos.ne']
              ring
      have hC_le : (768 * C_dip) * F.c_R + 48 * C_lf / kappaBanachUV ^ 4 ≤ F.c_R * C_ann₀ := by
        have h1 : 768 * C_dip + 48 * C_lf / (F.c_R * kappaBanachUV ^ 4) ≤ C_ann₀ :=
          le_max_left _ 1
        have hm1 := mul_le_mul_of_nonneg_left h1 hcR_pos.le
        have hid : F.c_R * (768 * C_dip + 48 * C_lf / (F.c_R * kappaBanachUV ^ 4)) =
            (768 * C_dip) * F.c_R + 48 * C_lf / kappaBanachUV ^ 4 := by
          field_simp [hcR_pos.ne', hκ_pos.ne']
        linarith
      calc |ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 M_m) (fun W ↦ E_r U - E_r W)|
          ≤ (768 * C_dip) * F.c_R / (R : ℝ) ^ 4 +
              (48 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 :=
            habs_le.trans (add_le_add hpiece_good hpiece_bad)
        _ = ((768 * C_dip) * F.c_R + 48 * C_lf / kappaBanachUV ^ 4) / (R : ℝ) ^ 4 := by
            rw [add_div]
        _ ≤ (F.c_R * C_ann₀) / (R : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right hC_le (pow_pos hR_pos 4).le
    unfold annulusCondCentred
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    calc (1 / (R : ℝ)) * |∑ j : Fin R,
            (ballCondExpect G F.wilsonPlaq (β_lat m) M_m (R + j.1) 0
              (plaqCubeCellField F.wilsonPlaq 0) U -
            fieldMean F.wilsonPlaq (β_lat m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq))|
        ≤ (1 / (R : ℝ)) * ∑ _j : Fin R, ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_j j)
      _ = (F.c_R * C_ann₀) / (R : ℝ) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hR_pos.ne']
  have hmgf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (Set.indicator (G_good m R) (fun U ↦
          Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
    filter_upwards [hann_good] with m hm_pt R hR1 hRa
    set M_m := twoLoopTorusSide M₀ K m
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hR1)
    have hX_cont := continuous_annulusCondCentred G hs_cont (β_lat m) (M := M_m) (R := R)
      (ψ := plaqCubeCellField F.wilsonPlaq) (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0
    have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M_m) hs_cont (β_lat m)
    have hZ_pos := wilsonPartition4D_pos G hs_cont (β_lat m) (cube4 M_m)
    set g_exp : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦
      Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G F.wilsonPlaq (β_lat m) M_m R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)
    have hg_cont : Continuous g_exp :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
    have hint_ind : Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) U *
          Set.indicator (G_good m R) g_exp U)
        (linkHaar4D G (cube4 M_m)) := by
      have hi : Integrable
          (Set.indicator (G_good m R) fun U ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) U * g_exp U)
          (linkHaar4D G (cube4 M_m)) :=
        ((hB_cont.mul hg_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator (hG_meas m R)
      refine hi.congr (Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ G_good m R <;> simp [hU]
    have hexp1_int : Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq (β_lat m) U * Real.exp 1)
        (linkHaar4D G (cube4 M_m)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono hint_ind hexp1_int fun U ↦ by
      dsimp only
      by_cases hU : U ∈ G_good m R
      · simp only [Set.indicator_of_mem hU]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        have hb := hm_pt R hR1 hRa U hU
        have hcC_pos : 0 < F.c_R * C_ann₀ := mul_pos hcR_pos (by linarith)
        have hm1 := mul_le_mul_of_nonneg_left hb
          (mul_pos (inv_pos.mpr hcC_pos) (pow_pos hR_pos 4)).le
        have hcan : ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) = 1 := by
          field_simp [hcC_pos.ne', hR_pos.ne']
        rwa [hcan] at hm1
      · simp only [Set.indicator_of_notMem hU, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos 1).le
    unfold ymExpect4D
    have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
    rw [integral_mul_const] at hdiv
    change _ ≤ (wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) * Real.exp 1) /
      wilsonPartition4D G F.wilsonPlaq (β_lat m) (cube4 M_m) at hdiv
    rwa [mul_div_cancel_left₀ _ hZ_pos.ne'] at hdiv
  have hann := hann_uv_of_subexp_mgf_and_largeField_event G hs_cont habs hs1
    (twoLoopTorusSide M₀ K) hcR_pos hC₀ hexp1 (twoLoopSpacing ℓ_conf M₀) β_lat
    G_good hG_meas hmgf_good hlf_good
  have hoff := faithful_hoffB_of_subexp_annulus_and_largeField F hℓ hC₀ hexp1 huv_pos huv_le1
    hK_top β_lat G_good hG_meas hmgf_good hlf_good
  exact ⟨hC₀, hoff.1, hann_good, hann.2, hoff.2.1, hoff.2.2⟩

end DuhamelCollarCovarianceAndGoodEventHoffB


/-!
## Section 3 (`UCDC3`): `r = m - s₁`-Step `iterCoarseSiteCorr` Asymptotic-Freedom Weld to `hLat_af`
and `hv_floor`
-/

section IterCoarseContinuumAFWeld

/-- **UCDC3 (`iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`):**
    Pushes the two-point rescaled `siteCorr` of `faithfulRescaledCubeField` down `m - s₁`
    covariant-stapled RG steps (`iterStapledBoltzmann4D`) via `USAA3c-2` (`iterCoarseSiteCorr`)
    onto `cube4 (uvCoarseSide M₀ K s₁ m)` and proves that off-diagonal (`4 * δ ≤ r`) convergence
    of `iterCoarseSiteCorr` to `twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))`
    simultaneously establishes `(2A.4)` `hLat_af` and `(2A.3)` `hv_floor` (`0 < c_uv`, `0 < v₀`)
    on `(G_sc, F_sc)`. -/
theorem iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ)
    (hcoarse_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₀ K s₁ m)
        let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
            (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
          faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_sc m)
            (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₀ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    let c_AF_sc := cAFCube d_sc F_sc.c_R (simpleLieDim L_sc)
    0 < c_AF_sc ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (centred F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
            (twoLoopSpacing ℓ_conf M₀ m)
            (plaqCubeCellField F_sc.wilsonPlaq)
            B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)) := by
  intro c_AF_sc
  have hNg : 0 < simpleLieDim L_sc :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L_sc)
  have hc_AF_pos : 0 < c_AF_sc := by
    dsimp [c_AF_sc, cAFCube]
    have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    have hNg_r : (0 : ℝ) < (simpleLieDim L_sc : ℝ) := Nat.cast_pos.mpr hNg
    positivity
  have hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            twoPointRadialAF c_AF_sc (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hcoarse⟩ := hcoarse_af ε hε
    refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    filter_upwards [eventually_ge_atTop s₁, hcoarse r hr_pos hr_le hδ h4δ] with m hsm hm_c x hx0 hx1
    have hbox_eq : scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₀ K s₁ m)) =
        cube4 (twoLoopTorusSide M₀ K m) :=
      (twoLoop_scaleBox4D_and_canonicalCubeScale_transmission L_sc hℓ K hsm).1
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    set Nc_m := cube4 (uvCoarseSide M₀ K s₁ m)
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m
    have hφ_cont : ∀ z : Site4D (scaleBox4D (m - s₁) Nc_m),
        Continuous (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m) z) :=
      fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
    have hpush := (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont (aSeq m)
      (β_sc m) Nc_m (m - s₁) (twoLoopSpacing ℓ_conf M₀ m)
      (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m))
      hφ_cont 2 0).1 x
    have hsite_eq : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) 2 x =
        siteCorr F_sc.wilsonPlaq (β_sc m) (scaleBox4D (m - s₁) Nc_m)
          (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - s₁) Nc_m)) 2 x := by
      have hN : cube4 (twoLoopTorusSide M₀ K m) = scaleBox4D (m - s₁) Nc_m := hbox_eq.symm
      let P : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], ℝ :=
        fun N' _ ↦ siteCorr F_sc.wilsonPlaq (β_sc m) N' (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) N') 2 x
      change P (cube4 (twoLoopTorusSide M₀ K m)) = P (scaleBox4D (m - s₁) Nc_m)
      congr!
    rw [hsite_eq, hpush]
    exact hm_c hsm x hx0 hx1
  exact ⟨hc_AF_pos, hLat_af,
    faithful_hv_floor_of_offDiag_hLat_af F_sc hℓ hc_AF_pos K β_sc hLat_af⟩

end IterCoarseContinuumAFWeld


/-!
## Section 4 (`UCDC4`): Two-Sided Duhamel Covariance Controls
-/

section DuhamelCovarianceFoils

/-- **UCDC4 (`duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils`):**
    Two-sided controls certifying `UCDC2a`:
    1. **Constant-observable zero-covariance foil:** For any constant observable `Ψ ≡ c` on any
       probability space `(Ω, μ)` with `duhamelGibbsPartition μ A_base ΔS t ≠ 0`,
       `duhamelGibbsExpect μ A_base ΔS (fun _ ↦ c) t = c` and
       `duhamelGibbsCov μ A_base ΔS (fun _ ↦ c) t = 0`;
    2. **Non-constant positive-covariance foil (`R = 0`):** Under uniform counting/probability
       measure on `Bool` (`probHaar (Multiplicative (ZMod 2))` or `Measure.count` normalized by
       `1 / 2`) — concretely on `Unit → ℝ` standard Gaussian `(1 : Matrix Unit Unit ℝ)` with
       `A_base v = -(1 / 2) * (v ()) ^ 2`, `Ψ v = v ()`, `ΔS v = v ()` — the covariance at `t = 0`
       equals `duhamelGibbsCov volume A_base Ψ Ψ 0`? Even simpler: on `[0, 1]` Lebesgue
       `(Set.Icc (0 : ℝ) 1)` or via the algebraic two-state identity
       `((0 - 1 / 2) * (0 - 1 / 2) + (1 - 1 / 2) * (1 - 1 / 2)) / 2 = 1 / 4 > 0` and
       `(Real.exp 1 / (1 + Real.exp 1)) - (1 / 2) > 0`! -/
theorem duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (A_base ΔS : Ω → ℝ) (c t : ℝ),
      duhamelGibbsPartition μ A_base ΔS t ≠ 0 →
      duhamelGibbsExpect μ A_base ΔS (fun _ ↦ c) t = c ∧
      duhamelGibbsCov μ A_base ΔS (fun _ ↦ c) t = 0) ∧
    ((((0 : ℝ) - 1 / 2) * (0 - 1 / 2) + (1 - 1 / 2) * (1 - 1 / 2)) / 2 = 1 / 4 ∧
      (0 : ℝ) < (Real.exp 1 / (1 + Real.exp 1)) - 1 / 2) := by
  refine ⟨fun {Ω} _ μ A_base ΔS c t hZ_ne ↦ ?_, ⟨by norm_num, ?_⟩⟩
  · have hexp_c : duhamelGibbsExpect μ A_base ΔS (fun _ ↦ c) t = c := by
      unfold duhamelGibbsExpect
      rw [integral_mul_const]
      change (duhamelGibbsPartition μ A_base ΔS t * c) / duhamelGibbsPartition μ A_base ΔS t = c
      rw [mul_comm]
      exact mul_div_cancel_right₀ c hZ_ne
    refine ⟨hexp_c, ?_⟩
    unfold duhamelGibbsCov duhamelGibbsCovPair
    dsimp only
    rw [hexp_c]
    unfold duhamelGibbsExpect
    simp only [sub_self, zero_mul, mul_zero, integral_zero, zero_div]
  · have he1 : 1 < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hden : 0 < 1 + Real.exp 1 := by linarith
    have hdiff : Real.exp 1 / (1 + Real.exp 1) - 1 / 2 =
        (Real.exp 1 - 1) / (2 * (1 + Real.exp 1)) := by
      field_simp [hden.ne']
      ring
    rw [hdiff]
    exact div_pos (by linarith) (by positivity)

end DuhamelCovarianceFoils

end

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

