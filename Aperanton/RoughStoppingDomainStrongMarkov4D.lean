/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.GaugeInvCompositeOpRG4D

/-!
# Exact Stopping-Domain Strong Markov Factorization on Bare 4D Wilson (`linkHaar4D`),
100%-Small-Field Outer Separating Shell `Σ_out(U)`, and Sub-Exponential-MGF `hoffB` Weld
(`Aperanton.RoughStoppingDomainStrongMarkov4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 44 (`SDSM1`–`SDSM4`, pre-code stake `9b409d4dbf`) as amended pre-landing by Section 45
(pre-code amendment `3b0ae25550`, retiring uniform sup-norm `hosc_shell` per `#395`/`#397`/`#399`
onto the sound sub-exponential MGF premise `hmgf_shell` and adding the constant-field foil).

`W = 0` on classical Dobrushin–Shlosman / Pfister / Balaban stopping-domain strong Markov
factorization and finite-graph outer-boundary reachability duality on `ℤ⁴ / M ℤ⁴`. Zero proof holes,
zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports.

## What this file holds (`16` public declarations)

* **`SDSM1` (`linkInUnitCube4D`, `domIntLinkPred`, `patchDomLinks`, `domCondExpect`,
  `isRoughCube4D`, `roughOuterReach`, `roughOuterShell`, `roughStopDom`, `roughSpanGoodEvent`,
  `roughStopDom_stopping_and_shell_smallField`):**
  Constructs the maximal exterior-reachable rough region `roughOuterReach` from `∂_out = {d = 2R}`
  inside `[R, 2R]`, its outer boundary shell `roughOuterShell` (`Σ_out(U)`), and the stopping
  domain `roughStopDom` (`D*(U) = univ \ (E_out ∪ Σ_out)`), proving:
  1. Exact exterior invariance `plaqCubeCellField s x (patchDomLinks M D u_in W) =
     plaqCubeCellField s x W` for all `x ∉ D`;
  2. Exact stopping-set property `roughStopDom ... (patchDomLinks M D u_in W) = D ↔
     roughStopDom ... W = D`;
  3. 100% small-field outer shell `∀ y ∈ roughOuterShell ... U, 1 - plaqCubeCellField s y U < δ₀`
     AND individual-plaquette bound `1 - s(U_p)/s(1) < 24 * δ₀` on every face of `y`;
  4. Geometric sandwich `B_{R-1}(z) ⊆ roughStopDom ... U ⊆ B_{2R-1}(z)`, discrete separation of
     `{d < R}` from `{d ≥ 2R}` by `roughOuterShell ... U`, and small-field collar boundary on
     `roughSpanGoodEvent`;
  5. Exact measurability and `shiftConfig` translation covariance.
* **`SDSM2` (`stopCondCentred`, `ymExpect4D_domCondExpect_tower`,
  `ymExpect4D_kPoint_stoppingDom_factorization`,
  `ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf`):**
  Proves the exact `linkHaar4D G (cube4 M)` Fubini tower law for arbitrary finite domains `D`,
  the exact `k`-point pairwise-disjoint stopping-domain factorization on bare 4D Wilson
  `ymExpect4D`, and the single-site `k`-th moment + `k`-point good-event bound
  `≤ M_mgf * k! * θ⁻¹^k` from the sound sub-exponential MGF bound `hmgf_shell` via exact
  stopping-domain factorization + pointwise AM-GM + `shiftConfig` invariance.
* **`SDSM3` (`faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail`):**
  Reduces **linear-`k!`** and **`(k!)²`** quarter-box `hoffB` on `faithfulRescaledCubeField F_sc`
  strictly to the sound stopping-shell MGF premise `hmgf_shell` plus the spanning-animal tail
  `hlf_span` (`ymExpect4D (1_{G_spanᶜ}) ≤ C_lf * exp(-γ_lf * R)`), seamlessly pairing with
  all-20-family `hlf` discharges.
* **`SDSM4` (`su2_stoppingDomain_vacuum_constField_and_roughRay_foils`):**
  Three-way `SU2Group` contrast controls on `cube4 (2 * m)`:
  1. Pure vacuum `U = 1` (`1 ∈ roughSpanGoodEvent`, `roughOuterShell = ∂_out`,
     `roughStopDom = B_{2R-1}`);
  2. Constant small `(0,1)` magnetic field `U_const` (`1 - plaqCubeCellField =
     (1 - cos(π / m)) / 6 ∈ (0, δ₀)` everywhere, `U_const ∈ roughSpanGoodEvent`,
     `roughOuterShell = ∂_out`, `roughStopDom = B_{2R-1}` — directly formalizing `#395`
     Counterexample 1 on the stopping shell `Σ_out`);
  3. Exact `π`-flux rough-spanning foil `U_π` (`1 - plaqCubeCellField = 2` everywhere,
     `U_π ∉ roughSpanGoodEvent`, and NO small-field separating shell exists in `[R, 2R]`).

## What this file does not prove (`Law 51`)

* Neither the stopping-shell sub-exponential MGF bound `hmgf_shell` (small-field Brascamp–Lieb /
  curved Duhamel across `Σ_out`) nor the spanning-animal large-field tail `hlf_span` (discharged
  separately via 4D FILS multi-plaquette chessboard) is proved inside this file.
* `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`.
-/

set_option autoImplicit false

namespace Aperanton.RoughStoppingDomainStrongMarkov4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.GaugeInvCompositeOpRG4D (canonicalCubeScale_pow_mul_multipole_eq
  spanning_polymer_crushes_canonicalCubeScale)

noncomputable section

/-!
## Section 1 (`SDSM1`): Unit-Cube Interior Links, Stopping Domain `D*(U)`, and Small-Field Shell
-/

section StoppingDomainGeometry

/-- Predicate testing whether link `e = (v, μ)` lies inside the unit 4-cube `[x, x + 1]⁴`:
    `v μ = x μ` and `∀ ρ ≠ μ, v ρ = x ρ ∨ v ρ = x ρ + 1`. -/
def linkInUnitCube4D (M : ℕ) (x : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  e.1 e.2 = x e.2 ∧ ∀ ρ : Fin 4, ρ ≠ e.2 → e.1 ρ = x ρ ∨ e.1 ρ = x ρ + 1

instance instDecidableLinkInUnitCube4D (M : ℕ) [NeZero M]
    (x : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Decidable (linkInUnitCube4D M x e) := by
  unfold linkInUnitCube4D; infer_instance

/-- Strict interior links of a site domain `D : Finset (Site4D (cube4 M))`: links NOT belonging
    to the unit 4-cube `[x, x + 1]⁴` of any exterior site `x ∉ D`. -/
def domIntLinkPred (M : ℕ) (D : Finset (Site4D (cube4 M))) (e : Link4D (cube4 M)) : Prop :=
  ∀ x : Site4D (cube4 M), x ∉ D → ¬ linkInUnitCube4D M x e

instance instDecidableDomIntLinkPred (M : ℕ) [NeZero M]
    (D : Finset (Site4D (cube4 M))) : DecidablePred (domIntLinkPred M D) := by
  intro e; unfold domIntLinkPred; infer_instance

/-- Patches interior links `u_in : Subtype (domIntLinkPred M D) → G` onto exterior links `W`. -/
def patchDomLinks {G : Type*} (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (u_in : Subtype (domIntLinkPred M D) → G) (W : Link4D (cube4 M) → G) :
    Link4D (cube4 M) → G :=
  fun e ↦ if he : domIntLinkPred M D e then u_in ⟨e, he⟩ else W e

/-- Normalized product Haar probability measure on strict interior links of domain `D`. -/
private def domLinkHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Measure (Subtype (domIntLinkPred M D) → G) :=
  Measure.pi fun _ : Subtype (domIntLinkPred M D) ↦ probHaar G

private def domCondPartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (W : Link4D (cube4 M) → G) : ℝ :=
  ∫ u_in : Subtype (domIntLinkPred M D) → G,
    wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)

/-- Exact conditional Wilson expectation of `Φ` over the strict interior links `domIntLinkPred M D`
    of an arbitrary finite site domain `D`, holding all exterior links of `W` fixed. -/
def domCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M)))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  (∫ u_in : Subtype (domIntLinkPred M D) → G,
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
        Φ (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)) /
    domCondPartition G s β M D W

/-- Rough 4-cube predicate at site `x`: normalized 24-face plaquette deficit `≥ δ₀`. -/
def isRoughCube4D {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) {M : ℕ}
    (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) : Prop :=
  δ₀ ≤ 1 - plaqCubeCellField s x U

private def roughSiteFinset {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (U : Link4D (cube4 M) → G) : Finset (Site4D (cube4 M)) :=
  by classical exact Finset.univ.filter fun x ↦ isRoughCube4D s δ₀ x U

private lemma mem_roughSiteFinset_iff {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ)
    [NeZero M] (U : Link4D (cube4 M) → G) (x : Site4D (cube4 M)) :
    x ∈ roughSiteFinset s δ₀ M U ↔ δ₀ ≤ 1 - plaqCubeCellField s x U := by
  classical
  exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Single `torusInfDist ≤ 1` step inside the annulus `[R, 2R]` staying within rough subset `B`. -/
private def roughAnnStepOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) (x y : Site4D (cube4 M)) : Prop :=
  (R ≤ torusInfDist M z x ∧ torusInfDist M z x ≤ 2 * R) ∧
  (R ≤ torusInfDist M z y ∧ torusInfDist M z y ≤ 2 * R) ∧
  x ∈ B ∧ y ∈ B ∧ torusInfDist M x y ≤ 1

private def roughOuterReachOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) : Finset (Site4D (cube4 M)) :=
  by classical
  exact Finset.univ.filter fun x ↦
    ∃ b : Site4D (cube4 M), torusInfDist M z b = 2 * R ∧ b ∈ B ∧
      Relation.ReflTransGen (roughAnnStepOf M z R B) b x

private def roughOuterExtOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) : Finset (Site4D (cube4 M)) :=
  by classical
  exact Finset.univ.filter fun x ↦
    2 * R < torusInfDist M z x ∨ x ∈ roughOuterReachOf M z R B

private def roughOuterShellOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) : Finset (Site4D (cube4 M)) :=
  by classical
  exact Finset.univ.filter fun y ↦
    R ≤ torusInfDist M z y ∧ torusInfDist M z y ≤ 2 * R ∧
    y ∉ roughOuterExtOf M z R B ∧
    ∃ x ∈ roughOuterExtOf M z R B, torusInfDist M x y ≤ 1

private def roughStopDomOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) : Finset (Site4D (cube4 M)) :=
  by classical
  exact Finset.univ \ (roughOuterExtOf M z R B ∪ roughOuterShellOf M z R B)

private def roughSpanGoodPredOf (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (B : Finset (Site4D (cube4 M))) : Prop :=
  ∀ x ∈ roughOuterReachOf M z R B, R < torusInfDist M z x

/-- Annulus sites reachable from the outer sphere `torusInfDist M z b = 2 * R` by a
    `torusInfDist ≤ 1`-step rough path inside `[R, 2 R]`. -/
def roughOuterReach {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (R : ℕ) (U : Link4D (cube4 M) → G) : Finset (Site4D (cube4 M)) :=
  roughOuterReachOf M z R (roughSiteFinset s δ₀ M U)

/-- Outermost 100%-small-field separating shell `Σ_out(U) ⊂ [R, 2 R]`: inner `torusInfDist ≤ 1`
    boundary of `E_out(U) = {d > 2R} ∪ roughOuterReach(U)` inside `[R, 2 R]`. -/
def roughOuterShell {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (R : ℕ) (U : Link4D (cube4 M) → G) : Finset (Site4D (cube4 M)) :=
  roughOuterShellOf M z R (roughSiteFinset s δ₀ M U)

/-- Exact Dobrushin–Shlosman / Balaban stopping domain `D*(U) = univ \ (E_out(U) ∪ Σ_out(U))`. -/
def roughStopDom {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (R : ℕ) (U : Link4D (cube4 M) → G) : Finset (Site4D (cube4 M)) :=
  roughStopDomOf M z R (roughSiteFinset s δ₀ M U)

/-- Good event `G_span(M, z, R, δ₀)`: no `torusInfDist ≤ 1`-connected rough animal in `[R, 2 R]`
    reaches the inner sphere `{torusInfDist M z x = R}` from `{torusInfDist M z b = 2 * R}`. -/
def roughSpanGoodEvent {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (R : ℕ) : Set (Link4D (cube4 M) → G) :=
  {U | roughSpanGoodPredOf M z R (roughSiteFinset s δ₀ M U)}

private lemma linkInUnitCube4D_self {M : ℕ} (e : Link4D (cube4 M)) :
    linkInUnitCube4D M e.1 e :=
  ⟨rfl, fun _ _ ↦ Or.inl rfl⟩

private lemma linkInUnitCube4D_mem_dom {M : ℕ} {D : Finset (Site4D (cube4 M))}
    {e : Link4D (cube4 M)} (he : domIntLinkPred M D e) : e.1 ∈ D := by
  by_contra hnot
  exact he e.1 hnot (linkInUnitCube4D_self e)

private lemma torusCoordDist_add_one_le_sdsm {M : ℕ} [NeZero M] (a : ZMod M) :
    torusCoordDist M a (a + 1) ≤ 1 := by
  have h1 : torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) ≤ 1 :=
    torusInfDist_shiftSite4D_le_one (fun _ : Fin 4 ↦ a) 0
  have hle : torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 0) ≤
      torusInfDist M (fun _ : Fin 4 ↦ a) (shiftSite4D (fun _ : Fin 4 ↦ a) 0) :=
    Finset.le_sup (f := fun μ : Fin 4 ↦
      torusCoordDist M a (shiftSite4D (fun _ : Fin 4 ↦ a) 0 μ)) (Finset.mem_univ (0 : Fin 4))
  have hs : shiftSite4D (fun _ : Fin 4 ↦ a) 0 0 = a + 1 := by simp [shiftSite4D]
  rw [hs] at hle
  exact hle.trans h1

private lemma torusCoordDist_le_one_of_eq_or_succ {M : ℕ} [NeZero M] {a b : ZMod M}
    (h : a = b ∨ a = b + 1 ∨ b = a + 1) : torusCoordDist M a b ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · exact (le_of_eq (torusCoordDist_self M _)).trans (Nat.zero_le 1)
  · exact (le_of_eq (torusCoordDist_symm M (b + 1) b)).trans (torusCoordDist_add_one_le_sdsm b)
  · exact torusCoordDist_add_one_le_sdsm a

private lemma linkInUnitCube4D_of_cubeFace {M : ℕ} (x : Site4D (cube4 M)) (f : CubeFace4D) :
    let y := cubeShiftSite x f.1.1
    let a := f.1.2.1.1
    let b := f.1.2.1.2
    linkInUnitCube4D M x (y, a) ∧
    linkInUnitCube4D M x (shiftSite4D y a, b) ∧
    linkInUnitCube4D M x (shiftSite4D y b, a) ∧
    linkInUnitCube4D M x (y, b) := by
  intro y a b
  have ha : f.1.1 a = false := f.2.1
  have hb : f.1.1 b = false := f.2.2
  have hab : a ≠ b := ne_of_lt f.1.2.2
  have hy_coord : ∀ ρ : Fin 4, y ρ = x ρ ∨ y ρ = x ρ + 1 := fun ρ ↦ by
    dsimp only [y]; rw [cubeShiftSite_apply]; cases f.1.1 ρ <;> simp
  have hya : y a = x a := by dsimp only [y]; rw [cubeShiftSite_apply, ha]; simp
  have hyb : y b = x b := by dsimp only [y]; rw [cubeShiftSite_apply, hb]; simp
  refine ⟨⟨hya, fun ρ _ ↦ hy_coord ρ⟩, ?_, ?_, ⟨hyb, fun ρ _ ↦ hy_coord ρ⟩⟩
  · refine ⟨?_, fun ρ hρ ↦ ?_⟩
    · simp only [shiftSite4D, Function.update_of_ne hab.symm, hyb]
    · by_cases hρa : ρ = a
      · rw [hρa]; simp only [shiftSite4D, Function.update_self, hya]; exact Or.inr trivial
      · simp only [shiftSite4D, Function.update_of_ne hρa]; exact hy_coord ρ
  · refine ⟨?_, fun ρ hρ ↦ ?_⟩
    · simp only [shiftSite4D, Function.update_of_ne hab, hya]
    · by_cases hρb : ρ = b
      · rw [hρb]; simp only [shiftSite4D, Function.update_self, hyb]; exact Or.inr trivial
      · simp only [shiftSite4D, Function.update_of_ne hρb]; exact hy_coord ρ

private lemma plaqCubeCellField_patchDomLinks_ext {G : Type*} [Group G] (s : G → ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    (u_in : Subtype (domIntLinkPred M D) → G) (W : Link4D (cube4 M) → G)
    {x : Site4D (cube4 M)} (hx : x ∉ D) :
    plaqCubeCellField s x (patchDomLinks M D u_in W) = plaqCubeCellField s x W := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := linkInUnitCube4D_of_cubeFace x f
  have hn1 : ¬ domIntLinkPred M D (cubeShiftSite x f.1.1, f.1.2.1.1) := fun hp ↦ hp x hx h1
  have hn2 : ¬ domIntLinkPred M D (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.1, f.1.2.1.2) :=
    fun hp ↦ hp x hx h2
  have hn3 : ¬ domIntLinkPred M D (shiftSite4D (cubeShiftSite x f.1.1) f.1.2.1.2, f.1.2.1.1) :=
    fun hp ↦ hp x hx h3
  have hn4 : ¬ domIntLinkPred M D (cubeShiftSite x f.1.1, f.1.2.1.2) := fun hp ↦ hp x hx h4
  congr 1
  unfold plaquetteHolonomy4D patchDomLinks
  simp only [hn1, hn2, hn3, hn4, ↓reduceDIte]

private lemma zmod_eq_add_or_sub_sdsm {M : ℕ} [NeZero M] (a b : ZMod M) :
    b = a + (torusCoordDist M a b : ZMod M) ∨ b = a - (torusCoordDist M a b : ZMod M) := by
  unfold torusCoordDist
  rcases le_total (a - b).val (b - a).val with hle | hle
  · right; rw [min_eq_left hle, ZMod.natCast_zmod_val]; ring
  · left; rw [min_eq_right hle, ZMod.natCast_zmod_val]; ring

private lemma torusCoordDist_add_nat_eq {M k : ℕ} [NeZero M] (hk : 2 * k ≤ M) (a : ZMod M) :
    torusCoordDist M a (a + (k : ZMod M)) = k := by
  unfold torusCoordDist
  have h1 : a + (k : ZMod M) - a = (k : ZMod M) := by ring
  have h2 : a - (a + (k : ZMod M)) = -(k : ZMod M) := by ring
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hlt : k < M := by omega
    have hv1 : ((k : ZMod M)).val = k := ZMod.val_natCast_of_lt hlt
    have hv2 : (-(k : ZMod M)).val = M - k := by
      have hcast : ((M - k : ℕ) : ZMod M) = -(k : ZMod M) := by
        have hsum : ((M - k : ℕ) : ZMod M) + (k : ZMod M) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left hsum
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hv1, hv2, min_eq_right (by omega)]

private lemma torusCoordDist_sub_nat_eq {M k : ℕ} [NeZero M] (hk : 2 * k ≤ M) (a : ZMod M) :
    torusCoordDist M a (a - (k : ZMod M)) = k := by
  have hsym : torusCoordDist M a (a - (k : ZMod M)) =
      torusCoordDist M (a - (k : ZMod M)) a := by unfold torusCoordDist; rw [min_comm]
  rw [hsym]
  have h := torusCoordDist_add_nat_eq hk (a - (k : ZMod M))
  rwa [sub_add_cancel] at h

private lemma exists_outer_neighbor_of_dist_eq {M k : ℕ} [NeZero M] (hM : 2 * k + 2 ≤ M)
    (z v : Site4D (cube4 M)) (hv : torusInfDist M z v = k) :
    ∃ w : Site4D (cube4 M), torusInfDist M z w = k + 1 ∧ torusInfDist M w v ≤ 1 := by
  obtain ⟨μ₀, _, hμ₀⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun μ : Fin 4 ↦ torusCoordDist M (z μ) (v μ))
  have hμ_eq : torusCoordDist M (z μ₀) (v μ₀) = k := by
    change torusInfDist M z v = _ at hμ₀; omega
  have hμ_eq' : torusCoordDist (cube4 M μ₀) (z μ₀) (v μ₀) = k := hμ_eq
  rcases zmod_eq_add_or_sub_sdsm (z μ₀) (v μ₀) with hpos | hneg
  · rw [hμ_eq'] at hpos
    refine ⟨shiftSite4D v μ₀, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ : ρ = μ₀
        · subst hρ
          have hs : shiftSite4D v ρ ρ = z ρ + ((k + 1 : ℕ) : ZMod (cube4 M ρ)) := by
            simp only [shiftSite4D, Function.update_self, hpos, Nat.cast_add, Nat.cast_one]; ring
          rw [hs]
          exact le_of_eq (torusCoordDist_add_nat_eq (M := M) (k := k + 1) (by omega) (z ρ))
        · have hs : shiftSite4D v μ₀ ρ = v ρ := by simp only [shiftSite4D, Function.update_of_ne hρ]
          rw [hs]
          have hle : torusCoordDist M (z ρ) (v ρ) ≤ torusInfDist M z v :=
            Finset.le_sup (f := fun μ ↦ torusCoordDist M (z μ) (v μ)) (Finset.mem_univ ρ)
          omega
      · have hle : torusCoordDist M (z μ₀) (shiftSite4D v μ₀ μ₀) ≤
            torusInfDist M z (shiftSite4D v μ₀) :=
          Finset.le_sup (f := fun μ ↦ torusCoordDist M (z μ) (shiftSite4D v μ₀ μ))
            (Finset.mem_univ μ₀)
        have hs : shiftSite4D v μ₀ μ₀ = z μ₀ + ((k + 1 : ℕ) : ZMod (cube4 M μ₀)) := by
          simp only [shiftSite4D, Function.update_self, hpos, Nat.cast_add, Nat.cast_one]; ring
        rw [hs] at hle
        exact (le_of_eq (torusCoordDist_add_nat_eq (M := M) (k := k + 1) (by omega)
          (z μ₀)).symm).trans hle
    · rw [torusInfDist_symm]; exact torusInfDist_shiftSite4D_le_one v μ₀
  · rw [hμ_eq'] at hneg
    let w : Site4D (cube4 M) := Function.update v μ₀ (v μ₀ - 1)
    refine ⟨w, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun ρ _ ↦ ?_
        by_cases hρ : ρ = μ₀
        · subst hρ
          have hs : w ρ = z ρ - ((k + 1 : ℕ) : ZMod (cube4 M ρ)) := by
            simp only [w, Function.update_self, hneg, Nat.cast_add, Nat.cast_one]; ring
          rw [hs]
          exact le_of_eq (torusCoordDist_sub_nat_eq (M := M) (k := k + 1) (by omega) (z ρ))
        · have hs : w ρ = v ρ := by simp only [w, Function.update_of_ne hρ]
          rw [hs]
          have hle : torusCoordDist M (z ρ) (v ρ) ≤ torusInfDist M z v :=
            Finset.le_sup (f := fun μ ↦ torusCoordDist M (z μ) (v μ)) (Finset.mem_univ ρ)
          omega
      · have hle : torusCoordDist M (z μ₀) (w μ₀) ≤ torusInfDist M z w :=
          Finset.le_sup (f := fun μ ↦ torusCoordDist M (z μ) (w μ)) (Finset.mem_univ μ₀)
        have hs : w μ₀ = z μ₀ - ((k + 1 : ℕ) : ZMod (cube4 M μ₀)) := by
          simp only [w, Function.update_self, hneg, Nat.cast_add, Nat.cast_one]; ring
        rw [hs] at hle
        exact (le_of_eq (torusCoordDist_sub_nat_eq (M := M) (k := k + 1) (by omega)
          (z μ₀)).symm).trans hle
    · have hv_eq : v = shiftSite4D w μ₀ := by
        ext ρ
        by_cases hρ : ρ = μ₀
        · subst hρ; simp [shiftSite4D, w]
        · simp [shiftSite4D, w, Function.update_of_ne hρ]
      rw [hv_eq]; exact torusInfDist_shiftSite4D_le_one w μ₀

private lemma roughOuterReachOf_mem_ann_and_B {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (B : Finset (Site4D (cube4 M))) {x : Site4D (cube4 M)}
    (hx : x ∈ roughOuterReachOf M z R B) :
    (R ≤ torusInfDist M z x ∧ torusInfDist M z x ≤ 2 * R) ∧ x ∈ B := by
  classical
  obtain ⟨b, hb_d, hbB, hpath⟩ := (Finset.mem_filter.mp hx).2
  induction hpath with
  | refl => exact ⟨⟨by omega, by omega⟩, hbB⟩
  | tail _ hstep _ => exact ⟨hstep.2.1, hstep.2.2.2.1⟩

private lemma roughOuterReachOf_congr_ball {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (B₁ B₂ : Finset (Site4D (cube4 M)))
    (hagree : ∀ y : Site4D (cube4 M), torusInfDist M z y ≤ 2 * R → (y ∈ B₁ ↔ y ∈ B₂)) :
    roughOuterReachOf M z R B₁ = roughOuterReachOf M z R B₂ := by
  classical
  have hgen : ∀ (A C : Finset (Site4D (cube4 M))),
      (∀ y, torusInfDist M z y ≤ 2 * R → (y ∈ A ↔ y ∈ C)) →
      ∀ x ∈ roughOuterReachOf M z R A, x ∈ roughOuterReachOf M z R C := by
    intro A C hAC x hx
    obtain ⟨b, hb_d, hbA, hp⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb_d, (hAC b (by omega)).mp hbA, ?_⟩
    clear hx
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ hs ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hs.1, hs.2.1, (hAC u hs.1.2).mp hs.2.2.1, (hAC v hs.2.1.2).mp hs.2.2.2.1, hs.2.2.2.2⟩
  ext x
  exact ⟨hgen B₁ B₂ hagree x, hgen B₂ B₁ (fun y hy ↦ (hagree y hy).symm) x⟩

private lemma roughStopDomOf_congr_ball {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (B₁ B₂ : Finset (Site4D (cube4 M)))
    (hagree : ∀ y : Site4D (cube4 M), torusInfDist M z y ≤ 2 * R → (y ∈ B₁ ↔ y ∈ B₂)) :
    roughStopDomOf M z R B₁ = roughStopDomOf M z R B₂ := by
  have hr := roughOuterReachOf_congr_ball z B₁ B₂ hagree
  have he : roughOuterExtOf M z R B₁ = roughOuterExtOf M z R B₂ := by
    unfold roughOuterExtOf; rw [hr]
  have hs : roughOuterShellOf M z R B₁ = roughOuterShellOf M z R B₂ := by
    unfold roughOuterShellOf; rw [he]
  unfold roughStopDomOf; rw [he, hs]

private lemma roughOuterShellOf_disjoint_B {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) (B : Finset (Site4D (cube4 M))) {y : Site4D (cube4 M)}
    (hy : y ∈ roughOuterShellOf M z R B) : y ∉ B := by
  classical
  obtain ⟨hyR, hy2R, hynot, x, hxE, hxy⟩ := (Finset.mem_filter.mp hy).2
  intro hyB
  apply hynot
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
  rcases (Finset.mem_filter.mp hxE).2 with hx_gt | hx_reach
  · have htr := torusInfDist_triangle z y x
    rw [torusInfDist_symm M y x] at htr
    have hy_eq : torusInfDist M z y = 2 * R := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_eq, hyB, Relation.ReflTransGen.refl⟩
  · obtain ⟨b, hb_d, hbB, hpath⟩ := (Finset.mem_filter.mp hx_reach).2
    obtain ⟨hxA, hxB⟩ := roughOuterReachOf_mem_ann_and_B z B hx_reach
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb_d, hbB,
      Relation.ReflTransGen.tail hpath ⟨hxA, ⟨hyR, hy2R⟩, hxB, hyB, hxy⟩⟩

private lemma roughOuterReachOf_eq_of_ext_eq {M R : ℕ} [NeZero M] (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M)) (B₁ B₂ : Finset (Site4D (cube4 M)))
    (hagree : ∀ x : Site4D (cube4 M), x ∉ roughStopDomOf M z R B₁ → (x ∈ B₂ ↔ x ∈ B₁)) :
    roughOuterReachOf M z R B₂ = roughOuterReachOf M z R B₁ := by
  classical
  have hnotD_of_ext : ∀ x, x ∈ roughOuterExtOf M z R B₁ → x ∉ roughStopDomOf M z R B₁ := by
    intro x hx hD; exact (Finset.mem_sdiff.mp hD).2 (Finset.mem_union_left _ hx)
  have hnotD_of_sh : ∀ y, y ∈ roughOuterShellOf M z R B₁ → y ∉ roughStopDomOf M z R B₁ := by
    intro y hy hD; exact (Finset.mem_sdiff.mp hD).2 (Finset.mem_union_right _ hy)
  have hnotD_of_nbr : ∀ {x y : Site4D (cube4 M)},
      x ∈ roughOuterExtOf M z R B₁ →
      R ≤ torusInfDist M z y → torusInfDist M z y ≤ 2 * R → torusInfDist M x y ≤ 1 →
      y ∉ roughStopDomOf M z R B₁ := by
    intro x y hx hyR hy2R hxy
    by_cases hyE : y ∈ roughOuterExtOf M z R B₁
    · exact hnotD_of_ext y hyE
    · exact hnotD_of_sh y
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyR, hy2R, hyE, x, hx, hxy⟩)
  ext x
  constructor
  · intro hx2
    obtain ⟨b, hb_d, hbB2, hpath2⟩ := (Finset.mem_filter.mp hx2).2
    clear hx2
    induction hpath2 with
    | refl =>
      obtain ⟨w, hw_d, hw_b⟩ := exists_outer_neighbor_of_dist_eq (by omega) z b hb_d
      have hwE : w ∈ roughOuterExtOf M z R B₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
      have hb_notD : b ∉ roughStopDomOf M z R B₁ := hnotD_of_nbr hwE (by omega) (by omega) hw_b
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb_d, (hagree b hb_notD).mp hbB2,
        Relation.ReflTransGen.refl⟩
    | @tail u v _ hstep ih =>
      have huE : u ∈ roughOuterExtOf M z R B₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ih⟩
      have hv_notD : v ∉ roughStopDomOf M z R B₁ :=
        hnotD_of_nbr huE hstep.2.1.1 hstep.2.1.2 hstep.2.2.2.2
      obtain ⟨huA, huB1⟩ := roughOuterReachOf_mem_ann_and_B z B₁ ih
      obtain ⟨b', hb'_d, hb'B1, hp1⟩ := (Finset.mem_filter.mp ih).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', hb'_d, hb'B1,
        Relation.ReflTransGen.tail hp1
          ⟨huA, hstep.2.1, huB1, (hagree v hv_notD).mp hstep.2.2.2.1, hstep.2.2.2.2⟩⟩
  · intro hx1
    obtain ⟨b, hb_d, hbB1, hpath1⟩ := (Finset.mem_filter.mp hx1).2
    clear hx1
    induction hpath1 with
    | refl =>
      have hbE : b ∈ roughOuterExtOf M z R B₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb_d, hbB1, Relation.ReflTransGen.refl⟩)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb_d,
        (hagree b (hnotD_of_ext b hbE)).mpr hbB1, Relation.ReflTransGen.refl⟩
    | @tail u v hp1 hstep ih =>
      have hvR1 : v ∈ roughOuterReachOf M z R B₁ :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, b, hb_d, hbB1, Relation.ReflTransGen.tail hp1 hstep⟩
      have hvE : v ∈ roughOuterExtOf M z R B₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hvR1⟩
      obtain ⟨huA, huB2⟩ := roughOuterReachOf_mem_ann_and_B z B₂ ih
      obtain ⟨b', hb'_d, hb'B2, hp2⟩ := (Finset.mem_filter.mp ih).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', hb'_d, hb'B2,
        Relation.ReflTransGen.tail hp2
          ⟨huA, hstep.2.1, huB2, (hagree v (hnotD_of_ext v hvE)).mpr hstep.2.2.2.1, hstep.2.2.2.2⟩⟩

private lemma roughStopDomOf_eq_of_ext_eq {M R : ℕ} [NeZero M] (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M)) (B₁ B₂ : Finset (Site4D (cube4 M)))
    (hagree : ∀ x : Site4D (cube4 M), x ∉ roughStopDomOf M z R B₁ → (x ∈ B₂ ↔ x ∈ B₁)) :
    roughStopDomOf M z R B₂ = roughStopDomOf M z R B₁ := by
  have hreach := roughOuterReachOf_eq_of_ext_eq hM z B₁ B₂ hagree
  have hext : roughOuterExtOf M z R B₂ = roughOuterExtOf M z R B₁ := by
    unfold roughOuterExtOf; rw [hreach]
  have hsh : roughOuterShellOf M z R B₂ = roughOuterShellOf M z R B₁ := by
    unfold roughOuterShellOf; rw [hext]
  unfold roughStopDomOf; rw [hext, hsh]

private lemma measurableSet_of_roughSiteFinset_pred {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (δ₀ : ℝ) (M : ℕ) [NeZero M]
    (Q : Finset (Site4D (cube4 M)) → Prop) :
    MeasurableSet {U : Link4D (cube4 M) → G | Q (roughSiteFinset s δ₀ M U)} := by
  classical
  have hfiber : ∀ B : Finset (Site4D (cube4 M)),
      MeasurableSet {U : Link4D (cube4 M) → G | roughSiteFinset s δ₀ M U = B} := fun B ↦ by
    have heq : {U : Link4D (cube4 M) → G | roughSiteFinset s δ₀ M U = B} =
        (⋂ x ∈ B, {U : Link4D (cube4 M) → G | δ₀ ≤ 1 - plaqCubeCellField s x U}) ∩
        (⋂ x ∈ Finset.univ \ B, {U : Link4D (cube4 M) → G | 1 - plaqCubeCellField s x U < δ₀}) := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hB
        refine ⟨fun x hx ↦ ?_, fun x hnx ↦ ?_⟩
        · rw [← hB] at hx; exact (Finset.mem_filter.mp hx).2
        · by_contra hge; push Not at hge
          have hx : x ∈ roughSiteFinset s δ₀ M U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          rw [hB] at hx; exact hnx hx
      · rintro ⟨hin, hout⟩
        ext x
        rw [mem_roughSiteFinset_iff]
        exact ⟨fun hge ↦ by by_contra hnx; linarith [hout x hnx], hin x⟩
    rw [heq]
    refine MeasurableSet.inter
      (Finset.measurableSet_biInter B fun x _ ↦
        (isClosed_le continuous_const
          (continuous_const.sub (continuous_plaqCubeCellField hs x))).measurableSet)
      (Finset.measurableSet_biInter (Finset.univ \ B) fun x _ ↦
        (isOpen_lt (continuous_const.sub (continuous_plaqCubeCellField hs x))
          continuous_const).measurableSet)
  have hunion : {U : Link4D (cube4 M) → G | Q (roughSiteFinset s δ₀ M U)} =
      ⋃ B ∈ Finset.univ.filter Q, {U : Link4D (cube4 M) → G | roughSiteFinset s δ₀ M U = B} := by
    ext U; simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun B _ ↦ hfiber B

private lemma roughStopDom_shift_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (z v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    roughStopDom s δ₀ M (z + v) R (shiftConfig v U) =
      (roughStopDom s δ₀ M z R U).image (· + v) ∧
    roughOuterShell s δ₀ M (z + v) R (shiftConfig v U) =
      (roughOuterShell s δ₀ M z R U).image (· + v) ∧
    (shiftConfig v U ∈ roughSpanGoodEvent s δ₀ M (z + v) R ↔
      U ∈ roughSpanGoodEvent s δ₀ M z R) := by
  classical
  let B₁ := roughSiteFinset s δ₀ M U
  let B₂ := roughSiteFinset s δ₀ M (shiftConfig v U)
  have hB_mem : ∀ x : Site4D (cube4 M), x + v ∈ B₂ ↔ x ∈ B₁ := fun x ↦ by
    change x + v ∈ roughSiteFinset s δ₀ M (shiftConfig v U) ↔ x ∈ roughSiteFinset s δ₀ M U
    rw [mem_roughSiteFinset_iff, mem_roughSiteFinset_iff, plaqCubeCellField_shift]
  have hreach_mem : ∀ x : Site4D (cube4 M),
      x + v ∈ roughOuterReachOf M (z + v) R B₂ ↔ x ∈ roughOuterReachOf M z R B₁ := fun x ↦ by
    simp only [roughOuterReachOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b', hb'_d, hb'B, hp⟩
      refine ⟨b' - v, ?_, ?_, ?_⟩
      · have h1 := torusInfDist_add_right M z (b' - v) v; rw [sub_add_cancel] at h1
        rw [← h1]; exact hb'_d
      · have h1 := (hB_mem (b' - v)).mp; rw [sub_add_cancel] at h1; exact h1 hb'B
      · have hgen : ∀ {p q : Site4D (cube4 M)},
            Relation.ReflTransGen (roughAnnStepOf M (z + v) R B₂) p q →
            Relation.ReflTransGen (roughAnnStepOf M z R B₁) (p - v) (q - v) := by
          intro p q hpq
          induction hpq with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a c _ hs ih =>
            refine Relation.ReflTransGen.tail ih ⟨?_, ?_, ?_, ?_, ?_⟩
            · have h1 := torusInfDist_add_right M z (a - v) v; rw [sub_add_cancel] at h1
              rw [← h1]; exact hs.1
            · have h1 := torusInfDist_add_right M z (c - v) v; rw [sub_add_cancel] at h1
              rw [← h1]; exact hs.2.1
            · have h1 := (hB_mem (a - v)).mp; rw [sub_add_cancel] at h1; exact h1 hs.2.2.1
            · have h1 := (hB_mem (c - v)).mp; rw [sub_add_cancel] at h1; exact h1 hs.2.2.2.1
            · have h1 := torusInfDist_add_right M (a - v) (c - v) v
              rw [sub_add_cancel, sub_add_cancel] at h1; rw [← h1]; exact hs.2.2.2.2
        have hres := hgen hp; rwa [add_sub_cancel_right] at hres
    · rintro ⟨b, hb_d, hbB, hp⟩
      refine ⟨b + v, by rw [torusInfDist_add_right]; exact hb_d, (hB_mem b).mpr hbB, ?_⟩
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a c _ hs ih =>
        refine Relation.ReflTransGen.tail ih ⟨?_, ?_, (hB_mem a).mpr hs.2.2.1,
          (hB_mem c).mpr hs.2.2.2.1, ?_⟩
        · rw [torusInfDist_add_right]; exact hs.1
        · rw [torusInfDist_add_right]; exact hs.2.1
        · rw [torusInfDist_add_right]; exact hs.2.2.2.2
  have hext_mem : ∀ x, x + v ∈ roughOuterExtOf M (z + v) R B₂ ↔ x ∈ roughOuterExtOf M z R B₁ :=
    fun x ↦ by
      simp only [roughOuterExtOf, Finset.mem_filter, Finset.mem_univ, true_and,
        torusInfDist_add_right, hreach_mem]
  have hsh_mem : ∀ y, y + v ∈ roughOuterShellOf M (z + v) R B₂ ↔ y ∈ roughOuterShellOf M z R B₁ :=
    fun y ↦ by
      simp only [roughOuterShellOf, Finset.mem_filter, Finset.mem_univ, true_and,
        torusInfDist_add_right, hext_mem]
      constructor
      · rintro ⟨h1, h2, h3, x', hx'E, hx'y⟩
        refine ⟨h1, h2, h3, x' - v, ?_, ?_⟩
        · have h := (hext_mem (x' - v)).mp; rw [sub_add_cancel] at h; exact h hx'E
        · have h := torusInfDist_add_right M (x' - v) y v; rw [sub_add_cancel] at h
          rw [← h]; exact hx'y
      · rintro ⟨h1, h2, h3, x, hxE, hxy⟩
        exact ⟨h1, h2, h3, x + v, (hext_mem x).mpr hxE, by rwa [torusInfDist_add_right]⟩
  have hD_mem : ∀ x, x + v ∈ roughStopDomOf M (z + v) R B₂ ↔ x ∈ roughStopDomOf M z R B₁ :=
    fun x ↦ by
      simp only [roughStopDomOf, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
        hext_mem, hsh_mem]
  refine ⟨?_, ?_, ?_⟩
  · ext w; simp only [roughStopDom, Finset.mem_image]
    constructor
    · intro hw; refine ⟨w - v, ?_, sub_add_cancel w v⟩
      have h := (hD_mem (w - v)).mp; rw [sub_add_cancel] at h; exact h hw
    · rintro ⟨x, hx, rfl⟩; exact (hD_mem x).mpr hx
  · ext w; simp only [roughOuterShell, Finset.mem_image]
    constructor
    · intro hw; refine ⟨w - v, ?_, sub_add_cancel w v⟩
      have h := (hsh_mem (w - v)).mp; rw [sub_add_cancel] at h; exact h hw
    · rintro ⟨x, hx, rfl⟩; exact (hsh_mem x).mpr hx
  · simp only [roughSpanGoodEvent, Set.mem_ofPred_eq, roughSpanGoodPredOf]
    constructor
    · intro h x hx; have h1 := h (x + v) ((hreach_mem x).mpr hx)
      rwa [torusInfDist_add_right] at h1
    · intro h x' hx'
      have hx1 : x' - v ∈ roughOuterReachOf M z R B₁ := by
        have hm := (hreach_mem (x' - v)).mp; rw [sub_add_cancel] at hm; exact hm hx'
      have h1 := h (x' - v) hx1
      have hd := torusInfDist_add_right M z (x' - v) v; rw [sub_add_cancel] at hd
      rw [hd]; exact h1

private lemma roughStopDom_path_sep_and_collar {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (z : Site4D (cube4 M)) {U : Link4D (cube4 M) → G}
    (hU : U ∈ roughSpanGoodEvent s δ₀ M z R) :
    (∀ u : Site4D (cube4 M), torusInfDist M z u < R → u ∈ roughStopDom s δ₀ M z R U) ∧
    (∀ v ∈ roughStopDom s δ₀ M z R U, torusInfDist M z v < 2 * R) ∧
    (∀ (L : List (Site4D (cube4 M))) (hne : L ≠ []),
      torusInfDist M z (L.head hne) < R → 2 * R ≤ torusInfDist M z (L.getLast hne) →
      (∀ i : ℕ, ∀ h : i + 1 < L.length, torusInfDist M (L[i]) (L[i + 1]) ≤ 1) →
      ∃ y ∈ L, y ∈ roughOuterShell s δ₀ M z R U) ∧
    (∀ p : Plaquette4D (cube4 M),
      (∃ e₁ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
          domIntLinkPred M (roughStopDom s δ₀ M z R U) e₁) →
      (∃ e₂ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
          ¬ domIntLinkPred M (roughStopDom s δ₀ M z R U) e₂) →
      ∃ x ∈ roughOuterShell s δ₀ M z R U, torusInfDist M x p.1 ≤ 1) := by
  classical
  let B := roughSiteFinset s δ₀ M U
  have hE_gt : ∀ x ∈ roughOuterExtOf M z R B, R < torusInfDist M z x := fun x hx ↦ by
    rcases (Finset.mem_filter.mp hx).2 with hgt | hreach
    · omega
    · exact hU x hreach
  have hsh_ge : ∀ y ∈ roughOuterShellOf M z R B, R ≤ torusInfDist M z y := fun y hy ↦
    (Finset.mem_filter.mp hy).2.1
  have hinner : ∀ u : Site4D (cube4 M), torusInfDist M z u < R →
      u ∈ roughStopDom s δ₀ M z R U := fun u hu ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rcases Finset.mem_union.mp hmem with hE | hsh
    · have := hE_gt u hE; omega
    · have := hsh_ge u hsh; omega
  have houter : ∀ v ∈ roughStopDom s δ₀ M z R U, torusInfDist M z v < 2 * R := fun v hv ↦ by
    have hnot := (Finset.mem_sdiff.mp hv).2
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact hnot (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩))
    · obtain ⟨w, hw_d, hw_v⟩ := exists_outer_neighbor_of_dist_eq (by omega) z v heq.symm
      have hwE : w ∈ roughOuterExtOf M z R B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
      by_cases hvE : v ∈ roughOuterExtOf M z R B
      · exact hnot (Finset.mem_union_left _ hvE)
      · exact hnot (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hvE, w, hwE, hw_v⟩))
  have hsep : ∀ (L : List (Site4D (cube4 M))) (hne : L ≠ []),
      torusInfDist M z (L.head hne) < R → 2 * R ≤ torusInfDist M z (L.getLast hne) →
      (∀ i : ℕ, ∀ h : i + 1 < L.length, torusInfDist M (L[i]) (L[i + 1]) ≤ 1) →
      ∃ y ∈ L, y ∈ roughOuterShell s δ₀ M z R U := by
    intro L hne hhd hlast hstep
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
    have h0E : L[0] ∉ roughOuterExtOf M z R B := fun hE ↦ by
      have h1 := hE_gt L[0] hE
      have h2 : L[0] = L.head hne := (List.head_eq_getElem hne).symm
      rw [h2] at h1; omega
    have hlastE : L[L.length - 1] ∈ roughOuterExtOf M z R B ∨
        L[L.length - 1] ∈ roughOuterShellOf M z R B := by
      have hle : L[L.length - 1] = L.getLast hne := (List.getLast_eq_getElem hne).symm
      rw [hle]
      by_contra hnot; push Not at hnot
      have hvD : L.getLast hne ∈ roughStopDom s δ₀ M z R U :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦
          (Finset.mem_union.mp hu).elim hnot.1 hnot.2⟩
      have := houter _ hvD; omega
    by_cases hlast_sh : L[L.length - 1] ∈ roughOuterShellOf M z R B
    · exact ⟨L[L.length - 1], List.getElem_mem _, hlast_sh⟩
    · have hex_idx : ∃ i : ℕ, ∃ hi : i < L.length, L[i] ∈ roughOuterExtOf M z R B :=
        ⟨L.length - 1, by omega, hlastE.resolve_right hlast_sh⟩
      obtain ⟨i₀, ⟨hi₀_lt, hi₀_E⟩, hi₀_min⟩ : ∃ i : ℕ,
          (∃ hi : i < L.length, L[i] ∈ roughOuterExtOf M z R B) ∧
          ∀ j : ℕ, j < i → ¬ ∃ hj : j < L.length, L[j] ∈ roughOuterExtOf M z R B :=
        ⟨Nat.find hex_idx, Nat.find_spec hex_idx, fun j hj ↦ Nat.find_min hex_idx hj⟩
      have hi₀_pos : 0 < i₀ := by
        rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
        · subst h0
          exact absurd hi₀_E h0E
        · exact hpos
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i₀ = j + 1 := ⟨i₀ - 1, by omega⟩
      have hj_lt : j < L.length := by omega
      have hprev_notE : L[j] ∉ roughOuterExtOf M z R B := fun hE ↦
        hi₀_min j (Nat.lt_succ_self j) ⟨hj_lt, hE⟩
      have hstep_prev : torusInfDist M L[j] L[j + 1] ≤ 1 := hstep j hi₀_lt
      have hprev_ge : R ≤ torusInfDist M z L[j] := by
        have hgt := hE_gt L[j + 1] hi₀_E
        have htr := torusInfDist_triangle z L[j] L[j + 1]; omega
      have hprev_le : torusInfDist M z L[j] ≤ 2 * R := by
        by_contra hgt; push Not at hgt
        exact hprev_notE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hgt⟩)
      refine ⟨L[j], List.getElem_mem _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hprev_ge, hprev_le, hprev_notE, L[j + 1], hi₀_E, ?_⟩⟩
      rw [torusInfDist_symm]; exact hstep_prev
  have hcollar : ∀ p : Plaquette4D (cube4 M),
      (∃ e₁ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
          domIntLinkPred M (roughStopDom s δ₀ M z R U) e₁) →
      (∃ e₂ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
          ¬ domIntLinkPred M (roughStopDom s δ₀ M z R U) e₂) →
      ∃ x ∈ roughOuterShell s δ₀ M z R U, torusInfDist M x p.1 ≤ 1 := by
    intro p ⟨e₁, he₁_mem, he₁_in⟩ ⟨e₂, he₂_mem, he₂_out⟩
    have hlink_cube : ∀ e ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
        linkInUnitCube4D M p.1 e := fun e he ↦ by
      have h4 := linkInUnitCube4D_of_cubeFace p.1 ⟨(fun _ ↦ false, p.2), ⟨rfl, rfl⟩⟩
      have hcs : cubeShiftSite p.1 (fun _ ↦ false) = p.1 := by ext ρ; simp [cubeShiftSite_apply]
      rw [hcs] at h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h4.1
      · exact h4.2.1
      · exact h4.2.2.1
      · exact h4.2.2.2
    have hp1_inD : p.1 ∈ roughStopDom s δ₀ M z R U := by
      by_contra hnot; exact he₁_in p.1 hnot (hlink_cube e₁ he₁_mem)
    unfold domIntLinkPred at he₂_out; push Not at he₂_out
    obtain ⟨x, hx_notD, hx_cube⟩ := he₂_out
    have hxp1 : torusInfDist M x p.1 ≤ 1 := by
      have h1 := hlink_cube e₂ he₂_mem
      unfold torusInfDist
      refine Finset.sup_le fun ρ _ ↦ ?_
      refine torusCoordDist_le_one_of_eq_or_succ ?_
      by_cases hρ : ρ = e₂.2
      · subst hρ
        exact Or.inl (hx_cube.1.symm.trans h1.1)
      · rcases hx_cube.2 ρ hρ with hx0 | hx1 <;> rcases h1.2 ρ hρ with hp0 | hp1
        · exact Or.inl (hx0.symm.trans hp0)
        · exact Or.inr (Or.inl (hx0.symm.trans hp1))
        · exact Or.inr (Or.inr (hp0.symm.trans hx1))
        · have hxp : x ρ = p.1 ρ := add_right_cancel (hx1.symm.trans hp1)
          exact Or.inl hxp
    have hx_un : x ∈ roughOuterExtOf M z R B ∪ roughOuterShellOf M z R B := by
      by_contra hnu; exact hx_notD (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnu⟩)
    rcases Finset.mem_union.mp hx_un with hxE | hxSh
    · exfalso
      have hp1_lt2R := houter p.1 hp1_inD
      have hx_gtR := hE_gt x hxE
      have htr := torusInfDist_triangle z p.1 x
      rw [torusInfDist_symm M p.1 x] at htr
      have hp1_notE : p.1 ∉ roughOuterExtOf M z R B := fun hE ↦
        (Finset.mem_sdiff.mp hp1_inD).2 (Finset.mem_union_left _ hE)
      have hp1_sh : p.1 ∈ roughOuterShellOf M z R B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, hp1_notE, x, hxE, hxp1⟩
      exact (Finset.mem_sdiff.mp hp1_inD).2 (Finset.mem_union_right _ hp1_sh)
    · exact ⟨x, hxSh, hxp1⟩
  exact ⟨hinner, houter, hsep, hcollar⟩

/-- **SDSM1 (`roughStopDom_stopping_and_shell_smallField`):**
    Simultaneously certifies all five structural properties of the stopping domain
    `roughStopDom s δ₀ M z R U` and outer separating shell `roughOuterShell s δ₀ M z R U` on
    every finite 4-torus `cube4 M` (`1 ≤ R`, `4 * R + 4 ≤ M`):
    1. Exact exterior invariance of `plaqCubeCellField s x` for `x ∉ D`;
    2. Exact stopping-set identity `roughStopDom ... (patchDomLinks M D u_in W) = D ↔
       roughStopDom ... W = D`;
    3. 100% small-field outer shell `∀ y ∈ roughOuterShell ... U, 1 - plaqCubeCellField s y U < δ₀`;
    4. On `U ∈ roughSpanGoodEvent`, `B_{R-1}(z) ⊆ roughStopDom ... U ⊆ B_{2R-1}(z)`, discrete
       path separation by `roughOuterShell ... U`, and small-field boundary collar;
    5. Measurability of `roughSpanGoodEvent` and `{U | roughStopDom ... U = D}`, plus exact
       `shiftConfig` covariance. -/
theorem roughStopDom_stopping_and_shell_smallField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (δ₀ : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (z : Site4D (cube4 M)) :
    (∀ (D : Finset (Site4D (cube4 M))) (u_in : Subtype (domIntLinkPred M D) → G)
        (W : Link4D (cube4 M) → G) {x : Site4D (cube4 M)},
        x ∉ D → plaqCubeCellField s x (patchDomLinks M D u_in W) = plaqCubeCellField s x W) ∧
    (∀ (D : Finset (Site4D (cube4 M))) (u_in : Subtype (domIntLinkPred M D) → G)
        (W : Link4D (cube4 M) → G),
        roughStopDom s δ₀ M z R (patchDomLinks M D u_in W) = D ↔
          roughStopDom s δ₀ M z R W = D) ∧
    (∀ (U : Link4D (cube4 M) → G) (y : Site4D (cube4 M)),
        y ∈ roughOuterShell s δ₀ M z R U →
          1 - plaqCubeCellField s y U < δ₀ ∧
          ((∀ g : G, |s g| ≤ s 1) → 0 < s 1 → ∀ f : CubeFace4D,
            1 - s (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2)) / s 1 < 24 * δ₀ ∧
            s 1 - s (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2)) < 24 * s 1 * δ₀)) ∧
    (∀ (U : Link4D (cube4 M) → G), U ∈ roughSpanGoodEvent s δ₀ M z R →
      (∀ u : Site4D (cube4 M), torusInfDist M z u < R → u ∈ roughStopDom s δ₀ M z R U) ∧
      (∀ v ∈ roughStopDom s δ₀ M z R U, torusInfDist M z v < 2 * R) ∧
      (∀ (L : List (Site4D (cube4 M))) (hne : L ≠ []),
        torusInfDist M z (L.head hne) < R → 2 * R ≤ torusInfDist M z (L.getLast hne) →
        (∀ i : ℕ, ∀ h : i + 1 < L.length, torusInfDist M (L[i]) (L[i + 1]) ≤ 1) →
        ∃ y ∈ L, y ∈ roughOuterShell s δ₀ M z R U) ∧
      (∀ p : Plaquette4D (cube4 M),
        (∃ e₁ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
          (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
            domIntLinkPred M (roughStopDom s δ₀ M z R U) e₁) →
        (∃ e₂ ∈ ({(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
          (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)} : Finset (Link4D (cube4 M))),
            ¬ domIntLinkPred M (roughStopDom s δ₀ M z R U) e₂) →
        ∃ x ∈ roughOuterShell s δ₀ M z R U, torusInfDist M x p.1 ≤ 1)) ∧
    MeasurableSet (roughSpanGoodEvent s δ₀ M z R) ∧
    (∀ D : Finset (Site4D (cube4 M)),
      MeasurableSet {U : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R U = D}) ∧
    (∀ (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      roughStopDom s δ₀ M (z + v) R (shiftConfig v U) =
        (roughStopDom s δ₀ M z R U).image (· + v) ∧
      roughOuterShell s δ₀ M (z + v) R (shiftConfig v U) =
        (roughOuterShell s δ₀ M z R U).image (· + v) ∧
      (shiftConfig v U ∈ roughSpanGoodEvent s δ₀ M (z + v) R ↔
        U ∈ roughSpanGoodEvent s δ₀ M z R)) := by
  classical
  have hmeasG : MeasurableSet (roughSpanGoodEvent s δ₀ M z R) :=
    measurableSet_of_roughSiteFinset_pred hs δ₀ M (roughSpanGoodPredOf M z R)
  have hmeasD : ∀ D : Finset (Site4D (cube4 M)),
      MeasurableSet {U : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R U = D} := fun D ↦
    measurableSet_of_roughSiteFinset_pred hs δ₀ M (fun B ↦ roughStopDomOf M z R B = D)
  refine ⟨fun D u_in W ↦ plaqCubeCellField_patchDomLinks_ext s D u_in W, ?_, ?_,
    fun _ hU ↦ roughStopDom_path_sep_and_collar s δ₀ hR hM z hU, hmeasG, hmeasD,
    fun v U ↦ roughStopDom_shift_eq s δ₀ z v U⟩
  · intro D u_in W
    have hfw : ∀ W₁ W₂ : Link4D (cube4 M) → G,
        (∀ e, ¬ domIntLinkPred M D e → W₁ e = W₂ e) →
        roughStopDom s δ₀ M z R W₁ = D → roughStopDom s δ₀ M z R W₂ = D := fun W₁ W₂ heq hD1 ↦ by
      have hagree : ∀ x, x ∉ roughStopDomOf M z R (roughSiteFinset s δ₀ M W₁) →
          (x ∈ roughSiteFinset s δ₀ M W₂ ↔ x ∈ roughSiteFinset s δ₀ M W₁) := fun x hnx ↦ by
        have hnx' : x ∉ D := by rw [← hD1]; exact hnx
        have hW2_eq : W₂ = patchDomLinks M D (fun e ↦ W₂ e.1) W₁ := by
          ext e; unfold patchDomLinks
          by_cases he : domIntLinkPred M D e
          · simp only [he, ↓reduceDIte]
          · simp only [he, ↓reduceDIte]; exact (heq e he).symm
        rw [hW2_eq, mem_roughSiteFinset_iff, mem_roughSiteFinset_iff,
          plaqCubeCellField_patchDomLinks_ext s D _ W₁ hnx']
      unfold roughStopDom
      rw [roughStopDomOf_eq_of_ext_eq hM z (roughSiteFinset s δ₀ M W₁)
        (roughSiteFinset s δ₀ M W₂) hagree]
      exact hD1
    constructor
    · exact hfw (patchDomLinks M D u_in W) W fun e he ↦ by simp [patchDomLinks, he]
    · exact hfw W (patchDomLinks M D u_in W) fun e he ↦ by simp [patchDomLinks, he]
  · intro U y hy
    have hnotB := roughOuterShellOf_disjoint_B z (roughSiteFinset s δ₀ M U) hy
    have hcell : 1 - plaqCubeCellField s y U < δ₀ := by
      by_contra hge; push Not at hge
      exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    refine ⟨hcell, fun habs hs1 f₀ ↦ ?_⟩
    have hnonneg : ∀ f : CubeFace4D,
        0 ≤ 1 - s (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2)) / s 1 := fun f ↦ by
      have hle : s (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2)) / s 1 ≤ 1 :=
        (div_le_one hs1).mpr ((le_abs_self _).trans (habs _))
      linarith
    have hsum_eq : ∑ f : CubeFace4D,
          (1 - s (plaquetteHolonomy4D U (cubeShiftSite y f.1.1, f.1.2)) / s 1) =
        24 * (1 - plaqCubeCellField s y U) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
        nsmul_eq_mul, mul_one, ← Finset.sum_div]
      unfold plaqCubeCellField
      simp only [Nat.cast_ofNat]
      field_simp [hs1.ne']
    have hle := Finset.single_le_sum (fun f _ ↦ hnonneg f) (Finset.mem_univ f₀)
    rw [hsum_eq] at hle
    have hnorm :
        1 - s (plaquetteHolonomy4D U (cubeShiftSite y f₀.1.1, f₀.1.2)) / s 1 < 24 * δ₀ := by
      linarith
    have hraw :
        s 1 - s (plaquetteHolonomy4D U (cubeShiftSite y f₀.1.1, f₀.1.2)) < 24 * s 1 * δ₀ := by
      have hm := mul_lt_mul_of_pos_left hnorm hs1
      have hl : s 1 * (1 - s (plaquetteHolonomy4D U (cubeShiftSite y f₀.1.1, f₀.1.2)) / s 1) =
          s 1 - s (plaquetteHolonomy4D U (cubeShiftSite y f₀.1.1, f₀.1.2)) := by
        field_simp [hs1.ne']
      linarith
    exact ⟨hnorm, hraw⟩

private lemma shiftConfig_neg_shiftConfig_sdsm {G : Type*} [MeasurableSpace G] {M : ℕ}
    (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    shiftConfig (-v) (shiftConfig v U) = U := by
  funext ⟨y, μ⟩
  have h1 := shiftConfig_apply (-v) (shiftConfig v U) (y + v) μ
  have h2 := shiftConfig_apply v U y μ
  rw [add_neg_cancel_right] at h1
  rw [h1, h2]

private lemma shiftConfig_shiftConfig_neg_sdsm {G : Type*} [MeasurableSpace G] {M : ℕ}
    (v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G) :
    shiftConfig v (shiftConfig (-v) U) = U := by
  funext ⟨y, μ⟩
  have h1 := shiftConfig_apply v (shiftConfig (-v) U) (y - v) μ
  have h2 := shiftConfig_apply (-v) U y μ
  rw [sub_add_cancel] at h1
  rw [← sub_eq_add_neg] at h2
  rw [h1, h2]

end StoppingDomainGeometry


/-!
## Section 2 (`SDSM2`): Exact Stopping-Domain Strong Markov Tower & `k`-Point Factorization
-/

section StoppingDomainStrongMarkov

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_patchDomLinks_pair (M : ℕ) [NeZero M] (D : Finset (Site4D (cube4 M))) :
    Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) → G) ↦
      patchDomLinks M D p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchDomLinks
  by_cases he : domIntLinkPred M D e
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply (⟨e, he⟩ : Subtype (domIntLinkPred M D))).comp continuous_snd
  · simp only [he, ↓reduceDIte]
    exact (continuous_apply e).comp continuous_fst

private lemma domCondPartition_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M))) (W : Link4D (cube4 M) → G) :
    0 < domCondPartition G s β M D W := by
  have : IsProbabilityMeasure (domLinkHaar G M D) := by unfold domLinkHaar; infer_instance
  let f : (Subtype (domIntLinkPred M D) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)
  have hf_cont : Continuous f :=
    (continuous_wilsonBoltzmann4D G hs β).comp
      ((continuous_patchDomLinks_pair M D).comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hmono : (∫ _u : Subtype (domIntLinkPred M D) → G, f u₀ ∂(domLinkHaar G M D)) ≤
      domCondPartition G s β M D W :=
    integral_mono (integrable_const _)
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

private lemma continuous_domCondExpect {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (domCondExpect G s β M D Φ) := by
  have : IsProbabilityMeasure (domLinkHaar G M D) := by unfold domLinkHaar; infer_instance
  have hpatch := continuous_patchDomLinks_pair (G := G) M D
  have hB : Continuous (fun p : (Link4D (cube4 M) → G) × (Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D p.2 p.1)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hpart_s := continuous_parametric_integral_of_continuous (μ := domLinkHaar G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) hB isCompact_univ
  simp only [Measure.restrict_univ] at hpart_s
  have hnum_s := continuous_parametric_integral_of_continuous (μ := domLinkHaar G M D)
    (f := fun (W : Link4D (cube4 M) → G) (u_in : Subtype (domIntLinkPred M D) → G) ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W))
    (hB.mul (hΦ.comp hpatch)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hpart_s fun W ↦ (domCondPartition_pos hs β D W).ne'

private lemma abs_domCondExpect_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) (W : Link4D (cube4 M) → G) :
    |domCondExpect G s β M D Φ W| ≤ B := by
  have : IsProbabilityMeasure (domLinkHaar G M D) := by unfold domLinkHaar; infer_instance
  have hZ := domCondPartition_pos hs β D W
  unfold domCondExpect
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hpatch : Continuous (fun u_in ↦ patchDomLinks M D u_in W) :=
    (continuous_patchDomLinks_pair M D).comp (continuous_const.prodMk continuous_id)
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  calc |∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)|
      ≤ ∫ u_in, ‖wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W)‖ ∂(domLinkHaar G M D) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * B ∂(domLinkHaar G M D) := by
        refine integral_mono
          ((hw_cont.mul (hΦ.comp hpatch)).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hw_cont.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun u_in ↦ ?_
        have hw_pos : 0 < wilsonBoltzmann4D s β (patchDomLinks M D u_in W) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
        exact mul_le_mul_of_nonneg_left (hB _) hw_pos.le
    _ = B * domCondPartition G s β M D W := by rw [integral_mul_const, mul_comm]; rfl

private lemma domCondExpect_sub_const {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M : ℕ} [NeZero M] (D : Finset (Site4D (cube4 M)))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (c : ℝ) (W : Link4D (cube4 M) → G) :
    domCondExpect G s β M D (fun U ↦ Φ U - c) W = domCondExpect G s β M D Φ W - c := by
  have : IsProbabilityMeasure (domLinkHaar G M D) := by unfold domLinkHaar; infer_instance
  have hpatch : Continuous (fun u_in ↦ patchDomLinks M D u_in W) :=
    (continuous_patchDomLinks_pair M D).comp (continuous_const.prodMk continuous_id)
  have hw_cont : Continuous (fun u_in ↦ wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) :=
    (continuous_wilsonBoltzmann4D G hs β).comp hpatch
  have hint1 : Integrable (fun u_in : Subtype (domIntLinkPred M D) → G ↦
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W))
      (domLinkHaar G M D) :=
    (hw_cont.mul (hΦ.comp hpatch)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u_in : Subtype (domIntLinkPred M D) → G ↦
      c * wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) (domLinkHaar G M D) :=
    (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul c
  have hZne : (∫ u_in : Subtype (domIntLinkPred M D) → G,
      wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)) ≠ 0 :=
    (domCondPartition_pos hs β D W).ne'
  have hnum : (∫ u_in : Subtype (domIntLinkPred M D) → G,
        wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          (Φ (patchDomLinks M D u_in W) - c) ∂(domLinkHaar G M D)) =
      (∫ u_in : Subtype (domIntLinkPred M D) → G,
        wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)) -
      c * ∫ u_in : Subtype (domIntLinkPred M D) → G,
        wilsonBoltzmann4D s β (patchDomLinks M D u_in W) ∂(domLinkHaar G M D) := by
    have h1 : (∫ u_in : Subtype (domIntLinkPred M D) → G,
          wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
            (Φ (patchDomLinks M D u_in W) - c) ∂(domLinkHaar G M D)) =
        ∫ u_in : Subtype (domIntLinkPred M D) → G,
          (wilsonBoltzmann4D s β (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W) -
            c * wilsonBoltzmann4D s β (patchDomLinks M D u_in W)) ∂(domLinkHaar G M D) :=
      integral_congr_ae (Eventually.of_forall fun u_in ↦ by ring)
    rw [h1, integral_sub hint1 hint2, integral_const_mul]
  unfold domCondExpect domCondPartition
  rw [hnum, sub_div, mul_div_cancel_right₀ _ hZne]

omit [T2Space G] [SecondCountableTopology G] in
private lemma domCondExpect_shift {s : G → ℝ} (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M))) (v : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) :
    domCondExpect G s β M (D.image (· + v)) (fun U ↦ Φ (shiftConfig (-v) U)) (shiftConfig v W) =
      domCondExpect G s β M D Φ W := by
  have hpred_iff : ∀ e : Link4D (cube4 M),
      domIntLinkPred M (D.image (· + v)) (e.1 + v, e.2) ↔ domIntLinkPred M D e := fun e ↦ by
    unfold domIntLinkPred linkInUnitCube4D
    constructor
    · intro h x hnx ⟨h1, h2⟩
      apply h (x + v) (fun hx ↦ hnx (by
        rcases Finset.mem_image.mp hx with ⟨x', hx', heq⟩
        rwa [← add_right_cancel heq]))
      refine ⟨by simp [h1], fun ρ hρ ↦ ?_⟩
      rcases h2 ρ hρ with ha | hb
      · left; simp [ha]
      · right; simp [hb]; ring
    · intro h y hny ⟨h1, h2⟩
      apply h (y - v) (fun hx ↦ hny (Finset.mem_image.mpr ⟨y - v, hx, sub_add_cancel y v⟩))
      refine ⟨by simp only [Pi.sub_apply]; exact eq_sub_of_add_eq h1, fun ρ hρ ↦ ?_⟩
      rcases h2 ρ hρ with ha | hb
      · left; simp only [Pi.sub_apply]; exact eq_sub_of_add_eq ha
      · right; simp only [Pi.sub_apply]
        have hb' : e.1 ρ + v ρ = y ρ + 1 := hb
        linear_combination hb'
  let e_sub : Subtype (domIntLinkPred M D) ≃ Subtype (domIntLinkPred M (D.image (· + v))) :=
    { toFun := fun q ↦ ⟨(q.1.1 + v, q.1.2), (hpred_iff q.1).mpr q.2⟩
      invFun := fun q ↦ ⟨(q.1.1 - v, q.1.2), (hpred_iff (q.1.1 - v, q.1.2)).mp (by
        have hlink : ((q.1.1 - v + v, q.1.2) : Link4D (cube4 M)) = q.1 :=
          Prod.ext (sub_add_cancel q.1.1 v) rfl
        change domIntLinkPred M (D.image (· + v)) (q.1.1 - v + v, q.1.2)
        rw [hlink]; exact q.2)⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext (add_sub_cancel_right q.1.1 v) rfl)
      right_inv := fun q ↦ Subtype.ext (Prod.ext (sub_add_cancel q.1.1 v) rfl) }
  let me := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e_sub
  have hmp : MeasurePreserving me (domLinkHaar G M D) (domLinkHaar G M (D.image (· + v))) := by
    dsimp only [me]; unfold domLinkHaar
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e_sub
  have hpatch_eq : ∀ u_in : Subtype (domIntLinkPred M D) → G,
      patchDomLinks M (D.image (· + v)) (me u_in) (shiftConfig v W) =
        shiftConfig v (patchDomLinks M D u_in W) := fun u_in ↦ by
    funext ⟨x, μ⟩
    have hxv : x - v + v = x := sub_add_cancel x v
    have hlink : ((x - v + v, μ) : Link4D (cube4 M)) = (x, μ) := by rw [hxv]
    have hiff : domIntLinkPred M (D.image (· + v)) (x, μ) ↔ domIntLinkPred M D (x - v, μ) := by
      rw [← hlink]; exact hpred_iff (x - v, μ)
    have hR : shiftConfig v (patchDomLinks M D u_in W) (x, μ) =
        patchDomLinks M D u_in W (x - v, μ) := by
      rw [← hlink]; exact shiftConfig_apply v (patchDomLinks M D u_in W) (x - v) μ
    have hW : shiftConfig v W (x, μ) = W (x - v, μ) := by
      rw [← hlink]; exact shiftConfig_apply v W (x - v) μ
    rw [hR]
    unfold patchDomLinks
    by_cases he : domIntLinkPred M (D.image (· + v)) (x, μ)
    · have he' : domIntLinkPred M D (x - v, μ) := hiff.mp he
      have hsub : (⟨(x, μ), he⟩ : Subtype (domIntLinkPred M (D.image (· + v)))) =
          e_sub ⟨(x - v, μ), he'⟩ := Subtype.ext (Prod.ext hxv.symm rfl)
      have hme : me u_in ⟨(x, μ), he⟩ = u_in ⟨(x - v, μ), he'⟩ := by
        rw [hsub]
        change Equiv.piCongrLeft (fun _ : Subtype (domIntLinkPred M (D.image (· + v))) ↦ G)
          e_sub u_in (e_sub ⟨(x - v, μ), he'⟩) = _
        exact Equiv.piCongrLeft_apply_apply
          (fun _ : Subtype (domIntLinkPred M (D.image (· + v))) ↦ G) e_sub u_in
          ⟨(x - v, μ), he'⟩
      rw [dite_eq_left he, dite_eq_left he', hme]
    · have he' : ¬ domIntLinkPred M D (x - v, μ) := fun h ↦ he (hiff.mpr h)
      rw [dite_eq_right he, dite_eq_right he', hW]
  have hshift_cancel : ∀ U : Link4D (cube4 M) → G, shiftConfig (-v) (shiftConfig v U) = U :=
    fun U ↦ shiftConfig_neg_shiftConfig_sdsm v U
  have hB_shift : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D s β (shiftConfig v U) = wilsonBoltzmann4D s β U := fun U ↦
    wilsonBoltzmann4D_shiftConfig s β v U
  unfold domCondExpect domCondPartition
  rw [← hmp.integral_comp' (f := me), ← hmp.integral_comp' (f := me)]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    dsimp only; rw [hpatch_eq u_in, hB_shift, hshift_cancel]
  · refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    dsimp only; rw [hpatch_eq u_in, hB_shift]

/-- **SDSM2a (`ymExpect4D_domCondExpect_tower`):**
    Exact `linkHaar4D G (cube4 M)` Fubini tower law for an arbitrary finite site domain `D`:
    for every measurable bounded `g` invariant under `patchDomLinks M D` and every continuous `f`,
    `ymExpect4D G s β (cube4 M) (fun U ↦ g U * f U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ g U * domCondExpect G s β M D f U)`. -/
theorem ymExpect4D_domCondExpect_tower
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M)))
    {g f : (Link4D (cube4 M) → G) → ℝ}
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bdd : ∀ U, |g U| ≤ Mg) (hf_cont : Continuous f)
    (hg_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ domIntLinkPred M D e → U₁ e = U₂ e) → g U₁ = g U₂) :
    ymExpect4D G s β (cube4 M) (fun U ↦ g U * f U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ g U * domCondExpect G s β M D f U) := by
  unfold ymExpect4D
  congr 1
  let P := domIntLinkPred M D
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D (cube4 M) ↦ G) P
  let μ_in := domLinkHaar G M D
  let μ_out : Measure ({e : Link4D (cube4 M) // ¬ P e} → G) := Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ_in := by dsimp only [μ_in]; unfold domLinkHaar; infer_instance
  have : IsProbabilityMeasure μ_out := by dsimp only [μ_out]; infer_instance
  have hmp : MeasurePreserving me.symm (μ_in.prod μ_out) (linkHaar4D G (cube4 M)) := by
    dsimp only [μ_in, μ_out]; unfold linkHaar4D domLinkHaar
    exact (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D (cube4 M) ↦ probHaar G) P).symm
  let liftOut : ({e : Link4D (cube4 M) // ¬ P e} → G) → (Link4D (cube4 M) → G) :=
    fun w_out ↦ me.symm (fun _ ↦ 1, w_out)
  have hme_patch : ∀ (u_in : Subtype P → G) (w_out : {e : Link4D (cube4 M) // ¬ P e} → G),
      me.symm (u_in, w_out) = patchDomLinks M D u_in (liftOut w_out) := fun u_in w_out ↦ by
    funext e
    by_cases he : P e <;>
      simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        patchDomLinks, liftOut, P, he]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h1 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ by
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h2 : (fun p : (Subtype P → G) × ({e' // ¬ P e'} → G) ↦ me.symm p e) =
          fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ by
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h2]; exact (continuous_apply (⟨e, he⟩ : {e' // ¬ P e'})).comp continuous_snd
  have hcond_cont := continuous_domCondExpect hs β D hf_cont
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  obtain ⟨MB, hMB⟩ := isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨Mc, hMc⟩ := isCompact_univ.exists_bound_of_continuousOn hcond_cont.continuousOn
  have hint_L : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (g (me.symm p) * f (me.symm p))) (μ_in.prod μ_out) := by
    refine Integrable.mono' (integrable_const (max MB 0 * (max Mg 0 * max Mf 0)))
      (((hB_cont.comp hsymm_cont).measurable.mul
        ((hg_meas.comp hsymm_cont.measurable).mul
          (hf_cont.comp hsymm_cont).measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
      (mul_le_mul (by rw [Real.norm_eq_abs]; exact (hg_bdd _).trans (le_max_left _ _))
        ((hMf _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
  have hint_R : Integrable (fun p ↦ wilsonBoltzmann4D s β (me.symm p) *
      (g (me.symm p) * domCondExpect G s β M D f (me.symm p))) (μ_in.prod μ_out) := by
    refine Integrable.mono' (integrable_const (max MB 0 * (max Mg 0 * max Mc 0)))
      (((hB_cont.comp hsymm_cont).measurable.mul
        ((hg_meas.comp hsymm_cont.measurable).mul
          (hcond_cont.comp hsymm_cont).measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul ((hMB _ (Set.mem_univ _)).trans (le_max_left _ _))
      (mul_le_mul (by rw [Real.norm_eq_abs]; exact (hg_bdd _).trans (le_max_left _ _))
        ((hMc _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
  rw [← hmp.map_eq, me.symm.measurableEmbedding.integral_map,
    me.symm.measurableEmbedding.integral_map,
    MeasureTheory.integral_prod_symm _ hint_L, MeasureTheory.integral_prod_symm _ hint_R]
  refine integral_congr_ae (Eventually.of_forall fun w_out ↦ ?_)
  dsimp only
  have hG_indep : ∀ u_in : Subtype P → G, g (me.symm (u_in, w_out)) = g (liftOut w_out) :=
    fun u_in ↦ hg_ext _ _ fun e he ↦ by rw [hme_patch]; simp [patchDomLinks, he]
  have hC_indep : ∀ u_in : Subtype P → G,
      domCondExpect G s β M D f (me.symm (u_in, w_out)) =
        domCondExpect G s β M D f (liftOut w_out) := fun u_in ↦ by
    have hp_eq : ∀ v_in : Subtype P → G,
        patchDomLinks M D v_in (me.symm (u_in, w_out)) =
          patchDomLinks M D v_in (liftOut w_out) := fun v_in ↦ by
      funext e
      by_cases he : domIntLinkPred M D e
      · simp only [patchDomLinks, he, ↓reduceDIte]
      · rw [hme_patch]; simp only [patchDomLinks, he, ↓reduceDIte]
    unfold domCondExpect domCondPartition; simp_rw [hp_eq]
  have hlhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (g (me.symm (u_in, w_out)) * f (me.symm (u_in, w_out))) ∂μ_in) =
      g (liftOut w_out) *
        ∫ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in (liftOut w_out)) *
          f (patchDomLinks M D u_in (liftOut w_out)) ∂μ_in := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (g (me.symm (u_in, w_out)) * f (me.symm (u_in, w_out))) =
        g (liftOut w_out) *
          (wilsonBoltzmann4D s β (patchDomLinks M D u_in (liftOut w_out)) *
            f (patchDomLinks M D u_in (liftOut w_out))) := fun u_in ↦ by
      rw [hG_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]
  have hrhs : (∫ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
        (g (me.symm (u_in, w_out)) * domCondExpect G s β M D f (me.symm (u_in, w_out))) ∂μ_in) =
      (g (liftOut w_out) * domCondExpect G s β M D f (liftOut w_out)) *
        domCondPartition G s β M D (liftOut w_out) := by
    have hpt : ∀ u_in, wilsonBoltzmann4D s β (me.symm (u_in, w_out)) *
          (g (me.symm (u_in, w_out)) * domCondExpect G s β M D f (me.symm (u_in, w_out))) =
        (g (liftOut w_out) * domCondExpect G s β M D f (liftOut w_out)) *
          wilsonBoltzmann4D s β (patchDomLinks M D u_in (liftOut w_out)) := fun u_in ↦ by
      rw [hG_indep u_in, hC_indep u_in, hme_patch u_in w_out]; ring
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hlhs, hrhs]
  unfold domCondExpect
  rw [mul_assoc, div_mul_cancel₀ _ (domCondPartition_pos hs β D (liftOut w_out)).ne']

omit [T2Space G] [SecondCountableTopology G] in
private lemma domCondExpect_congr_domTouch (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M]
    (D : Finset (Site4D (cube4 M))) {z : Site4D (cube4 M)} {R : ℕ}
    (hD_out : ∀ v ∈ D, torusInfDist M z v < 2 * R)
    {Φ : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {W₁ W₂ : Link4D (cube4 M) → G}
    (hW : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → W₁ e = W₂ e) :
    domCondExpect G s β M D Φ W₁ = domCondExpect G s β M D Φ W₂ := by
  let plaqTouch (p : Plaquette4D (cube4 M)) : Prop :=
    domIntLinkPred M D (p.1, p.2.1.1) ∨
    domIntLinkPred M D (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
    domIntLinkPred M D (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨
    domIntLinkPred M D (p.1, p.2.1.2)
  let P_in := Finset.univ.filter fun p ↦ plaqTouch p
  let B_in (U : Link4D (cube4 M) → G) : ℝ :=
    Real.exp (β * ∑ p ∈ P_in, s (plaquetteHolonomy4D U p))
  let B_out (U : Link4D (cube4 M) → G) : ℝ :=
    Real.exp (β * ∑ p ∈ Finset.univ \ P_in, s (plaquetteHolonomy4D U p))
  have hsplit : ∀ U, wilsonBoltzmann4D s β U = B_out U * B_in U := fun U ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    dsimp only [B_out, B_in]
    rw [← Real.exp_add, ← mul_add, Finset.sum_sdiff (Finset.subset_univ P_in)]
  have hBout_eq : ∀ u_in W, B_out (patchDomLinks M D u_in W) = B_out W := fun u_in W ↦ by
    dsimp only [B_out]; congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnt : ¬ plaqTouch p := fun ht ↦
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    dsimp only [plaqTouch] at hnt; push Not at hnt
    congr 1; unfold plaquetteHolonomy4D patchDomLinks
    simp only [hnt.1, hnt.2.1, hnt.2.2.1, hnt.2.2.2, ↓reduceDIte]
  have hfactor : ∀ W, domCondExpect G s β M D Φ W =
      (∫ u_in, B_in (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W)
        ∂(domLinkHaar G M D)) /
      (∫ u_in, B_in (patchDomLinks M D u_in W) ∂(domLinkHaar G M D)) := fun W ↦ by
    unfold domCondExpect domCondPartition
    have h1 : ∀ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) *
          Φ (patchDomLinks M D u_in W) =
        B_out W * (B_in (patchDomLinks M D u_in W) * Φ (patchDomLinks M D u_in W)) := fun u_in ↦ by
      rw [hsplit, hBout_eq]; ring
    have h2 : ∀ u_in, wilsonBoltzmann4D s β (patchDomLinks M D u_in W) =
        B_out W * B_in (patchDomLinks M D u_in W) := fun u_in ↦ by rw [hsplit, hBout_eq]
    simp_rw [h1, h2, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  rw [hfactor W₁, hfactor W₂]
  have hlink_eq : ∀ u_in (e : Link4D (cube4 M)), torusInfDist M z e.1 ≤ 2 * R + 1 →
      patchDomLinks M D u_in W₁ e = patchDomLinks M D u_in W₂ e := fun u_in e he ↦ by
    unfold patchDomLinks
    by_cases hd : domIntLinkPred M D e
    · simp only [hd, ↓reduceDIte]
    · simp only [hd, ↓reduceDIte, hW e he]
  have hΦ_eq : ∀ u_in, Φ (patchDomLinks M D u_in W₁) = Φ (patchDomLinks M D u_in W₂) :=
    fun u_in ↦ hΦ_loc _ _ fun e he ↦ hlink_eq u_in e he
  have hBin_eq : ∀ u_in, B_in (patchDomLinks M D u_in W₁) = B_in (patchDomLinks M D u_in W₂) := by
    intro u_in; dsimp only [B_in]; congr 2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have ht : plaqTouch p := (Finset.mem_filter.mp hp).2
    have hp1_le : torusInfDist M z p.1 ≤ 2 * R := by
      rcases ht with h1 | h2 | h3 | h4
      · have hm : torusInfDist M z p.1 < 2 * R := hD_out p.1 (linkInUnitCube4D_mem_dom h1)
        omega
      · have hm : torusInfDist M z (shiftSite4D p.1 p.2.1.1) < 2 * R :=
          hD_out _ (linkInUnitCube4D_mem_dom h2)
        have hs : torusInfDist M (shiftSite4D p.1 p.2.1.1) p.1 ≤ 1 := by
          rw [torusInfDist_symm]; exact torusInfDist_shiftSite4D_le_one p.1 p.2.1.1
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.1) p.1; omega
      · have hm : torusInfDist M z (shiftSite4D p.1 p.2.1.2) < 2 * R :=
          hD_out _ (linkInUnitCube4D_mem_dom h3)
        have hs : torusInfDist M (shiftSite4D p.1 p.2.1.2) p.1 ≤ 1 := by
          rw [torusInfDist_symm]; exact torusInfDist_shiftSite4D_le_one p.1 p.2.1.2
        have htr := torusInfDist_triangle z (shiftSite4D p.1 p.2.1.2) p.1; omega
      · have hm : torusInfDist M z p.1 < 2 * R := hD_out p.1 (linkInUnitCube4D_mem_dom h4)
        omega
    have hs1 : torusInfDist M z (shiftSite4D p.1 p.2.1.1) ≤ 2 * R + 1 := by
      have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.1)
      have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.1; omega
    have hs2 : torusInfDist M z (shiftSite4D p.1 p.2.1.2) ≤ 2 * R + 1 := by
      have htr := torusInfDist_triangle z p.1 (shiftSite4D p.1 p.2.1.2)
      have hs := torusInfDist_shiftSite4D_le_one p.1 p.2.1.2; omega
    have hp1_le' : torusInfDist M z p.1 ≤ 2 * R + 1 := by omega
    have hhol : plaquetteHolonomy4D (patchDomLinks M D u_in W₁) p =
        plaquetteHolonomy4D (patchDomLinks M D u_in W₂) p := by
      change patchDomLinks M D u_in W₁ (p.1, p.2.1.1) *
            patchDomLinks M D u_in W₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (patchDomLinks M D u_in W₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ *
            (patchDomLinks M D u_in W₁ (p.1, p.2.1.2))⁻¹ =
          patchDomLinks M D u_in W₂ (p.1, p.2.1.1) *
            patchDomLinks M D u_in W₂ (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (patchDomLinks M D u_in W₂ (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ *
            (patchDomLinks M D u_in W₂ (p.1, p.2.1.2))⁻¹
      rw [hlink_eq u_in (p.1, p.2.1.1) hp1_le',
        hlink_eq u_in (shiftSite4D p.1 p.2.1.1, p.2.1.2) hs1,
        hlink_eq u_in (shiftSite4D p.1 p.2.1.2, p.2.1.1) hs2,
        hlink_eq u_in (p.1, p.2.1.2) hp1_le']
    rw [hhol]
  simp_rw [hBin_eq, hΦ_eq]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma sdsm2_ED_inter_Gall_ext
    {s : G → ℝ} (_hs : Continuous s) (δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (_hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (D : Fin k → Finset (Site4D (cube4 M)))
    (hD_out : ∀ i v, v ∈ D i → torusInfDist M (x i) v < 2 * R)
    (i : Fin k) (U₁ U₂ : Link4D (cube4 M) → G)
    (hU : ∀ e : Link4D (cube4 M), ¬ domIntLinkPred M (D i) e → U₁ e = U₂ e) :
    let E_D : Set (Link4D (cube4 M) → G) := {U | ∀ j : Fin k, roughStopDom s δ₀ M (x j) R U = D j}
    let G_all : Set (Link4D (cube4 M) → G) := ⋂ j : Fin k, roughSpanGoodEvent s δ₀ M (x j) R
    (E_D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U₁ =
      (E_D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
  intro E_D G_all
  have hD_iff : ∀ W₁ W₂ : Link4D (cube4 M) → G,
      (∀ e, ¬ domIntLinkPred M (D i) e → W₁ e = W₂ e) →
      W₁ ∈ E_D ∩ G_all → W₂ ∈ E_D ∩ G_all := by
    intro W₁ W₂ hW ⟨hW1D, hW1G⟩
    have hW2_eq : W₂ = patchDomLinks M (D i) (fun e ↦ W₂ e.1) W₁ := by
      ext e; unfold patchDomLinks
      by_cases he : domIntLinkPred M (D i) e
      · simp only [he, ↓reduceDIte]
      · simp only [he, ↓reduceDIte]; exact (hW e he).symm
    have hreach_i : roughOuterReachOf M (x i) R (roughSiteFinset s δ₀ M W₂) =
        roughOuterReachOf M (x i) R (roughSiteFinset s δ₀ M W₁) := by
      refine roughOuterReachOf_eq_of_ext_eq hM (x i) _ _ fun y hny ↦ ?_
      have hny' : y ∉ D i := by rw [← hW1D i]; exact hny
      rw [hW2_eq, mem_roughSiteFinset_iff, mem_roughSiteFinset_iff,
        plaqCubeCellField_patchDomLinks_ext s (D i) _ W₁ hny']
    have hreach_ne : ∀ j : Fin k, j ≠ i →
        roughOuterReachOf M (x j) R (roughSiteFinset s δ₀ M W₂) =
          roughOuterReachOf M (x j) R (roughSiteFinset s δ₀ M W₁) := fun j hji ↦ by
      refine roughOuterReachOf_congr_ball (x j) _ _ fun y hy ↦ ?_
      have hy_notDi : y ∉ D i := fun hyDi ↦ by
        have h1 := hD_out i y hyDi
        have htr := torusInfDist_triangle (x i) y (x j)
        rw [torusInfDist_symm M y (x j)] at htr
        have hs_ij := hsep i j (Ne.symm hji); omega
      rw [hW2_eq, mem_roughSiteFinset_iff, mem_roughSiteFinset_iff,
        plaqCubeCellField_patchDomLinks_ext s (D i) _ W₁ hy_notDi]
    have hreach_all : ∀ j : Fin k,
        roughOuterReachOf M (x j) R (roughSiteFinset s δ₀ M W₂) =
          roughOuterReachOf M (x j) R (roughSiteFinset s δ₀ M W₁) := fun j ↦ by
      by_cases hji : j = i
      · rw [hji]; exact hreach_i
      · exact hreach_ne j hji
    refine ⟨fun j ↦ ?_, Set.mem_iInter.mpr fun j ↦ ?_⟩
    · have hr := hreach_all j
      unfold roughStopDom roughStopDomOf roughOuterShellOf roughOuterExtOf
      rw [hr]; exact hW1D j
    · have hr := hreach_all j
      change ∀ w ∈ roughOuterReachOf M (x j) R (roughSiteFinset s δ₀ M W₂),
        R < torusInfDist M (x j) w
      rw [hr]; exact Set.mem_iInter.mp hW1G j
  have hiff : U₁ ∈ E_D ∩ G_all ↔ U₂ ∈ E_D ∩ G_all :=
    ⟨hD_iff U₁ U₂ hU, hD_iff U₂ U₁ fun e he ↦ (hU e he).symm⟩
  by_cases h1 : U₁ ∈ E_D ∩ G_all
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]

private lemma sdsm2_fixed_tuple_good_eq
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (f : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_loc : ∀ i U₁ U₂,
      (∀ e : Link4D (cube4 M), torusInfDist M (x i) e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      f i U₁ = f i U₂)
    (D : Fin k → Finset (Site4D (cube4 M)))
    (hD_out : ∀ i v, v ∈ D i → torusInfDist M (x i) v < 2 * R) :
    let E_D : Set (Link4D (cube4 M) → G) := {U | ∀ j : Fin k, roughStopDom s δ₀ M (x j) R U = D j}
    let G_all : Set (Link4D (cube4 M) → G) := ⋂ j : Fin k, roughSpanGoodEvent s δ₀ M (x j) R
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (E_D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (E_D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U) := by
  intro E_D G_all
  have hED_eq : E_D = ⋂ j : Fin k,
      {U : Link4D (cube4 M) → G | roughStopDom s δ₀ M (x j) R U = D j} := by
    ext U
    exact ⟨fun h ↦ Set.mem_iInter.mpr h, fun h ↦ Set.mem_iInter.mp h⟩
  have hED_meas : MeasurableSet (E_D ∩ G_all) := by
    rw [hED_eq]
    exact (MeasurableSet.iInter fun i ↦
      (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.2.1 (D i)).inter
      (MeasurableSet.iInter fun i ↦
        (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.1)
  have hdisj_link : ∀ {i j : Fin k}, i ≠ j → ∀ e : Link4D (cube4 M),
      torusInfDist M (x j) e.1 ≤ 2 * R + 1 → ¬ domIntLinkPred M (D i) e := by
    intro i j hij e hej hei
    have hvi : torusInfDist M (x i) e.1 < 2 * R := hD_out i e.1 (linkInUnitCube4D_mem_dom hei)
    have htr := torusInfDist_triangle (x i) e.1 (x j)
    rw [torusInfDist_symm M e.1 (x j)] at htr
    have hs_ij := hsep i j hij; omega
  have hgen : ∀ (S : Finset (Fin k)) (g : (Link4D (cube4 M) → G) → ℝ),
      Measurable g → (∃ Mg : ℝ, ∀ U, |g U| ≤ Mg) →
      (∀ i ∈ S, ∀ U₁ U₂,
        (∀ e, ¬ domIntLinkPred M (D i) e → U₁ e = U₂ e) → g U₁ = g U₂) →
      ymExpect4D G s β (cube4 M) (fun U ↦ g U * ∏ i ∈ S, f i U) =
        ymExpect4D G s β (cube4 M)
          (fun U ↦ g U * ∏ i ∈ S, domCondExpect G s β M (D i) (f i) U) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro g _ _ _; simp only [Finset.prod_empty]
    | @insert i₀ S' hi₀ ih =>
      intro g hg_meas ⟨Mg, hg_bdd⟩ hg_ext
      have hrew1 : (fun U ↦ g U * ∏ i ∈ insert i₀ S', f i U) =
          fun U ↦ (g U * ∏ j ∈ S', f j U) * f i₀ U := funext fun U ↦ by
        rw [Finset.prod_insert hi₀]; ring
      have hprod_cont : Continuous (fun U ↦ ∏ j ∈ S', f j U) :=
        continuous_finsetProd S' fun j _ ↦ hf_cont j
      obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hprod_cont.continuousOn
      have hstep1 := ymExpect4D_domCondExpect_tower hs β (D i₀)
        (g := fun U ↦ g U * ∏ j ∈ S', f j U) (f := f i₀)
        (hg_meas.mul hprod_cont.measurable)
        (Mg := max Mg 0 * max Mp 0)
        (fun U ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hg_bdd U).trans (le_max_left _ _))
            (by rw [← Real.norm_eq_abs]; exact (hMp U (Set.mem_univ _)).trans (le_max_left _ _))
            (abs_nonneg _) (le_max_right _ _))
        (hf_cont i₀) fun U₁ U₂ hU ↦ by
          have hg := hg_ext i₀ (Finset.mem_insert_self i₀ S') U₁ U₂ hU
          have hp : (∏ j ∈ S', f j U₁) = ∏ j ∈ S', f j U₂ := Finset.prod_congr rfl fun j hj ↦
            hf_loc j U₁ U₂ fun e hej ↦
              hU e (hdisj_link (i := i₀) (j := j) (fun h ↦ hi₀ (by rw [h]; exact hj)) e hej)
          rw [hg, hp]
      rw [hrew1, hstep1]
      have hrew2 : (fun U ↦ (g U * ∏ j ∈ S', f j U) * domCondExpect G s β M (D i₀) (f i₀) U) =
          fun U ↦ (g U * domCondExpect G s β M (D i₀) (f i₀) U) * ∏ j ∈ S', f j U :=
        funext fun _ ↦ by ring
      have hrew3 : (fun U ↦ (g U * domCondExpect G s β M (D i₀) (f i₀) U) *
            ∏ j ∈ S', domCondExpect G s β M (D j) (f j) U) =
          fun U ↦ g U * ∏ i ∈ insert i₀ S', domCondExpect G s β M (D i) (f i) U :=
        funext fun U ↦ by rw [Finset.prod_insert hi₀]; ring
      have hc0_cont := continuous_domCondExpect hs β (D i₀) (hf_cont i₀)
      obtain ⟨Mc, hMc⟩ := isCompact_univ.exists_bound_of_continuousOn hc0_cont.continuousOn
      rw [hrew2, ih (fun U ↦ g U * domCondExpect G s β M (D i₀) (f i₀) U)
        (hg_meas.mul hc0_cont.measurable)
        ⟨max Mg 0 * max Mc 0, fun U ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hg_bdd U).trans (le_max_left _ _))
            (by rw [← Real.norm_eq_abs]; exact (hMc U (Set.mem_univ _)).trans (le_max_left _ _))
            (abs_nonneg _) (le_max_right _ _)⟩
        fun j hj U₁ U₂ hU ↦ by
          have hg := hg_ext j (Finset.mem_insert_of_mem hj) U₁ U₂ hU
          have hc := domCondExpect_congr_domTouch s β (D i₀) (hD_out i₀) (hf_loc i₀)
            fun e hei₀ ↦
              hU e (hdisj_link (i := j) (j := i₀) (fun h ↦ hi₀ (by rw [← h]; exact hj)) e hei₀)
          rw [hg, hc], hrew3]
  exact hgen Finset.univ ((E_D ∩ G_all).indicator fun _ ↦ (1 : ℝ))
    (measurable_const.indicator hED_meas)
    ⟨1, fun U ↦ by by_cases h : U ∈ E_D ∩ G_all <;> simp [h]⟩
    fun i _ ↦ sdsm2_ED_inter_Gall_ext hs δ₀ hR hM x hsep D hD_out i

/-- **SDSM2b (`ymExpect4D_kPoint_stoppingDom_factorization`):**
    Exact `k`-point pairwise-disjoint stopping-domain factorization on bare 4D Wilson `ymExpect4D`:
    for every `k`-tuple `x : Fin k → Site4D (cube4 M)` separated by
    `4 * R + 4 ≤ torusInfDist M (x i) (x j)` (`1 ≤ R`, `4 * R + 4 ≤ M`) and local continuous
    observables `f i` reading links in `torusInfDist M (x i) e.1 ≤ 2 * R + 1`,
    `ymExpect4D ... (fun U ↦ 1_{⋂ i, G_span(x i, R)} U * ∏ i, f i U) =
      ymExpect4D ... (fun U ↦ 1_{⋂ i, G_span(x i, R)} U *
        ∏ i, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U)`. -/
theorem ymExpect4D_kPoint_stoppingDom_factorization
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (f : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_loc : ∀ i U₁ U₂,
      (∀ e : Link4D (cube4 M), torusInfDist M (x i) e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      f i U₁ = f i U₂) :
    let G_all : Set (Link4D (cube4 M) → G) := ⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R
    ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U) := by
  classical
  intro G_all
  let Adm : Finset (Fin k → Finset (Site4D (cube4 M))) :=
    Finset.univ.filter fun D ↦
      (∀ i v, v ∈ D i → torusInfDist M (x i) v < 2 * R) ∧
      (∀ i u, torusInfDist M (x i) u < R → u ∈ D i)
  let E_D (D : Fin k → Finset (Site4D (cube4 M))) : Set (Link4D (cube4 M) → G) :=
    {U | ∀ i : Fin k, roughStopDom s δ₀ M (x i) R U = D i}
  have hGall_meas : MeasurableSet G_all :=
    MeasurableSet.iInter fun i ↦
      (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.1
  have hED_meas : ∀ D, MeasurableSet (E_D D ∩ G_all) := fun D ↦ by
    have hED_eq : E_D D = ⋂ i : Fin k,
        {U : Link4D (cube4 M) → G | roughStopDom s δ₀ M (x i) R U = D i} := by
      ext U
      exact ⟨fun h ↦ Set.mem_iInter.mpr h, fun h ↦ Set.mem_iInter.mp h⟩
    rw [hED_eq]
    exact (MeasurableSet.iInter fun i ↦
      (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.2.1 (D i)).inter
      hGall_meas
  have hpart_ind : ∀ U : Link4D (cube4 M) → G,
      G_all.indicator (fun _ ↦ (1 : ℝ)) U =
        ∑ D ∈ Adm, (E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    by_cases hU : U ∈ G_all
    · rw [Set.indicator_of_mem hU]
      let D₀ : Fin k → Finset (Site4D (cube4 M)) := fun i ↦ roughStopDom s δ₀ M (x i) R U
      have hD0_Adm : D₀ ∈ Adm := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i v hv ↦ ?_, fun i u hu ↦ ?_⟩
        · exact ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.1 U
            (Set.mem_iInter.mp hU i)).2.1 v hv
        · exact ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.1 U
            (Set.mem_iInter.mp hU i)).1 u hu
      rw [Finset.sum_eq_single D₀]
      · have hmem : U ∈ E_D D₀ ∩ G_all := ⟨fun _ ↦ rfl, hU⟩
        rw [Set.indicator_of_mem hmem]
      · intro D _ hne
        rw [Set.indicator_of_notMem]
        rintro ⟨hD, _⟩; exact hne (funext fun i ↦ (hD i).symm)
      · intro hnot; exact absurd hD0_Adm hnot
    · rw [Set.indicator_of_notMem hU]
      exact (Finset.sum_eq_zero fun D _ ↦ Set.indicator_of_notMem (fun h ↦ hU h.2) _).symm
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hprod_f_cont : Continuous (fun U ↦ ∏ i : Fin k, f i U) :=
    continuous_finsetProd Finset.univ fun i _ ↦ hf_cont i
  have hL_sum : ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) =
      ∑ D ∈ Adm, ymExpect4D G s β (cube4 M)
        (fun U ↦ (E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) := by
    unfold ymExpect4D
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U *
          (G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U)) =
        fun U ↦ ∑ D ∈ Adm, wilsonBoltzmann4D s β U *
          ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U) := funext fun U ↦ by
      rw [hpart_ind U, Finset.sum_mul, Finset.mul_sum]
    have hint : ∀ D ∈ Adm, Integrable (fun U ↦ wilsonBoltzmann4D s β U *
          ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U))
        (linkHaar4D G (cube4 M)) := fun D _ ↦ by
      have heq : (fun U ↦ wilsonBoltzmann4D s β U *
            ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f i U)) =
          (E_D D ∩ G_all).indicator (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, f i U) :=
        funext fun U ↦ by by_cases h : U ∈ E_D D ∩ G_all <;> simp [h]
      rw [heq]
      exact ((hB_cont.mul hprod_f_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hED_meas D)
    rw [hpt, integral_finsetSum Adm hint, Finset.sum_div]
  have hR_sum : ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U) =
      ∑ D ∈ Adm, ymExpect4D G s β (cube4 M)
        (fun U ↦ (E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U) := by
    unfold ymExpect4D
    have hpt : (fun U ↦ wilsonBoltzmann4D s β U *
          (G_all.indicator (fun _ ↦ (1 : ℝ)) U *
            ∏ i : Fin k, domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f i) U)) =
        fun U ↦ ∑ D ∈ Adm, wilsonBoltzmann4D s β U *
          ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U *
            ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U) := funext fun U ↦ by
      rw [hpart_ind U, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      by_cases h : U ∈ E_D D ∩ G_all
      · rw [Set.indicator_of_mem h]
        congr 2; refine Finset.prod_congr rfl fun i _ ↦ by rw [h.1 i]
      · simp [h]
    have hint : ∀ D ∈ Adm, Integrable (fun U ↦ wilsonBoltzmann4D s β U *
          ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U *
            ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U))
        (linkHaar4D G (cube4 M)) := fun D _ ↦ by
      have hc_prod : Continuous (fun U ↦ ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U) :=
        continuous_finsetProd Finset.univ fun i _ ↦ continuous_domCondExpect hs β (D i) (hf_cont i)
      have heq : (fun U ↦ wilsonBoltzmann4D s β U *
            ((E_D D ∩ G_all).indicator (fun _ ↦ (1 : ℝ)) U *
              ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U)) =
          (E_D D ∩ G_all).indicator (fun U ↦ wilsonBoltzmann4D s β U *
            ∏ i : Fin k, domCondExpect G s β M (D i) (f i) U) :=
        funext fun U ↦ by by_cases h : U ∈ E_D D ∩ G_all <;> simp [h]
      rw [heq]
      exact ((hB_cont.mul hc_prod).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hED_meas D)
    rw [hpt, integral_finsetSum Adm hint, Finset.sum_div]
  rw [hL_sum, hR_sum]
  exact Finset.sum_congr rfl fun D hD ↦
    sdsm2_fixed_tuple_good_eq hs β δ₀ hR hM x hsep f hf_cont hf_loc D (Finset.mem_filter.mp hD).2.1

/-- **Centered Stopping-Domain Conditional Field (`stopCondCentred`):**
    Conditional expectation of `ψ z` inside the exact stopping domain `roughStopDom s δ₀ M z R U`
    (whose outer separating shell `roughOuterShell` is 100% small-field) minus `fieldMean ψ`. -/
def stopCondCentred (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β δ₀ : ℝ) (M : ℕ) [NeZero M] (z : Site4D (cube4 M)) (R : ℕ)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (U : Link4D (cube4 M) → G) : ℝ :=
  domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U - fieldMean s β (cube4 M) ψ

private lemma log_finset_prod_pos {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 < f i) :
    Real.log (∏ i ∈ S, f i) = ∑ i ∈ S, Real.log (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.log_one]
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a S')
    have hS'_pos : 0 < ∏ i ∈ S', f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.log_mul ha_pos.ne' hS'_pos.ne', ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fin_prod_le_avg_pow {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∏ i : Fin k, a i) ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (a i) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hzero : ∃ i₀ : Fin k, a i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀]
    exact mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (ha i) k)
  · push Not at hzero
    have hpos : ∀ i, 0 < a i := fun i ↦ lt_of_le_of_ne (ha i) (Ne.symm (hzero i))
    have hsum_pos : 0 < ∑ i : Fin k, (a i) ^ k :=
      Finset.sum_pos (fun i _ ↦ pow_pos (hpos i) k) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    set S : ℝ := (k : ℝ)⁻¹ * ∑ i : Fin k, (a i) ^ k
    have hS_pos : 0 < S := mul_pos (inv_pos.mpr hk_pos) hsum_pos
    have hlog_sum : ∑ i : Fin k, Real.log ((a i) ^ k / S) ≤ 0 := by
      calc ∑ i : Fin k, Real.log ((a i) ^ k / S)
          ≤ ∑ i : Fin k, ((a i) ^ k / S - 1) :=
            Finset.sum_le_sum fun i _ ↦
              Real.log_le_sub_one_of_pos (div_pos (pow_pos (hpos i) k) hS_pos)
        _ = (∑ i : Fin k, (a i) ^ k) / S - (k : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ = 0 := by dsimp only [S]; field_simp [hk_pos.ne', hsum_pos.ne']; ring
    have hprod_pos : 0 < ∏ i : Fin k, (a i) ^ k / S :=
      Finset.prod_pos fun i _ ↦ div_pos (pow_pos (hpos i) k) hS_pos
    have hprod_le1 : (∏ i : Fin k, (a i) ^ k / S) ≤ 1 := by
      rw [← Real.exp_log hprod_pos,
        log_finset_prod_pos Finset.univ fun i _ ↦ div_pos (pow_pos (hpos i) k) hS_pos]
      exact (Real.exp_le_exp.mpr hlog_sum).trans_eq Real.exp_zero
    have hprod_rew : (∏ i : Fin k, (a i) ^ k / S) = (∏ i : Fin k, a i) ^ k / S ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod_rew, div_le_one (pow_pos hS_pos k)] at hprod_le1
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) hS_pos.le hprod_le1

private lemma measurable_stopCondCentred
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ_cont : Continuous (ψ z)) :
    Measurable (stopCondCentred G s β δ₀ M z R ψ) := by
  classical
  have h1 : (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) =
      fun U ↦ ∑ D : Finset (Site4D (cube4 M)),
        ({V | roughStopDom s δ₀ M z R V = D}).indicator
          (domCondExpect G s β M D (ψ z)) U := funext fun U ↦ by
    rw [Finset.sum_eq_single (roughStopDom s δ₀ M z R U)]
    · have hmem : U ∈ {V : Link4D (cube4 M) → G |
          roughStopDom s δ₀ M z R V = roughStopDom s δ₀ M z R U} := rfl
      rw [Set.indicator_of_mem hmem]
    · intro D _ hne
      have hnot : U ∉ {V : Link4D (cube4 M) → G | roughStopDom s δ₀ M z R V = D} :=
        fun h ↦ hne (Eq.symm h)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm : Measurable (fun U ↦ domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U) := by
    rw [h1]
    exact Finset.measurable_sum Finset.univ fun D _ ↦
      (continuous_domCondExpect hs β D hψ_cont).measurable.indicator
        ((roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.1 D)
  exact hm.sub measurable_const

private lemma abs_stopCondCentred_le
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_contz : Continuous (ψ z))
    {B_raw : ℝ} (hB0 : ∀ U, |ψ 0 U| ≤ B_raw) (hBz : ∀ U, |ψ z U| ≤ B_raw)
    (U : Link4D (cube4 M) → G) :
    |stopCondCentred G s β δ₀ M z R ψ U| ≤ 2 * B_raw := by
  have hμ : |fieldMean s β (cube4 M) ψ| ≤ B_raw :=
    (Peristrophe.abs_ymExpect4D_le hs β (ψ 0) continuous_const hB0).trans_eq
      (WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) B_raw)
  have hd : |domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U| ≤ B_raw :=
    abs_domCondExpect_le hs β _ hψ_contz hBz U
  unfold stopCondCentred
  calc |domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U - fieldMean s β (cube4 M) ψ|
      ≤ |domCondExpect G s β M (roughStopDom s δ₀ M z R U) (ψ z) U| +
        |fieldMean s β (cube4 M) ψ| := abs_sub _ _
    _ ≤ B_raw + B_raw := add_le_add hd hμ
    _ = 2 * B_raw := by ring

private lemma stopCondCentred_shift
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (z v : Site4D (cube4 M))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_shift : ∀ (x w : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + w) (shiftConfig w U) = ψ x U)
    (U : Link4D (cube4 M) → G) :
    stopCondCentred G s β δ₀ M (z + v) R ψ (shiftConfig v U) =
      stopCondCentred G s β δ₀ M z R ψ U := by
  unfold stopCondCentred
  have hsh := (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM z).2.2.2.2.2.2 v U
  rw [hsh.1]
  have hobs : ψ (z + v) = fun W ↦ ψ z (shiftConfig (-v) W) := funext fun W ↦ by
    have h := hψ_shift z v (shiftConfig (-v) W)
    have hsc : shiftConfig v (shiftConfig (-v) W) = W := shiftConfig_shiftConfig_neg_sdsm v W
    rwa [hsc] at h
  rw [hobs, domCondExpect_shift β _ v (ψ z) U]

private lemma ymExpect4D_stopCondCentred_single_moment_le
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont0 : Continuous (ψ 0)) {B_raw : ℝ} (hB_nn : 0 ≤ B_raw) (hB0 : ∀ U, |ψ 0 U| ≤ B_raw)
    {θ M_mgf : ℝ} (hθ : 0 < θ)
    (hmgf_shell : ymExpect4D G s β (cube4 M)
      (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
        (fun U ↦ Real.exp (θ * |stopCondCentred G s β δ₀ M 0 R ψ U|))) ≤ M_mgf) :
    ymExpect4D G s β (cube4 M)
      (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
        (fun U ↦ |stopCondCentred G s β δ₀ M 0 R ψ U| ^ k)) ≤
      M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k := by
  let G0 := roughSpanGoodEvent s δ₀ M 0 R
  let Y := stopCondCentred G s β δ₀ M 0 R ψ
  have hG0_meas : MeasurableSet G0 :=
    (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM 0).2.2.2.2.1
  have hY_meas : Measurable Y := measurable_stopCondCentred hs β δ₀ hR hM 0 ψ hψ_cont0
  have hY_bdd : ∀ U, |Y U| ≤ 2 * B_raw :=
    fun U ↦ abs_stopCondCentred_le hs β δ₀ 0 ψ hψ_cont0 hB0 hB0 U
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let c : ℝ := (Nat.factorial k : ℝ) * θ⁻¹ ^ k
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hpt : ∀ U, wilsonBoltzmann4D s β U * G0.indicator (fun W ↦ |Y W| ^ k) U ≤
      c * (wilsonBoltzmann4D s β U * G0.indicator (fun W ↦ Real.exp (θ * |Y W|)) U) := by
    intro U
    by_cases hU : U ∈ G0
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
      have hexp := Real.pow_div_factorial_le_exp (θ * |Y U|) (by positivity) k
      have hpow : |Y U| ^ k ≤ c * Real.exp (θ * |Y U|) := by
        have h1 : (θ * |Y U|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (θ * |Y U|) :=
          ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
        have h2 : |Y U| ^ k = θ⁻¹ ^ k * (θ * |Y U|) ^ k := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ.ne', one_pow, one_mul]
        rw [h2]
        calc θ⁻¹ ^ k * (θ * |Y U|) ^ k
            ≤ θ⁻¹ ^ k * ((Nat.factorial k : ℝ) * Real.exp (θ * |Y U|)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = c * Real.exp (θ * |Y U|) := by dsimp only [c]; ring
      have hm := mul_le_mul_of_nonneg_left hpow (wilsonBoltzmann4D_pos s β U).le
      linarith
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero, mul_zero]
  have hint_L : Integrable (fun U ↦ wilsonBoltzmann4D s β U * G0.indicator (fun W ↦ |Y W| ^ k) U)
      (linkHaar4D G (cube4 M)) := by
    refine Integrable.mono' (hB_int.mul_const ((2 * B_raw) ^ k))
      ((hB_cont.measurable.mul ((hY_meas.abs.pow_const k).indicator hG0_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ G0
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd U) k
    · rw [Set.indicator_of_notMem hU, abs_zero]
      exact pow_nonneg (mul_nonneg zero_le_two hB_nn) k
  have hint_R : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        G0.indicator (fun W ↦ Real.exp (θ * |Y W|)) U) (linkHaar4D G (cube4 M)) := by
    refine Integrable.mono' (hB_int.mul_const (Real.exp (θ * (2 * B_raw))))
      ((hB_cont.measurable.mul
        (((Real.continuous_exp.measurable.comp
          (measurable_const.mul hY_meas.abs))).indicator hG0_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ G0
    · rw [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_bdd U) hθ.le)
    · rw [Set.indicator_of_notMem hU, abs_zero]; exact (Real.exp_pos _).le
  have hstep : ymExpect4D G s β (cube4 M) (G0.indicator fun W ↦ |Y W| ^ k) ≤
      c * ymExpect4D G s β (cube4 M) (G0.indicator fun W ↦ Real.exp (θ * |Y W|)) := by
    unfold ymExpect4D
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    calc ∫ U, wilsonBoltzmann4D s β U * G0.indicator (fun W ↦ |Y W| ^ k) U
            ∂(linkHaar4D G (cube4 M))
        ≤ ∫ U, c * (wilsonBoltzmann4D s β U * G0.indicator (fun W ↦ Real.exp (θ * |Y W|)) U)
            ∂(linkHaar4D G (cube4 M)) :=
          integral_mono hint_L (hint_R.const_mul c) hpt
      _ = _ := integral_const_mul c _
  calc ymExpect4D G s β (cube4 M) (G0.indicator fun W ↦ |Y W| ^ k)
      ≤ c * ymExpect4D G s β (cube4 M) (G0.indicator fun W ↦ Real.exp (θ * |Y W|)) := hstep
    _ ≤ c * M_mgf := mul_le_mul_of_nonneg_left hmgf_shell hc_nn
    _ = M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k := by dsimp only [c]; ring

/-- **SDSM2c (`ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf`):**
    Sound sub-exponential MGF discharge on bare 4D Wilson `ymExpect4D` (replacing the refuted
    uniform sup-norm `hosc_shell` of `§44` per `#395`/`#397`/`#399`/`§45`): from the stopping-shell
    MGF bound `ymExpect4D (1_{G_span(0, R)} * exp(θ * |stopCondCentred 0 R ψ|)) ≤ M_mgf`
    (`0 < θ`, `1 ≤ k`, pairwise separation `4 * R + 4 ≤ torusInfDist (x i) (x j)`), proves BOTH:
    1. Single-site `k`-th moment `ymExpect4D (1_{G_span(0, R)} * |stopCondCentred 0 R ψ|^k) ≤
       M_mgf * k! * θ⁻¹^k`;
    2. Exact `k`-point good-event correlation bound
       `|ymExpect4D (1_{⋂ i, G_span(x i, R)} * ∏ i, centred ψ (x i))| ≤ M_mgf * k! * θ⁻¹^k`
       via exact stopping-domain factorization (`SDSM2b`) + elementary AM-GM + `shiftConfig`
       invariance (linear `k!`, ZERO `(k!)²` loss!). -/
theorem ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf
    {s : G → ℝ} (hs : Continuous s) (β δ₀ : ℝ) {M R k : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) (hk : 1 ≤ k)
    (x : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → 4 * R + 4 ≤ torusInfDist M (x i) (x j))
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (z v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (z + v) (shiftConfig v U) = ψ z U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) →
      ψ z U₁ = ψ z U₂)
    {B_raw θ M_mgf : ℝ} (hB_nn : 0 ≤ B_raw) (hψ_bdd : ∀ U, |ψ 0 U| ≤ B_raw) (hθ : 0 < θ)
    (hmgf_shell : ymExpect4D G s β (cube4 M)
      (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
        (fun U ↦ Real.exp (θ * |stopCondCentred G s β δ₀ M 0 R ψ U|))) ≤ M_mgf) :
    let G_all : Set (Link4D (cube4 M) → G) := ⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (x i) R
    ymExpect4D G s β (cube4 M)
        (Set.indicator (roughSpanGoodEvent s δ₀ M 0 R)
          (fun U ↦ |stopCondCentred G s β δ₀ M 0 R ψ U| ^ k)) ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k ∧
      |ymExpect4D G s β (cube4 M)
          (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U *
            ∏ i : Fin k, centred s β (cube4 M) ψ (x i) U)| ≤
        M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k := by
  intro G_all
  have hsingle := ymExpect4D_stopCondCentred_single_moment_le (k := k) hs β δ₀ hR hM ψ
    (hψ_cont 0) hB_nn hψ_bdd hθ hmgf_shell
  refine ⟨hsingle, ?_⟩
  have hB_all : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G), |ψ z U| ≤ B_raw := by
    intro z U
    have h1 := hψ_shift 0 z (shiftConfig (-z) U)
    have hsc : shiftConfig z (shiftConfig (-z) U) = U := shiftConfig_shiftConfig_neg_sdsm z U
    rw [zero_add, hsc] at h1; rw [h1]; exact hψ_bdd _
  let f_c : Fin k → (Link4D (cube4 M) → G) → ℝ := fun i ↦ centred s β (cube4 M) ψ (x i)
  have hf_cont : ∀ i, Continuous (f_c i) := fun i ↦ (hψ_cont (x i)).sub continuous_const
  have hfac := ymExpect4D_kPoint_stoppingDom_factorization hs β δ₀ hR hM x hsep f_c hf_cont
    fun i U₁ U₂ hU ↦ by dsimp only [f_c, centred]; rw [hψ_loc (x i) U₁ U₂ hU]
  have hdom_eq : ∀ (i : Fin k) (U : Link4D (cube4 M) → G),
      domCondExpect G s β M (roughStopDom s δ₀ M (x i) R U) (f_c i) U =
        stopCondCentred G s β δ₀ M (x i) R ψ U := fun i U ↦
    domCondExpect_sub_const hs β _ (hψ_cont (x i)) _ U
  have hrew_fac : ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U) =
      ymExpect4D G s β (cube4 M)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, stopCondCentred G s β δ₀ M (x i) R ψ U) := by
    rw [hfac]
    exact congrArg (ymExpect4D G s β (cube4 M)) (funext fun U ↦ by simp_rw [hdom_eq]; rfl)
  rw [hrew_fac]
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hGall_meas : MeasurableSet G_all := MeasurableSet.iInter fun i ↦
    (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.1
  have hY_meas : ∀ i : Fin k, Measurable (stopCondCentred G s β δ₀ M (x i) R ψ) := fun i ↦
    measurable_stopCondCentred hs β δ₀ hR hM (x i) ψ (hψ_cont (x i))
  have hY_bdd : ∀ (i : Fin k) (U : Link4D (cube4 M) → G),
      |stopCondCentred G s β δ₀ M (x i) R ψ U| ≤ 2 * B_raw := fun i U ↦
    abs_stopCondCentred_le hs β δ₀ (x i) ψ (hψ_cont (x i)) hψ_bdd (hB_all (x i)) U
  have hint_L : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        (G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, stopCondCentred G s β δ₀ M (x i) R ψ U)) (linkHaar4D G (cube4 M)) := by
    refine Integrable.mono' (hB_int.mul_const ((2 * B_raw) ^ k))
      ((hB_cont.measurable.mul ((measurable_const.indicator hGall_meas).mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ hY_meas i))).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ G_all
    · rw [Set.indicator_of_mem hU, one_mul, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hY_bdd i U).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    · rw [Set.indicator_of_notMem hU, zero_mul, abs_zero]; positivity
  have hint_i : ∀ i : Fin k, Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        (roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k) U) (linkHaar4D G (cube4 M)) := by
    intro i
    have hGi := (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (x i)).2.2.2.2.1
    refine Integrable.mono' (hB_int.mul_const ((2 * B_raw) ^ k))
      ((hB_cont.measurable.mul
        (((hY_meas i).abs.pow_const k).indicator hGi)).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
    refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos s β U).le
    by_cases hU : U ∈ roughSpanGoodEvent s δ₀ M (x i) R
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd i U) k
    · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
  have hpt_amgm : ∀ U : Link4D (cube4 M) → G,
      ‖wilsonBoltzmann4D s β U * (G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, stopCondCentred G s β δ₀ M (x i) R ψ U)‖ ≤
        (k : ℝ)⁻¹ * ∑ i : Fin k, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k) U := fun U ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
    by_cases hU : U ∈ G_all
    · rw [Set.indicator_of_mem hU, one_mul, Finset.abs_prod]
      have hamgm := fin_prod_le_avg_pow hk (a := fun i ↦ |stopCondCentred G s β δ₀ M (x i) R ψ U|)
        (fun _ ↦ abs_nonneg _)
      have hsum_eq : ∑ i : Fin k, wilsonBoltzmann4D s β U *
            (roughSpanGoodEvent s δ₀ M (x i) R).indicator
              (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k) U =
          wilsonBoltzmann4D s β U *
            ∑ i : Fin k, |stopCondCentred G s β δ₀ M (x i) R ψ U| ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (Set.mem_iInter.mp hU i)]
      rw [hsum_eq, ← mul_assoc, mul_comm (k : ℝ)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left hamgm (wilsonBoltzmann4D_pos s β U).le
    · rw [Set.indicator_of_notMem hU, zero_mul, abs_zero, mul_zero]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) U)
  have hshift_i : ∀ i : Fin k,
      ymExpect4D G s β (cube4 M)
        ((roughSpanGoodEvent s δ₀ M (x i) R).indicator
          (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k)) =
      ymExpect4D G s β (cube4 M)
        ((roughSpanGoodEvent s δ₀ M 0 R).indicator
          (fun W ↦ |stopCondCentred G s β δ₀ M 0 R ψ W| ^ k)) := fun i ↦ by
    rw [← ymExpect4D_shiftConfig (G := G) (N := cube4 M) s β (x i)]
    refine congrArg (ymExpect4D G s β (cube4 M)) (funext fun U ↦ ?_)
    have hsh := (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM 0).2.2.2.2.2.2 (x i) U
    have hcs := stopCondCentred_shift hs β δ₀ hR hM 0 (x i) ψ hψ_shift U
    simp only [zero_add] at hsh hcs
    by_cases h : U ∈ roughSpanGoodEvent s δ₀ M 0 R
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hsh.2.2.mpr h), hcs]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hc ↦ h (hsh.2.2.mp hc))]
  have hhk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ U, wilsonBoltzmann4D s β U * (G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, stopCondCentred G s β δ₀ M (x i) R ψ U) ∂(linkHaar4D G (cube4 M))|
      ≤ ∫ U, ‖wilsonBoltzmann4D s β U * (G_all.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, stopCondCentred G s β δ₀ M (x i) R ψ U)‖ ∂(linkHaar4D G (cube4 M)) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ U, (k : ℝ)⁻¹ * ∑ i : Fin k, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k) U
          ∂(linkHaar4D G (cube4 M)) :=
        integral_mono hint_L.norm
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) hpt_amgm
    _ = (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ U, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k) U
          ∂(linkHaar4D G (cube4 M)) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    _ = (k : ℝ)⁻¹ * (∑ i : Fin k, ymExpect4D G s β (cube4 M)
          ((roughSpanGoodEvent s δ₀ M (x i) R).indicator
            (fun W ↦ |stopCondCentred G s β δ₀ M (x i) R ψ W| ^ k))) *
          wilsonPartition4D G s β (cube4 M) := by
        unfold ymExpect4D; rw [← Finset.sum_div]; field_simp [hZ_pos.ne']
    _ = ymExpect4D G s β (cube4 M)
          ((roughSpanGoodEvent s δ₀ M 0 R).indicator
            (fun W ↦ |stopCondCentred G s β δ₀ M 0 R ψ W| ^ k)) *
          wilsonPartition4D G s β (cube4 M) := by
        simp_rw [hshift_i]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hhk_pos.ne', one_mul]
    _ ≤ (M_mgf * (Nat.factorial k : ℝ) * θ⁻¹ ^ k) * wilsonPartition4D G s β (cube4 M) :=
        mul_le_mul_of_nonneg_right hsingle hZ_pos.le

end StoppingDomainStrongMarkov


/-!
## Section 3 (`SDSM3`): Sound Sub-Exponential-MGF Stopping-Domain Weld into Quarter-Box `hoffB`
-/

section StoppingDomainHoffBWeld

variable {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
  [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
  [MeasurableSpace G_sc] [BorelSpace G_sc]

private lemma plaqCubeCellField_loc_twoR {s : G_sc → ℝ} {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G_sc)
    (hU : ∀ e : Link4D (cube4 M), torusInfDist M z e.1 ≤ 2 * R + 1 → U₁ e = U₂ e) :
    plaqCubeCellField s z U₁ = plaqCubeCellField s z U₂ :=
  plaqCubeCellField_local s z U₁ U₂ fun e he ↦
    hU e ((siteNear4D_imp_torusInfDist_le he).trans (by omega))

private lemma sdsm3_bad_tail_union_le
    {s : G_sc → ℝ} (hs : Continuous s) (habs_s : ∀ g : G_sc, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (β δ₀ : ℝ) {M R k : ℕ} [NeZero M] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M)
    (σ : Fin k → Site4D (cube4 M)) {P_lf : ℝ}
    (hlf : ymExpect4D G_sc s β (cube4 M)
      ((roughSpanGoodEvent s δ₀ M 0 R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ P_lf) :
    let G_all : Set (Link4D (cube4 M) → G_sc) := ⋂ i : Fin k, roughSpanGoodEvent s δ₀ M (σ i) R
    |ymExpect4D G_sc s β (cube4 M)
      (fun U ↦ G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U *
        ∏ i : Fin k, centred s β (cube4 M) (plaqCubeCellField s) (σ i) U)| ≤
      (k : ℝ) * (2 : ℝ) ^ k * P_lf := by
  intro G_all
  let f_c : Fin k → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun i ↦ centred s β (cube4 M) (plaqCubeCellField s) (σ i)
  have hf_cont : ∀ i, Continuous (f_c i) :=
    fun i ↦ (continuous_plaqCubeCellField hs (σ i)).sub continuous_const
  have hB_plaq : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField s z U| ≤ 1 := fun z U ↦ abs_plaqCubeCellField_le s habs_s hs1 z U
  have hf_bdd : ∀ i U, |f_c i U| ≤ 2 := fun i U ↦ by
    have hμ : |fieldMean s β (cube4 M) (plaqCubeCellField s)| ≤ 1 :=
      (Peristrophe.abs_ymExpect4D_le hs β (plaqCubeCellField s 0) continuous_const
        (hB_plaq 0)).trans_eq (WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs β (cube4 M) 1)
    calc |f_c i U| ≤ |plaqCubeCellField s (σ i) U| +
          |fieldMean s β (cube4 M) (plaqCubeCellField s)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hB_plaq (σ i) U) hμ
      _ = 2 := by norm_num
  have hGall_meas : MeasurableSet G_all := MeasurableSet.iInter fun i ↦
    (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (σ i)).2.2.2.2.1
  have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs β
  have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M)
  have hB_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U) (linkHaar4D G_sc (cube4 M)) :=
    hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, f_c i U)
      (linkHaar4D G_sc (cube4 M)) := by
    have hcont : Continuous (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, f_c i U) :=
      hB_cont.mul (continuous_finsetProd Finset.univ fun i _ ↦ hf_cont i)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hshift_lf : ∀ i : Fin k,
      ymExpect4D G_sc s β (cube4 M)
        ((roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator fun _ ↦ (1 : ℝ)) =
      ymExpect4D G_sc s β (cube4 M)
        ((roughSpanGoodEvent s δ₀ M 0 R)ᶜ.indicator fun _ ↦ (1 : ℝ)) := fun i ↦ by
    rw [← ymExpect4D_shiftConfig (G := G_sc) (N := cube4 M) s β (σ i)]
    refine congrArg (ymExpect4D G_sc s β (cube4 M)) (funext fun U ↦ ?_)
    have hsh := (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM 0).2.2.2.2.2.2 (σ i) U
    simp only [zero_add] at hsh
    by_cases h : U ∈ roughSpanGoodEvent s δ₀ M 0 R
    · simp [h, hsh.2.2.mpr h]
    · have h' : shiftConfig (σ i) U ∉ roughSpanGoodEvent s δ₀ M (σ i) R :=
        fun hc ↦ h (hsh.2.2.mp hc)
      simp [h, h']
  have hint_i : ∀ i : Fin k, Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G_sc (cube4 M)) := fun i ↦ by
    have hm := (roughStopDom_stopping_and_shell_smallField hs δ₀ hR hM (σ i)).2.2.2.2.1
    have heq : (fun U ↦ wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
        (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U) :=
      funext fun U ↦ by by_cases h : U ∈ (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ <;> simp [h]
    rw [heq]; exact hB_int.indicator hm.compl
  have hpt_union : ∀ U : Link4D (cube4 M) → G_sc,
      ‖wilsonBoltzmann4D s β U * (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, f_c i U)‖ ≤
        (2 : ℝ) ^ k * ∑ i : Fin k, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U), abs_mul]
    by_cases hU : U ∈ G_allᶜ
    · rw [Set.indicator_of_mem hU, abs_one, one_mul, Finset.abs_prod]
      have hfp : (∏ i : Fin k, |f_c i U|) ≤ (2 : ℝ) ^ k :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hf_bdd i U).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have hex : ∃ i₀ : Fin k, U ∉ roughSpanGoodEvent s δ₀ M (σ i₀) R := by
        by_contra hall; push Not at hall; exact hU (Set.mem_iInter.mpr hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h1_le : wilsonBoltzmann4D s β U ≤
          ∑ i : Fin k, wilsonBoltzmann4D s β U *
            (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := by
        have hs0 : wilsonBoltzmann4D s β U = wilsonBoltzmann4D s β U *
            (roughSpanGoodEvent s δ₀ M (σ i₀) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U := by
          rw [Set.indicator_of_mem hi₀, mul_one]
        exact hs0.le.trans (Finset.single_le_sum
          (f := fun i : Fin k ↦ wilsonBoltzmann4D s β U *
            (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
          (fun i _ ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)) (Finset.mem_univ i₀))
      calc wilsonBoltzmann4D s β U * (∏ i : Fin k, |f_c i U|)
          ≤ wilsonBoltzmann4D s β U * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hfp (wilsonBoltzmann4D_pos s β U).le
        _ = (2 : ℝ) ^ k * wilsonBoltzmann4D s β U := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h1_le (by positivity)
    · rw [Set.indicator_of_notMem hU, abs_zero, zero_mul, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (wilsonBoltzmann4D_pos s β U).le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U))
  have hint_c : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
        (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U))
      (linkHaar4D G_sc (cube4 M)) := by
    have heq : (fun U ↦ wilsonBoltzmann4D s β U *
          (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U)) =
        G_allᶜ.indicator (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, f_c i U) :=
      funext fun U ↦ by by_cases h : U ∈ G_allᶜ <;> simp [h]
    rw [heq]; exact hprod_int.indicator hGall_meas.compl
  unfold ymExpect4D
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc |∫ U, wilsonBoltzmann4D s β U * (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, f_c i U) ∂(linkHaar4D G_sc (cube4 M))|
      ≤ ∫ U, ‖wilsonBoltzmann4D s β U * (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U *
          ∏ i : Fin k, f_c i U)‖ ∂(linkHaar4D G_sc (cube4 M)) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ U, (2 : ℝ) ^ k * ∑ i : Fin k, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G_sc (cube4 M)) :=
        integral_mono hint_c.norm
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) hpt_union
    _ = (2 : ℝ) ^ k * ∑ i : Fin k, ∫ U, wilsonBoltzmann4D s β U *
          (roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U
          ∂(linkHaar4D G_sc (cube4 M)) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    _ = (2 : ℝ) ^ k * (∑ i : Fin k, ymExpect4D G_sc s β (cube4 M)
          ((roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator fun _ ↦ (1 : ℝ))) *
          wilsonPartition4D G_sc s β (cube4 M) := by
        unfold ymExpect4D; rw [← Finset.sum_div]; field_simp [hZ_pos.ne']
    _ ≤ (k : ℝ) * (2 : ℝ) ^ k * P_lf * wilsonPartition4D G_sc s β (cube4 M) := by
        refine mul_le_mul_of_nonneg_right ?_ hZ_pos.le
        have hsum_le : (∑ i : Fin k, ymExpect4D G_sc s β (cube4 M)
              ((roughSpanGoodEvent s δ₀ M (σ i) R)ᶜ.indicator fun _ ↦ (1 : ℝ))) ≤
            (k : ℝ) * P_lf := by
          simp_rw [hshift_lf]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left hlf (Nat.cast_nonneg k)
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
        linarith

private lemma sdsm3_loc_scale_le
    {c_R C_mgf M_mgf δ : ℝ} {a_lat : ℕ → ℝ} (hcR : 0 < c_R) (hC_mgf : 1 ≤ C_mgf)
    (hM_mgf : 1 ≤ M_mgf) (hδ : 0 < δ) (ha_pos : ∀ m, 0 < a_lat m)
    {k m R_m : ℕ} (hk1 : 1 ≤ k)
    (hR_pow : ((R_m : ℝ)⁻¹) ^ (4 * k) ≤ (24 : ℝ) ^ (4 * k) * (a_lat m / δ) ^ (4 * k)) :
    let C₁ : ℝ := M_mgf * ((24 : ℝ) ^ 4 * C_mgf)
    (canonicalCubeScale c_R a_lat m) ^ k *
      (M_mgf * (Nat.factorial k : ℝ) *
        (((c_R * C_mgf)⁻¹ * (R_m : ℝ) ^ 4)⁻¹ ^ k)) ≤
      C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro C₁
  have hZ_pos_k : 0 < (canonicalCubeScale c_R a_lat m) ^ k :=
    pow_pos (mul_pos (inv_pos.mpr hcR) (pow_pos (inv_pos.mpr (ha_pos m)) 4)) k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hθ_inv_pow : (((c_R * C_mgf)⁻¹ * (R_m : ℝ) ^ 4)⁻¹ ^ k) =
      (c_R * C_mgf) ^ k * ((R_m : ℝ)⁻¹) ^ (4 * k) := by
    have hbase : ((c_R * C_mgf)⁻¹ * (R_m : ℝ) ^ 4)⁻¹ = (c_R * C_mgf) * ((R_m : ℝ)⁻¹) ^ 4 := by
      rw [mul_inv, inv_inv, inv_pow]
    rw [hbase, mul_pow, ← pow_mul]
  rw [hθ_inv_pow]
  have h1 : (canonicalCubeScale c_R a_lat m) ^ k *
      ((c_R * C_mgf) ^ k * ((24 : ℝ) ^ (4 * k) * (a_lat m / δ) ^ (4 * k))) =
      ((24 : ℝ) ^ 4 * C_mgf) ^ k * δ ^ (-(4 * (k : ℤ))) := by
    have hid := canonicalCubeScale_pow_mul_multipole_eq (c_R := c_R) ha_pos k m
    have hdiv_pow : (a_lat m / δ) ^ (4 * k) = (a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) := by
      rw [div_eq_mul_inv, mul_pow, inv_pow, ← zpow_natCast δ (4 * k), ← _root_.zpow_neg]
      push_cast; rfl
    have h24_pow : (24 : ℝ) ^ (4 * k) = ((24 : ℝ) ^ 4) ^ k := pow_mul 24 4 k
    rw [hdiv_pow, h24_pow]
    calc (canonicalCubeScale c_R a_lat m) ^ k *
          ((c_R * C_mgf) ^ k * (((24 : ℝ) ^ 4) ^ k *
            ((a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))))))
        = ((canonicalCubeScale c_R a_lat m) ^ k * (a_lat m) ^ (4 * k)) * c_R ^ k *
            (((24 : ℝ) ^ 4 * C_mgf) ^ k * δ ^ (-(4 * (k : ℤ)))) := by
            rw [mul_pow c_R C_mgf k, mul_pow ((24 : ℝ) ^ 4) C_mgf k]; ring
      _ = (c_R⁻¹ ^ k * c_R ^ k) * (((24 : ℝ) ^ 4 * C_mgf) ^ k * δ ^ (-(4 * (k : ℤ)))) := by
            rw [hid]
      _ = ((24 : ℝ) ^ 4 * C_mgf) ^ k * δ ^ (-(4 * (k : ℤ))) := by
            rw [← mul_pow, inv_mul_cancel₀ hcR.ne', one_pow, one_mul]
  have hδ_le1 : δ ^ (-(4 * (k : ℤ))) ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    rcases le_or_gt δ 1 with hle1 | hgt1
    · have hz := zpow_le_zpow_right_of_le_one₀ hδ hle1
        (by omega : -(4 * (k : ℤ) + 3) ≤ -(4 * (k : ℤ)))
      linarith
    · have hle : δ ^ (-(4 * (k : ℤ))) ≤ 1 := zpow_le_one_of_nonpos₀ hgt1.le (by omega)
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
  have hM_pow : M_mgf ≤ M_mgf ^ k := by
    calc M_mgf = M_mgf ^ 1 := (pow_one M_mgf).symm
      _ ≤ M_mgf ^ k := pow_le_pow_right₀ hM_mgf hk1
  have hC24_nn : (0 : ℝ) ≤ ((24 : ℝ) ^ 4 * C_mgf) ^ k := by positivity
  calc (canonicalCubeScale c_R a_lat m) ^ k *
        (M_mgf * (Nat.factorial k : ℝ) * ((c_R * C_mgf) ^ k * ((R_m : ℝ)⁻¹) ^ (4 * k)))
      = M_mgf * (Nat.factorial k : ℝ) *
          ((canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_mgf) ^ k * ((R_m : ℝ)⁻¹) ^ (4 * k))) := by ring
    _ ≤ M_mgf * (Nat.factorial k : ℝ) *
          ((canonicalCubeScale c_R a_lat m) ^ k *
            ((c_R * C_mgf) ^ k * ((24 : ℝ) ^ (4 * k) * (a_lat m / δ) ^ (4 * k)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_pow (by positivity))
            hZ_pos_k.le) (by positivity)
    _ = M_mgf * (Nat.factorial k : ℝ) *
          (((24 : ℝ) ^ 4 * C_mgf) ^ k * δ ^ (-(4 * (k : ℤ)))) := by rw [h1]
    _ ≤ M_mgf ^ k * (Nat.factorial k : ℝ) *
          (((24 : ℝ) ^ 4 * C_mgf) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
        have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le1 hC24_nn)
          (by positivity : (0 : ℝ) ≤ M_mgf * (Nat.factorial k : ℝ))
        have hstep2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_pow hfac_pos.le)
          (by have := zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3)); positivity :
            (0 : ℝ) ≤ ((24 : ℝ) ^ 4 * C_mgf) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
        exact hstep1.trans hstep2
    _ = C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
        dsimp only [C₁]; rw [mul_pow]; ring

private lemma sdsm3_small_delta_mgf_bound
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf M_mgf C_lf γ_lf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (hmgf_shell : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let M_m := twoLoopTorusSide M₁ K m
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤ M_mgf)
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    let C_base := 2 * M_mgf * ((24 : ℝ) ^ 4 * C_mgf)
    ∀ (k : ℕ), 1 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_uv →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_base ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro C_base k hk1 δ hδ hδ_le
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1; rw [charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs_s : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1; rw [charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep g
  set C₁ : ℝ := M_mgf * ((24 : ℝ) ^ 4 * C_mgf)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have ha_props := twoLoopSpacing_properties hℓ hM₁_pos
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₁ m = (ℓ_conf / (M₁ : ℝ)) / (2 : ℝ) ^ m := fun m ↦ by
    unfold twoLoopSpacing dyadicConfBase; push_cast; ring
  have ha₀_pos : 0 < ℓ_conf / (M₁ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₁_pos)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁_pos hK_top).2
  have hev_96a : ∀ᶠ m : ℕ in atTop, (96 : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ := by
    have h96 : Tendsto (fun m ↦ (96 : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
      have hm := ha_props.2.2.2.const_mul 96; rwa [mul_zero] at hm
    exact h96.eventually (eventually_le_nhds hδ)
  have hev_box : ∀ᶠ m : ℕ in atTop,
      4 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 4 ≤ twoLoopTorusSide M₁ K m := by
    have hlt : ∀ᶠ m : ℕ in atTop, δ / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      have h4a : Tendsto (fun m ↦ δ / 4 + 4 * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 (δ / 4)) := by
        have ht := tendsto_const_nhds (x := δ / 4).add (ha_props.2.2.2.const_mul 4)
        rwa [mul_zero, add_zero] at ht
      filter_upwards [h4a.eventually (eventually_le_nhds (by linarith : δ / 4 < δ / 4 + 1)),
        hIR.eventually (eventually_ge_atTop (δ / 4 + 1))] with m h1 h2
      linarith
    filter_upwards [hev_96a, hlt] with m h96 hbl
    have hb := uvAnnulusRadius_bounds (r_loc := 3) (ha_props.1 m) hδ (by push_cast; linarith)
    have hmul : ((4 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 4 : ℕ) : ℝ) *
          twoLoopSpacing ℓ_conf M₁ m ≤
        (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
      push_cast; nlinarith [hb.2.2.1]
    exact_mod_cast le_of_mul_le_mul_right hmul (ha_props.1 m)
  have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (twoLoopTorusSide M₁ K) (fun _ ↦ 1) (twoLoopSpacing ℓ_conf M₁)
    ha_props.1 ha_props.2.2.2
    (by convert ha_props.2.2.2 using 1; ext m; simp only [Nat.cast_one, one_mul]) hIR k hδ
  set B_t : ℝ := C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hBt_pos : 0 < B_t := by
    dsimp only [B_t]
    exact mul_pos (mul_pos (pow_pos hC₁_pos k) hfac_pos)
      (by linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))])
  have hcrush := (spanning_polymer_crushes_canonicalCubeScale F_sc.c_R ha₀_pos
    (by positivity : 0 < γ_lf / 24) hδ ha_eq k).const_mul ((k : ℝ) * (2 : ℝ) ^ k * C_lf)
  rw [mul_zero] at hcrush
  have hev_tail : ∀ᶠ m : ℕ in atTop,
      ((k : ℝ) * (2 : ℝ) ^ k * C_lf) *
        (|(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k| *
          Real.exp (-((γ_lf / 24) * δ / twoLoopSpacing ℓ_conf M₁ m))) ≤ B_t :=
    hcrush.eventually (eventually_le_nhds hBt_pos)
  filter_upwards [hev_96a, hev_box, hev_disj, hmgf_shell, hlf_span, hev_tail]
    with m hm96 hm_box hmd hm_mgf hm_lf hmt y hy_sh hy_bl
  set M_m := twoLoopTorusSide M₁ K m
  have _ : NeZero M_m := ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  set R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
  have hb := uvAnnulusRadius_bounds (r_loc := 3) (ha_props.1 m) hδ (by push_cast; linarith)
  have hRm_ge1 : 1 ≤ R_m := hb.1
  have hRm_pos : (0 : ℝ) < (R_m : ℝ) := Nat.cast_pos.mpr hRm_ge1
  have hRm_a : (R_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 :=
    hb.2.2.1.trans (div_le_div_of_nonneg_right hδ_le (by norm_num))
  set σ : Fin k → Site4D (cube4 M_m) :=
    fun i ↦ idxSite (cube4 M_m) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) k y i)
  have hsep_R : ∀ i j : Fin k, i ≠ j → 4 * R_m + 4 ≤ torusInfDist M_m (σ i) (σ j) := by
    intro i j hij
    have hd3 := (hmd y hy_sh hy_bl).2.2 i j hij
    have ha_m := ha_props.1 m
    have h4 : (4 * R_m + 4 : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤
        twoLoopSpacing ℓ_conf M₁ m * (torusInfDist M_m (σ i) (σ j) : ℝ) := by
      have : (4 * R_m + 4 : ℝ) * twoLoopSpacing ℓ_conf M₁ m =
          4 * ((R_m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) + 4 * twoLoopSpacing ℓ_conf M₁ m := by ring
      linarith [hb.2.2.1]
    have hlt' : ((4 * R_m + 4 : ℕ) : ℝ) ≤ (torusInfDist M_m (σ i) (σ j) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hlt'
  let θ_m : ℝ := (F_sc.c_R * C_mgf)⁻¹ * (R_m : ℝ) ^ 4
  have hθ_pos : 0 < θ_m :=
    mul_pos (inv_pos.mpr (mul_pos hcR (by linarith))) (pow_pos hRm_pos 4)
  have hterm1 := (ymExpect4D_kPoint_stoppingDom_le_of_shell_subexp_mgf hs_cont (β_sc m) δ₀
    hRm_ge1 hm_box hk1 σ hsep_R (plaqCubeCellField F_sc.wilsonPlaq)
    (fun z ↦ continuous_plaqCubeCellField hs_cont z)
    (fun z v U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq z v U)
    (fun z U₁ U₂ hU ↦ plaqCubeCellField_loc_twoR hRm_ge1 z U₁ U₂ hU)
    zero_le_one (abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos 0) hθ_pos
    (hm_mgf R_m hRm_ge1 hRm_a)).2
  have hterm2 := sdsm3_bad_tail_union_le hs_cont habs_s hs1_pos (β_sc m) δ₀ hRm_ge1 hm_box σ
    (hm_lf R_m hRm_ge1 hRm_a)
  let G_all : Set (Link4D (cube4 M_m) → G_sc) :=
    ⋂ i : Fin k, roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m (σ i) R_m
  have hGall_meas : MeasurableSet G_all := MeasurableSet.iInter fun i ↦
    (roughStopDom_stopping_and_shell_smallField hs_cont δ₀ hRm_ge1 hm_box (σ i)).2.2.2.2.1
  let f_c : Fin k → (Link4D (cube4 M_m) → G_sc) → ℝ := fun i ↦
    centred F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F_sc.wilsonPlaq) (σ i)
  have hprod_int : Integrable (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
      ∏ i : Fin k, f_c i U) (linkHaar4D G_sc (cube4 M_m)) := by
    have hcont : Continuous (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
        ∏ i : Fin k, f_c i U) :=
      (continuous_wilsonBoltzmann4D G_sc (N := cube4 M_m) hs_cont (β_sc m)).mul
        (continuous_finsetProd Finset.univ fun i _ ↦
          (continuous_plaqCubeCellField hs_cont (σ i)).sub continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit_E : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ ∏ i : Fin k, f_c i U) =
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U) +
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U) := by
    unfold ymExpect4D
    rw [← add_div, ← integral_add
      (by
        have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_all.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U)) =
            G_all.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              ∏ i : Fin k, f_c i U) := funext fun U ↦ by by_cases h : U ∈ G_all <;> simp [h]
        rw [heq]; exact hprod_int.indicator hGall_meas)
      (by
        have heq : (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              (G_allᶜ.indicator (fun _ ↦ (1 : ℝ)) U * ∏ i : Fin k, f_c i U)) =
            G_allᶜ.indicator (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
              ∏ i : Fin k, f_c i U) := funext fun U ↦ by by_cases h : U ∈ G_all <;> simp [h]
        rw [heq]; exact hprod_int.indicator hGall_meas.compl)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases h : U ∈ G_all <;> simp [h]
  have hscale_pull : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 M_m)) k y =
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun U ↦ ∏ i : Fin k, f_c i U) := by
    change ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
      (fun U ↦ ∏ i : Fin k, canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m * f_c i U) = _
    have hpt : (fun U ↦ ∏ i : Fin k,
          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m * f_c i U) =
        fun U ↦ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
          ∏ i : Fin k, f_c i U := funext fun U ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpt]; exact ymExpect4D_const_mul G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) _ _
  have hZ_pos_k : 0 < (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k :=
    pow_pos (mul_pos (inv_pos.mpr hcR) (pow_pos (inv_pos.mpr (ha_props.1 m)) 4)) k
  have hloc_le : (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
      (M_mgf * (Nat.factorial k : ℝ) * θ_m⁻¹ ^ k) ≤ B_t :=
    sdsm3_loc_scale_le hcR hC_mgf hM_mgf hδ ha_props.1 hk1 (hb.2.2.2.2.1 (4 * k))
  have hexp_le : Real.exp (-(γ_lf * (R_m : ℝ))) ≤
      Real.exp (-((γ_lf / 24) * δ / twoLoopSpacing ℓ_conf M₁ m)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm_lb := mul_le_mul_of_nonneg_left hb.2.2.2.1 hγ_lf.le
    have heq : γ_lf * (δ / (24 * twoLoopSpacing ℓ_conf M₁ m)) =
        (γ_lf / 24) * δ / twoLoopSpacing ℓ_conf M₁ m := by ring
    linarith
  have htail_le : (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
      ((k : ℝ) * (2 : ℝ) ^ k * (C_lf * Real.exp (-(γ_lf * (R_m : ℝ))))) ≤ B_t := by
    calc _ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
            ((k : ℝ) * (2 : ℝ) ^ k *
              (C_lf * Real.exp (-((γ_lf / 24) * δ / twoLoopSpacing ℓ_conf M₁ m)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hC_lf) (by positivity))
            hZ_pos_k.le
      _ = ((k : ℝ) * (2 : ℝ) ^ k * C_lf) *
            (|(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k| *
              Real.exp (-((γ_lf / 24) * δ / twoLoopSpacing ℓ_conf M₁ m))) := by
          rw [abs_of_pos hZ_pos_k]; ring
      _ ≤ B_t := hmt
  rw [hscale_pull, abs_mul, abs_of_pos hZ_pos_k]
  have htot_E : |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ ∏ i : Fin k, f_c i U)| ≤
      M_mgf * (Nat.factorial k : ℝ) * θ_m⁻¹ ^ k +
        (k : ℝ) * (2 : ℝ) ^ k * (C_lf * Real.exp (-(γ_lf * (R_m : ℝ)))) := by
    rw [hsplit_E]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hcomb : (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ k *
      |ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun U ↦ ∏ i : Fin k, f_c i U)| ≤
      2 * B_t := by
    have hmul := mul_le_mul_of_nonneg_left htot_E hZ_pos_k.le
    rw [mul_add] at hmul; linarith
  have h2Bt : 2 * B_t ≤ C_base ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk1
    have hCb : C_base = 2 * C₁ := by dsimp only [C_base, C₁]; ring
    rw [hCb, mul_pow]
    have hnn : 0 ≤ C₁ ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
      have hz : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _; positivity
    dsimp only [B_t]
    nlinarith [mul_le_mul_of_nonneg_right h2k hnn]
  exact hcomb.trans h2Bt

/-- **SDSM3 (`faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail`):**
    Sound stopping-domain MGF weld into **linear-`k!`** AND **`(k!)²`** quarter-box off-diagonal
    shell bounds `hoffB` on `faithfulRescaledCubeField F_sc` across all `k : ℕ` and `0 < δ < ∞`:
    takes ONLY the sound stopping-shell sub-exponential MGF bound `hmgf_shell` (zero false uniform
    sup-norm `hosc_shell` premise!) and the spanning-animal tail `hlf_span` (seamlessly discharged
    across all 20 simple families by `Layer0 §28 SCHF`). -/
theorem faithful_hoffB_of_stoppingDom_subexp_mgf_and_spanTail
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_mgf M_mgf C_lf γ_lf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hC_lf : 0 ≤ C_lf) (hγ_lf : 0 < γ_lf) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_sc : ℕ → ℝ)
    (hmgf_shell : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      let M_m := twoLoopTorusSide M₁ K m
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀ M_m 0 R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred G_sc F_sc.wilsonPlaq (β_sc m) δ₀ M_m 0 R
              (plaqCubeCellField F_sc.wilsonPlaq) U|))) ≤ M_mgf)
    (hlf_span : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent F_sc.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)ᶜ fun _ ↦ (1 : ℝ)) ≤
        C_lf * Real.exp (-(γ_lf * (R : ℝ)))) :
    let C₀_F := 2 * M_mgf * ((24 : ℝ) ^ 4 * C_mgf) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  intro C₀_F
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have _ : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₁_pos K m).ne'⟩
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  set C_base := 2 * M_mgf * ((24 : ℝ) ^ 4 * C_mgf)
  have hCb_ge1 : 1 ≤ C_base := by dsimp only [C_base]; nlinarith
  have hδuv_inv : 1 ≤ δ_uv ^ (-7 : ℤ) := by
    have hzp := zpow_le_zpow_right_of_le_one₀ huv_pos huv_le1 (by omega : (-7 : ℤ) ≤ 0)
    rwa [zpow_zero] at hzp
  have hC₀_ge1 : 1 ≤ C₀_F := by dsimp only [C₀_F]; nlinarith
  have hsmall := sdsm3_small_delta_mgf_bound F_sc hℓ hC_mgf hM_mgf hC_lf hγ_lf
    hK_top β_sc hmgf_shell hlf_span
  have hlin : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
    intro k δ hδ
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have hz : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 0 y = 1 := by
        unfold siteCorr siteCorrSites
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        exact WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_cont (β_sc m) _ 1
      rw [hz, abs_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul]
      exact le_add_of_nonneg_right (zpow_nonneg hδ.le _)
    · rcases le_or_gt δ δ_uv with hle | hgt
      · filter_upwards [hsmall k hk1 hδ hle] with m hm y hy_sh hy_bl
        have h1 := hm y hy_sh hy_bl
        have hCb_le : C_base ≤ C₀_F := by dsimp only [C₀_F, C_base]; nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hCb_le k)
            (Nat.cast_nonneg _))
          (by linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]))
      · filter_upwards [hsmall k hk1 huv_pos le_rfl] with m hm y hy_sh hy_bl
        have hy_uv : y ∈ offDiagShell4D k δ_uv := fun i j hij ↦
          (pow_le_pow_left₀ huv_pos.le hgt.le 2).trans (hy_sh i j hij)
        have h1 := hm y hy_uv hy_bl
        have hfactor : 1 + δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤
            (1 + δ_uv ^ (-7 : ℤ)) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
          have hpow_uv : δ_uv ^ (-(4 * (k : ℤ) + 3)) ≤ (δ_uv ^ (-7 : ℤ)) ^ k := by
            have hm : -(7 * (k : ℤ)) = (-7 : ℤ) * (k : ℤ) := by ring
            have hle_exp : -(7 * (k : ℤ)) ≤ -(4 * (k : ℤ) + 3) := by omega
            have hz1 := zpow_le_zpow_right_of_le_one₀ huv_pos huv_le1 hle_exp
            rw [hm, _root_.zpow_mul, zpow_natCast] at hz1
            exact hz1
          have hb1 : ∀ n : ℕ, 1 ≤ n →
              (δ_uv ^ (-7 : ℤ)) ^ n + 1 ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ n := by
            intro n hn
            induction n with
            | zero => omega
            | succ r ih =>
              rcases Nat.eq_zero_or_pos r with rfl | hr
              · simp; linarith
              · rw [pow_succ, pow_succ]
                have hih := ih hr
                have hnn : 0 ≤ (δ_uv ^ (-7 : ℤ)) ^ r := pow_nonneg (by positivity) r
                nlinarith
          have hadd_le : 1 + (δ_uv ^ (-7 : ℤ)) ^ k ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k := by
            linarith [hb1 k hk1]
          have hδ_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
          have hp_nn : 0 ≤ (1 + δ_uv ^ (-7 : ℤ)) ^ k := by positivity
          nlinarith
        calc _ ≤ C_base ^ k * (Nat.factorial k : ℝ) * (1 + δ_uv ^ (-(4 * (k : ℤ) + 3))) := h1
          _ ≤ C_base ^ k * (Nat.factorial k : ℝ) *
                ((1 + δ_uv ^ (-7 : ℤ)) ^ k * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
              mul_le_mul_of_nonneg_left hfactor (by positivity)
          _ = C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
              have hC : C₀_F ^ k = C_base ^ k * (1 + δ_uv ^ (-7 : ℤ)) ^ k := by
                dsimp only [C₀_F, C_base]; exact mul_pow _ _ k
              rw [hC]; ring
  exact ⟨hC₀_ge1, hlin,
    siteCorr_hoffB_sq_of_linear_factorial F_sc.wilsonPlaq β_sc
      (fun m ↦ cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁)
      (fun m ↦ (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4)
      (fun m ↦ faithfulRescaledCubeField F_sc
        (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) hC₀_ge1 hlin⟩

end StoppingDomainHoffBWeld


/-!
## Section 4 (`SDSM4`): Three-Way `SU(2)` Vacuum, Constant Small Magnetic Field (`#395`),
and `π`-Flux Rough-Ray Foils
-/

section SU2StoppingDomainFoils

private lemma su2NegOne_inv_sdsm : (su2NegOne : SU2Group)⁻¹ = su2NegOne :=
  inv_eq_of_mul_eq_one_right su2NegOne_mul_self

private lemma su2NegOne_comm_sdsm (g : SU2Group) : g * su2NegOne = su2NegOne * g :=
  (Subgroup.mem_center_iff.mp su2NegOne_mem_center) g

private lemma su2NegOne_wilsonPlaq_sdsm :
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq su2NegOne = -2 := by
  change charPlaq SU2Group su2FundRep su2NegOne = -2
  have h := charPlaq_negOne_mul 1
  rw [mul_one, charPlaq_one] at h; exact h

private lemma su2One_wilsonPlaq_sdsm :
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 = 2 := by
  change charPlaq SU2Group su2FundRep 1 = 2
  exact charPlaq_one

/-- Diagonal `U(1) ⊂ SU(2)` rotation `diag(e^{i θ}, e^{-i θ})`. -/
private def su2RotZ (θ : ℝ) : SU2Group :=
  su2OfPair (Complex.exp (Complex.I * (θ : ℂ))) 0 (by
    rw [Complex.normSq_zero, add_zero, Complex.normSq_eq_norm_sq, mul_comm,
      Complex.norm_exp_ofReal_mul_I]; norm_num)

private lemma su2RotZ_zero : su2RotZ 0 = 1 := by
  rw [su2_eq_iff_col0]; simp [su2RotZ, su2OfPair_val]

private lemma su2RotZ_mul (θ₁ θ₂ : ℝ) : su2RotZ θ₁ * su2RotZ θ₂ = su2RotZ (θ₁ + θ₂) := by
  rw [su2_eq_iff_col0]
  change ((su2RotZ θ₁).1.1 * (su2RotZ θ₂).1.1) 0 0 = _ ∧
    ((su2RotZ θ₁).1.1 * (su2RotZ θ₂).1.1) 1 0 = _
  simp only [su2RotZ, su2OfPair_val, matrix_mul_fin2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, ← Complex.exp_add, Complex.ofReal_add, mul_add]
  exact ⟨trivial, trivial⟩

private lemma su2RotZ_inv (θ : ℝ) : (su2RotZ θ)⁻¹ = su2RotZ (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [su2RotZ_mul, add_neg_cancel, su2RotZ_zero])

private lemma su2RotZ_two_pi : su2RotZ (2 * Real.pi) = 1 := by
  rw [su2_eq_iff_col0]
  simp only [su2RotZ, su2OfPair_val, su2_coe_one, matrix_one_fin2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  refine ⟨?_, trivial⟩
  have h := Complex.exp_two_pi_mul_I
  have hcomm : Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I := by ring
  rwa [hcomm]

private lemma su2RotZ_nat_mul_two_pi (q : ℕ) : su2RotZ ((q : ℝ) * (2 * Real.pi)) = 1 := by
  induction q with
  | zero => rw [Nat.cast_zero, zero_mul]; exact su2RotZ_zero
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← su2RotZ_mul, ih, su2RotZ_two_pi, one_mul]

private lemma su2RotZ_wilsonPlaq (θ : ℝ) :
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (su2RotZ θ) = 2 * Real.cos θ := by
  change charPlaq SU2Group su2FundRep (su2RotZ θ) = 2 * Real.cos θ
  unfold charPlaq ContUnitaryRep.char su2FundRep
  change (Matrix.trace (su2RotZ θ).1.1).re = 2 * Real.cos θ
  have hre : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  simp only [su2RotZ, su2OfPair_val, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.star_def, Complex.conj_re, hre]
  ring

private lemma fin4_lt_pair_cases : ∀ a b : Fin 4, a < b →
    (a, b) = ((0 : Fin 4), (1 : Fin 4)) ∨ (a, b) = (0, 2) ∨ (a, b) = (0, 3) ∨
      (a, b) = (1, 2) ∨ (a, b) = (1, 3) ∨ (a, b) = (2, 3) := by decide

private lemma zmod_add_one_val_of_lt {n : ℕ} [NeZero n] (a : ZMod n) (h : a.val + 1 < n) :
    (a + 1).val = a.val + 1 := by
  have hcast : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hcast, ZMod.val_natCast_of_lt h]

private lemma zmod_add_one_val_of_eq {n : ℕ} [NeZero n] (a : ZMod n) (h : a.val + 1 = n) :
    (a + 1).val = 0 := by
  have hcast : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hzero : ((a.val + 1 : ℕ) : ZMod n) = 0 := by
    rw [h]; exact ZMod.natCast_self n
  rw [hcast, hzero, ZMod.val_zero]

/-- Constant `(0, 1)` magnetic field configuration with flux quantum `q : ℕ` on `cube4 (2 * m)`:
    EVERY `(0, 1)` plaquette has holonomy `su2RotZ (q * π / m)` and all other 5 planes have
    holonomy `1`. -/
private def su2ConstMagConfig {m : ℕ} [NeZero (2 * m)] (q : ℕ) :
    Link4D (cube4 (2 * m)) → SU2Group :=
  fun e ↦ if e.2 = 1 then su2RotZ (((e.1 0).val : ℝ) * ((q : ℝ) * Real.pi / (m : ℝ))) else 1

private lemma su2ConstMagConfig_holonomy {m : ℕ} [NeZero (2 * m)] (q : ℕ)
    (p : Plaquette4D (cube4 (2 * m))) :
    plaquetteHolonomy4D (su2ConstMagConfig (m := m) q) p =
      if p.2.1 = (0, 1) then su2RotZ ((q : ℝ) * Real.pi / (m : ℝ)) else 1 := by
  rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  have hm_pos : 0 < m := by
    have h2m : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne (2 * m))
    omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hcases := fin4_lt_pair_cases a b hab
  rcases hcases with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · -- (0, 1):
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have hU0 : ∀ z : Site4D (cube4 (2 * m)), su2ConstMagConfig (m := m) q (z, 0) = 1 :=
      fun z ↦ by
        unfold su2ConstMagConfig
        exact ite_eq_right h01
    have hU1 : ∀ z : Site4D (cube4 (2 * m)), su2ConstMagConfig (m := m) q (z, 1) =
        su2RotZ (((z 0).val : ℝ) * ((q : ℝ) * Real.pi / (m : ℝ))) := fun z ↦ by
      unfold su2ConstMagConfig
      exact ite_eq_left rfl
    have hsh : shiftSite4D y 0 0 = y 0 + 1 := by
      unfold shiftSite4D
      exact Function.update_self _ _ _
    change su2ConstMagConfig (m := m) q (y, 0) *
        su2ConstMagConfig (m := m) q (shiftSite4D y 0, 1) *
        (su2ConstMagConfig (m := m) q (shiftSite4D y 1, 0))⁻¹ *
        (su2ConstMagConfig (m := m) q (y, 1))⁻¹ = _
    rw [hU0 y, hU0 (shiftSite4D y 1), hU1 (shiftSite4D y 0), hU1 y, hsh, one_mul, inv_one,
      mul_one, ite_eq_left rfl, su2RotZ_inv, su2RotZ_mul]
    have hlt : (y 0).val < 2 * m := ZMod.val_lt (y 0)
    by_cases hwrap : (y 0).val + 1 < 2 * m
    · have hval : (y 0 + 1).val = (y 0).val + 1 := zmod_add_one_val_of_lt (y 0) hwrap
      rw [hval, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    · have heq : (y 0).val + 1 = 2 * m := by omega
      have hval : (y 0 + 1).val = 0 := zmod_add_one_val_of_eq (y 0) heq
      have hy0_r : ((y 0).val : ℝ) = 2 * (m : ℝ) - 1 := by
        have hcast : ((y 0).val : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast heq
        linarith
      rw [hval, Nat.cast_zero, zero_mul, zero_add, hy0_r]
      have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_ne
      have harg : -((2 * (m : ℝ) - 1) * ((q : ℝ) * Real.pi / (m : ℝ))) =
          (q : ℝ) * Real.pi / (m : ℝ) + -((q : ℝ) * (2 * Real.pi)) := by
        linear_combination (-2 * (q : ℝ) * Real.pi) * hm_inv
      rw [harg, ← su2RotZ_mul, ← su2RotZ_inv, su2RotZ_nat_mul_two_pi q, inv_one, mul_one]
  · simp [plaquetteHolonomy4D, su2ConstMagConfig]
  · simp [plaquetteHolonomy4D, su2ConstMagConfig]
  · simp [plaquetteHolonomy4D, su2ConstMagConfig, shiftSite4D]
  · simp [plaquetteHolonomy4D, su2ConstMagConfig, shiftSite4D]
  · simp [plaquetteHolonomy4D, su2ConstMagConfig]

private lemma card_cubeFace4D_plane01 :
    (Finset.univ.filter fun f : CubeFace4D ↦ f.1.2.1 = (0, 1)).card = 4 := by decide

private lemma card_cubeFace4D_sdiff_plane01 :
    (Finset.univ \ (Finset.univ.filter fun f : CubeFace4D ↦ f.1.2.1 = (0, 1))).card = 20 := by
  decide

private lemma su2ConstMagConfig_cell {m : ℕ} [NeZero (2 * m)] (q : ℕ)
    (x : Site4D (cube4 (2 * m))) :
    1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x
      (su2ConstMagConfig (m := m) q) = (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  let P01 : Finset CubeFace4D := Finset.univ.filter fun f : CubeFace4D ↦ f.1.2.1 = (0, 1)
  have hsum : ∑ f : CubeFace4D, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
        (cubeShiftSite x f.1.1, f.1.2)) =
      4 * (2 * Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) + 20 * 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ P01)]
    have h1 : ∑ f ∈ P01, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
          (cubeShiftSite x f.1.1, f.1.2)) =
        4 * (2 * Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) := by
      have hpt : ∀ f ∈ P01, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
            (cubeShiftSite x f.1.1, f.1.2)) =
          2 * Real.cos ((q : ℝ) * Real.pi / (m : ℝ)) := fun f hf ↦ by
        rw [su2ConstMagConfig_holonomy]; simp only [(Finset.mem_filter.mp hf).2, ↓reduceIte]
        exact su2RotZ_wilsonPlaq _
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_cubeFace4D_plane01, nsmul_eq_mul]
      norm_num
    have h2 : ∑ f ∈ Finset.univ \ P01, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
          (cubeShiftSite x f.1.1, f.1.2)) = 20 * 2 := by
      have hpt : ∀ f ∈ Finset.univ \ P01, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
            (cubeShiftSite x f.1.1, f.1.2)) = 2 := fun f hf ↦ by
        have hne : f.1.2.1 ≠ (0, 1) := fun heq ↦
          (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        rw [su2ConstMagConfig_holonomy]; simp only [hne, ↓reduceIte]
        exact su2One_wilsonPlaq_sdsm
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_cubeFace4D_sdiff_plane01, nsmul_eq_mul]
      norm_num
    rw [h1, h2]; ring
  change 1 - (∑ f : CubeFace4D, s (plaquetteHolonomy4D (su2ConstMagConfig (m := m) q)
    (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1) = _
  have hs1_eq : s 1 = 2 := su2One_wilsonPlaq_sdsm
  rw [hsum, hs1_eq]; ring

/-- Exact `π`-flux `SU2Group` configuration on an even 4-torus `cube4 (2 * m)`: EVERY plaquette
    has holonomy `su2NegOne = -I₂`, hence `plaqCubeCellField = -1` and `1 - plaqCubeCellField = 2`
    at EVERY site. -/
private def su2PiFluxConfig {m : ℕ} [NeZero (2 * m)] : Link4D (cube4 (2 * m)) → SU2Group :=
  fun e ↦
    if e.2 = 0 ∧ ((e.1 1).val + (e.1 2).val + (e.1 3).val) % 2 = 1 then su2NegOne
    else if e.2 = 1 ∧ ((e.1 2).val + (e.1 3).val) % 2 = 1 then su2NegOne
    else if e.2 = 2 ∧ (e.1 3).val % 2 = 1 then su2NegOne
    else 1

private lemma zmod_add_one_val_mod2 {m : ℕ} [NeZero (2 * m)] (a : ZMod (2 * m)) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  have hlt : a.val < 2 * m := ZMod.val_lt a
  by_cases h : a.val + 1 < 2 * m
  · have hcast : a + 1 = (((a.val + 1 : ℕ) : ZMod (2 * m))) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hcast, ZMod.val_natCast_of_lt h]
  · have heq : a.val + 1 = 2 * m := by omega
    have hval : (a + 1).val = 0 := zmod_add_one_val_of_eq a heq
    rw [hval, heq]; omega

private lemma su2PiFluxConfig_holonomy {m : ℕ} [NeZero (2 * m)]
    (p : Plaquette4D (cube4 (2 * m))) :
    plaquetteHolonomy4D (su2PiFluxConfig (m := m)) p = su2NegOne := by
  rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  have hmul_flip : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (p ↔ ¬ q) → (if p then su2NegOne else 1) * (if q then su2NegOne else 1)⁻¹ = su2NegOne := by
    intro p q _ _ hiff
    by_cases hp : p
    · have hnq : ¬ q := hiff.mp hp; simp [hp, hnq]
    · have hq : q := by by_contra hnq; exact hp (hiff.mpr hnq)
      simp [hp, hq, su2NegOne_inv_sdsm]
  have hcases := fin4_lt_pair_cases a b hab
  rcases hcases with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · -- (0, 1):
    have ha1 : su2PiFluxConfig (m := m) (y, 0) =
        if ((y 1).val + (y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 1, 0) =
        if (((y 1) + 1).val + (y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb_eq : su2PiFluxConfig (m := m) (shiftSite4D y 0, 1) =
        su2PiFluxConfig (m := m) (y, 1) := by
      simp [su2PiFluxConfig, shiftSite4D]
    change su2PiFluxConfig (y, 0) * su2PiFluxConfig (shiftSite4D y 0, 1) *
        (su2PiFluxConfig (shiftSite4D y 1, 0))⁻¹ * (su2PiFluxConfig (y, 1))⁻¹ = su2NegOne
    rw [hb_eq]
    have hcomm : su2PiFluxConfig (m := m) (y, 0) * su2PiFluxConfig (m := m) (y, 1) *
        (su2PiFluxConfig (m := m) (shiftSite4D y 1, 0))⁻¹ *
        (su2PiFluxConfig (m := m) (y, 1))⁻¹ =
        su2PiFluxConfig (m := m) (y, 0) * (su2PiFluxConfig (m := m) (shiftSite4D y 1, 0))⁻¹ := by
      have hc : (su2PiFluxConfig (m := m) (shiftSite4D y 1, 0))⁻¹ *
            (su2PiFluxConfig (m := m) (y, 1))⁻¹ =
          (su2PiFluxConfig (m := m) (y, 1))⁻¹ *
            (su2PiFluxConfig (m := m) (shiftSite4D y 1, 0))⁻¹ := by
        rw [ha2]; split_ifs <;> simp [su2NegOne_inv_sdsm, su2NegOne_comm_sdsm]
      rw [mul_assoc (su2PiFluxConfig (m := m) (y, 0) * su2PiFluxConfig (m := m) (y, 1)), hc,
        ← mul_assoc, mul_inv_cancel_right]
    rw [hcomm, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 1 + 1).val % 2 = ((y 1).val + 1) % 2 := zmod_add_one_val_mod2 (y 1)
      omega)
  · -- (0, 2):
    have ha1 : su2PiFluxConfig (m := m) (y, 0) =
        if ((y 1).val + (y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 2, 0) =
        if ((y 1).val + ((y 2) + 1).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb_eq : su2PiFluxConfig (m := m) (shiftSite4D y 0, 2) =
        su2PiFluxConfig (m := m) (y, 2) := by
      simp [su2PiFluxConfig, shiftSite4D]
    change su2PiFluxConfig (y, 0) * su2PiFluxConfig (shiftSite4D y 0, 2) *
        (su2PiFluxConfig (shiftSite4D y 2, 0))⁻¹ * (su2PiFluxConfig (y, 2))⁻¹ = su2NegOne
    rw [hb_eq]
    have hcomm : su2PiFluxConfig (m := m) (y, 0) * su2PiFluxConfig (m := m) (y, 2) *
        (su2PiFluxConfig (m := m) (shiftSite4D y 2, 0))⁻¹ *
        (su2PiFluxConfig (m := m) (y, 2))⁻¹ =
        su2PiFluxConfig (m := m) (y, 0) * (su2PiFluxConfig (m := m) (shiftSite4D y 2, 0))⁻¹ := by
      have hc : (su2PiFluxConfig (m := m) (shiftSite4D y 2, 0))⁻¹ *
            (su2PiFluxConfig (m := m) (y, 2))⁻¹ =
          (su2PiFluxConfig (m := m) (y, 2))⁻¹ *
            (su2PiFluxConfig (m := m) (shiftSite4D y 2, 0))⁻¹ := by
        rw [ha2]; split_ifs <;> simp [su2NegOne_inv_sdsm, su2NegOne_comm_sdsm]
      rw [mul_assoc (su2PiFluxConfig (m := m) (y, 0) * su2PiFluxConfig (m := m) (y, 2)), hc,
        ← mul_assoc, mul_inv_cancel_right]
    rw [hcomm, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 2 + 1).val % 2 = ((y 2).val + 1) % 2 := zmod_add_one_val_mod2 (y 2)
      omega)
  · -- (0, 3):
    have ha1 : su2PiFluxConfig (m := m) (y, 0) =
        if ((y 1).val + (y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 3, 0) =
        if ((y 1).val + (y 2).val + ((y 3) + 1).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb1 : su2PiFluxConfig (m := m) (shiftSite4D y 0, 3) = 1 := by simp [su2PiFluxConfig]
    have hb2 : su2PiFluxConfig (m := m) (y, 3) = 1 := by simp [su2PiFluxConfig]
    change su2PiFluxConfig (y, 0) * su2PiFluxConfig (shiftSite4D y 0, 3) *
        (su2PiFluxConfig (shiftSite4D y 3, 0))⁻¹ * (su2PiFluxConfig (y, 3))⁻¹ = su2NegOne
    rw [hb1, hb2, mul_one, inv_one, mul_one, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 3 + 1).val % 2 = ((y 3).val + 1) % 2 := zmod_add_one_val_mod2 (y 3)
      omega)
  · -- (1, 2):
    have ha1 : su2PiFluxConfig (m := m) (y, 1) =
        if ((y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 2, 1) =
        if (((y 2) + 1).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb_eq : su2PiFluxConfig (m := m) (shiftSite4D y 1, 2) =
        su2PiFluxConfig (m := m) (y, 2) := by
      simp [su2PiFluxConfig, shiftSite4D]
    change su2PiFluxConfig (y, 1) * su2PiFluxConfig (shiftSite4D y 1, 2) *
        (su2PiFluxConfig (shiftSite4D y 2, 1))⁻¹ * (su2PiFluxConfig (y, 2))⁻¹ = su2NegOne
    rw [hb_eq]
    have hcomm : su2PiFluxConfig (m := m) (y, 1) * su2PiFluxConfig (m := m) (y, 2) *
        (su2PiFluxConfig (m := m) (shiftSite4D y 2, 1))⁻¹ *
        (su2PiFluxConfig (m := m) (y, 2))⁻¹ =
        su2PiFluxConfig (m := m) (y, 1) * (su2PiFluxConfig (m := m) (shiftSite4D y 2, 1))⁻¹ := by
      have hc : (su2PiFluxConfig (m := m) (shiftSite4D y 2, 1))⁻¹ *
            (su2PiFluxConfig (m := m) (y, 2))⁻¹ =
          (su2PiFluxConfig (m := m) (y, 2))⁻¹ *
            (su2PiFluxConfig (m := m) (shiftSite4D y 2, 1))⁻¹ := by
        rw [ha2]; split_ifs <;> simp [su2NegOne_inv_sdsm, su2NegOne_comm_sdsm]
      rw [mul_assoc (su2PiFluxConfig (m := m) (y, 1) * su2PiFluxConfig (m := m) (y, 2)), hc,
        ← mul_assoc, mul_inv_cancel_right]
    rw [hcomm, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 2 + 1).val % 2 = ((y 2).val + 1) % 2 := zmod_add_one_val_mod2 (y 2)
      omega)
  · -- (1, 3):
    have ha1 : su2PiFluxConfig (m := m) (y, 1) =
        if ((y 2).val + (y 3).val) % 2 = 1 then su2NegOne else 1 := by simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 3, 1) =
        if ((y 2).val + ((y 3) + 1).val) % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb1 : su2PiFluxConfig (m := m) (shiftSite4D y 1, 3) = 1 := by simp [su2PiFluxConfig]
    have hb2 : su2PiFluxConfig (m := m) (y, 3) = 1 := by simp [su2PiFluxConfig]
    change su2PiFluxConfig (y, 1) * su2PiFluxConfig (shiftSite4D y 1, 3) *
        (su2PiFluxConfig (shiftSite4D y 3, 1))⁻¹ * (su2PiFluxConfig (y, 3))⁻¹ = su2NegOne
    rw [hb1, hb2, mul_one, inv_one, mul_one, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 3 + 1).val % 2 = ((y 3).val + 1) % 2 := zmod_add_one_val_mod2 (y 3)
      omega)
  · -- (2, 3):
    have ha1 : su2PiFluxConfig (m := m) (y, 2) =
        if (y 3).val % 2 = 1 then su2NegOne else 1 := by simp [su2PiFluxConfig]
    have ha2 : su2PiFluxConfig (m := m) (shiftSite4D y 3, 2) =
        if ((y 3) + 1).val % 2 = 1 then su2NegOne else 1 := by
      simp [su2PiFluxConfig, shiftSite4D]
    have hb1 : su2PiFluxConfig (m := m) (shiftSite4D y 2, 3) = 1 := by simp [su2PiFluxConfig]
    have hb2 : su2PiFluxConfig (m := m) (y, 3) = 1 := by simp [su2PiFluxConfig]
    change su2PiFluxConfig (y, 2) * su2PiFluxConfig (shiftSite4D y 2, 3) *
        (su2PiFluxConfig (shiftSite4D y 3, 2))⁻¹ * (su2PiFluxConfig (y, 3))⁻¹ = su2NegOne
    rw [hb1, hb2, mul_one, inv_one, mul_one, ha1, ha2]
    exact hmul_flip _ _ (by
      have h1 : (y 3 + 1).val % 2 = ((y 3).val + 1) % 2 := zmod_add_one_val_mod2 (y 3)
      omega)

private lemma su2_empty_rough_dom_shell
    {M R : ℕ} [NeZero M] (_hR : 1 ≤ R) (hM : 4 * R + 4 ≤ M) {δ₀ : ℝ}
    {U : Link4D (cube4 M) → SU2Group}
    (hsmall : ∀ x : Site4D (cube4 M),
      1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x U < δ₀) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    U ∈ roughSpanGoodEvent s δ₀ M 0 R ∧
    roughOuterShell s δ₀ M 0 R U =
      Finset.univ.filter (fun y : Site4D (cube4 M) ↦ torusInfDist M 0 y = 2 * R) ∧
    roughStopDom s δ₀ M 0 R U =
      Finset.univ.filter (fun v : Site4D (cube4 M) ↦ torusInfDist M 0 v < 2 * R) := by
  classical
  intro s
  have hB_empty : roughSiteFinset s δ₀ M U = ∅ := by
    ext x
    rw [mem_roughSiteFinset_iff]
    simp only [Finset.notMem_empty, iff_false, not_le]
    exact hsmall x
  have hreach_empty : roughOuterReachOf M 0 R ∅ = ∅ := by
    ext x; simp [roughOuterReachOf]
  have hext_eq : roughOuterExtOf M 0 R ∅ =
      Finset.univ.filter (fun x : Site4D (cube4 M) ↦ 2 * R < torusInfDist M 0 x) := by
    ext x; simp [roughOuterExtOf, hreach_empty]
  have hsh_eq : roughOuterShellOf M 0 R ∅ =
      Finset.univ.filter (fun y : Site4D (cube4 M) ↦ torusInfDist M 0 y = 2 * R) := by
    ext y
    simp only [roughOuterShellOf, hext_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hy2R, _, x, hx_gt, hxy⟩
      have htr := torusInfDist_triangle (0 : Site4D (cube4 M)) y x
      rw [torusInfDist_symm M y x] at htr; omega
    · intro hy_eq
      obtain ⟨w, hw_d, hw_y⟩ := exists_outer_neighbor_of_dist_eq (by omega) 0 y hy_eq
      exact ⟨by omega, by omega, by omega, w, by omega, hw_y⟩
  have hdom_eq : roughStopDomOf M 0 R ∅ =
      Finset.univ.filter (fun v : Site4D (cube4 M) ↦ torusInfDist M 0 v < 2 * R) := by
    ext v
    simp only [roughStopDomOf, hext_eq, hsh_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_filter]
    omega
  refine ⟨?_, ?_, ?_⟩
  · change ∀ x ∈ roughOuterReachOf M 0 R _, _; rw [hB_empty, hreach_empty]; simp
  · unfold roughOuterShell; rw [hB_empty, hsh_eq]
  · unfold roughStopDom; rw [hB_empty, hdom_eq]

private lemma su2_piFlux_no_shell
    {m R : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m)
    {δ₀ : ℝ} (hδ0_le2 : δ₀ ≤ 2) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    (∀ x : Site4D (cube4 (2 * m)), 1 - plaqCubeCellField s x (su2PiFluxConfig (m := m)) = 2) ∧
    su2PiFluxConfig (m := m) ∉ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
    ∀ Sg : Finset (Site4D (cube4 (2 * m))),
      (∀ y ∈ Sg, 1 - plaqCubeCellField s y (su2PiFluxConfig (m := m)) < δ₀) →
      ∃ (L : List (Site4D (cube4 (2 * m)))) (hne : L ≠ []),
        torusInfDist (2 * m) 0 (L.head hne) < R ∧
        2 * R ≤ torusInfDist (2 * m) 0 (L.getLast hne) ∧
        (∀ i : ℕ, ∀ h : i + 1 < L.length, torusInfDist (2 * m) (L[i]) (L[i + 1]) ≤ 1) ∧
        ∀ y ∈ L, y ∉ Sg := by
  classical
  intro s
  have hsneg : s su2NegOne = -2 := su2NegOne_wilsonPlaq_sdsm
  have hsone : s 1 = 2 := su2One_wilsonPlaq_sdsm
  have hdef : ∀ x : Site4D (cube4 (2 * m)),
      1 - plaqCubeCellField s x (su2PiFluxConfig (m := m)) = 2 := fun x ↦ by
    unfold plaqCubeCellField
    simp_rw [su2PiFluxConfig_holonomy, hsneg, hsone]
    rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
  let ray (t : ℕ) : Site4D (cube4 (2 * m)) := fun μ ↦ if μ = 0 then (t : ZMod (2 * m)) else 0
  have hray_d : ∀ t : ℕ, t ≤ 2 * R → torusInfDist (2 * m) 0 (ray t) = t := fun t ht ↦ by
    have hr0 : ray t 0 = (t : ZMod (2 * m)) := ite_eq_left rfl
    have hd : torusCoordDist (2 * m) 0 (t : ZMod (2 * m)) = t := by
      have h := torusCoordDist_add_nat_eq (M := 2 * m) (k := t) (by omega) 0
      rw [zero_add] at h
      exact h
    refine le_antisymm ?_ ?_
    · unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      change torusCoordDist (2 * m) ((0 : Site4D (cube4 (2 * m))) μ) (ray t μ) ≤ t
      by_cases hμ : μ = 0
      · subst hμ
        rw [hr0]
        exact le_of_eq hd
      · have hr : ray t μ = 0 := ite_eq_right hμ
        rw [hr]
        exact (le_of_eq (torusCoordDist_self (2 * m) _)).trans (Nat.zero_le t)
    · have hle : torusCoordDist (2 * m) ((0 : Site4D (cube4 (2 * m))) 0) (ray t 0) ≤
          torusInfDist (2 * m) 0 (ray t) :=
        Finset.le_sup (f := fun μ : Fin 4 ↦
          torusCoordDist (2 * m) ((0 : Site4D (cube4 (2 * m))) μ) (ray t μ))
          (Finset.mem_univ (0 : Fin 4))
      rw [hr0] at hle
      exact (le_of_eq hd.symm).trans hle
  have hray_step : ∀ t : ℕ, torusInfDist (2 * m) (ray t) (ray (t + 1)) ≤ 1 := fun t ↦ by
    have heq : ray (t + 1) = shiftSite4D (ray t) 0 := by
      funext μ
      by_cases hμ : μ = 0
      · subst hμ
        have h1 : ray (t + 1) 0 = ((t + 1 : ℕ) : ZMod (2 * m)) := ite_eq_left rfl
        have h2 : ray t 0 = (t : ZMod (2 * m)) := ite_eq_left rfl
        have h3 : shiftSite4D (ray t) 0 0 = ray t 0 + 1 := by
          unfold shiftSite4D
          exact Function.update_self _ _ _
        have h4 : ((t + 1 : ℕ) : ZMod (2 * m)) = (t : ZMod (2 * m)) + 1 := Nat.cast_succ t
        exact h1.trans (h4.trans
          ((congrArg (fun z : ZMod (2 * m) ↦ z + 1) h2).symm.trans h3.symm))
      · have h1 : ray (t + 1) μ = 0 := ite_eq_right hμ
        have h2 : ray t μ = 0 := ite_eq_right hμ
        have h3 : shiftSite4D (ray t) 0 μ = ray t μ := by
          unfold shiftSite4D
          exact Function.update_of_ne hμ _ _
        exact h1.trans (h2.symm.trans h3.symm)
    rw [heq]; exact torusInfDist_shiftSite4D_le_one (ray t) 0
  refine ⟨hdef, ?_, ?_⟩
  · intro hgood
    have hallB : roughSiteFinset s δ₀ (2 * m) (su2PiFluxConfig (m := m)) = Finset.univ := by
      ext x
      rw [mem_roughSiteFinset_iff, hdef x]
      simp only [Finset.mem_univ, iff_true]
      exact hδ0_le2
    have hreach_ray : ∀ j : ℕ, j ≤ R →
        Relation.ReflTransGen (roughAnnStepOf (2 * m) 0 R Finset.univ)
          (ray (2 * R)) (ray (2 * R - j)) := by
      intro j hj
      induction j with
      | zero => exact Relation.ReflTransGen.refl
      | succ j' ih =>
        have hstep_rev : torusInfDist (2 * m) (ray (2 * R - j')) (ray (2 * R - (j' + 1))) ≤ 1 := by
          rw [torusInfDist_symm]
          have heq : 2 * R - j' = (2 * R - (j' + 1)) + 1 := by omega
          rw [heq]; exact hray_step (2 * R - (j' + 1))
        refine Relation.ReflTransGen.tail (ih (by omega))
          ⟨⟨by rw [hray_d _ (by omega)]; omega, by rw [hray_d _ (by omega)]; omega⟩,
           ⟨by rw [hray_d _ (by omega)]; omega, by rw [hray_d _ (by omega)]; omega⟩,
           Finset.mem_univ _, Finset.mem_univ _, hstep_rev⟩
    have hR_reach : ray R ∈ roughOuterReachOf (2 * m) 0 R
        (roughSiteFinset s δ₀ (2 * m) (su2PiFluxConfig (m := m))) := by
      rw [hallB]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ray (2 * R), hray_d (2 * R) le_rfl,
        Finset.mem_univ _, ?_⟩
      have hsub : 2 * R - R = R := by omega
      have hr := hreach_ray R le_rfl
      rwa [hsub] at hr
    have hgt := hgood (ray R) hR_reach
    rw [hray_d R (by omega)] at hgt; omega
  · intro Sg hSg
    have hSg_empty : Sg = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy
      have h2lt : 1 - plaqCubeCellField s y (su2PiFluxConfig (m := m)) < δ₀ := hSg y hy
      rw [hdef y] at h2lt; linarith
    let L : List (Site4D (cube4 (2 * m))) := (List.range (2 * R + 1)).map ray
    have hL_len : L.length = 2 * R + 1 := by simp [L]
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by rw [hL_len]; omega)
    refine ⟨L, hL_ne, ?_, ?_, ?_, fun y _ ↦ by rw [hSg_empty]; exact Finset.notMem_empty y⟩
    · have hhd : L.head hL_ne = ray 0 := by rw [List.head_eq_getElem_zero]; simp [L]
      rw [hhd, hray_d 0 (Nat.zero_le _)]; omega
    · have hlast : L.getLast hL_ne = ray (2 * R) := by rw [List.getLast_eq_getElem]; simp [L]
      rw [hlast]
      exact le_of_eq (hray_d (2 * R) le_rfl).symm
    · intro i hi
      have h1 : L[i] = ray i := by simp [L]
      have h2 : L[i + 1] = ray (i + 1) := by simp [L]
      rw [h1, h2]; exact hray_step i

/-- **SDSM4 (`su2_stoppingDomain_vacuum_constField_and_roughRay_foils`):**
    Three-way `SU2Group` contrast controls on every even 4-torus `cube4 (2 * m)` (`1 ≤ R`,
    `4 * R + 4 ≤ 2 * m`, `0 < δ₀ ≤ 2`, flux quantum `1 ≤ q ≤ m`,
    `(1 - Real.cos (q * Real.pi / m)) / 6 < δ₀`, plus `q_m = ⌊θ₀ * m / π⌋` uniform-in-`m, R`
    constant-field scaling per `#406` Item 3):
    1. **Pure vacuum `U = 1`:** `1 ∈ roughSpanGoodEvent`, `roughOuterShell = ∂_out`, and
       `roughStopDom = B_{2R-1}`;
    2. **Constant small `(0, 1)` magnetic field `U_const(q)` (`#395` Counterexample 1):** explicit
       `U_const ∈ roughSpanGoodEvent` with `roughOuterShell = ∂_out`, `roughStopDom = B_{2R-1}`,
       ZERO rough cubes anywhere, YET strictly positive uniform cell deficit
       `1 - plaqCubeCellField x U_const = (1 - Real.cos (q * Real.pi / m)) / 6 > 0` at every site,
       AND for every `θ₀ ∈ (0, π]` with `(1 - Real.cos θ₀) / 6 < δ₀` and `2 * π ≤ θ₀ * m`,
       `q_m = ⌊θ₀ * m / π⌋` gives an `m, R`-independent lower floor
       `0 < (1 - Real.cos (θ₀ / 2)) / 6 ≤ 1 - plaqCubeCellField x U_const(q_m)`;
    3. **Exact `π`-flux rough-spanning foil `U_π`:** explicit `U_π` with
       `1 - plaqCubeCellField x U_π = 2` everywhere, `U_π ∉ roughSpanGoodEvent`, AND NO subset
       `Σ` of small-field sites separates `{d < R}` from `{d ≥ 2R}`. -/
theorem su2_stoppingDomain_vacuum_constField_and_roughRay_foils
    {m R q : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 4 * R + 4 ≤ 2 * m)
    (hq1 : 1 ≤ q) (hqm : q ≤ m)
    {δ₀ : ℝ} (hδ0_pos : 0 < δ₀) (hδ0_le2 : δ₀ ≤ 2)
    (hsmall_mag : (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6 < δ₀) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    ((1 : Link4D (cube4 (2 * m)) → SU2Group) ∈ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
      roughOuterShell s δ₀ (2 * m) 0 R (1 : Link4D (cube4 (2 * m)) → SU2Group) =
        Finset.univ.filter (fun y : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 y = 2 * R) ∧
      roughStopDom s δ₀ (2 * m) 0 R (1 : Link4D (cube4 (2 * m)) → SU2Group) =
        Finset.univ.filter (fun v : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 v < 2 * R)) ∧
    (∃ U_const : Link4D (cube4 (2 * m)) → SU2Group,
      U_const ∈ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
      roughOuterShell s δ₀ (2 * m) 0 R U_const =
        Finset.univ.filter (fun y : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 y = 2 * R) ∧
      roughStopDom s δ₀ (2 * m) 0 R U_const =
        Finset.univ.filter (fun v : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 v < 2 * R) ∧
      (∀ x : Site4D (cube4 (2 * m)),
        1 - plaqCubeCellField s x U_const = (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6) ∧
      0 < (1 - Real.cos ((q : ℝ) * Real.pi / (m : ℝ))) / 6) ∧
    (∀ θ₀ : ℝ, 0 < θ₀ → θ₀ ≤ Real.pi → (1 - Real.cos θ₀) / 6 < δ₀ →
      2 * Real.pi ≤ θ₀ * (m : ℝ) →
      ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
        U_unif ∈ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
        roughOuterShell s δ₀ (2 * m) 0 R U_unif =
          Finset.univ.filter (fun y : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 y = 2 * R) ∧
        roughStopDom s δ₀ (2 * m) 0 R U_unif =
          Finset.univ.filter (fun v : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 v < 2 * R) ∧
        0 < (1 - Real.cos (θ₀ / 2)) / 6 ∧
        ∀ x : Site4D (cube4 (2 * m)),
          (1 - Real.cos (θ₀ / 2)) / 6 ≤ 1 - plaqCubeCellField s x U_unif) ∧
    (∃ U_bad : Link4D (cube4 (2 * m)) → SU2Group,
      (∀ x : Site4D (cube4 (2 * m)), 1 - plaqCubeCellField s x U_bad = 2) ∧
      U_bad ∉ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
      ∀ Sg : Finset (Site4D (cube4 (2 * m))),
        (∀ y ∈ Sg, 1 - plaqCubeCellField s y U_bad < δ₀) →
        ∃ (L : List (Site4D (cube4 (2 * m)))) (hne : L ≠ []),
          torusInfDist (2 * m) 0 (L.head hne) < R ∧
          2 * R ≤ torusInfDist (2 * m) 0 (L.getLast hne) ∧
          (∀ i : ℕ, ∀ h : i + 1 < L.length, torusInfDist (2 * m) (L[i]) (L[i + 1]) ≤ 1) ∧
          ∀ y ∈ L, y ∉ Sg) := by
  intro s
  have hsone : s 1 = 2 := su2One_wilsonPlaq_sdsm
  have hvac_small : ∀ x : Site4D (cube4 (2 * m)),
      1 - plaqCubeCellField s x (1 : Link4D (cube4 (2 * m)) → SU2Group) < δ₀ := fun x ↦ by
    have hcell : plaqCubeCellField s x (1 : Link4D (cube4 (2 * m)) → SU2Group) = 1 := by
      unfold plaqCubeCellField
      have hhol : ∀ f : CubeFace4D,
          plaquetteHolonomy4D (1 : Link4D (cube4 (2 * m)) → SU2Group)
            (cubeShiftSite x f.1.1, f.1.2) = 1 := fun _ ↦ by unfold plaquetteHolonomy4D; simp
      simp_rw [hhol, hsone]
      rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    rw [hcell, sub_self]; exact hδ0_pos
  have hvac := su2_empty_rough_dom_shell hR hM hvac_small
  have hconst_dom := su2_empty_rough_dom_shell hR hM (U := su2ConstMagConfig (m := m) q) fun x ↦ by
    rw [su2ConstMagConfig_cell]; exact hsmall_mag
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm_r : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
  have hcos_lt : Real.cos ((q : ℝ) * Real.pi / (m : ℝ)) < 1 := by
    have harg_pos : 0 < (q : ℝ) * Real.pi / (m : ℝ) := div_pos (mul_pos hq_pos Real.pi_pos) hm_pos
    have harg_le : (q : ℝ) * Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      linarith [mul_le_mul_of_nonneg_right hqm_r Real.pi_pos.le]
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨harg_pos.le, harg_le⟩) harg_pos
    rwa [Real.cos_zero] at hlt
  have hunif : ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ ≤ Real.pi → (1 - Real.cos θ₀) / 6 < δ₀ →
      2 * Real.pi ≤ θ₀ * (m : ℝ) →
      ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
        U_unif ∈ roughSpanGoodEvent s δ₀ (2 * m) 0 R ∧
        roughOuterShell s δ₀ (2 * m) 0 R U_unif =
          Finset.univ.filter (fun y : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 y = 2 * R) ∧
        roughStopDom s δ₀ (2 * m) 0 R U_unif =
          Finset.univ.filter (fun v : Site4D (cube4 (2 * m)) ↦ torusInfDist (2 * m) 0 v < 2 * R) ∧
        0 < (1 - Real.cos (θ₀ / 2)) / 6 ∧
        ∀ x : Site4D (cube4 (2 * m)),
          (1 - Real.cos (θ₀ / 2)) / 6 ≤ 1 - plaqCubeCellField s x U_unif := by
    intro θ₀ hθ₀_pos hθ₀_pi hθ₀_lt h2pi
    obtain ⟨q_m, hq_m⟩ : ∃ n : ℕ, n = Nat.floor (θ₀ * (m : ℝ) / Real.pi) := ⟨_, rfl⟩
    have hpi_inv : (Real.pi)⁻¹ * Real.pi = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
    have hx_nn : (0 : ℝ) ≤ θ₀ * (m : ℝ) / Real.pi :=
      div_nonneg (mul_nonneg hθ₀_pos.le hm_pos.le) Real.pi_pos.le
    have hx_ge2 : (2 : ℝ) ≤ θ₀ * (m : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have hqm_le : (q_m : ℝ) ≤ θ₀ * (m : ℝ) / Real.pi := by
      rw [hq_m]; exact Nat.floor_le hx_nn
    have hqm_gt : θ₀ * (m : ℝ) / Real.pi - 1 < (q_m : ℝ) := by
      rw [hq_m]; linarith [Nat.lt_floor_add_one (θ₀ * (m : ℝ) / Real.pi)]
    have harg_le_θ : (q_m : ℝ) * Real.pi / (m : ℝ) ≤ θ₀ := by
      rw [div_le_iff₀ hm_pos]
      have h1 := mul_le_mul_of_nonneg_right hqm_le Real.pi_pos.le
      have h2 : θ₀ * (m : ℝ) / Real.pi * Real.pi = θ₀ * (m : ℝ) := by
        linear_combination (θ₀ * (m : ℝ)) * hpi_inv
      linarith
    have harg_ge_half : θ₀ / 2 ≤ (q_m : ℝ) * Real.pi / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hhalf : (θ₀ * (m : ℝ) / Real.pi) / 2 ≤ (q_m : ℝ) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hhalf Real.pi_pos.le
      have h2 : (θ₀ * (m : ℝ) / Real.pi) / 2 * Real.pi = θ₀ / 2 * (m : ℝ) := by
        linear_combination (θ₀ * (m : ℝ) / 2) * hpi_inv
      linarith
    have hcos_hi : Real.cos θ₀ ≤ Real.cos ((q_m : ℝ) * Real.pi / (m : ℝ)) := by
      rcases eq_or_lt_of_le harg_le_θ with heq | hlt
      · exact le_of_eq (congrArg Real.cos heq.symm)
      · exact (Real.strictAntiOn_cos
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.mpr ⟨hθ₀_pos.le, hθ₀_pi⟩) hlt).le
    have hcos_lo : Real.cos ((q_m : ℝ) * Real.pi / (m : ℝ)) ≤ Real.cos (θ₀ / 2) := by
      rcases eq_or_lt_of_le harg_ge_half with heq | hlt
      · exact le_of_eq (congrArg Real.cos heq.symm)
      · exact (Real.strictAntiOn_cos
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) hlt).le
    have hcos_half_lt : Real.cos (θ₀ / 2) < 1 := by
      have hlt : Real.cos (θ₀ / 2) < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) (by linarith)
      rwa [Real.cos_zero] at hlt
    have hu_dom := su2_empty_rough_dom_shell hR hM (δ₀ := δ₀)
      (U := su2ConstMagConfig (m := m) q_m) fun x ↦ by
        rw [su2ConstMagConfig_cell]; linarith only [hcos_hi, hθ₀_lt]
    refine ⟨su2ConstMagConfig (m := m) q_m, hu_dom.1, hu_dom.2.1, hu_dom.2.2,
      by linarith only [hcos_half_lt], fun x ↦ ?_⟩
    have hcell : 1 - plaqCubeCellField s x (su2ConstMagConfig (m := m) q_m) =
        (1 - Real.cos ((q_m : ℝ) * Real.pi / (m : ℝ))) / 6 := su2ConstMagConfig_cell q_m x
    rw [hcell]; linarith only [hcos_lo]
  exact ⟨hvac,
    ⟨su2ConstMagConfig (m := m) q, hconst_dom.1, hconst_dom.2.1, hconst_dom.2.2,
      fun x ↦ su2ConstMagConfig_cell q x, by linarith only [hcos_lt]⟩,
    hunif,
    ⟨su2PiFluxConfig (m := m), su2_piFlux_no_shell hR hM hδ0_le2⟩⟩

end SU2StoppingDomainFoils

end

end Aperanton.RoughStoppingDomainStrongMarkov4D
