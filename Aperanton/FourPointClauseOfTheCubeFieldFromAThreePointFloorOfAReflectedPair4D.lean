/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D
import Aperanton.RescaledUrsell4LowerBound4D
import Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D

/-!
# The four-point clause of the cube field from a three-point floor of a reflected pair

Namespace `Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The lattice Schwinger family `latS s β N a φ` of a site field on a periodic lattice with the
Wilson mean `ymExpect4D`; its four-point Ursell cumulant `ursellCumulant4` at a quadruple of
test functions `(f₀, f₁, f₀ ∘ θ, f₁ ∘ θ)`, `θ` the time reflection (`osReflQuadruple4D`); the
rescaled cube field `faithfulRescaledCubeField` of a faithful carrier and its family
`faithfulRescaledCubeFam` along the two-loop schedule of root 626; the pairing, the third and the
fourth cumulant of a reflected pair of root 2209.

## What it proves

* `latS_subProd_eq_expect`, `latS_subProd_pair`, `latS_subProd_four`: the values of the lattice
  Schwinger family at the sub-tuples of a quadruple of real test functions are the means of the
  products of the smeared fields.
* `reflCumulant4_eq_of_seven_means`: the fourth cumulant of a reflected pair from the mean of the
  four-fold product and the six means of the pairs.
* `ursellCumulant4_eq_reflCumulant4_of_reflected_quadruple`,
  `ursellCumulant4_osRefl_eq_reflCumulant4`: FOR A CONTINUOUS FIELD THAT READS THE CELL AND HAS
  ONE-POINT FUNCTIONS ZERO, THE FOUR-POINT URSELL CUMULANT AT THE REFLECTED QUADRUPLE IS THE
  FOURTH CUMULANT OF THE REFLECTED PAIR OF THE TWO SMEARED FIELDS; it is real.
* `readsUpperHalf_smeared`: the smeared field of a test function supported at positive time reads
  the upper half of the lattice.
* `reflCumulant3_sq_le_ursellCumulant4_osRefl`: THE BOUND WITH ANY THIRD FUNCTION. For a
  continuous `D` that reads the upper half, the square of the third cumulant of the two reflected
  smeared fields and `D` is at most (the real part of the Ursell cumulant plus the two products
  of pairings) times the pairing of `D` with itself. The library's
  `os_refl_skewness_sq_le_ursellCumulant4` is the case in which `D` is the first smeared field.
* `ursellCumulant4_osRefl_ge_of_three_point`: the lower bound `δ ≤ ‖ursellCumulant4 …‖` from
  `(δ + the two products of pairings) ⟨D, D⟩ ≤ (third cumulant)²`.
* `continuous_faithfulRescaledCubeField`, `faithfulRescaledCubeField_cellRefl0`,
  `faithfulRescaledCubeField_local`: the rescaled cube field is continuous, reads the cell and is
  local at the radius one.
* `ursellCumulant4_cubeFam_osRefl_eq_reflCumulant4`,
  `ursellCumulant4_cubeFam_osRefl_ge_of_three_point`: the two statements for the family of the
  rescaled cube field at a rung.
* `fourPointClause_of_reflected_three_point_floor`,
  `exists_fourPointClause_of_reflected_three_point_floor`: THE FOUR-POINT CLAUSE. Along the
  two-loop schedule, if eventually in the rung there is a continuous function of the upper half
  with `(δ₄ + the two products of pairings) ⟨D, D⟩ ≤ (third cumulant)²` for the two smeared
  rescaled cube fields (`ReflectedThreePointFloorAt`), then eventually
  `δ₄ ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam …) T₀‖` at the reflected quadruple `T₀`.

## The domain of the theorems

Every compact group and class function for the first part; every faithful carrier, every
coupling sequence and every `K` for the schedule part. The test functions are real, supported
in a ball of a radius `R` below the physical length of the schedule and at times at least
`t₀ > 0`.

## Its place

THE FIELD IT WORKS TOWARDS: the four-point lower bound of `CoverSpanningCutSetLayer2AHyp` (root
626; the second premise of root 1594): its last conjunct is the conclusion of
`exists_fourPointClause_of_reflected_three_point_floor`.
-/

open Filter Topology

namespace Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D

noncomputable section

/-! ## Section 1. The lattice Schwinger family at the sub-tuples of a real quadruple -/

/-- The value of the lattice Schwinger family at a sub-tuple of a quadruple of real test
    functions is the mean of the product of the smeared fields. -/
theorem latS_subProd_eq_expect {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (T : SeparatedTestQuadruple4D)
    (hreal : ∀ (k : Fin 4) (v : Spacetime4), (T.f k v).im = 0)
    {m : ℕ} (ι : Fin m ↪ Fin 4) :
    latS s β N a φ m (T.subProd ι) =
      ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin m, smeared N a φ (T.f (ι k)) U) : ℝ) : ℂ) := by
  rw [latS_apply]
  exact latticeSchwinger_prod_eq_expect hs β N a φ hcont m T.R T.hR (fun k ↦ T.f (ι k))
    (fun k v hv ↦ T.hf_bdd (ι k) v hv) (fun k v ↦ hreal (ι k) v)

/-- The value at a pair of the quadruple. -/
theorem latS_subProd_pair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (T : SeparatedTestQuadruple4D)
    (hreal : ∀ (k : Fin 4) (v : Spacetime4), (T.f k v).im = 0)
    (i j : Fin 4) (hij : i ≠ j) :
    latS s β N a φ 2 (T.subProd (quadEmb2 i j hij)) =
      ((ymExpect4D G s β N
        (fun U ↦ smeared N a φ (T.f i) U * smeared N a φ (T.f j) U) : ℝ) : ℂ) := by
  have h : (fun U : Link4D N → G ↦
        ∏ k : Fin 2, smeared N a φ (T.f (quadEmb2 i j hij k)) U) =
      fun U ↦ smeared N a φ (T.f i) U * smeared N a φ (T.f j) U := by
    funext U
    rw [Fin.prod_univ_two]
    rfl
  rw [latS_subProd_eq_expect hs β N a φ hcont T hreal, h]

/-- The value at the whole quadruple. -/
theorem latS_subProd_four {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (T : SeparatedTestQuadruple4D)
    (hreal : ∀ (k : Fin 4) (v : Spacetime4), (T.f k v).im = 0) :
    latS s β N a φ 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
      ((ymExpect4D G s β N
        (fun U ↦ smeared N a φ (T.f 0) U * smeared N a φ (T.f 1) U *
          smeared N a φ (T.f 2) U * smeared N a φ (T.f 3) U) : ℝ) : ℂ) := by
  have h : (fun U : Link4D N → G ↦
        ∏ k : Fin 4, smeared N a φ (T.f (Function.Embedding.refl (Fin 4) k)) U) =
      fun U ↦ smeared N a φ (T.f 0) U * smeared N a φ (T.f 1) U *
        smeared N a φ (T.f 2) U * smeared N a φ (T.f 3) U := by
    funext U
    rw [Fin.prod_univ_four]
    rfl
  rw [latS_subProd_eq_expect hs β N a φ hcont T hreal, h]

/-! ## Section 2. The Ursell cumulant at a reflected quadruple -/

/-- The fourth cumulant of a reflected pair from the mean of the four-fold product and the six
    means of the pairs. -/
theorem reflCumulant4_eq_of_seven_means {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B : (Link4D N → G) → ℝ) :
    reflCumulant4 s β N A B =
      ymExpect4D G s β N
          (fun U ↦ A U * B U * A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) -
        ymExpect4D G s β N (fun U ↦ A U * B U) *
          ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) -
        ymExpect4D G s β N (fun U ↦ A U * A (reflLinkConfig0 U)) *
          ymExpect4D G s β N (fun U ↦ B U * B (reflLinkConfig0 U)) -
        ymExpect4D G s β N (fun U ↦ A U * B (reflLinkConfig0 U)) *
          ymExpect4D G s β N (fun U ↦ B U * A (reflLinkConfig0 U)) := by
  have e1 : (fun U : Link4D N → G ↦
        A U * B U * A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) =
      fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U) := by
    funext U
    ring
  have e2 : ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A U * B U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun U ↦ A U * B U)
  have e3 : (fun U : Link4D N → G ↦ A U * A (reflLinkConfig0 U)) =
      fun U ↦ A (reflLinkConfig0 U) * A U := by
    funext U
    ring
  have e4 : (fun U : Link4D N → G ↦ B U * B (reflLinkConfig0 U)) =
      fun U ↦ B (reflLinkConfig0 U) * B U := by
    funext U
    ring
  have e5 : (fun U : Link4D N → G ↦ A U * B (reflLinkConfig0 U)) =
      fun U ↦ B (reflLinkConfig0 U) * A U := by
    funext U
    ring
  have e6 : (fun U : Link4D N → G ↦ B U * A (reflLinkConfig0 U)) =
      fun U ↦ A (reflLinkConfig0 U) * B U := by
    funext U
    ring
  rw [e1, e2, e3, e4, e5, e6]
  unfold reflCumulant4 reflPairing
  ring

/-- **The Ursell cumulant at a reflected quadruple.** For a continuous field that reads the cell
    and has one-point functions zero, and a quadruple `(f₀, f₁, f₀ ∘ θ, f₁ ∘ θ)` of real test
    functions, the four-point Ursell cumulant of the lattice Schwinger family is the fourth
    cumulant of the reflected pair of the smeared fields of `f₀` and `f₁`. -/
theorem ursellCumulant4_eq_reflCumulant4_of_reflected_quadruple {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, latS s β N a φ 1 F = 0)
    (T : SeparatedTestQuadruple4D) {f₀ f₁ : SchwartzMap Spacetime4 ℂ}
    (h0 : T.f 0 = f₀) (h1 : T.f 1 = f₁) (h2 : T.f 2 = reflFn f₀) (h3 : T.f 3 = reflFn f₁)
    (hre₀ : ∀ v : Spacetime4, (f₀ v).im = 0) (hre₁ : ∀ v : Spacetime4, (f₁ v).im = 0) :
    ursellCumulant4 (latS s β N a φ) T =
      ((reflCumulant4 s β N (smeared N a φ f₀) (smeared N a φ f₁) : ℝ) : ℂ) := by
  have hreal : ∀ (k : Fin 4) (v : Spacetime4), (T.f k v).im = 0 := fun k v ↦
    match k with
    | 0 => by rw [h0]; exact hre₀ v
    | 1 => by rw [h1]; exact hre₁ v
    | 2 => by rw [h2]; exact hre₀ _
    | 3 => by rw [h3]; exact hre₁ _
  have hθ₀ : ∀ U : Link4D N → G,
      smeared N a φ (reflFn f₀) U = smeared N a φ f₀ (reflLinkConfig0 U) :=
    fun U ↦ smeared_timeRefl ha φ hcell f₀ U
  have hθ₁ : ∀ U : Link4D N → G,
      smeared N a φ (reflFn f₁) U = smeared N a φ f₁ (reflLinkConfig0 U) :=
    fun U ↦ smeared_timeRefl ha φ hcell f₁ U
  rw [ursellCumulant4_eq_of_one_eq_zero (latS s β N a φ) hS1 T,
    latS_subProd_four hs β N a φ hcont T hreal,
    latS_subProd_pair hs β N a φ hcont T hreal 0 1 (by decide),
    latS_subProd_pair hs β N a φ hcont T hreal 2 3 (by decide),
    latS_subProd_pair hs β N a φ hcont T hreal 0 2 (by decide),
    latS_subProd_pair hs β N a φ hcont T hreal 1 3 (by decide),
    latS_subProd_pair hs β N a φ hcont T hreal 0 3 (by decide),
    latS_subProd_pair hs β N a φ hcont T hreal 1 2 (by decide),
    h0, h1, h2, h3,
    reflCumulant4_eq_of_seven_means hs_conj hs_inv β N (smeared N a φ f₀) (smeared N a φ f₁)]
  simp only [hθ₀, hθ₁]
  push_cast
  ring

/-- The Ursell cumulant at the reflected quadruple of two symbols. -/
theorem ursellCumulant4_osRefl_eq_reflCumulant4 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, latS s β N a φ 1 F = 0)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) :
    ursellCumulant4 (latS s β N a φ)
        (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁) =
      ((reflCumulant4 s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) : ℝ) : ℂ) :=
  ursellCumulant4_eq_reflCumulant4_of_reflected_quadruple hs hs_conj hs_inv β ha hcont hcell
    hS1 (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁)
    rfl rfl rfl rfl x₀.2.1 x₁.2.1

/-! ## Section 3. The bound with any third function, and the lower bound -/

/-- The smeared field of a test function supported in `t₀ ≤ v₀`, `|v| ≤ R` reads the upper half
    of the lattice, when `r a ≤ t₀` and `R + r a < n a`. -/
theorem readsUpperHalf_smeared {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    {f : SchwartzMap Spacetime4 ℂ} {R t₀ : ℝ} (hR : 0 < R)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) :
    ReadsUpperHalf n (smeared N a φ f) :=
  fun U V hUV ↦
    smeared_congr_of_posHalf hN0 ha φ r hloc hR hf_bdd hf_pos hlow hhigh U V hUV

/-- **The bound with any third function.** For a continuous local field that reads the cell and
    has one-point functions zero, two symbols supported at positive time and a continuous `D`
    that reads the upper half: the square of the third cumulant of the two reflected smeared
    fields and `D` is at most (the real part of the four-point Ursell cumulant at the reflected
    quadruple plus the two products of pairings) times the pairing of `D` with itself. -/
theorem reflCumulant3_sq_le_ursellCumulant4_osRefl {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, latS s β N a φ 1 F = 0)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {D : (Link4D N → G) → ℝ} (hD : Continuous D) (hDs : ReadsUpperHalf n D) :
    reflCumulant3 s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) D ^ 2 ≤
      ((ursellCumulant4 (latS s β N a φ)
            (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁)).re +
          reflPairing s β N (smeared N a φ x₀.1) (smeared N a φ x₀.1) *
            reflPairing s β N (smeared N a φ x₁.1) (smeared N a φ x₁.1) +
          reflPairing s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) *
            reflPairing s β N (smeared N a φ x₁.1) (smeared N a φ x₀.1)) *
        reflPairing s β N D D := by
  rw [ursellCumulant4_osRefl_eq_reflCumulant4 hs hs_conj hs_inv β ha hcont hcell hS1 x₀ x₁ hR
    ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁, Complex.ofReal_re]
  exact reflCumulant3_sq_le hN0 hn hs hs_conj hs_inv β
    (continuous_smeared N a φ hcont x₀.1) (continuous_smeared N a φ hcont x₁.1) hD
    (readsUpperHalf_smeared hN0 ha φ r hloc hR hbdd₀ hpos₀ hlow hhigh)
    (readsUpperHalf_smeared hN0 ha φ r hloc hR hbdd₁ hpos₁ hlow hhigh) hDs

/-- **The lower bound of the Ursell cumulant from a third cumulant.** If
    `(δ + the two products of pairings) ⟨D, D⟩ ≤ (third cumulant)²` for a continuous `D` that
    reads the upper half and has `⟨D, D⟩ > 0`, then `δ ≤ ‖ursellCumulant4 …‖` at the reflected
    quadruple. -/
theorem ursellCumulant4_osRefl_ge_of_three_point {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, latS s β N a φ 1 F = 0)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {D : (Link4D N → G) → ℝ} (hD : Continuous D) (hDs : ReadsUpperHalf n D)
    (hDpos : 0 < reflPairing s β N D D) {δ : ℝ}
    (h3 : (δ +
          reflPairing s β N (smeared N a φ x₀.1) (smeared N a φ x₀.1) *
            reflPairing s β N (smeared N a φ x₁.1) (smeared N a φ x₁.1) +
          reflPairing s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) *
            reflPairing s β N (smeared N a φ x₁.1) (smeared N a φ x₀.1)) *
        reflPairing s β N D D ≤
      reflCumulant3 s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) D ^ 2) :
    δ ≤ ‖ursellCumulant4 (latS s β N a φ)
      (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁)‖ := by
  have h4 : δ ≤ reflCumulant4 s β N (smeared N a φ x₀.1) (smeared N a φ x₁.1) :=
    reflCumulant4_ge_of_three hN0 hn hs hs_conj hs_inv β
      (continuous_smeared N a φ hcont x₀.1) (continuous_smeared N a φ hcont x₁.1) hD
      (readsUpperHalf_smeared hN0 ha φ r hloc hR hbdd₀ hpos₀ hlow hhigh)
      (readsUpperHalf_smeared hN0 ha φ r hloc hR hbdd₁ hpos₁ hlow hhigh) hDs hDpos h3
  rw [ursellCumulant4_osRefl_eq_reflCumulant4 hs hs_conj hs_inv β ha hcont hcell hS1 x₀ x₁ hR
    ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁, Complex.norm_real, Real.norm_eq_abs]
  exact h4.trans (le_abs_self _)

/-! ## Section 4. The rescaled cube field of a faithful carrier -/

/-- The rescaled cube field is continuous at every site. -/
theorem continuous_faithfulRescaledCubeField {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) :
    Continuous (faithfulRescaledCubeField F Z β N x) :=
  cont_aff Z _ (fun y ↦ continuous_plaqCubeCellField (continuous_charPlaq G F.rep) y) x

/-- The rescaled cube field reads the cell. -/
theorem faithfulRescaledCubeField_cellRefl0 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U : Link4D N → G) :
    faithfulRescaledCubeField F Z β N (cellRefl0 x) U =
      faithfulRescaledCubeField F Z β N x (reflLinkConfig0 U) :=
  readsCell_aff Z _
    (fun y V ↦ plaqCubeCellField_cellRefl0 F.wilsonPlaq
      (fun g u ↦ charPlaq_conj G F.rep g u) (fun u ↦ charPlaq_inv G F.rep u) y V) x U

/-- The rescaled cube field is local at the radius one. -/
theorem faithfulRescaledCubeField_local {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    faithfulRescaledCubeField F Z β N x U = faithfulRescaledCubeField F Z β N x V := by
  change Z * (plaqCubeCellField F.wilsonPlaq x U - _) =
    Z * (plaqCubeCellField F.wilsonPlaq x V - _)
  rw [plaqCubeCellField_local F.wilsonPlaq x U V h]

/-- The Ursell cumulant of the family of the rescaled cube field at the reflected quadruple of
    two symbols is the fourth cumulant of the reflected pair of the two smeared fields. -/
theorem ursellCumulant4_cubeFam_osRefl_eq_reflCumulant4 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ)
    (ha : 0 < a_lat m)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) :
    ursellCumulant4 (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m)
        (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁) =
      ((reflCumulant4 F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (smeared (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1)
        (smeared (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1) : ℝ) : ℂ) :=
  ursellCumulant4_osRefl_eq_reflCumulant4 (continuous_charPlaq G F.rep)
    (fun g u ↦ charPlaq_conj G F.rep g u) (fun u ↦ charPlaq_inv G F.rep u) (β_lat m) ha
    (fun x ↦ continuous_faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m)) x)
    (fun x U ↦
      faithfulRescaledCubeField_cellRefl0 F (Z_lat m) (β_lat m) (cube4 (N_lat m)) x U)
    (fun F₁ ↦ faithfulRescaledCubeFam_one_eq_zero F N_lat a_lat β_lat Z_lat m F₁)
    x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁

/-- The lower bound of the Ursell cumulant of the family of the rescaled cube field at a rung
    from a third cumulant of the reflected pair of the two smeared fields. -/
theorem ursellCumulant4_cubeFam_osRefl_ge_of_three_point {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ)
    (ha : 0 < a_lat m)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    {n : ℕ} (hN0 : N_lat m = 2 * n)
    (hlow : a_lat m ≤ t₀) (hhigh : R + a_lat m < (n : ℝ) * a_lat m)
    {D : (Link4D (cube4 (N_lat m)) → G) → ℝ} (hD : Continuous D) (hDs : ReadsUpperHalf n D)
    (hDpos : 0 < reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) D D) {δ : ℝ}
    (h3 : (δ +
          reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1)
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1) *
            reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1)
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1) +
          reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1)
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1) *
            reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1)
              (smeared (cube4 (N_lat m)) (a_lat m)
                (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1)) *
        reflPairing F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) D D ≤
      reflCumulant3 F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (smeared (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₀.1)
        (smeared (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) x₁.1) D ^ 2) :
    δ ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m)
      (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁)‖ := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h0 : N_lat m = 0 := by rw [hN0, h]
      exact (NeZero.ne (N_lat m)) h0
    · exact h
  have hN0' : cube4 (N_lat m) 0 = 2 * n := hN0
  have hlow' : ((1 : ℕ) : ℝ) * a_lat m ≤ t₀ := by
    rw [Nat.cast_one, one_mul]
    exact hlow
  have hhigh' : R + ((1 : ℕ) : ℝ) * a_lat m < (n : ℝ) * a_lat m := by
    rw [Nat.cast_one, one_mul]
    exact hhigh
  exact ursellCumulant4_osRefl_ge_of_three_point hN0' hn (continuous_charPlaq G F.rep)
    (fun g u ↦ charPlaq_conj G F.rep g u) (fun u ↦ charPlaq_inv G F.rep u) (β_lat m) ha
    (fun x ↦ continuous_faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m)) x)
    1
    (fun x U V h ↦
      faithfulRescaledCubeField_local F (Z_lat m) (β_lat m) (cube4 (N_lat m)) x U V h)
    (fun x U ↦
      faithfulRescaledCubeField_cellRefl0 F (Z_lat m) (β_lat m) (cube4 (N_lat m)) x U)
    (fun F₁ ↦ faithfulRescaledCubeFam_one_eq_zero F N_lat a_lat β_lat Z_lat m F₁)
    x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hlow' hhigh' hD hDs hDpos h3

/-! ## Section 5. The four-point clause along the two-loop schedule -/

/-- The smeared rescaled cube field of the rung `m` of the two-loop schedule at a symbol. -/
def rungSmeared {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ) (x : Sym) :
    (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m))) x.1

/-- **The three-point floor of a reflected pair at the rung `m`**, with the constant `δ`: there
    is a continuous function `D` of the upper half of the torus of the rung, with `⟨D, D⟩ > 0`,
    such that `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the square of the third
    cumulant of `θA`, `θB` and `D`, where `A`, `B` are the smeared rescaled cube fields of the
    two symbols. -/
def ReflectedThreePointFloorAt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (x₀ x₁ : Sym) (δ : ℝ)
    (m : ℕ) : Prop :=
  ∃ D : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
    Continuous D ∧ ReadsUpperHalf (2 ^ K m * dyadicConfBase M₁ m) D ∧
    0 < reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) D D ∧
    (δ +
        reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₀) *
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) +
        reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) *
          reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (rungSmeared F ℓ_conf M₁ K β_sc m x₁) (rungSmeared F ℓ_conf M₁ K β_sc m x₀)) *
      reflPairing F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) D D ≤
    reflCumulant3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁) D ^ 2

/-- **The four-point clause from a three-point floor of a reflected pair.** Along the two-loop
    schedule, for two symbols supported in a ball of a radius `R < ℓ_conf` at times at least
    `t₀ > 0`: if the three-point floor of the reflected pair holds eventually in the rung with
    the constant `δ₄`, then eventually `δ₄ ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam …) T₀‖`
    at the reflected quadruple `T₀` of the two symbols. -/
theorem fourPointClause_of_reflected_three_point_floor {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {δ₄ : ℝ}
    (h3 : ∀ᶠ m : ℕ in atTop, ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ₄ m) :
    ∀ᶠ m : ℕ in atTop,
      δ₄ ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m)
        (osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁)‖ := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  obtain ⟨ha_pos, hprod, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have hc : 0 < min t₀ (ℓ_conf - R) := lt_min ht₀ (sub_pos.mpr hRℓ)
  have hsmall : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m < min t₀ (ℓ_conf - R) :=
    ha_zero.eventually (eventually_lt_nhds hc)
  filter_upwards [h3, hsmall] with m hm hsm
  obtain ⟨D, hD, hDs, hDpos, h3m⟩ := hm
  have hlow : twoLoopSpacing ℓ_conf M₁ m ≤ t₀ := (hsm.trans_le (min_le_left _ _)).le
  have hnℓ : ℓ_conf ≤
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K m := one_le_pow₀ (by norm_num)
    calc ℓ_conf = 1 * ℓ_conf := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ K m * ℓ_conf := mul_le_mul_of_nonneg_right h1 hℓ.le
      _ = (2 : ℝ) ^ K m * ((dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) := by
        rw [hprod m]
      _ = (2 : ℝ) ^ K m * (dyadicConfBase M₁ m : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
        ring
  have hhigh : R + twoLoopSpacing ℓ_conf M₁ m <
      ((2 ^ K m * dyadicConfBase M₁ m : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m := by
    have h2 : twoLoopSpacing ℓ_conf M₁ m < ℓ_conf - R := hsm.trans_le (min_le_right _ _)
    linarith
  exact ursellCumulant4_cubeFam_osRefl_ge_of_three_point F (twoLoopTorusSide M₁ K)
    (twoLoopSpacing ℓ_conf M₁) β_sc (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m
    (ha_pos m) x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ rfl hlow hhigh hD hDs hDpos
    h3m

/-- **The last conjunct of the second premise from a three-point floor of a reflected pair**:
    a quadruple and a positive constant with the four-point lower bound eventually in the
    rung. -/
theorem exists_fourPointClause_of_reflected_three_point_floor {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hRℓ : R < ℓ_conf) {δ₄ : ℝ} (hδ₄ : 0 < δ₄)
    (h3 : ∀ᶠ m : ℕ in atTop, ReflectedThreePointFloorAt F ℓ_conf M₁ K β_sc x₀ x₁ δ₄ m) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ : ℝ), 0 < δ ∧
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  ⟨osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁, δ₄, hδ₄,
    fourPointClause_of_reflected_three_point_floor F hℓ M₁ K β_sc x₀ x₁ hR ht₀ hδ₀₁ hbdd₀
      hbdd₁ hpos₀ hpos₁ hsep₀₁ hRℓ h3⟩

end

end Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
