/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
import Aperanton.CubeBumpLayerForm4D
import Aperanton.ColdCubeAllAxisCellCovAndTail4D

/-!
# The rung numbers of the excess with the stress field as sums over the cells

Namespace `Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D`.

## What it binds

The smeared field of a site field (`smeared`, `cellCoeffR`, `reflFn`, `smeared_timeRefl`,
`cellCoeffR_timeRefl`), the covariance and the third cumulant under Wilson's mean (`wCov`,
`wCum3`, root 2212), the numbers of the excess of the third cumulant with the stress field at a
rung of the two-loop schedule (`rungPairing`; `rungStress`, `rungStressPairing`,
`rungStressThird`, root 2451), the rescaled cube field (`faithfulRescaledCubeField`) and the
action of the signed permutations on the stress field (`plaqStressTensorField_actConf`).

## What it holds

1. SUMS (`wCov_comm`, `wCov_wsum_right`, `wCum3_wsum_right`, `expect_smeared_mul_smeared`,
   `wCov_smeared`, `wCum3_smeared`). For continuous site fields, the mean of the product of two
   smeared fields, their covariance and the third cumulant of three smeared fields are the
   sums over the cells of the cell integrals of the test functions times the same numbers of
   the cell fields.
2. THE STRESS FIELD READS THE CELL (`stress_cellRefl0`). For every class function `s` with
   `s (u⁻¹) = s u`, every lattice and every cell: the component `T₀₀` of the stress field at the
   reflected cell is `T₀₀` of the cell at the reflected configuration.
3. THE REFLECTED SMEARED FIELDS OF A RUNG (`rungSmeared_refl`, `rungStress_refl`). At a rung of
   the two-loop schedule, the smeared rescaled cube field and the smeared stress field of a
   symbol at the reflected configuration are the smeared fields of the reflected test
   function.
4. THE THREE NUMBERS (`rungPairing_eq_sum`, `rungStressPairing_eq_sum`,
   `rungStressThird_eq_sum`). With `c x σ` the cell integral of the symbol `x` over the cell
   `σ` and `Z` the scale of the rung: the pairing of two symbols is the sum over two cells of
   `c x (θσ) c y τ Z²` times the covariance of the cube fields of `σ`, `τ`; the pairing of the
   stress field of a symbol with itself is the sum of `c x (θσ) c x τ Z²` times the mean of the
   product of the stress fields of `σ`, `τ`; the third cumulant of the reflected pair of two
   symbols with the stress field of a third is the sum over three cells of
   `c x₂ ρ · c x₁ (θτ) · c x₀ (θσ)` times the third cumulant of the rescaled cube fields of `σ`,
   `τ` and the scaled stress field of `ρ`. `θ` is the reflection of the cells.

## The hypotheses

Continuity of the site fields in 1; the class function and its symmetry in 2; `0 < ℓ_conf` in 3
and 4. The statements are identities; they hold no constant.

## The controls

For a symbol whose cell integrals vanish off one cell the three sums of 4 have one term each,
the numbers of the cell fields themselves. `wCov_smeared` at `ψ = φ`, `g = f` is the variance
as the double sum of the covariances. The component `T₀₀` is even under the reflection of the
time; a component `T₀ᵢ` changes sign (the two signs of `plaqStressTensorField_actConf` are then
`-1` and `1`), so 2 is stated for `T₀₀` alone.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`exists_fourPointClause_of_stress_excess`, root 2451;
`StressExcessAtLargeRungs`, root 2489): its three numbers at a rung are, by 4, sums over cells
of covariances and third cumulants of cell fields, with the signs of the cell integrals; for
nonnegative symbols supported in thin tubes round three points of the axis every term of the
third sum has its three cells in a cone round the axis (root 2506).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D

noncomputable section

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
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
open Aperanton.FourPointClauseOfTheCubeFieldFromAThreePointFloorOfAReflectedPair4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheSlopeOfItsTwoPointFunctionInTheCoupling4D
open Aperanton.ThreePointFloorOfAReflectedPairFromTheLocalDialOfItsSecondField4D
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
open Aperanton.GaugeCurvatureDualAndStress4D (plaqStressTensorField
  continuous_plaqStressTensorField plaqStressTensorField_actConf actCell_reflAxis
  cellReflAxis_zero axisSign_reflAxis)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (wCum3_rotate wCum3_const_mul_right reflCumulant3_eq_wCum3_of_mean_zero rungStress
  rungStressPairing rungStressThird)
open Aperanton.CubeBumpLayerForm4D (ymExpect4D_sum_mul_sum)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D
  (cubeCubeCov faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov)
open Aperanton.LatticeGroup4D
open SignedPerm4

/-! ## Section 1. Sums -/

/-- The covariance under Wilson's mean is symmetric. -/
theorem wCov_comm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) :
    wCov s β N F H = wCov s β N H F := by
  have e : (fun U : Link4D N → G ↦ F U * H U) = fun U ↦ H U * F U := by
    funext U
    ring
  unfold wCov
  rw [e]
  ring

/-- The covariance with a weighted finite sum in the second place. -/
theorem wCov_wsum_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    wCov s β N F (fun U ↦ ∑ i ∈ t, c i * K i U) = ∑ i ∈ t, c i * wCov s β N F (K i) := by
  have h := wCov_const_mul_sum_right hs β N hF 1 t (fun i U ↦ c i * K i U)
    (fun i hi ↦ continuous_const.mul (hK i hi))
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 := wCov_const_mul_sum_right hs β N hF (c i) ({()} : Finset Unit) (fun _ ↦ K i)
    (fun _ _ ↦ hK i hi)
  simp only [Finset.sum_singleton] at h1
  exact h1

/-- The third cumulant with a weighted finite sum in the third place. -/
theorem wCum3_wsum_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hH : Continuous H) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (K : ι → (Link4D N → G) → ℝ) (hK : ∀ i ∈ t, Continuous (K i)) :
    wCum3 s β N F H (fun U ↦ ∑ i ∈ t, c i * K i U) =
      ∑ i ∈ t, c i * wCum3 s β N F H (K i) := by
  have h := wCum3_const_mul_sum_right hs β N hF hH 1 t (fun i U ↦ c i * K i U)
    (fun i hi ↦ continuous_const.mul (hK i hi))
  simp only [one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun i hi ↦ wCum3_const_mul_right hs β N hF hH (hK i hi) (c i)

/-- **The mean of the product of two smeared fields** is the double sum over the cells of the
    cell integrals times the means of the products of the cell fields. -/
theorem expect_smeared_mul_smeared {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ ψ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ x, Continuous (φ x)) (hψ : ∀ x, Continuous (ψ x))
    (f g : SchwartzMap Spacetime4 ℂ) :
    ymExpect4D G s β N (fun U ↦ smeared N a φ f U * smeared N a ψ g U) =
      ∑ σ : Site4D N, ∑ τ : Site4D N, cellCoeffR N a f σ * cellCoeffR N a g τ *
        ymExpect4D G s β N (fun U ↦ φ σ U * ψ τ U) :=
  ymExpect4D_sum_mul_sum hs β Finset.univ Finset.univ (fun σ ↦ cellCoeffR N a f σ)
    (fun τ ↦ cellCoeffR N a g τ) φ ψ hφ hψ

/-- **The covariance of two smeared fields** is the double sum over the cells of the cell
    integrals times the covariances of the cell fields. -/
theorem wCov_smeared {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ ψ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ x, Continuous (φ x)) (hψ : ∀ x, Continuous (ψ x))
    (f g : SchwartzMap Spacetime4 ℂ) :
    wCov s β N (smeared N a φ f) (smeared N a ψ g) =
      ∑ τ : Site4D N, cellCoeffR N a g τ *
        ∑ σ : Site4D N, cellCoeffR N a f σ * wCov s β N (φ σ) (ψ τ) := by
  have hA : Continuous (smeared N a φ f) := continuous_smeared N a φ hφ f
  have h1 : wCov s β N (smeared N a φ f) (smeared N a ψ g) =
      ∑ τ : Site4D N, cellCoeffR N a g τ * wCov s β N (smeared N a φ f) (ψ τ) :=
    wCov_wsum_right hs β N hA Finset.univ (fun τ ↦ cellCoeffR N a g τ) ψ (fun τ _ ↦ hψ τ)
  rw [h1]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h2 : wCov s β N (ψ τ) (smeared N a φ f) =
      ∑ σ : Site4D N, cellCoeffR N a f σ * wCov s β N (ψ τ) (φ σ) :=
    wCov_wsum_right hs β N (hψ τ) Finset.univ (fun σ ↦ cellCoeffR N a f σ) φ
      (fun σ _ ↦ hφ σ)
  rw [wCov_comm s β N (smeared N a φ f) (ψ τ), h2]
  exact congrArg (fun t : ℝ ↦ cellCoeffR N a g τ * t)
    (Finset.sum_congr rfl fun σ _ ↦
      congrArg (fun t : ℝ ↦ cellCoeffR N a f σ * t) (wCov_comm s β N (ψ τ) (φ σ)))

/-- **The third cumulant of three smeared fields** is the triple sum over the cells of the
    cell integrals times the third cumulants of the cell fields. -/
theorem wCum3_smeared {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ φ' ψ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ x, Continuous (φ x)) (hφ' : ∀ x, Continuous (φ' x)) (hψ : ∀ x, Continuous (ψ x))
    (f g h : SchwartzMap Spacetime4 ℂ) :
    wCum3 s β N (smeared N a φ f) (smeared N a φ' g) (smeared N a ψ h) =
      ∑ ρ : Site4D N, cellCoeffR N a h ρ *
        ∑ τ : Site4D N, cellCoeffR N a g τ *
          ∑ σ : Site4D N, cellCoeffR N a f σ * wCum3 s β N (φ σ) (φ' τ) (ψ ρ) := by
  have hA : Continuous (smeared N a φ f) := continuous_smeared N a φ hφ f
  have hB : Continuous (smeared N a φ' g) := continuous_smeared N a φ' hφ' g
  have h1 : wCum3 s β N (smeared N a φ f) (smeared N a φ' g) (smeared N a ψ h) =
      ∑ ρ : Site4D N, cellCoeffR N a h ρ *
        wCum3 s β N (smeared N a φ f) (smeared N a φ' g) (ψ ρ) :=
    wCum3_wsum_right hs β N hA hB Finset.univ (fun ρ ↦ cellCoeffR N a h ρ) ψ
      (fun ρ _ ↦ hψ ρ)
  rw [h1]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have h2 : wCum3 s β N (ψ ρ) (smeared N a φ f) (smeared N a φ' g) =
      ∑ τ : Site4D N, cellCoeffR N a g τ * wCum3 s β N (ψ ρ) (smeared N a φ f) (φ' τ) :=
    wCum3_wsum_right hs β N (hψ ρ) hA Finset.univ (fun τ ↦ cellCoeffR N a g τ) φ'
      (fun τ _ ↦ hφ' τ)
  rw [wCum3_rotate s β N (smeared N a φ f) (smeared N a φ' g) (ψ ρ), h2]
  refine congrArg (fun t : ℝ ↦ cellCoeffR N a h ρ * t) (Finset.sum_congr rfl fun τ _ ↦ ?_)
  have h3 : wCum3 s β N (φ' τ) (ψ ρ) (smeared N a φ f) =
      ∑ σ : Site4D N, cellCoeffR N a f σ * wCum3 s β N (φ' τ) (ψ ρ) (φ σ) :=
    wCum3_wsum_right hs β N (hφ' τ) (hψ ρ) Finset.univ (fun σ ↦ cellCoeffR N a f σ) φ
      (fun σ _ ↦ hφ σ)
  rw [wCum3_rotate s β N (ψ ρ) (smeared N a φ f) (φ' τ), h3]
  exact congrArg (fun t : ℝ ↦ cellCoeffR N a g τ * t)
    (Finset.sum_congr rfl fun σ _ ↦
      congrArg (fun t : ℝ ↦ cellCoeffR N a f σ * t)
        (wCum3_rotate s β N (φ' τ) (ψ ρ) (φ σ)))

/-! ## Section 2. The stress field reads the cell -/

/-- **THE COMPONENT `T₀₀` OF THE STRESS FIELD READS THE CELL.** For a class function `s` with
    `s (u⁻¹) = s u`: `T₀₀` at the reflected cell is `T₀₀` of the cell at the reflected
    configuration. -/
theorem stress_cellRefl0 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s 0 0 (cellRefl0 x) U =
      plaqStressTensorField s 0 0 x (reflLinkConfig0 U) := by
  have h := plaqStressTensorField_actConf (reflAxis 0) (reflAxisCompat 0 N) s hs_conj hs_inv
    0 0 x (reflLinkConfig0 U)
  rw [actCell_reflAxis 0 (reflAxisCompat 0 N) x, cellReflAxis_zero,
    actConf_reflAxis0 (reflAxisCompat 0 N) (reflLinkConfig0 U), reflLinkConfig0_involutive,
    axisSign_reflAxis 0 0] at h
  simp only [reflAxis_perm, Equiv.Perm.one_apply, ↓reduceIte] at h
  rw [h]
  ring

/-! ## Section 3. The reflected smeared fields of a rung -/

/-- The smeared rescaled cube field of a symbol at the reflected configuration is the smeared
    field of the reflected test function. -/
theorem rungSmeared_refl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : Sym) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U) =
      smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x.1) U := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  exact (smeared_timeRefl ha _
    (fun y V ↦ faithfulRescaledCubeField_cellRefl0 F _ _ _ y V) x.1 U).symm

/-- The smeared stress field of a symbol at the reflected configuration is the smeared field
    of the reflected test function. -/
theorem rungStress_refl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ)
    (x : Sym) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U) =
      smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (fun y V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
          plaqStressTensorField F.wilsonPlaq 0 0 y V) (reflFn x.1) U := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  exact (smeared_timeRefl ha _
    (fun y V ↦ congrArg
      (fun t : ℝ ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m * t)
      (stress_cellRefl0 F.wilsonPlaq (fun g u ↦ charPlaq_conj G F.rep g u)
        (fun u ↦ charPlaq_inv G F.rep u) y V)) x.1 U).symm

/-! ## Section 4. The three numbers of the excess at a rung -/

/-- **THE PAIRING OF TWO SYMBOLS AT A RUNG** is the double sum over the cells of the cell
    integral of the first symbol at the reflected cell times the cell integral of the second,
    times the square of the scale of the rung times the covariance of the two cube fields. -/
theorem rungPairing_eq_sum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x y : Sym) :
    rungPairing F ℓ_conf M₁ K β_sc x y m =
      ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1
              (cellRefl0 σ) *
            cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) y.1 τ *
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2 *
              cubeCubeCov G F.wilsonPlaq (β_sc m) σ τ) := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcont : ∀ z, Continuous (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) z) :=
    fun z ↦ continuous_faithfulRescaledCubeField F _ _ _ z
  have h0 : rungPairing F ℓ_conf M₁ K β_sc x y m =
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U) *
          rungSmeared F ℓ_conf M₁ K β_sc m y U) := rfl
  have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        rungSmeared F ℓ_conf M₁ K β_sc m x (reflLinkConfig0 U) *
          rungSmeared F ℓ_conf M₁ K β_sc m y U) =
      fun U ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x.1) U *
        smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))) y.1 U :=
    funext fun U ↦ congrArg (fun t : ℝ ↦ t * rungSmeared F ℓ_conf M₁ K β_sc m y U)
      (rungSmeared_refl F hℓ M₁ K β_sc m x U)
  rw [h0, e, expect_smeared_mul_smeared hs (β_sc m) _ _ _ _ hcont hcont]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [cellCoeffR_timeRefl ha, faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov]

/-- **THE PAIRING OF THE STRESS FIELD OF A SYMBOL WITH ITSELF AT A RUNG** is the double sum
    over the cells of the cell integral at the reflected cell times the cell integral, times
    the square of the scale of the rung times the mean of the product of the two stress
    fields. -/
theorem rungStressPairing_eq_sum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x : Sym) :
    rungStressPairing F ℓ_conf M₁ K β_sc x m =
      ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
          cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1
              (cellRefl0 σ) *
            cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x.1 τ *
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2 *
              ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ plaqStressTensorField F.wilsonPlaq 0 0 σ U *
                  plaqStressTensorField F.wilsonPlaq 0 0 τ U)) := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcont : ∀ z, Continuous (fun V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
        plaqStressTensorField F.wilsonPlaq 0 0 z V) :=
    fun z ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 z)
  have h0 : rungStressPairing F ℓ_conf M₁ K β_sc x m =
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (fun U ↦ rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U) *
          rungStress F ℓ_conf M₁ K m x U) := rfl
  have e : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        rungStress F ℓ_conf M₁ K m x (reflLinkConfig0 U) *
          rungStress F ℓ_conf M₁ K m x U) =
      fun U ↦ smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (fun y V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
            plaqStressTensorField F.wilsonPlaq 0 0 y V) (reflFn x.1) U *
        smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (fun y V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
            plaqStressTensorField F.wilsonPlaq 0 0 y V) x.1 U :=
    funext fun U ↦ congrArg (fun t : ℝ ↦ t * rungStress F ℓ_conf M₁ K m x U)
      (rungStress_refl F hℓ M₁ K m x U)
  rw [h0, e, expect_smeared_mul_smeared hs (β_sc m) _ _ _ _ hcont hcont]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have e2 : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
            plaqStressTensorField F.wilsonPlaq 0 0 σ U *
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
            plaqStressTensorField F.wilsonPlaq 0 0 τ U)) =
      fun U ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2 *
        (plaqStressTensorField F.wilsonPlaq 0 0 σ U *
          plaqStressTensorField F.wilsonPlaq 0 0 τ U) := by
    funext U
    ring
  rw [cellCoeffR_timeRefl ha, e2,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G F.wilsonPlaq (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m))
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 2)]

/-- **THE THIRD CUMULANT OF THE REFLECTED PAIR OF TWO SYMBOLS WITH THE STRESS FIELD OF A THIRD
    AT A RUNG** is the triple sum over the cells of the cell integral of the third symbol
    times the cell integrals of the first two at the reflected cells, times the third cumulant
    of the two rescaled cube fields and the scaled stress field of the three cells. -/
theorem rungStressThird_eq_sum {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (m : ℕ)
    (x₀ x₁ x₂ : Sym) :
    rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      ∑ ρ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₂.1 ρ *
          ∑ τ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) x₁.1
                (cellRefl0 τ) *
              ∑ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
                cellCoeffR (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    x₀.1 (cellRefl0 σ) *
                  wCum3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (faithfulRescaledCubeField F
                      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                      (cube4 (twoLoopTorusSide M₁ K m)) σ)
                    (faithfulRescaledCubeField F
                      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                      (cube4 (twoLoopTorusSide M₁ K m)) τ)
                    (fun V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
                      plaqStressTensorField F.wilsonPlaq 0 0 ρ V) := by
  have hM₀ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha : 0 < twoLoopSpacing ℓ_conf M₁ m := (twoLoopSpacing_properties hℓ hM₀).1 m
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
    fun g u ↦ charPlaq_conj G F.rep g u
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := fun u ↦ charPlaq_inv G F.rep u
  have hcont : ∀ z, Continuous (faithfulRescaledCubeField F
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)) z) :=
    fun z ↦ continuous_faithfulRescaledCubeField F _ _ _ z
  have hcontT : ∀ z, Continuous (fun V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
      canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
        plaqStressTensorField F.wilsonPlaq 0 0 z V) :=
    fun z ↦ continuous_const.mul (continuous_plaqStressTensorField hs 0 0 z)
  have hA0 : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₀) = 0 :=
    expect_smeared_eq_zero hs (β_sc m) _ _ _ hcont
      (fun z ↦ ymExpect4D_faithfulRescaledCubeField_eq_zero F _ _ _ z) x₀.1
  have hB0 : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (rungSmeared F ℓ_conf M₁ K β_sc m x₁) = 0 :=
    expect_smeared_eq_zero hs (β_sc m) _ _ _ hcont
      (fun z ↦ ymExpect4D_faithfulRescaledCubeField_eq_zero F _ _ _ z) x₁.1
  have h0 : rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m =
      reflCumulant3 F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (rungSmeared F ℓ_conf M₁ K β_sc m x₀) (rungSmeared F ℓ_conf M₁ K β_sc m x₁)
        (rungStress F ℓ_conf M₁ K m x₂) := rfl
  have eA : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        rungSmeared F ℓ_conf M₁ K β_sc m x₀ (reflLinkConfig0 U)) =
      smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x₀.1) :=
    funext fun U ↦ rungSmeared_refl F hℓ M₁ K β_sc m x₀ U
  have eB : (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
        rungSmeared F ℓ_conf M₁ K β_sc m x₁ (reflLinkConfig0 U)) =
      smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (faithfulRescaledCubeField F
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))) (reflFn x₁.1) :=
    funext fun U ↦ rungSmeared_refl F hℓ M₁ K β_sc m x₁ U
  have eD : rungStress F ℓ_conf M₁ K m x₂ =
      smeared (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
        (fun y V ↦ canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m *
          plaqStressTensorField F.wilsonPlaq 0 0 y V) x₂.1 := rfl
  rw [h0, reflCumulant3_eq_wCum3_of_mean_zero hs_conj hs_inv (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m)) _ _ _ hA0 hB0, eA, eB, eD,
    wCum3_smeared hs (β_sc m) _ _ _ _ _ hcont hcont hcontT]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  refine congrArg (fun t : ℝ ↦ cellCoeffR (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) x₂.1 ρ * t) (Finset.sum_congr rfl fun τ _ ↦ ?_)
  rw [cellCoeffR_timeRefl ha]
  refine congrArg (fun t : ℝ ↦ cellCoeffR (cube4 (twoLoopTorusSide M₁ K m))
    (twoLoopSpacing ℓ_conf M₁ m) x₁.1 (cellRefl0 τ) * t) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [cellCoeffR_timeRefl ha]

end

end Aperanton.RungNumbersOfTheExcessWithTheStressFieldAsSumsOverTheCells4D
