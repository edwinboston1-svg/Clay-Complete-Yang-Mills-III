/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdPairTail4D
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.SimpleLieMatrixReduction4D

/-!
# All-Axis Exponential Decay & 4D Far-Tail Susceptibility of Cube-to-Cube Covariance (`CCAC`)

Extends `ColdPairCluster4D`, `ColdPairTimeAxis4D`, `ColdPairAxes4D`, and `ColdPairTail4D` (which
bounded cube-against-plaquette covariances `cubePlaqCov` and spatial far sums) to **two-cell
plaquette-cube connected covariances** `cubeCubeCov` along all four spacetime axes and in periodic
`ℓ^∞` distance `torusInfDist`:

1. **`CCAC1` (`cubeCubeCov`, `cubeCubeCov_symm`, `cubeCubeCov_shift0`, `cubeCubeCov_ofPerm`,
   `cold_cube_cube_cov_sq_le_one`, `cube_cube_time_up_abs_le`):**
   Defines `cubeCubeCov G s β x w`, proves symmetry `cubeCubeCov G s β x w = cubeCubeCov G s β w x`,
   time-shift and axis-permutation invariance on `cube4 L`, the one-sided reflected-pair squared
   cluster bound on `cons4 (2 * M) (fun _ ↦ 2 * M)`, and time-axis exponential decay under one cold
   box `swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80`.
2. **`CCAC2` (`cube_cube_axis_up_abs_le`, `cube_cube_axis_down_abs_le`, `circ_eq_torusCoordDist`,
   `cold_cube_cube_torusInfDist_abs_le`):**
   Transposes axis `0 ↔ μ` via `Equiv.swap 0 μ` and exploits symmetry `cubeCubeCov x w =
   cubeCubeCov w x` together with `2 * circ ≤ 2 * M` to prove **all-axis isotropic `ℓ^∞` decay**
   for **every** pair `x, w : Site4D (cube4 (2 * M))` with `3 ≤ torusInfDist (2 * M) x w` (no upper
   distance cap required):
   `|cubeCubeCov G (charPlaq G R) β x w| ≤ ((3 * d + 2) / d) ^ 2 *`
     `((17 / 20) ^ ((torusInfDist (2 * M) x w - 3) / N₀) + 4 * (17 / 20) ^ (2 ^ (k - 1)))`.
3. **`CCAC3` (`cold_cube_far_susceptibility_le`, `exists_cold_cube_far_susceptibility_le`):**
   Sums `|cubeCubeCov|` over all spacetime sites `w` outside the 4D `ℓ^∞` ball of radius `ρ ≥ 3`,
   giving the explicit `64 * tailRate N₀ ^ (ρ + 1)` 4D susceptibility tail bound and uniform `ε`
   decay across all cold couplings and torus doublings.
4. **`CCAC4` (`faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov`,
   `unconditional_dyadic_allAxis_cubeCubeCov_decay`):**
   Identifies the `faithfulRescaledCubeField` two-point expectation with `Z ^ 2 * cubeCubeCov` and
   proves **unconditionally on Wilson's 4D measure** (`Rule 15.6`, zero open hypotheses) all-axis
   exponential `cubeCubeCov` decay across every torus `cube4 (2 * (2 ^ k * 16))` (`1 ≤ k`) for all
   `0 < β ≤ 1 / (430 * d)`.

## What this file does not prove

* Conditional theorems `CCAC1`–`CCAC3` take one cold box `swapDefect4D ≤ 1 / 80` as an explicit
  hypothesis; unconditional verification in `CCAC4` covers `0 < β ≤ 1 / (430 * d)` only.
* Does not cancel the `Z_m ^ 2 ~ N_m ^ 8` UV prefactor at fixed physical separations `r = O(1)` or
  at short-distance UV shells `r < δ_uv`.
* `(UNB)` is not proved; `hoffB` is not proved; the 4D continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeAllAxisCellCovAndTail4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.CubeFieldWindow4D Aperanton.SiteReflectionSchwarz4D
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ColdPairCluster4D Aperanton.ColdPairTimeAxis4D
open Aperanton.ColdPairAxes4D Aperanton.ColdPairTail4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.Psychrotes Aperanton.SimpleLieMatrixReduction4D

noncomputable section

section CubeCubeCov

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1 (`CCAC1`): `cubeCubeCov` Symmetries & Time-Axis Exponential Cluster Bound -/

/-- **`CCAC1a` (`cubeCubeCov`).** Connected covariance between `plaqCubeCellField s σ` and
    `plaqCubeCellField s τ` under `ymExpect4D G s β N`. -/
def cubeCubeCov {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (σ τ : Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * plaqCubeCellField s τ U) -
    ymExpect4D G s β N (plaqCubeCellField s σ) *
      ymExpect4D G s β N (plaqCubeCellField s τ)

omit [T2Space G] [SecondCountableTopology G] in
/-- **`CCAC1b` (`cubeCubeCov_symm`).** Exact symmetry `cubeCubeCov G s β σ τ =`
    `cubeCubeCov G s β τ σ` on every 4D torus `N`. -/
theorem cubeCubeCov_symm
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (σ τ : Site4D N) :
    cubeCubeCov G s β σ τ = cubeCubeCov G s β τ σ := by
  unfold cubeCubeCov
  have hprod : (fun U : Link4D N → G ↦ plaqCubeCellField s σ U * plaqCubeCellField s τ U) =
      fun U ↦ plaqCubeCellField s τ U * plaqCubeCellField s σ U := by
    funext U
    ring
  rw [hprod, mul_comm (ymExpect4D G s β N (plaqCubeCellField s σ))]

/-- **`CCAC1c` (`cubeCubeCov_shift0`).** Invariance of `cubeCubeCov` under `shift0Site j`. -/
theorem cubeCubeCov_shift0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (j : ℤ) (σ τ : Site4D N) :
    cubeCubeCov G s β (shift0Site j σ) (shift0Site j τ) = cubeCubeCov G s β σ τ := by
  have hfun : (fun U : Link4D N → G ↦
        plaqCubeCellField s (shift0Site j σ) U * plaqCubeCellField s (shift0Site j τ) U) =
      fun U ↦ (fun V : Link4D N → G ↦ plaqCubeCellField s σ V * plaqCubeCellField s τ V)
        (shift0Conf j U) := by
    funext U
    change plaqCubeCellField s (shift0Site j σ) U * plaqCubeCellField s (shift0Site j τ) U =
      plaqCubeCellField s σ (shift0Conf j U) * plaqCubeCellField s τ (shift0Conf j U)
    rw [plaqCubeCellField_shift0, plaqCubeCellField_shift0]
  have e1 : ymExpect4D G s β N (fun U ↦
        plaqCubeCellField s (shift0Site j σ) U * plaqCubeCellField s (shift0Site j τ) U) =
      ymExpect4D G s β N (fun V ↦ plaqCubeCellField s σ V * plaqCubeCellField s τ V) :=
    (congrArg (ymExpect4D G s β N) hfun).trans
      (ymExpect4D_shift0Conf G s β N j
        (fun V ↦ plaqCubeCellField s σ V * plaqCubeCellField s τ V))
  have e2 : ymExpect4D G s β N (plaqCubeCellField s (shift0Site j σ)) =
      ymExpect4D G s β N (plaqCubeCellField s σ) :=
    (congrArg (ymExpect4D G s β N) (funext fun U ↦ plaqCubeCellField_shift0 s j σ U)).trans
      (ymExpect4D_shift0Conf G s β N j (plaqCubeCellField s σ))
  have e3 : ymExpect4D G s β N (plaqCubeCellField s (shift0Site j τ)) =
      ymExpect4D G s β N (plaqCubeCellField s τ) :=
    (congrArg (ymExpect4D G s β N) (funext fun U ↦ plaqCubeCellField_shift0 s j τ U)).trans
      (ymExpect4D_shift0Conf G s β N j (plaqCubeCellField s τ))
  unfold cubeCubeCov
  rw [e1, e2, e3]

/-- **`CCAC1d` (`cubeCubeCov_ofPerm`).** Invariance of `cubeCubeCov` under hypercubic axis
    permutations `π : Equiv.Perm (Fin 4)` on `cube4 L`. -/
theorem cubeCubeCov_ofPerm {L : ℕ} [NeZero L] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (π : Equiv.Perm (Fin 4)) (x w : Site4D (cube4 L)) :
    cubeCubeCov G (N := cube4 L) s β
        (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
        (actSite (ofPerm π) (isoCompat L (ofPerm π)) w) =
      cubeCubeCov G (N := cube4 L) s β x w := by
  have hpt1 : (fun U : Link4D (cube4 L) → G ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
            (actConfIso G (ofPerm π) U) *
          plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w)
            (actConfIso G (ofPerm π) U)) =
      fun U ↦ plaqCubeCellField s x U * plaqCubeCellField s w U := by
    funext U
    rw [plaqCubeCellField_ofPerm π s hs_inv x U, plaqCubeCellField_ofPerm π s hs_inv w U]
  have hpt2 : (fun U : Link4D (cube4 L) → G ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)
          (actConfIso G (ofPerm π) U)) =
      plaqCubeCellField s x := by
    funext U
    exact plaqCubeCellField_ofPerm π s hs_inv x U
  have hpt3 : (fun U : Link4D (cube4 L) → G ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w)
          (actConfIso G (ofPerm π) U)) =
      plaqCubeCellField s w := by
    funext U
    exact plaqCubeCellField_ofPerm π s hs_inv w U
  have hinv1 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U *
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w) U)
  have hinv2 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U)
  have hinv3 := ymExpect4D_actConfIso G (L := L) (ofPerm π) hs_conj hs_inv β
    (fun U : Link4D (fun _ : Fin 4 ↦ L) → G ↦
      plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w) U)
  unfold cubeCubeCov
  have e1 : ymExpect4D G s β (cube4 L) (fun U ↦
        plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x) U *
          plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w) U) =
      ymExpect4D G s β (cube4 L) (fun U ↦ plaqCubeCellField s x U * plaqCubeCellField s w U) :=
    hinv1.symm.trans (congrArg (ymExpect4D G s β (cube4 L)) hpt1)
  have e2 : ymExpect4D G s β (cube4 L)
        (plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) x)) =
      ymExpect4D G s β (cube4 L) (plaqCubeCellField s x) :=
    hinv2.symm.trans (congrArg (ymExpect4D G s β (cube4 L)) hpt2)
  have e3 : ymExpect4D G s β (cube4 L)
        (plaqCubeCellField s (actSite (ofPerm π) (isoCompat L (ofPerm π)) w)) =
      ymExpect4D G s β (cube4 L) (plaqCubeCellField s w) :=
    hinv3.symm.trans (congrArg (ymExpect4D G s β (cube4 L)) hpt3)
  rw [e1, e2, e3]

private lemma cubeCubeCov_refl_shift_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (σ₁ τ₁ : Site4D N) (a b : ℤ) :
    cubeCubeCov G s β (cellRefl0 (shift0Site a σ₁)) (shift0Site b τ₁) =
      ymExpect4D G s β N (fun U ↦
          plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
            plaqCubeCellField s τ₁ (shift0Conf b U)) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a U)) *
          ymExpect4D G s β N (fun U ↦ plaqCubeCellField s τ₁ (shift0Conf b U)) := by
  have hfun : (fun U : Link4D N → G ↦
        plaqCubeCellField s (cellRefl0 (shift0Site a σ₁)) U *
          plaqCubeCellField s (shift0Site b τ₁) U) =
      fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
        plaqCubeCellField s τ₁ (shift0Conf b U) := by
    funext U
    rw [plaqCubeCellField_cellRefl0 s hs_conj hs_inv, plaqCubeCellField_shift0,
      plaqCubeCellField_shift0]
  have e1 : ymExpect4D G s β N (fun U ↦
        plaqCubeCellField s (cellRefl0 (shift0Site a σ₁)) U *
          plaqCubeCellField s (shift0Site b τ₁) U) =
      ymExpect4D G s β N (fun U ↦
        plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
          plaqCubeCellField s τ₁ (shift0Conf b U)) :=
    congrArg (ymExpect4D G s β N) hfun
  have e2 : ymExpect4D G s β N (plaqCubeCellField s (cellRefl0 (shift0Site a σ₁))) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a U)) :=
    ((congrArg (ymExpect4D G s β N) (funext fun U ↦
        plaqCubeCellField_cellRefl0 s hs_conj hs_inv (shift0Site a σ₁) U)).trans
      (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
        (plaqCubeCellField s (shift0Site a σ₁)))).trans
      (congrArg (ymExpect4D G s β N) (funext fun U ↦ plaqCubeCellField_shift0 s a σ₁ U))
  have e3 : ymExpect4D G s β N (plaqCubeCellField s (shift0Site b τ₁)) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s τ₁ (shift0Conf b U)) :=
    congrArg (ymExpect4D G s β N) (funext fun U ↦ plaqCubeCellField_shift0 s b τ₁ U)
  unfold cubeCubeCov
  rw [e1, e2, e3]

/-- **`CCAC1e` (`cold_cube_cube_cov_sq_le_one`).** One-sided reflected-pair squared covariance
    bound for two cube cells on `cons4 (2 * M) (fun _ ↦ 2 * M)` (`1 + a < M`, `2 * b + 4 ≤ M`)
    under one cold box `swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80`. -/
theorem cold_cube_cube_cov_sq_le_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x y : Site3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M) :
    (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦
            plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) (reflLinkConfig0 U)) *
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) y)
                (shift0Conf (b : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)
                (shift0Conf (a : ℤ) U)) *
          ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
            (fun U ↦
              plaqCubeCellField (charPlaq G R) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) y)
                (shift0Conf (b : ℤ) U))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (((3 * (d : ℝ) + 2) / d) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hwL : 1 + 1 ≤ 2 * M := by omega
  exact cold_pair_cov_sq_le_one R hβ.le hN₀ hcold k M hM
    (F := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x) U)
    (H := fun U ↦ plaqCubeCellField (charPlaq G R)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) y) U)
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL x)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    (isWinPoly_plaqCube R hβ 1 (le_refl 1) hwL y)
    (continuous_plaqCubeCellField (continuous_charPlaq G R) _)
    a b hb
    (cube_shift_posHalf R M x a ha)
    (cube_shift_posHalf R M y b (by omega))

private lemma cube_cube_time_up_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (σ τ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M)
    (hrel : τ 0 = σ 0 + ((a + b + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    (cubeCubeCov G (charPlaq G R) β σ τ) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (((3 * (d : ℝ) + 2) / d) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  let σ_sp : Site3D (fun _ : Fin 3 ↦ 2 * M) := fun i ↦ σ i.succ
  let τ_sp : Site3D (fun _ : Fin 3 ↦ 2 * M) := fun i ↦ τ i.succ
  let σ0 : ZMod (2 * M) := σ 0
  let τ0 : ZMod (2 * M) := τ 0
  have hσ_cons : consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M) σ0 σ_sp = σ := by
    funext μ
    refine Fin.cases rfl (fun _ ↦ rfl) μ
  have hτ_cons : consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M) τ0 τ_sp = τ := by
    funext μ
    refine Fin.cases rfl (fun _ ↦ rfl) μ
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective
    (σ0 + (((1 + 0 : ℕ)) : ZMod (2 * M)) + ((a : ℤ) : ZMod (2 * M)) + 1)
  have hσ_sh : shift0Site j (cellRefl0 (shift0Site (a : ℤ)
      (consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M)
        (((1 + 0 : ℕ)) : ZMod (2 * M)) σ_sp))) = σ := by
    rw [shift0Site_consSite4D]
    unfold cellRefl0
    rw [update_consSite4D_neg, shift0Site_consSite4D]
    exact (congrArg (fun t' ↦ consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M) t' σ_sp)
      (by rw [hj]; ring)).trans hσ_cons
  have hτ_sh : shift0Site j (shift0Site (b : ℤ)
      (consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M)
        (((1 + 0 : ℕ)) : ZMod (2 * M)) τ_sp)) = τ := by
    rw [shift0Site_consSite4D, shift0Site_consSite4D]
    have ht' : (((1 + 0 : ℕ)) : ZMod (2 * M)) + ((b : ℤ) : ZMod (2 * M)) + (j : ZMod (2 * M)) =
        τ0 := by
      have hrel' : τ0 = σ0 + ((a + b + 3 : ℕ) : ZMod (2 * M)) := hrel
      rw [hj, hrel']
      push_cast
      ring
    exact (congrArg (fun t' ↦ consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M) t' τ_sp)
      ht').trans hτ_cons
  rw [← hσ_sh, ← hτ_sh, cubeCubeCov_shift0,
    cubeCubeCov_refl_shift_eq G (charPlaq_conj G R) (charPlaq_inv G R)]
  exact cold_cube_cube_cov_sq_le_one G R hβ hN₀ hcold k M hM σ_sp τ_sp a b ha hb

private lemma abs_le_of_sq_le_near_ccac {c X u v : ℝ} (_hX : 0 ≤ X) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : c ^ 2 ≤ X ^ 2 * (X ^ 2 * (u ^ 2 + 12 * v ^ 2))) :
    |c| ≤ X ^ 2 * (u + 4 * v) := by
  have hpos : 0 ≤ X ^ 4 * (8 * u * v + 4 * v ^ 2) := by positivity
  have hid : (X ^ 2 * (u + 4 * v)) ^ 2 =
      X ^ 2 * (X ^ 2 * (u ^ 2 + 12 * v ^ 2)) + X ^ 4 * (8 * u * v + 4 * v ^ 2) := by ring
  have hle : X ^ 2 * (X ^ 2 * (u ^ 2 + 12 * v ^ 2)) ≤ (X ^ 2 * (u + 4 * v)) ^ 2 := by
    rw [hid]; linarith
  exact abs_le_of_sq_le_sq (h.trans hle) (by positivity)

private lemma abs_le_of_sq_le_far_ccac {c X u v w : ℝ} (_hX : 0 ≤ X) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : w ≤ 4 * v ^ 2) (h : c ^ 2 ≤ X ^ 2 * (X ^ 2 * (w + 12 * v ^ 2))) :
    |c| ≤ X ^ 2 * (u + 4 * v) := by
  have h1 : X ^ 2 * (X ^ 2 * (w + 12 * v ^ 2)) ≤ X ^ 2 * (X ^ 2 * (16 * v ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg X))
      (sq_nonneg X)
  have hpos : 0 ≤ X ^ 4 * (u ^ 2 + 8 * u * v) := by positivity
  have hid : (X ^ 2 * (u + 4 * v)) ^ 2 =
      X ^ 2 * (X ^ 2 * (16 * v ^ 2)) + X ^ 4 * (u ^ 2 + 8 * u * v) := by ring
  have hle : X ^ 2 * (X ^ 2 * (16 * v ^ 2)) ≤ (X ^ 2 * (u + 4 * v)) ^ 2 := by
    rw [hid]; linarith
  exact abs_le_of_sq_le_sq ((h.trans h1).trans hle) (by positivity)

/-- **`CCAC1f` (`cube_cube_time_up_abs_le`).** Time-axis exponential decay for two cube cells on
    `cons4 (2 * M) (fun _ ↦ 2 * M)` (`1 ≤ k`, `M = 2 ^ k * N₀`, `4 ≤ M`) when `τ` lies `n` steps
    above `σ` (`3 ≤ n ≤ M + 1`) under one cold box at `N₀`. -/
theorem cube_cube_time_up_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (σ τ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : τ 0 = σ 0 + ((n : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    |cubeCubeCov G (charPlaq G R) β σ τ| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 3 = m := Nat.add_sub_cancel m 3
  have e2 : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
  rw [e1, e2]
  have hmM : m + 2 ≤ M := by omega
  have hr0 : (0 : ℝ) < 17 / 20 := by norm_num
  have hr1 : (17 / 20 : ℝ) ≤ 1 := by norm_num
  have hu : 0 ≤ (17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ)) := Real.rpow_nonneg hr0.le _
  have hv : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ k') := pow_nonneg hr0.le _
  have hCX : 0 ≤ (3 * (d : ℝ) + 2) / d := by positivity
  have hv2 : (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) = ((17 / 20 : ℝ) ^ (2 ^ k')) ^ 2 := by
    rw [pow_succ, pow_mul]
  by_cases hnear : 2 * m + 4 ≤ M
  · have hrel' : τ 0 = σ 0 +
        ((0 + m + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) := by
      rw [Nat.zero_add]; exact hrel
    have h := cube_cube_time_up_sq_le G R hβ hN₀ hcold (k' + 1) M hM σ τ 0 m (by omega) hnear hrel'
    have hu2 : (17 / 20 : ℝ) ^ (((2 * m : ℕ) : ℝ) / (N₀ : ℝ)) =
        ((17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ))) ^ 2 := by
      have he : ((2 * m : ℕ) : ℝ) / (N₀ : ℝ) = (m : ℝ) / (N₀ : ℝ) * 2 := by push_cast; ring
      rw [he, Real.rpow_mul hr0.le, Real.rpow_two]
    rw [hu2, hv2] at h
    exact abs_le_of_sq_le_near_ccac hCX hu hv h
  · obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = (M - 4) / 2 := ⟨_, rfl⟩
    have hb : 2 * b + 4 ≤ M := by omega
    have h2b : M ≤ 2 * b + 5 := by omega
    have ha : 1 + (m - b) < M := by omega
    have hsum : m - b + b + 3 = m + 3 := by omega
    have hrel' : τ 0 = σ 0 +
        ((m - b + b + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) := by
      rw [hsum]; exact hrel
    have h := cube_cube_time_up_sq_le G R hβ hN₀ hcold (k' + 1) M hM σ τ (m - b) b ha hb hrel'
    rw [hv2] at h
    have hN₀R : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
    have hMR : (M : ℝ) = (2 : ℝ) ^ (k' + 1) * (N₀ : ℝ) := by exact_mod_cast hM
    have h2bR : (M : ℝ) ≤ ((2 * b : ℕ) : ℝ) + 5 := by exact_mod_cast h2b
    have hexp : ((2 ^ (k' + 1) : ℕ) : ℝ) - ((5 : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ) / (N₀ : ℝ) := by
      rw [le_div_iff₀ hN₀pos]
      have h5 : (((2 ^ (k' + 1) : ℕ) : ℝ) - ((5 : ℕ) : ℝ)) * (N₀ : ℝ) =
          (M : ℝ) - 5 * (N₀ : ℝ) := by rw [hMR]; push_cast; ring
      rw [h5]; linarith
    have h1 := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp
    rw [Real.rpow_sub hr0, Real.rpow_natCast, Real.rpow_natCast] at h1
    have h5v : (17 / 20 : ℝ) ^ 5 = 1419857 / 3200000 := by norm_num
    have hW : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) := pow_nonneg hr0.le _
    have h2 : (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) / (17 / 20 : ℝ) ^ 5 ≤
        4 * (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) := by
      rw [h5v, div_le_iff₀ (by norm_num)]; linarith
    have hw : (17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) ≤
        4 * ((17 / 20 : ℝ) ^ (2 ^ k')) ^ 2 := by
      rw [← hv2]; exact h1.trans h2
    exact abs_le_of_sq_le_far_ccac hCX hu hv hw h

private lemma cube_cube_time_up_of_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
    (σ τ : Site4D N) (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : τ 0 = σ 0 + ((n : ℕ) : ZMod (N 0))) :
    |cubeCubeCov G (charPlaq G R) β σ τ| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  subst hN
  exact cube_cube_time_up_abs_le G R hβ hN₀ hcold k hk M hM hM4 σ τ n hn3 hnM hrel

/-! ## Section 2 (`CCAC2`): All-Axis & Isotropic `torusInfDist` Decay on `cube4 (2 * M)` -/

/-- **`CCAC2a` (`cube_cube_axis_up_abs_le`).** Exponential `cubeCubeCov` decay along any axis
    `μ : Fin 4` (`w μ = x μ + n`, `3 ≤ n ≤ M + 1`) on `cube4 (2 * M)` under one cold box at `N₀`. -/
theorem cube_cube_axis_up_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M) (μ : Fin 4)
    (x w : Site4D (cube4 (2 * M))) (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : w μ = x μ + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) :
    |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hrot := cubeCubeCov_ofPerm G (L := 2 * M) (charPlaq_conj G R) (charPlaq_inv G R) β
    (Equiv.swap 0 μ) x w
  have h0w := actSite_swap_zero (2 * M) μ w
  have h0x := actSite_swap_zero (2 * M) μ x
  have h := cube_cube_time_up_of_box G R hβ hN₀ hcold k hk M hM hM4
    (Aperanton.CubeMeshContraction4D.cube4_eq_cons4 (2 * M))
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) x)
    (actSite (ofPerm (Equiv.swap 0 μ)) (isoCompat (2 * M) (ofPerm (Equiv.swap 0 μ))) w)
    n hn3 hnM
    (h0w.trans (hrel.trans
      (congrArg (fun t ↦ t + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) h0x).symm))
  rwa [hrot] at h

/-- **`CCAC2b` (`cube_cube_axis_down_abs_le`).** Downward offset `x μ = w μ + n` (`3 ≤ n ≤ M + 1`)
    along any axis `μ : Fin 4`, deduced in one step from `cubeCubeCov_symm` + `CCAC2a`. -/
theorem cube_cube_axis_down_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M) (μ : Fin 4)
    (x w : Site4D (cube4 (2 * M))) (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : x μ = w μ + ((n : ℕ) : ZMod (cube4 (2 * M) μ))) :
    |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  rw [cubeCubeCov_symm G _ β x w]
  exact cube_cube_axis_up_abs_le G R hβ hN₀ hcold k hk M hM hM4 μ w x n hn3 hnM hrel

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **`CCAC2c` (`circ_eq_torusCoordDist`).** Exact agreement between `ColdPairTail4D.circ (w - x)`
    and `RescaledOffDiagShellBound4D.torusCoordDist L x w` on `ZMod L`. -/
theorem circ_eq_torusCoordDist (L : ℕ) (x w : ZMod L) :
    circ (w - x) = torusCoordDist L x w := by
  unfold circ torusCoordDist
  rw [neg_sub, min_comm]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_axis_circ_eq_torusInfDist (L : ℕ) (x w : Site4D (cube4 L)) :
    ∃ μs : Fin 4, circ (w μs - x μs) = torusInfDist L x w ∧
      ∀ μ : Fin 4, circ (w μ - x μ) ≤ circ (w μs - x μs) := by
  have hcirc : ∀ μ : Fin 4, circ (w μ - x μ) = torusCoordDist L (x μ) (w μ) :=
    fun μ ↦ circ_eq_torusCoordDist L (x μ) (w μ)
  obtain ⟨μs, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun μ : Fin 4 ↦ torusCoordDist L (x μ) (w μ)) ⟨0, Finset.mem_univ 0⟩
  refine ⟨μs, ?_, fun μ ↦ ?_⟩
  · rw [hcirc μs]
    unfold torusInfDist
    apply le_antisymm
    · exact Finset.le_sup (f := fun μ : Fin 4 ↦ torusCoordDist L (x μ) (w μ)) (Finset.mem_univ μs)
    · exact Finset.sup_le fun μ _ ↦ hmax μ (Finset.mem_univ μ)
  · rw [hcirc μ, hcirc μs]
    exact hmax μ (Finset.mem_univ μ)

/-- **`CCAC2d` (`cold_cube_cube_torusInfDist_abs_le`).** Isotropic `ℓ^∞` exponential decay on
    `cube4 (2 * M)` (`1 ≤ k`, `M = 2 ^ k * N₀`, `4 ≤ M`): for **every** pair of cells `x, w` with
    `3 ≤ torusInfDist (2 * M) x w` (no upper cap on `torusInfDist` needed!),
    `|cubeCubeCov G (charPlaq G R) β x w| ≤ ((3 * d + 2) / d) ^ 2 *`
      `((17 / 20) ^ ((torusInfDist (2 * M) x w - 3) / N₀) + 4 * (17 / 20) ^ (2 ^ (k - 1)))`. -/
theorem cold_cube_cube_torusInfDist_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x w : Site4D (cube4 (2 * M))) (hd3 : 3 ≤ torusInfDist (2 * M) x w) :
    |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * M) x w - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  obtain ⟨μs, hμs_eq, _⟩ := exists_axis_circ_eq_torusInfDist (2 * M) x w
  set n : ℕ := torusInfDist (2 * M) x w
  have h2n : 2 * n ≤ 2 * M := by
    rw [← hμs_eq]
    exact two_mul_circ_le (w μs - x μs)
  rcases circ_cases (x μs) (w μs) with hup | hdown
  · rw [hμs_eq] at hup
    exact cube_cube_axis_up_abs_le G R hβ hN₀ hcold k hk M hM hM4 μs x w n hd3 (by omega) hup
  · rw [hμs_eq] at hdown
    exact cube_cube_axis_down_abs_le G R hβ hN₀ hcold k hk M hM hM4 μs x w n hd3 (by omega) hdown

/-! ## Section 3 (`CCAC3`): 4D Integrated Far-Tail Susceptibility Bound Over Spacetime Balls -/

private lemma prod_ite_single_ccac (ν : Fin 4) (a b : ℝ) :
    ∏ μ : Fin 4, (if μ = ν then a else b) = a * b ^ 3 := by
  have hrest : ∀ μ ∈ (Finset.univ : Finset (Fin 4)).erase ν,
      (if μ = ν then a else b) = b := fun μ hμ ↦ by
    simp only [Finset.ne_of_mem_erase hμ, ↓reduceIte]
  have hcard : ((Finset.univ : Finset (Fin 4)).erase ν).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ν), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_prod_erase Finset.univ (fun μ : Fin 4 ↦ if μ = ν then a else b)
    (Finset.mem_univ ν), Finset.prod_congr rfl hrest, Finset.prod_const, hcard]
  simp

private lemma sum_far_prod_axis_le {N₀ : ℕ} (hN₀ : 0 < N₀) (M : ℕ) [NeZero M]
    (x : Site4D (cube4 (2 * M))) (ρ : ℕ) (ν : Fin 4) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) ≤
      2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3 := by
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have hpt : ∀ w : Site4D (cube4 (2 * M)),
      (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) =
        ∏ μ : Fin 4, (if μ = ν then
          (if ρ < circ (w μ - x μ) then tailRate N₀ ^ circ (w μ - x μ) else 0)
          else tailRate N₀ ^ circ (w μ - x μ)) := by
    intro w
    by_cases hc : ρ < circ (w ν - x ν)
    · simp only [hc, ↓reduceIte]
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      by_cases hμ : μ = ν
      · subst hμ; simp only [hc, ↓reduceIte]
      · simp only [hμ, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      refine (Finset.prod_eq_zero (Finset.mem_univ ν) ?_).symm
      simp only [hc, ↓reduceIte]
  have hfac := Fintype.prod_sum
    (fun (μ : Fin 4) (t : ZMod (cube4 (2 * M) μ)) ↦
      (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
        else tailRate N₀ ^ circ (t - x μ)))
  have hbound : ∏ μ : Fin 4, ∑ t : ZMod (cube4 (2 * M) μ),
        (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
          else tailRate N₀ ^ circ (t - x μ)) ≤
      ∏ μ : Fin 4, (if μ = ν then 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀)
        else 2 / (1 - tailRate N₀)) := by
    refine Finset.prod_le_prod₀ (fun μ _ ↦ ?_) (fun μ _ ↦ ?_)
    · refine Finset.sum_nonneg fun t _ ↦ ?_
      by_cases hμ : μ = ν
      · simp only [hμ, ↓reduceIte]; split_ifs
        · exact pow_nonneg hq0 _
        · exact le_rfl
      · simp only [hμ, ↓reduceIte]; exact pow_nonneg hq0 _
    · by_cases hμ : μ = ν
      · simp only [hμ, ↓reduceIte]; exact sum_far_pow_circ_le hq0 hq1 (x μ) ρ
      · simp only [hμ, ↓reduceIte]; exact sum_pow_circ_le hq0 hq1 (x μ)
  calc ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0)
      = ∑ w : Site4D (cube4 (2 * M)), ∏ μ : Fin 4, (if μ = ν then
          (if ρ < circ (w μ - x μ) then tailRate N₀ ^ circ (w μ - x μ) else 0)
          else tailRate N₀ ^ circ (w μ - x μ)) := Finset.sum_congr rfl fun w _ ↦ hpt w
    _ = ∏ μ : Fin 4, ∑ t : ZMod (cube4 (2 * M) μ),
        (if μ = ν then (if ρ < circ (t - x μ) then tailRate N₀ ^ circ (t - x μ) else 0)
          else tailRate N₀ ^ circ (t - x μ)) := hfac.symm
    _ ≤ ∏ μ : Fin 4, (if μ = ν then 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀)
        else 2 / (1 - tailRate N₀)) := hbound
    _ = 2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3 :=
        prod_ite_single_ccac ν _ _

/-- **`CCAC3a` (`cold_cube_far_susceptibility_le`).** Integrated 4D susceptibility tail outside the
    `ℓ^∞` ball of radius `ρ ≥ 3` around `x` on `cube4 (2 * M)` (`1 ≤ k`, `M = 2 ^ k * N₀`, `4 ≤ M`)
    under one cold box at `N₀`. -/
theorem cold_cube_far_susceptibility_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (x : Site4D (cube4 (2 * M))) (ρ : ℕ) (hρ : 3 ≤ ρ) :
    ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < torusInfDist (2 * M) x w then
          |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ ≤ 1 := (tailRate_lt_one hN₀).le
  have h12 : 0 < tailRate N₀ ^ 12 := pow_pos (tailRate_pos N₀) 12
  have h1q : 0 < 1 - tailRate N₀ := by linarith [tailRate_lt_one hN₀]
  set C₂ : ℝ := ((3 * (d : ℝ) + 2) / d) ^ 2
  have hC0 : 0 ≤ C₂ := sq_nonneg _
  have hP0 : ∀ w : Site4D (cube4 (2 * M)), 0 ≤ ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) :=
    fun w ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _
  have hT0 : ∀ (w : Site4D (cube4 (2 * M))) (ν : Fin 4),
      0 ≤ (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) := by
    intro w ν; split_ifs
    · exact hP0 w
    · exact le_rfl
  have hterm : ∀ w : Site4D (cube4 (2 * M)),
      (if ρ < torusInfDist (2 * M) x w then
        |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) ≤
        C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ ν : Fin 4,
            (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
          C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
    intro w
    have hA0 : 0 ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ := mul_nonneg hC0 (inv_nonneg.mpr h12.le)
    have hS0 : 0 ≤ ∑ ν : Fin 4,
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) :=
      Finset.sum_nonneg fun ν _ ↦ hT0 w ν
    by_cases hfar : ρ < torusInfDist (2 * M) x w
    · simp only [hfar, ↓reduceIte]
      obtain ⟨μs, hμs_eq, hc_le⟩ := exists_axis_circ_eq_torusInfDist (2 * M) x w
      set n : ℕ := torusInfDist (2 * M) x w
      have hn3 : 3 ≤ n := by omega
      have hcov := cold_cube_cube_torusInfDist_abs_le G R hβ hN₀ hcold k hk M hM hM4 x w hn3
      have hsum4 : ∑ μ : Fin 4, circ (w μ - x μ) ≤ 4 * n := by
        rw [Fin.sum_univ_four]
        have h0 := (hc_le 0).trans_eq hμs_eq
        have h1 := (hc_le 1).trans_eq hμs_eq
        have h2 := (hc_le 2).trans_eq hμs_eq
        have h3 := (hc_le 3).trans_eq hμs_eq
        omega
      have hprod : ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) =
          tailRate N₀ ^ ∑ μ : Fin 4, circ (w μ - x μ) :=
        Finset.prod_pow_eq_pow_sum Finset.univ (fun μ : Fin 4 ↦ circ (w μ - x μ)) (tailRate N₀)
      have hstep : tailRate N₀ ^ (4 * (n - 3)) * tailRate N₀ ^ 12 ≤
          ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) := by
        rw [hprod, ← pow_add, show 4 * (n - 3) + 12 = 4 * n by omega]
        exact pow_le_pow_of_le_one hq0 hq1 hsum4
      have hle_prod : (17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) ≤
          (tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) := by
        rw [tailRate_pow hN₀ (n - 3), ← div_eq_inv_mul]
        exact (le_div_iff₀ h12).mpr hstep
      have hμs_gt : ρ < circ (w μs - x μs) := by rwa [hμs_eq]
      have hone : ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) ≤
          ∑ ν : Fin 4, (if ρ < circ (w ν - x ν) then
            ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) := by
        have hsingle := Finset.single_le_sum (f := fun ν : Fin 4 ↦
          (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0))
          (fun ν _ ↦ hT0 w ν) (Finset.mem_univ μs)
        simpa only [hμs_gt, ↓reduceIte] using hsingle
      have hmul1 : C₂ * ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
            4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) ≤
          C₂ * (tailRate N₀ ^ 12)⁻¹ * ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) +
            C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
        have hm := mul_le_mul_of_nonneg_left hle_prod hC0
        linarith
      exact hcov.trans (hmul1.trans (by linarith [mul_le_mul_of_nonneg_left hone hA0]))
    · simp only [hfar, ↓reduceIte]
      have hv : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ (k - 1)) := pow_nonneg (by norm_num) _
      linarith [mul_nonneg hA0 hS0, mul_nonneg hC0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hv)]
  have hsum_all4 : ∑ w : Site4D (cube4 (2 * M)), ∑ ν : Fin 4,
        (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) ≤
      4 * (2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3) := by
    rw [Finset.sum_comm]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun ν _ ↦ sum_far_prod_axis_le hN₀ M x ρ ν)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    simpa using h
  have hcard : (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) = ((2 * M : ℕ) : ℝ) ^ 4 := by
    rw [card_site4D (cube4 (2 * M))]
    simp [cube4]
  have hA0 : 0 ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ := mul_nonneg hC0 (inv_nonneg.mpr h12.le)
  calc ∑ w : Site4D (cube4 (2 * M)),
        (if ρ < torusInfDist (2 * M) x w then
          |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0)
      ≤ ∑ w : Site4D (cube4 (2 * M)),
          (C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ ν : Fin 4,
              (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
            C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ = C₂ * (tailRate N₀ ^ 12)⁻¹ * ∑ w : Site4D (cube4 (2 * M)), ∑ ν : Fin 4,
            (if ρ < circ (w ν - x ν) then ∏ μ : Fin 4, tailRate N₀ ^ circ (w μ - x μ) else 0) +
          (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) *
            (C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ C₂ * (tailRate N₀ ^ 12)⁻¹ *
          (4 * (2 * tailRate N₀ ^ (ρ + 1) / (1 - tailRate N₀) * (2 / (1 - tailRate N₀)) ^ 3)) +
          (Fintype.card (Site4D (cube4 (2 * M))) : ℝ) *
            (C₂ * (4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) := by
        linarith [mul_le_mul_of_nonneg_left hsum_all4 hA0]
    _ = C₂ * (64 * tailRate N₀ ^ (ρ + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
        rw [hcard]
        field_simp
        ring

private lemma twenty_mul_le_two_pow_ccac (j : ℕ) : 20 * (j + 9) ≤ 2 ^ (j + 8) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h : 2 ^ (j + 1 + 8) = 2 * 2 ^ (j + 8) := by
      rw [show j + 1 + 8 = (j + 8) + 1 by omega, pow_succ]
      ring
    omega

/-- **`CCAC3b` (`exists_cold_cube_far_susceptibility_le`).** For every `ε > 0`, there exist `3 ≤ ρ`
    and `2 ≤ j₀` depending only on `(N₀, d, ε)` such that across **all** couplings `β > 0` where
    `N₀` is cold, **all** doublings `j₀ ≤ k`, and **all** cells `x`, the 4D far susceptibility tail
    is at most `ε`. -/
theorem exists_cold_cube_far_susceptibility_le {d : ℕ} (R : ContUnitaryRep G d)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ j₀ : ℕ, 3 ≤ ρ ∧ 2 ≤ j₀ ∧ ∀ (β : ℝ), 0 < β →
      swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80 → ∀ (k : ℕ), j₀ ≤ k →
        ∀ (M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
          ∀ (x : Site4D (cube4 (2 * M))),
            ∑ w : Site4D (cube4 (2 * M)),
              (if ρ < torusInfDist (2 * M) x w then
                |cubeCubeCov G (N := cube4 (2 * M)) (charPlaq G R) β x w| else 0) ≤ ε := by
  set C₂ : ℝ := ((3 * (d : ℝ) + 2) / d) ^ 2
  have hC0 : 0 ≤ C₂ := sq_nonneg _
  have hq0 : 0 < tailRate N₀ := tailRate_pos N₀
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have h1q : 0 < 1 - tailRate N₀ := by linarith
  set K₁ : ℝ := 64 / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4)
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hA1 : 0 ≤ C₂ * K₁ := mul_nonneg hC0 hK₁0
  have hA2 : 0 ≤ C₂ * (64 * (N₀ : ℝ) ^ 4) := by positivity
  have hD1 : 0 < 2 * (C₂ * K₁ + 1) := by linarith
  have hD2 : 0 < 2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1) := by linarith
  obtain ⟨ρ₁, hρ₁⟩ := exists_pow_lt_of_lt_one (div_pos hε hD1) hq1
  have hc1 : (16 : ℝ) * (17 / 20 : ℝ) ^ 20 < 1 := by norm_num
  obtain ⟨j₁, hj₁⟩ := exists_pow_lt_of_lt_one (div_pos hε hD2) hc1
  refine ⟨max ρ₁ 3, max j₁ 9, le_max_right _ _, by omega,
    fun β hβ hcold k hk M _ hM x ↦ ?_⟩
  have hk9 : 9 ≤ k := (le_max_right _ _).trans hk
  have hk1_ge : j₁ ≤ k := (le_max_left _ _).trans hk
  have hM4 : 4 ≤ M := by
    have h9 : 512 ≤ 2 ^ k := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk9
    rw [hM]; nlinarith
  have hmain := cold_cube_far_susceptibility_le G R hβ hN₀ hcold k (by omega) M hM hM4 x
    (max ρ₁ 3) (le_max_right _ _)
  have hpow_ρ : tailRate N₀ ^ (max ρ₁ 3 + 1) ≤ ε / (2 * (C₂ * K₁ + 1)) := by
    have hle : ρ₁ ≤ max ρ₁ 3 + 1 := by omega
    exact (pow_le_pow_of_le_one hq0.le hq1.le hle).trans hρ₁.le
  have hterm1 : C₂ * K₁ * tailRate N₀ ^ (max ρ₁ 3 + 1) ≤ ε / 2 := by
    have hm := mul_le_mul_of_nonneg_left hpow_ρ hA1
    have hcanc : ε / (2 * (C₂ * K₁ + 1)) * (2 * (C₂ * K₁ + 1)) = ε := div_mul_cancel₀ ε hD1.ne'
    have hu : 0 < ε / (2 * (C₂ * K₁ + 1)) := div_pos hε hD1
    nlinarith
  have h20 : 20 * k ≤ 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 9 := ⟨k - 9, by omega⟩
    simpa [Nat.add_sub_cancel] using twenty_mul_le_two_pow_ccac j
  have hpow_k : (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1)) ≤
      ε / (2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1)) := by
    have h1 : (17 / 20 : ℝ) ^ (2 ^ (k - 1)) ≤ (17 / 20 : ℝ) ^ (20 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h20
    have h2 : (16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (20 * k) = (16 * (17 / 20 : ℝ) ^ 20) ^ k := by
      rw [mul_pow, pow_mul]
    have h3 : (16 * (17 / 20 : ℝ) ^ 20) ^ k ≤ (16 * (17 / 20 : ℝ) ^ 20) ^ j₁ :=
      pow_le_pow_of_le_one (by norm_num) hc1.le hk1_ge
    exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2).trans (h3.trans hj₁.le)
  have hterm2 : C₂ * (4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) ≤ ε / 2 := by
    have hM_eq : 4 * ((2 * M : ℕ) : ℝ) ^ 4 = (64 * (N₀ : ℝ) ^ 4) * (16 : ℝ) ^ k := by
      rw [hM]; push_cast
      have h16 : ((2 : ℝ) ^ k) ^ 4 = (16 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 4, pow_mul]; norm_num
      calc 4 * (2 * ((2 : ℝ) ^ k * (N₀ : ℝ))) ^ 4
          = 64 * (N₀ : ℝ) ^ 4 * ((2 : ℝ) ^ k) ^ 4 := by ring
        _ = (64 * (N₀ : ℝ) ^ 4) * (16 : ℝ) ^ k := by rw [h16]
    have hrew : C₂ * (4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) =
        (C₂ * (64 * (N₀ : ℝ) ^ 4)) * ((16 : ℝ) ^ k * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
      rw [hM_eq]; ring
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_left hpow_k hA2
    have hcanc : ε / (2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1)) *
        (2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1)) = ε := div_mul_cancel₀ ε hD2.ne'
    have hu : 0 < ε / (2 * (C₂ * (64 * (N₀ : ℝ) ^ 4) + 1)) := div_pos hε hD2
    nlinarith
  have hsplit : ((3 * (d : ℝ) + 2) / d) ^ 2 *
        (64 * tailRate N₀ ^ (max ρ₁ 3 + 1) / (tailRate N₀ ^ 12 * (1 - tailRate N₀) ^ 4) +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) =
      C₂ * K₁ * tailRate N₀ ^ (max ρ₁ 3 + 1) +
        C₂ * (4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
    dsimp [C₂, K₁]; ring
  rw [hsplit] at hmain
  linarith

/-! ## Section 4 (`CCAC4`): Rescaled 2-Point Identity & Unconditional Verification -/

/-- **`CCAC4a` (`faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov`).**
    For every faithful carrier `F`, rescaling factor `Z`, coupling `β`, and cells `x, w` on `N`,
    `ymExpect4D (faithfulRescaledCubeField F Z β N x * faithfulRescaledCubeField F Z β N w)` equals
    `Z ^ 2 * cubeCubeCov G F.wilsonPlaq β x w`. -/
theorem faithfulRescaledCubeField_twoPoint_eq_mul_cubeCubeCov {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x w : Site4D N) :
    ymExpect4D G F.wilsonPlaq β N
        (fun U ↦ faithfulRescaledCubeField F Z β N x U *
          faithfulRescaledCubeField F Z β N w U) =
      Z ^ 2 * cubeCubeCov G F.wilsonPlaq β x w := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  set μ0 : ℝ := fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq)
  have hx_mean : ymExpect4D G F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq x) = μ0 :=
    mean_site β (plaqCubeCellField_shift F.wilsonPlaq) x
  have hw_mean : ymExpect4D G F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq w) = μ0 :=
    mean_site β (plaqCubeCellField_shift F.wilsonPlaq) w
  have hcx : Continuous (plaqCubeCellField F.wilsonPlaq x) := continuous_plaqCubeCellField hs x
  have hcw : Continuous (plaqCubeCellField F.wilsonPlaq w) := continuous_plaqCubeCellField hs w
  let f_xw : (Link4D N → G) → ℝ :=
    fun U ↦ plaqCubeCellField F.wilsonPlaq x U * plaqCubeCellField F.wilsonPlaq w U
  let f_x : (Link4D N → G) → ℝ := fun U ↦ μ0 * plaqCubeCellField F.wilsonPlaq x U
  let f_w : (Link4D N → G) → ℝ := fun U ↦ μ0 * plaqCubeCellField F.wilsonPlaq w U
  let f_c : (Link4D N → G) → ℝ := fun _ ↦ μ0 ^ 2
  have hrew : (fun U : Link4D N → G ↦
        faithfulRescaledCubeField F Z β N x U * faithfulRescaledCubeField F Z β N w U) =
      fun U ↦ Z ^ 2 * ((f_xw U - f_x U) - (f_w U - f_c U)) := by
    funext U
    unfold faithfulRescaledCubeField aff
    dsimp only [μ0, f_xw, f_x, f_w, f_c]
    ring
  have hcxw : Continuous f_xw := hcx.mul hcw
  have hcx_m : Continuous f_x := continuous_const.mul hcx
  have hcw_m : Continuous f_w := continuous_const.mul hcw
  have hfc_c : Continuous f_c := continuous_const
  have hg₁ : Continuous (fun U ↦ f_xw U - f_x U) := Continuous.sub hcxw hcx_m
  have hg₂ : Continuous (fun U ↦ f_w U - f_c U) := Continuous.sub hcw_m hfc_c
  rw [hrew, ymExpect4D_const_mul,
    ymExpect4D_sub G hs β N hg₁ hg₂,
    ymExpect4D_sub G hs β N hcxw hcx_m,
    ymExpect4D_sub G hs β N hcw_m hfc_c]
  dsimp only [f_xw, f_x, f_w, f_c]
  rw [ymExpect4D_const_mul, ymExpect4D_const_mul, ymExpect4D_const G hs β N,
    hx_mean, hw_mean]
  unfold cubeCubeCov
  rw [hx_mean, hw_mean]
  ring

/-- **`CCAC4b` (`unconditional_dyadic_allAxis_cubeCubeCov_decay`, Rule 15.6).**
    Unconditionally on Wilson's true 4D measure (zero open hypotheses!) for **every**
    `CompactNonAbelianGaugeCarrier G d`, **every** `0 < β ≤ 1 / (430 * d)`, **every** `1 ≤ k`, and
    **every** pair of cells `x, w` on `cube4 (2 * (2 ^ k * 16))` with
    `3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w`, `|cubeCubeCov|` obeys all-axis exponential decay at
    rate `(17 / 20) ^ ((torusInfDist _ x w - 3) / 16) + 4 * (17 / 20) ^ (2 ^ (k - 1))`! -/
theorem unconditional_dyadic_allAxis_cubeCubeCov_decay {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ0 : 0 < β) (hβle : β ≤ 1 / (430 * (d : ℝ)))
    (k : ℕ) (hk : 1 ≤ k)
    (x w : Site4D (cube4 (2 * (2 ^ k * 16))))
    (hd3 : 3 ≤ torusInfDist (2 * (2 ^ k * 16)) x w) :
    |cubeCubeCov G (N := cube4 (2 * (2 ^ k * 16))) C.wilsonPlaq β x w| ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((17 / 20 : ℝ) ^ (((torusInfDist (2 * (2 ^ k * 16)) x w - 3 : ℕ) : ℝ) / 16) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  have hcold1 : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 :=
    Psychrotes.carrier_cold_side_one C hβle
  have hdec := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hcold1 4
  change 68 * swapDefect4D G C.wilsonPlaq β (2 ^ 4 * 1) ≤ (17 / 20 : ℝ) ^ (2 ^ 4) at hdec
  have h16 : 2 ^ 4 * 1 = 16 := by norm_num
  rw [h16] at hdec
  have hnum : (17 / 20 : ℝ) ^ (2 ^ 4) ≤ 68 * (1 / 80 : ℝ) := by norm_num
  have hcold16 : swapDefect4D G (charPlaq G C.rep) β 16 ≤ 1 / 80 := by
    change swapDefect4D G C.wilsonPlaq β 16 ≤ 1 / 80
    linarith
  have hM_pos : 0 < 2 ^ k * 16 := Nat.mul_pos (pow_pos two_pos k) (by decide)
  have : NeZero (2 ^ k * 16) := ⟨hM_pos.ne'⟩
  have hM4 : 4 ≤ 2 ^ k * 16 := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
    omega
  exact cold_cube_cube_torusInfDist_abs_le G C.rep hβ0 (by decide : 0 < 16) hcold16
    k hk (2 ^ k * 16) rfl hM4 x w hd3

end CubeCubeCov

end

end Aperanton.ColdCubeAllAxisCellCovAndTail4D
