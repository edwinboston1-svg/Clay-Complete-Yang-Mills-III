/-
  Aperanton/ColdPairTimeAxis4D.lean -- UNDER ONE COLD BOX: THE COVARIANCE OF THE CUBE FIELD AT ANY
  CELL WITH THE CHARACTER OF ANY PLAQUETTE WHOSE BASE SITE IS AT A TIME OFFSET `n ≥ 3` FROM THE
  CELL, ABOVE OR BELOW, IS AT MOST `C₂ (r^((n − 3)/N₀) + 4 r^(2^(k−1)))`, `r = 17/20`.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 17.3 (staked before this module, commit bf9a027c9b), rows TA0 to TA6; the desk proof is
  that page's 13.3 with the change 17.2 (1): only the one-sided form of `ColdPairCluster4D` is used.

  Part 1.  TA0 `cubePlaqCov`: the covariance of the cube field with a plaquette function, on any box.
           TA1 `cubePlaqCov_shift0`: its invariance under the time shifts.
           TA2 `cubePlaqCov_refl0`: its invariance under the site reflection.
  Part 2.  TA3 `cube_plaq_time_up_sq_le`: on `cons4 (2M) (2M, 2M, 2M)`, a plaquette of either kind
             whose base site is `a + b + 3` steps above the cell, `1 + a < M`, `2b + 4 ≤ M`.
  Part 3.  TA4 `cube_plaq_time_up_abs_le` (the plaquette above, `3 ≤ n ≤ M + 1`) and
           TA5 `cube_plaq_time_down_abs_le` (the plaquette below, `3 ≤ n ≤ M`).
  Part 4.  TA6: the two bounds on any box equal to `cons4 (2M) (2M, 2M, 2M)`.

  THE HYPOTHESIS.  Parts 2, 3 and 4 take ONE COLD BOX, `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`,
  the hypothesis of `ColdPairCluster4D`, which they compose.  Part 1 takes none.  No statement
  proves a cold box at any coupling.  No gap and no limit is a hypothesis.

  What is NOT in this module.  The other three axes; the sums over the plaquettes (the page's
  17.2).  The floor of the lattice variance.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdPairCluster4D
import Aperanton.ClaySpecCellReflection4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.ColdPairTimeAxis4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecCellReflection4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.CubeFieldWindow4D Aperanton.SiteReflectionSchwarz4D
open Aperanton.ColdPairCluster4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The covariance of the cube field with a plaquette function -/

/-- **TA0. THE COVARIANCE OF THE CUBE FIELD AT A CELL WITH THE PLAQUETTE FUNCTION OF A
PLAQUETTE**, on any box.  Summed over the base sites of the plaquettes of one plane it is the
covariance of the cube field with the sum of that plane. -/
def cubePlaqCov {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (σ : Site4D N)
    (p : Plaquette4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p)) -
    ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) *
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p))

/-- **TA1. THE COVARIANCE MOVES WITH THE TIME SHIFT.** -/
theorem cubePlaqCov_shift0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (j : ℤ)
    (σ : Site4D N) (p : Plaquette4D N) :
    cubePlaqCov s β (shift0Site j σ) (shift0PlaqEquiv j p) = cubePlaqCov s β σ p := by
  have hfun : (fun U : Link4D N → G ↦ plaqCubeCellField s (shift0Site j σ) U *
        s (plaquetteHolonomy4D U (shift0PlaqEquiv j p))) =
      fun U ↦ (fun V : Link4D N → G ↦ plaqCubeCellField s σ V * s (plaquetteHolonomy4D V p))
        (shift0Conf j U) := by
    funext U
    show plaqCubeCellField s (shift0Site j σ) U * s (plaquetteHolonomy4D U (shift0PlaqEquiv j p)) =
      plaqCubeCellField s σ (shift0Conf j U) * s (plaquetteHolonomy4D (shift0Conf j U) p)
    rw [plaqCubeCellField_shift0, plaquetteHolonomy4D_shift0Conf]
  have h1 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (shift0Site j σ) U *
        s (plaquetteHolonomy4D U (shift0PlaqEquiv j p))) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p)) :=
    (congrArg (ymExpect4D G s β N) hfun).trans
      (ymExpect4D_shift0Conf G s β N j
        (fun V ↦ plaqCubeCellField s σ V * s (plaquetteHolonomy4D V p)))
  have h2 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (shift0Site j σ) U) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) :=
    (congrArg (ymExpect4D G s β N)
      (funext fun U ↦ plaqCubeCellField_shift0 s j σ U)).trans
      (ymExpect4D_shift0Conf G s β N j (fun V ↦ plaqCubeCellField s σ V))
  have h3 : ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (shift0PlaqEquiv j p))) =
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)) :=
    (congrArg (ymExpect4D G s β N)
      (funext fun U ↦ congrArg s (plaquetteHolonomy4D_shift0Conf j U p).symm)).trans
      (ymExpect4D_shift0Conf G s β N j (fun V ↦ s (plaquetteHolonomy4D V p)))
  exact congrArg₂ (fun u v : ℝ ↦ u - v) h1 (congrArg₂ (fun u v : ℝ ↦ u * v) h2 h3)

/-- **TA2. THE COVARIANCE IS INVARIANT UNDER THE SITE REFLECTION**: the cell goes to its mirror
cell and the plaquette to its mirror plaquette. -/
theorem cubePlaqCov_refl0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (σ : Site4D N) (p : Plaquette4D N) :
    cubePlaqCov s β (cellRefl0 σ) (reflPlaq0 p) = cubePlaqCov s β σ p := by
  have hφ : ∀ U : Link4D N → G,
      plaqCubeCellField s (cellRefl0 σ) (reflLinkConfig0 U) = plaqCubeCellField s σ U := by
    intro U
    rw [plaqCubeCellField_cellRefl0 s hs_conj hs_inv σ (reflLinkConfig0 U),
      reflLinkConfig0_involutive]
  have hp : ∀ U : Link4D N → G,
      s (plaquetteHolonomy4D (reflLinkConfig0 U) (reflPlaq0 p)) = s (plaquetteHolonomy4D U p) :=
    fun U ↦ s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv U p
  have hfun : (fun U : Link4D N → G ↦
        (fun V : Link4D N → G ↦ plaqCubeCellField s (cellRefl0 σ) V *
          s (plaquetteHolonomy4D V (reflPlaq0 p))) (reflLinkConfig0 U)) =
      fun U ↦ plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p) := by
    funext U
    show plaqCubeCellField s (cellRefl0 σ) (reflLinkConfig0 U) *
        s (plaquetteHolonomy4D (reflLinkConfig0 U) (reflPlaq0 p)) =
      plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p)
    rw [hφ U, hp U]
  have h1 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (cellRefl0 σ) U *
        s (plaquetteHolonomy4D U (reflPlaq0 p))) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p)) :=
    (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun V ↦ plaqCubeCellField s (cellRefl0 σ) V *
        s (plaquetteHolonomy4D V (reflPlaq0 p)))).symm.trans
      (congrArg (ymExpect4D G s β N) hfun)
  have h2 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (cellRefl0 σ) U) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) :=
    (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun V ↦ plaqCubeCellField s (cellRefl0 σ) V)).symm.trans
      (congrArg (ymExpect4D G s β N) (funext fun U ↦ hφ U))
  have h3 : ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (reflPlaq0 p))) =
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)) :=
    (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun V ↦ s (plaquetteHolonomy4D V (reflPlaq0 p)))).symm.trans
      (congrArg (ymExpect4D G s β N) (funext fun U ↦ hp U))
  exact congrArg₂ (fun u v : ℝ ↦ u - v) h1 (congrArg₂ (fun u v : ℝ ↦ u * v) h2 h3)

/-- The covariance at the mirror of a shifted cell and at a shifted plaquette, as the expression
of the cluster module: the cube read on the shifted reflected configuration, the plaquette on the
shifted configuration. -/
private lemma cubePlaqCov_refl_shift_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (σ₁ : Site4D N) (P₁ : Plaquette4D N) (a b : ℤ) :
    cubePlaqCov s β (cellRefl0 (shift0Site a σ₁)) (shift0PlaqEquiv b P₁) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
          s (plaquetteHolonomy4D (shift0Conf b U) P₁)) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a U)) *
          ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D (shift0Conf b U) P₁)) := by
  have hfun : (fun U : Link4D N → G ↦ plaqCubeCellField s (cellRefl0 (shift0Site a σ₁)) U *
        s (plaquetteHolonomy4D U (shift0PlaqEquiv b P₁))) =
      fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
        s (plaquetteHolonomy4D (shift0Conf b U) P₁) := by
    funext U
    rw [plaqCubeCellField_cellRefl0 s hs_conj hs_inv, plaqCubeCellField_shift0,
      plaquetteHolonomy4D_shift0Conf]
  have e1 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (cellRefl0 (shift0Site a σ₁)) U *
        s (plaquetteHolonomy4D U (shift0PlaqEquiv b P₁))) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a (reflLinkConfig0 U)) *
        s (plaquetteHolonomy4D (shift0Conf b U) P₁)) :=
    congrArg (ymExpect4D G s β N) hfun
  have e2 : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s (cellRefl0 (shift0Site a σ₁)) U) =
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ₁ (shift0Conf a U)) :=
    ((congrArg (ymExpect4D G s β N) (funext fun U ↦
        plaqCubeCellField_cellRefl0 s hs_conj hs_inv (shift0Site a σ₁) U)).trans
      (ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
        (fun V ↦ plaqCubeCellField s (shift0Site a σ₁) V))).trans
      (congrArg (ymExpect4D G s β N) (funext fun U ↦ plaqCubeCellField_shift0 s a σ₁ U))
  have e3 : ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (shift0PlaqEquiv b P₁))) =
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D (shift0Conf b U) P₁)) :=
    congrArg (ymExpect4D G s β N) (funext fun U ↦
      congrArg s (plaquetteHolonomy4D_shift0Conf b U P₁).symm)
  exact congrArg₂ (fun u v : ℝ ↦ u - v) e1 (congrArg₂ (fun u v : ℝ ↦ u * v) e2 e3)

/-! ## Part 2. The plaquette above the cube, in the squared form -/

/-- The mirror of the cube `a` steps above the cell of time `1` against a plaquette of the slice
`1 + b`, as a covariance at two positions. -/
private lemma cube_slicePlaq_cov_at {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M) :
    (cubePlaqCov (charPlaq G R) β
        (cellRefl0 (shift0Site (a : ℤ) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)))
        (shift0PlaqEquiv (b : ℤ) (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q))))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  rw [cubePlaqCov_refl_shift_eq (charPlaq_conj G R) (charPlaq_inv G R)]
  exact cold_cube_slicePlaq_cov_sq_le_one R hβ hN₀ hcold k M hM x q a b ha hb

/-- The same against a plaquette with a time side in the layer above the slice `1 + b`. -/
private lemma cube_layerPlaq_cov_at {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (e : Link3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M) :
    (cubePlaqCov (charPlaq G R) β
        (cellRefl0 (shift0Site (a : ℤ) (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x)))
        (shift0PlaqEquiv (b : ℤ) (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
          (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e))))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  rw [cubePlaqCov_refl_shift_eq (charPlaq_conj G R) (charPlaq_inv G R)]
  exact cold_cube_layerPlaq_cov_sq_le_one R hβ hN₀ hcold k M hM x e a b ha hb

/-- The mirror of a cell of time `t` is the cell of time `-t - 1`. -/
private lemma cellRefl0_consSite4D (M : ℕ) (t : ZMod (2 * M))
    (y : Site3D (fun _ : Fin 3 ↦ 2 * M)) :
    cellRefl0 (consSite4D t y) = consSite4D (-t - 1) y :=
  update_consSite4D_neg t y

/-- The cube at the cell `(τ, x)` against a plaquette of the slice `τ + (a + b + 3)`. -/
private lemma cube_slicePlaq_time_up_cons {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (τ t : ZMod (2 * M))
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M)
    (ht : t = τ + ((a + b + 3 : ℕ) : ZMod (2 * M))) :
    (cubePlaqCov (charPlaq G R) β (consSite4D τ x)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M) (Sum.inr (t, q)))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  subst ht
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective
    (τ + (((1 + 0 : ℕ)) : ZMod (2 * M)) + ((a : ℤ) : ZMod (2 * M)) + 1)
  have hσ : shift0Site j (cellRefl0 (shift0Site (a : ℤ)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x))) = consSite4D τ x := by
    rw [shift0Site_consSite4D, cellRefl0_consSite4D, shift0Site_consSite4D]
    exact congrArg (fun t' ↦ consSite4D t' x) (by rw [hj]; ring)
  have hp : shift0PlaqEquiv j (shift0PlaqEquiv (b : ℤ)
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inr ((((1 + 0 : ℕ)) : ZMod (2 * M)), q)))) =
      plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inr (τ + ((a + b + 3 : ℕ) : ZMod (2 * M)), q)) := by
    rw [shift0PlaqEquiv_inr, shift0PlaqEquiv_inr]
    exact congrArg (fun t' ↦ plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M) (Sum.inr (t', q)))
      (by rw [hj]; push_cast; ring)
  rw [← hσ, ← hp, cubePlaqCov_shift0]
  exact cube_slicePlaq_cov_at R hβ hN₀ hcold k M hM x q a b ha hb

/-- The cube at the cell `(τ, x)` against a plaquette with a time side based at the time
`τ + (a + b + 3)`. -/
private lemma cube_layerPlaq_time_up_cons {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (τ t : ZMod (2 * M))
    (x : Site3D (fun _ : Fin 3 ↦ 2 * M)) (e : Link3D (fun _ : Fin 3 ↦ 2 * M))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M)
    (ht : t = τ + ((a + b + 3 : ℕ) : ZMod (2 * M))) :
    (cubePlaqCov (charPlaq G R) β (consSite4D τ x)
        (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M) (Sum.inl (t, e)))) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  subst ht
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective
    (τ + (((1 + 0 : ℕ)) : ZMod (2 * M)) + ((a : ℤ) : ZMod (2 * M)) + 1)
  have hσ : shift0Site j (cellRefl0 (shift0Site (a : ℤ)
      (consSite4D (((1 + 0 : ℕ)) : ZMod (2 * M)) x))) = consSite4D τ x := by
    rw [shift0Site_consSite4D, cellRefl0_consSite4D, shift0Site_consSite4D]
    exact congrArg (fun t' ↦ consSite4D t' x) (by rw [hj]; ring)
  have hp : shift0PlaqEquiv j (shift0PlaqEquiv (b : ℤ)
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inl ((((1 + 0 : ℕ)) : ZMod (2 * M)), e)))) =
      plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inl (τ + ((a + b + 3 : ℕ) : ZMod (2 * M)), e)) := by
    rw [shift0PlaqEquiv_inl, shift0PlaqEquiv_inl]
    exact congrArg (fun t' ↦ plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M) (Sum.inl (t', e)))
      (by rw [hj]; push_cast; ring)
  rw [← hσ, ← hp, cubePlaqCov_shift0]
  exact cube_layerPlaq_cov_at R hβ hN₀ hcold k M hM x e a b ha hb

/-- **TA3. A CUBE AND A PLAQUETTE OF EITHER KIND, THE PLAQUETTE `a + b + 3` STEPS ABOVE THE CELL**:
the reflection slice `a + 2` steps above the cell, the plaquette at the height `b` in the range of
the cluster inequality, the cube by its supremum. -/
theorem cube_plaq_time_up_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (a b : ℕ) (ha : 1 + a < M) (hb : 2 * b + 4 ≤ M)
    (hrel : p.1 0 = σ 0 +
      ((a + b + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    (cubePlaqCov (charPlaq G R) β σ p) ^ 2 ≤
      ((3 * (d : ℝ) + 2) / d) ^ 2 *
        ((3 * (d : ℝ) + 2) ^ 2 *
          ((17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  obtain ⟨z, rfl⟩ := (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)).surjective p
  have hσ : consSite4D (L := 2 * M) (M := fun _ : Fin 3 ↦ 2 * M) (σ 0) (Fin.tail σ) = σ :=
    Fin.cons_self_tail σ
  rcases z with ⟨t, e⟩ | ⟨t, q⟩
  · have key := cube_layerPlaq_time_up_cons R hβ hN₀ hcold k M hM (σ 0) t (Fin.tail σ) e a b
      ha hb (by rcases e with ⟨y, c⟩; exact hrel)
    rw [hσ] at key
    exact key
  · have key := cube_slicePlaq_time_up_cons R hβ hN₀ hcold k M hM (σ 0) t (Fin.tail σ) q a b
      ha hb (by rcases q with ⟨y, ab⟩; exact hrel)
    rw [hσ] at key
    exact key

/-! ## Part 3. The two bounds -/

/-- From the squared form with the plaquette at the full height. -/
private lemma abs_le_of_sq_le_near {c X Y u v : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : c ^ 2 ≤ X ^ 2 * (Y ^ 2 * (u ^ 2 + 12 * v ^ 2))) :
    |c| ≤ X * Y * (u + 4 * v) := by
  have hpos : 0 ≤ X ^ 2 * Y ^ 2 * (8 * u * v + 4 * v ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg X) (sq_nonneg Y))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu) hv)
        (mul_nonneg (by norm_num) (sq_nonneg v)))
  have hid : (X * Y * (u + 4 * v)) ^ 2 =
      X ^ 2 * (Y ^ 2 * (u ^ 2 + 12 * v ^ 2)) + X ^ 2 * Y ^ 2 * (8 * u * v + 4 * v ^ 2) := by
    ring
  have hle : X ^ 2 * (Y ^ 2 * (u ^ 2 + 12 * v ^ 2)) ≤ (X * Y * (u + 4 * v)) ^ 2 := by
    rw [hid]
    linarith
  exact abs_le_of_sq_le_sq (h.trans hle)
    (mul_nonneg (mul_nonneg hX hY) (add_nonneg hu (mul_nonneg (by norm_num) hv)))

/-- From the squared form with the plaquette at the last height of the range. -/
private lemma abs_le_of_sq_le_far {c X Y u v w : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : w ≤ 4 * v ^ 2) (h : c ^ 2 ≤ X ^ 2 * (Y ^ 2 * (w + 12 * v ^ 2))) :
    |c| ≤ X * Y * (u + 4 * v) := by
  have h1 : X ^ 2 * (Y ^ 2 * (w + 12 * v ^ 2)) ≤ X ^ 2 * (Y ^ 2 * (16 * v ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Y))
      (sq_nonneg X)
  have hpos : 0 ≤ X ^ 2 * Y ^ 2 * (u ^ 2 + 8 * u * v) :=
    mul_nonneg (mul_nonneg (sq_nonneg X) (sq_nonneg Y))
      (add_nonneg (sq_nonneg u) (mul_nonneg (mul_nonneg (by norm_num) hu) hv))
  have hid : (X * Y * (u + 4 * v)) ^ 2 =
      X ^ 2 * (Y ^ 2 * (16 * v ^ 2)) + X ^ 2 * Y ^ 2 * (u ^ 2 + 8 * u * v) := by
    ring
  have hle : X ^ 2 * (Y ^ 2 * (16 * v ^ 2)) ≤ (X * Y * (u + 4 * v)) ^ 2 := by
    rw [hid]
    linarith
  exact abs_le_of_sq_le_sq ((h.trans h1).trans hle)
    (mul_nonneg (mul_nonneg hX hY) (add_nonneg hu (mul_nonneg (by norm_num) hv)))

/-- The bound for the plaquette `m + 3` steps above the cell, `m + 2 ≤ M`, on the torus of
`k' + 1` doublings. -/
private lemma cube_plaq_time_up_abs_le_aux {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k' : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ (k' + 1) * N₀) (hM4 : 4 ≤ M)
    (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (m : ℕ) (hmM : m + 2 ≤ M)
    (hrel : p.1 0 = σ 0 +
      ((m + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ)) + 4 * (17 / 20 : ℝ) ^ (2 ^ k')) := by
  have hr0 : (0 : ℝ) < 17 / 20 := by norm_num
  have hr1 : (17 / 20 : ℝ) ≤ 1 := by norm_num
  have hu : 0 ≤ (17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ)) := Real.rpow_nonneg hr0.le _
  have hv : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ k') := pow_nonneg hr0.le _
  have hCX : 0 ≤ (3 * (d : ℝ) + 2) / d :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
      (Nat.cast_nonneg d)
  have hCY : 0 ≤ 3 * (d : ℝ) + 2 :=
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num)
  have hv2 : (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) = ((17 / 20 : ℝ) ^ (2 ^ k')) ^ 2 := by
    rw [pow_succ, pow_mul]
  by_cases hnear : 2 * m + 4 ≤ M
  · have hrel' : p.1 0 = σ 0 +
        ((0 + m + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) := by
      rw [Nat.zero_add]
      exact hrel
    have h := cube_plaq_time_up_sq_le R hβ hN₀ hcold (k' + 1) M hM σ p 0 m (by omega) hnear
      hrel'
    have hu2 : (17 / 20 : ℝ) ^ (((2 * m : ℕ) : ℝ) / (N₀ : ℝ)) =
        ((17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ))) ^ 2 := by
      have he : ((2 * m : ℕ) : ℝ) / (N₀ : ℝ) = (m : ℝ) / (N₀ : ℝ) * 2 := by
        push_cast
        ring
      rw [he, Real.rpow_mul hr0.le, Real.rpow_two]
    rw [hu2, hv2] at h
    exact abs_le_of_sq_le_near hCX hCY hu hv h
  · obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = (M - 4) / 2 := ⟨_, rfl⟩
    have hb : 2 * b + 4 ≤ M := by omega
    have h2b : M ≤ 2 * b + 5 := by omega
    have hbm : b < m := by omega
    have ha : 1 + (m - b) < M := by omega
    have hsum : m - b + b + 3 = m + 3 := by omega
    have hrel' : p.1 0 = σ 0 +
        ((m - b + b + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) := by
      rw [hsum]
      exact hrel
    have h := cube_plaq_time_up_sq_le R hβ hN₀ hcold (k' + 1) M hM σ p (m - b) b ha hb hrel'
    rw [hv2] at h
    have hN₀R : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
    have hMR : (M : ℝ) = (2 : ℝ) ^ (k' + 1) * (N₀ : ℝ) := by
      exact_mod_cast hM
    have h2bR : (M : ℝ) ≤ ((2 * b : ℕ) : ℝ) + 5 := by exact_mod_cast h2b
    have hexp : ((2 ^ (k' + 1) : ℕ) : ℝ) - ((5 : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ) / (N₀ : ℝ) := by
      rw [le_div_iff₀ hN₀pos]
      have h5 : (((2 ^ (k' + 1) : ℕ) : ℝ) - ((5 : ℕ) : ℝ)) * (N₀ : ℝ) =
          (M : ℝ) - 5 * (N₀ : ℝ) := by
        rw [hMR]
        push_cast
        ring
      rw [h5]
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp
    rw [Real.rpow_sub hr0, Real.rpow_natCast, Real.rpow_natCast] at h1
    have h5v : (17 / 20 : ℝ) ^ 5 = 1419857 / 3200000 := by norm_num
    have hW : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) := pow_nonneg hr0.le _
    have h2 : (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) / (17 / 20 : ℝ) ^ 5 ≤
        4 * (17 / 20 : ℝ) ^ (2 ^ (k' + 1)) := by
      rw [h5v, div_le_iff₀ (by norm_num)]
      linarith
    have hw : (17 / 20 : ℝ) ^ (((2 * b : ℕ) : ℝ) / (N₀ : ℝ)) ≤
        4 * ((17 / 20 : ℝ) ^ (2 ^ k')) ^ 2 := by
      rw [← hv2]
      exact h1.trans h2
    exact abs_le_of_sq_le_far hCX hCY hu hv hw h

/-- **TA4. THE PLAQUETTE ABOVE THE CUBE.**  One cold box `N₀`, the torus of side `2 · 2^k N₀`
with `k ≥ 1` and `M = 2^k N₀ ≥ 4`; the base site of the plaquette `n` steps above the cell,
`3 ≤ n ≤ M + 1`. -/
theorem cube_plaq_time_up_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : p.1 0 = σ 0 + ((n : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 3 = m := Nat.add_sub_cancel m 3
  have e2 : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
  rw [e1, e2]
  exact cube_plaq_time_up_abs_le_aux R hβ hN₀ hcold k' M hM hM4 σ p m (by omega) hrel

/-- **TA5. THE PLAQUETTE BELOW THE CUBE.**  The same bound when the cell is `n` steps above the
base site of the plaquette, `3 ≤ n ≤ M`: the site reflection carries it to a plaquette `n` or
`n + 1` steps above the mirror cell. -/
theorem cube_plaq_time_down_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M)
    (hrel : σ 0 = p.1 0 + ((n : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 3 = m := Nat.add_sub_cancel m 3
  have e2 : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
  rw [e1, e2, ← cubePlaqCov_refl0 (charPlaq_conj G R) (charPlaq_inv G R) β σ p]
  rcases p with ⟨w, pq⟩
  have hrelw : σ 0 = w 0 + ((m + 3 : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) :=
    hrel
  have hσ0 : (cellRefl0 σ) 0 = -σ 0 - 1 := by
    simp only [cellRefl0, Function.update_self]
  by_cases h0 : pq.1.1 = 0
  · have hp0 : (reflPlaq0 ((w, pq) : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))).1 0 =
        -w 0 - 1 := by
      rw [reflPlaq0_apply]
      simp only [h0, ↓reduceIte, Function.update_self]
    refine cube_plaq_time_up_abs_le_aux R hβ hN₀ hcold k' M hM hM4 (cellRefl0 σ)
      (reflPlaq0 (w, pq)) m (by omega) ?_
    rw [hp0, hσ0, hrelw]
    ring
  · have hp0 : (reflPlaq0 ((w, pq) : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))).1 0 =
        -w 0 := by
      rw [reflPlaq0_apply]
      simp only [h0, ↓reduceIte, reflSite0, Function.update_self]
    have h := cube_plaq_time_up_abs_le_aux R hβ hN₀ hcold k' M hM hM4 (cellRefl0 σ)
      (reflPlaq0 (w, pq)) (m + 1) (by omega) (by
        rw [hp0, hσ0, hrelw]
        push_cast
        ring)
    have hr0 : (0 : ℝ) < 17 / 20 := by norm_num
    have hr1 : (17 / 20 : ℝ) ≤ 1 := by norm_num
    have hCX : 0 ≤ (3 * (d : ℝ) + 2) / d :=
      div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num))
        (Nat.cast_nonneg d)
    have hCY : 0 ≤ 3 * (d : ℝ) + 2 :=
      add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num)
    have hexp : (m : ℝ) / (N₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N₀ : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N₀)
      exact_mod_cast Nat.le_succ m
    have hmono : (17 / 20 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / (N₀ : ℝ)) ≤
        (17 / 20 : ℝ) ^ ((m : ℝ) / (N₀ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCX hCY))

/-! ## Part 4. On any box equal to the time-split torus -/

/-- **TA6a. TA4 ON ANY BOX EQUAL TO `cons4 (2M) (2M, 2M, 2M)`.** -/
theorem cube_plaq_time_up_abs_le_of_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
    (σ : Site4D N) (p : Plaquette4D N) (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M + 1)
    (hrel : p.1 0 = σ 0 + ((n : ℕ) : ZMod (N 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  subst hN
  exact cube_plaq_time_up_abs_le R hβ hN₀ hcold k hk M hM hM4 σ p n hn3 hnM hrel

/-- **TA6b. TA5 ON ANY BOX EQUAL TO `cons4 (2M) (2M, 2M, 2M)`.** -/
theorem cube_plaq_time_down_abs_le_of_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
    (σ : Site4D N) (p : Plaquette4D N) (n : ℕ) (hn3 : 3 ≤ n) (hnM : n ≤ M)
    (hrel : σ 0 = p.1 0 + ((n : ℕ) : ZMod (N 0))) :
    |cubePlaqCov (charPlaq G R) β σ p| ≤
      (3 * (d : ℝ) + 2) / d * (3 * (d : ℝ) + 2) *
        ((17 / 20 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / (N₀ : ℝ)) +
          4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1))) := by
  subst hN
  exact cube_plaq_time_down_abs_le R hβ hN₀ hcold k hk M hM hM4 σ p n hn3 hnM hrel

end

end Aperanton.ColdPairTimeAxis4D

#print axioms Aperanton.ColdPairTimeAxis4D.cubePlaqCov_shift0
#print axioms Aperanton.ColdPairTimeAxis4D.cubePlaqCov_refl0
#print axioms Aperanton.ColdPairTimeAxis4D.cube_plaq_time_up_sq_le
#print axioms Aperanton.ColdPairTimeAxis4D.cube_plaq_time_up_abs_le
#print axioms Aperanton.ColdPairTimeAxis4D.cube_plaq_time_down_abs_le
#print axioms Aperanton.ColdPairTimeAxis4D.cube_plaq_time_up_abs_le_of_box
#print axioms Aperanton.ColdPairTimeAxis4D.cube_plaq_time_down_abs_le_of_box
