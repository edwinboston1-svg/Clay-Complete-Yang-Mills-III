/-
  Aperanton/LayerStaticResponse4D.lean -- THE STATIC RESPONSE OF A LAYER FIELD: THE COVARIANCE OF
  A LAYER OF THE CUBE FIELD WITH THE PLAQUETTE SUM OF A COORDINATE PLANE IS THE TOTAL WEIGHT OF
  THE LAYER TIMES THE COVARIANCE OF ONE CUBE, AND IT HAS A FLOOR THAT DOES NOT DEPEND ON THE BOX.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 85.2 (staked before this module, commit 2cef8d30fd).  It is H5b's identity, with the
  floor of the row "in 2", of the chain of section 77 for the record's 5.1 (ii).
  Seat iii-6f, 2026-11-19.

   LS1  `cov_cube_planeSum_of_eq`, `cov_cube_planeSum_ge_of_eq`: SR9 and SR10 of
        `CubeFieldStaticResponse4D` for any box `N` with `N = cube4 L` (`hN := rfl` gives the
        cube; the layer statements of this route are typed on a general box).  The stake gave
        the box `cons4 (2 M) (fun _ ↦ 2 M)` of seat iii-44 as their reason; that reason is
        withdrawn: its tail lands on `cube4 (2 M)` and uses no cast (its message of 07:00).
   LS2  `cov_layer_planeSum`: in every box, for the cube field,
        `Cov(layerField H φ t, planeSum pq) = (Σ_σ layerWeight H t σ) · Cov(φ_x, planeSum pq)`.
   LS3  `cov_layer_planeSum_ge`: on a box `N = cube4 L`, `2 ≤ L`, `|s| ≤ B`, `0 < s 1`, `0 ≤ H`:
        `(Σ_σ layerWeight H t σ) · exp (-48 B |β|) · haarVar s / (2916 · s 1)` is a floor of it.
   LS4  `spaceSum`, `cov_layer_spaceSum_ge`: the same for the sum of the three planes of space,
        with `972` in the place of `2916`.

  WHAT IS NOT PROVED.  The split of the plaquettes of space into the tube and its complement, and
  the tail (H5b proper; it waits for the theorem of "in 3b").  The mirror of the layer.  The
  reflection through a layer.  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional
  continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CubeBumpLayerForm4D
import Aperanton.CubeFieldStaticResponse4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.LayerStaticResponse4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.Klitys Aperanton.ActionVarianceFloor4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.CubeBumpLayerForm4D Aperanton.CubeFieldStaticResponse4D

noncomputable section

set_option quotPrecheck false in
local notation "Pl4" => { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The static response of one cube, in a box that is equal to the cube -/

/-- **LS1 (SR9).** In a box equal to the cube, the covariance of the cube field with the sum of
each plane is one sixth of its covariance with the action. -/
theorem cov_cube_planeSum_of_eq {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (x : Site4D N) (pq : Pl4) :
    ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β N (fun U ↦ planeSum s pq U) =
      (ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * plaqSum s U) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β N (plaqSum s)) / 6 := by
  subst hN
  exact cov_cube_planeSum hs hs_conj hs_inv β x pq

/-- **LS1 (SR10).** In a box equal to the cube of side at least two, the floor of the covariance
of the cube field with the sum of each plane. -/
theorem cov_cube_planeSum_ge_of_eq {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1)
    (hL : 2 ≤ L) (β : ℝ) (x : Site4D N) (pq : Pl4) :
    Real.exp (-(48 * B * |β|)) * haarVar s / (2916 * s 1) ≤
      ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) *
          ymExpect4D G s β N (fun U ↦ planeSum s pq U) := by
  subst hN
  exact cov_cube_planeSum_ge hs hs_conj hs_inv hB hs1 hL β x pq

/-! ## Part 2. The static response of a layer field -/

/-- **LS2. THE COVARIANCE OF A LAYER OF THE CUBE FIELD WITH THE SUM OF A PLANE** is the total
weight of the layer times the covariance of one cube with the sum of the plane. -/
theorem cov_layer_planeSum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (H : Site4D N → ℝ)
    (t : ZMod (N 0)) (pq : Pl4) (x : Site4D N) :
    ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U * planeSum s pq U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ planeSum s pq U) =
      (∑ σ : Site4D N, layerWeight H t σ) *
        (ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) -
          ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) *
            ymExpect4D G s β N (fun U ↦ planeSum s pq U)) := by
  have hcont : ∀ y : Site4D N, Continuous (plaqCubeCellField s y : (Link4D N → G) → ℝ) :=
    fun y ↦ continuous_plaqCubeCellField hs y
  have hcov : ∀ (y v : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (y + v) (shiftConfig v U) = plaqCubeCellField s y U :=
    fun y v U ↦ plaqCubeCellField_shift s y v U
  have hP : Continuous (fun U : Link4D N → G ↦ planeSum s pq U) := continuous_planeSum hs pq
  have hT : ∀ (v : Site4D N) (U : Link4D N → G),
      planeSum s pq (shiftConfig v U) = planeSum s pq U :=
    fun v U ↦ planeSum_shiftConfig s pq v U
  -- the product term
  have hfun : (fun U : Link4D N → G ↦
      layerField H (plaqCubeCellField s) t U * planeSum s pq U) =
      fun U ↦ ∑ σ : Site4D N,
        layerWeight H t σ * (plaqCubeCellField s σ U * planeSum s pq U) := by
    funext U
    unfold layerField
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  have h1 : ymExpect4D G s β N
      (fun U ↦ layerField H (plaqCubeCellField s) t U * planeSum s pq U) =
      (∑ σ : Site4D N, layerWeight H t σ) *
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) := by
    rw [hfun, ymExpect4D_sum hs β Finset.univ
      (fun (σ : Site4D N) (U : Link4D N → G) ↦
        layerWeight H t σ * (plaqCubeCellField s σ U * planeSum s pq U))
      (fun σ _ ↦ continuous_const.mul ((hcont σ).mul hP)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hc := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
      (layerWeight H t σ) (fun U ↦ plaqCubeCellField s σ U * planeSum s pq U)
    have hσ : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * planeSum s pq U) =
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U * planeSum s pq U) :=
      (expect_cube_mul_invariant s β (fun U ↦ planeSum s pq U) hT σ).trans
        (expect_cube_mul_invariant s β (fun U ↦ planeSum s pq U) hT x).symm
    rw [hσ] at hc
    exact hc
  -- the mean of the layer
  have h2 : ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) =
      (∑ σ : Site4D N, layerWeight H t σ) *
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) := by
    have hm := expect_layerField hs β H hcont hcov t
    have hx : ymExpect4D G s β N (plaqCubeCellField s x) =
        fieldMean s β N (plaqCubeCellField s) := mean_site β hcov x
    have hx' : ymExpect4D G s β N (fun U ↦ plaqCubeCellField s x U) =
        fieldMean s β N (plaqCubeCellField s) := hx
    rw [hm, hx']
    ring
  rw [h1, h2]
  ring

/-- **LS3. THE FLOOR OF THE RESPONSE OF A LAYER**, in a box equal to the cube of side at least
two, for a weight that is not negative. -/
theorem cov_layer_planeSum_ge {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1)
    (hL : 2 ≤ L) (β : ℝ) {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ)
    (t : ZMod (N 0)) (pq : Pl4) :
    (∑ σ : Site4D N, layerWeight H t σ) *
        (Real.exp (-(48 * B * |β|)) * haarVar s / (2916 * s 1)) ≤
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U * planeSum s pq U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ planeSum s pq U) := by
  have hW : 0 ≤ ∑ σ : Site4D N, layerWeight H t σ := by
    refine Finset.sum_nonneg fun σ _ ↦ ?_
    unfold layerWeight
    split_ifs with h
    · exact hH0 σ
    · exact le_refl 0
  rw [cov_layer_planeSum hs β H t pq (0 : Site4D N)]
  exact mul_le_mul_of_nonneg_left
    (cov_cube_planeSum_ge_of_eq hN hs hs_conj hs_inv hB hs1 hL β (0 : Site4D N) pq) hW

/-! ## Part 3. The three planes of space -/

/-- The sum of the plaquette values of the three coordinate planes of space. -/
def spaceSum (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  planeSum s (⟨(1, 2), by decide⟩ : Pl4) U + planeSum s (⟨(1, 3), by decide⟩ : Pl4) U +
    planeSum s (⟨(2, 3), by decide⟩ : Pl4) U

lemma continuous_spaceSum {s : G → ℝ} (hs : Continuous s) :
    Continuous (fun U : Link4D N → G ↦ spaceSum s U) := by
  unfold spaceSum
  exact ((continuous_planeSum hs _).add (continuous_planeSum hs _)).add
    (continuous_planeSum hs _)

/-- **LS4. THE FLOOR OF THE RESPONSE OF A LAYER TO THE PLAQUETTES OF SPACE.** -/
theorem cov_layer_spaceSum_ge {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1)
    (hL : 2 ≤ L) (β : ℝ) {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ)
    (t : ZMod (N 0)) :
    (∑ σ : Site4D N, layerWeight H t σ) *
        (Real.exp (-(48 * B * |β|)) * haarVar s / (972 * s 1)) ≤
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U * spaceSum s U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ spaceSum s U) := by
  have hLc : Continuous (fun U : Link4D N → G ↦ layerField H (plaqCubeCellField s) t U) :=
    continuous_layerField H (fun y ↦ continuous_plaqCubeCellField hs y) t
  have hP : ∀ pq : Pl4, Continuous (fun U : Link4D N → G ↦ planeSum s pq U) :=
    fun pq ↦ continuous_planeSum hs pq
  have h12 := cov_layer_planeSum_ge hN hs hs_conj hs_inv hB hs1 hL β hH0 t
    (⟨(1, 2), by decide⟩ : Pl4)
  have h13 := cov_layer_planeSum_ge hN hs hs_conj hs_inv hB hs1 hL β hH0 t
    (⟨(1, 3), by decide⟩ : Pl4)
  have h23 := cov_layer_planeSum_ge hN hs hs_conj hs_inv hB hs1 hL β hH0 t
    (⟨(2, 3), by decide⟩ : Pl4)
  -- the mean of the sum of the three planes
  have hE : ymExpect4D G s β N (fun U ↦ spaceSum s U) =
      ymExpect4D G s β N (fun U ↦ planeSum s (⟨(1, 2), by decide⟩ : Pl4) U) +
        ymExpect4D G s β N (fun U ↦ planeSum s (⟨(1, 3), by decide⟩ : Pl4) U) +
          ymExpect4D G s β N (fun U ↦ planeSum s (⟨(2, 3), by decide⟩ : Pl4) U) := by
    -- `F` and `F'` are named: `Continuous.add` states its sum as a sum of functions, and a `rw`
    -- with the lemma inferred from it finds no occurrence of the pointwise form.
    have ha := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ planeSum s (⟨(1, 2), by decide⟩ : Pl4) U +
        planeSum s (⟨(1, 3), by decide⟩ : Pl4) U)
      (F' := fun U ↦ planeSum s (⟨(2, 3), by decide⟩ : Pl4) U)
      ((hP (⟨(1, 2), by decide⟩ : Pl4)).add (hP (⟨(1, 3), by decide⟩ : Pl4)))
      (hP (⟨(2, 3), by decide⟩ : Pl4))
    have hb := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ planeSum s (⟨(1, 2), by decide⟩ : Pl4) U)
      (F' := fun U ↦ planeSum s (⟨(1, 3), by decide⟩ : Pl4) U)
      (hP (⟨(1, 2), by decide⟩ : Pl4)) (hP (⟨(1, 3), by decide⟩ : Pl4))
    rw [hb] at ha
    exact ha
  -- the product with the layer
  have hEL : ymExpect4D G s β N
      (fun U ↦ layerField H (plaqCubeCellField s) t U * spaceSum s U) =
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          planeSum s (⟨(1, 2), by decide⟩ : Pl4) U) +
        ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          planeSum s (⟨(1, 3), by decide⟩ : Pl4) U) +
          ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
            planeSum s (⟨(2, 3), by decide⟩ : Pl4) U) := by
    have hfun : (fun U : Link4D N → G ↦
        layerField H (plaqCubeCellField s) t U * spaceSum s U) =
        fun U ↦ (layerField H (plaqCubeCellField s) t U *
              planeSum s (⟨(1, 2), by decide⟩ : Pl4) U +
            layerField H (plaqCubeCellField s) t U *
              planeSum s (⟨(1, 3), by decide⟩ : Pl4) U) +
          layerField H (plaqCubeCellField s) t U *
            planeSum s (⟨(2, 3), by decide⟩ : Pl4) U := by
      funext U
      unfold spaceSum
      ring
    have ha := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ layerField H (plaqCubeCellField s) t U *
            planeSum s (⟨(1, 2), by decide⟩ : Pl4) U +
          layerField H (plaqCubeCellField s) t U *
            planeSum s (⟨(1, 3), by decide⟩ : Pl4) U)
      (F' := fun U ↦ layerField H (plaqCubeCellField s) t U *
        planeSum s (⟨(2, 3), by decide⟩ : Pl4) U)
      ((hLc.mul (hP (⟨(1, 2), by decide⟩ : Pl4))).add
        (hLc.mul (hP (⟨(1, 3), by decide⟩ : Pl4))))
      (hLc.mul (hP (⟨(2, 3), by decide⟩ : Pl4)))
    have hb := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ layerField H (plaqCubeCellField s) t U *
        planeSum s (⟨(1, 2), by decide⟩ : Pl4) U)
      (F' := fun U ↦ layerField H (plaqCubeCellField s) t U *
        planeSum s (⟨(1, 3), by decide⟩ : Pl4) U)
      (hLc.mul (hP (⟨(1, 2), by decide⟩ : Pl4))) (hLc.mul (hP (⟨(1, 3), by decide⟩ : Pl4)))
    rw [hb] at ha
    rw [hfun]
    exact ha
  rw [hEL, hE]
  have h972 : Real.exp (-(48 * B * |β|)) * haarVar s / (972 * s 1) =
      3 * (Real.exp (-(48 * B * |β|)) * haarVar s / (2916 * s 1)) := by
    have h3 : Real.exp (-(48 * B * |β|)) * haarVar s / (2916 * s 1) =
        Real.exp (-(48 * B * |β|)) * haarVar s / (972 * s 1) / 3 := by
      rw [div_div]
      congr 1
      ring
    rw [h3]
    ring
  rw [h972]
  linarith [h12, h13, h23]

end

end Aperanton.LayerStaticResponse4D

#print axioms Aperanton.LayerStaticResponse4D.cov_cube_planeSum_of_eq
#print axioms Aperanton.LayerStaticResponse4D.cov_cube_planeSum_ge_of_eq
#print axioms Aperanton.LayerStaticResponse4D.cov_layer_planeSum
#print axioms Aperanton.LayerStaticResponse4D.cov_layer_planeSum_ge
#print axioms Aperanton.LayerStaticResponse4D.cov_layer_spaceSum_ge
