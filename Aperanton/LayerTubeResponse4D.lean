/-
  Aperanton/LayerTubeResponse4D.lean -- H5b PROPER: THE COVARIANCE OF A LAYER OF THE CUBE FIELD
  WITH THE PLAQUETTES OF SPACE OF A TUBE AROUND THE CENTRE OF ITS WEIGHT IS AT LEAST THE FLOOR OF
  THE WHOLE RESPONSE MINUS THE FAR SUMS OF ITS CUBES.  THE FAR SUM STANDS IN THE STATEMENT AS A
  NUMBER; NO BOUND OF IT IS A HYPOTHESIS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 86.2 (staked before this module, commit 04075d0b92).  It is H5b of the chain of section
  77 for the record's 5.1 (ii).  Seat iii-6f, 2026-11-19.

   TR1  `spacePlaq`, `spaceSum_eq_sum_spacePlaq`: the three plane sums of LS4 are the sum over the
        plaquettes of space.
   TR2  `tubePlaq`, `tubeSum`, `farPartSum`, `spaceSum_eq_tubeSum_add_farPartSum`.
   TR3  `cov_layer_eq_sum`, `cov_cube_sum_plaq`, `cov_layer_sum_plaq`: the linearity of the
        covariance, in the layer and in a finite set of plaquettes.
   TR4  `abs_cov_layer_farPart_le`: for a weight `H ≥ 0` that vanishes outside the cells within
        `h` of `x₀`, the covariance of its layer with the far part at radius `ρ + h` is at most
        `Σ_σ layerWeight H t σ * farSum s β σ ρ`.
   TR5  `cov_layer_tubeSum_ge` (H5b PROPER) and `cov_layer_tubeSum_ge_of_farSum_le`.
   TR6  `tubeSlice`, `tubeSliceSum`, `sum_tubePlaq_eq_sum_tubeSlice` (for any summand),
        `tubeSum_eq_sum_tubeSliceSum`: the tube by its slices.
   TR7  `card_tubeSlice_le`: a slice of the tube holds at most `3 (2 ρ + 1) ^ 3` plaquettes.

  WHAT IS NOT PROVED.  Any bound of `farSum` (the row "in 3b", seat iii-44).  That the weight of
  the cube bump vanishes outside a window (the hypothesis `hsupp` is about the test function, not
  about the measure; it is a theorem for the cube bump and is staked next).  The mirror of the
  layer.  The reflection through a layer.  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The
  four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SpaceFarSum4D
import Aperanton.LayerStaticResponse4D
import Aperanton.LayerReading4D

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

namespace Aperanton.LayerTubeResponse4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.Klitys Aperanton.ActionVarianceFloor4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.CubeBumpLayerForm4D Aperanton.CubeFieldStaticResponse4D
open Aperanton.LayerStaticResponse4D Aperanton.LayerReading4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ColdPairTimeAxis4D Aperanton.SpaceFarSum4D

noncomputable section

set_option quotPrecheck false in
local notation "Pl4" => { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The plaquettes of space, the tube and the far part -/

/-- The plaquettes of space: the plane does not contain the time. -/
def spacePlaq : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ p.2.1.1 ≠ 0

/-- **TR1. THE THREE PLANE SUMS OF SPACE ARE THE SUM OVER THE PLAQUETTES OF SPACE.** -/
theorem spaceSum_eq_sum_spacePlaq (s : G → ℝ) (U : Link4D N → G) :
    spaceSum s U = ∑ p ∈ (spacePlaq : Finset (Plaquette4D N)), s (plaquetteHolonomy4D U p) := by
  have h3 : (Finset.univ.filter fun pq : Pl4 ↦ pq.1.1 ≠ 0) =
      {(⟨(1, 2), by decide⟩ : Pl4), ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
    decide
  have hprod : (spacePlaq : Finset (Plaquette4D N)) =
      (Finset.univ : Finset (Site4D N)) ×ˢ (Finset.univ.filter fun pq : Pl4 ↦ pq.1.1 ≠ 0) := by
    ext p
    simp only [spacePlaq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [hprod, Finset.sum_product, Finset.sum_comm, h3,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  unfold spaceSum planeSum
  ring

/-- The plaquettes of space whose base site lies within `ρ` of `x₀` along the axes of space, at
every time: the tube around `x₀`. -/
def tubePlaq (x₀ : Site4D N) (ρ : ℕ) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ p.2.1.1 ≠ 0 ∧ spaceNear ρ x₀ p.1

/-- The sum of the plaquette values over the tube. -/
def tubeSum (s : G → ℝ) (x₀ : Site4D N) (ρ : ℕ) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ tubePlaq x₀ ρ, s (plaquetteHolonomy4D U p)

/-- The sum of the plaquette values over the far set. -/
def farPartSum (s : G → ℝ) (x₀ : Site4D N) (ρ : ℕ) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ farPlaq x₀ ρ, s (plaquetteHolonomy4D U p)

/-- **TR2. THE PLAQUETTES OF SPACE ARE THE TUBE AND THE FAR PART.** -/
theorem spaceSum_eq_tubeSum_add_farPartSum (s : G → ℝ) (x₀ : Site4D N) (ρ : ℕ)
    (U : Link4D N → G) :
    spaceSum s U = tubeSum s x₀ ρ U + farPartSum s x₀ ρ U := by
  have ht : tubePlaq x₀ ρ =
      (spacePlaq : Finset (Plaquette4D N)).filter fun p ↦ spaceNear ρ x₀ p.1 := by
    ext p
    simp only [tubePlaq, spacePlaq, Finset.mem_filter, Finset.mem_univ, true_and]
  have hf : farPlaq x₀ ρ =
      (spacePlaq : Finset (Plaquette4D N)).filter fun p ↦ ¬ spaceNear ρ x₀ p.1 := by
    ext p
    simp only [farPlaq, spacePlaq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [spaceSum_eq_sum_spacePlaq]
  unfold tubeSum farPartSum
  rw [ht, hf]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma continuous_plaqValue {s : G → ℝ} (hs : Continuous s) (p : Plaquette4D N) :
    Continuous (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) :=
  hs.comp (continuous_plaquetteHolonomy4D G p)

lemma continuous_sum_plaqValue {s : G → ℝ} (hs : Continuous s) (S : Finset (Plaquette4D N)) :
    Continuous (fun U : Link4D N → G ↦ ∑ p ∈ S, s (plaquetteHolonomy4D U p)) :=
  continuous_finsetSum _ fun p _ ↦ continuous_plaqValue hs p

lemma continuous_tubeSum {s : G → ℝ} (hs : Continuous s) (x₀ : Site4D N) (ρ : ℕ) :
    Continuous (fun U : Link4D N → G ↦ tubeSum s x₀ ρ U) :=
  continuous_sum_plaqValue hs (tubePlaq x₀ ρ)

lemma continuous_farPartSum {s : G → ℝ} (hs : Continuous s) (x₀ : Site4D N) (ρ : ℕ) :
    Continuous (fun U : Link4D N → G ↦ farPartSum s x₀ ρ U) :=
  continuous_sum_plaqValue hs (farPlaq x₀ ρ)

/-! ## Part 2. The linearity of the covariance -/

/-- **TR3 (the layer).**  The covariance of a layer of the cube field with a continuous function
is the sum, with the weights of the layer, of the covariances of its cubes. -/
theorem cov_layer_eq_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ) (H : Site4D N → ℝ)
    (t : ZMod (N 0)) {T : (Link4D N → G) → ℝ} (hT : Continuous T) :
    ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U * T U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) * ymExpect4D G s β N T =
      ∑ σ : Site4D N, layerWeight H t σ *
        (ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * T U) -
          ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) * ymExpect4D G s β N T) := by
  have hcont : ∀ y : Site4D N, Continuous (plaqCubeCellField s y : (Link4D N → G) → ℝ) :=
    fun y ↦ continuous_plaqCubeCellField hs y
  have hfun : (fun U : Link4D N → G ↦ layerField H (plaqCubeCellField s) t U * T U) =
      fun U ↦ ∑ σ : Site4D N, layerWeight H t σ * (plaqCubeCellField s σ U * T U) := by
    funext U
    unfold layerField
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  have h1 : ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U * T U) =
      ∑ σ : Site4D N, layerWeight H t σ *
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U * T U) := by
    rw [hfun, ymExpect4D_sum hs β Finset.univ
      (fun (σ : Site4D N) (U : Link4D N → G) ↦
        layerWeight H t σ * (plaqCubeCellField s σ U * T U))
      (fun σ _ ↦ continuous_const.mul ((hcont σ).mul hT))]
    exact Finset.sum_congr rfl fun σ _ ↦
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (layerWeight H t σ)
        (fun U ↦ plaqCubeCellField s σ U * T U)
  have h2 : ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) =
      ∑ σ : Site4D N, layerWeight H t σ *
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) := by
    have hfun2 : layerField H (plaqCubeCellField s) t =
        fun U : Link4D N → G ↦
          ∑ σ : Site4D N, layerWeight H t σ * plaqCubeCellField s σ U := by
      funext U
      rfl
    rw [hfun2, ymExpect4D_sum hs β Finset.univ
      (fun (σ : Site4D N) (U : Link4D N → G) ↦ layerWeight H t σ * plaqCubeCellField s σ U)
      (fun σ _ ↦ continuous_const.mul (hcont σ))]
    exact Finset.sum_congr rfl fun σ _ ↦
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (layerWeight H t σ)
        (fun U ↦ plaqCubeCellField s σ U)
  rw [h1, h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- **TR3 (one cube).**  The covariance of the cube field at `σ` with the sum of the plaquette
values over a finite set is the sum of seat iii-44's `cubePlaqCov` over the set. -/
theorem cov_cube_sum_plaq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (σ : Site4D N)
    (S : Finset (Plaquette4D N)) :
    ymExpect4D G s β N
          (fun U ↦ plaqCubeCellField s σ U * ∑ p ∈ S, s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β N (fun U ↦ plaqCubeCellField s σ U) *
          ymExpect4D G s β N (fun U ↦ ∑ p ∈ S, s (plaquetteHolonomy4D U p)) =
      ∑ p ∈ S, cubePlaqCov s β σ p := by
  have hφ : Continuous (fun U : Link4D N → G ↦ plaqCubeCellField s σ U) :=
    continuous_plaqCubeCellField hs σ
  have hfun : (fun U : Link4D N → G ↦
        plaqCubeCellField s σ U * ∑ p ∈ S, s (plaquetteHolonomy4D U p)) =
      fun U ↦ ∑ p ∈ S, plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p) := by
    funext U
    rw [Finset.mul_sum]
  rw [hfun, ymExpect4D_sum hs β S
      (fun (p : Plaquette4D N) (U : Link4D N → G) ↦
        plaqCubeCellField s σ U * s (plaquetteHolonomy4D U p))
      (fun p _ ↦ hφ.mul (continuous_plaqValue hs p)),
    ymExpect4D_sum hs β S
      (fun (p : Plaquette4D N) (U : Link4D N → G) ↦ s (plaquetteHolonomy4D U p))
      (fun p _ ↦ continuous_plaqValue hs p),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ rfl

/-- **TR3 (the layer and a set of plaquettes).** -/
theorem cov_layer_sum_plaq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (H : Site4D N → ℝ)
    (t : ZMod (N 0)) (S : Finset (Plaquette4D N)) :
    ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          ∑ p ∈ S, s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ ∑ p ∈ S, s (plaquetteHolonomy4D U p)) =
      ∑ σ : Site4D N, layerWeight H t σ * ∑ p ∈ S, cubePlaqCov s β σ p := by
  rw [cov_layer_eq_sum hs β H t (continuous_sum_plaqValue hs S)]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [cov_cube_sum_plaq hs β σ S]

/-! ## Part 3. The far part and H5b proper -/

/-- **TR4. THE FAR PART IS BOUNDED BY THE FAR SUMS OF THE CUBES.** -/
theorem abs_cov_layer_farPart_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) {h : ℕ} {x₀ : Site4D N}
    (hsupp : ∀ σ : Site4D N, H σ ≠ 0 → spaceNear h x₀ σ) (t : ZMod (N 0)) (ρ : ℕ) :
    |ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
            farPartSum s x₀ (ρ + h) U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ farPartSum s x₀ (ρ + h) U)| ≤
      ∑ σ : Site4D N, layerWeight H t σ * farSum s β σ ρ := by
  show |ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
            ∑ p ∈ farPlaq x₀ (ρ + h), s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N
            (fun U ↦ ∑ p ∈ farPlaq x₀ (ρ + h), s (plaquetteHolonomy4D U p))| ≤ _
  rw [cov_layer_sum_plaq hs β H t (farPlaq x₀ (ρ + h))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  have hw0 : 0 ≤ layerWeight H t σ := layerWeight_nonneg hH0 t σ
  rw [abs_mul, abs_of_nonneg hw0]
  by_cases hw : layerWeight H t σ = 0
  · exact le_of_eq (by rw [hw, zero_mul, zero_mul])
  · have hHσ : H σ ≠ 0 := by
      intro h0
      apply hw
      unfold layerWeight
      split_ifs
      · exact h0
      · rfl
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (sum_abs_cubePlaqCov_le_farSum s β (hsupp σ hHσ) ρ)) hw0

/-- **TR5. H5b PROPER.**  On a box equal to the cube of side at least two, for a weight that is
not negative and vanishes outside the cells within `h` of `x₀`: the covariance of its layer with
the tube of radius `ρ + h` around `x₀` is at least the floor of the response to all the
plaquettes of space minus the far sums of its cubes at radius `ρ`. -/
theorem cov_layer_tubeSum_ge {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1)
    (hL : 2 ≤ L) (β : ℝ) {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) {h : ℕ}
    {x₀ : Site4D N} (hsupp : ∀ σ : Site4D N, H σ ≠ 0 → spaceNear h x₀ σ)
    (t : ZMod (N 0)) (ρ : ℕ) :
    (∑ σ : Site4D N, layerWeight H t σ) *
          (Real.exp (-(48 * B * |β|)) * haarVar s / (972 * s 1)) -
        ∑ σ : Site4D N, layerWeight H t σ * farSum s β σ ρ ≤
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          tubeSum s x₀ (ρ + h) U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ tubeSum s x₀ (ρ + h) U) := by
  have hLc : Continuous (fun U : Link4D N → G ↦ layerField H (plaqCubeCellField s) t U) :=
    continuous_layerField H (fun y ↦ continuous_plaqCubeCellField hs y) t
  have hTc : Continuous (fun U : Link4D N → G ↦ tubeSum s x₀ (ρ + h) U) :=
    continuous_tubeSum hs x₀ (ρ + h)
  have hFc : Continuous (fun U : Link4D N → G ↦ farPartSum s x₀ (ρ + h) U) :=
    continuous_farPartSum hs x₀ (ρ + h)
  have hfloor := cov_layer_spaceSum_ge hN hs hs_conj hs_inv hB hs1 hL β hH0 t
  have hfar := abs_cov_layer_farPart_le hs β hH0 hsupp t ρ
  have hsplit : (fun U : Link4D N → G ↦ spaceSum s U) =
      fun U ↦ tubeSum s x₀ (ρ + h) U + farPartSum s x₀ (ρ + h) U :=
    funext fun U ↦ spaceSum_eq_tubeSum_add_farPartSum s x₀ (ρ + h) U
  have hE : ymExpect4D G s β N (fun U ↦ spaceSum s U) =
      ymExpect4D G s β N (fun U ↦ tubeSum s x₀ (ρ + h) U) +
        ymExpect4D G s β N (fun U ↦ farPartSum s x₀ (ρ + h) U) := by
    rw [hsplit]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ tubeSum s x₀ (ρ + h) U) (F' := fun U ↦ farPartSum s x₀ (ρ + h) U)
      hTc hFc
  have hEL : ymExpect4D G s β N
        (fun U ↦ layerField H (plaqCubeCellField s) t U * spaceSum s U) =
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          tubeSum s x₀ (ρ + h) U) +
        ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          farPartSum s x₀ (ρ + h) U) := by
    have hfun : (fun U : Link4D N → G ↦
          layerField H (plaqCubeCellField s) t U * spaceSum s U) =
        fun U ↦ layerField H (plaqCubeCellField s) t U * tubeSum s x₀ (ρ + h) U +
          layerField H (plaqCubeCellField s) t U * farPartSum s x₀ (ρ + h) U := by
      funext U
      rw [spaceSum_eq_tubeSum_add_farPartSum s x₀ (ρ + h) U]
      ring
    rw [hfun]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ layerField H (plaqCubeCellField s) t U * tubeSum s x₀ (ρ + h) U)
      (F' := fun U ↦ layerField H (plaqCubeCellField s) t U * farPartSum s x₀ (ρ + h) U)
      (hLc.mul hTc) (hLc.mul hFc)
  rw [hEL, hE] at hfloor
  have hfar' := (abs_le.mp hfar).2
  linarith

/-- **TR5, with a bound of the far sum at every cell.**  The number `ε` bounds a defined
quantity; the theorem of the row "in 3b" supplies it. -/
theorem cov_layer_tubeSum_ge_of_farSum_le {L : ℕ} [NeZero L] (hN : N = cube4 L) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (hs1 : 0 < s 1)
    (hL : 2 ≤ L) (β : ℝ) {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) {h : ℕ}
    {x₀ : Site4D N} (hsupp : ∀ σ : Site4D N, H σ ≠ 0 → spaceNear h x₀ σ)
    (t : ZMod (N 0)) (ρ : ℕ) {ε : ℝ} (hε : ∀ σ : Site4D N, farSum s β σ ρ ≤ ε) :
    (∑ σ : Site4D N, layerWeight H t σ) *
        (Real.exp (-(48 * B * |β|)) * haarVar s / (972 * s 1) - ε) ≤
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) t U *
          tubeSum s x₀ (ρ + h) U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (fun U ↦ tubeSum s x₀ (ρ + h) U) := by
  have hmain := cov_layer_tubeSum_ge hN hs hs_conj hs_inv hB hs1 hL β hH0 hsupp t ρ
  have hsum : ∑ σ : Site4D N, layerWeight H t σ * farSum s β σ ρ ≤
      (∑ σ : Site4D N, layerWeight H t σ) * ε := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (hε σ) (layerWeight_nonneg hH0 t σ)
  rw [mul_sub]
  linarith

/-! ## Part 4. The tube by its slices -/

/-- The plaquettes of space of the slice `t` whose base site lies within `ρ` of `x₀` along the
axes of space: a slice of the tube. -/
def tubeSlice (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) : Finset (Plaquette4D N) :=
  (slicePlaquettes N t).filter fun p ↦ spaceNear ρ x₀ p.1

/-- The sum of the plaquette values over a slice of the tube: the `A(Σ_t)` of H5. -/
def tubeSliceSum (s : G → ℝ) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ tubeSlice x₀ ρ t, s (plaquetteHolonomy4D U p)

/-- **TR6. A SUM OVER THE TUBE IS THE SUM OVER ITS SLICES**, for any summand. -/
theorem sum_tubePlaq_eq_sum_tubeSlice (x₀ : Site4D N) (ρ : ℕ) (g : Plaquette4D N → ℝ) :
    ∑ p ∈ tubePlaq x₀ ρ, g p = ∑ t : ZMod (N 0), ∑ p ∈ tubeSlice x₀ ρ t, g p := by
  have hslice : ∀ t : ZMod (N 0),
      tubeSlice x₀ ρ t = (tubePlaq x₀ ρ).filter fun p ↦ p.1 0 = t := by
    intro t
    ext p
    simp only [tubeSlice, tubePlaq, slicePlaquettes, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  rw [← Finset.sum_fiberwise (tubePlaq x₀ ρ) (fun p ↦ p.1 0) g]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hslice t]

/-- **TR6. THE TUBE IS THE SUM OF ITS SLICES.** -/
theorem tubeSum_eq_sum_tubeSliceSum (s : G → ℝ) (x₀ : Site4D N) (ρ : ℕ) (U : Link4D N → G) :
    tubeSum s x₀ ρ U = ∑ t : ZMod (N 0), tubeSliceSum s x₀ ρ t U :=
  sum_tubePlaq_eq_sum_tubeSlice x₀ ρ fun p ↦ s (plaquetteHolonomy4D U p)

/-- **TR7. A SLICE OF THE TUBE HOLDS AT MOST `3 (2 ρ + 1) ^ 3` PLAQUETTES.** -/
theorem card_tubeSlice_le (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) :
    (tubeSlice x₀ ρ t).card ≤ 3 * (2 * ρ + 1) ^ 3 := by
  have hmaps : Set.MapsTo (fun p : Plaquette4D N ↦ (p.2, fun i : Fin 3 ↦ p.1 i.succ))
      (tubeSlice x₀ ρ t : Set (Plaquette4D N))
      (((Finset.univ.filter fun pq : Pl4 ↦ pq.1.1 ≠ 0) ×ˢ
          Fintype.piFinset fun i : Fin 3 ↦
            (Finset.univ : Finset (ZMod (N i.succ))).filter fun b ↦
              circNear ρ (x₀ i.succ) b :
        Finset (Pl4 × ((i : Fin 3) → ZMod (N i.succ)))) :
        Set (Pl4 × ((i : Fin 3) → ZMod (N i.succ)))) := by
    intro p hp
    have hp' := Finset.mem_coe.mp hp
    simp only [tubeSlice, slicePlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
      at hp'
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp'.1.2⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp'.2 i⟩
  have hinj : Set.InjOn (fun p : Plaquette4D N ↦ (p.2, fun i : Fin 3 ↦ p.1 i.succ))
      (tubeSlice x₀ ρ t : Set (Plaquette4D N)) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    simp only [tubeSlice, slicePlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
      at hp' hq'
    have h2 : p.2 = q.2 := congrArg Prod.fst hpq
    have h1 : ∀ i : Fin 3, p.1 i.succ = q.1 i.succ :=
      fun i ↦ congrFun (congrArg Prod.snd hpq) i
    refine Prod.ext (funext fun μ ↦ ?_) h2
    induction μ using Fin.cases with
    | zero => rw [hp'.1.1, hq'.1.1]
    | succ i => exact h1 i
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Finset.card_product, card_spatialPlanes, Fintype.card_piFinset]
  refine Nat.mul_le_mul_left 3 ?_
  calc ∏ i : Fin 3, ((Finset.univ : Finset (ZMod (N i.succ))).filter fun b ↦
          circNear ρ (x₀ i.succ) b).card
      ≤ (2 * ρ + 1) ^ (Finset.univ : Finset (Fin 3)).card :=
        Finset.prod_le_pow_card _ _ _ fun i _ ↦ card_circNear_le ρ (x₀ i.succ)
    _ = (2 * ρ + 1) ^ 3 := by rw [Finset.card_univ, Fintype.card_fin]

end

end Aperanton.LayerTubeResponse4D

#print axioms Aperanton.LayerTubeResponse4D.spaceSum_eq_sum_spacePlaq
#print axioms Aperanton.LayerTubeResponse4D.spaceSum_eq_tubeSum_add_farPartSum
#print axioms Aperanton.LayerTubeResponse4D.cov_layer_sum_plaq
#print axioms Aperanton.LayerTubeResponse4D.abs_cov_layer_farPart_le
#print axioms Aperanton.LayerTubeResponse4D.cov_layer_tubeSum_ge
#print axioms Aperanton.LayerTubeResponse4D.cov_layer_tubeSum_ge_of_farSum_le
#print axioms Aperanton.LayerTubeResponse4D.sum_tubePlaq_eq_sum_tubeSlice
#print axioms Aperanton.LayerTubeResponse4D.tubeSum_eq_sum_tubeSliceSum
#print axioms Aperanton.LayerTubeResponse4D.card_tubeSlice_le
