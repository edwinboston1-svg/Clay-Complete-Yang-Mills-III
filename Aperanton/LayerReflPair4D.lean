/-
  Aperanton/LayerReflPair4D.lean -- THE PAIR OF A LAYER OF THE CUBE FIELD WITH ITS MIRROR THROUGH
  A LAYER IS THE CROSS TERM `layerCov t (t + 1)` OF THE QUADRATIC FORM OF THE LATTICE VARIANCE;
  AND THE READING AT THE LAYER `0`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 89 (staked before this module, commit f20ef257c4).  For the record's 5.1 (ii): H2 at
  the pairs `i + j` odd, and H6 when the layer of the centre is the layer `0`.  Seat iii-6f,
  2026-11-19.

  The reflection through a layer is `U ↦ reflLinkConfig0 (shift0Conf (-1) U)` (seat iii-5e's
  `layerRefl`, staked on the Clay page, section 107).  It is written out here, so this module
  does not wait for that one.

   RP1  `shift0Site_one`: the time shift of a site by one step is the sum with `e₀`.
   RP2  `layerField_shift0Conf`: for a weight that does not read the time,
        `layerField H φ t (shift0Conf 1 U) = layerField H φ (t + 1) U`, `φ` the cube field.
   RP3  `layerField_reflShift`: `layerField H φ t (reflLinkConfig0 (shift0Conf (-1) U)) =
        layerField H φ (t + 1) (reflLinkConfig0 U)`.
   RP4  `reflShift_pair_eq_layerCov`: THE IDENTIFICATION.
   RP5  `layerCov_reading_zero`: `Γ 0 1 ^ 2 ≤ g 0 * S ^ 2`.

  WHAT IS NOT PROVED.  That the left side of RP4 is not negative: that is the reflection through
  a layer (seat iii-5e's next module).  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The
  four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LayerReading4D
import Aperanton.SlabPolynomialAlgebra4D
import Aperanton.CubeFieldWindow4D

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

namespace Aperanton.LayerReflPair4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.CubeBumpLayerForm4D
open Aperanton.LayerReading4D
open Aperanton.WilsonTimeSymmetries4D (shift0Site shift0Conf)
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **RP1.** The time shift of a site by one step is the sum with the unit vector of the time. -/
lemma shift0Site_one (σ : Site4D N) :
    shift0Site 1 σ = σ + (Pi.single 0 1 : Site4D N) := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [shift0Site, Function.update_self, Int.cast_one, Pi.add_apply, Pi.single_eq_same]
  · simp only [shift0Site, Function.update_of_ne hμ, Pi.add_apply, Pi.single_eq_of_ne hμ,
      add_zero]

/-- **RP2. A LAYER FIELD UNDER THE TIME SHIFT OF THE CONFIGURATION**, for a weight that does not
read the time. -/
theorem layerField_shift0Conf (s : G → ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ) (t : ZMod (N 0))
    (U : Link4D N → G) :
    layerField H (plaqCubeCellField s) t (shift0Conf 1 U) =
      layerField H (plaqCubeCellField s) (t + 1) U := by
  unfold layerField
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single 0 1 : Site4D N))
    (fun σ : Site4D N ↦ layerWeight H (t + 1) σ * plaqCubeCellField s σ U)
  rw [← h]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  show layerWeight H t σ * plaqCubeCellField s σ (shift0Conf 1 U) =
    layerWeight H (t + 1) (σ + (Pi.single 0 1 : Site4D N)) *
      plaqCubeCellField s (σ + (Pi.single 0 1 : Site4D N)) U
  rw [layerWeight_succ hH t (σ + (Pi.single 0 1 : Site4D N)), add_sub_cancel_right,
    ← shift0Site_one σ, plaqCubeCellField_shift0 s 1 σ U]

/-- **RP3. A LAYER FIELD UNDER THE REFLECTION THROUGH A LAYER.** -/
theorem layerField_reflShift (s : G → ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ) (t : ZMod (N 0))
    (U : Link4D N → G) :
    layerField H (plaqCubeCellField s) t (reflLinkConfig0 (shift0Conf (-1) U)) =
      layerField H (plaqCubeCellField s) (t + 1) (reflLinkConfig0 U) := by
  rw [← layerField_shift0Conf s hH t (reflLinkConfig0 U), shift0Conf_reflLinkConfig0 1 U]

/-- **RP4. THE IDENTIFICATION.**  The connected pair of a layer of the cube field with its mirror
through a layer is the connected reflected pair `layerCov t (t + 1)` of the site reflection. -/
theorem reflShift_pair_eq_layerCov {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {H : Site4D N → ℝ} (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    (t : ZMod (N 0)) :
    ymExpect4D G s β N (fun U ↦
          layerField H (plaqCubeCellField s) t (reflLinkConfig0 (shift0Conf (-1) U)) *
            layerField H (plaqCubeCellField s) t U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
          ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) =
      layerCov s β H (plaqCubeCellField s) t (t + 1) := by
  have hcont : ∀ x : Site4D N, Continuous (plaqCubeCellField s x : (Link4D N → G) → ℝ) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov : ∀ (x v : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U :=
    fun x v U ↦ plaqCubeCellField_shift s x v U
  have hfun : (fun U : Link4D N → G ↦
        layerField H (plaqCubeCellField s) t (reflLinkConfig0 (shift0Conf (-1) U)) *
          layerField H (plaqCubeCellField s) t U) =
      fun U ↦ layerField H (plaqCubeCellField s) (t + 1) (reflLinkConfig0 U) *
        layerField H (plaqCubeCellField s) t U := by
    funext U
    rw [layerField_reflShift s hH t U]
  have hmean : ymExpect4D G s β N (layerField H (plaqCubeCellField s) (t + 1)) =
      ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) := by
    rw [expect_layerField hs β H hcont hcov (t + 1), expect_layerField hs β H hcont hcov t,
      sum_layerWeight_succ hH t]
  rw [layerCov_symm hs_conj hs_inv β H (plaqCubeCellField s) t (t + 1)]
  unfold layerCov
  rw [hfun, hmean]

/-- **RP5. THE READING AT THE LAYER `0`.**  The pair of the layers `0` and `1` is bounded by the
diagonal pair of the layer `0`. -/
theorem layerCov_reading_zero {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 1 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1) (β : ℝ)
    {H : Site4D N → ℝ} (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) :
    layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0)) ((1 : ℕ) : ZMod (N 0)) ^ 2 ≤
      layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0)) ((0 : ℕ) : ZMod (N 0)) *
        (∑ σ : Site4D N, layerWeight H ((0 : ℕ) : ZMod (N 0)) σ) ^ 2 := by
  have h4 := layerCov_zero_one_sq_le hN0 hn hs hs_conj hs_inv β H
  have h5 := layerCov_diag_le hs habs hs1 β hH0 ((1 : ℕ) : ZMod (N 0))
  have h0 := layerCov_diag_nonneg hN0 (by omega) hs hs_conj hs_inv β H (l := 0) (by omega)
  have hS : ∑ σ : Site4D N, layerWeight H ((1 : ℕ) : ZMod (N 0)) σ =
      ∑ σ : Site4D N, layerWeight H ((0 : ℕ) : ZMod (N 0)) σ := by
    have e : ((1 : ℕ) : ZMod (N 0)) = ((0 : ℕ) : ZMod (N 0)) + 1 := by
      rw [Nat.cast_zero, Nat.cast_one, zero_add]
    rw [e]
    exact sum_layerWeight_succ hH _
  rw [hS] at h5
  exact h4.trans (mul_le_mul_of_nonneg_left h5 h0)

end

end Aperanton.LayerReflPair4D

#print axioms Aperanton.LayerReflPair4D.shift0Site_one
#print axioms Aperanton.LayerReflPair4D.layerField_shift0Conf
#print axioms Aperanton.LayerReflPair4D.layerField_reflShift
#print axioms Aperanton.LayerReflPair4D.reflShift_pair_eq_layerCov
#print axioms Aperanton.LayerReflPair4D.layerCov_reading_zero
