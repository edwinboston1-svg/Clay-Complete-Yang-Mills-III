/-
  Aperanton/LayerMirror4D.lean -- H5a: THE MIRROR `t ↦ 1 - t` OF THE TIME FIXES THE LAYER `[0, 1]`
  AND PAIRS THE SLICES `1 + j` AND `-j`, SO THE COVARIANCE OF THE LAYER `0` OF THE CUBE FIELD WITH
  THE TUBE IS TWICE ITS COVARIANCE WITH THE SLICES `-j`, `0 ≤ j < n`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 88.3 (staked before this module, commit 1f43e5872a).  It is H5a of the chain of section
  77 for the record's 5.1 (ii).  Seat iii-6f, 2026-11-19.

  The mirror is made of the kernel's maps: on plaquettes `shift0PlaqEquiv 1 ∘ reflPlaq0`, on cells
  `shift0Site 1 ∘ cellRefl0`.  Seat iii-44's `ColdPairTimeAxis4D.cubePlaqCov_shift0` and
  `cubePlaqCov_refl0` say that `cubePlaqCov` does not change under either.

   MR1  `shift0Site_one_cellRefl0`: the mirror fixes the cells of time `0`.
   MR2  `cubePlaqCov_mirror`.
   MR3  `mem_tubeSlice_mirror`: the mirror carries the slice `t` of the tube onto the slice
        `1 - t`.  It is the case `j = 1` of `mem_tubeSlice_reflShift` (the site reflection
        followed by any time shift `j` carries the slice `t` onto the slice `j - t`), added
        after the stake with `tubeSliceSum_reflShift`: at `j = -1` the map is the reflection
        through a layer and the slice is `-1 - t`, which H5c needs.
   MR4  `sum_cubePlaqCov_tubeSlice_mirror`, `cov_layer_tubeSlice_mirror`.
   MR5  `sum_zmod_eq_two_halves`: on `ZMod m`, `m = 2 n`, a sum over the residues is the sum over
        the residues `-j` plus the sum over the residues `1 + j`, `j : Fin n`.
   MR6  `cov_layer_tubeSum_eq_two_mul` (H5a).

  WHAT IS NOT PROVED.  Any bound of the covariances with the slices (H5c: the reflection through
  a layer, seat iii-5e; the row "in 3a", seat iii-44).  (V), (UNB), `hoffB`, `hrot`,
  `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LayerTubeResponse4D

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

namespace Aperanton.LayerMirror4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.CubeBumpLayerForm4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ColdPairTimeAxis4D Aperanton.SpaceFarSum4D
open Aperanton.LayerTubeResponse4D
open Aperanton.WilsonTimeSymmetries4D (shift0Site shift0PlaqEquiv shift0Conf reflPlaq0
  reflPlaq0_apply plaquetteHolonomy4D_shift0Conf)

noncomputable section

/-! ## Part 1. A sum over the residues of an even modulus -/

/-- The residues `-j` and `1 + j`, `j : Fin n`. -/
def twoHalves (m n : ℕ) : Fin n ⊕ Fin n → ZMod m :=
  Sum.elim (fun j ↦ -((j : ℕ) : ZMod m)) (fun j ↦ 1 + ((j : ℕ) : ZMod m))

lemma twoHalves_injective {m n : ℕ} (hm : m = 2 * n) : Function.Injective (twoHalves m n) := by
  have hcast : ∀ j j' : Fin n, ((j : ℕ) : ZMod m) = ((j' : ℕ) : ZMod m) → j = j' := by
    intro j j' h
    have h2 := (ZMod.natCast_eq_natCast_iff' (j : ℕ) (j' : ℕ) m).mp h
    have hj : (j : ℕ) < m := by
      have := j.2
      omega
    have hj' : (j' : ℕ) < m := by
      have := j'.2
      omega
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
    exact Fin.ext h2
  have hcross : ∀ j j' : Fin n, -((j : ℕ) : ZMod m) ≠ 1 + ((j' : ℕ) : ZMod m) := by
    intro j j' h
    have h0 : (((j : ℕ) + (j' : ℕ) + 1 : ℕ) : ZMod m) = 0 := by
      push_cast
      linear_combination -h
    have hdvd : m ∣ (j : ℕ) + (j' : ℕ) + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    have h1 := j.2
    have h2 := j'.2
    omega
  rintro (j | j) (j' | j') h
  · have h' : -((j : ℕ) : ZMod m) = -((j' : ℕ) : ZMod m) := h
    exact congrArg Sum.inl (hcast j j' (neg_injective h'))
  · have h' : -((j : ℕ) : ZMod m) = 1 + ((j' : ℕ) : ZMod m) := h
    exact absurd h' (hcross j j')
  · have h' : 1 + ((j : ℕ) : ZMod m) = -((j' : ℕ) : ZMod m) := h
    exact absurd h'.symm (hcross j' j)
  · have h' : 1 + ((j : ℕ) : ZMod m) = 1 + ((j' : ℕ) : ZMod m) := h
    exact congrArg Sum.inr (hcast j j' (add_left_cancel h'))

/-- **MR5. A SUM OVER THE RESIDUES OF AN EVEN MODULUS, IN TWO HALVES.** -/
theorem sum_zmod_eq_two_halves {m n : ℕ} [NeZero m] (hm : m = 2 * n) {M : Type*}
    [AddCommMonoid M] (f : ZMod m → M) :
    ∑ t : ZMod m, f t =
      ∑ j : Fin n, f (-((j : ℕ) : ZMod m)) + ∑ j : Fin n, f (1 + ((j : ℕ) : ZMod m)) := by
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Fintype.card (ZMod m) := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
    omega
  have hbij : Function.Bijective (twoHalves m n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨twoHalves_injective hm, hcard⟩
  rw [← hbij.sum_comp f, Fintype.sum_sum_type]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 2. The mirror on cells, on plaquettes and on the slices of the tube -/

/-- **MR1.** The mirror fixes the cells of time `0`. -/
lemma shift0Site_one_cellRefl0 {σ : Site4D N} (hσ : σ 0 = 0) :
    shift0Site 1 (cellRefl0 σ) = σ := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [shift0Site, cellRefl0, Function.update_self, Int.cast_one]
    rw [hσ]
    ring
  · simp only [shift0Site, cellRefl0, Function.update_of_ne hμ]

/-- **MR2.** The covariance of a cube with a plaquette does not change under the mirror. -/
theorem cubePlaqCov_mirror {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (σ : Site4D N) (p : Plaquette4D N) :
    cubePlaqCov s β (shift0Site 1 (cellRefl0 σ)) (shift0PlaqEquiv 1 (reflPlaq0 p)) =
      cubePlaqCov s β σ p := by
  rw [cubePlaqCov_shift0, cubePlaqCov_refl0 hs_conj hs_inv]

lemma mem_tubeSlice_iff (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (q : Plaquette4D N) :
    q ∈ tubeSlice x₀ ρ t ↔ (q.1 0 = t ∧ q.2.1.1 ≠ 0) ∧ spaceNear ρ x₀ q.1 := by
  simp only [tubeSlice, slicePlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **MR3, for the site reflection followed by any time shift.**  It carries the slice `t` of the
tube onto the slice `j - t`. -/
theorem mem_tubeSlice_reflShift (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (j : ℤ)
    (p : Plaquette4D N) :
    p ∈ tubeSlice x₀ ρ t ↔
      shift0PlaqEquiv j (reflPlaq0 p) ∈ tubeSlice x₀ ρ ((j : ZMod (N 0)) - t) := by
  obtain ⟨w, pq⟩ := p
  rw [mem_tubeSlice_iff, mem_tubeSlice_iff]
  by_cases hpq : pq.1.1 = 0
  · -- a plaquette whose plane holds the time lies in no slice, and neither does its image
    have himg : (shift0PlaqEquiv j (reflPlaq0 (w, pq))).2 = pq := by
      rw [reflPlaq0_apply]
      simp only [hpq, ↓reduceIte]
      rfl
    constructor
    · intro h
      exact absurd hpq h.1.2
    · intro h
      rw [himg] at h
      exact absurd hpq h.1.2
  · have himg : shift0PlaqEquiv j (reflPlaq0 (w, pq)) = (shift0Site j (reflSite0 w), pq) := by
      rw [reflPlaq0_apply]
      simp only [hpq, ↓reduceIte]
      rfl
    rw [himg]
    have h0 : (shift0Site j (reflSite0 w)) 0 = -w 0 + (j : ZMod (N 0)) := by
      simp only [shift0Site, reflSite0, Function.update_self]
    have hsp : spaceNear ρ x₀ (shift0Site j (reflSite0 w)) ↔ spaceNear ρ x₀ w := by
      unfold spaceNear
      refine forall_congr' fun i ↦ ?_
      have hi : (shift0Site j (reflSite0 w)) i.succ = w i.succ := by
        simp only [shift0Site, reflSite0, Function.update_of_ne (Fin.succ_ne_zero i)]
      rw [hi]
    show (w 0 = t ∧ pq.1.1 ≠ 0) ∧ spaceNear ρ x₀ w ↔
      ((shift0Site j (reflSite0 w)) 0 = (j : ZMod (N 0)) - t ∧ pq.1.1 ≠ 0) ∧
        spaceNear ρ x₀ (shift0Site j (reflSite0 w))
    rw [h0, hsp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by rw [h1]; ring, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linear_combination -h1, h2⟩, h3⟩

/-- **MR3. THE MIRROR CARRIES THE SLICE `t` OF THE TUBE ONTO THE SLICE `1 - t`.** -/
theorem mem_tubeSlice_mirror (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (p : Plaquette4D N) :
    p ∈ tubeSlice x₀ ρ t ↔ shift0PlaqEquiv 1 (reflPlaq0 p) ∈ tubeSlice x₀ ρ (1 - t) := by
  have h := mem_tubeSlice_reflShift x₀ ρ t 1 p
  rwa [Int.cast_one] at h

/-- **A slice sum of the tube under the site reflection of a time-shifted configuration**: it is
the slice sum of the slice `j - t`.  At `j = -1` the map is the reflection through a layer and
the slice is `-1 - t`. -/
theorem tubeSliceSum_reflShift {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (j : ℤ)
    (U : Link4D N → G) :
    tubeSliceSum s x₀ ρ t (reflLinkConfig0 (shift0Conf j U)) =
      tubeSliceSum s x₀ ρ ((j : ZMod (N 0)) - t) U := by
  unfold tubeSliceSum
  refine Finset.sum_equiv ((reflPlaq0 (N := N)).trans (shift0PlaqEquiv j))
    (fun p ↦ mem_tubeSlice_reflShift x₀ ρ t j p) fun p _ ↦ ?_
  have hinv : reflPlaq0 (reflPlaq0 p) = p := (reflPlaq0 (N := N)).left_inv p
  have h1 := s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv (shift0Conf j U) (reflPlaq0 p)
  rw [hinv] at h1
  exact h1.trans (congrArg s (plaquetteHolonomy4D_shift0Conf j U (reflPlaq0 p)))

/-- **MR4 (one cube).** For a cube of time `0`, the sum of `cubePlaqCov` over the slice `1 - t`
of the tube is its sum over the slice `t`. -/
theorem sum_cubePlaqCov_tubeSlice_mirror {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {σ : Site4D N} (hσ : σ 0 = 0) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) :
    ∑ p ∈ tubeSlice x₀ ρ (1 - t), cubePlaqCov s β σ p =
      ∑ p ∈ tubeSlice x₀ ρ t, cubePlaqCov s β σ p := by
  refine (Finset.sum_equiv ((reflPlaq0 (N := N)).trans (shift0PlaqEquiv 1))
    (fun p ↦ mem_tubeSlice_mirror x₀ ρ t p) fun p _ ↦ ?_).symm
  have h := cubePlaqCov_mirror hs_conj hs_inv β σ p
  rw [shift0Site_one_cellRefl0 hσ] at h
  exact h.symm

/-- **MR4 (the layer `0`).** The covariance of the layer `0` of the cube field with the slice
`1 - t` of the tube is its covariance with the slice `t`. -/
theorem cov_layer_tubeSlice_mirror {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (H : Site4D N → ℝ) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) :
    ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
          tubeSliceSum s x₀ ρ (1 - t) U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ (1 - t) U) =
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
          tubeSliceSum s x₀ ρ t U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U) := by
  have h1 : ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
          tubeSliceSum s x₀ ρ (1 - t) U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ (1 - t) U) =
      ∑ σ : Site4D N, layerWeight H 0 σ *
        ∑ p ∈ tubeSlice x₀ ρ (1 - t), cubePlaqCov s β σ p :=
    cov_layer_sum_plaq hs β H 0 (tubeSlice x₀ ρ (1 - t))
  have h2 : ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
          tubeSliceSum s x₀ ρ t U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U) =
      ∑ σ : Site4D N, layerWeight H 0 σ * ∑ p ∈ tubeSlice x₀ ρ t, cubePlaqCov s β σ p :=
    cov_layer_sum_plaq hs β H 0 (tubeSlice x₀ ρ t)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hw : layerWeight H 0 σ = 0
  · rw [hw, zero_mul, zero_mul]
  · have hσ0 : σ 0 = 0 := by
      by_contra h0
      apply hw
      unfold layerWeight
      split_ifs with h3
      · exact absurd h3 h0
      · rfl
    rw [sum_cubePlaqCov_tubeSlice_mirror hs_conj hs_inv β hσ0 x₀ ρ t]

/-! ## Part 3. H5a -/

/-- **MR6. H5a.**  On a box of even time extent `N 0 = 2 n`, the covariance of the layer `0` of
the cube field with the tube is twice the sum of its covariances with the slices `-j`,
`j : Fin n`. -/
theorem cov_layer_tubeSum_eq_two_mul {n : ℕ} (hN0 : N 0 = 2 * n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ) (x₀ : Site4D N) (ρ : ℕ) :
    ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U * tubeSum s x₀ ρ U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSum s x₀ ρ U) =
      2 * ∑ j : Fin n,
        (ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
            tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) U) -
          ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
            ymExpect4D G s β N
              (fun U ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) U)) := by
  have htube : ymExpect4D G s β N
          (fun U ↦ layerField H (plaqCubeCellField s) 0 U * tubeSum s x₀ ρ U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSum s x₀ ρ U) =
      ∑ σ : Site4D N, layerWeight H 0 σ * ∑ p ∈ tubePlaq x₀ ρ, cubePlaqCov s β σ p :=
    cov_layer_sum_plaq hs β H 0 (tubePlaq x₀ ρ)
  have hslices : ∑ σ : Site4D N, layerWeight H 0 σ * ∑ p ∈ tubePlaq x₀ ρ, cubePlaqCov s β σ p =
      ∑ t : ZMod (N 0),
        (ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
            tubeSliceSum s x₀ ρ t U) -
          ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
            ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U)) := by
    have hterm : ∀ t : ZMod (N 0),
        ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
            tubeSliceSum s x₀ ρ t U) -
          ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
            ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U) =
        ∑ σ : Site4D N, layerWeight H 0 σ * ∑ p ∈ tubeSlice x₀ ρ t, cubePlaqCov s β σ p :=
      fun t ↦ cov_layer_sum_plaq hs β H 0 (tubeSlice x₀ ρ t)
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [sum_tubePlaq_eq_sum_tubeSlice x₀ ρ (fun p ↦ cubePlaqCov s β σ p), Finset.mul_sum]
  rw [htube, hslices,
    sum_zmod_eq_two_halves hN0 (fun t : ZMod (N 0) ↦
      ymExpect4D G s β N (fun U ↦ layerField H (plaqCubeCellField s) 0 U *
          tubeSliceSum s x₀ ρ t U) -
        ymExpect4D G s β N (layerField H (plaqCubeCellField s) 0) *
          ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U)),
    two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := cov_layer_tubeSlice_mirror hs hs_conj hs_inv β H x₀ ρ (-((j : ℕ) : ZMod (N 0)))
  rw [sub_neg_eq_add] at h
  exact h

end

end Aperanton.LayerMirror4D

#print axioms Aperanton.LayerMirror4D.sum_zmod_eq_two_halves
#print axioms Aperanton.LayerMirror4D.cubePlaqCov_mirror
#print axioms Aperanton.LayerMirror4D.mem_tubeSlice_mirror
#print axioms Aperanton.LayerMirror4D.cov_layer_tubeSlice_mirror
#print axioms Aperanton.LayerMirror4D.cov_layer_tubeSum_eq_two_mul
