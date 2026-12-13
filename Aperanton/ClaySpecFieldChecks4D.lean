/-
  Aperanton/ClaySpecFieldChecks4D.lean -- TWO CHECKS OF FIELDS OF THE SPECIFICATION
  `GroundedYangMills4D`: THE PLAQUETTE FIELD SATISFIES THE FIELDS ON THE LATTICE FIELD, AND THE
  REPAIRED COVARIANCE COMPOSES AS THE GROUP LAW.

  1. The lattice-field block.  Negative control 9 of the specification
     (`barePlaquette_not_grounded`) and `ClaySpecFrozenFields4D` exclude the plaquette field and
     functions of it.  That says something only if the plaquette field passes the fields the
     structure puts on a lattice field; the tree proved its continuity and its translation
     covariance only.
       `LatticeFieldBlock N_lat a_lat φ_lat r_loc`: the five fields of the structure on the
          lattice field (gauge invariance in the structure's own form, translation covariance,
          the radius shrinking in the physical units, locality, continuity).
       `latticeFieldBlock_of_core`: every term of the core gives the predicate, each conjunct
          being a field of the structure.
       `plaqSiteField_gauge_inv`: the plaquette field is invariant under
          `e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹` (`shiftSite4D_eq_add_single`).
       `plaqSiteField_local`: it reads the links whose base site is within ONE lattice step.
       `latticeFieldBlock_plaq`: the plaquette field, at every `m`, satisfies the predicate with
          `r_loc = 1`, on any tori and any spacings that tend to `0`.
     So what excludes the plaquette field is not one of these five fields.

  2. The covariance.  `ClaySpecFirstWritten4D` refutes the covariance as first written; the
     trivial term of the core cannot tell `Λ` from `Λ⁻¹`, its representation being the identity.
       `covariance_group_law`: with `T (a, Λ) F = schwartzShiftN a (schwartzLorentzN Λ⁻¹ F)`,
          the text of the repaired field `hState_poincare`,
          `T (a₁, Λ₁) (T (a₂, Λ₂) F) = T (a₁ + Λ₁ a₂, Λ₁ Λ₂) F`: the action on the test functions
          composes as the product of the Poincaré group, so the field is consistent with
          `hU_mul` on every state.
       `covariance_one`: `T (0, 1) F = F`.

  What is NOT in this module.  A term of the structure; a lattice field with a nonzero variance
  in the limit.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayMillenniumSpec4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecFieldChecks4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe

noncomputable section

/-! ## Part 1. The plaquette field and the fields on the lattice field -/

lemma shiftSite4D_eq_add_single {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ = x + Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite4D]
  · simp [shiftSite4D, Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma siteNear4D_self (N : Fin 4 → ℕ) (r : ℕ) (x : Site4D N) : SiteNear4D N r x x :=
  ⟨0, fun μ ↦ by simp, fun μ ↦ by simp⟩

lemma siteNear4D_shift (N : Fin 4 → ℕ) (x : Site4D N) (μ : Fin 4) :
    SiteNear4D N 1 x (shiftSite4D x μ) := by
  refine ⟨Pi.single μ 1, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · by_cases h : ν = μ
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · by_cases h : ν = μ
    · subst h
      simp [shiftSite4D]
    · simp [shiftSite4D, Function.update_of_ne h, Pi.single_eq_of_ne h]

section Plaquette

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE FIELDS OF THE STRUCTURE ON THE LATTICE FIELD**, as one predicate. -/
def LatticeFieldBlock (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ) : Prop :=
  (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (g : Site4D (cube4 (N_lat m)) → G)
    (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U) ∧
  (∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
    φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U) ∧
  Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0) ∧
  (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
    (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
    φ_lat m x U = φ_lat m x V) ∧
  (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))

/-- Every term of the core satisfies the predicate, each conjunct being a field of the
structure. -/
theorem latticeFieldBlock_of_core
    {L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G}
    (Y : GroundedYangMills4DCore G L) : LatticeFieldBlock Y.N_lat Y.a_lat Y.φ_lat Y.r_loc :=
  ⟨Y.hφ_gauge_inv, Y.hφ_shift_cov, Y.hr_loc_tendsto_zero, Y.hφ_local, Y.hφ_cont⟩

/-- **THE PLAQUETTE FIELD IS GAUGE INVARIANT**, in the form the structure writes the gauge
transformation. -/
theorem plaqSiteField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqSiteField C.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqSiteField C.wilsonPlaq x U := by
  have hfun : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  rw [hfun]
  unfold plaqSiteField
  simp only [plaquetteHolonomy4D_gaugeTransform, C.wilsonPlaq_conj]

/-- **THE PLAQUETTE FIELD IS LOCAL**: it reads the links whose base site is within one lattice
step of the site. -/
theorem plaqSiteField_local (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqSiteField s x U = plaqSiteField s x V := by
  unfold plaqSiteField
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  congr 1
  simp only [plaquetteHolonomy4D]
  rw [h (x, pq.1.1) (siteNear4D_self N 1 x),
    h (shiftSite4D x pq.1.1, pq.1.2) (siteNear4D_shift N x pq.1.1),
    h (shiftSite4D x pq.1.2, pq.1.1) (siteNear4D_shift N x pq.1.2),
    h (x, pq.1.2) (siteNear4D_self N 1 x)]

/-- **THE PLAQUETTE FIELD SATISFIES THE FIELDS OF THE STRUCTURE ON THE LATTICE FIELD**, with the
radius `1`, on any tori and any spacings that tend to `0`. -/
theorem latticeFieldBlock_plaq
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ) (ha : Tendsto a_lat atTop (𝓝 0)) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ plaqSiteField L.carrier.wilsonPlaq x U) (fun _ ↦ 1) := by
  refine ⟨fun m x g U ↦ plaqSiteField_gauge_inv L.carrier x g U,
    fun m x v U ↦ plaqSiteField_shift _ x v U, ?_,
    fun m x U V h ↦ plaqSiteField_local _ x U V h,
    fun m x ↦ continuous_plaqSiteField L.carrier.continuous_wilsonPlaq x⟩
  simpa using ha

end Plaquette

/-! ## Part 2. The repaired covariance composes as the group law -/

lemma lorentz_inv_mat (Λ : ProperOrthochronousLorentz4) : (Λ⁻¹).mat = Λ.invMat := rfl

lemma lorentz_mul_invMat (Λ₁ Λ₂ : ProperOrthochronousLorentz4) :
    (Λ₁ * Λ₂).invMat = Λ₂.invMat * Λ₁.invMat := rfl

/-- **THE REPAIRED COVARIANCE COMPOSES AS THE PRODUCT OF THE POINCARÉ GROUP.** -/
theorem covariance_group_law (r : ℕ) (a₁ a₂ : Spacetime4)
    (Λ₁ Λ₂ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzShiftN r a₁ (schwartzLorentzN r Λ₁⁻¹
      (schwartzShiftN r a₂ (schwartzLorentzN r Λ₂⁻¹ F))) =
    schwartzShiftN r (a₁ + Matrix.mulVec Λ₁.mat a₂) (schwartzLorentzN r (Λ₁ * Λ₂)⁻¹ F) := by
  ext x
  show F (lorentzEquivN r Λ₂⁻¹ (lorentzEquivN r Λ₁⁻¹ (x - fun _ : Fin r ↦ a₁) -
      fun _ : Fin r ↦ a₂)) =
    F (lorentzEquivN r (Λ₁ * Λ₂)⁻¹ (x - fun _ : Fin r ↦ a₁ + Matrix.mulVec Λ₁.mat a₂))
  congr 1
  funext k
  show Matrix.mulVec (Λ₂⁻¹).mat (Matrix.mulVec (Λ₁⁻¹).mat (x k - a₁) - a₂) =
    Matrix.mulVec ((Λ₁ * Λ₂)⁻¹).mat (x k - (a₁ + Matrix.mulVec Λ₁.mat a₂))
  rw [lorentz_inv_mat, lorentz_inv_mat, lorentz_inv_mat, lorentz_mul_invMat,
    ← Matrix.mulVec_mulVec, ← sub_sub, Matrix.mulVec_sub Λ₁.invMat (x k - a₁),
    Matrix.mulVec_mulVec a₂ Λ₁.invMat Λ₁.mat, Λ₁.hinv_mul, Matrix.one_mulVec]

/-- The repaired covariance at the unit of the group is the identity. -/
theorem covariance_one (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzShiftN r 0 (schwartzLorentzN r (1 : ProperOrthochronousLorentz4)⁻¹ F) = F := by
  ext x
  show F (lorentzEquivN r (1 : ProperOrthochronousLorentz4)⁻¹
    (x - fun _ : Fin r ↦ (0 : Spacetime4))) = F x
  congr 1
  funext k
  show Matrix.mulVec ((1 : ProperOrthochronousLorentz4)⁻¹).mat (x k - (0 : Spacetime4)) = x k
  rw [inv_one]
  show Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x k - (0 : Spacetime4)) = x k
  rw [Matrix.one_mulVec, sub_zero]

end

end Aperanton.ClaySpecFieldChecks4D

#print axioms Aperanton.ClaySpecFieldChecks4D.latticeFieldBlock_of_core
#print axioms Aperanton.ClaySpecFieldChecks4D.plaqSiteField_gauge_inv
#print axioms Aperanton.ClaySpecFieldChecks4D.plaqSiteField_local
#print axioms Aperanton.ClaySpecFieldChecks4D.latticeFieldBlock_plaq
#print axioms Aperanton.ClaySpecFieldChecks4D.covariance_group_law
#print axioms Aperanton.ClaySpecFieldChecks4D.covariance_one
