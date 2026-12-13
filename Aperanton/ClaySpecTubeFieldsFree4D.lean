/-
  Aperanton/ClaySpecTubeFieldsFree4D.lean -- THE FOUR TUBE FIELDS OF THE CORE ASK NOTHING: THEY FOLLOW
  FROM THE GROUP LAW AND UNITARITY OF THE REPRESENTATION, FOR A DEGENERATE FAMILY.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 76
  (staked alone, `1db5b0971b`, 2026-11-18 16:47 EST), rows TF1 to TF6, and its bracket, section 78
  (staked alone, `cd2d1f333a`, 17:07 EST), row TF7.  A first text of this file, written after 76,
  proved the tube fields of the degenerate family at `y = 0` by borrowing the tube fields of the
  term it started from; it was stopped before any run, and this text replaces it.

  `GroundedYangMills4DCore G L` names its tube family `U_tube` in four fields and in no other:
  `hTube_real`, `hTube_semigroup`, `hTube_lorentz`, `hTube_massGap`.  For a family `U` indexed by
  the Poincaré group put `degTube U x y = U ⟨x, 1⟩` if `y = 0`, and `0` if `y ≠ 0`.

   TF1  `add_eq_zero_of_mem_closedForwardCone4D`: two vectors of the closed forward cone whose sum
        is zero are both zero.
   TF2  `mulVec_lorentz_eq_zero_iff`: a Lorentz matrix sends `y` to zero exactly when `y = 0`.
   TF7  THE FOUR TUBE LAWS FROM THE GROUP LAW AND UNITARITY, with no datum: `degTube_zero`,
        `degTube_semigroup` (from `U (g₁ g₂) = U g₁ ∘ U g₂`), `degTube_lorentz` (from the same),
        `degTube_massGap` (from unitarity: at EVERY real `Δ`, for EVERY vector, at every `y`).
   TF3  `degenerateTubeCore Q`: a term of the core with every field of `Q` but the tube family,
        which is `degTube Q.U_poincare`; built from TF7, with no tube field of `Q`.
   TF4  `degenerateTubeGrounded Q`: the same for a term of `GroundedYangMills4D`.
   TF5  `tube_fields_pin_nothing`.
   TF6  `degenerateTube_not_continuous`: for the companion, `t ↦ U_tube 0 (t e₀) Ω` is not
        continuous; a clause of continuity refuses it.

  WHAT THIS IS.  A statement about the specification.  As typed, the four tube fields are
  consequences of `hU_mul` and `hU_unitary`; `hTube_massGap` is met by every candidate whatever
  its spectrum.  No false theory is admitted through it: the gap is asked by
  `hFourier_spec_perp`.  The module constructs no theory and proves no gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecTrivialCore4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.ClaySpecTubeFieldsFree4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D

noncomputable section

/-! ## TF1. The closed forward cone has no pair of opposite vectors -/

/-- A vector of the closed forward cone with time component zero is zero. -/
theorem eq_zero_of_mem_closedForwardCone4D_of_time_zero {y : Spacetime4}
    (hy : y ∈ ClosedForwardCone4D) (h0 : y 0 = 0) : y = 0 := by
  obtain ⟨_, hsq⟩ := hy
  unfold minkowskiSq4 at hsq
  rw [h0] at hsq
  have h1 : y 1 ^ 2 = 0 := by linarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h2 : y 2 ^ 2 = 0 := by linarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  have h3 : y 3 ^ 2 = 0 := by linarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  funext μ
  fin_cases μ
  · exact h0
  · exact (pow_eq_zero_iff two_ne_zero).mp h1
  · exact (pow_eq_zero_iff two_ne_zero).mp h2
  · exact (pow_eq_zero_iff two_ne_zero).mp h3

/-- **TF1**: two vectors of the closed forward cone whose sum is zero are both zero. -/
theorem add_eq_zero_of_mem_closedForwardCone4D {y₁ y₂ : Spacetime4}
    (h₁ : y₁ ∈ ClosedForwardCone4D) (h₂ : y₂ ∈ ClosedForwardCone4D) (h : y₁ + y₂ = 0) :
    y₁ = 0 ∧ y₂ = 0 := by
  have h0 : y₁ 0 + y₂ 0 = 0 := by
    have h' := congrFun h 0
    simpa using h'
  have h10 : y₁ 0 = 0 := by linarith [h₁.1, h₂.1]
  have h20 : y₂ 0 = 0 := by linarith [h₁.1, h₂.1]
  exact ⟨eq_zero_of_mem_closedForwardCone4D_of_time_zero h₁ h10,
    eq_zero_of_mem_closedForwardCone4D_of_time_zero h₂ h20⟩

/-! ## TF2. A Lorentz matrix has no kernel -/

/-- **TF2**: a Lorentz matrix sends `y` to zero exactly when `y = 0`. -/
theorem mulVec_lorentz_eq_zero_iff (Λ : ProperOrthochronousLorentz4) (y : Spacetime4) :
    Matrix.mulVec Λ.mat y = 0 ↔ y = 0 := by
  constructor
  · intro h
    calc y = Matrix.mulVec 1 y := (Matrix.one_mulVec y).symm
      _ = Matrix.mulVec (Λ.invMat * Λ.mat) y := by rw [Λ.hinv_mul]
      _ = Matrix.mulVec Λ.invMat (Matrix.mulVec Λ.mat y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

/-! ## Two products in the Poincaré group -/

/-- The product of two translations. -/
lemma translation_mul (x₁ x₂ : Spacetime4) :
    (⟨x₁, 1⟩ : PoincareProper4D) * ⟨x₂, 1⟩ = ⟨x₁ + x₂, 1⟩ := by
  refine PoincareProper4D.ext ?_ (one_mul _)
  change x₁ + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) x₂ = x₁ + x₂
  rw [Matrix.one_mulVec]

/-- The conjugate of a translation by a Lorentz transformation. -/
lemma lorentz_conj_translation (Λ : ProperOrthochronousLorentz4) (x : Spacetime4) :
    (⟨0, Λ⟩ : PoincareProper4D) * (⟨x, 1⟩ * ⟨0, Λ⁻¹⟩) = ⟨Matrix.mulVec Λ.mat x, 1⟩ := by
  refine PoincareProper4D.ext ?_ ?_
  · change (0 : Spacetime4) + Matrix.mulVec Λ.mat
        (x + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (0 : Spacetime4)) =
      Matrix.mulVec Λ.mat x
    rw [Matrix.mulVec_zero, add_zero, zero_add]
  · change Λ * (1 * Λ⁻¹) = 1
    rw [one_mul, mul_inv_cancel]

/-- The proper time of the zero vector is zero. -/
lemma properTime4D_zero : properTime4D 0 = 0 := by
  unfold properTime4D minkowskiSq4
  simp

/-- The unit vector of time. -/
def timeUnit : Spacetime4 := Pi.single 0 1

lemma smul_timeUnit_ne_zero {t : ℝ} (ht : t ≠ 0) : t • timeUnit ≠ 0 := by
  intro e
  have h0 : (t • timeUnit) 0 = t := by
    simp [timeUnit]
  have h : (t • timeUnit) 0 = 0 := congrFun e 0
  exact ht (h0.symm.trans h)

/-! ## TF7. The four tube laws from the group law and unitarity, with no datum -/

section NoDatum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Classical in
/-- The degenerate tube family of a family indexed by the Poincaré group: the translation at
`y = 0`, and `0` at every `y ≠ 0`. -/
def degTube (U : PoincareProper4D → H →L[ℂ] H) (x y : Spacetime4) : H →L[ℂ] H :=
  if y = 0 then U ⟨x, 1⟩ else 0

/-- **TF7, the form of `hTube_real`.** -/
lemma degTube_zero (U : PoincareProper4D → H →L[ℂ] H) (x : Spacetime4) :
    degTube U x 0 = U ⟨x, 1⟩ := by
  unfold degTube
  exact ite_eq_left rfl

lemma degTube_of_ne (U : PoincareProper4D → H →L[ℂ] H) (x : Spacetime4) {y : Spacetime4}
    (hy : y ≠ 0) : degTube U x y = 0 := by
  unfold degTube
  exact ite_eq_right hy

/-- **TF7, the form of `hTube_semigroup`, from the group law.** -/
theorem degTube_semigroup {U : PoincareProper4D → H →L[ℂ] H}
    (hmul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (x₁ y₁ x₂ y₂ : Spacetime4) (h₁ : y₁ ∈ ClosedForwardCone4D)
    (h₂ : y₂ ∈ ClosedForwardCone4D) :
    degTube U (x₁ + x₂) (y₁ + y₂) = (degTube U x₁ y₁).comp (degTube U x₂ y₂) := by
  by_cases hsum : y₁ + y₂ = 0
  · obtain ⟨e₁, e₂⟩ := add_eq_zero_of_mem_closedForwardCone4D h₁ h₂ hsum
    subst e₁
    subst e₂
    rw [add_zero, degTube_zero, degTube_zero, degTube_zero, ← hmul, translation_mul]
  · rw [degTube_of_ne U _ hsum]
    by_cases h1 : y₁ = 0
    · have h2 : y₂ ≠ 0 := fun e ↦ hsum (by rw [h1, e, add_zero])
      rw [degTube_of_ne U x₂ h2, ContinuousLinearMap.comp_zero]
    · rw [degTube_of_ne U x₁ h1, ContinuousLinearMap.zero_comp]

/-- **TF7, the form of `hTube_lorentz`, from the group law; at every `y`.** -/
theorem degTube_lorentz {U : PoincareProper4D → H →L[ℂ] H}
    (hmul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4) :
    (U ⟨0, Λ⟩).comp ((degTube U x y).comp (U ⟨0, Λ⁻¹⟩)) =
      degTube U (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y) := by
  by_cases h0 : y = 0
  · subst h0
    rw [Matrix.mulVec_zero, degTube_zero, degTube_zero, ← hmul, ← hmul,
      lorentz_conj_translation]
  · have hΛ : Matrix.mulVec Λ.mat y ≠ 0 :=
      fun e ↦ h0 ((mulVec_lorentz_eq_zero_iff Λ y).mp e)
    rw [degTube_of_ne U x h0, degTube_of_ne U _ hΛ, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]

/-- **TF7, the form of `hTube_massGap`, from unitarity: at every real `Δ`, for every vector,
at every `y`.** -/
theorem degTube_massGap {U : PoincareProper4D → H →L[ℂ] H}
    (hunit : ∀ (g : PoincareProper4D) (φ ψ : H), ⟪U g φ, U g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (Δ : ℝ) (x y : Spacetime4) (ψ : H) :
    ‖degTube U x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ := by
  by_cases h0 : y = 0
  · subst h0
    rw [degTube_zero, properTime4D_zero, mul_zero, Real.exp_zero, one_mul]
    exact le_of_eq
      ((LinearMap.norm_map_iff_inner_map_map (U ⟨x, 1⟩)).mpr (hunit ⟨x, 1⟩) ψ)
  · have hz : (0 : H →L[ℂ] H) ψ = 0 := rfl
    rw [degTube_of_ne U x h0, hz, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- **TF6, with no datum**: along the time axis the degenerate family applied to a unit vector
that the identity of the group fixes is that vector at `t = 0` and zero elsewhere; it is not
continuous. -/
theorem degTube_not_continuous (U : PoincareProper4D → H →L[ℂ] H) {Ω : H} (hΩ : ‖Ω‖ = 1)
    (hvac : U ⟨0, 1⟩ Ω = Ω) :
    ¬ Continuous (fun t : ℝ ↦ degTube U 0 (t • timeUnit) Ω) := by
  intro hc
  have hval0 : degTube U 0 ((0 : ℝ) • timeUnit) Ω = Ω := by
    rw [zero_smul, degTube_zero]
    exact hvac
  have hvalne : ∀ t : ℝ, t ≠ 0 → degTube U 0 (t • timeUnit) Ω = 0 := by
    intro t ht
    have hz : (0 : H →L[ℂ] H) Ω = 0 := rfl
    rw [degTube_of_ne U 0 (smul_timeUnit_ne_zero ht), hz]
  have hopen := hc.isOpen_preimage (Metric.ball Ω (1 / 2)) Metric.isOpen_ball
  have hset : (fun t : ℝ ↦ degTube U 0 (t • timeUnit) Ω) ⁻¹' Metric.ball Ω (1 / 2) = {0} := by
    ext t
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra ht
      rw [hvalne t ht, dist_zero_left, hΩ] at h
      norm_num at h
    · intro ht
      rw [ht, hval0, dist_self]
      norm_num
  rw [hset] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

end NoDatum

/-! ## TF3. The degenerate tube family over a term, with no tube field of the term -/

section Core

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G}

/-- **TF3**: a term of the core with every field of `Q` but the tube family, which is the
degenerate one.  Its four tube fields are proved from `Q.hU_mul` and `Q.hU_unitary`. -/
def degenerateTubeCore (Q : GroundedYangMills4DCore G L) : GroundedYangMills4DCore G L :=
  { Q with
    U_tube := degTube Q.U_poincare
    hTube_real := fun x ↦ degTube_zero Q.U_poincare x
    hTube_semigroup := fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ degTube_semigroup Q.hU_mul x₁ y₁ x₂ y₂ h₁ h₂
    hTube_lorentz := fun Λ x y _ ↦ degTube_lorentz Q.hU_mul Λ x y
    hTube_massGap := fun ψ x y _ _ ↦ degTube_massGap Q.hU_unitary Q.Δ x y ψ }

/-- **TF3**: at `y = 0` the companion's tube family is the translation. -/
theorem degenerateTubeCore_U_tube_zero (Q : GroundedYangMills4DCore G L) (x : Spacetime4) :
    (degenerateTubeCore Q).U_tube x 0 = Q.U_poincare ⟨x, 1⟩ :=
  degTube_zero Q.U_poincare x

/-- **TF3**: at every `y ≠ 0` the companion's tube family is zero. -/
theorem degenerateTubeCore_U_tube_of_ne (Q : GroundedYangMills4DCore G L) (x : Spacetime4)
    {y : Spacetime4} (hy : y ≠ 0) : (degenerateTubeCore Q).U_tube x y = 0 :=
  degTube_of_ne Q.U_poincare x hy

/-- The companion has the space of `Q`. -/
theorem degenerateTubeCore_H (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).H = Q.H := rfl

/-- The companion has the vacuum of `Q`. -/
theorem degenerateTubeCore_Ω (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).Ω = Q.Ω := rfl

/-- The companion has the representation of `Q`. -/
theorem degenerateTubeCore_U_poincare (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).U_poincare = Q.U_poincare := rfl

/-- The companion has the Schwinger functionals of `Q`. -/
theorem degenerateTubeCore_schwinger (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).schwinger = Q.schwinger := rfl

/-- The companion has the Wightman distributions of `Q`. -/
theorem degenerateTubeCore_wightman (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).wightman = Q.wightman := rfl

/-- The companion has the mass of `Q`. -/
theorem degenerateTubeCore_Δ (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).Δ = Q.Δ := rfl

/-! ## TF4. The same for a term of the grounded structure -/

/-- **TF4**: a term of `GroundedYangMills4D` with every field of `Q` but the tube family, which
is the degenerate one. -/
def degenerateTubeGrounded (Q : GroundedYangMills4D G L) : GroundedYangMills4D G L :=
  { degenerateTubeCore Q.toGroundedYangMills4DCore with
    hPos_variance := Q.hPos_variance
    hExcited_nonempty := Q.hExcited_nonempty
    hUrsell4_ne_zero := Q.hUrsell4_ne_zero }

/-- **TF4**: at every `y ≠ 0` the tube family of the grounded companion is zero. -/
theorem degenerateTubeGrounded_U_tube_of_ne (Q : GroundedYangMills4D G L) (x : Spacetime4)
    {y : Spacetime4} (hy : y ≠ 0) : (degenerateTubeGrounded Q).U_tube x y = 0 :=
  degTube_of_ne Q.U_poincare x hy

/-! ## TF5. The four tube fields pin nothing -/

/-- **TF5, THE FOUR TUBE FIELDS PIN NOTHING.** Every term of the core has a companion term with
the same space, the same mass, the translations at `y = 0`, and a tube family that vanishes at
every `y ≠ 0`. -/
theorem tube_fields_pin_nothing (Q : GroundedYangMills4DCore G L) :
    (degenerateTubeCore Q).H = Q.H ∧ (degenerateTubeCore Q).Δ = Q.Δ ∧
      (∀ x : Spacetime4, (degenerateTubeCore Q).U_tube x 0 = Q.U_poincare ⟨x, 1⟩) ∧
        ∀ x y : Spacetime4, y ≠ 0 → (degenerateTubeCore Q).U_tube x y = 0 :=
  ⟨rfl, rfl, fun x ↦ degenerateTubeCore_U_tube_zero Q x,
    fun x _ hy ↦ degenerateTubeCore_U_tube_of_ne Q x hy⟩

/-! ## TF6. The other side: continuity refuses the degenerate family -/

/-- **TF6**: for the companion, `t ↦ U_tube 0 (t e₀) Ω` is the vacuum at `t = 0` and zero
elsewhere; it is not continuous. -/
theorem degenerateTube_not_continuous (Q : GroundedYangMills4DCore G L) :
    ¬ Continuous (fun t : ℝ ↦
      (degenerateTubeCore Q).U_tube 0 (t • timeUnit) (degenerateTubeCore Q).Ω) :=
  degTube_not_continuous Q.U_poincare Q.hΩ_norm (Q.hU_vacuum ⟨0, 1⟩)

end Core

end

end Aperanton.ClaySpecTubeFieldsFree4D

#print axioms Aperanton.ClaySpecTubeFieldsFree4D.add_eq_zero_of_mem_closedForwardCone4D
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.mulVec_lorentz_eq_zero_iff
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degTube_semigroup
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degTube_lorentz
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degTube_massGap
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degTube_not_continuous
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTubeCore
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTubeCore_U_tube_zero
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTubeCore_U_tube_of_ne
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTubeGrounded
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTubeGrounded_U_tube_of_ne
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.tube_fields_pin_nothing
#print axioms Aperanton.ClaySpecTubeFieldsFree4D.degenerateTube_not_continuous
