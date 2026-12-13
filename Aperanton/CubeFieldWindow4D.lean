/-
  Aperanton/CubeFieldWindow4D.lean -- THE 24-FACE CUBE FIELD AS A POLYNOMIAL OF A TIME WINDOW: THE
  CHARACTER OF A PLAQUETTE OF THE WINDOW, THE CUBE FIELD AT A CELL OF THE WINDOW, THE SMEARED
  AFFINE CUBE FIELD AND THE POLYNOMIAL OF A COMBINATION OF CHAINS, WITH THEIR CONSTANTS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 56.3 (staked at dac5542f99, before any code and before any run).  The lattice half of
  (T), eighth module.  Seat iii-6f, 2026-11-18.

  On `cons4 L Ms`, for a continuous unitary representation `R` of dimension `d ≥ 1` and `β > 0`:
   CW1  `cubePlaq_cases`: a face of the cube over the site `consSite4D t x` is a time-like plaquette
        or a spatial plaquette at the time `t + (the step of its corner in time)`.
   CW2  `isWinPoly_charPlaq_slice`, `isWinPoly_charPlaq_layer`: `U ↦ charPlaq (hol U p)` for a
        plaquette of the window is `IsWinPoly k₀ w (3d + 2)`.
   CW3  `isWinPoly_plaqCube`: the cube field at a cell at the time `k₀ + k`, `k + 1 ≤ w`, is
        `IsWinPoly k₀ w ((3d + 2)/d)`.
   CW4  `isWinPoly_smeared_aff`: the smeared field of `aff c κ (cube field)` at a test function
        whose cells are in the window is `IsWinPoly k₀ w (A · |c| · ((3d + 2)/d + |κ|))`.
   CW5  `isWinPoly_chainMono`, `isWinPoly_chainPoly`: the polynomial of a combination of chains.
   CW6  `cellCoeffR_window`: the times of the cells of a test function supported in `t₁ ≤ v₀`,
        `|v| ≤ R₁`.
   CW7  `plaqCubeCellField_shift0`: the cube field moves with the time shift.

  WHAT IS NOT PROVED.  `MeshContraction` (the next module).  That any coupling of a schedule is
  cold; (V), (M); `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not
  proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SlabPolynomialAlgebra4D
import Aperanton.LatticeChainForm4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CubeFieldWindow4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecRealTime4D
open Aperanton.OffDiagOSDatum
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.LatticeChainForm4D

noncomputable section

/-! ## Part 1. The faces of a cube over a site of `cons4` -/

section Index

variable {L : ℕ} {Ms : Fin 3 → ℕ}

/-- The corner of a cube over a site of `cons4`. -/
lemma cubeShiftSite_consSite4D (t : ZMod L) (x : Site3D Ms) (ε : Fin 4 → Bool) :
    cubeShiftSite (consSite4D t x) ε =
      consSite4D (t + (if ε 0 then 1 else 0))
        (fun b : Fin 3 ↦ x b + (if ε (Fin.succ b) then 1 else 0)) := by
  funext μ
  refine Fin.cases ?_ (fun b ↦ ?_) μ
  · rfl
  · rfl

/-- **CW1.** A face of the cube over a site of `cons4` is a time-like plaquette or a spatial
plaquette, at the time of its corner. -/
lemma cubePlaq_cases (t : ZMod L) (x : Site3D Ms) (ε : Fin 4 → Bool)
    (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) :
    (∃ e : Link3D Ms, pq.1.1 = 0 ∧
      ((cubeShiftSite (consSite4D t x) ε, pq) : Plaquette4D (cons4 L Ms)) =
        plaqSplitEquiv L Ms (Sum.inl (t + (if ε 0 then 1 else 0), e))) ∨
    (∃ q : Plaquette3D Ms, pq.1.1 ≠ 0 ∧
      ((cubeShiftSite (consSite4D t x) ε, pq) : Plaquette4D (cons4 L Ms)) =
        plaqSplitEquiv L Ms (Sum.inr (t + (if ε 0 then 1 else 0), q))) := by
  obtain ⟨z, rfl⟩ := planeSplitEquiv.surjective pq
  rcases z with a | ab
  · refine Or.inl ⟨(fun b : Fin 3 ↦ x b + (if ε (Fin.succ b) then 1 else 0), a), rfl, ?_⟩
    rw [cubeShiftSite_consSite4D]
    rfl
  · refine Or.inr ⟨(fun b : Fin 3 ↦ x b + (if ε (Fin.succ b) then 1 else 0), ab),
      (show Fin.succ ab.1.1 ≠ 0 from Fin.succ_ne_zero _), ?_⟩
    rw [cubeShiftSite_consSite4D]
    rfl

/-- The corner of a cube moves with the time shift. -/
lemma cubeShiftSite_shift0Site {N : Fin 4 → ℕ} (j : ℤ) (σ : Site4D N) (ε : Fin 4 → Bool) :
    cubeShiftSite (shift0Site j σ) ε = shift0Site j (cubeShiftSite σ ε) := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [cubeShiftSite_apply, shift0Site, Function.update_self]
    ring
  · simp only [cubeShiftSite_apply, shift0Site, Function.update_of_ne hμ]

end Index

/-! ## Part 2. The constants -/

/-- The constant of the character of a plaquette of the window. -/
lemma charPlaq_const {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    |β⁻¹| * (β * (2 * (d : ℝ) + 1)) + |-((d : ℝ) + 1)| = 3 * (d : ℝ) + 2 := by
  have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  rw [abs_of_pos (inv_pos.mpr hβ), abs_neg, abs_of_nonneg hd, ← mul_assoc,
    inv_mul_cancel₀ hβ.ne', one_mul]
  ring

/-- The constant of the cube field. -/
lemma cube_const (d : ℕ) :
    (24 * (d : ℝ))⁻¹ * ((24 : ℝ) * (3 * (d : ℝ) + 2)) = (3 * (d : ℝ) + 2) / d := by
  have h24 : (24 : ℝ)⁻¹ * 24 = 1 := by norm_num
  rw [mul_inv, div_eq_mul_inv]
  calc (24 : ℝ)⁻¹ * (d : ℝ)⁻¹ * (24 * (3 * (d : ℝ) + 2))
      = ((24 : ℝ)⁻¹ * 24) * ((3 * (d : ℝ) + 2) * (d : ℝ)⁻¹) := by ring
    _ = (3 * (d : ℝ) + 2) * (d : ℝ)⁻¹ := by rw [h24, one_mul]

/-! ## Part 3. Polynomials of the window -/

section WinPoly

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The character at the unit is the dimension. -/
lemma charPlaq_one_eq {d : ℕ} (R : ContUnitaryRep G d) : charPlaq G R 1 = (d : ℝ) := by
  unfold charPlaq ContUnitaryRep.char
  rw [R.ρ_one, Matrix.trace_one]
  simp

/-- The character of a holonomy is the plaquette variable over `β`, minus `d + 1`. -/
lemma charPlaq_eq_plaqW {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : β ≠ 0)
    {N : Fin 4 → ℕ} (U : Link4D N → G) (p : Plaquette4D N) :
    charPlaq G R (plaquetteHolonomy4D U p) = β⁻¹ * plaqW G R β U p + -((d : ℝ) + 1) := by
  have h : plaqW G R β U p =
      β * ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy4D U p)) := rfl
  rw [h, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  ring

omit [TopologicalSpace G] in
/-- **CW7.** The cube field moves with the time shift. -/
theorem plaqCubeCellField_shift0 {N : Fin 4 → ℕ} (s : G → ℝ) (j : ℤ) (σ : Site4D N)
    (U : Link4D N → G) :
    plaqCubeCellField s (shift0Site j σ) U = plaqCubeCellField s σ (shift0Conf j U) := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [plaquetteHolonomy4D_shift0Conf]
  show s (plaquetteHolonomy4D U (cubeShiftSite (shift0Site j σ) f.1.1, f.1.2)) =
    s (plaquetteHolonomy4D U (shift0Site j (cubeShiftSite σ f.1.1), f.1.2))
  rw [cubeShiftSite_shift0Site]

omit [Group G] [TopologicalSpace G] in
/-- An affine image of a field that moves with the time shift moves with the time shift. -/
lemma aff_shift0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c κ : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (j : ℤ) (σ : Site4D N) (U : Link4D N → G) :
    aff c κ φ (shift0Site j σ) U = aff c κ φ σ (shift0Conf j U) := by
  unfold aff
  rw [hshift]

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}

/-- **CW2.** The character of a spatial plaquette of the window. -/
theorem isWinPoly_charPlaq_slice (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (k₀ : ℕ)
    {w k : ℕ} (hk : k ≤ w) (hwL : w + 1 ≤ L) (q : Plaquette3D Ms) :
    IsWinPoly G R β k₀ w (3 * (d : ℝ) + 2)
      (fun U : Link4D (cons4 L Ms) → G ↦ charPlaq G R (plaquetteHolonomy4D U
        (plaqSplitEquiv L Ms (Sum.inr (((k₀ + k : ℕ) : ZMod L), q))))) := by
  have h3 := ((isWinPoly_slicePlaq (G := G) R β k₀ hk hwL q).smul β⁻¹).add
    (IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL (-((d : ℝ) + 1)))
  have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ charPlaq G R (plaquetteHolonomy4D U
        (plaqSplitEquiv L Ms (Sum.inr (((k₀ + k : ℕ) : ZMod L), q))))) =
      fun U ↦ β⁻¹ * plaqW G R β U
          (plaqSplitEquiv L Ms (Sum.inr (((k₀ + k : ℕ) : ZMod L), q))) + -((d : ℝ) + 1) := by
    funext U
    exact charPlaq_eq_plaqW R hβ.ne' U _
  rw [hfun]
  exact h3.mono (le_of_eq (charPlaq_const hβ d))

/-- **CW2.** The character of a time-like plaquette of the window. -/
theorem isWinPoly_charPlaq_layer (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (k₀ : ℕ)
    {w k : ℕ} (hk : k < w) (hwL : w + 1 ≤ L) (e : Link3D Ms) :
    IsWinPoly G R β k₀ w (3 * (d : ℝ) + 2)
      (fun U : Link4D (cons4 L Ms) → G ↦ charPlaq G R (plaquetteHolonomy4D U
        (plaqSplitEquiv L Ms (Sum.inl (((k₀ + k : ℕ) : ZMod L), e))))) := by
  have h3 := ((isWinPoly_layerPlaq (G := G) R β k₀ hk hwL e).smul β⁻¹).add
    (IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL (-((d : ℝ) + 1)))
  have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ charPlaq G R (plaquetteHolonomy4D U
        (plaqSplitEquiv L Ms (Sum.inl (((k₀ + k : ℕ) : ZMod L), e))))) =
      fun U ↦ β⁻¹ * plaqW G R β U
          (plaqSplitEquiv L Ms (Sum.inl (((k₀ + k : ℕ) : ZMod L), e))) + -((d : ℝ) + 1) := by
    funext U
    exact charPlaq_eq_plaqW R hβ.ne' U _
  rw [hfun]
  exact h3.mono (le_of_eq (charPlaq_const hβ d))

/-- **CW3.** The cube field at a cell of the window. -/
theorem isWinPoly_plaqCube (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (k₀ : ℕ) {w k : ℕ} (hk : k + 1 ≤ w) (hwL : w + 1 ≤ L) (x : Site3D Ms) :
    IsWinPoly G R β k₀ w ((3 * (d : ℝ) + 2) / d)
      (fun U : Link4D (cons4 L Ms) → G ↦
        plaqCubeCellField (charPlaq G R) (consSite4D ((k₀ + k : ℕ) : ZMod L) x) U) := by
  have hface : ∀ f : CubeFace4D, IsWinPoly G R β k₀ w (3 * (d : ℝ) + 2)
      (fun U : Link4D (cons4 L Ms) → G ↦ charPlaq G R (plaquetteHolonomy4D U
        (cubeShiftSite (consSite4D ((k₀ + k : ℕ) : ZMod L) x) f.1.1, f.1.2))) := by
    intro f
    rcases cubePlaq_cases ((k₀ + k : ℕ) : ZMod L) x f.1.1 f.1.2 with ⟨e, h0, hp⟩ | ⟨q, _, hp⟩
    · have hε : f.1.1 0 = false := by
        have h : f.1.1 f.1.2.1.1 = false := f.2.1
        rw [h0] at h
        exact h
      have hne : ¬ f.1.1 0 = true := by
        rw [hε]
        exact Bool.false_ne_true
      rw [hp, ite_eq_right hne, add_zero]
      exact isWinPoly_charPlaq_layer R hβ k₀ (by omega) hwL e
    · by_cases hε : f.1.1 0 = true
      · have e1 : ((k₀ + k : ℕ) : ZMod L) + 1 = ((k₀ + (k + 1) : ℕ) : ZMod L) := by
          push_cast
          ring
        rw [hp, ite_eq_left hε, e1]
        exact isWinPoly_charPlaq_slice R hβ k₀ hk hwL q
      · rw [hp, ite_eq_right hε, add_zero]
        exact isWinPoly_charPlaq_slice R hβ k₀ (by omega) hwL q
  have hsum := IsWinPoly.sum (G := G) R β k₀ w hwL (Finset.univ : Finset CubeFace4D)
    (fun _ ↦ 3 * (d : ℝ) + 2)
    (fun f (U : Link4D (cons4 L Ms) → G) ↦ charPlaq G R (plaquetteHolonomy4D U
      (cubeShiftSite (consSite4D ((k₀ + k : ℕ) : ZMod L) x) f.1.1, f.1.2)))
    (fun f _ ↦ hface f)
  have hsm := hsum.smul (24 * charPlaq G R 1)⁻¹
  have hfun : (fun U : Link4D (cons4 L Ms) → G ↦
      plaqCubeCellField (charPlaq G R) (consSite4D ((k₀ + k : ℕ) : ZMod L) x) U) =
      fun U ↦ (24 * charPlaq G R 1)⁻¹ * ∑ f : CubeFace4D, charPlaq G R (plaquetteHolonomy4D U
        (cubeShiftSite (consSite4D ((k₀ + k : ℕ) : ZMod L) x) f.1.1, f.1.2)) := by
    funext U
    unfold plaqCubeCellField
    rw [div_eq_inv_mul]
  rw [hfun]
  refine hsm.mono (le_of_eq ?_)
  have h24 : (0 : ℝ) ≤ (24 * (d : ℝ))⁻¹ := by positivity
  have hns : (24 : ℕ) • (3 * (d : ℝ) + 2) = (24 : ℝ) * (3 * (d : ℝ) + 2) := by
    rw [nsmul_eq_mul]
    norm_num
  rw [charPlaq_one_eq, abs_of_nonneg h24, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
    hns]
  exact cube_const d

/-- **CW4.** The smeared field of an affine image of the cube field, at a test function whose
cells are in the window. -/
theorem isWinPoly_smeared_aff (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (k₀ : ℕ) {w : ℕ}
    (hwL : w + 1 ≤ L) (a c κ : ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (hwin : ∀ σ : Site4D (cons4 L Ms), cellCoeffR (cons4 L Ms) a f σ ≠ 0 →
      ∃ k : ℕ, k + 1 ≤ w ∧ σ 0 = ((k₀ + k : ℕ) : ZMod L))
    {A : ℝ} (hA : ∑ σ : Site4D (cons4 L Ms), |cellCoeffR (cons4 L Ms) a f σ| ≤ A) :
    IsWinPoly G R β k₀ w (A * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))
      (fun U : Link4D (cons4 L Ms) → G ↦
        smeared (cons4 L Ms) a (aff c κ (plaqCubeCellField (charPlaq G R))) f U) := by
  have hK : 0 ≤ |c| * ((3 * (d : ℝ) + 2) / d + |κ|) :=
    mul_nonneg (abs_nonneg c) (add_nonneg (by positivity) (abs_nonneg κ))
  have hsite : ∀ σ : Site4D (cons4 L Ms),
      IsWinPoly G R β k₀ w
        (|cellCoeffR (cons4 L Ms) a f σ| * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))
        (fun U : Link4D (cons4 L Ms) → G ↦ cellCoeffR (cons4 L Ms) a f σ *
          aff c κ (plaqCubeCellField (charPlaq G R)) σ U) := by
    intro σ
    by_cases h0 : cellCoeffR (cons4 L Ms) a f σ = 0
    · have hz := IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL 0
      have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ cellCoeffR (cons4 L Ms) a f σ *
          aff c κ (plaqCubeCellField (charPlaq G R)) σ U) = fun _ ↦ 0 := by
        funext U
        rw [h0, zero_mul]
      rw [hfun]
      refine hz.mono ?_
      rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) hK
    · obtain ⟨k, hk, hσ⟩ := hwin σ h0
      have hσ' : σ = consSite4D ((k₀ + k : ℕ) : ZMod L) (Fin.tail σ) :=
        (consSite4D_self_tail σ).symm.trans
          (congrArg (fun t : ZMod L ↦ consSite4D t (Fin.tail σ)) hσ)
      have hcube := isWinPoly_plaqCube (G := G) R hβ k₀ hk hwL (Fin.tail σ)
      rw [← hσ'] at hcube
      have h1 := ((hcube.add
        (IsWinPoly.const (G := G) (L := L) (Ms := Ms) R β k₀ w hwL (-κ))).smul c).smul
          (cellCoeffR (cons4 L Ms) a f σ)
      have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ cellCoeffR (cons4 L Ms) a f σ *
          aff c κ (plaqCubeCellField (charPlaq G R)) σ U) =
          fun U ↦ cellCoeffR (cons4 L Ms) a f σ *
            (c * (plaqCubeCellField (charPlaq G R) σ U + -κ)) := by
        funext U
        unfold aff
        rw [sub_eq_add_neg]
      rw [hfun]
      refine h1.mono (le_of_eq ?_)
      rw [abs_neg]
  have hsum := IsWinPoly.sum (G := G) R β k₀ w hwL
    (Finset.univ : Finset (Site4D (cons4 L Ms)))
    (fun σ ↦ |cellCoeffR (cons4 L Ms) a f σ| * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))
    (fun σ (U : Link4D (cons4 L Ms) → G) ↦ cellCoeffR (cons4 L Ms) a f σ *
      aff c κ (plaqCubeCellField (charPlaq G R)) σ U)
    (fun σ _ ↦ hsite σ)
  refine hsum.mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hA hK

/-- **CW5.** The monomial of a chain whose cells are in the window. -/
theorem isWinPoly_chainMono (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (k₀ : ℕ) {w : ℕ}
    (hwL : w + 1 ≤ L) (a c κ : ℝ) (P : PChain)
    (hwin : ∀ (i : Fin P.r) (σ : Site4D (cons4 L Ms)),
      cellCoeffR (cons4 L Ms) a (P.f i) σ ≠ 0 →
        ∃ k : ℕ, k + 1 ≤ w ∧ σ 0 = ((k₀ + k : ℕ) : ZMod L)) :
    IsWinPoly G R β k₀ w
      (∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) *
        (|c| * ((3 * (d : ℝ) + 2) / d + |κ|))))
      (chainMono (cons4 L Ms) a (aff c κ (plaqCubeCellField (charPlaq G R))) P) :=
  IsWinPoly.prod hβ.le hwL P.r
    (fun i ↦ (∫ v : Spacetime4, ‖P.f i v‖) * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))
    (fun i (U : Link4D (cons4 L Ms) → G) ↦
      smeared (cons4 L Ms) a (aff c κ (plaqCubeCellField (charPlaq G R))) (P.f i) U)
    (fun i ↦ isWinPoly_smeared_aff R hβ k₀ hwL a c κ (P.f i) (hwin i)
      (sum_abs_cellCoeffR_le (cons4 L Ms) a (P.f i)))

/-- **CW5.** The polynomial of a combination of chains whose cells are in the window. -/
theorem isWinPoly_chainPoly (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (k₀ : ℕ) {w : ℕ}
    (hwL : w + 1 ≤ L) (a c κ : ℝ) (x : PChain →₀ ℝ)
    (hwin : ∀ P ∈ x.support, ∀ (i : Fin P.r) (σ : Site4D (cons4 L Ms)),
      cellCoeffR (cons4 L Ms) a (P.f i) σ ≠ 0 →
        ∃ k : ℕ, k + 1 ≤ w ∧ σ 0 = ((k₀ + k : ℕ) : ZMod L)) :
    IsWinPoly G R β k₀ w
      (∑ P ∈ x.support, |x P| * ∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) *
        (|c| * ((3 * (d : ℝ) + 2) / d + |κ|))))
      (chainPoly (cons4 L Ms) a (aff c κ (plaqCubeCellField (charPlaq G R))) x) :=
  IsWinPoly.sum (G := G) R β k₀ w hwL x.support
    (fun P ↦ |x P| * ∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) *
      (|c| * ((3 * (d : ℝ) + 2) / d + |κ|))))
    (fun P (U : Link4D (cons4 L Ms) → G) ↦ x P *
      chainMono (cons4 L Ms) a (aff c κ (plaqCubeCellField (charPlaq G R))) P U)
    (fun P hP ↦ (isWinPoly_chainMono R hβ k₀ hwL a c κ P (hwin P hP)).smul (x P))

omit [NeZero L] [∀ a, NeZero (Ms a)] in
/-- **CW6.** The times of the cells of a test function supported in `t₁ ≤ v₀`, `|v| ≤ R₁`. -/
theorem cellCoeffR_window {a : ℝ} (ha : 0 < a) {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    {f : SchwartzMap Spacetime4 ℂ}
    (hbdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R₁ ^ 2)
    (hpos : ∀ v : Spacetime4, f v ≠ 0 → t₁ ≤ v 0)
    {k₀ k₁ : ℕ} (hlow : (k₀ : ℝ) * a ≤ t₁) (hhigh : R₁ < ((k₁ : ℝ) + 1) * a)
    (σ : Site4D (cons4 L Ms)) (hσ : cellCoeffR (cons4 L Ms) a f σ ≠ 0) :
    ∃ k : ℕ, k₀ + k ≤ k₁ ∧ σ 0 = ((k₀ + k : ℕ) : ZMod L) := by
  have hne : cellCoeff (cons4 L Ms) a f σ ≠ 0 := by
    intro h0
    apply hσ
    unfold cellCoeffR
    rw [h0, Complex.zero_re]
  have hcast : ((k₀ + k₁ + 1 : ℕ) : ℝ) * a = (k₀ : ℝ) * a + ((k₁ : ℝ) + 1) * a := by
    push_cast
    ring
  have hhigh' : R₁ + (k₀ : ℝ) * a < ((k₀ + k₁ + 1 : ℕ) : ℝ) * a := by
    rw [hcast]
    linarith
  obtain ⟨kk, hk1, hk2, hk⟩ := cellCoeff_ne_zero_time ha hbdd hR₁ hpos hlow hhigh' hne
  obtain ⟨k, hkk⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ kk - (k₀ : ℤ) by omega)
  have hkk' : kk = ((k₀ + k : ℕ) : ℤ) := by omega
  refine ⟨k, by omega, ?_⟩
  rw [hk, hkk']
  exact Int.cast_natCast (k₀ + k)

end WinPoly

end

end Aperanton.CubeFieldWindow4D
