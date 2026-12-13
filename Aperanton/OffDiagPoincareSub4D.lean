/-
  Aperanton/OffDiagPoincareSub4D.lean -- THE SUBGROUP OF THE POINCARE GROUP THAT FIXES THE TIME
  AXIS, IN THE TARGET'S OWN SHAPES, WITH A LIVE CONTROL INSIDE `SO(3)`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, 43.2
  (staked alone, `3dae763f95`), rows T4, T5, T6.

  What is proved.
   T4  `halfTurn`, `halfTurnSO`: the half turn about the third axis of the space, in `SO(3)`;
       `sym_spaceRotInv_flip`, `sym_norm_sq_flip`, `sym_halfTurn_moves`: the half sum of the
       waves is invariant under it and at `κ = 1` it moves a vector.
   T5  `upcSub`, `PoincareSubLaws`, `offDiag_poincareSubLaws`: with
       `Upc ⟨a, blockSO3Lorentz R⟩ = osRealTime(-a₀)·V(a_space)·R(R)` the statements of the
       target's `hU_one`, `hU_mul`, `hU_vacuum`, `hU_unitary`, `hU_trans_cont`, at the elements of
       `PoincareProper4D` whose `Λ` is a rotation of the space.
   T6  `carrier_cube_target_ball`: on A3's hypotheses, the term `osSeparableHilbert hS` by name,
       its vacuum of norm `1` in it, and the laws of T5.

  NOT proved: any boost; so `U_poincare` is not supplied.  The three hypotheses of A3 on the
  lattice.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeSign4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D

noncomputable section

/-- The rotation group of the space. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## T4. A live control inside `SO(3)` -/

section Flip

variable {M : O3}

lemma waveKernel_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1) (κ : ℝ) (n : ℕ)
    (x : SpacetimeN n) :
    waveKernel (-κ) n (o4EquivN n (spaceO4 M) x) = waveKernel κ n x := by
  unfold waveKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hT : TimeOrdered σ (o4EquivN n (spaceO4 M) x) ↔ TimeOrdered σ x := by
      unfold TimeOrdered
      refine forall_congr' fun l ↦ forall_congr' fun l' ↦ imp_congr_right fun _ ↦ ?_
      show o4Equiv4 (spaceO4 M) (x (σ l)) 0 < o4Equiv4 (spaceO4 M) (x (σ l')) 0 ↔ _
      rw [rotVec_zero, rotVec_zero]
    have hph : -κ * (∑ l : Fin n, sg l * (o4EquivN n (spaceO4 M) x) (σ l) 1) =
        κ * ∑ l : Fin n, sg l * x (σ l) 1 := by
      have hs : (∑ l : Fin n, sg l * (o4EquivN n (spaceO4 M) x) (σ l) 1) =
          -(∑ l : Fin n, sg l * x (σ l) 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        show sg l * o4Equiv4 (spaceO4 M) (x (σ l)) 1 = -(sg l * x (σ l) 1)
        rw [hc]
        ring
      rw [hs]
      ring
    by_cases ht : TimeOrdered σ x
    · rw [ite_eq_left (hT.mpr ht), ite_eq_left ht, hph]
    · rw [ite_eq_right (fun h ↦ ht (hT.mp h)), ite_eq_right ht]
  · rw [ite_eq_right hn, ite_eq_right hn]

theorem waveS_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1) (κ : ℝ) (n : ℕ)
    (F : OffDiagSchwartzSubmodule n) :
    waveS κ n (offDiagO4N n (spaceO4 M) F) = waveS (-κ) n F := by
  rw [waveS_apply, waveS_apply]
  refine Eq.trans ?_ (MeasurePreserving.integral_comp'
    (f := (o4EquivN n (spaceO4 M)).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN n (spaceO4 M))
    (fun y : SpacetimeN n ↦ F.1 y * waveKernel (-κ) n y))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F.1 (o4EquivN n (spaceO4 M) x) * waveKernel κ n x =
    F.1 (o4EquivN n (spaceO4 M) x) * waveKernel (-κ) n (o4EquivN n (spaceO4 M) x)
  rw [waveKernel_flip hc]

/-- **THE HALF SUM OF THE WAVES IS INVARIANT UNDER EVERY ELEMENT OF `O(3)` THAT CHANGES THE SIGN OF
THE FIRST COORDINATE OF THE SPACE.** -/
theorem sym_spaceRotInv_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1) (κ : ℝ) :
    SpaceRotInv (symS κ) M := by
  intro n F
  show (1 / 2 : ℂ) * (waveS κ n (offDiagO4N n (spaceO4 M) F) +
      waveS (-κ) n (offDiagO4N n (spaceO4 M) F)) =
    (1 / 2 : ℂ) * (waveS κ n F + waveS (-κ) n F)
  rw [waveS_flip hc, waveS_flip hc, neg_neg, add_comm]

lemma cInt_rotFn_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1) (hM : M⁻¹ = M)
    (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) : cInt c (rotFn M f) = cInt (-c) f := by
  unfold cInt
  refine Eq.trans ?_ (MeasurePreserving.integral_comp'
    (f := (o4Equiv4 (spaceO4 M⁻¹)).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4Equiv4 (spaceO4 M⁻¹))
    (fun w : Spacetime4 ↦ f w * ph (-c * w 1)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (o4Equiv4 (spaceO4 M⁻¹) v) * ph (c * v 1) =
    f (o4Equiv4 (spaceO4 M⁻¹) v) * ph (-c * o4Equiv4 (spaceO4 M⁻¹) v 1)
  have e : -c * o4Equiv4 (spaceO4 M⁻¹) v 1 = c * v 1 := by
    rw [hM, hc]
    ring
  rw [e]

lemma waveA_rot_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1) (hM : M⁻¹ = M)
    (κ : ℝ) (P : PChain) : waveA κ (P.rot M).toChain = waveA (-κ) P.toChain := by
  show (∏ i : Fin P.r, cInt (sg P.r * sg i * κ) (rotFn M (P.f i))) =
    ∏ i : Fin P.r, cInt (sg P.r * sg i * -κ) (P.f i)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cInt_rotFn_flip hc hM]
  have e : -(sg P.r * sg i * κ) = sg P.r * sg i * -κ := by ring
  rw [e]

/-- **THE SQUARED DISTANCE MOVED**: `‖R[P] − [P]‖² = 4·(Im a_κ(P))²`, for every element of `O(3)`
of order two that changes the sign of the first coordinate of the space. -/
theorem sym_norm_sq_flip (hc : ∀ v : Spacetime4, o4Equiv4 (spaceO4 M) v 1 = -v 1)
    (hM : M⁻¹ = M) (κ : ℝ) (P : PChain) :
    ‖osEmbed (osDataOfOffDiag (sym_osHyp κ)) (Finsupp.single (P.rot M) 1) -
        osEmbed (osDataOfOffDiag (sym_osHyp κ)) (Finsupp.single P 1)‖ ^ 2 =
      4 * (waveA κ P.toChain).im ^ 2 := by
  rw [norm_sq_vec_sub (sym_osHyp κ)]
  have hE : Even (P.r + P.r) := ⟨P.r, rfl⟩
  have hA' : waveA κ (P.rot M).toChain = (starRingEnd ℂ) (waveA κ P.toChain) := by
    rw [waveA_rot_flip hc hM, waveA_neg_conj]
  have hB : waveA (-κ) P.toChain = (starRingEnd ℂ) (waveA κ P.toChain) := waveA_neg_conj κ P
  have hB' : waveA (-κ) (P.rot M).toChain = waveA κ P.toChain := by
    rw [waveA_rot_flip hc hM, neg_neg]
  have E11 : pairVal (symS κ) (P.rot M) (P.rot M) =
      (1 / 2 : ℂ) * (waveA κ P.toChain * (starRingEnd ℂ) (waveA κ P.toChain) +
        (starRingEnd ℂ) (waveA κ P.toChain) * waveA κ P.toChain) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P.rot M) (Q := P.rot M) hE,
      wave_pairVal_even (-κ) (P := P.rot M) (Q := P.rot M) hE, hA', hB', Complex.conj_conj]
  have E12 : pairVal (symS κ) (P.rot M) P =
      (1 / 2 : ℂ) * (waveA κ P.toChain * waveA κ P.toChain +
        (starRingEnd ℂ) (waveA κ P.toChain) * (starRingEnd ℂ) (waveA κ P.toChain)) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P.rot M) (Q := P) hE,
      wave_pairVal_even (-κ) (P := P.rot M) (Q := P) hE, hA', hB', hB, Complex.conj_conj]
  have E21 : pairVal (symS κ) P (P.rot M) =
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (waveA κ P.toChain) * (starRingEnd ℂ) (waveA κ P.toChain) +
        waveA κ P.toChain * waveA κ P.toChain) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P) (Q := P.rot M) hE,
      wave_pairVal_even (-κ) (P := P) (Q := P.rot M) hE, hA', hB', hB, Complex.conj_conj]
  have E22 : pairVal (symS κ) P P =
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (waveA κ P.toChain) * waveA κ P.toChain +
        waveA κ P.toChain * (starRingEnd ℂ) (waveA κ P.toChain)) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P) (Q := P) hE,
      wave_pairVal_even (-κ) (P := P) (Q := P) hE, hB, Complex.conj_conj]
  rw [E11, E12, E21, E22]
  exact four_term_re (waveA κ P.toChain)

end Flip

/-- The matrix of the half turn about the third axis of the space. -/
def halfTurnMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else -1)

lemma halfTurnMat_mul_self : halfTurnMat * halfTurnMat = 1 := by
  unfold halfTurnMat
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 ↦ (if i = 2 then (1 : ℝ) else -1) * (if i = 2 then (1 : ℝ) else -1)) =
      fun _ ↦ 1 := by
    funext i
    by_cases hi : i = 2 <;> simp [hi]
  rw [h, Matrix.diagonal_one]

lemma halfTurnMat_transpose : halfTurnMat.transpose = halfTurnMat := by
  unfold halfTurnMat
  rw [Matrix.diagonal_transpose]

lemma halfTurnMat_det : halfTurnMat.det = 1 := by
  unfold halfTurnMat
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- **THE HALF TURN ABOUT THE THIRD AXIS OF THE SPACE**, as an element of `O(3)`. -/
def halfTurn : O3 :=
  ⟨halfTurnMat, by
    rw [Matrix.mem_orthogonalGroup_iff, halfTurnMat_transpose, halfTurnMat_mul_self]⟩

/-- **T4: THE HALF TURN IS A ROTATION**: it is in `SO(3)`. -/
def halfTurnSO : SO3 :=
  ⟨halfTurnMat, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨halfTurn.2, halfTurnMat_det⟩⟩

theorem halfTurn_det : halfTurn.1.det = 1 := halfTurnMat_det

theorem halfTurn_mul_self : halfTurn * halfTurn = 1 := Subtype.ext halfTurnMat_mul_self

theorem halfTurn_inv : halfTurn⁻¹ = halfTurn := inv_eq_of_mul_eq_one_right halfTurn_mul_self

/-- The half turn changes the sign of the first coordinate of the space. -/
lemma halfTurn_coord_one (v : Spacetime4) : o4Equiv4 (spaceO4 halfTurn) v 1 = -v 1 := by
  have h := rotVec_succ halfTurn v 0
  have e : (∑ j : Fin 3, halfTurn.1 0 j * v j.succ) = -v 1 := by
    show (∑ j : Fin 3, halfTurnMat 0 j * v j.succ) = -v 1
    simp [halfTurnMat, Matrix.diagonal_apply, Fin.sum_univ_succ]
  rw [e] at h
  exact h

theorem sym_spaceRotInv_halfTurn (κ : ℝ) : SpaceRotInv (symS κ) halfTurn :=
  sym_spaceRotInv_flip halfTurn_coord_one κ

theorem sym_spaceRotInv_halfTurn_inv (κ : ℝ) : SpaceRotInv (symS κ) halfTurn⁻¹ := by
  rw [halfTurn_inv]
  exact sym_spaceRotInv_halfTurn κ

/-- **T4 (page 43.2): A ROTATION OF THE SPACE MOVES A VECTOR.**  On the space of the half sum of
the waves at `κ = 1`, the half turn about the third axis (an element of `SO(3)`) carries the
vector of the translated witness to a different vector. -/
theorem sym_halfTurn_moves :
    rotOp (sym_osHyp 1) halfTurn (sym_spaceRotInv_halfTurn_inv 1)
        (osEmbed (osDataOfOffDiag (sym_osHyp 1)) (Finsupp.single rotWitness 1)) ≠
      osEmbed (osDataOfOffDiag (sym_osHyp 1)) (Finsupp.single rotWitness 1) := by
  intro h
  rw [rotOp_embed, rotLin_apply, Finsupp.mapDomain_single] at h
  have hn := sym_norm_sq_flip halfTurn_coord_one halfTurn_inv 1 rotWitness
  rw [h, sub_self, norm_zero] at hn
  have hpos : 0 < 4 * (waveA 1 rotWitness.toChain).im ^ 2 := by
    have := pow_pos (abs_pos.mpr waveA_rotWitness_im_ne_zero) 2
    rw [sq_abs] at this
    linarith
  rw [← hn] at hpos
  norm_num at hpos

/-! ## T5. The laws in the target's shapes -/

/-- A rotation of the space as an element of `O(3)`. -/
def so3ToO3 (R : SO3) : O3 := ⟨R.1, R.2.1⟩

lemma so3ToO3_one : so3ToO3 1 = 1 := rfl

lemma so3ToO3_mul (R₁ R₂ : SO3) : so3ToO3 (R₁ * R₂) = so3ToO3 R₁ * so3ToO3 R₂ := rfl

lemma spacePart_zero : spacePart 0 = 0 := rfl

lemma continuous_spacePart : Continuous spacePart :=
  continuous_pi fun k ↦ continuous_apply k.succ

/-- The time coordinate of `a + (1 ⊕ M) a'`. -/
lemma add_block_time (M : O3) (a a' : Spacetime4) :
    (a + Matrix.mulVec (blockSO3Mat M.1) a') 0 = a 0 + a' 0 := by
  show a 0 + o4Equiv4 (spaceO4 M) a' 0 = a 0 + a' 0
  rw [rotVec_zero]

/-- The part in the space of `a + (1 ⊕ M) a'`. -/
lemma add_block_space (M : O3) (a a' : Spacetime4) :
    spacePart (a + Matrix.mulVec (blockSO3Mat M.1) a') =
      spacePart a + Matrix.mulVec M.1 (spacePart a') := by
  funext k
  show a k.succ + o4Equiv4 (spaceO4 M) a' k.succ = a k.succ + Matrix.mulVec M.1 (spacePart a') k
  rw [rotVec_succ]
  rfl

section Laws

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- **THE CANDIDATE FOR `U_poincare` AT AN ELEMENT WHOSE `Λ` IS A ROTATION OF THE SPACE**:
`osRealTime(-a₀)·V(a_space)·R(R)`.  The sign of the time is the one the target's spectral fields
admit (module `OffDiagTimeSign4D`). -/
def upcSub (hrot : ∀ M : O3, SpaceRotInv S M) (a : Spacetime4) (R : SO3) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  osE3 hS hrot (-(a 0)) (spacePart a) (so3ToO3 R)

/-- **THE STATEMENTS OF THE TARGET'S `hU_one`, `hU_mul`, `hU_vacuum`, `hU_unitary`,
`hU_trans_cont`, AT THE ELEMENTS OF `PoincareProper4D` WHOSE `Λ` IS A ROTATION OF THE SPACE.** -/
structure PoincareSubLaws (U : Spacetime4 → SO3 →
    (OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS))) : Prop where
  one : U (1 : PoincareProper4D).a 1 = ContinuousLinearMap.id ℂ (OSHilbertC (osDataOfOffDiag hS))
  mul : ∀ (g₁ g₂ : PoincareProper4D) (R₁ R₂ : SO3),
    g₁.Λ = blockSO3Lorentz R₁ → g₂.Λ = blockSO3Lorentz R₂ →
      (g₁ * g₂).Λ = blockSO3Lorentz (R₁ * R₂) ∧
        U (g₁ * g₂).a (R₁ * R₂) = (U g₁.a R₁).comp (U g₂.a R₂)
  vacuum : ∀ (a : Spacetime4) (R : SO3),
    U a R (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS)
  unitary : ∀ (a : Spacetime4) (R : SO3) (φ ψ : OSHilbertC (osDataOfOffDiag hS)),
    inner ℂ (U a R φ) (U a R ψ) = inner ℂ φ ψ
  trans_cont : ∀ ψ : OSHilbertC (osDataOfOffDiag hS), Continuous fun a : Spacetime4 ↦ U a 1 ψ

/-- **T5 (page 43.2): THE LAWS HOLD**, for a family with the four properties that is invariant
under the rotations of the space. -/
theorem offDiag_poincareSubLaws (hrot : ∀ M : O3, SpaceRotInv S M) :
    PoincareSubLaws hS (upcSub hS hrot) := by
  have hE := offDiag_e3Laws hS hrot
  have hL := offDiag_spaceTimeLaws hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show osE3 hS hrot (-((0 : Spacetime4) 0)) (spacePart 0) (so3ToO3 1) = 1
    have e : -((0 : Spacetime4) 0) = 0 := by simp
    rw [e, spacePart_zero, so3ToO3_one, hE.one]
  · intro g₁ g₂ R₁ R₂ h₁ h₂
    refine ⟨?_, ?_⟩
    · show g₁.Λ * g₂.Λ = blockSO3Lorentz (R₁ * R₂)
      rw [h₁, h₂, blockSO3Lorentz_mul]
    · have ha : (g₁ * g₂).a = g₁.a + Matrix.mulVec (blockSO3Mat (so3ToO3 R₁).1) g₂.a := by
        show g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a = _
        rw [h₁]
        rfl
      unfold upcSub
      rw [ha, add_block_time, add_block_space, so3ToO3_mul, neg_add]
      exact (hE.mul _ _ _ _ _ _).symm
  · intro a R
    exact hE.vacuum _ _ _
  · intro a R φ ψ
    exact (LinearMap.norm_map_iff_inner_map_map (upcSub hS hrot a R)).mp
      (fun x ↦ hE.norm _ _ _ x) φ ψ
  · intro ψ
    have hc := hL.cont ψ
    have hmap : Continuous fun a : Spacetime4 ↦ ((-(a 0), spacePart a) : ℝ × (Fin 3 → ℝ)) :=
      (continuous_apply 0).neg.prodMk continuous_spacePart
    have h := hc.comp hmap
    refine h.congr fun a ↦ ?_
    show osST (osDataOfOffDiag hS) (spaceOp hS) (-(a 0)) (spacePart a) ψ =
      osE3 hS hrot (-(a 0)) (spacePart a) (so3ToO3 1) ψ
    rw [so3ToO3_one, hE.trans]

end Laws

/-! ## T6. On the hypotheses of A3, with the terms named -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **T6 (page 43.2): THE TARGET'S `H`, `Ω` AND THE SUBGROUP OF `U_poincare` THAT FIXES THE TIME
AXIS, ON A3'S LIMIT, WITH THE TERMS NAMED.**  On the hypotheses of A3 and nothing more, on A3's one
subsequence: in the bundled space `osSeparableHilbert hS` the vacuum has the norm `1`, and
`upcSub hS hrot` has the laws of `PoincareSubLaws` (the statements of `hU_one`, `hU_mul`,
`hU_vacuum`, `hU_unitary`, `hU_trans_cont` at the elements whose `Λ` is a rotation of the space).
No boost.  None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_target_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          ‖(osVacuumC (osDataOfOffDiag hS) : (osSeparableHilbert hS).carrier)‖ = 1 ∧
          (∃ hrot : ∀ M : O3, SpaceRotInv S M, PoincareSubLaws hS (upcSub hS hrot)) ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  have hrotS : ∀ M : O3, SpaceRotInv S M := fun M ↦ spaceRotInv_of_o4 hEuc.2.2.2.2.1 M
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, norm_osVacuumC (osDataOfOffDiag hS),
    ⟨hrotS, offDiag_poincareSubLaws hS hrotS⟩, hψ⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.sym_spaceRotInv_flip
#print axioms Aperanton.OffDiagOSDatum.sym_norm_sq_flip
#print axioms Aperanton.OffDiagOSDatum.halfTurn_det
#print axioms Aperanton.OffDiagOSDatum.sym_halfTurn_moves
#print axioms Aperanton.OffDiagOSDatum.offDiag_poincareSubLaws
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_target_ball
