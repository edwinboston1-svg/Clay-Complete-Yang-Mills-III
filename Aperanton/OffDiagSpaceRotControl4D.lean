/-
  Aperanton/OffDiagSpaceRotControl4D.lean -- THE LIVE SIDE OF THE ROTATIONS OF THE SPACE: A FAMILY
  WITH THE FOUR PROPERTIES, INVARIANT UNDER A REFLECTION OF THE SPACE, ON WHOSE SPACE THAT
  REFLECTION MOVES A VECTOR.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 43
  (staked alone, `fe48e93af0`), row Y⁵.

  The family is the half sum of the sign with the phase `e^{iκx¹}` and the sign with the phase
  `e^{-iκx¹}` (module `OffDiagWaveControl4D`).  The reflection `x¹ ↦ -x¹` of the first axis of the
  space exchanges the two, so the half sum is invariant; on its space the reflection is an
  operator (`rotOp`, module `OffDiagSpaceRot4D`), and at `κ = 1` it moves the vector of a
  translate of the witness.

  What is proved.
   `osHyp_half_add`: the half sum of two families with the four properties has them.
   `refl1`, `refl1_mul_self`, `refl1_coord_one`: the reflection of the first axis, in `O(3)`.
   `waveS_refl1`: it carries the wave at `κ` to the wave at `-κ`.
   `symS`, `sym_osHyp`, `sym_spaceRotInv`: the half sum, its four properties, its invariance.
   `sym_norm_sq_rot`: `‖R[P] − [P]‖² = 4·(Im a_κ(P))²`.
   `sym_rot_moves`, `sym_control` (Y⁵): at `κ = 1` the reflection moves a vector.

  NOT proved: anything about a boost.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSpaceRot4D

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

/-! ## The half sum of two families -/

/-- **THE HALF SUM OF TWO FAMILIES WITH THE FOUR PROPERTIES HAS THE FOUR PROPERTIES.** -/
theorem osHyp_half_add {S₁ S₂ : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (h₁ : OffDiagOSHyp S₁) (h₂ : OffDiagOSHyp S₂) :
    OffDiagOSHyp (fun n ↦ (1 / 2 : ℂ) • (S₁ n + S₂ n)) where
  zero F := by
    show (1 / 2 : ℂ) * (S₁ 0 F + S₂ 0 F) = F.1 0
    rw [h₁.zero, h₂.zero]
    ring
  shift n a F := by
    show (1 / 2 : ℂ) * (S₁ n (offDiagShiftN n a F) + S₂ n (offDiagShiftN n a F)) =
      (1 / 2 : ℂ) * (S₁ n F + S₂ n F)
    rw [h₁.shift, h₂.shift]
  l1 n δ hδ := by
    obtain ⟨B₁, hB₁, hb₁⟩ := h₁.l1 n hδ
    obtain ⟨B₂, hB₂, hb₂⟩ := h₂.l1 n hδ
    refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun F hF ↦ ?_⟩
    show ‖(1 / 2 : ℂ) * (S₁ n F + S₂ n F)‖ ≤ (B₁ + B₂) * ∫ x : SpacetimeN n, ‖F.1 x‖
    have h1 := hb₁ F hF
    have h2 := hb₂ F hF
    have hI : 0 ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_nonneg fun x ↦ norm_nonneg _
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, hhalf]
    have h3 := norm_add_le (S₁ n F) (S₂ n F)
    have h4 := norm_nonneg (S₁ n F + S₂ n F)
    have h5 := norm_nonneg (S₁ n F)
    have h6 := norm_nonneg (S₂ n F)
    nlinarith
  pos {M} C α := by
    have p₁ := h₁.pos C α
    have p₂ := h₂.pos C α
    have e : ∀ p q : Fin M,
        (star (α p) * α q *
            ((1 / 2 : ℂ) • (S₁ ((C p).r + (C q).r) + S₂ ((C p).r + (C q).r)))
              (timeOrderedOSPairOffDiag (C p) (C q))).re =
          (1 / 2 : ℝ) * ((star (α p) * α q *
              S₁ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re +
            (star (α p) * α q *
              S₂ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re) := by
      intro p q
      have h : star (α p) * α q *
            ((1 / 2 : ℂ) • (S₁ ((C p).r + (C q).r) + S₂ ((C p).r + (C q).r)))
              (timeOrderedOSPairOffDiag (C p) (C q)) =
          ((1 / 2 : ℝ) : ℂ) * (star (α p) * α q *
              S₁ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)) +
            star (α p) * α q *
              S₂ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))) := by
        show star (α p) * α q *
            ((1 / 2 : ℂ) * (S₁ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)) +
              S₂ ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)))) = _
        push_cast
        ring
      rw [h, Complex.re_ofReal_mul, Complex.add_re]
    show 0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        ((1 / 2 : ℂ) • (S₁ ((C p).r + (C q).r) + S₂ ((C p).r + (C q).r)))
          (timeOrderedOSPairOffDiag (C p) (C q))).re
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h3 := add_nonneg p₁ p₂
    linarith

/-! ## The reflection of the first axis of the space -/

/-- The matrix of the reflection of the first axis of the space. -/
def refl1Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (-1 : ℝ) else 1)

lemma refl1Mat_mul_self : refl1Mat * refl1Mat = 1 := by
  unfold refl1Mat
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 ↦ (if i = 0 then (-1 : ℝ) else 1) * (if i = 0 then (-1 : ℝ) else 1)) =
      fun _ ↦ 1 := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [h, Matrix.diagonal_one]

lemma refl1Mat_transpose : refl1Mat.transpose = refl1Mat := by
  unfold refl1Mat
  rw [Matrix.diagonal_transpose]

/-- **THE REFLECTION OF THE FIRST AXIS OF THE SPACE**, an element of `O(3)`. -/
def refl1 : O3 :=
  ⟨refl1Mat, by rw [Matrix.mem_orthogonalGroup_iff, refl1Mat_transpose, refl1Mat_mul_self]⟩

theorem refl1_mul_self : refl1 * refl1 = 1 := Subtype.ext refl1Mat_mul_self

theorem refl1_inv : refl1⁻¹ = refl1 := inv_eq_of_mul_eq_one_right refl1_mul_self

/-- The reflection changes the sign of the first coordinate of the space. -/
lemma refl1_coord_one (v : Spacetime4) : o4Equiv4 (spaceO4 refl1) v 1 = -v 1 := by
  have h := rotVec_succ refl1 v 0
  have e : (∑ j : Fin 3, refl1.1 0 j * v j.succ) = -v 1 := by
    show (∑ j : Fin 3, refl1Mat 0 j * v j.succ) = -v 1
    simp [refl1Mat, Matrix.diagonal_apply, Fin.sum_univ_succ]
  rw [e] at h
  exact h

/-! ## The wave under the reflection -/

lemma waveKernel_refl1 (κ : ℝ) (n : ℕ) (x : SpacetimeN n) :
    waveKernel (-κ) n (o4EquivN n (spaceO4 refl1) x) = waveKernel κ n x := by
  unfold waveKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hT : TimeOrdered σ (o4EquivN n (spaceO4 refl1) x) ↔ TimeOrdered σ x := by
      unfold TimeOrdered
      refine forall_congr' fun l ↦ forall_congr' fun l' ↦ imp_congr_right fun _ ↦ ?_
      show o4Equiv4 (spaceO4 refl1) (x (σ l)) 0 < o4Equiv4 (spaceO4 refl1) (x (σ l')) 0 ↔ _
      rw [rotVec_zero, rotVec_zero]
    have hph : -κ * (∑ l : Fin n, sg l * (o4EquivN n (spaceO4 refl1) x) (σ l) 1) =
        κ * ∑ l : Fin n, sg l * x (σ l) 1 := by
      have hs : (∑ l : Fin n, sg l * (o4EquivN n (spaceO4 refl1) x) (σ l) 1) =
          -(∑ l : Fin n, sg l * x (σ l) 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        show sg l * o4Equiv4 (spaceO4 refl1) (x (σ l)) 1 = -(sg l * x (σ l) 1)
        rw [refl1_coord_one]
        ring
      rw [hs]
      ring
    by_cases ht : TimeOrdered σ x
    · rw [ite_eq_left (hT.mpr ht), ite_eq_left ht, hph]
    · rw [ite_eq_right (fun h ↦ ht (hT.mp h)), ite_eq_right ht]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **THE REFLECTION OF THE FIRST AXIS CARRIES THE WAVE AT `κ` TO THE WAVE AT `-κ`.** -/
theorem waveS_refl1 (κ : ℝ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    waveS κ n (offDiagO4N n (spaceO4 refl1) F) = waveS (-κ) n F := by
  rw [waveS_apply, waveS_apply]
  refine Eq.trans ?_ (MeasurePreserving.integral_comp'
    (f := (o4EquivN n (spaceO4 refl1)).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN n (spaceO4 refl1))
    (fun y : SpacetimeN n ↦ F.1 y * waveKernel (-κ) n y))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F.1 (o4EquivN n (spaceO4 refl1) x) * waveKernel κ n x =
    F.1 (o4EquivN n (spaceO4 refl1) x) * waveKernel (-κ) n (o4EquivN n (spaceO4 refl1) x)
  rw [waveKernel_refl1]

/-! ## The half sum of the two waves -/

/-- **THE HALF SUM OF THE WAVE AT `κ` AND THE WAVE AT `-κ`.** -/
def symS (κ : ℝ) (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (waveS κ n + waveS (-κ) n)

theorem sym_osHyp (κ : ℝ) : OffDiagOSHyp (symS κ) :=
  osHyp_half_add (wave_osHyp κ) (wave_osHyp (-κ))

/-- **THE HALF SUM IS INVARIANT UNDER THE REFLECTION OF THE FIRST AXIS.** -/
theorem sym_spaceRotInv (κ : ℝ) : SpaceRotInv (symS κ) refl1 := by
  intro n F
  show (1 / 2 : ℂ) * (waveS κ n (offDiagO4N n (spaceO4 refl1) F) +
      waveS (-κ) n (offDiagO4N n (spaceO4 refl1) F)) =
    (1 / 2 : ℂ) * (waveS κ n F + waveS (-κ) n F)
  rw [waveS_refl1, waveS_refl1, neg_neg, add_comm]

theorem sym_spaceRotInv_inv (κ : ℝ) : SpaceRotInv (symS κ) refl1⁻¹ := by
  rw [refl1_inv]
  exact sym_spaceRotInv κ

lemma sym_pairVal (κ : ℝ) (P Q : PChain) :
    pairVal (symS κ) P Q =
      (1 / 2 : ℂ) * (pairVal (waveS κ) P Q + pairVal (waveS (-κ)) P Q) := rfl

lemma wave_pairVal_even (κ : ℝ) {P Q : PChain} (h : Even (P.r + Q.r)) :
    pairVal (waveS κ) P Q = (starRingEnd ℂ) (waveA κ P.toChain) * waveA κ Q.toChain := by
  rw [wave_pairVal, ite_eq_left h]

/-! ## The value of a reflected generator -/

lemma cInt_rotFn_refl1 (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    cInt c (rotFn refl1 f) = cInt (-c) f := by
  unfold cInt
  refine Eq.trans ?_ (MeasurePreserving.integral_comp'
    (f := (o4Equiv4 (spaceO4 refl1⁻¹)).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4Equiv4 (spaceO4 refl1⁻¹))
    (fun w : Spacetime4 ↦ f w * ph (-c * w 1)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (o4Equiv4 (spaceO4 refl1⁻¹) v) * ph (c * v 1) =
    f (o4Equiv4 (spaceO4 refl1⁻¹) v) * ph (-c * o4Equiv4 (spaceO4 refl1⁻¹) v 1)
  have e : -c * o4Equiv4 (spaceO4 refl1⁻¹) v 1 = c * v 1 := by
    rw [refl1_inv, refl1_coord_one]
    ring
  rw [e]

lemma waveA_rot_refl1 (κ : ℝ) (P : PChain) :
    waveA κ (P.rot refl1).toChain = waveA (-κ) P.toChain := by
  show (∏ i : Fin P.r, cInt (sg P.r * sg i * κ) (rotFn refl1 (P.f i))) =
    ∏ i : Fin P.r, cInt (sg P.r * sg i * -κ) (P.f i)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cInt_rotFn_refl1]
  have e : -(sg P.r * sg i * κ) = sg P.r * sg i * -κ := by ring
  rw [e]

lemma waveA_neg_conj (κ : ℝ) (P : PChain) :
    waveA (-κ) P.toChain = (starRingEnd ℂ) (waveA κ P.toChain) := by
  show (∏ i : Fin P.r, cInt (sg P.r * sg i * -κ) (P.f i)) =
    (starRingEnd ℂ) (∏ i : Fin P.r, cInt (sg P.r * sg i * κ) (P.f i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have e : sg P.r * sg i * -κ = -(sg P.r * sg i * κ) := by ring
  rw [e]
  exact cInt_neg_conj (P.toChain.hReal i) _

/-! ## The squared distance moved by the reflection -/

lemma four_term_re (a : ℂ) :
    ((1 / 2 : ℂ) * (a * (starRingEnd ℂ) a + (starRingEnd ℂ) a * a) -
        (1 / 2 : ℂ) * (a * a + (starRingEnd ℂ) a * (starRingEnd ℂ) a) -
        (1 / 2 : ℂ) * ((starRingEnd ℂ) a * (starRingEnd ℂ) a + a * a) +
        (1 / 2 : ℂ) * ((starRingEnd ℂ) a * a + a * (starRingEnd ℂ) a)).re = 4 * a.im ^ 2 := by
  have h : (1 / 2 : ℂ) * (a * (starRingEnd ℂ) a + (starRingEnd ℂ) a * a) -
        (1 / 2 : ℂ) * (a * a + (starRingEnd ℂ) a * (starRingEnd ℂ) a) -
        (1 / 2 : ℂ) * ((starRingEnd ℂ) a * (starRingEnd ℂ) a + a * a) +
        (1 / 2 : ℂ) * ((starRingEnd ℂ) a * a + a * (starRingEnd ℂ) a) =
      -((a - (starRingEnd ℂ) a) ^ 2) := by ring
  have e : -((a - (starRingEnd ℂ) a) ^ 2) = (((2 * a.im) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sub_conj, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [h, e, Complex.ofReal_re]
  ring

/-- **THE SQUARED DISTANCE MOVED BY THE REFLECTION**: `‖R[P] − [P]‖² = 4·(Im a_κ(P))²`. -/
theorem sym_norm_sq_rot (κ : ℝ) (P : PChain) :
    ‖osEmbed (osDataOfOffDiag (sym_osHyp κ)) (Finsupp.single (P.rot refl1) 1) -
        osEmbed (osDataOfOffDiag (sym_osHyp κ)) (Finsupp.single P 1)‖ ^ 2 =
      4 * (waveA κ P.toChain).im ^ 2 := by
  rw [norm_sq_vec_sub (sym_osHyp κ)]
  have hE : Even (P.r + P.r) := ⟨P.r, rfl⟩
  have hA' : waveA κ (P.rot refl1).toChain = (starRingEnd ℂ) (waveA κ P.toChain) := by
    rw [waveA_rot_refl1, waveA_neg_conj]
  have hB : waveA (-κ) P.toChain = (starRingEnd ℂ) (waveA κ P.toChain) := waveA_neg_conj κ P
  have hB' : waveA (-κ) (P.rot refl1).toChain = waveA κ P.toChain := by
    rw [waveA_rot_refl1, neg_neg]
  have E11 : pairVal (symS κ) (P.rot refl1) (P.rot refl1) =
      (1 / 2 : ℂ) * (waveA κ P.toChain * (starRingEnd ℂ) (waveA κ P.toChain) +
        (starRingEnd ℂ) (waveA κ P.toChain) * waveA κ P.toChain) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P.rot refl1) (Q := P.rot refl1) hE,
      wave_pairVal_even (-κ) (P := P.rot refl1) (Q := P.rot refl1) hE, hA', hB',
      Complex.conj_conj]
  have E12 : pairVal (symS κ) (P.rot refl1) P =
      (1 / 2 : ℂ) * (waveA κ P.toChain * waveA κ P.toChain +
        (starRingEnd ℂ) (waveA κ P.toChain) * (starRingEnd ℂ) (waveA κ P.toChain)) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P.rot refl1) (Q := P) hE,
      wave_pairVal_even (-κ) (P := P.rot refl1) (Q := P) hE, hA', hB', hB, Complex.conj_conj]
  have E21 : pairVal (symS κ) P (P.rot refl1) =
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (waveA κ P.toChain) * (starRingEnd ℂ) (waveA κ P.toChain) +
        waveA κ P.toChain * waveA κ P.toChain) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P) (Q := P.rot refl1) hE,
      wave_pairVal_even (-κ) (P := P) (Q := P.rot refl1) hE, hA', hB', hB, Complex.conj_conj]
  have E22 : pairVal (symS κ) P P =
      (1 / 2 : ℂ) * ((starRingEnd ℂ) (waveA κ P.toChain) * waveA κ P.toChain +
        waveA κ P.toChain * (starRingEnd ℂ) (waveA κ P.toChain)) := by
    rw [sym_pairVal, wave_pairVal_even κ (P := P) (Q := P) hE,
      wave_pairVal_even (-κ) (P := P) (Q := P) hE, hB, Complex.conj_conj]
  rw [E11, E12, E21, E22]
  exact four_term_re (waveA κ P.toChain)

/-! ## Y⁵. The reflection moves a vector -/

/-- The witness translated by a quarter of the period of the wave at `κ = 1`. -/
def rotWitness : PChain := witnessP.strans sHalfPi

lemma waveA_rotWitness : waveA 1 rotWitness.toChain = -Complex.I * cInt (-1) witnessF := by
  unfold rotWitness
  rw [waveA_strans_witnessP, one_mul, sHalfPi_zero, ph_neg_half_pi]

lemma waveA_rotWitness_im_ne_zero : (waveA 1 rotWitness.toChain).im ≠ 0 := by
  rw [waveA_rotWitness]
  have hp := cInt_witnessF_re_pos
  have e : (-Complex.I * cInt (-1) witnessF).im = -(cInt (-1) witnessF).re := by
    simp [Complex.mul_im]
  rw [e]
  exact (neg_neg_of_pos hp).ne

/-- **Y⁵: THE REFLECTION OF THE FIRST AXIS MOVES A VECTOR** of the space of the half sum of the
waves at `κ = 1`. -/
theorem sym_rot_moves :
    rotOp (sym_osHyp 1) refl1 (sym_spaceRotInv_inv 1)
        (osEmbed (osDataOfOffDiag (sym_osHyp 1)) (Finsupp.single rotWitness 1)) ≠
      osEmbed (osDataOfOffDiag (sym_osHyp 1)) (Finsupp.single rotWitness 1) := by
  intro h
  rw [rotOp_embed, rotLin_apply, Finsupp.mapDomain_single] at h
  have hn := sym_norm_sq_rot 1 rotWitness
  rw [h, sub_self, norm_zero] at hn
  have hpos : 0 < 4 * (waveA 1 rotWitness.toChain).im ^ 2 := by
    have := pow_pos (abs_pos.mpr waveA_rotWitness_im_ne_zero) 2
    rw [sq_abs] at this
    linarith
  rw [← hn] at hpos
  norm_num at hpos

/-- **Y⁵ (page section 43): THE LIVE SIDE.**  The half sum of the waves at `κ = 1` and `κ = -1` is
a family with the four properties, invariant under the reflection of the first axis of the space,
and on its space that reflection is an operator that keeps the norm and moves a vector.  So the
operator of a rotation is not always the identity (`coin_rotOp_eq_one` is the other side). -/
theorem sym_control :
    OffDiagOSHyp (symS 1) ∧ SpaceRotInv (symS 1) refl1 ∧
      (∀ ψ : OSHilbert (osDataOfOffDiag (sym_osHyp 1)),
        ‖rotOp (sym_osHyp 1) refl1 (sym_spaceRotInv_inv 1) ψ‖ = ‖ψ‖) ∧
      ∃ ψ : OSHilbert (osDataOfOffDiag (sym_osHyp 1)),
        rotOp (sym_osHyp 1) refl1 (sym_spaceRotInv_inv 1) ψ ≠ ψ :=
  ⟨sym_osHyp 1, sym_spaceRotInv 1, fun ψ ↦ norm_rotOp (sym_osHyp 1) refl1 _ ψ,
    ⟨_, sym_rot_moves⟩⟩

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.osHyp_half_add
#print axioms Aperanton.OffDiagOSDatum.waveS_refl1
#print axioms Aperanton.OffDiagOSDatum.sym_osHyp
#print axioms Aperanton.OffDiagOSDatum.sym_spaceRotInv
#print axioms Aperanton.OffDiagOSDatum.sym_norm_sq_rot
#print axioms Aperanton.OffDiagOSDatum.sym_rot_moves
#print axioms Aperanton.OffDiagOSDatum.sym_control
