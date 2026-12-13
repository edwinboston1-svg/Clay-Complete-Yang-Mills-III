/-
  Aperanton/OffDiagOSDatum4D.lean -- THE HILBERT SPACE OF THE OFF-DIAGONAL LIMIT AT EVERY ORDER: AN
  OSTERWALDER–SCHRADER DATUM ON THE FINITE REAL COMBINATIONS OF THE SLAB-ORDERED CHAINS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 29
  (staked before this module, commit 3380446f96); predictions H1 to H5.

  The setting is `OffDiagOSHyp S`: a family `S` of functionals on the off-diagonal test functions
  with `S 0 F = F 0`, invariance under the translations, an `L¹` bound on every shell, and the
  positivity at every order on the chains.  Each is a conclusion of a theorem of lane ΣΥΜΠΑΓΕΙΑ for a
  limit of the lattice (`OffDiagSchwingerCompactness4D`), which this module composes and does not
  edit.

  H1.  `PChain`: a chain up to its bounds.  `form`: the bilinear extension of
       `kern P Q = ½ Re [S(θP ⊗ Q) + S(θQ ⊗ P)]`.  `form_symm`, `form_nonneg`, `kern_vac`.
  H2.  `shiftLin`: the time shift on the combinations.  `shiftLin_zero`, `shiftLin_add`,
       `shiftLin_vac`, `form_shift_symm`; behind them `pairVal_shift`, one identity of test functions.
  H3.  `form_shift_bdd`; behind it `pair_shift_right_shell` (the support stays in one shell) and
       `pair_shift_right_integral` (the `L¹` norm does not depend on the shift).
  H4.  `osDataOfOffDiag`: the `OSData`.  `offDiag_semigroup_mass_gap`, `offDiag_isPurePhase_of_cluster`,
       `offDiag_exists_excited_iff`, `offDiag_ground_limit`: the theorems of the tree for an `OSData`,
       stated for it.
  H5.  `exists_subseq_offDiag_osHyp`: under the hypotheses of `exists_subseq_offDiag_euclidean_limit`
       there are a subsequence and a limit along it with `OffDiagOSHyp`.

  Classical technique, named: the Osterwalder–Schrader construction of the Hilbert space (W = 0).

  WHAT THIS IS NOT.  The relativistic Hilbert space of `GroundedYangMills4DCore`: there is no Poincaré
  group here, only the time translations of the Euclidean theory.  And nothing here supplies the
  bound `hoff` that H5 takes.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSchwingerCompactness4D
import Aperanton.OSGroundProjection
import Aperanton.ClaySpecExcitedCriterion4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D

noncomputable section

/-! ## The four properties -/

/-- The four properties of a family of off-diagonal functionals from which the datum is built. -/
structure OffDiagOSHyp (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop where
  zero : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0
  shift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagShiftN n a F) = S n F
  l1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
    (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
    ‖S n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖
  pos : ∀ {M : ℕ} (C : Fin M → SlabOrderedChain4D) (α : Fin M → ℂ),
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re

/-! ## The time shift of one-point functions -/

lemma shiftFn_zero (f : SchwartzMap Spacetime4 ℂ) : shiftFn 0 f = f := by
  ext v
  rw [shiftFn_apply, timeVec_zero, sub_zero]

lemma shiftFn_add (s t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    shiftFn (s + t) f = shiftFn s (shiftFn t f) := by
  ext v
  rw [shiftFn_apply, shiftFn_apply, shiftFn_apply, timeVec_add, sub_sub]

lemma timeVec_neg (t : ℝ) : timeVec (-t) = -timeVec t := by
  have h := timeVec_add (-t) t
  rw [neg_add_cancel, timeVec_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma timeRefl_add_timeVec (v : Spacetime4) (t : ℝ) :
    timeReflEquiv4 (v + timeVec t) = timeReflEquiv4 v - timeVec t := by
  have h := timeRefl_sub_timeVec v t
  rw [timeVec_neg, sub_neg_eq_add] at h
  exact h

/-! ## H1. The generators: chains up to their bounds -/

/-- The bounds of a slab-ordered chain, as one statement. -/
abbrev SlabBounds {r : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ) (tLow tHigh : Fin r → ℝ)
    (R : ℝ) : Prop :=
  0 < R ∧ (∀ (k : Fin r) (v : Spacetime4), (f k v).im = 0) ∧
  (∀ (k : Fin r) (v : Spacetime4), f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
  (∀ (k : Fin r) (v : Spacetime4), f k v ≠ 0 → tLow k ≤ v 0 ∧ v 0 ≤ tHigh k) ∧
  (∀ k : Fin r, 0 < tLow k) ∧ (∀ k : Fin r, tLow k ≤ tHigh k) ∧
  (∀ i j : Fin r, i < j → tHigh i < tLow j)

/-- **A CHAIN UP TO ITS BOUNDS**: an order and its test functions; the slabs and the radius are
witnesses and not data, so two chains with the same functions are one generator. -/
structure PChain where
  r : ℕ
  f : Fin r → SchwartzMap Spacetime4 ℂ
  hex : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds f tLow tHigh R

/-- A chain of lane ΣΥΜΠΑΓΕΙΑ with the functions of the generator. -/
@[reducible] def PChain.toChain (P : PChain) : SlabOrderedChain4D where
  r := P.r
  f := P.f
  tLow := P.hex.choose
  tHigh := P.hex.choose_spec.choose
  R := P.hex.choose_spec.choose_spec.choose
  hR := P.hex.choose_spec.choose_spec.choose_spec.1
  hReal := P.hex.choose_spec.choose_spec.choose_spec.2.1
  hBdd := P.hex.choose_spec.choose_spec.choose_spec.2.2.1
  hSlab := P.hex.choose_spec.choose_spec.choose_spec.2.2.2.1
  hPos := P.hex.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  hLowHigh := P.hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  hOrder := P.hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2

theorem PChain.eq_of_f {r : ℕ} {f g : Fin r → SchwartzMap Spacetime4 ℂ}
    {hf : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds f tLow tHigh R}
    {hg : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds g tLow tHigh R} (h : f = g) :
    (⟨r, f, hf⟩ : PChain) = ⟨r, g, hg⟩ := by
  subst h
  rfl

/-- The vacuum: the empty chain. -/
@[reducible] def vac : PChain :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 1, one_pos, fun k ↦ k.elim0, fun k ↦ k.elim0,
    fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0⟩

/-- The shift of a generator by a non-negative time: the functions are translated; the bounds are
those of the shifted chain of lane ΣΥΜΠΑΓΕΙΑ. -/
@[reducible] def PChain.shift (t : ℝ) (ht : 0 ≤ t) (P : PChain) : PChain :=
  ⟨P.r, fun k ↦ shiftFn t (P.f k),
    (shiftSlabChain4D t ht P.toChain).tLow, (shiftSlabChain4D t ht P.toChain).tHigh,
    (shiftSlabChain4D t ht P.toChain).R, (shiftSlabChain4D t ht P.toChain).hR,
    (shiftSlabChain4D t ht P.toChain).hReal, (shiftSlabChain4D t ht P.toChain).hBdd,
    (shiftSlabChain4D t ht P.toChain).hSlab, (shiftSlabChain4D t ht P.toChain).hPos,
    (shiftSlabChain4D t ht P.toChain).hLowHigh, (shiftSlabChain4D t ht P.toChain).hOrder⟩

/-- The factors of the reflected product on the slots of the first chain. -/
lemma osPairFactors_left (C₁ C₂ : SlabOrderedChain4D) (i : Fin C₁.r) :
    osPairFactors C₁ C₂ (Fin.castAdd C₂.r i) = reflFn (C₁.f (Fin.rev i)) := by
  unfold osPairFactors
  rw [Fin.append_left]

/-- The factors of the reflected product on the slots of the second chain. -/
lemma osPairFactors_right (C₁ C₂ : SlabOrderedChain4D) (j : Fin C₂.r) :
    osPairFactors C₁ C₂ (Fin.natAdd C₁.r j) = C₂.f j := by
  unfold osPairFactors
  rw [Fin.append_right]

theorem PChain.shift_zero (P : PChain) : P.shift 0 le_rfl = P := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ shiftFn_zero (f k))

theorem PChain.shift_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (P : PChain) :
    P.shift (s + t) (add_nonneg hs ht) = (P.shift t ht).shift s hs := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ shiftFn_add s t (f k))

theorem vac_shift {t : ℝ} (ht : 0 ≤ t) : vac.shift t ht = vac :=
  PChain.eq_of_f (funext fun k ↦ Fin.elim0 k)

/-- The shift at every real time: the identity at a negative time. -/
def shiftT (t : ℝ) (P : PChain) : PChain := if h : 0 ≤ t then P.shift t h else P

theorem shiftT_of_nonneg {t : ℝ} (ht : 0 ≤ t) (P : PChain) : shiftT t P = P.shift t ht := by
  simp [shiftT, ht]

/-! ## The reflected product of two generators -/

/-- The value of the family on the reflected product of two generators. -/
def pairVal (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (P Q : PChain) : ℂ :=
  S (P.r + Q.r) (timeOrderedOSPairOffDiag P.toChain Q.toChain)

/-- **THE IDENTITY OF TEST FUNCTIONS BEHIND THE SYMMETRY OF THE SHIFT**: the reflected product of
the shifted `P` with `Q` is the translate by `−t e₀` of the reflected product of `P` with the
shifted `Q`. -/
theorem pairVal_shift {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    {t : ℝ} (ht : 0 ≤ t) (P Q : PChain) :
    pairVal S (P.shift t ht) Q = pairVal S P (Q.shift t ht) := by
  have e : timeOrderedOSPairOffDiag (P.shift t ht).toChain Q.toChain =
      offDiagShiftN (P.r + Q.r) (-timeVec t)
        (timeOrderedOSPairOffDiag P.toChain (Q.shift t ht).toChain) := by
    apply Subtype.ext
    ext x
    refine (timeOrderedOSPairOffDiag_apply (P.shift t ht).toChain Q.toChain x).trans ?_
    refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply P.toChain (Q.shift t ht).toChain
      (fun k ↦ x k - -timeVec t)).symm
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · refine (DFunLike.congr_fun (osPairFactors_left (P.shift t ht).toChain Q.toChain i) _).trans ?_
      refine Eq.trans ?_
        (DFunLike.congr_fun (osPairFactors_left P.toChain (Q.shift t ht).toChain i) _).symm
      show reflFn (shiftFn t (P.f (Fin.rev i))) (x (Fin.castAdd Q.r i)) =
        reflFn (P.f (Fin.rev i)) (x (Fin.castAdd Q.r i) - -timeVec t)
      rw [reflFn_apply, reflFn_apply, shiftFn_apply, sub_neg_eq_add, timeRefl_add_timeVec]
    · refine (DFunLike.congr_fun (osPairFactors_right (P.shift t ht).toChain Q.toChain j) _).trans ?_
      refine Eq.trans ?_
        (DFunLike.congr_fun (osPairFactors_right P.toChain (Q.shift t ht).toChain j) _).symm
      show Q.f j (x (Fin.natAdd P.r j)) =
        shiftFn t (Q.f j) (x (Fin.natAdd P.r j) - -timeVec t)
      rw [shiftFn_apply, sub_neg_eq_add, add_sub_cancel_right]
  unfold pairVal
  rw [e]
  exact hS.shift _ _ _

/-! ## H3. The shift of the second generator: one shell, one `L¹` norm -/

/-- The translation of the slots of `Q` by `s` in the time. -/
def slotVec (P Q : PChain) (s : ℝ) : SpacetimeN (P.r + Q.r) :=
  Fin.append (fun _ : Fin P.r ↦ (0 : Spacetime4)) (fun _ : Fin Q.r ↦ timeVec s)

lemma slotVec_left (P Q : PChain) (s : ℝ) (i : Fin P.r) :
    slotVec P Q s (Fin.castAdd Q.r i) = 0 := by
  unfold slotVec
  rw [Fin.append_left]

lemma slotVec_right (P Q : PChain) (s : ℝ) (j : Fin Q.r) :
    slotVec P Q s (Fin.natAdd P.r j) = timeVec s := by
  unfold slotVec
  rw [Fin.append_right]

theorem slotVec_mono (P Q : PChain) {s : ℝ} (hs : 0 ≤ s) {l₁ l₂ : Fin (P.r + Q.r)}
    (hlt : l₁ < l₂) : slotVec P Q s l₁ 0 ≤ slotVec P Q s l₂ 0 := by
  unfold slotVec
  induction l₁ using Fin.addCases with
  | left i₁ =>
    induction l₂ using Fin.addCases with
    | left i₂ =>
      rw [Fin.append_left, Fin.append_left]
    | right j₂ =>
      rw [Fin.append_left, Fin.append_right]
      simpa [timeVec] using hs
  | right j₁ =>
    induction l₂ using Fin.addCases with
    | left i₂ =>
      exfalso
      have h1 : (Fin.natAdd P.r j₁ : ℕ) < (Fin.castAdd Q.r i₂ : ℕ) := hlt
      have h2 := i₂.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    | right j₂ =>
      rw [Fin.append_right, Fin.append_right]

/-- The reflected product of `P` with the shifted `Q` is the reflected product of `P` with `Q`,
translated in the slots of `Q`. -/
theorem pair_shift_right_apply (P Q : PChain) {s : ℝ} (hs : 0 ≤ s)
    (x : SpacetimeN (P.r + Q.r)) :
    (timeOrderedOSPairOffDiag P.toChain (Q.shift s hs).toChain).1 x =
      (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - slotVec P Q s) := by
  refine (timeOrderedOSPairOffDiag_apply P.toChain (Q.shift s hs).toChain x).trans ?_
  refine Eq.trans ?_
    (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain (x - slotVec P Q s)).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun (osPairFactors_left P.toChain (Q.shift s hs).toChain i) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
    have e : (x - slotVec P Q s) (Fin.castAdd Q.r i) = x (Fin.castAdd Q.r i) := by
      show x (Fin.castAdd Q.r i) - slotVec P Q s (Fin.castAdd Q.r i) = x (Fin.castAdd Q.r i)
      rw [slotVec_left, sub_zero]
    exact (congrArg (fun v : Spacetime4 ↦ reflFn (P.f (Fin.rev i)) v) e).symm
  · refine (DFunLike.congr_fun (osPairFactors_right P.toChain (Q.shift s hs).toChain j) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
    have e : (x - slotVec P Q s) (Fin.natAdd P.r j) = x (Fin.natAdd P.r j) - timeVec s := by
      show x (Fin.natAdd P.r j) - slotVec P Q s (Fin.natAdd P.r j) =
        x (Fin.natAdd P.r j) - timeVec s
      rw [slotVec_right]
    exact (congrArg (fun v : Spacetime4 ↦ Q.f j v) e).symm

/-- **THE SUPPORT STAYS IN ONE SHELL**: every gap of times only grows under the shift. -/
theorem pair_shift_right_shell (P Q : PChain) {s : ℝ} (hs : 0 ≤ s)
    (x : SpacetimeN (P.r + Q.r))
    (hx : (timeOrderedOSPairOffDiag P.toChain (Q.shift s hs).toChain).1 x ≠ 0) :
    x ∈ offDiagShell4D (P.r + Q.r) (osPairSep P.toChain Q.toChain) := by
  rw [pair_shift_right_apply] at hx
  have hfac : ∀ l : Fin (P.r + Q.r),
      osPairFactors P.toChain Q.toChain l ((x - slotVec P Q s) l) ≠ 0 := by
    intro l h0
    apply hx
    refine (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain (x - slotVec P Q s)).trans ?_
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  have hgap : ∀ l₁ l₂ : Fin (P.r + Q.r), l₁ < l₂ →
      osPairSep P.toChain Q.toChain ≤ x l₂ 0 - x l₁ 0 := by
    intro l₁ l₂ hlt
    have h1 := (osPairFactors_slab P.toChain Q.toChain l₁ _ (hfac l₁)).2
    have h2 := (osPairFactors_slab P.toChain Q.toChain l₂ _ (hfac l₂)).1
    have hsep := osPairSep_le_gap P.toChain Q.toChain hlt
    have hw := slotVec_mono P Q hs hlt
    have e1 : (x - slotVec P Q s) l₁ 0 = x l₁ 0 - slotVec P Q s l₁ 0 := rfl
    have e2 : (x - slotVec P Q s) l₂ 0 = x l₂ 0 - slotVec P Q s l₂ 0 := rfl
    rw [e1] at h1
    rw [e2] at h2
    linarith
  have hpos := (osPairSep_pos P.toChain Q.toChain).le
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hgap i j hlt
    have hsq : osPairSep P.toChain Q.toChain ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  · have h := hgap j i hgt
    have hsq : osPairSep P.toChain Q.toChain ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-- **THE `L¹` NORM DOES NOT DEPEND ON THE SHIFT.** -/
theorem pair_shift_right_integral (P Q : PChain) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : SpacetimeN (P.r + Q.r),
        ‖(timeOrderedOSPairOffDiag P.toChain (Q.shift s hs).toChain).1 x‖ =
      ∫ x : SpacetimeN (P.r + Q.r), ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖ := by
  simp only [pair_shift_right_apply P Q hs]
  exact integral_sub_right_eq_self
    (fun x : SpacetimeN (P.r + Q.r) ↦ ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖)
    (slotVec P Q s)

/-- The value on the reflected product of `P` with the shifts of `Q` is bounded. -/
theorem pairVal_shift_right_bdd {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (P Q : PChain) :
    ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ {s : ℝ} (hs : 0 ≤ s), ‖pairVal S P (Q.shift s hs)‖ ≤ Bd := by
  obtain ⟨B, hB0, hB⟩ := hS.l1 (P.r + Q.r) (osPairSep_pos P.toChain Q.toChain)
  refine ⟨B * ∫ x : SpacetimeN (P.r + Q.r),
      ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖,
    mul_nonneg hB0 (integral_nonneg fun x ↦ norm_nonneg _), ?_⟩
  intro s hs
  have h := hB (timeOrderedOSPairOffDiag P.toChain (Q.shift s hs).toChain)
    (fun x hx ↦ pair_shift_right_shell P Q hs x hx)
  have e := pair_shift_right_integral P Q hs
  exact h.trans (le_of_eq (congrArg (fun z : ℝ ↦ B * z) e))

/-! ## The kernel and the form -/

/-- The symmetrised kernel on two generators. -/
def kern (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (P Q : PChain) : ℝ :=
  ((pairVal S P Q).re + (pairVal S Q P).re) / 2

theorem kern_comm (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (P Q : PChain) :
    kern S P Q = kern S Q P := by
  unfold kern
  ring

theorem kern_shiftT {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (t : ℝ) (P Q : PChain) : kern S (shiftT t P) Q = kern S P (shiftT t Q) := by
  by_cases ht : 0 ≤ t
  · rw [shiftT_of_nonneg ht, shiftT_of_nonneg ht]
    unfold kern
    rw [pairVal_shift hS ht P Q, pairVal_shift hS ht Q P]
  · have h1 : ∀ R : PChain, shiftT t R = R := fun R ↦ by simp [shiftT, ht]
    rw [h1, h1]

theorem kern_shift_bdd {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (P Q : PChain) :
    ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ {s : ℝ} (hs : 0 ≤ s), |kern S P (Q.shift s hs)| ≤ Bd := by
  obtain ⟨B1, h10, h1⟩ := pairVal_shift_right_bdd hS P Q
  obtain ⟨B2, h20, h2⟩ := pairVal_shift_right_bdd hS Q P
  refine ⟨(B1 + B2) / 2, div_nonneg (add_nonneg h10 h20) (by norm_num), ?_⟩
  intro s hs
  have ha : |(pairVal S P (Q.shift s hs)).re| ≤ B1 := (Complex.abs_re_le_norm _).trans (h1 hs)
  have hb : |(pairVal S (Q.shift s hs) P).re| ≤ B2 := by
    rw [pairVal_shift hS hs Q P]
    exact (Complex.abs_re_le_norm _).trans (h2 hs)
  have h3 : |(pairVal S P (Q.shift s hs)).re + (pairVal S (Q.shift s hs) P).re| ≤ B1 + B2 :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  unfold kern
  rw [abs_div, abs_two]
  linarith

theorem kern_vac {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S) :
    kern S vac vac = 1 := by
  have h0 := hS.zero (timeOrderedOSPairOffDiag vac.toChain vac.toChain)
  have h1 : (timeOrderedOSPairOffDiag vac.toChain vac.toChain).1 (0 : SpacetimeN 0) = 1 := by
    refine (timeOrderedOSPairOffDiag_apply vac.toChain vac.toChain (0 : SpacetimeN 0)).trans ?_
    exact Finset.prod_eq_one fun k _ ↦ Fin.elim0 k
  have h : pairVal S vac vac = 1 := h0.trans h1
  unfold kern
  rw [h]
  norm_num

/-- **THE FORM**: the bilinear extension of the kernel to the finite real combinations of the
generators. -/
def form (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    (PChain →₀ ℝ) →ₗ[ℝ] (PChain →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun P : PChain ↦
    Finsupp.linearCombination ℝ fun Q : PChain ↦ kern S P Q

theorem form_single (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (P Q : PChain) (a b : ℝ) :
    form S (Finsupp.single P a) (Finsupp.single Q b) = a * b * kern S P Q := by
  unfold form
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
    smul_eq_mul, smul_eq_mul]
  ring

theorem form_apply (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (x y : PChain →₀ ℝ) :
    form S x y = ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * kern S P Q := by
  unfold form
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [smul_eq_mul]
  ring

theorem form_mapDomain_right (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (τ : PChain → PChain) (x y : PChain →₀ ℝ) :
    form S x (Finsupp.mapDomain τ y) =
      ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * kern S P (τ Q) := by
  unfold form
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [smul_eq_mul, Function.comp_apply]
  ring

/-- **H1: THE FORM IS SYMMETRIC.** -/
theorem form_symm (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (x y : PChain →₀ ℝ) :
    form S x y = form S y x := by
  rw [form_apply, form_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
  rw [kern_comm S P Q]
  ring

/-- **H1: THE FORM IS POSITIVE SEMIDEFINITE.**  On the diagonal the symmetrised kernel sums to the
form of the positivity at every order. -/
theorem form_nonneg {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (x : PChain →₀ ℝ) : 0 ≤ form S x x := by
  classical
  rw [form_apply]
  have hT : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * kern S P Q =
      ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re := by
    have h2 : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S Q P).re =
        ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
      ring
    have h1 : ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * kern S P Q =
        (∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re +
          ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S Q P).re) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      unfold kern
      ring
    rw [h1, h2]
    ring
  rw [hT]
  let e := x.support.equivFin
  have hpos := hS.pos (fun p : Fin x.support.card ↦ (e.symm p).1.toChain)
    (fun p ↦ ((x (e.symm p).1 : ℝ) : ℂ))
  have hterm : ∀ p q : Fin x.support.card,
      (star ((x (e.symm p).1 : ℝ) : ℂ) * ((x (e.symm q).1 : ℝ) : ℂ) *
        S ((e.symm p).1.toChain.r + (e.symm q).1.toChain.r)
          (timeOrderedOSPairOffDiag (e.symm p).1.toChain (e.symm q).1.toChain)).re =
        x (e.symm p).1 * x (e.symm q).1 * (pairVal S (e.symm p).1 (e.symm q).1).re := by
    intro p q
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rfl
  simp only [hterm] at hpos
  have hin : ∀ P : PChain,
      ∑ q : Fin x.support.card, x P * x (e.symm q).1 * (pairVal S P (e.symm q).1).re =
        ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re := by
    intro P
    rw [← Finset.sum_coe_sort x.support (fun Q ↦ x P * x Q * (pairVal S P Q).re)]
    exact Fintype.sum_equiv e.symm _ _ (fun q ↦ rfl)
  have hre : ∑ p : Fin x.support.card, ∑ q : Fin x.support.card,
      x (e.symm p).1 * x (e.symm q).1 * (pairVal S (e.symm p).1 (e.symm q).1).re =
        ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re := by
    rw [← Finset.sum_coe_sort x.support
      (fun P ↦ ∑ Q ∈ x.support, x P * x Q * (pairVal S P Q).re)]
    refine Fintype.sum_equiv e.symm _ _ (fun p ↦ ?_)
    exact hin (e.symm p).1
  rw [← hre]
  exact hpos

/-! ## H2. The time shift on the combinations -/

/-- The time shift on the finite real combinations of the generators. -/
def shiftLin (t : ℝ) : (PChain →₀ ℝ) →ₗ[ℝ] (PChain →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (shiftT t)

theorem shiftLin_apply (t : ℝ) (x : PChain →₀ ℝ) :
    shiftLin t x = Finsupp.mapDomain (shiftT t) x := rfl

theorem shiftLin_zero (x : PChain →₀ ℝ) : shiftLin 0 x = x := by
  have h : shiftT 0 = id := funext fun P ↦ by
    rw [shiftT_of_nonneg le_rfl, PChain.shift_zero]
    rfl
  rw [shiftLin_apply, h, Finsupp.mapDomain_id]

theorem shiftLin_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : PChain →₀ ℝ) :
    shiftLin (s + t) x = shiftLin s (shiftLin t x) := by
  have h : shiftT (s + t) = shiftT s ∘ shiftT t := funext fun P ↦ by
    rw [Function.comp_apply, shiftT_of_nonneg (add_nonneg hs ht), shiftT_of_nonneg ht,
      shiftT_of_nonneg hs, PChain.shift_add hs ht]
  rw [shiftLin_apply, shiftLin_apply, shiftLin_apply, h, Finsupp.mapDomain_comp]

theorem shiftLin_vac {t : ℝ} (ht : 0 ≤ t) :
    shiftLin t (Finsupp.single vac 1) = Finsupp.single vac 1 := by
  rw [shiftLin_apply, Finsupp.mapDomain_single, shiftT_of_nonneg ht, vac_shift ht]

/-- **H2: THE SHIFT IS SYMMETRIC FOR THE FORM.** -/
theorem form_shift_symm {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (t : ℝ) (x y : PChain →₀ ℝ) :
    form S (shiftLin t x) y = form S x (shiftLin t y) := by
  rw [form_symm S (shiftLin t x) y, shiftLin_apply, shiftLin_apply, form_mapDomain_right,
    form_mapDomain_right, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [kern_comm S Q (shiftT t P), kern_shiftT hS t P Q]
  ring

/-- **H3: THE SHIFT IS BOUNDED FOR THE FORM.** -/
theorem form_shift_bdd {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (x : PChain →₀ ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 ≤ t → form S (shiftLin t x) (shiftLin t x) ≤ M := by
  classical
  have hK : ∀ P Q : PChain, ∃ Bd : ℝ, 0 ≤ Bd ∧
      ∀ {s : ℝ} (hs : 0 ≤ s), |kern S P (Q.shift s hs)| ≤ Bd := fun P Q ↦ kern_shift_bdd hS P Q
  choose K hK0 hKb using hK
  refine ⟨∑ P ∈ x.support, ∑ Q ∈ x.support, |x P| * |x Q| * K P Q, ?_, ?_⟩
  · exact Finset.sum_nonneg fun P _ ↦ Finset.sum_nonneg fun Q _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hK0 P Q)
  · intro t ht
    have h2 : (0 : ℝ) ≤ t + t := add_nonneg ht ht
    have e : form S (shiftLin t x) (shiftLin t x) = form S x (shiftLin (t + t) x) := by
      rw [form_shift_symm hS t x (shiftLin t x), ← shiftLin_add ht ht]
    rw [e, shiftLin_apply, form_mapDomain_right]
    refine Finset.sum_le_sum fun P _ ↦ Finset.sum_le_sum fun Q _ ↦ ?_
    have hk : |kern S P (shiftT (t + t) Q)| ≤ K P Q := by
      rw [shiftT_of_nonneg h2]
      exact hKb P Q h2
    calc x P * x Q * kern S P (shiftT (t + t) Q)
        ≤ |x P * x Q * kern S P (shiftT (t + t) Q)| := le_abs_self _
      _ = |x P| * |x Q| * |kern S P (shiftT (t + t) Q)| := by rw [abs_mul, abs_mul]
      _ ≤ |x P| * |x Q| * K P Q :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-! ## H4. The datum -/

/-- **THE OSTERWALDER–SCHRADER DATUM OF THE OFF-DIAGONAL FAMILY.** -/
def osDataOfOffDiag {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S) :
    OSData (PChain →₀ ℝ) where
  S := form S
  S_symm := form_symm S
  S_nonneg := form_nonneg hS
  u0 := Finsupp.single vac 1
  S_u0 := by
    rw [form_single, kern_vac hS]
    norm_num
  shift := shiftLin
  shift_zero := shiftLin_zero
  shift_add := fun hs ht x ↦ shiftLin_add hs ht x
  shift_u0 := fun ht ↦ shiftLin_vac ht
  shift_symm := fun {t} _ x y ↦ form_shift_symm hS t x y
  shift_bdd := form_shift_bdd hS

/-- **THE TRANSFER POWERS OF THE LIMIT CONVERGE**, with no gap asked. -/
theorem offDiag_ground_limit {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert (osDataOfOffDiag hS)) :
    ∃ q : OSHilbert (osDataOfOffDiag hS),
      Tendsto (fun n : ℕ ↦ osSemigroup (osDataOfOffDiag hS) ((n : ℝ) * t) ψ) atTop (𝓝 q) ∧
      osSemigroup (osDataOfOffDiag hS) t q = q ∧
      ∀ g : OSHilbert (osDataOfOffDiag hS), osSemigroup (osDataOfOffDiag hS) t g = g →
        inner ℝ g q = inner ℝ g ψ :=
  os_ground_limit (osDataOfOffDiag hS) ht ψ

/-- **FROM A CLUSTERING BOUND ON THE FAMILY TO THE GAP OF THE TRANSFER SEMIGROUP OF THE LIMIT.** -/
theorem offDiag_semigroup_mass_gap {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {Δ : ℝ} (hΔ : 0 < Δ) (K : (PChain →₀ ℝ) → ℝ)
    (hcluster : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t →
      |form S x (shiftLin t x) - (form S x (Finsupp.single vac 1)) ^ 2| ≤
        K x * Real.exp (-Δ * t))
    {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert (osDataOfOffDiag hS))
    (hψ : inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0) :
    ‖osSemigroup (osDataOfOffDiag hS) t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
  (os_semigroup_mass_gap (osDataOfOffDiag hS) hΔ K hcluster ht ψ hψ).1

/-- **WITH THE CLUSTERING BOUND THE LIMIT IS A PURE PHASE.** -/
theorem offDiag_isPurePhase_of_cluster {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {Δ : ℝ} (hΔ : 0 < Δ) (K : (PChain →₀ ℝ) → ℝ)
    (hcluster : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t →
      |form S x (shiftLin t x) - (form S x (Finsupp.single vac 1)) ^ 2| ≤
        K x * Real.exp (-Δ * t)) :
    IsPurePhase (osDataOfOffDiag hS) :=
  isPurePhase_of_gap (osDataOfOffDiag hS) hΔ K hcluster

/-- **A VECTOR OUTSIDE THE LINE OF THE VACUUM EXISTS EXACTLY WHEN SOME COMBINATION HAS A
VARIANCE.** -/
theorem offDiag_exists_excited_iff {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) :
    (∃ ψ : OSHilbert (osDataOfOffDiag hS),
        inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) ↔
      ∃ x : PChain →₀ ℝ, (form S (Finsupp.single vac 1) x) ^ 2 < form S x x :=
  Aperanton.ClaySpecExcitedCriterion4D.os_exists_excited_iff (osDataOfOffDiag hS)

/-! ## H5. For a limit of the lattice -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **UNDER THE HYPOTHESES OF THE COMPACTNESS THEOREM OF LANE ΣΥΜΠΑΓΕΙΑ, A LIMIT OF THE LATTICE HAS
THE FOUR PROPERTIES**: the datum exists for it. -/
theorem exists_subseq_offDiag_osHyp
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        OffDiagOSHyp S := by
  obtain ⟨ν, hν, S, hconv, hzero, _htemp, hL1, hshift, _hperm, _hrp⟩ :=
    exists_subseq_offDiag_euclidean_limit N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs hs_conj
      hs_inv φ_lat r_loc hr hloc hcont hcov hcell C₀ hC₀ hoff
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  refine ⟨ν, hν, S, hconv, ⟨hzero, hshift, ?_, ?_⟩⟩
  · intro n δ hδ
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    exact ⟨C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))), by positivity,
      fun F hF ↦ hL1 n hδ F hF⟩
  · intro M C α
    exact offDiag_timeOrdered_os_positive (fun k ↦ N_lat (ν k)) (fun k ↦ hN_even (ν k))
      (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k)) (hIR.comp hν.tendsto_atTop)
      (fun k ↦ β_lat (ν k)) hs hs_conj hs_inv (fun k ↦ φ_lat (ν k)) (fun k ↦ r_loc (ν k))
      (hr.comp hν.tendsto_atTop) (fun k ↦ hloc (ν k)) (fun k ↦ hcont (ν k))
      (fun k ↦ hcell (ν k)) S hconv C α

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.pairVal_shift
#print axioms Aperanton.OffDiagOSDatum.pair_shift_right_shell
#print axioms Aperanton.OffDiagOSDatum.pair_shift_right_integral
#print axioms Aperanton.OffDiagOSDatum.form_symm
#print axioms Aperanton.OffDiagOSDatum.form_nonneg
#print axioms Aperanton.OffDiagOSDatum.kern_vac
#print axioms Aperanton.OffDiagOSDatum.form_shift_symm
#print axioms Aperanton.OffDiagOSDatum.form_shift_bdd
#print axioms Aperanton.OffDiagOSDatum.osDataOfOffDiag
#print axioms Aperanton.OffDiagOSDatum.offDiag_ground_limit
#print axioms Aperanton.OffDiagOSDatum.offDiag_semigroup_mass_gap
#print axioms Aperanton.OffDiagOSDatum.offDiag_isPurePhase_of_cluster
#print axioms Aperanton.OffDiagOSDatum.offDiag_exists_excited_iff
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_offDiag_osHyp
