/-
  Aperanton/OSSeparable4D.lean -- THE SPACE OF THE DATUM IS SEPARABLE: THE FIELD `H` OF THE TARGET,
  FOR EVERY FAMILY WITH THE FOUR PROPERTIES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 42
  (staked alone, `5ab7e223d1`, before any line of this file).

  The generators of the Osterwalder-Schrader space of the datum are the chains, an uncountable
  set.  The fourth property of the family (`l1`) bounds the family on each shell by the `L¹` norm
  of the test function; the constant depends on the width of the shell, and a generator carries
  its slab bounds only as an existence.  So the estimate is stated for generators sharing explicit
  bounds, and the generators are sorted into countably many classes `(r, n)`: order `r`, radius
  `n + 1`, slabs at the distance `1/(n + 1)` from each other and from the time `0`.

  What is proved.
   P1  `integral_block_mul`: the integral over `r + s` points of `u(x_left)·v(x_right)` is
       `(∫u)·(∫v)`.
   P2  `pair_eq_class`: the reflected product does not depend on the witnesses of the bounds;
       `pair_shell_of_gap`: it vanishes outside the shell of the gaps.
   P3  `norm_sq_class_le`: for two generators of one class,
       `‖[P] − [P']‖² ≤ B·(∫|G − G'|)²`, `G`, `G'` the product functions, `B` the constant of `l1`
       at the order `2r` and the width `1/(n + 1)`; it is stronger than the staked form, which
       is `norm_sq_class_le_staked`.
   P4  `isSeparable_class`, `isSeparable_generators`, `separableSpace_osHilbert`,
       `separableSpace_osHilbertC`.
   P5  `osSeparableHilbert`, a term of `SeparableComplexHilbert` with the complexified space of
       the datum as carrier; `norm_osVacuumC`; `carrier_cube_separable_ball` on A3's hypotheses.
   N⁗  `flatData`, `not_separable_flat`: a datum (not of a family) whose space is not separable.

  NOT proved: any other field of the target on this carrier for a limit; the three hypotheses of
  A3 on the lattice.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSEnergyMeasure4D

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
open scoped Classical ENNReal

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime

noncomputable section

/-! ## P1. The integral of a product over two blocks of points -/

/-- The split of `r + s` points into the first `r` and the last `s`. -/
def blockEquiv (X : Type*) [MeasurableSpace X] (r s : ℕ) :
    (Fin (r + s) → X) ≃ᵐ (Fin r → X) × (Fin s → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (r + s) ↦ X) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s ↦ X))

lemma blockEquiv_apply (X : Type*) [MeasurableSpace X] (r s : ℕ) (x : Fin (r + s) → X) :
    blockEquiv X r s x = (fun i ↦ x (Fin.castAdd s i), fun j ↦ x (Fin.natAdd r j)) := rfl

lemma measurePreserving_blockEquiv (X : Type*) [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (r s : ℕ) :
    MeasurePreserving (blockEquiv X r s) volume volume :=
  (MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (r + s) ↦ X) finSumFinEquiv)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin s ↦ X))

/-- **P1: THE INTEGRAL OF A PRODUCT OVER TWO BLOCKS OF POINTS IS THE PRODUCT OF THE INTEGRALS.** -/
theorem integral_block_mul {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (r s : ℕ) (u : (Fin r → X) → ℝ) (v : (Fin s → X) → ℝ) :
    ∫ x : Fin (r + s) → X, u (fun i ↦ x (Fin.castAdd s i)) * v (fun j ↦ x (Fin.natAdd r j)) =
      (∫ y, u y) * ∫ z, v z := by
  have h := (measurePreserving_blockEquiv X r s).integral_comp'
    (fun p : (Fin r → X) × (Fin s → X) ↦ u p.1 * v p.2)
  rw [← integral_prod_mul u v]
  exact h

/-- The reversal of the slots with the reflection of the time. -/
def revRefl (r : ℕ) (y : SpacetimeN r) : SpacetimeN r := fun j ↦ timeReflEquiv4 (y (Fin.rev j))

/-- The reversal of the slots with the reflection of the time preserves the integral. -/
lemma integral_comp_revRefl (r : ℕ) (h : SpacetimeN r → ℝ) :
    ∫ y : SpacetimeN r, h (revRefl r y) = ∫ z : SpacetimeN r, h z := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ Spacetime4) Fin.revPerm).symm volume volume :=
    MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ Spacetime4) Fin.revPerm)
  have h2 : MeasurePreserving
      (fun (a : Fin r → Spacetime4) (i : Fin r) ↦ (timeReflEquiv4 : Spacetime4 → Spacetime4) (a i))
      volume volume := volume_preserving_pi (fun _ ↦ measurePreserving_timeRefl)
  have e1 := h1.integral_comp' (fun y : SpacetimeN r ↦ h (fun j ↦ timeReflEquiv4 (y j)))
  have e2 : ∫ y : SpacetimeN r, h (fun j ↦ timeReflEquiv4 (y j)) = ∫ z : SpacetimeN r, h z :=
    MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.piCongrRight
        (fun _ : Fin r ↦ timeReflEquiv4.toHomeomorph.toMeasurableEquiv)) h2 h
  exact e1.trans e2

/-! ## P2. Chains with explicit bounds; the reflected product and the shell of the gaps -/

/-- A slab-ordered chain with the given functions and the given bounds. -/
@[reducible] def chainOfBounds {r : ℕ} (g : Fin r → SchwartzMap Spacetime4 ℂ)
    (tLow tHigh : Fin r → ℝ) (R : ℝ) (h : SlabBounds g tLow tHigh R) : SlabOrderedChain4D where
  r := r
  f := g
  tLow := tLow
  tHigh := tHigh
  R := R
  hR := h.1
  hReal := h.2.1
  hBdd := h.2.2.1
  hSlab := h.2.2.2.1
  hPos := h.2.2.2.2.1
  hLowHigh := h.2.2.2.2.2.1
  hOrder := h.2.2.2.2.2.2

/-- The slabs keep the distance `η` from each other and from the time `0`. -/
def GapBounds {r : ℕ} (tLow tHigh : Fin r → ℝ) (η : ℝ) : Prop :=
  (∀ k : Fin r, η ≤ tLow k) ∧ ∀ i j : Fin r, i < j → tHigh i + η ≤ tLow j

/-- The reflected product, split into its two blocks of slots. -/
lemma pair_apply_block (C₁ C₂ : SlabOrderedChain4D) (x : SpacetimeN (C₁.r + C₂.r)) :
    (timeOrderedOSPairOffDiag C₁ C₂).1 x =
      (∏ i : Fin C₁.r, reflFn (C₁.f (Fin.rev i)) (x (Fin.castAdd C₂.r i))) *
        ∏ j : Fin C₂.r, C₂.f j (x (Fin.natAdd C₁.r j)) := by
  rw [timeOrderedOSPairOffDiag_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [osPairFactors_left]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [osPairFactors_right]

/-- **P2: THE REFLECTED PRODUCT VANISHES OUTSIDE THE SHELL OF THE GAPS.**  If the slabs of both
chains keep the distance `η > 0` from each other and from the time `0`, the reflected product is
supported in the shell of width `η`. -/
theorem pair_shell_of_gap (C₁ C₂ : SlabOrderedChain4D) {η : ℝ} (hη : 0 < η)
    (h₁ : GapBounds C₁.tLow C₁.tHigh η) (h₂ : GapBounds C₂.tLow C₂.tHigh η)
    (x : SpacetimeN (C₁.r + C₂.r)) (hx : (timeOrderedOSPairOffDiag C₁ C₂).1 x ≠ 0) :
    x ∈ offDiagShell4D (C₁.r + C₂.r) η := by
  have hfac : ∀ l : Fin (C₁.r + C₂.r), osPairFactors C₁ C₂ l (x l) ≠ 0 := by
    intro l h0
    apply hx
    refine (timeOrderedOSPairOffDiag_apply C₁ C₂ x).trans ?_
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  have hgapLH : ∀ l₁ l₂ : Fin (C₁.r + C₂.r), l₁ < l₂ →
      η ≤ osPairLow C₁ C₂ l₂ - osPairHigh C₁ C₂ l₁ := by
    intro l₁ l₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) l₁
    · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) l₂
      · simp only [osPairHigh, osPairLow, Fin.append_left]
        have hi : i₁ < i₂ := Fin.lt_def.mpr (Fin.lt_def.mp hlt)
        have hrev : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr hi
        linarith [h₁.2 (Fin.rev i₂) (Fin.rev i₁) hrev]
      · simp only [osPairHigh, osPairLow, Fin.append_left, Fin.append_right]
        linarith [h₁.1 (Fin.rev i₁), h₂.1 j₂]
    · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) l₂
      · exfalso
        have h1 : (Fin.castAdd C₂.r i₂ : Fin (C₁.r + C₂.r)).1 < C₁.r := i₂.2
        have h2 : C₁.r ≤ (Fin.natAdd C₁.r j₁ : Fin (C₁.r + C₂.r)).1 :=
          Nat.le_add_right C₁.r j₁.1
        exact absurd (Fin.lt_def.mp hlt) (by omega)
      · simp only [osPairHigh, osPairLow, Fin.append_right]
        have hj : j₁ < j₂ := Fin.lt_def.mpr (by
          have h := Fin.lt_def.mp hlt
          simp only [Fin.val_natAdd] at h
          omega)
        linarith [h₂.2 j₁ j₂ hj]
  have hgap : ∀ l₁ l₂ : Fin (C₁.r + C₂.r), l₁ < l₂ → η ≤ x l₂ 0 - x l₁ 0 := by
    intro l₁ l₂ hlt
    have h1 := (osPairFactors_slab C₁ C₂ l₁ _ (hfac l₁)).2
    have h2 := (osPairFactors_slab C₁ C₂ l₂ _ (hfac l₂)).1
    have h3 := hgapLH l₁ l₂ hlt
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hgap i j hlt
    have hsq : η ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  · have h := hgap j i hgt
    have hsq : η ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-! ## The classes -/

/-- The class `(r, n)`: order `r`, radius `n + 1`, slabs at the distance `1/(n + 1)` from each
other and from the time `0`. -/
def InClass (r n : ℕ) (g : Fin r → SchwartzMap Spacetime4 ℂ) : Prop :=
  ∃ tLow tHigh : Fin r → ℝ, SlabBounds g tLow tHigh ((n : ℝ) + 1) ∧
    GapBounds tLow tHigh (1 / ((n : ℝ) + 1))

/-- A positive lower bound of finitely many positive numbers. -/
lemma exists_pos_le_of_finite {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) :
    ∃ η : ℝ, 0 < η ∧ ∀ i ∈ s, η ≤ c i := by
  have hsum : 0 ≤ ∑ i ∈ s, (c i)⁻¹ :=
    Finset.sum_nonneg fun i hi ↦ (inv_pos.mpr (hc i hi)).le
  refine ⟨(1 + ∑ i ∈ s, (c i)⁻¹)⁻¹, inv_pos.mpr (by linarith), fun i hi ↦ ?_⟩
  have hle : (c i)⁻¹ ≤ 1 + ∑ j ∈ s, (c j)⁻¹ := by
    have hs := Finset.single_le_sum (f := fun j ↦ (c j)⁻¹)
      (fun j hj ↦ (inv_pos.mpr (hc j hj)).le) hi
    linarith
  have hinv := inv_anti₀ (inv_pos.mpr (hc i hi)) hle
  rwa [inv_inv] at hinv

/-- **EVERY GENERATOR IS IN A CLASS.** -/
theorem exists_class {r : ℕ} {g : Fin r → SchwartzMap Spacetime4 ℂ}
    (hex : ∃ (tLow tHigh : Fin r → ℝ) (R : ℝ), SlabBounds g tLow tHigh R) :
    ∃ n : ℕ, InClass r n g := by
  obtain ⟨tLow, tHigh, R, h⟩ := hex
  obtain ⟨η₁, hη₁, hl₁⟩ := exists_pos_le_of_finite (Finset.univ : Finset (Fin r)) tLow
    (fun k _ ↦ h.2.2.2.2.1 k)
  obtain ⟨η₂, hη₂, hl₂⟩ := exists_pos_le_of_finite
    (Finset.univ.filter (fun p : Fin r × Fin r ↦ p.1 < p.2))
    (fun p ↦ tLow p.2 - tHigh p.1)
    (fun p hp ↦ sub_pos.mpr (h.2.2.2.2.2.2 p.1 p.2 (Finset.mem_filter.mp hp).2))
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (lt_min hη₁ hη₂)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge R
  have hn1 : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left n₁ n₂
  have hn2 : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right n₁ n₂
  have hpos1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
  have hinv : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le hpos1 (by linarith)
  have hη : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ min η₁ η₂ := hinv.trans hn₁.le
  have hRn : R ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1 := by linarith
  refine ⟨max n₁ n₂, tLow, tHigh, ⟨by positivity, h.2.1, fun k v hv ↦ ?_, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (h.2.2.1 k v hv).trans (pow_le_pow_left₀ h.1.le hRn 2)
  · exact (hη.trans (min_le_left _ _)).trans (hl₁ k (Finset.mem_univ k))
  · have h2 : η₂ ≤ tLow j - tHigh i :=
      hl₂ (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    have h3 := hη.trans (min_le_right _ _)
    linarith

/-- The tuples of the class `(r, n)`. -/
def ClassT (r n : ℕ) : Type := {g : Fin r → SchwartzMap Spacetime4 ℂ // InClass r n g}

section ClassData

variable {r n : ℕ}

/-- The lower ends of the slabs of a tuple of the class (a choice). -/
def cLow (g : ClassT r n) : Fin r → ℝ := g.2.choose

/-- The upper ends of the slabs of a tuple of the class (a choice). -/
def cHigh (g : ClassT r n) : Fin r → ℝ := g.2.choose_spec.choose

lemma cSlab (g : ClassT r n) : SlabBounds g.1 (cLow g) (cHigh g) ((n : ℝ) + 1) :=
  g.2.choose_spec.choose_spec.1

lemma cGap (g : ClassT r n) : GapBounds (cLow g) (cHigh g) (1 / ((n : ℝ) + 1)) :=
  g.2.choose_spec.choose_spec.2

/-- The chain of a tuple of the class, with the bounds of the class. -/
def cChain (g : ClassT r n) : SlabOrderedChain4D :=
  chainOfBounds g.1 (cLow g) (cHigh g) ((n : ℝ) + 1) (cSlab g)

/-- The generator of a tuple of the class. -/
def cGen (g : ClassT r n) : PChain := ⟨r, g.1, cLow g, cHigh g, (n : ℝ) + 1, cSlab g⟩

/-- The product function of a tuple of the class. -/
def tens (g : ClassT r n) : SchwartzMap (SpacetimeN r) ℂ :=
  schwartzProdOfCpt r ((n : ℝ) + 1) g.1 (cSlab g).1 (cSlab g).2.2.1

lemma tens_apply (g : ClassT r n) (z : SpacetimeN r) : tens g z = ∏ j : Fin r, g.1 j (z j) := rfl

/-- The reflected product of two tuples of the class, at the order `r + r`. -/
def pairT (g g' : ClassT r n) : OffDiagSchwartzSubmodule (r + r) :=
  timeOrderedOSPairOffDiag (cChain g) (cChain g')

/-- **P2: THE REFLECTED PRODUCT DOES NOT DEPEND ON THE WITNESSES OF THE BOUNDS.** -/
theorem pair_eq_class (a b : ClassT r n) :
    (timeOrderedOSPairOffDiag (cGen a).toChain (cGen b).toChain :
      OffDiagSchwartzSubmodule (r + r)) = pairT a b :=
  Subtype.ext (SchwartzMap.ext fun x ↦ rfl)

lemma prod_left_eq (g : Fin r → SchwartzMap Spacetime4 ℂ) (y : SpacetimeN r) :
    ∏ i : Fin r, reflFn (g (Fin.rev i)) (y i) = ∏ j : Fin r, g j (revRefl r y j) := by
  have h := Equiv.prod_comp Fin.revPerm (fun j : Fin r ↦ g j (revRefl r y j))
  rw [← h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  show reflFn (g (Fin.rev i)) (y i) = g (Fin.rev i) (timeReflEquiv4 (y (Fin.rev (Fin.rev i))))
  rw [reflFn_apply, Fin.rev_rev]

lemma pairT_apply (g g' : ClassT r n) (x : SpacetimeN (r + r)) :
    (pairT g g').1 x =
      tens g (revRefl r (fun i ↦ x (Fin.castAdd r i))) * tens g' (fun j ↦ x (Fin.natAdd r j)) := by
  refine (pair_apply_block (cChain g) (cChain g') x).trans ?_
  show (∏ i : Fin r, reflFn (g.1 (Fin.rev i)) (x (Fin.castAdd r i))) *
      (∏ j : Fin r, g'.1 j (x (Fin.natAdd r j))) = _
  rw [prod_left_eq g.1 (fun i ↦ x (Fin.castAdd r i))]
  rfl

/-- The four reflected products of two tuples, with the signs of a squared difference. -/
def Fq (g g' : ClassT r n) : OffDiagSchwartzSubmodule (r + r) :=
  pairT g g - pairT g g' - pairT g' g + pairT g' g'

lemma Fq_apply (g g' : ClassT r n) (x : SpacetimeN (r + r)) :
    (Fq g g').1 x =
      (tens g (revRefl r (fun i ↦ x (Fin.castAdd r i))) -
          tens g' (revRefl r (fun i ↦ x (Fin.castAdd r i)))) *
        (tens g (fun j ↦ x (Fin.natAdd r j)) - tens g' (fun j ↦ x (Fin.natAdd r j))) := by
  show (pairT g g).1 x - (pairT g g').1 x - (pairT g' g).1 x + (pairT g' g').1 x = _
  rw [pairT_apply, pairT_apply, pairT_apply, pairT_apply]
  ring

lemma Fq_shell (g g' : ClassT r n) (x : SpacetimeN (r + r)) (hx : (Fq g g').1 x ≠ 0) :
    x ∈ offDiagShell4D (r + r) (1 / ((n : ℝ) + 1)) := by
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  by_cases h1 : (pairT g g).1 x ≠ 0
  · exact pair_shell_of_gap (cChain g) (cChain g) hη (cGap g) (cGap g) x h1
  by_cases h2 : (pairT g g').1 x ≠ 0
  · exact pair_shell_of_gap (cChain g) (cChain g') hη (cGap g) (cGap g') x h2
  by_cases h3 : (pairT g' g).1 x ≠ 0
  · exact pair_shell_of_gap (cChain g') (cChain g) hη (cGap g') (cGap g) x h3
  by_cases h4 : (pairT g' g').1 x ≠ 0
  · exact pair_shell_of_gap (cChain g') (cChain g') hη (cGap g') (cGap g') x h4
  exfalso
  apply hx
  show (pairT g g).1 x - (pairT g g').1 x - (pairT g' g).1 x + (pairT g' g').1 x = 0
  rw [not_not.mp h1, not_not.mp h2, not_not.mp h3, not_not.mp h4]
  ring

lemma integral_norm_Fq (g g' : ClassT r n) :
    ∫ x : SpacetimeN (r + r), ‖(Fq g g').1 x‖ =
      (∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) *
        ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖ := by
  have h1 : ∀ x : SpacetimeN (r + r), ‖(Fq g g').1 x‖ =
      (fun y : SpacetimeN r ↦ ‖tens g (revRefl r y) - tens g' (revRefl r y)‖)
          (fun i ↦ x (Fin.castAdd r i)) *
        (fun z : SpacetimeN r ↦ ‖tens g z - tens g' z‖) (fun j ↦ x (Fin.natAdd r j)) := by
    intro x
    rw [Fq_apply, norm_mul]
  have h2 : ∫ x : SpacetimeN (r + r), ‖(Fq g g').1 x‖ =
      ∫ x : Fin (r + r) → Spacetime4,
        (fun y : SpacetimeN r ↦ ‖tens g (revRefl r y) - tens g' (revRefl r y)‖)
            (fun i ↦ x (Fin.castAdd r i)) *
          (fun z : SpacetimeN r ↦ ‖tens g z - tens g' z‖) (fun j ↦ x (Fin.natAdd r j)) :=
    integral_congr_ae (Filter.Eventually.of_forall h1)
  rw [h2]
  refine (integral_block_mul (X := Spacetime4) r r
    (fun y : SpacetimeN r ↦ ‖tens g (revRefl r y) - tens g' (revRefl r y)‖)
    (fun z : SpacetimeN r ↦ ‖tens g z - tens g' z‖)).trans ?_
  congr 1
  exact integral_comp_revRefl r (fun z : SpacetimeN r ↦ ‖tens g z - tens g' z‖)

end ClassData

/-! ## P3. The estimate -/

section Estimate

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The squared distance of the vectors of two generators, in the values of the family. -/
lemma norm_sq_vec_sub (hS : OffDiagOSHyp S) (P Q : PChain) :
    ‖osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1) -
        osEmbed (osDataOfOffDiag hS) (Finsupp.single Q 1)‖ ^ 2 =
      (pairVal S P P - pairVal S P Q - pairVal S Q P + pairVal S Q Q).re := by
  rw [← map_sub (osEmbed (osDataOfOffDiag hS)), osEmbed_norm_sq]
  show form S (Finsupp.single P 1 - Finsupp.single Q 1)
      (Finsupp.single P 1 - Finsupp.single Q 1) = _
  simp only [map_sub, LinearMap.sub_apply, form_single]
  unfold kern
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- **P3: THE ESTIMATE.**  For two generators of one class, the squared distance of their vectors is
at most `B` times the square of the `L¹` distance of their product functions; `B` is the constant
of `l1` at the order `2r` and the width `1/(n + 1)`. -/
theorem norm_sq_class_le (hS : OffDiagOSHyp S) (r n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g g' : ClassT r n,
      ‖osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g) 1) -
          osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g') 1)‖ ^ 2 ≤
        B * (∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) ^ 2 := by
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨B, hB0, hB⟩ := hS.l1 (r + r) hδ
  refine ⟨B, hB0, fun g g' ↦ ?_⟩
  rw [norm_sq_vec_sub hS]
  have e : ∀ a b : ClassT r n, pairVal S (cGen a) (cGen b) = S (r + r) (pairT a b) := fun a b ↦
    congrArg (S (r + r)) (pair_eq_class a b)
  have hval : pairVal S (cGen g) (cGen g) - pairVal S (cGen g) (cGen g') -
      pairVal S (cGen g') (cGen g) + pairVal S (cGen g') (cGen g') = S (r + r) (Fq g g') := by
    rw [e, e, e, e]
    unfold Fq
    rw [map_add, map_sub, map_sub]
  rw [hval]
  have h1 := hB (Fq g g') (fun x hx ↦ Fq_shell g g' x hx)
  rw [integral_norm_Fq] at h1
  calc (S (r + r) (Fq g g')).re ≤ ‖S (r + r) (Fq g g')‖ := Complex.re_le_norm _
    _ ≤ B * ((∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) *
          ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) := h1
    _ = B * (∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) ^ 2 := by ring

/-- **P3, IN THE FORM OF THE STAKE**: `‖[P] − [P']‖² ≤ B·(2m + β)·β`, `m = ∫|G|`, `β = ∫|G − G'|`.
It follows from `norm_sq_class_le`, which is the stronger statement. -/
theorem norm_sq_class_le_staked (hS : OffDiagOSHyp S) (r n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g g' : ClassT r n,
      ‖osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g) 1) -
          osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g') 1)‖ ^ 2 ≤
        B * (2 * (∫ z : SpacetimeN r, ‖tens g z‖) +
            ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖) *
          ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖ := by
  obtain ⟨B, hB0, hB⟩ := norm_sq_class_le hS r n
  refine ⟨B, hB0, fun g g' ↦ (hB g g').trans ?_⟩
  have hm : 0 ≤ ∫ z : SpacetimeN r, ‖tens g z‖ := integral_nonneg fun z ↦ norm_nonneg _
  have hβ : 0 ≤ ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖ :=
    integral_nonneg fun z ↦ norm_nonneg _
  nlinarith [mul_nonneg hB0 (mul_nonneg hm hβ)]

/-! ## P4. Separability -/

/-- The product function of a tuple of the class, as a point of `L¹`. -/
def toL1 {r n : ℕ} (g : ClassT r n) : Lp ℂ 1 (volume : Measure (SpacetimeN r)) :=
  (tens g).toLp 1 volume

lemma dist_toL1 {r n : ℕ} (g g' : ClassT r n) :
    dist (toL1 g) (toL1 g') = ∫ z : SpacetimeN r, ‖tens g z - tens g' z‖ := by
  have h : toL1 g - toL1 g' = (tens g - tens g').toLp 1 volume :=
    (map_sub (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN r)))
      (tens g) (tens g')).symm
  rw [dist_eq_norm, h]
  exact SchwartzMap.norm_toLp_one

/-- **P4: THE VECTORS OF THE GENERATORS OF ONE CLASS FORM A SEPARABLE SET.** -/
theorem isSeparable_class (hS : OffDiagOSHyp S) (r n : ℕ) :
    TopologicalSpace.IsSeparable (Set.range fun g : ClassT r n ↦
      osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g) 1)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨B, hB0, hB⟩ := norm_sq_class_le hS r n
  have hsep : TopologicalSpace.IsSeparable
      (Set.range (toL1 : ClassT r n → Lp ℂ 1 (volume : Measure (SpacetimeN r)))) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨t, hts, htc, hst⟩ := hsep.exists_countable_dense_subset
  have hpre : ∀ τ : t, ∃ g : ClassT r n, toL1 g = τ.1 := fun τ ↦ hts τ.2
  choose pre hpre' using hpre
  have : Countable t := htc.to_subtype
  refine ⟨Set.range fun τ : t ↦
    osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen (pre τ)) 1), Set.countable_range _, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hB1 : 0 < B + 1 := by linarith
  have hδ0 : 0 < ε / (B + 1) := div_pos hε hB1
  have hδB : B * (ε / (B + 1)) ^ 2 < ε ^ 2 := by
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hB1 2)]
    have he : 0 < ε ^ 2 := pow_pos hε 2
    have hq : 0 < B ^ 2 + B + 1 := by nlinarith [sq_nonneg B]
    nlinarith [mul_pos he hq]
  have hmem : toL1 g ∈ closure t := hst ⟨g, rfl⟩
  obtain ⟨τ, hτt, hτd⟩ := Metric.mem_closure_iff.mp hmem (ε / (B + 1)) hδ0
  refine ⟨_, ⟨⟨τ, hτt⟩, rfl⟩, ?_⟩
  have hd : dist (toL1 g) (toL1 (pre ⟨τ, hτt⟩)) < ε / (B + 1) := by
    rw [hpre' ⟨τ, hτt⟩]
    exact hτd
  rw [dist_toL1] at hd
  have hle := hB g (pre ⟨τ, hτt⟩)
  have hβ0 : 0 ≤ ∫ z : SpacetimeN r, ‖tens g z - tens (pre ⟨τ, hτt⟩) z‖ :=
    integral_nonneg fun z ↦ norm_nonneg _
  have h2 : ‖osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g) 1) -
      osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen (pre ⟨τ, hτt⟩)) 1)‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt
      (hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hd.le 2) hB0)) hδB
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **P4: THE VECTORS OF ALL THE GENERATORS FORM A SEPARABLE SET.** -/
theorem isSeparable_generators (hS : OffDiagOSHyp S) :
    TopologicalSpace.IsSeparable (Set.range fun P : PChain ↦
      osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1)) := by
  have hU : TopologicalSpace.IsSeparable (⋃ p : ℕ × ℕ, Set.range fun g : ClassT p.1 p.2 ↦
      osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen g) 1)) :=
    TopologicalSpace.IsSeparable.iUnion fun p ↦ isSeparable_class hS p.1 p.2
  refine hU.mono ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨n, hn⟩ := exists_class P.hex
  refine Set.mem_iUnion.mpr ⟨(P.r, n), ⟨⟨P.f, hn⟩, ?_⟩⟩
  have e : cGen (⟨P.f, hn⟩ : ClassT P.r n) = P := by
    cases P with
    | mk r f hex => exact PChain.eq_of_f rfl
  show osEmbed (osDataOfOffDiag hS) (Finsupp.single (cGen (⟨P.f, hn⟩ : ClassT P.r n)) 1) =
    osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1)
  rw [e]

end Estimate

/-- The embedding of the combinations has a dense range in the space of the datum. -/
lemma denseRange_osEmbed {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E) :
    DenseRange (osEmbed D) := by
  have h1 : DenseRange ((↑) : OSQuot D → OSHilbert D) := UniformSpace.Completion.denseRange_coe
  have h2 : Function.Surjective (Submodule.Quotient.mk : E → OSQuot D) :=
    Submodule.Quotient.mk_surjective _
  exact h1.comp h2.denseRange (UniformSpace.Completion.continuous_coe _)

section Space

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **P4: THE SPACE OF THE DATUM OF A FAMILY WITH THE FOUR PROPERTIES IS SEPARABLE.** -/
theorem separableSpace_osHilbert (hS : OffDiagOSHyp S) :
    TopologicalSpace.SeparableSpace (OSHilbert (osDataOfOffDiag hS)) := by
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range fun P : PChain ↦
        osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1)) :
        Set (OSHilbert (osDataOfOffDiag hS))) :=
    (isSeparable_generators hS).span
  have hrange : Set.range (osEmbed (osDataOfOffDiag hS)) ⊆
      (Submodule.span ℝ (Set.range fun P : PChain ↦
        osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1)) :
        Set (OSHilbert (osDataOfOffDiag hS))) := by
    rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | single P a =>
      have e : Finsupp.single P a = a • Finsupp.single P (1 : ℝ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  have hdense : Dense (Submodule.span ℝ (Set.range fun P : PChain ↦
        osEmbed (osDataOfOffDiag hS) (Finsupp.single P 1)) :
        Set (OSHilbert (osDataOfOffDiag hS))) :=
    (denseRange_osEmbed (osDataOfOffDiag hS)).mono hrange
  exact hdense.isSeparable_iff.mp hspan

end Space

/-! ## The complexification of a separable space is separable -/

lemma continuous_cxMk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Continuous (fun p : H × H ↦ (⟨p.1, p.2⟩ : Cx H)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by positivity, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq] at hq
  have h1 : dist q.1 p.1 < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hq
  have h2 : dist q.2 p.2 < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq
  rw [dist_eq_norm] at h1 h2 ⊢
  have h3 := Cx.norm_le_re_add_im ((⟨q.1, q.2⟩ : Cx H) - ⟨p.1, p.2⟩)
  have e1 : ((⟨q.1, q.2⟩ : Cx H) - ⟨p.1, p.2⟩).re = q.1 - p.1 := rfl
  have e2 : ((⟨q.1, q.2⟩ : Cx H) - ⟨p.1, p.2⟩).im = q.2 - p.2 := rfl
  rw [e1, e2] at h3
  linarith

instance separableSpace_cx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace (Cx H) := by
  have hsurj : Function.Surjective (fun p : H × H ↦ (⟨p.1, p.2⟩ : Cx H)) :=
    fun u ↦ ⟨(u.re, u.im), rfl⟩
  exact hsurj.denseRange.separableSpace continuous_cxMk

/-! ## P5. The bundled term -/

section Bundle

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **P4: THE COMPLEXIFIED SPACE OF THE DATUM IS SEPARABLE.** -/
theorem separableSpace_osHilbertC (hS : OffDiagOSHyp S) :
    TopologicalSpace.SeparableSpace (OSHilbertC (osDataOfOffDiag hS)) := by
  have := separableSpace_osHilbert hS
  exact separableSpace_cx

/-- **P5: THE FIELD `H` OF THE TARGET ON THE SPACE OF THE DATUM**: the bundled separable complete
complex Hilbert space whose carrier is the complexified Osterwalder-Schrader space of the datum of
a family with the four properties. -/
def osSeparableHilbert (hS : OffDiagOSHyp S) : SeparableComplexHilbert :=
  haveI := separableSpace_osHilbertC hS
  ⟨OSHilbertC (osDataOfOffDiag hS)⟩

theorem osSeparableHilbert_carrier (hS : OffDiagOSHyp S) :
    (osSeparableHilbert hS).carrier = OSHilbertC (osDataOfOffDiag hS) := rfl

end Bundle

/-- The vacuum of the complexified space has the norm `1`. -/
theorem norm_osVacuumC {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E) :
    ‖osVacuumC D‖ = 1 := by
  unfold osVacuumC
  rw [Cx.norm_ofReal, osVacuum_norm]

/-! ## N⁗. The other side: a datum whose space is not separable -/

section Control

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The datum of a real inner product space with a unit vector: the form is the inner product and
the shift is the identity.  It is a datum (`OSData`); it is not the datum of a family. -/
def flatData (u : K) (hu : ‖u‖ = 1) : OSData K where
  S := innerₗ K
  S_symm := fun x y ↦ real_inner_comm y x
  S_nonneg := fun x ↦ real_inner_self_nonneg
  u0 := u
  S_u0 := by
    show inner ℝ u u = 1
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  shift := fun _ ↦ LinearMap.id
  shift_zero := fun _ ↦ rfl
  shift_add := fun _ _ _ ↦ rfl
  shift_u0 := fun _ ↦ rfl
  shift_symm := fun _ _ _ ↦ rfl
  shift_bdd := fun x ↦ ⟨inner ℝ x x, real_inner_self_nonneg, fun _ ↦ le_rfl⟩

/-- The embedding of the flat datum keeps the norm. -/
lemma norm_osEmbed_flat (u : K) (hu : ‖u‖ = 1) (x : K) :
    ‖osEmbed (flatData u hu) x‖ = ‖x‖ := by
  have h := osEmbed_norm_sq (flatData u hu) x
  have h2 : (flatData u hu).S x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  rw [h2] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- If the space of the flat datum is separable, so is the space it was made of. -/
theorem separable_of_flat (u : K) (hu : ‖u‖ = 1)
    (h : TopologicalSpace.SeparableSpace (OSHilbert (flatData u hu))) :
    TopologicalSpace.SeparableSpace K := by
  have hiso : Isometry (osEmbed (flatData u hu)) :=
    AddMonoidHomClass.isometry_of_norm (osEmbed (flatData u hu)) (norm_osEmbed_flat u hu)
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (OSHilbert (flatData u hu))) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  have hpre := hiso.isUniformInducing.isInducing.isSeparable_preimage hsep
  rw [Set.preimage_univ] at hpre
  exact TopologicalSpace.isSeparable_univ_iff.mp hpre

end Control

/-- `ℓ²` over the real numbers as an index set is not separable: its coordinate vectors are at the
distance `√2` from each other. -/
theorem not_separable_l2Real :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := by
  intro hsep
  have hnorm : ∀ t : ℝ, ‖(lp.single 2 t (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2)‖ = 1 := fun t ↦ by
    have h := lp.norm_single (E := fun _ : ℝ ↦ ℝ) (p := 2) (by norm_num) t (1 : ℝ)
    rw [norm_one] at h
    exact h
  have hinner : ∀ s t : ℝ, s ≠ t →
      inner ℝ (lp.single 2 s (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2) (lp.single 2 t (1 : ℝ)) = 0 := by
    intro s t hst
    have h1 := lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℝ ↦ ℝ) s (1 : ℝ)
      (lp.single 2 t (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2)
    have h2 : (lp.single 2 t (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2) s = 0 :=
      lp.single_apply_ne (E := fun _ : ℝ ↦ ℝ) 2 t (1 : ℝ) hst
    rw [h1, h2, inner_zero_right]
  have hdist : ∀ s t : ℝ, s ≠ t → (1 : ℝ) ≤
      dist (lp.single 2 s (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2) (lp.single 2 t (1 : ℝ)) := by
    intro s t hst
    rw [dist_eq_norm]
    have h := norm_sub_sq_real (lp.single 2 s (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2)
      (lp.single 2 t (1 : ℝ))
    rw [hnorm s, hnorm t, hinner s t hst] at h
    have h0 := norm_nonneg
      ((lp.single 2 s (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2) - lp.single 2 t (1 : ℝ))
    nlinarith
  have hdisj : (Set.univ : Set ℝ).PairwiseDisjoint
      (fun t : ℝ ↦ Metric.ball (lp.single 2 t (1 : ℝ) : lp (fun _ : ℝ ↦ ℝ) 2) (1 / 2)) := by
    intro s _ t _ hst
    exact Metric.ball_disjoint_ball (by
      have := hdist s t hst
      linarith)
  have hc := hdisj.countable_of_isOpen (fun t _ ↦ Metric.isOpen_ball)
    (fun t _ ↦ ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  exact Cardinal.not_countable_real hc

/-- A unit vector of `ℓ²` over the real numbers. -/
def l2RealUnit : lp (fun _ : ℝ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)

lemma norm_l2RealUnit : ‖l2RealUnit‖ = 1 := by
  unfold l2RealUnit
  have h := lp.norm_single (E := fun _ : ℝ ↦ ℝ) (p := 2) (by norm_num) (0 : ℝ) (1 : ℝ)
  rw [norm_one] at h
  exact h

/-- **N⁗: A DATUM WHOSE SPACE IS NOT SEPARABLE.**  The flat datum of `ℓ²` over the real numbers:
uncountably many orthonormal generators and the identity shift.  Separability is not a property of
every datum; for the datum of a family it comes from the fourth property. -/
theorem not_separable_flat :
    ¬ TopologicalSpace.SeparableSpace (OSHilbert (flatData l2RealUnit norm_l2RealUnit)) :=
  fun h ↦ not_separable_l2Real (separable_of_flat l2RealUnit norm_l2RealUnit h)

/-! ## P5. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **P5 (page section 42): THE FIELD `H` ON A3'S LIMIT.**  On the hypotheses of A3 and nothing
more, on A3's one subsequence: the complexified space of the datum of the limit is the carrier of a
term of `SeparableComplexHilbert`, and its vacuum has the norm `1`.  The statement adds no
hypothesis to A3.  None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_separable_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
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
          (∃ H : SeparableComplexHilbert, H.carrier = OSHilbertC (osDataOfOffDiag hS)) ∧
          ‖osVacuumC (osDataOfOffDiag hS)‖ = 1 ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ⟨osSeparableHilbert hS, rfl⟩,
    norm_osVacuumC (osDataOfOffDiag hS), hψ⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.isSeparable_class
#print axioms Aperanton.OffDiagOSDatum.isSeparable_generators
#print axioms Aperanton.OffDiagOSDatum.separableSpace_osHilbert
#print axioms Aperanton.OffDiagOSDatum.separableSpace_osHilbertC
#print axioms Aperanton.OffDiagOSDatum.osSeparableHilbert
#print axioms Aperanton.OffDiagOSDatum.norm_osVacuumC
#print axioms Aperanton.OffDiagOSDatum.integral_block_mul
#print axioms Aperanton.OffDiagOSDatum.integral_comp_revRefl
#print axioms Aperanton.OffDiagOSDatum.pair_shell_of_gap
#print axioms Aperanton.OffDiagOSDatum.exists_class
#print axioms Aperanton.OffDiagOSDatum.pair_eq_class
#print axioms Aperanton.OffDiagOSDatum.norm_sq_class_le
#print axioms Aperanton.OffDiagOSDatum.separable_of_flat
#print axioms Aperanton.OffDiagOSDatum.not_separable_l2Real
#print axioms Aperanton.OffDiagOSDatum.not_separable_flat
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_separable_ball
#print axioms Aperanton.OffDiagOSDatum.norm_sq_class_le_staked
