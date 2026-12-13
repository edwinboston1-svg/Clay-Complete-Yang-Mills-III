/-
  Aperanton/SUNCompactSimpleLieGroup4D.lean — ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module YM-4:
    Concrete Matrix Topological Lie Groups `SU(N)` (`SUNGroup N`, `N ≥ 2`) and QCD `SU(3)` (`SU3Group`),
    Explicit `2 × 2` `SU(2)` Block Embeddings, Fundamental Subspace Irreducibility for All `N ≥ 2`,
    Exact `μ_N` Center Characterization (`#Z(SU(N)) = N`, `#Z(SU(3)) = 3`),
    Givens `SU(2)` Column Reduction, Path-Connectedness, Maximal-Torus Conjugacy,
    Normal-Subgroup Simplicity Dichotomy, `PSU(N)` Adjoint Simplicity,
    Inhabitation of `IsCompactConnectedSimpleLieGroup (SUNGroup N)` & `SU3Group`,
    and Two-Sided Refusals of Abelian `SU(1)` and Semisimple Product `SU(3) × SU(2)`.

  Serves: `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md` (`70669b0a34`), YM-4.
  Scope Note (Law 51):
    Classical compact Lie-group structure theory (`SU(N)`, Schur's lemma, Givens column reduction,
    maximal-torus conjugacy, and Iwasawa/Artin `PSU(N)` simplicity) carries `W = 0`; the earning is
    the complete kernel-verified formalization for all `N ≥ 2` and concrete QCD `SU(3)` coupled to
    the 4D lattice gauge carrier (`CompactNonAbelianGaugeCarrier`, `InterfaceICrit`) and continuum
    target group predicate (`IsCompactConnectedSimpleLieGroup`). The uniform 4D continuum non-Abelian
    mass-gap bound (`UNB`) remains an explicit typed hypothesis downstream and is not claimed here.
-/
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.hashCommand false

namespace Aperanton.SUNCompactSimpleLieGroup4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs
open scoped RealInnerProductSpace BigOperators ENNReal unitInterval

noncomputable section

/-! ## Section 1. Concrete Matrix Topological Group `SUNGroup N` (`U ∈ unitaryGroup (Fin N) ℂ`, `det U = 1`) -/

instance instSecondCountableMatrixFin (N : ℕ) :
    SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))

/-- Every entry of a unitary `N × N` complex matrix lies in the closed unit disk `‖A i j‖ ≤ 1`. -/
lemma norm_entry_le_one_of_mem_unitaryGroup {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (i j : Fin N) : ‖A i j‖ ≤ 1 := by
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have hdiag := congrFun (congrFun hAA i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  rw [Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ k : Fin N, (A i k * star (A i k)).re = ‖A i k‖ ^ 2 := fun k ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hsq_le : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖A i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (A i j)]

/-- Explicit compactness of `Matrix.unitaryGroup (Fin N) ℂ` for every `N : ℕ` as a closed subset
    of the entrywise closed unit-ball product `(Metric.closedBall (0 : ℂ) 1).matrix`. -/
lemma isCompact_unitaryGroup_fin (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        {A | star A * A = 1 ∧ A * star A = 1} := by
      ext A
      exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix hclosed fun A hA i j ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_mem_unitaryGroup hA i j

instance instCompactSpaceUnitaryFin (N : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup_fin N)

/-- Concrete continuous compact matrix group `SU(N)` realized as the subgroup of
    `Matrix.unitaryGroup (Fin N) ℂ` of determinant `1`. -/
def sunSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {U | (U : Matrix (Fin N) (Fin N) ℂ).det = 1}
  one_mem' := by simp
  mul_mem' {U V} hU hV := by
    change ((U * V : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det = 1
    rw [Submonoid.coe_mul, Matrix.det_mul, hU, hV, mul_one]
  inv_mem' {U} hU := by
    change ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).det = 1
    have hmul : ((U : Matrix (Fin N) (Fin N) ℂ) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)).det = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Matrix.det_one]
    rw [Matrix.det_mul, hU, one_mul] at hmul
    exact hmul

/-- The topological matrix Lie group `SU(N)` for arbitrary `N : ℕ`. -/
abbrev SUNGroup (N : ℕ) : Type := sunSubgroup N

/-- Concrete QCD gauge group `SU(3)`. -/
abbrev SU3Group : Type := SUNGroup 3

@[ext]
lemma sun_ext {N : ℕ} {g h : SUNGroup N}
    (heq : (g.1.1 : Matrix (Fin N) (Fin N) ℂ) = h.1.1) : g = h :=
  Subtype.ext (Subtype.ext heq)

@[simp]
lemma sun_coe_one (N : ℕ) :
    ((1 : SUNGroup N).1.1 : Matrix (Fin N) (Fin N) ℂ) = 1 := rfl

@[simp]
lemma sun_coe_mul {N : ℕ} (g h : SUNGroup N) :
    ((g * h).1.1 : Matrix (Fin N) (Fin N) ℂ) = g.1.1 * h.1.1 := rfl

@[simp]
lemma sun_coe_inv {N : ℕ} (g : SUNGroup N) :
    ((g⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ) = (g.1.1 : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have h1 : (g⁻¹).1.1 * g.1.1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    change ((g⁻¹ * g).1.1 : Matrix (Fin N) (Fin N) ℂ) = 1
    simp
  have hu : (g.1.1 : Matrix (Fin N) (Fin N) ℂ) * (g.1.1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp g.1.2
  calc ((g⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ)
      = (g⁻¹).1.1 * (g.1.1 * (g.1.1)ᴴ) := by rw [hu, Matrix.mul_one]
    _ = ((g⁻¹).1.1 * g.1.1) * (g.1.1)ᴴ := by rw [← Matrix.mul_assoc]
    _ = (g.1.1)ᴴ := by rw [h1, Matrix.one_mul]

@[simp]
lemma sun_det {N : ℕ} (g : SUNGroup N) :
    (g.1.1 : Matrix (Fin N) (Fin N) ℂ).det = 1 := g.2

lemma sun_mul_conjTranspose {N : ℕ} (g : SUNGroup N) :
    (g.1.1 : Matrix (Fin N) (Fin N) ℂ) * (g.1.1)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp g.1.2

lemma sun_conjTranspose_mul {N : ℕ} (g : SUNGroup N) :
    (g.1.1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * g.1.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp g.1.2).1

lemma isClosed_sunSubgroup (N : ℕ) :
    IsClosed (sunSubgroup N : Set (Matrix.unitaryGroup (Fin N) ℂ)) := by
  change IsClosed {U : Matrix.unitaryGroup (Fin N) ℂ | (U : Matrix (Fin N) (Fin N) ℂ).det = 1}
  exact isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const

instance (priority := 10000) instGroupSUNGroup (N : ℕ) : Group (SUNGroup N) :=
  Subgroup.toGroup (sunSubgroup N)

instance (priority := 10000) instMonoidSUNGroup (N : ℕ) : Monoid (SUNGroup N) :=
  (instGroupSUNGroup N).toMonoid

instance (priority := 10000) instMulOneClassSUNGroup (N : ℕ) : MulOneClass (SUNGroup N) :=
  (instMonoidSUNGroup N).toMulOneClass

instance instCompactSpaceSUNGroup (N : ℕ) : CompactSpace (SUNGroup N) :=
  isCompact_iff_compactSpace.mp (isClosed_sunSubgroup N).isCompact

instance instT2SpaceSUNGroup (N : ℕ) : T2Space (SUNGroup N) :=
  inferInstance

instance instIsTopologicalGroupSUNGroup (N : ℕ) : IsTopologicalGroup (SUNGroup N) :=
  inferInstance

instance instSecondCountableSUNGroup (N : ℕ) : SecondCountableTopology (SUNGroup N) := by
  have emb : Topology.IsInducing (fun g : SUNGroup N ↦ (g.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology

instance instMeasurableSpaceSUNGroup (N : ℕ) : MeasurableSpace (SUNGroup N) :=
  borel (SUNGroup N)

instance instBorelSpaceSUNGroup (N : ℕ) : BorelSpace (SUNGroup N) := ⟨rfl⟩

/-- Canonical multiplicative isomorphism `SU2Group ≃* SUNGroup 2` identifying the `SU(2)` subgroup
    of `LatticeGaugeModel4D` with the `N = 2` member of the `SUNGroup` family. -/
def su2EquivSUN2 : SU2Group ≃* SUNGroup 2 where
  toFun g := ⟨g.1, g.2⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `SUNGroup 0` is trivial (`Subsingleton`). -/
instance instSubsingletonSUN0 : Subsingleton (SUNGroup 0) :=
  ⟨fun g h ↦ sun_ext (by ext i; exact i.elim0)⟩

/-- `SUNGroup 1` (`SU(1) = {I_1}`) is trivial (`Subsingleton`): `det [u_{00}] = u_{00} = 1`. -/
instance instSubsingletonSUN1 : Subsingleton (SUNGroup 1) := by
  refine ⟨fun g h ↦ sun_ext ?_⟩
  have hg : g.1.1 0 0 = 1 := by
    have hd := sun_det g
    rwa [Matrix.det_fin_one] at hd
  have hh : h.1.1 0 0 = 1 := by
    have hd := sun_det h
    rwa [Matrix.det_fin_one] at hd
  ext i j
  fin_cases i
  fin_cases j
  exact hg.trans hh.symm

theorem sun1_eq_one (g : SUNGroup 1) : g = 1 :=
  Subsingleton.elim g 1

theorem sun1_mul_comm (g h : SUNGroup 1) : g * h = h * g :=
  Subsingleton.elim (g * h) (h * g)

/-! ## Section 2. Explicit `2 × 2` Block Embeddings `embedSU2InSUN : SU2Group →* SUNGroup N` -/

/-- Complement index subtype `{k : Fin N // k ≠ i ∧ k ≠ j}` for a distinct index pair `(i, j)`. -/
abbrev ComplPair {N : ℕ} (i j : Fin N) : Type :=
  {k : Fin N // k ≠ i ∧ k ≠ j}

/-- Explicit bijection `Fin 2 ⊕ ComplPair i j ≃ Fin N` sending `inl 0 ↦ i`, `inl 1 ↦ j`,
    and `inr k ↦ k.1`. -/
def blockEquiv {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    Fin 2 ⊕ ComplPair i j ≃ Fin N where
  toFun
    | Sum.inl a => if a = 0 then i else j
    | Sum.inr k => k.1
  invFun k :=
    if hki : k = i then Sum.inl 0
    else if hkj : k = j then Sum.inl 1
    else Sum.inr ⟨k, ⟨hki, hkj⟩⟩
  left_inv x := by
    rcases x with a | ⟨k, hki, hkj⟩
    · fin_cases a
      · simp
      · simp [hne.symm]
    · simp [hki, hkj]
  right_inv k := by
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

/-- Embeds a `2 × 2` matrix `A` into `Matrix (Fin N) (Fin N) ℂ` on rows/columns `(i, j)` (`i ≠ j`)
    and `1` on the complementary diagonal `ComplPair i j`. -/
def embedMat2x2 {N : ℕ} (i j : Fin N) (hne : i ≠ j) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.reindex (blockEquiv i j hne) (blockEquiv i j hne)
    (Matrix.fromBlocks A 0 0 (1 : Matrix (ComplPair i j) (ComplPair i j) ℂ))

/-- Exact entrywise formula for `embedMat2x2 i j hne A`. -/
lemma embedMat2x2_apply {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin N) :
    embedMat2x2 i j hne A r c =
      if r = i then (if c = i then A 0 0 else if c = j then A 0 1 else 0)
      else if r = j then (if c = i then A 1 0 else if c = j then A 1 1 else 0)
      else if r = c then 1 else 0 := by
  simp only [embedMat2x2, Matrix.reindex_apply, Matrix.submatrix_apply, blockEquiv,
    Equiv.coe_fn_symm_mk]
  by_cases hri : r = i
  · by_cases hci : c = i
    · simp [hri, hci, hne, hne.symm]
    · by_cases hcj : c = j
      · simp [hri, hci, hcj, hne, hne.symm]
      · simp [hri, hci, hcj, hne, hne.symm]
  · by_cases hrj : r = j
    · by_cases hci : c = i
      · simp [hri, hrj, hci, hne, hne.symm]
      · by_cases hcj : c = j
        · simp [hri, hrj, hci, hcj, hne, hne.symm]
        · simp [hri, hrj, hci, hcj, hne, hne.symm]
    · by_cases hci : c = i
      · have hrc : r ≠ c := by rintro rfl; exact hri hci
        simp [hri, hrj, hci, hrc, hne, hne.symm]
      · by_cases hcj : c = j
        · have hrc : r ≠ c := by rintro rfl; exact hrj hcj
          simp [hri, hrj, hci, hcj, hrc, hne, hne.symm]
        · simp only [hri, hrj, hci, hcj, ↓reduceDIte, ↓reduceIte,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.mk.injEq]

@[simp]
lemma embedMat2x2_one {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    embedMat2x2 i j hne 1 = 1 := by
  simp [embedMat2x2, Matrix.fromBlocks_one]

lemma embedMat2x2_mul {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedMat2x2 i j hne (A * B) = embedMat2x2 i j hne A * embedMat2x2 i j hne B := by
  simp only [embedMat2x2, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma embedMat2x2_conjTranspose {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedMat2x2 i j hne A)ᴴ = embedMat2x2 i j hne Aᴴ := by
  simp only [embedMat2x2, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]

lemma embedMat2x2_det {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedMat2x2 i j hne A).det = A.det := by
  simp only [embedMat2x2]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Matrix-vector action of `embedMat2x2 i j hne A` on `v : Fin N → ℂ`. -/
lemma embedMat2x2_mulVec_apply {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin N → ℂ) (r : Fin N) :
    (embedMat2x2 i j hne A *ᵥ v) r =
      if r = i then A 0 0 * v i + A 0 1 * v j
      else if r = j then A 1 0 * v i + A 1 1 * v j
      else v r := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hri : r = i
  · subst hri
    have hterm : ∀ c : Fin N, embedMat2x2 r j hne A r c * v c =
        if c = r then A 0 0 * v r else if c = j then A 0 1 * v j else 0 := by
      intro c
      rw [embedMat2x2_apply]
      by_cases hcr : c = r
      · subst hcr; simp
      · by_cases hcj : c = j
        · subst hcj; simp [hcr]
        · simp [hcr, hcj]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
    simp only [hne.symm, ↓reduceIte]
    have hzero : ∑ x ∈ (Finset.univ.erase r).erase j,
        (if x = r then A 0 0 * v r else if x = j then A 0 1 * v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxr, hxj]
    rw [hzero, add_zero]
  · by_cases hrj : r = j
    · subst hrj
      have hterm : ∀ c : Fin N, embedMat2x2 i r hne A r c * v c =
          if c = i then A 1 0 * v i else if c = r then A 1 1 * v r else 0 := by
        intro c
        rw [embedMat2x2_apply]
        by_cases hci : c = i
        · subst hci; simp [hne.symm]
        · by_cases hcr : c = r
          · subst hcr; simp [hne.symm, hci]
          · simp [hne.symm, hci, hcr]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r⟩)]
      simp only [hne.symm, ↓reduceIte]
      have hzero : ∑ x ∈ (Finset.univ.erase i).erase r,
          (if x = i then A 1 0 * v i else if x = r then A 1 1 * v r else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxr : x ≠ r := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxr]
      rw [hzero, add_zero]
    · simp only [hri, hrj, ↓reduceIte]
      have hterm : ∀ c : Fin N, embedMat2x2 i j hne A r c * v c =
          if c = r then v r else 0 := by
        intro c
        rw [embedMat2x2_apply]
        simp only [hri, hrj, ↓reduceIte]
        by_cases hcr : c = r
        · subst hcr; simp
        · simp [Ne.symm hcr, hcr]
      simp_rw [hterm]
      simp

/-- Explicit `2 × 2` block monoid homomorphism `embedSU2InSUN i j hij : SU2Group →* SUNGroup N`
    placing `g ∈ SU(2)` in rows/columns `(i, j)` (`i < j`) and `1` on all other diagonal entries. -/
def embedSU2InSUN {N : ℕ} (i j : Fin N) (hij : i < j) : SU2Group →* SUNGroup N where
  toFun g :=
    ⟨⟨embedMat2x2 i j hij.ne g.1.1, by
        have hu : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * (g.1.1)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp g.1.2
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, embedMat2x2_conjTranspose,
          ← embedMat2x2_mul, hu, embedMat2x2_one]⟩,
      by
        change (embedMat2x2 i j hij.ne g.1.1).det = 1
        rw [embedMat2x2_det, sun_det ⟨g.1, g.2⟩]⟩
  map_one' := sun_ext (embedMat2x2_one i j hij.ne)
  map_mul' g h := sun_ext (embedMat2x2_mul i j hij.ne g.1.1 h.1.1)

@[simp]
lemma embedSU2InSUN_val {N : ℕ} (i j : Fin N) (hij : i < j) (g : SU2Group) :
    ((embedSU2InSUN i j hij g).1.1 : Matrix (Fin N) (Fin N) ℂ) =
      embedMat2x2 i j hij.ne g.1.1 := rfl

/-- `embedSU2InSUN i j hij` is continuous for every `i < j` in `Fin N`. -/
theorem continuous_embedSU2InSUN {N : ℕ} (i j : Fin N) (hij : i < j) :
    Continuous (embedSU2InSUN i j hij) := by
  have hind : Topology.IsInducing
      (fun g : SUNGroup N ↦ (g.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  have hsu2 : Continuous (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine continuous_matrix fun r c ↦ ?_
  dsimp only [Function.comp_def]
  have heq : (fun g : SU2Group ↦ (embedSU2InSUN i j hij g).1.1 r c) =
      fun g : SU2Group ↦
        if r = i then (if c = i then g.1.1 0 0 else if c = j then g.1.1 0 1 else 0)
        else if r = j then (if c = i then g.1.1 1 0 else if c = j then g.1.1 1 1 else 0)
        else if r = c then 1 else 0 :=
    funext fun g ↦ embedMat2x2_apply i j hij.ne g.1.1 r c
  rw [heq]
  by_cases hri : r = i
  · by_cases hci : c = i
    · simp only [hri, hci, hij.ne, hij.ne.symm, ↓reduceIte]
      exact (continuous_apply 0).comp ((continuous_apply 0).comp hsu2)
    · by_cases hcj : c = j
      · simp only [hri, hci, hcj, hij.ne, hij.ne.symm, ↓reduceIte]
        exact (continuous_apply 1).comp ((continuous_apply 0).comp hsu2)
      · simp only [hri, hci, hcj, hij.ne, hij.ne.symm, ↓reduceIte]
        exact continuous_const
  · by_cases hrj : r = j
    · by_cases hci : c = i
      · simp only [hri, hrj, hci, hij.ne, hij.ne.symm, ↓reduceIte]
        exact (continuous_apply 0).comp ((continuous_apply 1).comp hsu2)
      · by_cases hcj : c = j
        · simp only [hri, hrj, hci, hcj, hij.ne, hij.ne.symm, ↓reduceIte]
          exact (continuous_apply 1).comp ((continuous_apply 1).comp hsu2)
        · simp only [hri, hrj, hci, hcj, hij.ne, hij.ne.symm, ↓reduceIte]
          exact continuous_const
    · simp only [hri, hrj, ↓reduceIte]
      exact continuous_const

/-- `embedSU2InSUN i j hij` is injective (`SU(2) ↪ SU(N)`). -/
theorem embedSU2InSUN_injective {N : ℕ} (i j : Fin N) (hij : i < j) :
    Function.Injective (embedSU2InSUN i j hij) := by
  intro g h heq
  have hm := congrArg (fun x : SUNGroup N ↦ (x.1.1 : Matrix (Fin N) (Fin N) ℂ)) heq
  have h00 := congrFun (congrFun hm i) i
  have h01 := congrFun (congrFun hm i) j
  have h10 := congrFun (congrFun hm j) i
  have h11 := congrFun (congrFun hm j) j
  simp only [embedSU2InSUN_val, embedMat2x2_apply, hij.ne, hij.ne.symm, ↓reduceIte] at h00 h01 h10 h11
  rw [Aperanton.LatticeGaugeModel4D.su2_ext_iff]
  ext a b
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-! ## Section 3. Fundamental Representation, Subspace Irreducibility for All `N ≥ 2`, QCD `SU(3)` Carrier, & `SU(1)` Refusal -/

/-- Fundamental `N`-dimensional continuous unitary representation of `SUNGroup N`. -/
def sunFundRep (N : ℕ) : ContUnitaryRep (SUNGroup N) N where
  ρ g := (g.1.1 : Matrix (Fin N) (Fin N) ℂ)
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := sun_mul_conjTranspose g
  ρ_cont i j := by
    have h1 : Continuous (fun g : SUNGroup N ↦ (g.1.1 : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_apply j).comp ((continuous_apply i).comp h1)

/-- Fundamental 3-dimensional continuous unitary representation of QCD `SU3Group`. -/
abbrev su3FundRep : ContUnitaryRep SU3Group 3 := sunFundRep 3

/-- Helper: given an invariant subspace `W` of `sunFundRep N`, `i < j` in `Fin N`, and `v ∈ W`,
    the two-coordinate projection `(v i) • Pi.single i 1 + (v j) • Pi.single j 1` and individual
    scaled basis vectors `(v i) • Pi.single i 1`, `(v j) • Pi.single j 1` all belong to `W`. -/
private lemma sun_coord_proj_mem_of_lt {N : ℕ}
    {W : Submodule ℂ (Fin N → ℂ)} (hW : IsGInvariantSubspace (sunFundRep N) W)
    {i j : Fin N} (hij : i < j) {v : Fin N → ℂ} (hv : v ∈ W) :
    (v i) • (Pi.single i (1 : ℂ) : Fin N → ℂ) ∈ W ∧
      (v j) • (Pi.single j (1 : ℂ) : Fin N → ℂ) ∈ W := by
  let gSign : SUNGroup N := embedSU2InSUN i j hij su2NegOne
  have hsign_mem : (sunFundRep N).ρ gSign *ᵥ v ∈ W := hW gSign v hv
  -- `w := (1/2) • (v - gSign *ᵥ v)` isolates coordinates `i` and `j`
  let w : Fin N → ℂ := (2 : ℂ)⁻¹ • (v - (sunFundRep N).ρ gSign *ᵥ v)
  have hw_mem : w ∈ W := W.smul_mem (2 : ℂ)⁻¹ (W.sub_mem hv hsign_mem)
  have hw_eval : ∀ r : Fin N, w r = if r = i then v i else if r = j then v j else 0 := by
    intro r
    simp only [w, sunFundRep, gSign, embedSU2InSUN_val, su2NegOne_val,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, embedMat2x2_mulVec_apply]
    by_cases hri : r = i
    · simp only [hri, ↓reduceIte, Matrix.neg_apply, Aperanton.LatticeGaugeModel4D.matrix_one_fin2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    · by_cases hrj : r = j
      · simp only [hri, hrj, hij.ne.symm, ↓reduceIte, Matrix.neg_apply,
          Aperanton.LatticeGaugeModel4D.matrix_one_fin2,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      · simp [hri, hrj]
  -- Apply `embedSU2InSUN i j hij LatticeGaugeModel4D.su2DiagI` (`+I` at `i`, `-I` at `j`) to `w`
  let gI : SUNGroup N := embedSU2InSUN i j hij Aperanton.LatticeGaugeModel4D.su2DiagI
  have hwI_mem : (sunFundRep N).ρ gI *ᵥ w ∈ W := hW gI w hw_mem
  have hwI_eval : ∀ r : Fin N, ((sunFundRep N).ρ gI *ᵥ w) r =
      if r = i then Complex.I * v i else if r = j then (-Complex.I) * v j else 0 := by
    intro r
    simp only [sunFundRep, gI, embedSU2InSUN_val, Aperanton.LatticeGaugeModel4D.su2DiagI,
      embedMat2x2_mulVec_apply, hw_eval, hij.ne.symm]
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp [hri]
      · simp [hri, hrj]
  have hi_mem : (v i) • (Pi.single i (1 : ℂ) : Fin N → ℂ) ∈ W := by
    have hcomb := W.smul_mem (2 : ℂ)⁻¹
      (W.add_mem hw_mem (W.smul_mem (-Complex.I) hwI_mem))
    have hcomb_eq : (2 : ℂ)⁻¹ • (w + (-Complex.I) • ((sunFundRep N).ρ gI *ᵥ w)) =
        (v i) • (Pi.single i (1 : ℂ) : Fin N → ℂ) := by
      ext r
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hw_eval, hwI_eval]
      by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte, Pi.single_eq_same, mul_one]
        calc (2 : ℂ)⁻¹ * (v r + -Complex.I * (Complex.I * v r))
            = (2 : ℂ)⁻¹ * (v r - (Complex.I * Complex.I) * v r) := by ring
          _ = v r := by rw [Complex.I_mul_I]; ring
      · by_cases hrj : r = j
        · subst hrj
          simp only [hri, ↓reduceIte, Pi.single_eq_of_ne hri, mul_zero]
          calc (2 : ℂ)⁻¹ * (v r + -Complex.I * (-Complex.I * v r))
              = (2 : ℂ)⁻¹ * (v r + (Complex.I * Complex.I) * v r) := by ring
            _ = 0 := by rw [Complex.I_mul_I]; ring
        · simp [hri, hrj, Pi.single_eq_of_ne hri]
    rwa [hcomb_eq] at hcomb
  have hj_mem : (v j) • (Pi.single j (1 : ℂ) : Fin N → ℂ) ∈ W := by
    have hcomb := W.smul_mem (2 : ℂ)⁻¹
      (W.add_mem hw_mem (W.smul_mem Complex.I hwI_mem))
    have hcomb_eq : (2 : ℂ)⁻¹ • (w + Complex.I • ((sunFundRep N).ρ gI *ᵥ w)) =
        (v j) • (Pi.single j (1 : ℂ) : Fin N → ℂ) := by
      ext r
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hw_eval, hwI_eval]
      by_cases hri : r = i
      · subst hri
        simp only [↓reduceIte, Pi.single_eq_of_ne hij.ne, mul_zero]
        calc (2 : ℂ)⁻¹ * (v r + Complex.I * (Complex.I * v r))
            = (2 : ℂ)⁻¹ * (v r + (Complex.I * Complex.I) * v r) := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      · by_cases hrj : r = j
        · subst hrj
          simp only [hri, ↓reduceIte, Pi.single_eq_same, mul_one]
          calc (2 : ℂ)⁻¹ * (v r + Complex.I * (-Complex.I * v r))
              = (2 : ℂ)⁻¹ * (v r - (Complex.I * Complex.I) * v r) := by ring
            _ = v r := by rw [Complex.I_mul_I]; ring
        · simp [hri, hrj, Pi.single_eq_of_ne hrj]
    rwa [hcomb_eq] at hcomb
  exact ⟨hi_mem, hj_mem⟩

/-- **Subspace Irreducibility of the Fundamental Representation of `SU(N)` for All `N ≥ 2`
    (`sunFundRep_isSubspaceIrreducible`):**
    Any nonzero `SUNGroup N`-invariant `ℂ`-subspace `W ≤ (Fin N → ℂ)` contains a standard basis
    vector `Pi.single i₀ 1` via `SU(2)` sign/phase projection and hence every `Pi.single m 1` via
    embedded `SU(2)` swap rotations, forcing `W = ⊤`. -/
theorem sunFundRep_isSubspaceIrreducible {N : ℕ} (hN : 2 ≤ N) :
    IsSubspaceIrreducible (sunFundRep N) := by
  refine ⟨by omega, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex_i₀ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hv_ne (funext hnone)
    rcases hex_i₀ with ⟨i₀, hi₀⟩
    -- Pick a second index `j₀ ≠ i₀` using `2 ≤ N`
    have hex_j₀ : ∃ j₀ : Fin N, j₀ ≠ i₀ := by
      by_cases h0 : i₀.1 = 0
      · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
        have hv1 : (1 : ℕ) = i₀.1 := congrArg Fin.val heq
        omega
      · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
        have hv0 : (0 : ℕ) = i₀.1 := congrArg Fin.val heq
        omega
    rcases hex_j₀ with ⟨j₀, hj₀_ne⟩
    have he_i₀ : (Pi.single i₀ (1 : ℂ) : Fin N → ℂ) ∈ W := by
      have hscaled : (v i₀) • (Pi.single i₀ (1 : ℂ) : Fin N → ℂ) ∈ W := by
        rcases lt_trichotomy i₀ j₀ with hlt | heq | hgt
        · exact (sun_coord_proj_mem_of_lt hW hlt hvW).1
        · exact False.elim (hj₀_ne heq.symm)
        · exact (sun_coord_proj_mem_of_lt hW hgt hvW).2
      have hinv := W.smul_mem (v i₀)⁻¹ hscaled
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at hinv
    -- Move `Pi.single i₀ 1` to `Pi.single m 1` for every `m : Fin N` via `su2Swap`
    have hall_basis : ∀ m : Fin N, (Pi.single m (1 : ℂ) : Fin N → ℂ) ∈ W := by
      intro m
      rcases lt_trichotomy i₀ m with hlt | rfl | hgt
      · let gSw : SUNGroup N := embedSU2InSUN i₀ m hlt su2Swap
        have hsw_mem := hW gSw (Pi.single i₀ 1) he_i₀
        have hsw_eq : (sunFundRep N).ρ gSw *ᵥ (Pi.single i₀ (1 : ℂ) : Fin N → ℂ) =
            Pi.single m 1 := by
          ext r
          simp only [sunFundRep, gSw, embedSU2InSUN_val, su2Swap, embedMat2x2_mulVec_apply,
            Pi.single_eq_same, Pi.single_eq_of_ne hlt.ne.symm]
          by_cases hri : r = i₀
          · subst hri; simp [Pi.single_eq_of_ne hlt.ne]
          · by_cases hrm : r = m
            · subst hrm; simp [hri]
            · simp [hri, hrm, Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrm]
        rwa [hsw_eq] at hsw_mem
      · exact he_i₀
      · let gSw : SUNGroup N := embedSU2InSUN m i₀ hgt su2Swap
        have hsw_mem := W.smul_mem (-1 : ℂ) (hW gSw (Pi.single i₀ 1) he_i₀)
        have hsw_eq : (-1 : ℂ) • ((sunFundRep N).ρ gSw *ᵥ (Pi.single i₀ (1 : ℂ) : Fin N → ℂ)) =
            Pi.single m 1 := by
          ext r
          simp only [Pi.smul_apply, smul_eq_mul, sunFundRep, gSw, embedSU2InSUN_val, su2Swap,
            embedMat2x2_mulVec_apply, Pi.single_eq_same, Pi.single_eq_of_ne hgt.ne]
          by_cases hrm : r = m
          · subst hrm; simp
          · by_cases hri : r = i₀
            · subst hri; simp [hrm, Pi.single_eq_of_ne hrm]
            · simp [hrm, hri, Pi.single_eq_of_ne hrm, Pi.single_eq_of_ne hri]
        rwa [hsw_eq] at hsw_mem
    rw [eq_top_iff]
    intro u _
    have hu_sum : u = ∑ m : Fin N, (u m) • (Pi.single m (1 : ℂ) : Fin N → ℂ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hu_sum]
    exact Submodule.sum_mem W fun m _ ↦ W.smul_mem (u m) (hall_basis m)

/-- Canonical `SU(N)` compact non-Abelian gauge carrier of dimension `N` for all `2 ≤ N`. -/
def sunGaugeCarrier (N : ℕ) (hN : 2 ≤ N) :
    CompactNonAbelianGaugeCarrier (SUNGroup N) N where
  rep := sunFundRep N
  two_le_dim := hN
  subspace_irred := sunFundRep_isSubspaceIrreducible hN

/-- Canonical QCD `SU(3)` compact non-Abelian gauge carrier of dimension `3`. -/
def su3GaugeCarrier : CompactNonAbelianGaugeCarrier SU3Group 3 :=
  sunGaugeCarrier 3 (by decide)

theorem su3FundRep_isSubspaceIrreducible : IsSubspaceIrreducible su3FundRep :=
  sunFundRep_isSubspaceIrreducible (by decide)

/-- `SUNGroup N` is non-commutative for all `2 ≤ N`. -/
theorem sun_not_mul_comm {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∀ g h : SUNGroup N, g * h = h * g :=
  (sunGaugeCarrier N hN).not_mul_comm

/-- Concrete QCD `SU(3)` is non-commutative. -/
theorem su3_not_mul_comm : ¬ ∀ g h : SU3Group, g * h = h * g :=
  sun_not_mul_comm (by decide)

/-- **Universal `SU(N)` Double-Haar Commutator Frustration (`= 1 - 1 / N^2`):**
    Evaluates the normalized Haar commutator frustration of `sunFundRep N` for every `2 ≤ N`. -/
theorem sun_haar_commutator_frustration {N : ℕ} (hN : 2 ≤ N) :
    ∫ y : SUNGroup N,
      (∫ x : SUNGroup N, commFrust (sunFundRep N) x y ∂(probHaar (SUNGroup N)))
        ∂(probHaar (SUNGroup N)) = 1 - 1 / ((N : ℝ) ^ 2) :=
  haar_commutator_frustration_of_subspaceIrred (sunFundRep N) (sunFundRep_isSubspaceIrreducible hN)

/-- **Concrete QCD `SU(3)` Double-Haar Commutator Frustration (`= 8 / 9`):**
    At `N = 3`, `1 - 1 / 3^2 = 8 / 9`. -/
theorem su3_haar_commutator_frustration_eq_eight_ninths :
    ∫ y : SU3Group,
      (∫ x : SU3Group, commFrust su3FundRep x y ∂(probHaar SU3Group))
        ∂(probHaar SU3Group) = (8 : ℝ) / 9 := by
  rw [sun_haar_commutator_frustration (by decide)]
  norm_num

/-- Unconditional 4D transfer-matrix `InterfaceICrit` and asymptotic-freedom beta numerators
    (`11 N ≥ 22`, `34 N^2 ≥ 136`) for every `SUNGroup N` (`2 ≤ N`). -/
theorem sun_interfaceICrit_and_asymptotic_freedom (N : ℕ) (hN : 2 ≤ N) :
    Aperanton.InterfaceICrit (swapDefect4D (SUNGroup N) (sunGaugeCarrier N hN).wilsonPlaq) ∧
      (¬ ∀ g h : SUNGroup N, g * h = h * g) ∧
      (CompactSimpleRootType.typeA (N - 1)).oneLoopBetaNum = 11 * N ∧
      (CompactSimpleRootType.typeA (N - 1)).twoLoopBetaNum = 34 * N ^ 2 := by
  have hfam := suN_arbitrary_rank_family N hN
  exact ⟨(sunGaugeCarrier N hN).interfaceICrit_swapDefect4D,
    sun_not_mul_comm hN, hfam.2.2.2.1, hfam.2.2.2.2.1⟩

/-- **Two-Sided Abelian `SU(1)` Refusal (`sun1_any_dim_gaugeCarrier_isEmpty`):**
    Because `SUNGroup 1` is trivial/commutative, `CompactNonAbelianGaugeCarrier (SUNGroup 1) d`
    is empty for EVERY representation dimension `d : ℕ`. -/
theorem sun1_any_dim_gaugeCarrier_isEmpty (d : ℕ) :
    IsEmpty (CompactNonAbelianGaugeCarrier (SUNGroup 1) d) :=
  ⟨fun C ↦ C.not_mul_comm sun1_mul_comm⟩

/-- Exact two-sided refusal at `N = 1, d = 1`: `IsEmpty (CompactNonAbelianGaugeCarrier (SUNGroup 1) 1)`. -/
theorem sun1_gaugeCarrier_isEmpty :
    IsEmpty (CompactNonAbelianGaugeCarrier (SUNGroup 1) 1) :=
  sun1_any_dim_gaugeCarrier_isEmpty 1

instance instIsEmptySUN1GaugeCarrier (d : ℕ) :
    IsEmpty (CompactNonAbelianGaugeCarrier (SUNGroup 1) d) :=
  sun1_any_dim_gaugeCarrier_isEmpty d

/-! ## Section 4. Exact Center `Z(SU(N)) ≅ μ_N` (`ζ • I_N`, `ζ^N = 1`) & `#Z(SU(3)) = 3` -/

/-- Construct a central scalar element `ζ • I_N ∈ SUNGroup N` from `ζ : ℂ` with `ζ ^ N = 1` and `‖ζ‖ = 1`. -/
def sunScalarElem {N : ℕ} (ζ : ℂ) (hpow : ζ ^ N = 1) (hnorm : ‖ζ‖ = 1) : SUNGroup N :=
  ⟨⟨ζ • (1 : Matrix (Fin N) (Fin N) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul,
        conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      have hmul : ζ * star ζ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
          Complex.ofReal_one]
      rw [hmul, one_smul]⟩,
    by
      change (ζ • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 1
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hpow]⟩

@[simp]
lemma sunScalarElem_val {N : ℕ} (ζ : ℂ) (hpow : ζ ^ N = 1) (hnorm : ‖ζ‖ = 1) :
    ((sunScalarElem ζ hpow hnorm).1.1 : Matrix (Fin N) (Fin N) ℂ) =
      ζ • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

lemma norm_eq_one_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ} (hpow : ζ ^ N = 1) :
    ‖ζ‖ = 1 := by
  have hnpow : ‖ζ‖ ^ N = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega) |>.mp hnpow

/-- **Exact Center Characterization of `SUNGroup N` for All `1 ≤ N` (`sun_mem_center_iff_of_one_le`):**
    `g ∈ Subgroup.center (SUNGroup N)` iff `g.1.1 = ζ • I_N` for `ζ : ℂ` with `ζ ^ N = 1` and `‖ζ‖ = 1`. -/
theorem sun_mem_center_iff_of_one_le {N : ℕ} (hN : 1 ≤ N) (g : SUNGroup N) :
    g ∈ Subgroup.center (SUNGroup N) ↔
      ∃ ζ : ℂ, ζ ^ N = 1 ∧ ‖ζ‖ = 1 ∧
        (g.1.1 : Matrix (Fin N) (Fin N) ℂ) = ζ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcomm
    rcases eq_or_lt_of_le hN with rfl | hgt1
    · refine ⟨1, one_pow 1, norm_one, ?_⟩
      rw [sun1_eq_one g, sun_coe_one, one_smul]
    · have hN2 : 2 ≤ N := by omega
      have hschur := (sunFundRep_isSubspaceIrreducible hN2).toIsSchurIrreducible
      obtain ⟨ζ, hζ_mat⟩ := hschur g.1.1 fun h ↦
        congrArg (fun x : SUNGroup N ↦ (x.1.1 : Matrix (Fin N) (Fin N) ℂ)) (hcomm h)
      have hpow : ζ ^ N = 1 := by
        have hd := sun_det g
        rw [hζ_mat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
        exact hd
      exact ⟨ζ, hpow, norm_eq_one_of_pow_eq_one hN hpow, hζ_mat⟩
  · rintro ⟨ζ, _, _, hζ_mat⟩ h
    apply sun_ext
    change h.1.1 * g.1.1 = g.1.1 * h.1.1
    rw [hζ_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Exact Center Characterization of `SUNGroup N` for All `2 ≤ N` (`sun_mem_center_iff`):**
    `g ∈ Subgroup.center (SUNGroup N) ↔ ∃ ζ : ℂ, ζ ^ N = 1 ∧ ‖ζ‖ = 1 ∧ g.1.1 = ζ • 1`. -/
theorem sun_mem_center_iff {N : ℕ} (hN : 2 ≤ N) (g : SUNGroup N) :
    g ∈ Subgroup.center (SUNGroup N) ↔
      ∃ ζ : ℂ, ζ ^ N = 1 ∧ ‖ζ‖ = 1 ∧
        (g.1.1 : Matrix (Fin N) (Fin N) ℂ) = ζ • (1 : Matrix (Fin N) (Fin N) ℂ) :=
  sun_mem_center_iff_of_one_le (by omega) g

/-- Explicit `N`th root of unity `ζ_{N, k} = exp(2 π i k / N) ∈ ℂ` for `k : Fin N`. -/
def sunRoot (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp ((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) * Complex.I)

lemma sunRoot_pow (N : ℕ) (k : Fin N) : (sunRoot N k) ^ N = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := k.2; omega)
  dsimp only [sunRoot]
  rw [← Complex.exp_nat_mul]
  have hexp_arg : (N : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    have hreal : (N : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) = (k.1 : ℝ) * (2 * Real.pi) := by
      field_simp [hN0]
    calc (N : ℂ) * (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((N : ℝ) * (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = (((k.1 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
      _ = (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hexp_arg, show (k.1 : ℂ) = ((k.1 : ℤ) : ℂ) by simp,
    Complex.exp_int_mul_two_pi_mul_I]

lemma sunRoot_norm (N : ℕ) (k : Fin N) : ‖sunRoot N k‖ = 1 :=
  norm_eq_one_of_pow_eq_one (by have := k.2; omega) (sunRoot_pow N k)

/-- `sunRoot N : Fin N → ℂ` is injective. -/
lemma sunRoot_injective (N : ℕ) : Function.Injective (sunRoot N) := by
  intro j k hjk
  have hN_pos : 0 < N := by have := j.2; omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hexp1 : Complex.exp (((2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hsub : (((2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
        (((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hsub, Complex.exp_sub]
    exact div_eq_one_iff_eq (Complex.exp_ne_zero _) |>.mpr hjk
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
  have him := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im] at him
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hfrac : ((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ) = (m : ℝ) := by
    have h1 : 2 * Real.pi * (((j.1 : ℝ) - (k.1 : ℝ)) / (N : ℝ)) = 2 * Real.pi * (m : ℝ) := by
      rw [← mul_div_assoc, mul_comm (2 * Real.pi) (m : ℝ)]
      exact him
    exact mul_left_cancel₀ hpi_pos.ne' h1
  have hdiff_real : (j.1 : ℝ) - (k.1 : ℝ) = (m : ℝ) * (N : ℝ) :=
    (div_eq_iff hN_ne).mp hfrac
  have hdiff_int : (j.1 : ℤ) - (k.1 : ℤ) = m * (N : ℤ) := by
    exact_mod_cast hdiff_real
  have hj_lt : (j.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr j.2
  have hk_lt : (k.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr k.2
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · have hle : m ≤ -1 := by omega
      have hprod : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
      omega
    · have hge : 1 ≤ m := by omega
      have hprod : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
      omega
  rw [hm0, zero_mul] at hdiff_int
  exact Fin.ext (by omega)

/-- Every `N`th root of unity `ζ : ℂ` (`ζ ^ N = 1`, `1 ≤ N`) equals `sunRoot N k` for some `k : Fin N`. -/
lemma exists_sunRoot_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ} (hpow : ζ ^ N = 1) :
    ∃ k : Fin N, ζ = sunRoot N k := by
  have hnorm : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hN hpow
  have hpolar : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hnorm, Complex.ofReal_one, one_mul] at h
  have hexpN : Complex.exp ((N : ℂ) * ((Complex.arg ζ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hpolar, hpow]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexpN
  have him := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at him
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℤ := m % (N : ℤ)
  let q : ℤ := m / (N : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg m hN_pos_int.ne'
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos m hN_pos_int
  have hm_div : (N : ℤ) * q + r = m := by
    dsimp only [q, r]
    rw [Int.emod_def]
    ring
  let k : Fin N := ⟨r.toNat, by omega⟩
  have hk_int : (k.1 : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hk_real : (k.1 : ℝ) = (r : ℝ) := by exact_mod_cast hk_int
  have hm_real : (m : ℝ) = (N : ℝ) * (q : ℝ) + (k.1 : ℝ) := by
    have hcast : ((N : ℤ) * q + r : ℝ) = (m : ℝ) := by exact_mod_cast hm_div
    push_cast at hcast
    linarith [hk_real]
  have harg : Complex.arg ζ = 2 * Real.pi * (q : ℝ) + 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) := by
    have h1 : Complex.arg ζ = (m : ℝ) * (2 * Real.pi) / (N : ℝ) :=
      (eq_div_iff hN_ne).mpr (by linarith)
    rw [h1, hm_real]
    field_simp [hN_ne]
  refine ⟨k, ?_⟩
  rw [← hpolar, harg]
  have hsplit : ((2 * Real.pi * (q : ℝ) + 2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
      (q : ℂ) * (2 * Real.pi * Complex.I) +
        ((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rfl

/-- Indexed central element `sunCenterIndex N k ∈ Subgroup.center (SUNGroup N)` for `k : Fin N`. -/
def sunCenterIndex (N : ℕ) (k : Fin N) : Subgroup.center (SUNGroup N) :=
  ⟨sunScalarElem (sunRoot N k) (sunRoot_pow N k) (sunRoot_norm N k),
    (sun_mem_center_iff_of_one_le (by have := k.2; omega) _).mpr
      ⟨sunRoot N k, sunRoot_pow N k, sunRoot_norm N k, rfl⟩⟩

/-- Explicit bijection `Subgroup.center (SUNGroup N) ≃ Fin N` for all `1 ≤ N`. -/
def sunCenterEquivFin {N : ℕ} (hN : 1 ≤ N) :
    Subgroup.center (SUNGroup N) ≃ Fin N :=
  (Equiv.ofBijective (sunCenterIndex N) ⟨by
    intro j k hjk
    have hmat := congrArg (fun z : Subgroup.center (SUNGroup N) ↦
        (z.1.1.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, hN⟩ ⟨0, hN⟩) hjk
    simp only [sunCenterIndex, sunScalarElem_val, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hmat
    exact sunRoot_injective N hmat, by
    rintro ⟨g, hg⟩
    obtain ⟨ζ, hpow, _, hmat⟩ := (sun_mem_center_iff_of_one_le hN g).mp hg
    obtain ⟨k, rfl⟩ := exists_sunRoot_of_pow_eq_one hN hpow
    refine ⟨k, Subtype.ext (sun_ext ?_)⟩
    exact hmat.symm⟩).symm

/-- `(Subgroup.center (SUNGroup N) : Set (SUNGroup N)).Finite` for all `1 ≤ N`. -/
theorem sun_center_finite_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    (Subgroup.center (SUNGroup N) : Set (SUNGroup N)).Finite := by
  have : Finite (Subgroup.center (SUNGroup N)) :=
    Finite.of_equiv (Fin N) (sunCenterEquivFin hN).symm
  exact Set.toFinite _

/-- `(Subgroup.center (SUNGroup N) : Set (SUNGroup N)).Finite` for all `2 ≤ N`. -/
theorem sun_center_finite {N : ℕ} (hN : 2 ≤ N) :
    (Subgroup.center (SUNGroup N) : Set (SUNGroup N)).Finite :=
  sun_center_finite_of_one_le (by omega)

/-- Exact center cardinality `Nat.card (Subgroup.center (SUNGroup N)) = N` for all `1 ≤ N`. -/
theorem sun_center_card_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nat.card (Subgroup.center (SUNGroup N)) = N := by
  rw [Nat.card_congr (sunCenterEquivFin hN), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Exact Center Cardinality of `SUNGroup N` (`sun_center_card`):**
    `Nat.card (Subgroup.center (SUNGroup N)) = N` for all `2 ≤ N`. -/
theorem sun_center_card {N : ℕ} (hN : 2 ≤ N) :
    Nat.card (Subgroup.center (SUNGroup N)) = N :=
  sun_center_card_of_one_le (by omega)

/-- **Concrete QCD `ℤ/3ℤ` Electric Center Symmetry (`su3_center_card`):**
    `Nat.card (Subgroup.center SU3Group) = 3`. -/
theorem su3_center_card : Nat.card (Subgroup.center SU3Group) = 3 :=
  sun_center_card (by decide)

/-- Concrete `SU(2)` center cardinality `Nat.card (Subgroup.center (SUNGroup 2)) = 2`. -/
theorem sun2_center_card : Nat.card (Subgroup.center (SUNGroup 2)) = 2 :=
  sun_center_card (by decide)

/-- Primitive algebraic cube root of unity `ω₃ = -1/2 + (√3 / 2) i ∈ ℂ` generating `Z(SU(3))`. -/
def su3Omega : ℂ :=
  (-1 : ℂ) / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

lemma su3Omega_cube : su3Omega ^ 3 = 1 := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  dsimp only [su3Omega]
  calc ((-1 : ℂ) / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 3
      = (-1 - 3 * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) * (Complex.I ^ 2) +
          (3 + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) * (Complex.I ^ 2)) *
            ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 8 := by push_cast; ring
    _ = 1 := by rw [hs3, Complex.I_sq]; ring

lemma su3Omega_norm : ‖su3Omega‖ = 1 :=
  norm_eq_one_of_pow_eq_one (by decide : 1 ≤ 3) su3Omega_cube

/-- Concrete generator `diag(ω₃, ω₃, ω₃) ∈ SU3Group` of the QCD `ℤ/3ℤ` center. -/
def su3CenterGen : SU3Group :=
  sunScalarElem su3Omega su3Omega_cube su3Omega_norm

theorem su3CenterGen_mem_center : su3CenterGen ∈ Subgroup.center SU3Group :=
  (sun_mem_center_iff (by decide) su3CenterGen).mpr ⟨su3Omega, su3Omega_cube, su3Omega_norm, rfl⟩

theorem su3CenterGen_pow_three : su3CenterGen ^ 3 = 1 := by
  apply sun_ext
  change (su3CenterGen.1.1 : Matrix (Fin 3) (Fin 3) ℂ) ^ 3 = 1
  rw [su3CenterGen, sunScalarElem_val, smul_pow, one_pow, su3Omega_cube, one_smul]

theorem su3CenterGen_ne_one : su3CenterGen ≠ 1 := by
  intro heq
  have h00 := congrFun (congrFun (congrArg (fun g : SU3Group ↦ (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ)) heq) 0) 0
  simp only [su3CenterGen, sunScalarElem_val, sun_coe_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h00
  have hre := congrArg Complex.re h00
  simp [su3Omega] at hre
  norm_num at hre

/-- Non-unimodular `-I_3` (`det(-I_3) = (-1)^3 = -1 ≠ 1`) does NOT belong to `SU3Group`. -/
theorem su3_neg_id_refused :
    ¬ ∃ g : SU3Group, (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ) = -(1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rintro ⟨g, hg⟩
  have hd := sun_det g
  rw [hg, show -(1 : Matrix (Fin 3) (Fin 3) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) by simp,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
  norm_num at hd

/-- Canonical identity element in `Subgroup.center SU3Group` (used as sighted probe control). -/
def su3OneCenterWitness :
    {z : Subgroup.center SU3Group //
      (z.1.1.1 : Matrix (Fin 3) (Fin 3) ℂ) = (1 : Matrix (Fin 3) (Fin 3) ℂ)} :=
  ⟨1, rfl⟩

/-! ## Section 5. Givens `SU(2)` Column Reduction, Path-Connectedness, Maximal Torus, & `PSU(N)` Simplicity -/

/-- Subgroup of `SUNGroup N` generated by all `2 × 2` embedded `SU(2)` blocks `embedSU2InSUN i j hij g`. -/
def sunGenSubgroup (N : ℕ) : Subgroup (SUNGroup N) :=
  Subgroup.closure
    {x : SUNGroup N | ∃ (i j : Fin N) (hij : i < j) (g : SU2Group), x = embedSU2InSUN i j hij g}

lemma embedSU2InSUN_mem_gen {N : ℕ} (i j : Fin N) (hij : i < j) (g : SU2Group) :
    embedSU2InSUN i j hij g ∈ sunGenSubgroup N :=
  Subgroup.subset_closure ⟨i, j, hij, g, rfl⟩

/-- `2 × 2` Givens rotation in `SU2Group` zeroing the second coordinate of `(x, y) ∈ ℂ²`. -/
private lemma exists_su2_zero_snd (x y : ℂ) :
    ∃ g : SU2Group, g.1.1 1 0 * x + g.1.1 1 1 * y = 0 := by
  by_cases hxy : x = 0 ∧ y = 0
  · refine ⟨1, ?_⟩
    simp [hxy.1, hxy.2, Aperanton.LatticeGaugeModel4D.su2_coe_one]
  · have hns_pos : 0 < Complex.normSq x + Complex.normSq y := by
      have hx_nn := Complex.normSq_nonneg x
      have hy_nn := Complex.normSq_nonneg y
      by_contra hle
      have h0 : Complex.normSq x + Complex.normSq y = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      have hx0 : Complex.normSq x = 0 := by linarith
      have hy0 : Complex.normSq y = 0 := by linarith
      exact hxy ⟨Complex.normSq_eq_zero.mp hx0, Complex.normSq_eq_zero.mp hy0⟩
    set r : ℝ := Real.sqrt (Complex.normSq x + Complex.normSq y)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
    have hr2 : r * r = Complex.normSq x + Complex.normSq y := Real.mul_self_sqrt hns_pos.le
    have hr2_ne : r * r ≠ 0 := by rw [hr2]; exact hns_pos.ne'
    have hnorm : Complex.normSq (star x / (r : ℂ)) + Complex.normSq (-y / (r : ℂ)) = 1 := by
      rw [map_div₀, map_div₀, Complex.star_def, Complex.normSq_conj, Complex.normSq_neg,
        Complex.normSq_ofReal, ← add_div]
      exact (div_eq_one_iff_eq hr2_ne).mpr hr2.symm
    refine ⟨su2OfPair (star x / (r : ℂ)) (-y / (r : ℂ)) hnorm, ?_⟩
    simp only [su2OfPair_val, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring

/-- **Givens `SU(2)` Vector Reduction (`exists_sun_mulVec_eq_single_zero`):**
    For every `n : ℕ` and every vector `v : Fin (n + 1) → ℂ`, there exists `P ∈ sunGenSubgroup (n + 1)`
    and `z : ℂ` such that `P.1.1 *ᵥ v = Pi.single 0 z` (zeroing coordinates `1, ..., n`). -/
theorem exists_sun_mulVec_eq_single_zero {n : ℕ} (v : Fin (n + 1) → ℂ) :
    ∃ P : SUNGroup (n + 1), P ∈ sunGenSubgroup (n + 1) ∧
      ∃ z : ℂ, P.1.1 *ᵥ v = Pi.single 0 z := by
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ P : SUNGroup (n + 1), P ∈ sunGenSubgroup (n + 1) ∧
        ∀ m : Fin (n + 1), 1 ≤ m.1 → m.1 ≤ k → (P.1.1 *ᵥ v) m = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, Subgroup.one_mem _, fun m hm1 hmk ↦ by omega⟩
    | succ k ih =>
      intro hkn
      obtain ⟨P₀, hP₀_mem, hP₀_zero⟩ := ih (by omega)
      set w : Fin (n + 1) → ℂ := P₀.1.1 *ᵥ v
      let j : Fin (n + 1) := ⟨k + 1, by omega⟩
      have h0j : (0 : Fin (n + 1)) < j := by change 0 < k + 1; omega
      obtain ⟨g, hg_zero⟩ := exists_su2_zero_snd (w 0) (w j)
      let E : SUNGroup (n + 1) := embedSU2InSUN 0 j h0j g
      have hE_mem : E ∈ sunGenSubgroup (n + 1) := embedSU2InSUN_mem_gen 0 j h0j g
      refine ⟨E * P₀, Subgroup.mul_mem _ hE_mem hP₀_mem, fun m hm1 hmk1 ↦ ?_⟩
      have hmulv : (E * P₀).1.1 *ᵥ v = E.1.1 *ᵥ w := by
        rw [sun_coe_mul, Matrix.mulVec_mulVec]
      rw [hmulv, embedSU2InSUN_val, embedMat2x2_mulVec_apply]
      have hm_ne0 : m ≠ 0 := fun heq ↦ by
        rw [heq] at hm1
        simp at hm1
      by_cases hmj : m = j
      · subst hmj
        simp only [hm_ne0, ↓reduceIte]
        exact hg_zero
      · simp only [hm_ne0, hmj, ↓reduceIte]
        have hm_le_k : m.1 ≤ k := by
          have hne_val : m.1 ≠ k + 1 := fun hv ↦ hmj (Fin.ext hv)
          omega
        exact hP₀_zero m hm1 hm_le_k
  obtain ⟨P, hP_mem, hP_zero⟩ := hstep n le_rfl
  refine ⟨P, hP_mem, (P.1.1 *ᵥ v) 0, ?_⟩
  ext m
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm1 : 1 ≤ m.1 := by
      have hv : m.1 ≠ 0 := fun h0 ↦ hm0 (Fin.ext h0)
      omega
    rw [Pi.single_eq_of_ne hm0]
    exact hP_zero m hm1 (by omega)

/-- Bijection `Fin 1 ⊕ Fin M ≃ Fin (M + 1)` sending `inl 0 ↦ 0` and `inr k ↦ k.succ`. -/
def succSumEquiv (M : ℕ) : Fin 1 ⊕ Fin M ≃ Fin (M + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr k => k.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with a | k
    · fin_cases a; simp
    · simp
  right_inv r := by
    refine Fin.cases ?_ ?_ r <;> simp

/-- Block embedding `diag(1, A)` of an `M × M` matrix into `(M + 1) × (M + 1)`. -/
def embedMatSucc {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.reindex (succSumEquiv M) (succSumEquiv M)
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 A)

lemma embedMatSucc_apply_zero_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    embedMatSucc A 0 0 = 1 := by
  simp [embedMatSucc, succSumEquiv]

lemma embedMatSucc_apply_zero_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c : Fin M) :
    embedMatSucc A 0 c.succ = 0 := by
  simp [embedMatSucc, succSumEquiv]

lemma embedMatSucc_apply_succ_zero {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (r : Fin M) :
    embedMatSucc A r.succ 0 = 0 := by
  simp [embedMatSucc, succSumEquiv]

lemma embedMatSucc_apply_succ_succ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (r c : Fin M) :
    embedMatSucc A r.succ c.succ = A r c := by
  simp [embedMatSucc, succSumEquiv]

@[simp]
lemma embedMatSucc_one (M : ℕ) : embedMatSucc (1 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  simp [embedMatSucc, Matrix.fromBlocks_one]

lemma embedMatSucc_mul {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℂ) :
    embedMatSucc (A * B) = embedMatSucc A * embedMatSucc B := by
  simp only [embedMatSucc, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma embedMatSucc_conjTranspose {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (embedMatSucc A)ᴴ = embedMatSucc Aᴴ := by
  simp only [embedMatSucc, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]

lemma embedMatSucc_det {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (embedMatSucc A).det = A.det := by
  simp only [embedMatSucc]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Lower-right block homomorphism `embedSUNSucc M : SUNGroup M →* SUNGroup (M + 1)` (`V ↦ diag(1, V)`). -/
def embedSUNSucc (M : ℕ) : SUNGroup M →* SUNGroup (M + 1) where
  toFun V :=
    ⟨⟨embedMatSucc V.1.1, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          embedMatSucc_conjTranspose, ← embedMatSucc_mul,
          sun_mul_conjTranspose V, embedMatSucc_one M]⟩,
      by
        change (embedMatSucc V.1.1).det = 1
        rw [embedMatSucc_det, sun_det V]⟩
  map_one' := sun_ext (embedMatSucc_one M)
  map_mul' U V := sun_ext (embedMatSucc_mul U.1.1 V.1.1)

@[simp]
lemma embedSUNSucc_val {M : ℕ} (V : SUNGroup M) :
    ((embedSUNSucc M V).1.1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) = embedMatSucc V.1.1 := rfl

lemma embedSUNSucc_embedSU2InSUN {M : ℕ} (i j : Fin M) (hij : i < j) (g : SU2Group) :
    embedSUNSucc M (embedSU2InSUN i j hij g) =
      embedSU2InSUN i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) g := by
  apply sun_ext
  ext r c
  refine Fin.cases ?_ (fun r' ↦ ?_) r
  · refine Fin.cases ?_ (fun c' ↦ ?_) c
    · rw [embedSUNSucc_val, embedMatSucc_apply_zero_zero, embedSU2InSUN_val, embedMat2x2_apply]
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
    · rw [embedSUNSucc_val, embedMatSucc_apply_zero_succ, embedSU2InSUN_val, embedMat2x2_apply]
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero c').symm,
        (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
  · refine Fin.cases ?_ (fun c' ↦ ?_) c
    · rw [embedSUNSucc_val, embedMatSucc_apply_succ_zero, embedSU2InSUN_val, embedMat2x2_apply]
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
    · rw [embedSUNSucc_val, embedMatSucc_apply_succ_succ, embedSU2InSUN_val, embedSU2InSUN_val,
        embedMat2x2_apply, embedMat2x2_apply]
      simp [Fin.succ_inj]

lemma embedSUNSucc_maps_gen (M : ℕ) {V : SUNGroup M} (hV : V ∈ sunGenSubgroup M) :
    embedSUNSucc M V ∈ sunGenSubgroup (M + 1) := by
  have hle : sunGenSubgroup M ≤ (sunGenSubgroup (M + 1)).comap (embedSUNSucc M) := by
    rw [sunGenSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, g, rfl⟩
    change embedSUNSucc M (embedSU2InSUN i j hij g) ∈ sunGenSubgroup (M + 1)
    rw [embedSUNSucc_embedSU2InSUN]
    exact embedSU2InSUN_mem_gen i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) g
  exact hle hV

/-- If `A` is unitary and column `0` of `A` is `(c, 0, ..., 0)^T`, then `‖c‖ = 1` and row `0`
    of `A` is `(c, 0, ..., 0)`. -/
private lemma unitary_row_zero_of_col_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    {c : ℂ} (hcol0 : A 0 0 = c) (hcol_rest : ∀ r : Fin n, A r.succ 0 = 0) :
    Complex.normSq c = 1 ∧ ∀ j : Fin n, A 0 j.succ = 0 := by
  have hA_left : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hA).1
  have h00_left := congrFun (congrFun hA_left 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00_left
  rw [Fin.sum_univ_succ, hcol0] at h00_left
  have hsum_col0 : ∑ r : Fin n, star (A r.succ 0) * A r.succ 0 = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hcol_rest r, mul_zero]
  rw [hsum_col0, add_zero] at h00_left
  have hc_ns : Complex.normSq c = 1 := by
    have hre := congrArg Complex.re h00_left
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hA_right : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have h00_right := congrFun (congrFun hA_right 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00_right
  rw [Fin.sum_univ_succ, hcol0] at h00_right
  have hre_right := congrArg Complex.re h00_right
  rw [Complex.add_re, Complex.re_sum, Complex.one_re] at hre_right
  have hc_term : (c * star c).re = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hc_ns, Complex.ofReal_one, Complex.one_re]
  have hterm_ns : ∀ j : Fin n, (A 0 j.succ * star (A 0 j.succ)).re = Complex.normSq (A 0 j.succ) := fun j ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hc_term] at hre_right
  simp_rw [hterm_ns] at hre_right
  have hsum_row0 : ∑ j : Fin n, Complex.normSq (A 0 j.succ) = 0 := by linarith
  refine ⟨hc_ns, fun j ↦ ?_⟩
  have hj_le : Complex.normSq (A 0 j.succ) ≤ 0 := by
    rw [← hsum_row0]
    exact Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg (A 0 k.succ)) (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp (le_antisymm hj_le (Complex.normSq_nonneg _))

/-- **`SU(2)` Generation Theorem (`sunGenSubgroup_eq_top`):**
    For every `N : ℕ`, `SUNGroup N` is generated as a group by its embedded `2 × 2` `SU(2)` blocks. -/
theorem sunGenSubgroup_eq_top (N : ℕ) : sunGenSubgroup N = ⊤ := by
  induction N with
  | zero =>
    rw [eq_top_iff]
    intro U _
    rw [Subsingleton.elim U 1]
    exact Subgroup.one_mem _
  | succ n ih =>
    rcases n with _ | m
    · rw [eq_top_iff]
      intro U _
      rw [sun1_eq_one U]
      exact Subgroup.one_mem _
    · rw [eq_top_iff]
      intro U _
      obtain ⟨P₁, hP₁_mem, z, hz⟩ :=
        exists_sun_mulVec_eq_single_zero (fun r : Fin (m + 2) ↦ U.1.1 r 0)
      let U₁ : SUNGroup (m + 2) := P₁ * U
      have hU₁_col : ∀ r : Fin (m + 2),
          U₁.1.1 r 0 = (Pi.single (0 : Fin (m + 2)) z : Fin (m + 2) → ℂ) r := by
        intro r
        have hr := congrFun hz r
        simpa [U₁, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hr
      have hU₁_00 : U₁.1.1 0 0 = z := by simpa using hU₁_col 0
      have hU₁_rest : ∀ r : Fin (m + 1), U₁.1.1 r.succ 0 = 0 := fun r ↦ by
        simpa [Fin.succ_ne_zero] using hU₁_col r.succ
      have hz_ns : Complex.normSq z = 1 :=
        (unitary_row_zero_of_col_zero U₁.1.2 hU₁_00 hU₁_rest).1
      let j₁ : Fin (m + 2) := ⟨1, by omega⟩
      have h01 : (0 : Fin (m + 2)) < j₁ := by simp [j₁]
      let gPhase : SU2Group := su2OfPair (star z) 0 (by simp [hz_ns])
      let EPhase : SUNGroup (m + 2) := embedSU2InSUN 0 j₁ h01 gPhase
      have hEPhase_mem : EPhase ∈ sunGenSubgroup (m + 2) := embedSU2InSUN_mem_gen 0 j₁ h01 gPhase
      let U₂ : SUNGroup (m + 2) := EPhase * U₁
      have hU₂_00 : U₂.1.1 0 0 = 1 := by
        have hmul : U₂.1.1 = EPhase.1.1 * U₁.1.1 := rfl
        have hv : (EPhase.1.1 *ᵥ (fun r ↦ U₁.1.1 r 0)) 0 = 1 := by
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          simp only [↓reduceIte, gPhase, su2OfPair_val, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, star_zero, neg_zero, zero_mul, add_zero,
            hU₁_00, Complex.star_def, mul_comm, Complex.mul_conj]
          exact_mod_cast hz_ns
        simpa [hmul, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
      have hU₂_col_rest : ∀ r : Fin (m + 1), U₂.1.1 r.succ 0 = 0 := fun r ↦ by
        have hmul : U₂.1.1 = EPhase.1.1 * U₁.1.1 := rfl
        have hv : (EPhase.1.1 *ᵥ (fun k ↦ U₁.1.1 k 0)) r.succ = 0 := by
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          simp only [Fin.succ_ne_zero, ↓reduceIte, hU₁_rest r]
          by_cases hrj : r.succ = j₁
          · simp only [hrj, ↓reduceIte]
            rw [← hrj, hU₁_rest r]
            simp [gPhase, su2OfPair_val]
          · simp [hrj]
        simpa [hmul, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
      have hU₂_row_rest : ∀ c : Fin (m + 1), U₂.1.1 0 c.succ = 0 :=
        (unitary_row_zero_of_col_zero U₂.1.2 hU₂_00 hU₂_col_rest).2
      let Vmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun r c ↦ U₂.1.1 r.succ c.succ
      have hU₂_block : U₂.1.1 = embedMatSucc Vmat := by
        ext r c
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · refine Fin.cases ?_ (fun c' ↦ ?_) c
          · rw [hU₂_00, embedMatSucc_apply_zero_zero]
          · rw [hU₂_row_rest c', embedMatSucc_apply_zero_succ]
        · refine Fin.cases ?_ (fun c' ↦ ?_) c
          · rw [hU₂_col_rest r', embedMatSucc_apply_succ_zero]
          · rw [embedMatSucc_apply_succ_succ]
      have hV_unit : Vmat ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hu : embedMatSucc (Vmat * Vmatᴴ) = embedMatSucc 1 := by
          rw [embedMatSucc_mul, ← embedMatSucc_conjTranspose, ← hU₂_block,
            sun_mul_conjTranspose U₂, embedMatSucc_one]
        ext r c
        have hrc := congrFun (congrFun hu r.succ) c.succ
        simpa [embedMatSucc_apply_succ_succ] using hrc
      have hV_det : Vmat.det = 1 := by
        have hd := sun_det U₂
        rwa [hU₂_block, embedMatSucc_det] at hd
      let V : SUNGroup (m + 1) := ⟨⟨Vmat, hV_unit⟩, hV_det⟩
      have hU₂_eq : U₂ = embedSUNSucc (m + 1) V := sun_ext hU₂_block
      have hV_mem : V ∈ sunGenSubgroup (m + 1) := by rw [ih]; trivial
      have hU₂_mem : U₂ ∈ sunGenSubgroup (m + 2) := by
        rw [hU₂_eq]
        exact embedSUNSucc_maps_gen (m + 1) hV_mem
      have hU_recover : U = P₁⁻¹ * (EPhase⁻¹ * U₂) := by
        dsimp only [U₂, U₁]
        group
      rw [hU_recover]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hP₁_mem)
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hEPhase_mem) hU₂_mem)

/-- In any topological group `G`, the set of elements path-joined to `1` forms a subgroup. -/
def joinedOneSubgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := {g : G | Joined 1 g}
  one_mem' := Joined.refl 1
  mul_mem' {x y} hx hy := by
    have hxy : Joined (x * 1) (x * y) := hy.map (continuous_const_mul x)
    rw [mul_one] at hxy
    exact hx.trans hxy
  inv_mem' {x} hx := by
    have hinv : Joined (x⁻¹ * 1) (x⁻¹ * x) := hx.map (continuous_const_mul x⁻¹)
    rw [mul_one, inv_mul_cancel] at hinv
    exact hinv.symm

/-- **Path-Connectedness of `SUNGroup N` for All `N : ℕ` (`instPathConnectedSpaceSUNGroup`):**
    Every embedded `SU(2)` generator is joined to `1` via `PathConnectedSpace SU2Group` and
    `continuous_embedSU2InSUN`, so `sunGenSubgroup_eq_top` yields `Joined 1 U` for all `U : SUNGroup N`. -/
instance instPathConnectedSpaceSUNGroup (N : ℕ) : PathConnectedSpace (SUNGroup N) where
  nonempty := ⟨1⟩
  joined := by
    have hle : sunGenSubgroup N ≤ joinedOneSubgroup (SUNGroup N) := by
      rw [sunGenSubgroup, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, g, rfl⟩
      have hg : Joined (1 : SU2Group) g := PathConnectedSpace.joined 1 g
      have hmap := hg.map (continuous_embedSU2InSUN i j hij)
      rwa [map_one] at hmap
    have hall : ∀ u : SUNGroup N, Joined 1 u := fun u ↦
      hle (by rw [sunGenSubgroup_eq_top N]; trivial)
    exact fun x y ↦ (hall x).symm.trans (hall y)

/-- `SUNGroup N` is topologically connected for all `N : ℕ`. -/
instance instConnectedSpaceSUNGroup (N : ℕ) : ConnectedSpace (SUNGroup N) :=
  inferInstance

/-- **Maximal-Torus Conjugacy for `U(N)` over `SU(N)` (`unitary_conj_diagonal_by_sun`):**
    For every `N : ℕ` and every `A ∈ Matrix.unitaryGroup (Fin N) ℂ`, there exists `P : SUNGroup N`
    such that `P.1.1 * A.1 * P⁻¹.1.1` is diagonal. -/
theorem unitary_conj_diagonal_by_sun :
    ∀ (N : ℕ) (A : Matrix.unitaryGroup (Fin N) ℂ),
      ∃ P : SUNGroup N, ∀ r c : Fin N, r ≠ c → (P.1.1 * A.1 * (P⁻¹).1.1) r c = 0
  | 0, _ => ⟨1, fun r _ _ ↦ r.elim0⟩
  | 1, _ => ⟨1, fun r c hne ↦ by fin_cases r; fin_cases c; exact False.elim (hne rfl)⟩
  | m + 2, A => by
    have : NeZero (m + 2) := ⟨by omega⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A.1)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
    obtain ⟨P₁, _, z, hz⟩ := exists_sun_mulVec_eq_single_zero v
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Pi.single_zero] at hz
      apply hv_ne
      have hv_eq : v = (P₁⁻¹).1.1 *ᵥ (P₁.1.1 *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, sun_coe_inv, sun_conjTranspose_mul, Matrix.one_mulVec]
      rw [hv_eq, hz, Matrix.mulVec_zero]
    let A₁ : Matrix.unitaryGroup (Fin (m + 2)) ℂ := P₁.1 * A * (P₁.1)⁻¹
    have hA₁_val : (A₁.1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) = P₁.1.1 * A.1 * (P₁⁻¹).1.1 := rfl
    have hA₁_eig : A₁.1 *ᵥ (Pi.single (0 : Fin (m + 2)) (1 : ℂ)) =
        Pi.single (0 : Fin (m + 2)) lam := by
      have hp_inv : (P₁⁻¹).1.1 *ᵥ (Pi.single (0 : Fin (m + 2)) z) = v := by
        rw [← hz, Matrix.mulVec_mulVec, sun_coe_inv, sun_conjTranspose_mul, Matrix.one_mulVec]
      have hscaled : A₁.1 *ᵥ (z • Pi.single (0 : Fin (m + 2)) (1 : ℂ)) =
          z • Pi.single (0 : Fin (m + 2)) lam := by
        have hsz1 : z • (Pi.single (0 : Fin (m + 2)) (1 : ℂ)) = Pi.single 0 z := by
          ext r; by_cases hr : r = 0 <;> simp [hr]
        have hsz2 : lam • (Pi.single (0 : Fin (m + 2)) z) = z • Pi.single 0 lam := by
          ext r; by_cases hr : r = 0 <;> simp [hr, mul_comm]
        rw [hsz1, hA₁_val, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp_inv,
          hv_mem, Matrix.mulVec_smul, hz, hsz2]
      rw [Matrix.mulVec_smul] at hscaled
      have hinv := congrArg ((z⁻¹ : ℂ) • ·) hscaled
      simpa [smul_smul, inv_mul_cancel₀ hz_ne] using hinv
    have hA₁_col : ∀ r : Fin (m + 2),
        A₁.1 r 0 = (Pi.single (0 : Fin (m + 2)) lam : Fin (m + 2) → ℂ) r := by
      intro r
      have hr := congrFun hA₁_eig r
      rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hr
    have hA₁_00 : A₁.1 0 0 = lam := by simpa using hA₁_col 0
    have hA₁_col_rest : ∀ r : Fin (m + 1), A₁.1 r.succ 0 = 0 := fun r ↦ by
      simpa [Fin.succ_ne_zero] using hA₁_col r.succ
    have hA₁_row_rest : ∀ c : Fin (m + 1), A₁.1 0 c.succ = 0 :=
      (unitary_row_zero_of_col_zero A₁.2 hA₁_00 hA₁_col_rest).2
    let Bmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun r c ↦ A₁.1 r.succ c.succ
    have hA₁_block : A₁.1 =
        Matrix.reindex (succSumEquiv (m + 1)) (succSumEquiv (m + 1))
          (Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 Bmat) := by
      ext r c
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · refine Fin.cases ?_ (fun c' ↦ ?_) c
        · simp [succSumEquiv, hA₁_00]
        · simp [succSumEquiv, hA₁_row_rest c']
      · refine Fin.cases ?_ (fun c' ↦ ?_) c
        · simp [succSumEquiv, hA₁_col_rest r']
        · rfl
    have hB_unit : Bmat ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hu : A₁.1 * (A₁.1)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A₁.2
      rw [hA₁_block] at hu
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.fromBlocks_conjTranspose, conjTranspose_zero] at hu
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply] at hu
      ext r c
      have hrc := congrFun (congrFun hu r.succ) c.succ
      simpa [succSumEquiv, Matrix.one_apply, Fin.succ_inj] using hrc
    obtain ⟨Q, hQ_diag⟩ := unitary_conj_diagonal_by_sun (m + 1) ⟨Bmat, hB_unit⟩
    let P₂ : SUNGroup (m + 2) := embedSUNSucc (m + 1) Q
    refine ⟨P₂ * P₁, fun r c hne ↦ ?_⟩
    have hassoc : (P₂ * P₁).1.1 * A.1 * ((P₂ * P₁)⁻¹).1.1 =
        P₂.1.1 * A₁.1 * (P₂⁻¹).1.1 := by
      rw [_root_.mul_inv_rev, sun_coe_mul, sun_coe_mul, hA₁_val]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hP₂_inv : (P₂⁻¹).1.1 = embedMatSucc ((Q⁻¹).1.1) := by
      dsimp only [P₂]
      rw [← map_inv, embedSUNSucc_val]
    have hconj_block : P₂.1.1 * A₁.1 * (P₂⁻¹).1.1 =
        Matrix.reindex (succSumEquiv (m + 1)) (succSumEquiv (m + 1))
          (Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
            (Q.1.1 * Bmat * (Q⁻¹).1.1)) := by
      rw [embedSUNSucc_val, hP₂_inv, hA₁_block]
      simp only [embedMatSucc, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    rw [hconj_block]
    revert hne
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · refine Fin.cases ?_ (fun c' ↦ ?_) c
      · intro hne
        exact False.elim (hne rfl)
      · intro _
        simp [succSumEquiv]
    · refine Fin.cases ?_ (fun c' ↦ ?_) c
      · intro _
        simp [succSumEquiv]
      · intro hne
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, succSumEquiv,
          Equiv.coe_fn_symm_mk, Fin.cases_succ, Matrix.fromBlocks_apply₂₂]
        exact hQ_diag r' c' (fun hrc ↦ hne (congrArg Fin.succ hrc))

/-- Every `U : SUNGroup N` is conjugate inside `SUNGroup N` to a diagonal element of `SUNGroup N`. -/
theorem sun_conj_diagonal {N : ℕ} (U : SUNGroup N) :
    ∃ P : SUNGroup N, ∀ r c : Fin N, r ≠ c → ((P * U * P⁻¹).1.1) r c = 0 :=
  unitary_conj_diagonal_by_sun N U.1

@[simp] lemma su2Swap_val :
    (su2Swap.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), -1; 1, 0] := rfl

/-- Conjugating `embedSU2InSUN 0 s h0s g` by `embedSU2InSUN 0 r h0r su2Swap` (`0 < r < s`) yields
    `embedSU2InSUN r s hrs g`. -/
private lemma conj_embedSU2_zero_left {N : ℕ} [NeZero N] {r s : Fin N}
    (h0r : (0 : Fin N) < r) (hrs : r < s) (g : SU2Group) :
    let S₀ := embedSU2InSUN 0 r h0r su2Swap
    S₀ * embedSU2InSUN 0 s (lt_trans h0r hrs) g * S₀⁻¹ = embedSU2InSUN r s hrs g := by
  intro S₀
  have h0s : (0 : Fin N) < s := lt_trans h0r hrs
  apply sun_ext
  ext a b
  have hmul : ((S₀ * embedSU2InSUN 0 s h0s g * S₀⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ) a b =
      (S₀.1.1 *ᵥ ((embedSU2InSUN 0 s h0s g).1.1 *ᵥ ((S₀⁻¹).1.1 *ᵥ (Pi.single b 1 : Fin N → ℂ)))) a := by
    have h1 : ((S₀ * embedSU2InSUN 0 s h0s g * S₀⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        (Pi.single b 1 : Fin N → ℂ) =
        S₀.1.1 *ᵥ ((embedSU2InSUN 0 s h0s g).1.1 *ᵥ ((S₀⁻¹).1.1 *ᵥ (Pi.single b 1 : Fin N → ℂ))) := by
      simp only [sun_coe_mul, ← Matrix.mulVec_mulVec]
    have h2 := congrFun h1 a
    rwa [Matrix.mulVec_single_one] at h2
  rw [hmul]
  have hS_inv_col : (S₀⁻¹).1.1 *ᵥ (Pi.single b 1 : Fin N → ℂ) =
      if b = 0 then -(Pi.single r 1 : Fin N → ℂ)
      else if b = r then (Pi.single 0 1 : Fin N → ℂ)
      else (Pi.single b 1 : Fin N → ℂ) := by
    ext k
    rw [Matrix.mulVec_single_one, Matrix.col_apply, sun_coe_inv, embedSU2InSUN_val,
      embedMat2x2_conjTranspose, embedMat2x2_apply]
    by_cases hb0 : b = 0
    · rw [hb0]
      by_cases hk0 : k = 0
      · simp [hk0, h0r.ne, h0r.ne.symm]
      · by_cases hkr : k = r
        · simp [hkr, h0r.ne, h0r.ne.symm]
        · simp [hk0, hkr, Pi.single_eq_of_ne hkr]
    · by_cases hbr : b = r
      · rw [hbr]
        by_cases hk0 : k = 0
        · simp [hk0, h0r.ne, h0r.ne.symm]
        · by_cases hkr : k = r
          · simp [hkr, h0r.ne, h0r.ne.symm]
          · simp [hk0, hkr, h0r.ne.symm, Pi.single_eq_of_ne hk0]
      · simp only [hb0, hbr, ↓reduceIte]
        by_cases hk0 : k = 0
        · simp [hk0, hb0, Ne.symm hb0, hbr, h0r.ne]
        · by_cases hkr : k = r
          · simp [hkr, h0r.ne.symm, hb0, Ne.symm hb0, hbr]
          · simp only [hk0, hkr, ↓reduceIte]
            by_cases hkb : k = b
            · simp [hkb]
            · simp [hkb, Pi.single_eq_of_ne hkb]
  rw [hS_inv_col]
  by_cases hb0 : b = 0
  · simp only [hb0, ↓reduceIte, Matrix.mulVec_neg]
    have hmid : (embedSU2InSUN 0 s h0s g).1.1 *ᵥ (Pi.single r (1 : ℂ)) = Pi.single r 1 := by
      ext k
      rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
      by_cases hk0 : k = 0
      · simp [hk0, h0r.ne, h0r.ne.symm, hrs.ne, hrs.ne.symm]
      · by_cases hks : k = s
        · simp [hk0, hks, h0r.ne, h0r.ne.symm, hrs.ne, hrs.ne.symm]
        · simp [hk0, hks, h0r.ne, h0r.ne.symm, hrs.ne, hrs.ne.symm]
    rw [hmid]
    simp only [S₀, embedSU2InSUN_val, Pi.neg_apply, embedMat2x2_mulVec_apply, embedMat2x2_apply]
    by_cases ha0 : a = 0
    · simp [ha0, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm]
    · by_cases har : a = r
      · simp [har, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm]
      · by_cases has : a = s
        · simp [has, ha0, har, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm,
            hrs.ne, hrs.ne.symm, Pi.single_eq_of_ne hrs.ne.symm]
        · simp [ha0, har, has, Pi.single_eq_of_ne har]
  · by_cases hbr : b = r
    · simp only [hb0, hbr, h0r.ne.symm, ↓reduceIte]
      have hmid : (embedSU2InSUN 0 s h0s g).1.1 *ᵥ (Pi.single (0 : Fin N) (1 : ℂ)) =
          fun k ↦ if k = 0 then g.1.1 0 0 else if k = s then g.1.1 1 0 else 0 := by
        ext k
        rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
        by_cases hk0 : k = 0
        · simp [hk0, h0s.ne, h0s.ne.symm]
        · by_cases hks : k = s
          · simp [hk0, hks, h0s.ne, h0s.ne.symm]
          · simp [hk0, hks, h0s.ne, h0s.ne.symm]
      rw [hmid]
      simp only [S₀, embedSU2InSUN_val, su2Swap_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
      by_cases ha0 : a = 0
      · simp [ha0, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
      · by_cases har : a = r
        · simp [har, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
        · by_cases has : a = s
          · simp [has, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
          · simp [ha0, har, has]
    · simp only [hb0, hbr, ↓reduceIte]
      by_cases hbs : b = s
      · rw [hbs]
        have hmid : (embedSU2InSUN 0 s h0s g).1.1 *ᵥ (Pi.single s (1 : ℂ)) =
            fun k ↦ if k = 0 then g.1.1 0 1 else if k = s then g.1.1 1 1 else 0 := by
          ext k
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          by_cases hk0 : k = 0
          · simp [hk0, h0s.ne, h0s.ne.symm]
          · by_cases hks : k = s
            · simp [hk0, hks, h0s.ne, h0s.ne.symm]
            · simp [hk0, hks, h0s.ne, h0s.ne.symm]
        rw [hmid]
        simp only [S₀, embedSU2InSUN_val, su2Swap_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
        by_cases ha0 : a = 0
        · simp [ha0, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
        · by_cases har : a = r
          · simp [har, h0r.ne, h0r.ne.symm, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
          · by_cases has : a = s
            · simp [has, h0s.ne, h0s.ne.symm, hrs.ne, hrs.ne.symm]
            · simp [ha0, har, has]
      · have hmid : (embedSU2InSUN 0 s h0s g).1.1 *ᵥ (Pi.single b (1 : ℂ)) = Pi.single b 1 := by
          ext k
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          by_cases hk0 : k = 0
          · simp [hk0, hb0, Ne.symm hb0, hbs, Ne.symm hbs]
          · by_cases hks : k = s
            · simp [hk0, hks, hb0, Ne.symm hb0, hbs, Ne.symm hbs]
            · simp [hk0, hks, hb0, Ne.symm hb0, hbs, Ne.symm hbs]
        rw [hmid]
        simp only [S₀, embedSU2InSUN_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
        by_cases ha0 : a = 0
        · simp [ha0, hb0, Ne.symm hb0, hbr, Ne.symm hbr, h0r.ne, h0r.ne.symm, h0s.ne]
        · by_cases har : a = r
          · simp [har, h0r.ne, h0r.ne.symm, hb0, Ne.symm hb0, hbr, Ne.symm hbr, hbs]
          · by_cases has : a = s
            · simp [has, h0s.ne.symm, hrs.ne.symm, hbr, hbs, Ne.symm hbs]
            · simp [ha0, har, has, Pi.single_apply, eq_comm]

/-- Conjugating `embedSU2InSUN 0 b h0b g` by `embedSU2InSUN b c hbc su2Swap` (`0 < b < c`) yields
    `embedSU2InSUN 0 c h0c g`. -/
private lemma conj_embedSU2_zero_right {N : ℕ} [NeZero N] {b c : Fin N}
    (h0b : (0 : Fin N) < b) (hbc : b < c) (g : SU2Group) :
    let S₁ := embedSU2InSUN b c hbc su2Swap
    S₁ * embedSU2InSUN 0 b h0b g * S₁⁻¹ = embedSU2InSUN 0 c (lt_trans h0b hbc) g := by
  intro S₁
  have h0c : (0 : Fin N) < c := lt_trans h0b hbc
  apply sun_ext
  ext r col
  have hmul : ((S₁ * embedSU2InSUN 0 b h0b g * S₁⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ) r col =
      (S₁.1.1 *ᵥ ((embedSU2InSUN 0 b h0b g).1.1 *ᵥ ((S₁⁻¹).1.1 *ᵥ (Pi.single col 1 : Fin N → ℂ)))) r := by
    have h1 : ((S₁ * embedSU2InSUN 0 b h0b g * S₁⁻¹).1.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ
        (Pi.single col 1 : Fin N → ℂ) =
        S₁.1.1 *ᵥ ((embedSU2InSUN 0 b h0b g).1.1 *ᵥ ((S₁⁻¹).1.1 *ᵥ (Pi.single col 1 : Fin N → ℂ))) := by
      simp only [sun_coe_mul, ← Matrix.mulVec_mulVec]
    have h2 := congrFun h1 r
    rwa [Matrix.mulVec_single_one] at h2
  rw [hmul]
  have hS_inv_col : (S₁⁻¹).1.1 *ᵥ (Pi.single col 1 : Fin N → ℂ) =
      if col = b then -(Pi.single c 1 : Fin N → ℂ)
      else if col = c then (Pi.single b 1 : Fin N → ℂ)
      else (Pi.single col 1 : Fin N → ℂ) := by
    ext k
    rw [Matrix.mulVec_single_one, Matrix.col_apply, sun_coe_inv, embedSU2InSUN_val,
      embedMat2x2_conjTranspose, embedMat2x2_apply]
    by_cases hcb : col = b
    · rw [hcb]
      by_cases hkb : k = b
      · simp [hkb, hbc.ne, hbc.ne.symm]
      · by_cases hkc : k = c
        · simp [hkc, hbc.ne, hbc.ne.symm]
        · simp [hkb, hkc, Pi.single_eq_of_ne hkc]
    · by_cases hcc : col = c
      · rw [hcc]
        by_cases hkb : k = b
        · simp [hkb, hbc.ne, hbc.ne.symm]
        · by_cases hkc : k = c
          · simp [hkc, hbc.ne, hbc.ne.symm]
          · simp [hkb, hkc, hbc.ne.symm, Pi.single_eq_of_ne hkb]
      · simp only [hcb, hcc, ↓reduceIte]
        by_cases hkb : k = b
        · simp [hkb, hcb, Ne.symm hcb, hcc, hbc.ne]
        · by_cases hkc : k = c
          · simp [hkc, hbc.ne.symm, hcb, Ne.symm hcb, hcc]
          · simp only [hkb, hkc, ↓reduceIte]
            by_cases hkcol : k = col
            · simp [hkcol]
            · simp [hkcol, Pi.single_eq_of_ne hkcol]
  rw [hS_inv_col]
  by_cases hcb : col = b
  · simp only [hcb, ↓reduceIte, Matrix.mulVec_neg]
    have hmid : (embedSU2InSUN 0 b h0b g).1.1 *ᵥ (Pi.single c (1 : ℂ)) = Pi.single c 1 := by
      ext k
      rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
      by_cases hk0 : k = 0
      · simp [hk0, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
      · by_cases hkb : k = b
        · simp [hk0, hkb, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
        · simp [hk0, hkb, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
    rw [hmid]
    simp only [S₁, embedSU2InSUN_val, Pi.neg_apply, embedMat2x2_mulVec_apply, embedMat2x2_apply]
    by_cases hrb : r = b
    · simp [hrb, hbc.ne, hbc.ne.symm, h0b.ne, h0b.ne.symm]
    · by_cases hrc : r = c
      · simp [hrc, hbc.ne, hbc.ne.symm, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm]
      · by_cases hr0 : r = 0
        · simp [hr0, hrb, hrc, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm,
            hbc.ne, Pi.single_eq_of_ne h0c.ne]
        · simp [hr0, hrb, hrc, Pi.single_eq_of_ne hrc]
  · by_cases hcc : col = c
    · simp only [hcb, hcc, hbc.ne.symm, ↓reduceIte]
      have hmid : (embedSU2InSUN 0 b h0b g).1.1 *ᵥ (Pi.single b (1 : ℂ)) =
          fun k ↦ if k = 0 then g.1.1 0 1 else if k = b then g.1.1 1 1 else 0 := by
        ext k
        rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
        by_cases hk0 : k = 0
        · simp [hk0, h0b.ne, h0b.ne.symm]
        · by_cases hkb : k = b
          · simp [hk0, hkb, h0b.ne, h0b.ne.symm]
          · simp [hk0, hkb, h0b.ne, h0b.ne.symm]
      rw [hmid]
      simp only [S₁, embedSU2InSUN_val, su2Swap_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
      by_cases hr0 : r = 0
      · simp [hr0, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm]
      · by_cases hrb : r = b
        · simp [hrb, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
        · by_cases hrc : r = c
          · simp [hrc, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
          · simp [hr0, hrb, hrc]
    · simp only [hcb, hcc, ↓reduceIte]
      by_cases hc0 : col = 0
      · rw [hc0]
        have hmid : (embedSU2InSUN 0 b h0b g).1.1 *ᵥ (Pi.single (0 : Fin N) (1 : ℂ)) =
            fun k ↦ if k = 0 then g.1.1 0 0 else if k = b then g.1.1 1 0 else 0 := by
          ext k
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          by_cases hk0 : k = 0
          · simp [hk0, h0b.ne, h0b.ne.symm]
          · by_cases hkb : k = b
            · simp [hk0, hkb, h0b.ne, h0b.ne.symm]
            · simp [hk0, hkb, h0b.ne, h0b.ne.symm]
        rw [hmid]
        simp only [S₁, embedSU2InSUN_val, su2Swap_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
        by_cases hr0 : r = 0
        · simp [hr0, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm]
        · by_cases hrb : r = b
          · simp [hrb, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
          · by_cases hrc : r = c
            · simp [hrc, h0b.ne, h0b.ne.symm, h0c.ne, h0c.ne.symm, hbc.ne, hbc.ne.symm]
            · simp [hr0, hrb, hrc]
      · have hmid : (embedSU2InSUN 0 b h0b g).1.1 *ᵥ (Pi.single col (1 : ℂ)) = Pi.single col 1 := by
          ext k
          rw [embedSU2InSUN_val, embedMat2x2_mulVec_apply]
          by_cases hk0 : k = 0
          · simp [hk0, hc0, Ne.symm hc0, hcb, Ne.symm hcb]
          · by_cases hkb : k = b
            · simp [hk0, hkb, hc0, Ne.symm hc0, hcb, Ne.symm hcb]
            · simp [hk0, hkb, hc0, Ne.symm hc0, hcb, Ne.symm hcb]
        rw [hmid]
        simp only [S₁, embedSU2InSUN_val, embedMat2x2_mulVec_apply, embedMat2x2_apply]
        by_cases hrb : r = b
        · simp [hrb, hc0, Ne.symm hc0, hcb, Ne.symm hcb, hcc, hbc.ne, h0b.ne, h0b.ne.symm]
        · by_cases hrc : r = c
          · simp [hrc, hbc.ne.symm, hc0, Ne.symm hc0, hcb, Ne.symm hcb, hcc, Ne.symm hcc, h0c.ne.symm]
          · by_cases hr0 : r = 0
            · simp [hr0, h0b.ne, h0c.ne, hc0, Ne.symm hc0, hcc]
            · simp [hr0, hrb, hrc, Pi.single_apply, eq_comm]

/-- **Normal Subgroup Simplicity Dichotomy for `SUNGroup N` (`sun_normal_dichotomy`):**
    For every `2 ≤ N` and every normal subgroup `K` of `SUNGroup N` (even without assuming `K`
    is closed!), `K = ⊤ ∨ K ≤ Subgroup.center (SUNGroup N)`. -/
theorem sun_normal_dichotomy {N : ℕ} (hN : 2 ≤ N)
    (K : Subgroup (SUNGroup N)) (hK : K.Normal) :
    K = ⊤ ∨ K ≤ Subgroup.center (SUNGroup N) := by
  classical
  have : NeZero N := ⟨by omega⟩
  by_cases hsub : K ≤ Subgroup.center (SUNGroup N)
  · exact Or.inr hsub
  · left
    have hex : ∃ u ∈ K, u ∉ Subgroup.center (SUNGroup N) := by
      by_contra hall
      exact hsub fun u hu ↦ by_contra fun hnc ↦ hall ⟨u, hu, hnc⟩
    rcases hex with ⟨u, hu_mem, hu_nc⟩
    -- Conjugate `u` inside `SUNGroup N` to a diagonal element `d ∈ K`
    obtain ⟨P, hP_diag⟩ := sun_conj_diagonal u
    let d : SUNGroup N := P * u * P⁻¹
    have hd_off : ∀ r c : Fin N, r ≠ c → d.1.1 r c = 0 := hP_diag
    have hd_mem : d ∈ K := hK.conj_mem u hu_mem P
    have hd_nc : d ∉ Subgroup.center (SUNGroup N) := by
      intro hd_c
      apply hu_nc
      rw [Subgroup.mem_center_iff] at hd_c ⊢
      intro g
      have hcomm := hd_c (P * g * P⁻¹)
      have hu_eq : u = P⁻¹ * d * P := by dsimp [d]; group
      rw [hu_eq]
      calc g * (P⁻¹ * d * P)
          = P⁻¹ * ((P * g * P⁻¹) * d) * P := by group
        _ = P⁻¹ * (d * (P * g * P⁻¹)) * P := by rw [hcomm]
        _ = (P⁻¹ * d * P) * g := by group
    -- Since `d` is diagonal and non-central, two diagonal entries `d_{i₀, i₀} ≠ d_{j₀, j₀}` differ
    have hex_pair : ∃ (i₀ j₀ : Fin N), i₀ < j₀ ∧ d.1.1 i₀ i₀ ≠ d.1.1 j₀ j₀ := by
      by_contra hsame
      push Not at hsame
      have hall_eq : ∀ k : Fin N, d.1.1 k k = d.1.1 0 0 := by
        intro k
        rcases lt_trichotomy (0 : Fin N) k with hlt | heq | hgt
        · exact (hsame 0 k hlt).symm
        · rw [← heq]
        · exact False.elim (Nat.not_lt_zero k.1 hgt)
      have hmat_scalar : (d.1.1 : Matrix (Fin N) (Fin N) ℂ) =
          (d.1.1 0 0) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext r c
        by_cases hrc : r = c
        · rw [hrc]; simp [hall_eq c]
        · rw [hd_off r c hrc]; simp [hrc]
      have hpow : (d.1.1 0 0) ^ N = 1 := by
        have hd_det := sun_det d
        rw [hmat_scalar, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd_det
        exact hd_det
      exact hd_nc ((sun_mem_center_iff hN d).mpr
        ⟨d.1.1 0 0, hpow, norm_eq_one_of_pow_eq_one (by omega) hpow, hmat_scalar⟩)
    rcases hex_pair with ⟨i₀, j₀, hij₀, hdiff_ij⟩
    -- Take `R = su2OfPair (1/√2) (1/√2)` and form `[d, embedSU2InSUN i₀ j₀ hij₀ R] ∈ K`
    set α : ℂ := d.1.1 i₀ i₀
    set β : ℂ := d.1.1 j₀ j₀
    have hd_i₀ : d.1.1 i₀ i₀ = α := rfl
    have hd_j₀ : d.1.1 j₀ j₀ = β := rfl
    have hα_unit : α * star α = 1 := by
      have hu_d := congrFun (congrFun (sun_mul_conjTranspose d) i₀) i₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu_d
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hu_d
      have hrest : ∑ x ∈ Finset.univ.erase i₀, d.1.1 i₀ x * star (d.1.1 i₀ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : i₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
        rw [hd_off i₀ x hne, zero_mul]
      rw [hrest, add_zero] at hu_d
      exact hu_d
    have hβ_unit : β * star β = 1 := by
      have hu_d := congrFun (congrFun (sun_mul_conjTranspose d) j₀) j₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu_d
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hu_d
      have hrest : ∑ x ∈ Finset.univ.erase j₀, d.1.1 j₀ x * star (d.1.1 j₀ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : j₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
        rw [hd_off j₀ x hne, zero_mul]
      rw [hrest, add_zero] at hu_d
      exact hu_d
    set ω : ℂ := α * star β
    have hω_unit : ω * star ω = 1 := by
      dsimp only [ω]
      calc (α * star β) * star (α * star β)
          = (α * star α) * (β * star β) := by rw [star_mul, star_star]; ring
        _ = 1 := by rw [hα_unit, hβ_unit, mul_one]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      apply hdiff_ij
      have h2 : α = ω * β := by
        dsimp only [ω]
        calc α = α * (β * star β) := by rw [hβ_unit, mul_one]
          _ = (α * star β) * β := by ring
      rw [h2, h1, one_mul]
    set q : ℝ := (Real.sqrt 2)⁻¹
    have hq2 : q * q = 1 / 2 := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      dsimp only [q]
      field_simp
      linarith
    have hq_norm : Complex.normSq (q : ℂ) + Complex.normSq (q : ℂ) = 1 := by
      rw [Complex.normSq_ofReal, hq2]
      norm_num
    let R : SU2Group := su2OfPair (q : ℂ) (q : ℂ) hq_norm
    let ER : SUNGroup N := embedSU2InSUN i₀ j₀ hij₀ R
    let cElem : SUNGroup N := d * (ER * d⁻¹ * ER⁻¹)
    have hcElem_mem : cElem ∈ K :=
      K.mul_mem hd_mem (hK.conj_mem d⁻¹ (K.inv_mem hd_mem) ER)
    -- Show `cElem = embedSU2InSUN i₀ j₀ hij₀ gComm` for a non-central `gComm ∈ SU2Group`
    have hgComm_norm :
        Complex.normSq ((1 / 2 : ℂ) * (1 + ω)) + Complex.normSq ((1 / 2 : ℂ) * (star ω - 1)) = 1 := by
      have hsum_conj :
          ((1 / 2 : ℂ) * (1 + ω)) * star ((1 / 2 : ℂ) * (1 + ω)) +
          ((1 / 2 : ℂ) * (star ω - 1)) * star ((1 / 2 : ℂ) * (star ω - 1)) = 1 := by
        have halg :
            ((1 / 2 : ℂ) * (1 + ω)) * star ((1 / 2 : ℂ) * (1 + ω)) +
            ((1 / 2 : ℂ) * (star ω - 1)) * star ((1 / 2 : ℂ) * (star ω - 1)) =
              (1 / 2 : ℂ) * (1 + ω * star ω) := by
          simp only [star_mul, star_add, star_sub, star_one, star_div₀, star_ofNat, star_star]
          ring
        rw [halg, hω_unit]
        norm_num
      have hre := congrArg Complex.re hsum_conj
      rwa [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
        Complex.ofReal_re, Complex.ofReal_re, Complex.one_re] at hre
    let gComm : SU2Group :=
      su2OfPair ((1 / 2 : ℂ) * (1 + ω)) ((1 / 2 : ℂ) * (star ω - 1)) hgComm_norm
    have hd_unit_diag : ∀ k : Fin N, d.1.1 k k * star (d.1.1 k k) = 1 := by
      intro k
      have hu_d := congrFun (congrFun (sun_mul_conjTranspose d) k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu_d
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hu_d
      have hrest : ∑ x ∈ Finset.univ.erase k, d.1.1 k x * star (d.1.1 k x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : k ≠ x := (Finset.mem_erase.mp hx).1.symm
        rw [hd_off k x hne, zero_mul]
      rw [hrest, add_zero] at hu_d
      exact hu_d
    have hqc2 : (q : ℂ) * (q : ℂ) = 1 / 2 := by
      calc (q : ℂ) * (q : ℂ) = ((q * q : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 / 2 := by rw [hq2]; push_cast; rfl
    have hα_conj : α * (starRingEnd ℂ) α = 1 := by simpa [Complex.star_def] using hα_unit
    have hβ_conj : β * (starRingEnd ℂ) β = 1 := by simpa [Complex.star_def] using hβ_unit
    have hω_def : α * (starRingEnd ℂ) β = ω := by simp [ω, Complex.star_def]
    have hω_conj_def : β * (starRingEnd ℂ) α = (starRingEnd ℂ) ω := by
      simp [ω, Complex.star_def, Complex.conj_conj]
      ring
    have hcElem_eq : cElem = embedSU2InSUN i₀ j₀ hij₀ gComm := by
      apply sun_ext
      ext r c
      have hmul : (cElem.1.1 : Matrix (Fin N) (Fin N) ℂ) r c =
          (d.1.1 *ᵥ (ER.1.1 *ᵥ ((d⁻¹).1.1 *ᵥ ((ER⁻¹).1.1 *ᵥ (Pi.single c 1 : Fin N → ℂ))))) r := by
        have h1 : (cElem.1.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ (Pi.single c 1 : Fin N → ℂ) =
            d.1.1 *ᵥ (ER.1.1 *ᵥ ((d⁻¹).1.1 *ᵥ ((ER⁻¹).1.1 *ᵥ (Pi.single c 1 : Fin N → ℂ)))) := by
          simp only [cElem, sun_coe_mul, ← Matrix.mulVec_mulVec]
        have h2 := congrFun h1 r
        rwa [Matrix.mulVec_single_one] at h2
      rw [hmul]
      have hd_mulVec : ∀ (v : Fin N → ℂ) (k : Fin N), (d.1.1 *ᵥ v) k = d.1.1 k k * v k := by
        intro v k
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ x ∈ Finset.univ.erase k, d.1.1 k x * v x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [hd_off k x (Finset.mem_erase.mp hx).1.symm, zero_mul]
        rw [hrest, add_zero]
      have hdinv_mulVec : ∀ (v : Fin N → ℂ) (k : Fin N), ((d⁻¹).1.1 *ᵥ v) k = star (d.1.1 k k) * v k := by
        intro v k
        simp only [sun_coe_inv, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ x ∈ Finset.univ.erase k, star (d.1.1 x k) * v x = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [hd_off x k (Finset.mem_erase.mp hx).1, star_zero, zero_mul]
        rw [hrest, add_zero]
      have hERinv_eq : (ER⁻¹).1.1 = embedMat2x2 i₀ j₀ hij₀.ne (R.1.1)ᴴ := by
        rw [sun_coe_inv]; exact embedMat2x2_conjTranspose i₀ j₀ hij₀.ne R.1.1
      dsimp only [ER]
      rw [hd_mulVec, embedSU2InSUN_val, embedMat2x2_mulVec_apply, hdinv_mulVec, hdinv_mulVec,
        hdinv_mulVec, hERinv_eq, embedMat2x2_mulVec_apply, embedMat2x2_mulVec_apply,
        embedMat2x2_mulVec_apply, embedSU2InSUN_val, embedMat2x2_apply]
      by_cases hri : r = i₀
      · rw [hri]
        by_cases hci : c = i₀
        · rw [hci]
          simp only [↓reduceIte, hij₀.ne, hij₀.ne.symm, Pi.single_eq_same,
            Pi.single_eq_of_ne hij₀.ne, Pi.single_eq_of_ne hij₀.ne.symm, R, gComm, su2OfPair_val,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, star_mul, star_add, star_sub, star_one, star_div₀, star_ofNat,
            star_star, Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_conj,
            hd_i₀, hd_j₀]
          linear_combination (α * (starRingEnd ℂ) α + α * (starRingEnd ℂ) β) * hqc2 +
            (1 / 2 : ℂ) * hα_conj + (1 / 2 : ℂ) * hω_def
        · by_cases hcj : c = j₀
          · rw [hcj]
            simp only [↓reduceIte, hij₀.ne, hij₀.ne.symm, Pi.single_eq_same,
              Pi.single_eq_of_ne hij₀.ne, Pi.single_eq_of_ne hij₀.ne.symm, R, gComm, su2OfPair_val,
              Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, star_mul, star_add, star_sub, star_one, star_div₀, star_ofNat,
              star_star, Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_conj,
              hd_i₀, hd_j₀]
            linear_combination (α * (starRingEnd ℂ) α - α * (starRingEnd ℂ) β) * hqc2 +
              (1 / 2 : ℂ) * hα_conj - (1 / 2 : ℂ) * hω_def
          · simp [hci, hcj, Pi.single_eq_of_ne (Ne.symm hci), Pi.single_eq_of_ne (Ne.symm hcj)]
      · by_cases hrj : r = j₀
        · rw [hrj]
          by_cases hci : c = i₀
          · rw [hci]
            simp only [↓reduceIte, hij₀.ne, hij₀.ne.symm, Pi.single_eq_same,
              Pi.single_eq_of_ne hij₀.ne, Pi.single_eq_of_ne hij₀.ne.symm, R, gComm, su2OfPair_val,
              Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, star_mul, star_add, star_sub, star_one, star_div₀, star_ofNat,
              star_star, Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_conj,
              hd_i₀, hd_j₀]
            linear_combination (β * (starRingEnd ℂ) α - β * (starRingEnd ℂ) β) * hqc2 +
              (1 / 2 : ℂ) * hω_conj_def - (1 / 2 : ℂ) * hβ_conj
          · by_cases hcj : c = j₀
            · rw [hcj]
              simp only [↓reduceIte, hij₀.ne, hij₀.ne.symm, Pi.single_eq_same,
                Pi.single_eq_of_ne hij₀.ne, Pi.single_eq_of_ne hij₀.ne.symm, R, gComm, su2OfPair_val,
                Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, star_mul, star_add, star_sub, star_one, star_div₀, star_ofNat,
                star_star, Complex.star_def, map_neg, Complex.conj_ofReal, Complex.conj_conj,
                hd_i₀, hd_j₀]
              linear_combination (β * (starRingEnd ℂ) β + β * (starRingEnd ℂ) α) * hqc2 +
                (1 / 2 : ℂ) * hβ_conj + (1 / 2 : ℂ) * hω_conj_def
            · simp [hij₀.ne.symm, hci, hcj, Pi.single_eq_of_ne (Ne.symm hci),
                Pi.single_eq_of_ne (Ne.symm hcj)]
        · simp only [hri, hrj, ↓reduceIte]
          by_cases hrc : r = c
          · rw [← hrc]
            simpa [Pi.single_eq_same, Complex.star_def] using hd_unit_diag r
          · simp [hrc, Pi.single_eq_of_ne hrc]
    -- `gComm` has non-zero `(1, 0)` entry, hence is NOT in `Subgroup.center SU2Group`
    have hgComm_nc : gComm ∉ Subgroup.center SU2Group := by
      intro hmem
      have h10_ne : gComm.1.1 1 0 ≠ 0 := by
        simp only [gComm, su2OfPair_val, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.head_cons]
        intro h0
        have hsub0 : star ω - 1 = 0 := by
          rcases mul_eq_zero.mp h0 with hhalf | hs
          · norm_num at hhalf
          · exact hs
        have hstar1 : star ω = 1 := sub_eq_zero.mp hsub0
        exact hω_ne1 (by simpa using congrArg star hstar1)
      rcases (su2_mem_center_iff gComm).mp hmem with h1 | hm1
      · rw [h1, Aperanton.LatticeGaugeModel4D.su2_coe_one] at h10_ne
        exact h10_ne rfl
      · rw [hm1, su2NegOne_val] at h10_ne
        simp at h10_ne
    -- Pull back `K` along `embedSU2InSUN i₀ j₀ hij₀` and apply `su2_normal_dichotomy`
    let K_ij := K.comap (embedSU2InSUN i₀ j₀ hij₀)
    have hK_ij_norm : K_ij.Normal := hK.comap (embedSU2InSUN i₀ j₀ hij₀)
    have hgComm_Kij : gComm ∈ K_ij := by
      change embedSU2InSUN i₀ j₀ hij₀ gComm ∈ K
      rwa [← hcElem_eq]
    have hK_ij_top : K_ij = ⊤ := by
      rcases su2_normal_dichotomy K_ij hK_ij_norm with htop | hleZ
      · exact htop
      · exact False.elim (hgComm_nc (hleZ hgComm_Kij))
    have h_ij_in_K : ∀ g : SU2Group, embedSU2InSUN i₀ j₀ hij₀ g ∈ K := fun g ↦ by
      have hg : g ∈ K_ij := by rw [hK_ij_top]; trivial
      exact hg
    -- Transport `(i₀, j₀)` to `(0, j₀)`, then to every `(0, s)`, then to every `(r, s)`
    have h0j₀ : (0 : Fin N) < j₀ := lt_of_le_of_lt (Fin.zero_le i₀) hij₀
    have h_0j₀_in_K : ∀ g : SU2Group, embedSU2InSUN 0 j₀ h0j₀ g ∈ K := by
      by_cases hi0 : i₀ = 0
      · subst hi0; exact h_ij_in_K
      · have h0i : (0 : Fin N) < i₀ := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
        intro g
        let S₀ := embedSU2InSUN 0 i₀ h0i su2Swap
        have hconj := conj_embedSU2_zero_left h0i hij₀ g
        have heq_inv : embedSU2InSUN 0 j₀ h0j₀ g = S₀⁻¹ * embedSU2InSUN i₀ j₀ hij₀ g * S₀ := by
          calc embedSU2InSUN 0 j₀ h0j₀ g
              = S₀⁻¹ * (S₀ * embedSU2InSUN 0 j₀ h0j₀ g * S₀⁻¹) * S₀ := by group
            _ = S₀⁻¹ * embedSU2InSUN i₀ j₀ hij₀ g * S₀ := by rw [hconj]
        rw [heq_inv]
        simpa [mul_assoc] using hK.conj_mem _ (h_ij_in_K g) S₀⁻¹
    have h_0s_in_K : ∀ (s : Fin N) (h0s : (0 : Fin N) < s) (g : SU2Group),
        embedSU2InSUN 0 s h0s g ∈ K := by
      intro s h0s g
      rcases lt_trichotomy s j₀ with hlt | rfl | hgt
      · let S₁ := embedSU2InSUN s j₀ hlt su2Swap
        have hconj := conj_embedSU2_zero_right h0s hlt g
        have heq_inv : embedSU2InSUN 0 s h0s g = S₁⁻¹ * embedSU2InSUN 0 j₀ h0j₀ g * S₁ := by
          calc embedSU2InSUN 0 s h0s g
              = S₁⁻¹ * (S₁ * embedSU2InSUN 0 s h0s g * S₁⁻¹) * S₁ := by group
            _ = S₁⁻¹ * embedSU2InSUN 0 j₀ h0j₀ g * S₁ := by rw [hconj]
        rw [heq_inv]
        simpa [mul_assoc] using hK.conj_mem _ (h_0j₀_in_K g) S₁⁻¹
      · exact h_0j₀_in_K g
      · let S₁ := embedSU2InSUN j₀ s hgt su2Swap
        have hconj := conj_embedSU2_zero_right h0j₀ hgt g
        rw [← hconj]
        exact hK.conj_mem _ (h_0j₀_in_K g) S₁
    have hall_gen_in_K : sunGenSubgroup N ≤ K := by
      rw [sunGenSubgroup, Subgroup.closure_le]
      rintro _ ⟨r, s, hrs, g, rfl⟩
      have h0s : (0 : Fin N) < s := lt_of_le_of_lt (Fin.zero_le r) hrs
      by_cases hr0 : r = 0
      · subst hr0; exact h_0s_in_K s h0s g
      · have h0r : (0 : Fin N) < r := Nat.pos_of_ne_zero fun hv ↦ hr0 (Fin.ext hv)
        let S₀ := embedSU2InSUN 0 r h0r su2Swap
        rw [← conj_embedSU2_zero_left h0r hrs g]
        exact hK.conj_mem _ (h_0s_in_K s h0s g) S₀
    rw [sunGenSubgroup_eq_top N] at hall_gen_in_K
    exact top_unique hall_gen_in_K

/-- **Adjoint Simplicity of `PSU(N) = SUNGroup N ⧸ Subgroup.center (SUNGroup N)`:**
    For every `2 ≤ N`, `SUNGroup N ⧸ Subgroup.center (SUNGroup N)` is a Mathlib `IsSimpleGroup`. -/
theorem isSimpleGroup_quotient_center_sun {N : ℕ} (hN : 2 ≤ N) :
    IsSimpleGroup (SUNGroup N ⧸ Subgroup.center (SUNGroup N)) where
  exists_pair_ne := by
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    have h01 : i₀ < i₁ := by simp [i₀, i₁]
    let s := embedSU2InSUN i₀ i₁ h01 su2Swap
    refine ⟨(1 : SUNGroup N ⧸ Subgroup.center (SUNGroup N)), QuotientGroup.mk s, ?_⟩
    intro heq
    have hmem : s ∈ Subgroup.center (SUNGroup N) :=
      (QuotientGroup.eq_one_iff s).mp heq.symm
    obtain ⟨ζ, _, _, hmat⟩ := (sun_mem_center_iff hN s).mp hmem
    have h_off := congrFun (congrFun hmat i₁) i₀
    simp only [s, embedSU2InSUN_val, embedMat2x2_apply, h01.ne.symm, ↓reduceIte, su2Swap,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.smul_apply, Matrix.one_apply_ne h01.ne.symm, smul_zero] at h_off
    norm_num at h_off
  eq_bot_or_eq_top_of_normal := by
    intro H hH
    set Z := Subgroup.center (SUNGroup N)
    set f := QuotientGroup.mk' Z
    have hf_surj : Function.Surjective f := QuotientGroup.mk'_surjective Z
    rcases sun_normal_dichotomy hN (H.comap f) (hH.comap f) with htop | hleZ
    · right
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := hf_surj q
      have hg : g ∈ H.comap f := by rw [htop]; trivial
      exact hg
    · left
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := hf_surj q
      have hgZ : g ∈ Z := hleZ hq
      have hker : f g = 1 := (QuotientGroup.eq_one_iff g).mpr hgZ
      rw [hker]
      exact Subgroup.one_mem ⊥

instance instIsSimpleGroupQuotientCenterSU3 :
    IsSimpleGroup (SU3Group ⧸ Subgroup.center SU3Group) :=
  isSimpleGroup_quotient_center_sun (by decide)

/-- Simply-connected Cartan `A_{N-1}` root/quotient datum (`|π_1| = 1`, `|Z| = N`) for `SU(N)` (`2 ≤ N`). -/
def sunCentralQuotientDatum (N : ℕ) (hN : 2 ≤ N) : CentralQuotientDatum where
  root := .typeA (N - 1)
  hvalid := by simp [CompactSimpleRootType.isValid]; omega
  pi1Order := 1
  centerOrder := N
  hquot := by
    simp only [CompactSimpleRootType.centerOrderSimplyConnected, one_mul]
    omega

/-- **Inhabitation of `IsCompactConnectedSimpleLieGroup (SUNGroup N)` for All `2 ≤ N`
    (`sunIsCompactConnectedSimpleLieGroup`):**
    Certifies every `SU(N)` (`2 ≤ N`) as a compact connected simple Lie group in `ClayYangMillsDefs`. -/
def sunIsCompactConnectedSimpleLieGroup (N : ℕ) (hN : 2 ≤ N) :
    IsCompactConnectedSimpleLieGroup (SUNGroup N) where
  connected := instConnectedSpaceSUNGroup N
  repDim := N
  hrepDim := hN
  carrier := sunGaugeCarrier N hN
  quotientDatum := sunCentralQuotientDatum N hN
  hCenter_finite := sun_center_finite hN
  hCenter_card := sun_center_card hN
  hClosedNormal_dichotomy := fun K hK _ ↦ sun_normal_dichotomy hN K hK
  hAdjointSimple := isSimpleGroup_quotient_center_sun hN

/-- **Concrete QCD `SU(3)` Compact Connected Simple Lie Group (`su3IsCompactConnectedSimpleLieGroup`):**
    Certifies `SU3Group` directly as an `IsCompactConnectedSimpleLieGroup`. -/
def su3IsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup SU3Group :=
  sunIsCompactConnectedSimpleLieGroup 3 (by decide)

/-- **Two-Sided `SU(1)` Simple Lie Group Refusal (`sun1_not_compactConnectedSimpleLieGroup`):**
    `IsCompactConnectedSimpleLieGroup (SUNGroup 1)` is uninhabited. -/
theorem sun1_not_compactConnectedSimpleLieGroup :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SUNGroup 1)) :=
  ⟨fun L ↦ (sun1_any_dim_gaugeCarrier_isEmpty L.repDim).false L.carrier⟩

/-- **Two-Sided Semisimple Product `SU(3) × SU(2)` Exclusion (`su3ProdSU2_not_compactConnectedSimpleLieGroup`):**
    Although the Standard Model non-Abelian gauge product `SU3Group × SU2Group` is compact, connected,
    and non-commutative, its closed normal factor `SU(3) × {1}` is neither `⊤` nor central, so
    `IsCompactConnectedSimpleLieGroup (SU3Group × SU2Group)` is uninhabited. -/
theorem su3ProdSU2_not_compactConnectedSimpleLieGroup :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SU3Group × SU2Group)) := by
  refine ⟨fun L ↦ ?_⟩
  let K₁ : Subgroup (SU3Group × SU2Group) := MonoidHom.ker (MonoidHom.snd SU3Group SU2Group)
  have hK₁_norm : K₁.Normal := MonoidHom.normal_ker _
  have hK₁_closed : IsClosed (K₁ : Set (SU3Group × SU2Group)) := by
    change IsClosed {p : SU3Group × SU2Group | p.2 = 1}
    exact isClosed_eq continuous_snd continuous_const
  rcases L.hClosedNormal_dichotomy K₁ hK₁_norm hK₁_closed with htop | hleZ
  · have hmem : ((1 : SU3Group), su2Swap) ∈ K₁ := by rw [htop]; trivial
    have h1 : su2Swap = 1 := hmem
    have h00 := congrFun (congrFun (congrArg (fun g : SU2Group ↦ g.1.1) h1) 0) 0
    simp [su2Swap, Aperanton.LatticeGaugeModel4D.su2_coe_one] at h00
  · obtain ⟨g, hne⟩ := not_forall.mp su3_not_mul_comm
    obtain ⟨h', hgh⟩ := not_forall.mp hne
    have hmem : (g, (1 : SU2Group)) ∈ K₁ := rfl
    have hcen : (g, (1 : SU2Group)) ∈ Subgroup.center (SU3Group × SU2Group) := hleZ hmem
    have hcomm := (Subgroup.mem_center_iff.mp hcen) (h', 1)
    have hgcomm : h' * g = g * h' := congrArg Prod.fst hcomm
    exact hgh hgcomm.symm

end

end Aperanton.SUNCompactSimpleLieGroup4D

#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun1_eq_one
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun1_mul_comm
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.continuous_embedSU2InSUN
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.embedSU2InSUN_injective
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sunFundRep_isSubspaceIrreducible
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3FundRep_isSubspaceIrreducible
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_not_mul_comm
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3_not_mul_comm
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_haar_commutator_frustration
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3_haar_commutator_frustration_eq_eight_ninths
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_interfaceICrit_and_asymptotic_freedom
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun1_any_dim_gaugeCarrier_isEmpty
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun1_gaugeCarrier_isEmpty
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_mem_center_iff_of_one_le
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_mem_center_iff
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_center_finite_of_one_le
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_center_finite
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_center_card_of_one_le
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_center_card
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3_center_card
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun2_center_card
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3CenterGen_mem_center
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3CenterGen_pow_three
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3CenterGen_ne_one
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3_neg_id_refused
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.exists_sun_mulVec_eq_single_zero
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sunGenSubgroup_eq_top
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.instPathConnectedSpaceSUNGroup
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.instConnectedSpaceSUNGroup
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.unitary_conj_diagonal_by_sun
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_conj_diagonal
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun_normal_dichotomy
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.isSimpleGroup_quotient_center_sun
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sunIsCompactConnectedSimpleLieGroup
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3IsCompactConnectedSimpleLieGroup
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.sun1_not_compactConnectedSimpleLieGroup
#print axioms Aperanton.SUNCompactSimpleLieGroup4D.su3ProdSU2_not_compactConnectedSimpleLieGroup
