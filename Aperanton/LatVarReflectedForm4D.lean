/-
  Aperanton/LatVarReflectedForm4D.lean -- THE LATTICE VARIANCE FUNCTIONAL AS A DOUBLE SUM OVER THE
  PAIRS OF SITES, AND AS THE REFLECTED VARIANCE OF THE KERNEL'S SMEARED FIELD.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 81 (staked before this module, commit d9e58874ca) as corrected by section 82 (commit
  3e3db51dc6, before the first compile of this file): the rows are RV1 to RV7.  It is the first
  half of H1 of the chain of section 77 for the record's 5.1 (ii).  Seat iii-6f, 2026-11-19.

  The kernel states these facts for polynomials in real-valued symbols (`rungEv`, `conn`:
  `ClaySpecZeroPropagation4D.latVar_eq_conn`, `conn_shift_shift`).  This module states them for
  the SITES, which is the form the regrouping by layers consumes.  `smeared`, `cellCoeffR` and
  `continuous_smeared` are the kernel's (`ClaySpecSmearedField4D`); nothing of them is redefined.

  `cR σ = cellCoeffR N a f σ` is the real part of the integral of the test function over the cell
  of the site `σ`, `θ = reflLinkConfig0`, `κ = fieldMean`.

   RV1  `re_latticeSchwinger_two_reflPair`: for a field that reads the cell and `0 < a`,
        `Re L₂(reflPair f) = Σ_σ Σ_τ E[φ_σ(θU) φ_τ(U)] ((c σ).re (c τ).re + (c σ).im (c τ).im)`.
        Its two steps are the kernel's own, internal to the proof of
        `ClaySpecCellReflection4D.latticeSchwinger_two_reflPair_nonneg`; here they are a theorem.
   RV2  `latVar_eq_sum_pair`: for a continuous field, covariant under the translations, that
        reads the cell, and a test function with real cell coefficients:
        `latVar … f = Σ_σ Σ_τ cR σ · cR τ · (E[φ_σ(θU) φ_τ(U)] - κ^2)`.
   RV3  `expect_smeared`: `E[smeared N a φ f] = κ · Σ_σ cR σ`.
   RV4  `expect_refl_smeared_mul`: `E[smeared f (θU) · smeared f U]` as the double sum.
   RV5  `latVar_eq_refl_var`: `latVar … f = E[smeared f (θU) · smeared f U] - E[smeared f]^2`.
   RV6  `latVar_plaqCube_eq_refl_var`: RV5 for the cube field.
   RV7  `cellRefl0_add_single`, `expect_refl_pair_shift0`: the reflected pair of two sites
        depends on the sum of their times (the site form of the kernel's `conn_shift_shift`).
   and  `cellCoeff_im_of_real`: a real-valued test function has real cell coefficients.

  RV2 and RV5 ask nothing of the support of the test function against the plane or the torus.

  WHAT IS NOT PROVED.  That the cell coefficients of `cubeBump4D` are a product; the grouping of
  the double sum by layers; the positivity of any term; a Schwarz inequality; the reflection
  through a layer.  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum
  gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecLatticeVariance4D
import Aperanton.ClaySpecSmearedField4D
import Aperanton.ContinuumO4Restoration4D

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

namespace Aperanton.LatVarReflectedForm4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D

noncomputable section

/-- A real-valued test function has real cell coefficients. -/
lemma cellCoeff_im_of_real {N : Fin 4 → ℕ} {a : ℝ} {f : SchwartzMap Spacetime4 ℂ}
    (hf : ∀ v : Spacetime4, (f v).im = 0) (σ : Site4D N) : (cellCoeff N a f σ).im = 0 := by
  rw [cellCoeff_ofReal hf σ]
  exact Complex.ofReal_im _

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The reflected pair as a double sum over the sites -/

/-- **RV1. THE REAL PART OF THE TWO-POINT DISTRIBUTION AT A REFLECTED PAIR** is the double sum
over the sites of the reflected pair of the field against the real and the imaginary parts of the
cell coefficients. -/
theorem re_latticeSchwinger_two_reflPair (s : G → ℝ) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ_cell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (latticeSchwinger s β N a φ 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) *
          ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re +
            (cellCoeff N a f σ).im * (cellCoeff N a f τ).im) := by
  have hsum := latticeSchwinger_two_pair s β N a φ
    (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 (reflConj4 f) f
    (fun x ↦ reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x)
  have hsum2 : latticeSchwinger s β N a φ 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ((ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (cellCoeff N a f σ) * cellCoeff N a f τ) := by
    rw [hsum, ← Equiv.sum_comp cellRefl0Equiv]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    show ((pairKernel s β N φ (cellRefl0 σ) τ : ℝ) : ℂ) *
        (cellCoeff N a (reflConj4 f) (cellRefl0 σ) * cellCoeff N a f τ) = _
    rw [cellCoeff_reflConj4 ha, cellRefl0_involutive]
    have hK : pairKernel s β N φ (cellRefl0 σ) τ =
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) := by
      show ymExpect4D G s β N (fun U ↦ φ (cellRefl0 σ) U * φ τ U) = _
      simp only [hφ_cell]
    rw [hK]
  rw [hsum2, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ## Part 2. The lattice variance functional as a double sum over the pairs of sites -/

/-- **RV2. THE LATTICE VARIANCE FUNCTIONAL IS A DOUBLE SUM OVER THE PAIRS OF SITES**, with the
real cell coefficients as the weights and the connected reflected pair of the field as the
kernel. -/
theorem latVar_eq_sum_pair {s : G → ℝ} (hs : Continuous s) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hreal : ∀ σ : Site4D N, (cellCoeff N a f σ).im = 0) :
    latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ *
          (ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) -
            fieldMean s β N φ ^ 2) := by
  have hpair : ∀ σ τ : Site4D N,
      ymExpect4D G s β N (fun U ↦
        centred s β N φ σ (reflLinkConfig0 U) * centred s β N φ τ U) =
      ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) -
        fieldMean s β N φ ^ 2 := by
    intro σ τ
    have h := pair_centred hs β hcont hcov (cellRefl0 σ) τ
    simp only [hcell] at h
    exact h
  rw [latVar_eq_centred hs β a hcont hcov R hR t₀ ht₀ f hf_bdd hf_pos,
    re_latticeSchwinger_two_reflPair s β ha (centred s β N φ)
      (fun x U ↦ readsCell_centred β hcell x U) R hR t₀ ht₀ f hf_bdd hf_pos]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hσ := hreal σ
  have hτ := hreal τ
  rw [hpair σ τ, hσ, hτ]
  show _ = (cellCoeff N a f σ).re * (cellCoeff N a f τ).re * _
  ring

/-! ## Part 3. The kernel's smeared field -/

/-- **RV3. THE MEAN OF THE SMEARED FIELD.** -/
theorem expect_smeared {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ℝ)
    (f : SchwartzMap Spacetime4 ℂ) {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U) :
    ymExpect4D G s β N (smeared N a φ f) =
      fieldMean s β N φ * ∑ σ : Site4D N, cellCoeffR N a f σ := by
  have h1 := ymExpect4D_sum (G := G) (N := N) hs β Finset.univ
    (fun (σ : Site4D N) (U : Link4D N → G) ↦ cellCoeffR N a f σ * φ σ U)
    (fun σ _ ↦ continuous_const.mul (hcont σ))
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
    (cellCoeffR N a f σ) (φ σ)
  have h3 : ymExpect4D G s β N (φ σ) = fieldMean s β N φ := mean_site β hcov σ
  rw [h3] at h2
  refine h2.trans ?_
  ring

/-- **RV4. THE REFLECTED PAIR OF THE SMEARED FIELD** as the double sum over the sites. -/
theorem expect_refl_smeared_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) (a : ℝ)
    (f : SchwartzMap Spacetime4 ℂ) {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x)) :
    ymExpect4D G s β N
        (fun U ↦ smeared N a φ f (reflLinkConfig0 U) * smeared N a φ f U) =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ *
          ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G
  have hterm : ∀ σ τ : Site4D N, Continuous (fun U : Link4D N → G ↦
      cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U)) :=
    fun σ τ ↦ continuous_const.mul (((hcont σ).comp hθ).mul (hcont τ))
  have hfun : (fun U : Link4D N → G ↦
      smeared N a φ f (reflLinkConfig0 U) * smeared N a φ f U) =
      fun U ↦ ∑ σ : Site4D N, ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U) := by
    funext U
    unfold smeared
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  have h1 : ymExpect4D G s β N (fun U ↦ ∑ σ : Site4D N, ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U)) =
      ∑ σ : Site4D N, ymExpect4D G s β N (fun U ↦ ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U)) :=
    ymExpect4D_sum hs β Finset.univ _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦ hterm σ τ
  have h2 : ∀ σ : Site4D N, ymExpect4D G s β N (fun U ↦ ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U)) =
      ∑ τ : Site4D N, ymExpect4D G s β N (fun U ↦
        cellCoeffR N a f σ * cellCoeffR N a f τ * (φ σ (reflLinkConfig0 U) * φ τ U)) :=
    fun σ ↦ ymExpect4D_sum hs β Finset.univ _ fun τ _ ↦ hterm σ τ
  rw [hfun, h1]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [h2 σ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
    (cellCoeffR N a f σ * cellCoeffR N a f τ) (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U)

/-- **RV5. THE LATTICE VARIANCE FUNCTIONAL IS THE REFLECTED VARIANCE OF THE SMEARED FIELD**, for a
continuous field, covariant under the translations, that reads the cell, and a test function whose
cell coefficients are real. -/
theorem latVar_eq_refl_var {s : G → ℝ} (hs : Continuous s) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hreal : ∀ σ : Site4D N, (cellCoeff N a f σ).im = 0) :
    latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos =
      ymExpect4D G s β N
          (fun U ↦ smeared N a φ f (reflLinkConfig0 U) * smeared N a φ f U) -
        ymExpect4D G s β N (smeared N a φ f) ^ 2 := by
  have hsq : (fieldMean s β N φ * ∑ σ : Site4D N, cellCoeffR N a f σ) ^ 2 =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        cellCoeffR N a f σ * cellCoeffR N a f τ * fieldMean s β N φ ^ 2 := by
    have e : (fieldMean s β N φ * ∑ σ : Site4D N, cellCoeffR N a f σ) ^ 2 =
        fieldMean s β N φ ^ 2 * ((∑ σ : Site4D N, cellCoeffR N a f σ) *
          ∑ τ : Site4D N, cellCoeffR N a f τ) := by ring
    rw [e, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  rw [latVar_eq_sum_pair hs β ha hcont hcov hcell R hR t₀ ht₀ f hf_bdd hf_pos hreal,
    expect_refl_smeared_mul hs β a f hcont, expect_smeared hs β a f hcont hcov, hsq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  ring

/-- **RV6. THE CUBE FIELD.** -/
theorem latVar_plaqCube_eq_refl_var {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hreal : ∀ σ : Site4D N, (cellCoeff N a f σ).im = 0) :
    latVar s β N a (plaqCubeCellField s) R hR t₀ ht₀ f hf_bdd hf_pos =
      ymExpect4D G s β N
          (fun U ↦ smeared N a (plaqCubeCellField s) f (reflLinkConfig0 U) *
            smeared N a (plaqCubeCellField s) f U) -
        ymExpect4D G s β N (smeared N a (plaqCubeCellField s) f) ^ 2 :=
  latVar_eq_refl_var (φ := plaqCubeCellField s) hs β ha
    (fun x ↦ continuous_plaqCubeCellField hs x)
    (fun x v U ↦ plaqCubeCellField_shift s x v U)
    (fun x U ↦ plaqCubeCellField_cellRefl0 s hs_conj hs_inv x U)
    R hR t₀ ht₀ f hf_bdd hf_pos hreal

/-! ## Part 4. The reflected pair of two sites depends on the sum of their times -/

/-- The cell reflection of a site one step up in time is the cell reflection one step down. -/
lemma cellRefl0_add_single (σ : Site4D N) :
    cellRefl0 (σ + (Pi.single 0 1 : Site4D N)) = cellRefl0 σ - (Pi.single 0 1 : Site4D N) := by
  funext ν
  by_cases hν : ν = 0
  · subst hν
    change Function.update (σ + (Pi.single 0 1 : Site4D N)) 0
        (-(σ + (Pi.single 0 1 : Site4D N)) 0 - 1) 0 =
      Function.update σ 0 (-σ 0 - 1) 0 - (Pi.single 0 1 : Site4D N) 0
    rw [Function.update_self, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    ring
  · change Function.update (σ + (Pi.single 0 1 : Site4D N)) 0
        (-(σ + (Pi.single 0 1 : Site4D N)) 0 - 1) ν =
      Function.update σ 0 (-σ 0 - 1) ν - (Pi.single 0 1 : Site4D N) ν
    rw [Function.update_of_ne hν, Function.update_of_ne hν, Pi.add_apply,
      Pi.single_eq_of_ne hν]
    simp

/-- **RV7. THE REFLECTED PAIR OF TWO SITES DEPENDS ON THE SUM OF THEIR TIMES.** -/
theorem expect_refl_pair_shift0 (s : G → ℝ) (β : ℝ) {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (σ τ : Site4D N) :
    ymExpect4D G s β N (fun U ↦
        φ (σ + (Pi.single 0 1 : Site4D N)) (reflLinkConfig0 U) * φ τ U) =
      ymExpect4D G s β N (fun U ↦
        φ σ (reflLinkConfig0 U) * φ (τ + (Pi.single 0 1 : Site4D N)) U) := by
  have hL : (fun U : Link4D N → G ↦
      φ (σ + (Pi.single 0 1 : Site4D N)) (reflLinkConfig0 U) * φ τ U) =
      fun U ↦ φ (cellRefl0 σ - (Pi.single 0 1 : Site4D N)) U * φ τ U := by
    funext U
    rw [← hcell, cellRefl0_add_single]
  have hsh := ymExpect4D_shiftConfig (G := G) (N := N) s β (Pi.single 0 1 : Site4D N)
    (fun V : Link4D N → G ↦
      φ σ (reflLinkConfig0 V) * φ (τ + (Pi.single 0 1 : Site4D N)) V)
  have hpt : (fun U : Link4D N → G ↦
      (fun V : Link4D N → G ↦
        φ σ (reflLinkConfig0 V) * φ (τ + (Pi.single 0 1 : Site4D N)) V)
          (shiftConfig (Pi.single 0 1 : Site4D N) U)) =
      fun U ↦ φ (cellRefl0 σ - (Pi.single 0 1 : Site4D N)) U * φ τ U := by
    funext U
    change φ σ (reflLinkConfig0 (shiftConfig (Pi.single 0 1 : Site4D N) U)) *
        φ (τ + (Pi.single 0 1 : Site4D N)) (shiftConfig (Pi.single 0 1 : Site4D N) U) =
      φ (cellRefl0 σ - (Pi.single 0 1 : Site4D N)) U * φ τ U
    have h := hcov (cellRefl0 σ - (Pi.single 0 1 : Site4D N)) (Pi.single 0 1 : Site4D N) U
    rw [sub_add_cancel] at h
    rw [← hcell, hcov τ (Pi.single 0 1 : Site4D N) U, h]
  have hE1 := congrArg (fun F : (Link4D N → G) → ℝ ↦ ymExpect4D G s β N F) hL
  have hE2 := congrArg (fun F : (Link4D N → G) → ℝ ↦ ymExpect4D G s β N F) hpt
  exact hE1.trans (hE2.symm.trans hsh)

end

end Aperanton.LatVarReflectedForm4D

#print axioms Aperanton.LatVarReflectedForm4D.cellCoeff_im_of_real
#print axioms Aperanton.LatVarReflectedForm4D.re_latticeSchwinger_two_reflPair
#print axioms Aperanton.LatVarReflectedForm4D.latVar_eq_sum_pair
#print axioms Aperanton.LatVarReflectedForm4D.expect_smeared
#print axioms Aperanton.LatVarReflectedForm4D.expect_refl_smeared_mul
#print axioms Aperanton.LatVarReflectedForm4D.latVar_eq_refl_var
#print axioms Aperanton.LatVarReflectedForm4D.latVar_plaqCube_eq_refl_var
#print axioms Aperanton.LatVarReflectedForm4D.expect_refl_pair_shift0
