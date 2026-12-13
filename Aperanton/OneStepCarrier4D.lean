/-
  Aperanton/OneStepCarrier4D.lean -- THEOREM O FOR THE PLAQUETTE FUNCTION OF EVERY CARRIER.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb); prediction S5, "of every carrier".

  `integral_wilsonPlaq_eq_zero`: the Haar integral of Wilson's plaquette function of a carrier
     (a continuous unitary representation of dimension at least two with no invariant subspace)
     is `0`, by the tree's orthogonality of the characters against the trivial representation.
  `isCentralSym_wilsonPlaq`: it is continuous, central and symmetric.
  `carrier_one_step_inequality`, `carrier_one_step_latVar_all_heights`: Theorem O and its
     composition with section 21 for the plaquette cell field of the carrier.

  What is NOT in this module.  Nothing uniform in the rung.  No bound for a normalised field.
  No term of `GroundedYangMills4D G L`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepInequality4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE HAAR INTEGRAL OF WILSON'S PLAQUETTE FUNCTION OF A CARRIER IS `0`.** -/
theorem integral_wilsonPlaq_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ∫ g : G, C.wilsonPlaq g ∂(probHaar G) = 0 := by
  have hnequiv : ¬ IsEquivRep C.rep (trivialContUnitaryRep G) := by
    rintro ⟨e_lin, _⟩
    have hcard := LinearEquiv.finrank_eq e_lin
    simp only [Module.finrank_fin_fun] at hcard
    have := C.two_le_dim
    omega
  have horth := schur_subspace_character_orthog C.rep (trivialContUnitaryRep G)
    C.subspace_irred (trivialContUnitaryRep_isSubspaceIrreducible G) hnequiv
  have htriv_char : ∀ g : G, (trivialContUnitaryRep G).char g = 1 := by
    intro g
    simp [ContUnitaryRep.char, trivialContUnitaryRep, Matrix.trace]
  simp_rw [htriv_char, map_one, mul_one] at horth
  have hint_c : Integrable C.rep.char (probHaar G) :=
    C.rep.continuous_char.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint_c
  show (∫ x : G, Complex.reCLM (C.rep.char x) ∂probHaar G) = 0
  rw [hre, horth]
  rfl

/-- Wilson's plaquette function of a carrier is continuous, central and symmetric. -/
theorem isCentralSym_wilsonPlaq {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    IsCentralSym C.wilsonPlaq :=
  ⟨C.continuous_wilsonPlaq, C.wilsonPlaq_conj, C.wilsonPlaq_inv⟩

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THEOREM O FOR EVERY CARRIER.** -/
theorem carrier_one_step_inequality {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a) (y : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : ((2 : ℕ) : ℝ) * a ≤ t₀) (hhigh : R + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : (σ 0).val = 2) (hcσ : cellCoeffR N a y.1 σ ≠ 0) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ β : ℝ, 0 < β → β ≤ b₁ →
      0 < Aperanton.ClaySpecZeroPropagation4D.conn N a (plaqCellField C.wilsonPlaq)
        C.wilsonPlaq β (MvPolynomial.X y) (MvPolynomial.X y) :=
  one_step_inequality hN hev hN0 hn (isCentralSym_wilsonPlaq C) (integral_wilsonPlaq_eq_zero C)
    (wilsonPlaq_one_pos C).ne' ha y hR hbdd hpos hlow hhigh hσ hcσ

/-- **THE LATTICE VARIANCE FUNCTIONAL OF THE PLAQUETTE CELL FIELD OF A CARRIER IS POSITIVE AT
COUPLINGS AS LARGE AS ONE WISHES, AT EVERY HEIGHT THAT FITS.** -/
theorem carrier_one_step_latVar_all_heights {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 8 ≤ n) {a : ℝ} (ha : 0 < a) {t₀ R : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hlow : ((1 : ℕ) : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + ((1 : ℕ) : ℝ) * a < (n : ℝ) * a)
    (y : Sym) (hy : y ∈ Aperanton.ClaySpecZeroPropagation4D.boxSyms t₀ R) {k : ℕ} (hk1 : 1 ≤ k)
    (hkJ : k ≤ J) (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hb₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2)
    (hp₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    (R₂ : ℝ) (hR₂ : 0 < R₂)
    (hb₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R₂ ^ 2)
    (hp₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    (hq2 : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 →
      ((2 : ℕ) : ℝ) * a ≤ v 0)
    (hhigh₁ : R₁ + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : (σ 0).val = 2)
    (hcσ : cellCoeffR N a (symShift (a * ((1 : ℕ) : ℝ)) y).1 σ ≠ 0) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq β N a
      (plaqCellField C.wilsonPlaq) R₂ hR₂ t₀ ht₀ (symShift (a * (k : ℝ)) y).1 hb₂ hp₂ :=
  one_step_latVar_all_heights hN hev hN0 hn (isCentralSym_wilsonPlaq C)
    (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne' ha hR ht₀ hlow J hhigh y hy hk1
    hkJ R₁ hR₁ hb₁ hp₁ R₂ hR₂ hb₂ hp₂ hq2 hhigh₁ hσ hcσ B

end Carrier

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.integral_wilsonPlaq_eq_zero
#print axioms Aperanton.OneStep4D.carrier_one_step_inequality
#print axioms Aperanton.OneStep4D.carrier_one_step_latVar_all_heights
