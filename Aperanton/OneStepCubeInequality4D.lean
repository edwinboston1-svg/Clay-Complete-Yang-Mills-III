/-
  Aperanton/OneStepCubeInequality4D.lean -- THEOREM O FOR THE 24-FACE CUBE FIELD OF LANE ΕΥΚΥΚΛΙΑ:
  ITS CONNECTED REFLECTED CORRELATION IS POSITIVE AT EVERY SMALL POSITIVE COUPLING, AND WITH
  SECTION 21 AT COUPLINGS AS LARGE AS ONE WISHES AT EVERY HEIGHT.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 8 (staked before this module, commit a67280a98a); first half of prediction S9.

  `cellCoeffR_nonneg`: a test function with `0 ≤ Re f` has every cell coefficient `≥ 0`.
  `cube_one_step_inequality`: for a symbol `y` with `0 ≤ Re y`, supported in `t₀ ≤ v₀`, `|v| ≤ R`
     with `2 a ≤ t₀` and `R + 2 a < n a`, one of whose cell coefficients at the lattice time `2` is
     positive: there is `b₁ > 0` with `0 < conn (X y) (X y)` for the cube field at every
     `0 < β ≤ b₁`.
  `cube_one_step_latVar_all_heights`: with section 21, couplings as large as one wishes at every
     height that fits.

  What is NOT in this module.  The schedule for one fixed test function (the next module).  No
  bound for a normalised field; no rotation.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCubeField4D
import Aperanton.OneStepCellPositive4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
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
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section CubeInequality

/-- A test function with `0 ≤ Re f` has every cell coefficient `≥ 0`. -/
lemma cellCoeffR_nonneg {N : Fin 4 → ℕ} (a : ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (hre : ∀ v : Spacetime4, 0 ≤ (f v).re) (σ : Site4D N) : 0 ≤ cellCoeffR N a f σ := by
  have hint : Integrable (fun v : Spacetime4 ↦ f v * cellInd N a σ v) :=
    integrable_mul_cellInd N a f σ
  have hreint : cellCoeffR N a f σ = ∫ v : Spacetime4, (f v * cellInd N a σ v).re := by
    unfold cellCoeffR cellCoeff
    exact (integral_re hint).symm
  rw [hreint]
  refine integral_nonneg fun v ↦ ?_
  show (0 : ℝ) ≤ (f v * cellInd N a σ v).re
  by_cases h : cellSite N a v = σ
  · rw [cellInd_of_eq h, mul_one]
    exact hre v
  · rw [cellInd_of_ne h, mul_zero, Complex.zero_re]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THEOREM O FOR THE CUBE FIELD.** -/
theorem cube_one_step_inequality (hN : ∀ μ : Fin 4, 3 ≤ N μ) (hev : ∀ μ : Fin 4, 2 ∣ N μ)
    {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ} (ha : 0 < a) (y : Sym)
    {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (y.1 v).re)
    (hlow : ((2 : ℕ) : ℝ) * a ≤ t₀) (hhigh : R + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : (σ 0).val = 2) (hcσ : 0 < cellCoeffR N a y.1 σ) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ β : ℝ, 0 < β → β ≤ b₁ →
      0 < Aperanton.ClaySpecZeroPropagation4D.conn N a (plaqCubeCellField s) s β
        (MvPolynomial.X y) (MvPolynomial.X y) := by
  have hc := cellCoeffR_time (N := N) hN0 ha hR hbdd hpos hlow hhigh
  have hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (cellRefl0 x) U = plaqCubeCellField s x (reflLinkConfig0 U) :=
    fun x U ↦ plaqCubeCellField_cellRefl0 s hs.conj hs.inv x U
  have hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) →
        plaqCubeCellField s x U = plaqCubeCellField s x V :=
    fun x U V h ↦ plaqCubeCellField_local s x U V h
  have hFeq : Fobs (N := N) s 0 (cubeKappa (cellCoeffR N a y.1) (s 1)) =
      smeared N a (plaqCubeCellField s) y.1 := funext fun U ↦
    (smeared_plaqCube_eq_Fobs s (cellCoeffR N a y.1) U).symm
  have hlow1 : ((1 : ℕ) : ℝ) * a ≤ t₀ := by
    push_cast at hlow ⊢
    linarith
  have hhigh1 : R + ((1 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast at hhigh ⊢
    linarith
  have hsupp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      Fobs s 0 (cubeKappa (cellCoeffR N a y.1) (s 1)) U =
        Fobs s 0 (cubeKappa (cellCoeffR N a y.1) (s 1)) V := by
    intro U V hUV
    rw [hFeq]
    exact smeared_congr_of_posHalf hN0 ha (plaqCubeCellField s) 1 hloc hR hbdd hpos hlow1 hhigh1
      U V hUV
  have hx : ((unshiftSite4D (unshiftSite4D σ 0) 0) 0).val = 0 := by
    rw [unshift_apply_same, unshift_apply_same]
    have e1 : σ 0 - 1 - 1 + 1 = σ 0 - 1 := sub_add_cancel _ _
    have e2 : σ 0 - 1 + 1 = σ 0 := sub_add_cancel _ _
    rcases val_succ_cases (by omega : 2 ≤ N 0) (σ 0 - 1 - 1) with ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [e1] at hv
      rcases val_succ_cases (by omega : 2 ≤ N 0) (σ 0 - 1) with ⟨_, hw⟩ | ⟨_, hw⟩
      · rw [e2] at hw
        omega
      · rw [e2] at hw
        omega
    · rw [e1] at hv
      rcases val_succ_cases (by omega : 2 ≤ N 0) (σ 0 - 1) with ⟨_, hw⟩ | ⟨_, hw⟩
      · rw [e2] at hw
        omega
      · rw [e2] at hw
        omega
  have hback : shiftSite4D (shiftSite4D (unshiftSite4D (unshiftSite4D σ 0) 0) 0) 0 = σ := by
    rw [shiftSite4D_unshiftSite4D, shiftSite4D_unshiftSite4D]
  have h12 : (1 : Fin 4) < 2 := by decide
  have h01 : (0 : Fin 4) < 1 := by decide
  have hκ2 : cubeKappa (cellCoeffR N a y.1) (s 1)
      ((shiftSite4D (shiftSite4D (unshiftSite4D (unshiftSite4D σ 0) 0) 0) 0,
        ⟨((1 : Fin 4), (2 : Fin 4)), h12⟩) : Plaquette4D N) ≠ 0 := by
    rw [hback]
    exact cubeKappa_ne_zero h1 (fun τ ↦ cellCoeffR_nonneg a y.1 hre τ) hcσ _
  obtain ⟨b₁, hb₁, hvar⟩ := one_step_reflected_variance_pos hN hev hN0 hn hs hs0 h1
    (unshiftSite4D (unshiftSite4D σ 0) 0) hx h01 h12 0
    (cubeKappa_win hN0 (s 1) hc) hκ2 hsupp
  refine ⟨b₁, hb₁, fun β hβ hβle ↦ ?_⟩
  have hv := hvar β hβ hβle
  rw [hFeq] at hv
  have hfn1 : rungFn N a (plaqCubeCellField s) (MvPolynomial.X y) =
      smeared N a (plaqCubeCellField s) y.1 :=
    funext fun U ↦ rungFn_X N a (plaqCubeCellField s) y U
  have hfn2 : rungFn N a (plaqCubeCellField s)
        (MvPolynomial.rename symRefl (MvPolynomial.X y) * MvPolynomial.X y) =
      fun U ↦ smeared N a (plaqCubeCellField s) y.1 (reflLinkConfig0 U) *
        smeared N a (plaqCubeCellField s) y.1 U := funext fun U ↦ by
    rw [MvPolynomial.rename_X, rungFn_mul, rungFn_X, rungFn_X]
    show smeared N a (plaqCubeCellField s) (reflFn y.1) U * _ = _
    rw [smeared_timeRefl ha (plaqCubeCellField s) hcell y.1 U]
  unfold Aperanton.ClaySpecZeroPropagation4D.conn rungEv
  rw [hfn2, hfn1, ← pow_two]
  exact hv

/-- **THE ONE-STEP INEQUALITY AND SECTION 21 FOR THE CUBE FIELD.** -/
theorem cube_one_step_latVar_all_heights (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ}
    (ha : 0 < a) {t₀ R : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hlow : ((1 : ℕ) : ℝ) * a ≤ t₀) (J : ℕ)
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
    (hreq : ∀ v : Spacetime4, 0 ≤ ((symShift (a * ((1 : ℕ) : ℝ)) y).1 v).re)
    (hhigh₁ : R₁ + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : (σ 0).val = 2)
    (hcσ : 0 < cellCoeffR N a (symShift (a * ((1 : ℕ) : ℝ)) y).1 σ) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a
      (plaqCubeCellField s) R₂ hR₂ t₀ ht₀ (symShift (a * (k : ℝ)) y).1 hb₂ hp₂ := by
  have hcont : ∀ x : Site4D N, Continuous (plaqCubeCellField (G := G) s x) :=
    fun x ↦ continuous_plaqCubeCellField hs.cont x
  have hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (cellRefl0 x) U = plaqCubeCellField s x (reflLinkConfig0 U) :=
    fun x U ↦ plaqCubeCellField_cellRefl0 s hs.conj hs.inv x U
  have hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) →
        plaqCubeCellField s x U = plaqCubeCellField s x V :=
    fun x U V h ↦ plaqCubeCellField_local s x U V h
  have hcov : ∀ (x v : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U :=
    fun x v U ↦ plaqCubeCellField_shift s x v U
  obtain ⟨b₁, hb₁pos, hO⟩ := cube_one_step_inequality hN hev hN0 hn hs hs0 h1 ha
    (symShift (a * ((1 : ℕ) : ℝ)) y) hR₁ hb₁ hq2 hreq le_rfl hhigh₁ hσ hcσ
  have hposβ : 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s b₁ N a (plaqCubeCellField s)
      R₁ hR₁ t₀ ht₀ (symShift (a * ((1 : ℕ) : ℝ)) y).1 hb₁ hp₁ := by
    rw [Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs.cont b₁ hcont
      (symShift (a * ((1 : ℕ) : ℝ)) y) R₁ hR₁ t₀ ht₀ hb₁ hp₁]
    exact hO b₁ hb₁pos le_rfl
  exact Aperanton.ClaySpecCouplingAnalytic4D.exists_coupling_ge_latVar_pos hN0 hs.cont hs.conj
    hs.inv ha hcont 1 hloc hcov hcell hR ht₀ hlow J hhigh y hy hk1 hkJ R₁ hR₁ hb₁ hp₁ R₂ hR₂
    hb₂ hp₂ hposβ B

end CubeInequality

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.cellCoeffR_nonneg
#print axioms Aperanton.OneStep4D.cube_one_step_inequality
#print axioms Aperanton.OneStep4D.cube_one_step_latVar_all_heights
