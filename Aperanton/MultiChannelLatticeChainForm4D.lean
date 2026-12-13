import Aperanton.MultiChannelContinuumDischarges4D
import Aperanton.LatticeChainForm4D
import Aperanton.CubeBumpLayerForm4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The reflection form of a lattice family of several sign-covariant fields is a Wilson
  expectation of chain polynomials (`Aperanton.MultiChannelLatticeChainForm4D`, `MF0`–`MF3`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9V
(commit `6969254d64`), module 1 of four. 2026-11-29.

A torus `N`, a spacing `a > 0`, a family of site fields `φ : ι → Site4D N → (Link4D N → G) → ℝ`
and signs `θ : ι → ℝ` with `θ α · θ α = 1`. It is the multi-channel form of
`Aperanton.LatticeChainForm4D` (one field, the sign `+1`).

## What this file proves

- `MF0` (`mixedSchwinger_prod_eq_expect`): the mixed lattice Schwinger function at a product
  of compactly supported real test functions is the Wilson expectation of the product of the
  smeared fields. `smeared_timeRefl_signed`: for a field with
  `φ (cellRefl0 x) U = θ · φ x (reflLinkConfig0 U)`, `θ` times the smeared field of the
  reflected test function is the smeared field at the reflected configuration. BOTH STATEMENTS
  ARE IN THE LIBRARY AS PRIVATE LEMMAS of `Aperanton.MultiChannelContinuumDischarges4D`
  (`latticeMixedSchwinger_prod_eq_expect`, `smeared_signed_timeRefl`); their texts are cut from
  that file by a script and stated here in public, with the proofs unchanged.
- `MF1` (`latMixS`, `mcChainMono`, `mcChainPoly`): the family of linear maps on the
  off-diagonal submodule, and the monomial and the polynomial of a combination of chains.
- `MF2` (`mcPairVal_latMixS_re`, `mcKern_latMixS`, `mcForm_latMixS`, `mcForm_latMixS_vac`):
  `mcForm (latMixS …) θ x y = E[mcChainPoly x (θU) · mcChainPoly y U]`, and against the vacuum
  the mean of the polynomial. The product of signs of `mcPairVal` cancels against the signs
  of the reflected smeared fields.
- `MF3` (`mcForm_latMixS_shift`): for fields that move with the time shift,
  `mcForm (latMixS …) θ x (mcShiftLin (a j) y) = E[mcChainPoly x (θU) · mcChainPoly y (τ_j U)]`.

## What this file does not prove

No cluster inequality, no bound, no statement at a cold box. That the chain polynomial of a
family of fields is a function of a time window is the next module's.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeChainForm4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ContinuumRungBridge4D Aperanton.OneStep4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.LatticeChainForm4D Aperanton.CubeBumpLayerForm4D

noncomputable section

/-! ## Section 1 (`MF0`). Two statements of the library, in public -/

/-- **`MF0`.** The mixed lattice Schwinger function at a product of compactly supported real test
functions is the Wilson expectation of the product of the smeared fields. -/
theorem mixedSchwinger_prod_eq_expect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ (k : Fin n) (x : Site4D N), Continuous (φs k x))
    (R : ℝ) (hR : 0 < R) (f : Fin n → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hreal : ∀ (k : Fin n) (v : Spacetime4), (f k v).im = 0) :
    latticeMixedSchwinger s β N a n φs (schwartzProdOfCpt n R f hR hf) =
      ((ymExpect4D G s β N
        (fun U ↦ ∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.smeared N a (φs k) (f k) U) : ℝ) :
          ℂ) := by
  classical
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hpt : ∀ x : SpacetimeN n,
      schwartzProdOfCpt n R f hR hf x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ) =
      ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n,
          (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k))) *
          ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φs k (σ k) U) : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single
      (fun k : Fin n ↦ Aperanton.ClaySpecCellReflection4D.cellSite N a (x k))]
    · rw [schwartzProdOfCpt_apply]
      have h1 : ∏ k : Fin n, (f k (x k) *
          Aperanton.ClaySpecCellReflection4D.cellInd N a
            (Aperanton.ClaySpecCellReflection4D.cellSite N a (x k)) (x k)) =
          ∏ k : Fin n, f k (x k) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [Aperanton.ClaySpecCellReflection4D.cellInd_of_eq rfl, mul_one]
      rw [h1]; rfl
    · intro σ _ hσ
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [Aperanton.ClaySpecCellReflection4D.cellInd_of_ne (Ne.symm hk), mul_zero]),
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint : ∀ σ : Fin n → Site4D N, Integrable (fun x : SpacetimeN n ↦
      (∏ k : Fin n,
        (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k))) *
        ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φs k (σ k) U) : ℝ) : ℂ)) volume := by
    intro σ
    have h := Integrable.fintype_prod (ι := Fin n) (E := Spacetime4) (𝕜 := ℂ)
      (f := fun (k : Fin n) (v : Spacetime4) ↦
        f k v * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) v)
      (μ := fun _ ↦ (volume : Measure Spacetime4))
      (fun k ↦ Aperanton.ClaySpecCellReflection4D.integrable_mul_cellInd N a (f k) (σ k))
    have h' : Integrable (fun x : SpacetimeN n ↦
        ∏ k : Fin n, (f k (x k) * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) (x k)))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure Spacetime4)) := h
    exact h'.mul_const _
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun σ _ ↦ hint σ]
  have hexp : (fun U : Link4D N → G ↦
      ∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.smeared N a (φs k) (f k) U) =
      fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U := by
    funext U
    unfold Aperanton.ClaySpecSmearedField4D.smeared
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_mul_distrib
  have hsum : ymExpect4D G s β N (fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U) =
      ∑ σ : Fin n → Site4D N, ymExpect4D G s β N (fun U ↦
        (∏ k : Fin n, Aperanton.ClaySpecSmearedField4D.cellCoeffR N a (f k) (σ k)) *
          ∏ k : Fin n, φs k (σ k) U) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hcont k (σ k))
  rw [hexp, hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_mul_const, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N,
    Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  exact (integral_fintype_prod_volume_eq_prod
    (fun (k : Fin n) (v : Spacetime4) ↦
      f k v * Aperanton.ClaySpecCellReflection4D.cellInd N a (σ k) v)).trans
    (Finset.prod_congr rfl fun k _ ↦
      Aperanton.ClaySpecSmearedField4D.cellCoeff_ofReal (hreal k) (σ k))

/-- For a field that is covariant under the cell reflection with the sign `θ`: `θ` times the
smeared field of the reflected test function is the smeared field at the reflected
configuration. -/
theorem smeared_timeRefl_signed
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) {θ : ℝ} (hθ_sq : θ * θ = 1)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = θ * φ x (reflLinkConfig0 U))
    (f : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    θ * Aperanton.ClaySpecSmearedField4D.smeared N a φ
        (Aperanton.ClaySpecSmearedField4D.reflFn f) U =
      Aperanton.ClaySpecSmearedField4D.smeared N a φ f (reflLinkConfig0 U) := by
  unfold Aperanton.ClaySpecSmearedField4D.smeared
  rw [Finset.mul_sum, ← Equiv.sum_comp cellRefl0Equiv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change θ * (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a
      (Aperanton.ClaySpecSmearedField4D.reflFn f) (cellRefl0 σ) * φ (cellRefl0 σ) U) =
    Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U)
  rw [Aperanton.ClaySpecSmearedField4D.cellCoeffR_timeRefl ha, cellRefl0_involutive, hcell]
  calc θ * (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * (θ * φ σ (reflLinkConfig0 U)))
      = (θ * θ) *
          (Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U)) := by
          ring
    _ = Aperanton.ClaySpecSmearedField4D.cellCoeffR N a f σ * φ σ (reflLinkConfig0 U) := by
          rw [hθ_sq, one_mul]

/-! ## Section 2 (`MF1`). The family, the monomial and the polynomial of chains -/

section Family

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ι : Type*}

variable (N) in
/-- **`MF1`. THE LATTICE FAMILY OF SEVERAL FIELDS** on the off-diagonal submodule: at the
channels `αs` the mixed lattice Schwinger function of the fields `φ (αs i)`. -/
def latMixS (s : G → ℝ) (β : ℝ) (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    (αs : Fin n → ι) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := latticeMixedSchwinger s β N a n (fun i ↦ φ (αs i)) F.1
  map_add' F H := by
    change latticeMixedSchwinger s β N a n (fun i ↦ φ (αs i)) (F.1 + H.1) = _
    exact map_add _ _ _
  map_smul' c F := by
    change latticeMixedSchwinger s β N a n (fun i ↦ φ (αs i)) (c • F.1) =
      c • latticeMixedSchwinger s β N a n (fun i ↦ φ (αs i)) F.1
    exact map_smul _ _ _

variable (N) in
/-- **THE MONOMIAL OF A CHAIN OF SEVERAL CHANNELS**: the product of the smeared fields of its
channels at its test functions. -/
def mcChainMono (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ) (P : MCPChain ι)
    (U : Link4D N → G) : ℝ :=
  ∏ i : Fin P.1, smeared N a (φ (P.2.1 i)) (P.2.2.1 i) U

variable (N) in
/-- **THE POLYNOMIAL OF A COMBINATION OF CHAINS OF SEVERAL CHANNELS.** -/
def mcChainPoly (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ) (x : MCPChain ι →₀ ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ P ∈ x.support, x P * mcChainMono N a φ P U

/-- The monomial of the vacuum is `1`. -/
lemma mcChainMono_vac (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ) (U : Link4D N → G) :
    mcChainMono N a φ (mcVac ι) U = 1 := by
  change ∏ i : Fin 0, smeared N a (φ ((mcVac ι).2.1 i)) ((mcVac ι).2.2.1 i) U = 1
  exact Fin.prod_univ_zero _

/-- The polynomial of one chain with a coefficient that is not `0`. -/
lemma mcChainPoly_single (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ) (P : MCPChain ι)
    {c : ℝ} (hc : c ≠ 0) (U : Link4D N → G) :
    mcChainPoly N a φ (Finsupp.single P c) U = c * mcChainMono N a φ P U := by
  unfold mcChainPoly
  rw [Finsupp.support_single P hc, Finset.sum_singleton, Finsupp.single_eq_same]

lemma continuous_mcChainMono (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (P : MCPChain ι) :
    Continuous (mcChainMono N a φ P) :=
  continuous_finsetProd _ fun i _ ↦
    continuous_smeared N a (φ (P.2.1 i)) (hcont (P.2.1 i)) (P.2.2.1 i)

lemma continuous_mcChainPoly (a : ℝ) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (x : MCPChain ι →₀ ℝ) :
    Continuous (mcChainPoly N a φ x) :=
  continuous_finsetSum _ fun P _ ↦ continuous_const.mul (continuous_mcChainMono a φ hcont P)

/-- The monomial of a chain shifted by a whole number of lattice steps, for fields that move
with the time shift. -/
lemma mcChainMono_shift {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (α : ι) (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ α (shift0Site j σ) U = φ α σ (shift0Conf j U))
    (P : MCPChain ι) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (htj : t = a * (j : ℝ))
    (U : Link4D N → G) :
    mcChainMono N a φ (mcShift t ht P) U = mcChainMono N a φ P (shift0Conf (j : ℤ) U) := by
  subst htj
  change ∏ i : Fin P.1, smeared N a (φ (P.2.1 i)) (shiftFn (a * (j : ℝ)) (P.2.2.1 i)) U =
    ∏ i : Fin P.1, smeared N a (φ (P.2.1 i)) (P.2.2.1 i) (shift0Conf (j : ℤ) U)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := smeared_shiftFn ha (φ (P.2.1 i)) (hshift (P.2.1 i)) (P.2.2.1 i) (j : ℤ) U
  rw [Int.cast_natCast] at h
  exact h

/-! ## Section 3 (`MF2`). The kernel and the form are Wilson expectations -/

/-- The real part of the value of the family on the reflected product of two chains: the
product of the signs cancels against the signs of the reflected smeared fields. -/
theorem mcPairVal_latMixS_re {s : G → ℝ} (hs : Continuous s) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : ι → Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ α x, Continuous (φ α x))
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α * φ α x (reflLinkConfig0 U))
    (P Q : MCPChain ι) :
    (mcPairVal (latMixS N s β a φ) θ P Q).re =
      ymExpect4D G s β N (fun U ↦
        mcChainMono N a φ P (reflLinkConfig0 U) * mcChainMono N a φ Q U) := by
  have hRmax : 0 < max (mcToPChain P).toChain.R (mcToPChain Q).toChain.R :=
    lt_of_lt_of_le (mcToPChain P).toChain.hR (le_max_left _ _)
  have h : latticeMixedSchwinger s β N a (P.1 + Q.1) (fun k ↦ φ (mcPairChan P Q k))
      (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1 =
      ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin (P.1 + Q.1),
        smeared N a (φ (mcPairChan P Q k))
          (osPairFactors (mcToPChain P).toChain (mcToPChain Q).toChain k) U) : ℝ) : ℂ) := by
    change latticeMixedSchwinger s β N a (P.1 + Q.1) (fun k ↦ φ (mcPairChan P Q k))
      (schwartzProdOfCpt (P.1 + Q.1)
        (max (mcToPChain P).toChain.R (mcToPChain Q).toChain.R)
        (osPairFactors (mcToPChain P).toChain (mcToPChain Q).toChain) hRmax
        (osPairFactors_bdd (mcToPChain P).toChain (mcToPChain Q).toChain)) = _
    exact mixedSchwinger_prod_eq_expect hs β N a (P.1 + Q.1) (fun k ↦ φ (mcPairChan P Q k))
      (fun k x ↦ hcont (mcPairChan P Q k) x)
      (max (mcToPChain P).toChain.R (mcToPChain Q).toChain.R) hRmax
      (osPairFactors (mcToPChain P).toChain (mcToPChain Q).toChain)
      (osPairFactors_bdd (mcToPChain P).toChain (mcToPChain Q).toChain)
      (osPairFactors_real (mcToPChain P).toChain (mcToPChain Q).toChain)
  have hfun : (fun U : Link4D N → G ↦ ∏ k : Fin (P.1 + Q.1),
      smeared N a (φ (mcPairChan P Q k))
        (osPairFactors (mcToPChain P).toChain (mcToPChain Q).toChain k) U) =
      fun U ↦ (∏ i : Fin P.1, smeared N a (φ (P.2.1 i)) (reflFn (P.2.2.1 i)) U) *
        (∏ j : Fin Q.1, smeared N a (φ (Q.2.1 j)) (Q.2.2.1 j) U) := by
    funext U
    rw [Fin.prod_univ_add]
    simp only [osPairFactors, mcPairChan, Fin.append_left, Fin.append_right]
    exact congrArg₂ (· * ·)
      (Equiv.prod_comp Fin.revPerm
        (fun i : Fin P.1 ↦ smeared N a (φ (P.2.1 i)) (reflFn (P.2.2.1 i)) U)) rfl
  have hθprod : (∏ i : Fin P.1, θ (P.2.1 (Fin.rev i))) = ∏ i : Fin P.1, θ (P.2.1 i) :=
    Equiv.prod_comp Fin.revPerm (fun i : Fin P.1 ↦ θ (P.2.1 i))
  unfold mcPairVal
  change (((∏ i : Fin P.1, θ (P.2.1 (Fin.rev i)) : ℝ) : ℂ) *
    latticeMixedSchwinger s β N a (P.1 + Q.1) (fun k ↦ φ (mcPairChan P Q k))
      (timeOrderedOSPairOffDiag (mcToPChain P).toChain (mcToPChain Q).toChain).1).re = _
  rw [h, hfun, ← Complex.ofReal_mul, Complex.ofReal_re, hθprod,
    ← ymExpect4D_const_mul G s β N]
  refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
  have hP : (∏ i : Fin P.1, θ (P.2.1 i)) *
      (∏ i : Fin P.1, smeared N a (φ (P.2.1 i)) (reflFn (P.2.2.1 i)) U) =
      mcChainMono N a φ P (reflLinkConfig0 U) := by
    unfold mcChainMono
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦
      smeared_timeRefl_signed ha (φ (P.2.1 i)) (hθ (P.2.1 i)) (hcell (P.2.1 i)) (P.2.2.1 i) U
  rw [← mul_assoc, hP]
  rfl

/-- **`MF2`. THE KERNEL OF A LATTICE FAMILY OF SEVERAL FIELDS IS AN EXPECTATION.** -/
theorem mcKern_latMixS {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α * φ α x (reflLinkConfig0 U))
    (P Q : MCPChain ι) :
    mcKern (latMixS N s β a φ) θ P Q =
      ymExpect4D G s β N (fun U ↦
        mcChainMono N a φ P (reflLinkConfig0 U) * mcChainMono N a φ Q U) := by
  have h1 := mcPairVal_latMixS_re hs β ha φ hcont θ hθ hcell P Q
  have h2 := mcPairVal_latMixS_re hs β ha φ hcont θ hθ hcell Q P
  have h3 : ymExpect4D G s β N (fun U ↦
      mcChainMono N a φ Q (reflLinkConfig0 (reflLinkConfig0 U)) *
        mcChainMono N a φ P (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦
        mcChainMono N a φ Q (reflLinkConfig0 U) * mcChainMono N a φ P U) :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun U : Link4D N → G ↦
        mcChainMono N a φ Q (reflLinkConfig0 U) * mcChainMono N a φ P U)
  have hfun : (fun U : Link4D N → G ↦
      mcChainMono N a φ Q (reflLinkConfig0 (reflLinkConfig0 U)) *
        mcChainMono N a φ P (reflLinkConfig0 U)) =
      fun U ↦ mcChainMono N a φ P (reflLinkConfig0 U) * mcChainMono N a φ Q U := by
    funext U
    rw [reflLinkConfig0_involutive, mul_comm]
  rw [hfun] at h3
  unfold mcKern
  rw [h1, h2, ← h3]
  ring

/-- **`MF2`. THE FORM OF A LATTICE FAMILY OF SEVERAL FIELDS IS AN EXPECTATION.** -/
theorem mcForm_latMixS {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α * φ α x (reflLinkConfig0 U))
    (x y : MCPChain ι →₀ ℝ) :
    mcForm (latMixS N s β a φ) θ x y =
      ymExpect4D G s β N (fun U ↦
        mcChainPoly N a φ x (reflLinkConfig0 U) * mcChainPoly N a φ y U) := by
  rw [mcForm_apply]
  have h := ymExpect4D_sum_mul_sum hs β x.support y.support (fun P ↦ x P) (fun Q ↦ y Q)
    (fun P V ↦ mcChainMono N a φ P (reflLinkConfig0 V)) (fun Q V ↦ mcChainMono N a φ Q V)
    (fun P ↦ (continuous_mcChainMono a φ hcont P).comp (continuous_reflLinkConfig0 G))
    (fun Q ↦ continuous_mcChainMono a φ hcont Q)
  refine Eq.trans (Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_) h.symm
  rw [mcKern_latMixS hs hs_conj hs_inv β ha φ hcont θ hθ hcell P Q]

/-- **`MF2`. THE FORM AGAINST THE VACUUM IS THE MEAN.** -/
theorem mcForm_latMixS_vac {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α * φ α x (reflLinkConfig0 U))
    (x : MCPChain ι →₀ ℝ) :
    mcForm (latMixS N s β a φ) θ x (Finsupp.single (mcVac ι) 1) =
      ymExpect4D G s β N (mcChainPoly N a φ x) := by
  rw [mcForm_latMixS hs hs_conj hs_inv β ha φ hcont θ hθ hcell x (Finsupp.single (mcVac ι) 1)]
  have hfun : (fun U : Link4D N → G ↦
      mcChainPoly N a φ x (reflLinkConfig0 U) *
        mcChainPoly N a φ (Finsupp.single (mcVac ι) 1) U) =
      fun U ↦ mcChainPoly N a φ x (reflLinkConfig0 U) := by
    funext U
    rw [mcChainPoly_single a φ (mcVac ι) one_ne_zero U, mcChainMono_vac, mul_one, mul_one]
  rw [hfun]
  exact ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (mcChainPoly N a φ x)

/-! ## Section 4 (`MF3`). The time shift -/

/-- **`MF3`. THE FORM AGAINST A SHIFTED COMBINATION.** -/
theorem mcForm_latMixS_shift {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ α x, Continuous (φ α x)) (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (x : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 x) U = θ α * φ α x (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ α (shift0Site j σ) U = φ α σ (shift0Conf j U))
    (x y : MCPChain ι →₀ ℝ) (j : ℕ) :
    mcForm (latMixS N s β a φ) θ x (mcShiftLin (a * (j : ℝ)) y) =
      ymExpect4D G s β N (fun U ↦
        mcChainPoly N a φ x (reflLinkConfig0 U) *
          mcChainPoly N a φ y (shift0Conf (j : ℤ) U)) := by
  have ht : (0 : ℝ) ≤ a * (j : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg j)
  have h := ymExpect4D_sum_mul_sum hs β x.support y.support (fun P ↦ x P) (fun Q ↦ y Q)
    (fun P V ↦ mcChainMono N a φ P (reflLinkConfig0 V))
    (fun Q V ↦ mcChainMono N a φ (mcShift (a * (j : ℝ)) ht Q) V)
    (fun P ↦ (continuous_mcChainMono a φ hcont P).comp (continuous_reflLinkConfig0 G))
    (fun Q ↦ continuous_mcChainMono a φ hcont (mcShift (a * (j : ℝ)) ht Q))
  have hfun : (fun U : Link4D N → G ↦
      (∑ P ∈ x.support, x P * mcChainMono N a φ P (reflLinkConfig0 U)) *
        (∑ Q ∈ y.support, y Q * mcChainMono N a φ (mcShift (a * (j : ℝ)) ht Q) U)) =
      fun U ↦ mcChainPoly N a φ x (reflLinkConfig0 U) *
        mcChainPoly N a φ y (shift0Conf (j : ℤ) U) := by
    funext U
    unfold mcChainPoly
    congr 1
    exact Finset.sum_congr rfl fun Q _ ↦ by rw [mcChainMono_shift ha φ hshift Q j ht rfl U]
  change mcForm (latMixS N s β a φ) θ x (Finsupp.mapDomain (mcShiftT (a * (j : ℝ))) y) = _
  rw [mcForm_mapDomain_right, ← hfun, h]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [mcShiftT_of_nonneg ht Q,
    mcKern_latMixS hs hs_conj hs_inv β ha φ hcont θ hθ hcell P (mcShift (a * (j : ℝ)) ht Q)]

end Family

end

#print axioms mixedSchwinger_prod_eq_expect
#print axioms smeared_timeRefl_signed
#print axioms mcPairVal_latMixS_re
#print axioms mcKern_latMixS
#print axioms mcForm_latMixS
#print axioms mcForm_latMixS_vac
#print axioms mcForm_latMixS_shift

end Aperanton.MultiChannelLatticeChainForm4D
